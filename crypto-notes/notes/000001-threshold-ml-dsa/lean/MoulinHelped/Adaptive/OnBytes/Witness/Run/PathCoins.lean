import Common.Threshold.Proof.Fixed
import Common.Threshold.Proof.Simulate
import MoulinHelped.Adaptive.OnBytes.Witness.Low
/-! # In the game each call of the source has its bytes -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing)
variable {G : Setup} {α β Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem lv_via {P : α → Prop} {p : Prog Q R α} (f : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) (f x)) fun r _ => ih r (h r)
theorem lv_fst {P : α → Prop} {p : Prog Q R α} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : Leaves P p) :
    ∀ s, Leaves (fun r => P r.1) (p.serve H s) := by
  induction p with
  | ret a => exact fun _ => h
  | draw q k ih => exact fun s b => ih b (h b) s
  | ask x k ih => exact fun s => Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) (H x s)) fun r _ => ih r.1 (h r.1) r.2
theorem lv_snd {B : σ → Prop} (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (stay : ∀ x s, B s → Leaves (fun r => B r.2) (H x s)) (p : Prog Q R α) :
    ∀ s, B s → Leaves (fun r => B r.2) (p.serve H s) := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun s h b => ih b s h
  | ask x k ih => exact fun s h => Leaves.bind (stay x s h) fun r h' => ih r.1 r.2 h'
theorem lv_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {P : α → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Leaves P p) :
    Leaves P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact fun r => ih r (h r)
theorem lv_any (p : Prog Q R α) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
/-- All calls of the source have their bytes. -/
abbrev Drawn' (s : Safe G) : Prop := s.sources.all (·.coin.isSome)
theorem drawn_source {s : Safe G} (h : Drawn' s) : Leaves Drawn' (s.source true) := by
  unfold Safe.source
  simp only [if_true]
  refine Leaves.bind (lv_any _) fun c _ => Leaves.bind (lv_any _) fun u _ => ?_
  show (List.all _ _) = true
  simp only [List.all_append, h, List.all_cons, Option.isSome_some, List.all_nil, Bool.and_self]
theorem drawn_next {s : Safe G} (n) (h : Drawn' s) : Leaves (fun r => Drawn' r.2) (s.next true n) := by
  unfold Safe.next Safe.room
  refine Leaves.bind (P := Drawn') (by split_ifs; exacts [drawn_source h, h]) fun s h => ?_
  simp only [if_true]; exact h
theorem drawn_reveal (coins) : ∀ (l : List ℕ) {s : Safe G}, Drawn' s → Leaves Drawn' (l.foldlM (Safe.reveal coins) s)
  | [], _, h => h
  | n :: l, s, h => by
    rw [List.foldlM_cons]
    refine Leaves.bind (P := Drawn') ?_ fun _ h => drawn_reveal coins l h
    have e : Option.filter (fun x : Source G => decide (x.coin = none)) s.sources[n]? = none := Option.filter_eq_none_iff.2 fun x m => by
      have := List.all_eq_true.1 h x (List.mem_of_getElem? m)
      cases c : x.coin <;> simp_all
    unfold Safe.reveal
    rw [e]; exact h
theorem drawn_answer (k : Kit G) {s : Safe G} (h : Drawn' s) (x : SecretCall G) : Leaves (fun r => Drawn' r.2) (s.answer k true x) := by
  have keep {γ δ : Type} (p : Sf G γ) (f : γ → δ) : Leaves (fun r : δ × Safe G => Drawn' r.2) ((fun u => (f u, s)) <$> p) :=
    Leaves.map _ (Leaves.of_forall (fun _ => h) _)
  cases x with
  | source g => exact Leaves.map _ (drawn_source (s := { s with owner := some g }) h)
  | nonce => exact drawn_next 64 h
  | seed => exact Leaves.map _ (drawn_next 64 h)
  | enc y =>
    cases y with
    | inr key => exact Leaves.map _ (drawn_next 32 h)
    | inl g =>
      simp only [Safe.answer]
      cases s.owner with
      | none => exact h
      | some o =>
        simp only [Option.elim_some, if_true]
        exact Leaves.bind (drawn_next 32 h) fun r h' => Leaves.map _ (Leaves.of_forall (fun y => by cases y <;> exact h') _)
  | pair g ct n a b => exact Leaves.bind (lv_any _) fun _ _ => Leaves.bind (lv_any _) fun _ _ => h
  | run n y => exact Leaves.map _ (Leaves.of_forall (fun _ => h) _)
  | draws n x => simp only [Safe.answer]; cases x.input; exacts [h, keep _ _]
  | refused n x =>
    cases x with
    | inl x => simp only [Safe.answer]; cases x.input; exacts [h, keep _ _]
    | inr x => exact keep _ _
  | fall g a b => exact Leaves.bind (lv_any _) fun _ _ => Leaves.bind (drawn_reveal _ _ h) fun _ h' => h'
  | hedge | disclose => exact h
  | _ => exact keep _ _
theorem drawn_host (k : Kit G) (x : ByteMove G) (s : St k) (h : Drawn' s.safe) : Leaves (fun r => Drawn' r.2.2.1) ((Γ k).host x s) := by
  rw [host_serve]
  refine Leaves.map _ (lv_snd (B := fun m : (Mid G).σ × (Lows k).σ => Drawn' m.2.1) _ (fun q m h => ?_) _ _ h)
  refine Leaves.map _ (lv_snd (B := fun l : (Lows k).σ => Drawn' l.1) _ (fun y l h => ?_) _ _ h)
  cases y with
  | inl y => exact lv_right (Leaves.map _ (lv_fst (P := fun r : y.Reply × Safe G => Drawn' r.2) _ (drawn_answer k h y) _))
  | inr z => exact fun _ => h
theorem drawn_first (k : Kit G) : Leaves (fun r : _ × St k => Drawn' r.2.safe) ((Γ k).first ()) := fun _ => rfl
theorem drawn_reached {k : Kit G} {g : Tab k} {pk s} (h : Reached k g pk s) : s.safe.sources.all (·.coin.isSome) := by
  obtain ⟨s₀, l, a, p⟩ := h
  have first : Drawn' (St.safe s₀) :=
    Threshold.Witness.leaves_support (P := fun r : _ × St k => Drawn' r.2.safe) g _ (lv_via _ (drawn_first k)) _ a
  clear a
  induction p with
  | nil => exact first
  | cons s x r s' l s'' b _ ih => exact ih (Threshold.Witness.leaves_support (P := fun r : _ × St k => Drawn' r.2.safe) g _ (lv_via _ (drawn_host k x s first)) _ b)
end MoulinHelped.Adaptive.OnBytes.Witness
