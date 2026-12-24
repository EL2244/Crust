import Rime.Estimates.Repair.Proof.MoveMacBadHit
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Estimates.Repair.Still.Keygen (Cell Below)
variable {G : Setting} {T : Signer G} {α β : Type} {Q : Type} {R : Q → Type}

theorem calls_false (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩
theorem nm_bind {p : Mid T α} {f : α → Mid T β} (h : Law.Calls cM p 0) (h' : ∀ a, Law.Calls cM (f a) 0) :
    Law.Calls cM (p >>= f) 0 := calls_add h h'
theorem nm_map {p : Mid T α} {f : α → β} (h : Law.Calls cM p 0) : Law.Calls cM (f <$> p) 0 := calls_add (m := 0) h fun _ => trivial
theorem nm_pure (a : α) : Law.Calls cM (pure a : Mid T α) 0 := trivial
theorem nm_below (x : Still.Call T) : Law.Calls cM (below x) 0 := calls_call _ (by simp [cM])
theorem nm_side {z : Spot G} (hz : isMac z = false) : Law.Calls cM (side z : Mid T _) 0 := calls_call _ (by simp [cM, hz])
theorem nm_ite {b : Prop} [Decidable b] {p q : Mid T α} (h : Law.Calls cM p 0) (h' : Law.Calls cM q 0) :
    Law.Calls cM (if b then p else q) 0 := calls_ite h h'
theorem nm_elim {o : Option β} {p : Mid T α} {f : β → Mid T α} (h : Law.Calls cM p 0) (h' : ∀ b, Law.Calls cM (f b) 0) :
    Law.Calls cM (o.elim p f) 0 := by cases o; exacts [h, h' _]
theorem nm_mapM {γ : Type} {l : List γ} {f : γ → Mid T α} (h : ∀ a, Law.Calls cM (f a) 0) : Law.Calls cM (l.mapM f) 0 := by
  induction l with
  | nil => exact nm_pure _
  | cons a l ih => rw [List.mapM_cons]; exact nm_bind (h a) fun _ => nm_bind ih fun _ => nm_pure _
theorem nm_route (h : Home G) (z : Ora T) : Law.Calls cM (route h z) 0 := by
  unfold route; split
  · exact nm_side rfl
  · exact nm_side rfl
  · exact nm_side rfl
  · exact nm_below _
theorem nm_text (h : Home G) (p : Y T α) : Law.Calls cM (text h p) 0 := by
  have := calls_via (c := fun _ => false) (k := 0) (calls_false p.run) (r := route h) fun z => by simpa using nm_route h z
  simpa [text] using this

theorem nm_pairOf (k : ℕ) (gid : Dig) (q : Party G) : Law.Calls cM (pairOf (T := T) k gid q) 0 := nm_map (nm_side rfl)
theorem nm_plain (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Law.Calls cM (plain (T := T) key gid j q ct) 0 :=
  nm_map (nm_text _ _)
theorem nm_streamOf (lv : ℕ) (o : Sent G) (j : Party G) : Law.Calls cM (streamOf (T := T) lv o j) 0 := by
  unfold streamOf
  repeat' first
    | (with_reducible apply nm_ite) | (with_reducible apply nm_bind) | (with_reducible apply nm_map)
    | (exact nm_side rfl) | (exact nm_below _) | (exact nm_pure _) | (intro)
theorem nm_offers (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    Law.Calls cM (offers (T := T) lv s k gid q dk b) 0 := by
  unfold offers; dsimp only
  repeat' first
    | (with_reducible apply nm_ite) | (with_reducible apply nm_map) | (split)
    | (exact nm_side rfl) | (exact nm_streamOf _ _ _) | (exact nm_plain _ _ _ _ _)
theorem nm_unshut (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    Law.Calls cM (unshut (T := T) 6 s k gid j b tail) 0 := by
  unfold unshut
  refine nm_ite (nm_pure _) (nm_bind (nm_side rfl) fun y => ?_)
  dsimp only; rw [if_pos le_rfl]; exact nm_pure _

theorem mp_pure {P : Option (Input × Dig) → α → Prop} {a : α} (h : P none a) : MacPath P (pure a : Mid T α) := h
theorem mp_ask_nonmac {P : Option (Input × Dig) → α → Prop} {z : Spot G} (hz : isMac z = false)
    {k : Spot.Ans z → Mid T α} (h : ∀ v, MacPath P (k v)) : MacPath P (.ask (.inr z) k) := by
  rcases z with _ | ⟨k', _ | _ | _ | _⟩ | _ | _ | _ | _ <;> first | exact h | simp [isMac] at hz
theorem mp_bind_nomac {P : Option (Input × Dig) → β → Prop} {p : Mid T α} {f : α → Mid T β} (h : Law.Calls cM p 0)
    (h' : ∀ a, MacPath P (f a)) : MacPath P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v (h.2 v)
    · have hz : isMac z = false := by simpa [cM] using h.1
      exact mp_ask_nonmac hz fun v => ih v (by simpa [cM, hz] using h.2 v)
theorem mp_map {P : Option (Input × Dig) → β → Prop} {p : Mid T α} {g : α → β} (h : MacPath (fun o a => P o (g a)) p) :
    MacPath P (g <$> p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v (h v)
    · cases hz : isMac z with
      | false => exact mp_ask_nonmac hz fun v => ih v (macPath_nonmac hz h v)
      | true =>
        obtain ⟨i, rfl⟩ := isMac_eq hz
        exact fun v => ⟨nm_map (macPath_mac h v).1, leaves_bind (macPath_mac h v).2 fun _ r => r⟩
theorem mp_ite {P : Option (Input × Dig) → α → Prop} {b : Prop} [Decidable b] {p q : Mid T α} (h : b → MacPath P p)
    (h' : ¬ b → MacPath P q) : MacPath P (if b then p else q) := by split_ifs with e; exacts [h e, h' e]
theorem mp_elim {P : Option (Input × Dig) → α → Prop} {o : Option β} {p : Mid T α} {f : β → Mid T α}
    (h : MacPath P p) (h' : ∀ b, MacPath P (f b)) : MacPath P (o.elim p f) := by cases o; exacts [h, h' _]
theorem mp_of_nomac {P : Option (Input × Dig) → α → Prop} {p : Mid T α} (h : Law.Calls cM p 0) (h' : Leaves (P none) p) :
    MacPath P p := by
  induction p with
  | ret a => exact h'
  | draw q k ih => exact fun b hb => ih b (h b hb) (h' b)
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v (h.2 v) (h' v)
    · have hz : isMac z = false := by simpa [cM] using h.1
      exact mp_ask_nonmac hz fun v => ih v (by simpa [cM, hz] using h.2 v) (h' v)

def PStep (x : Call T) (o : Over G) : Option (Input × Dig) → x.Reply × Over G → Prop
  | none, b => b.2.made = o.made
  | some (i, v), b => b.2.made = (i.1, i.2.1, i.2.2.1, i.2.2.2, v) :: o.made ∧ guessOf x b.2 = none ∧ x.isOra = false
theorem join_made (s : Over G) (ok : Bool) (h : Home G) (gid : Dig) (i : Party G) : (s.join ok h gid i).made = s.made := by
  unfold Over.join; split <;> rfl
theorem mp_checked {P : Option (Input × Dig) → β × Over G → Prop} {lv : ℕ} {s : Over G} {r : RecoveryData G} {no : β}
    {f : Dig → Over G → Mid T (β × Over G)} (h₀ : ∀ s' : Over G, s'.made = s.made → P none (no, s'))
    (h : ∀ gid (s' : Over G), s'.made = s.made → MacPath P (f gid s')) : MacPath P (checked lv s r no f) := by
  unfold checked
  refine mp_bind_nomac (nm_elim (nm_pure _) fun _ => nm_text _ _) fun a => ?_
  cases a with
  | none => exact h₀ _ rfl
  | some g => exact mp_ite (fun _ => h₀ _ rfl) fun _ => h _ _ rfl
theorem mp_shut {P : Option (Input × Dig) → β → Prop} {lv : ℕ} {s : Over G} {k : ℕ} {gid : Dig} {j : ℕ} {sec : Bytes}
    {f : (Dig × B (32 * G.width)) × Over G → Mid T β} (h : ∀ y, y.2.made = (k, gid, j, sec, y.1.1) :: s.made →
      Law.Calls cM (f y) 0 ∧ Leaves (P (some ((k, gid, j, sec), y.1.1))) (f y)) :
    MacPath P (shut lv s k gid j sec >>= f) :=
  fun v => ⟨⟨le_rfl, fun y => (h ((v, y), _) rfl).1⟩, fun y => (h ((v, y), _) rfl).2⟩
theorem mp_cover {P : Option (Input × Dig) → (Option Box × List Key) × Over G → Prop} {s : Over G} {k : ℕ} {gid : Dig}
    {q : Party G} {n : ℕ} (h : ∀ (i : Input) v r (s' : Over G), s'.made = (i.1, i.2.1, i.2.2.1, i.2.2.2, v) :: s.made →
      P (some (i, v)) (r, s')) : MacPath P (cover' (T := T) 6 s k gid q n) := by
  unfold cover'
  rw [if_neg (by decide)]
  refine mp_bind_nomac (nm_below _) fun x => mp_shut fun y e => ⟨nm_pure _, ?_⟩
  show P _ (if _ then _ else _)
  split <;> exact h _ _ _ _ e
theorem mp_give {P : Option (Input × Dig) → Option (Parcel G) × Over G → Prop} {lv : ℕ} {s : Over G} {n h gid i q ek m k}
    (h₀ : ∀ r (s' : Over G), s'.made = s.made → P none (r, s')) : MacPath P (give (T := T) lv s n h gid i q ek m k) := by
  have e (b : Prop) [Decidable b] (l) : (if b then { s with sent := l } else s).made = s.made := by split <;> rfl
  unfold give
  refine mp_ite (fun _ => mp_bind_nomac (nm_side rfl) fun c => ?_) fun _ => h₀ _ _ rfl
  dsimp only
  repeat' first
    | (with_reducible apply mp_ite) | (with_reducible apply mp_bind_nomac) | (with_reducible apply nm_map)
    | (with_reducible apply nm_ite) | (with_reducible exact nm_below _) | (with_reducible exact nm_pure _)
    | (with_reducible exact nm_streamOf _ _ _) | (with_reducible exact nm_plain _ _ _ _ _)
    | ((with_reducible apply nm_side); rfl) | (with_reducible apply mp_pure) | (with_reducible exact h₀ _ _ (e _ _))
    | (intro _)
variable [M : Caps]
theorem mp_act (x : Call T) (o : Over G) : MacPath (PStep x o) (act 6 x o) := by
  cases x with
  | ora z => exact mp_of_nomac (nm_map (nm_below _)) (leaves_map _ fun _ => rfl)
  | name p => exact mp_ite (fun _ => mp_of_nomac (nm_map (nm_below _)) (leaves_map _ fun _ => rfl)) fun _ => rfl
  | start i => exact mp_of_nomac (nm_map (nm_below _)) (leaves_map _ fun _ => rfl)
  | step m r => exact mp_of_nomac (nm_map (nm_below _)) (leaves_map _ fun _ => rfl)
  | recover i r =>
    exact mp_ite (fun _ => mp_checked (fun _ e => e) fun _ s e => mp_of_nomac (nm_map (nm_below _))
      (leaves_map _ fun _ => (join_made ..).trans e)) fun _ => rfl
  | request n l y => exact mp_of_nomac (nm_map (nm_elim (nm_pure _) fun _ => nm_below _)) (leaves_map _ fun _ => rfl)
  | away i y =>
    refine mp_of_nomac (nm_map (nm_below _)) (leaves_map _ fun _ => ?_)
    show Over.made (if _ then _ else _) = _
    split <;> rfl
  | publish k r q =>
    exact mp_ite (fun _ => mp_checked (fun _ e => e) fun _ s e => mp_elim e fun _ =>
      mp_of_nomac (nm_map (nm_pairOf ..)) (leaves_map _ fun _ => e)) fun _ => rfl
  | give n q ek =>
    unfold act; dsimp only
    split
    · refine mp_ite (fun _ => ?_) fun _ => mp_give fun _ _ e => e
      split
      · exact mp_give fun _ _ e => e
      · exact mp_pure rfl
    · exact mp_pure rfl
  | take k r q l =>
    unfold act; dsimp only
    refine mp_ite (fun _ => mp_checked (fun _ e => e) fun gid s e => ?_) fun _ => rfl
    split
    · exact mp_bind_nomac (nm_pairOf ..) fun _ => mp_bind_nomac (nm_mapM fun _ => nm_offers ..) fun _ =>
        mp_bind_nomac (nm_below _) fun _ => mp_ite (fun _ => mp_map (mp_cover fun _ _ _ _ e' =>
          ⟨e'.trans (congrArg _ e), rfl, rfl⟩)) fun _ => e
    · exact e
  | reload k r q b =>
    exact mp_ite (fun _ => mp_checked (fun _ e => e) fun _ s e => mp_ite (fun _ => e) fun _ =>
      mp_ite (fun h => absurd h (by decide)) fun _ => mp_bind_nomac (nm_unshut ..) fun _ => mp_elim e fun _ =>
        mp_of_nomac (nm_map (nm_below _)) (leaves_map _ fun _ => (join_made ..).trans e)) fun _ => rfl
  | other h w y =>
    unfold act; dsimp only
    refine mp_ite (fun _ => mp_bind_nomac (nm_text ..) fun _ => mp_ite (fun _ => rfl) fun _ => ?_) fun _ => rfl
    cases y with
    | mend y => exact mp_of_nomac (nm_map (nm_side rfl)) (leaves_map _ fun _ => rfl)
    | shut j sec => exact mp_shut fun _ e => ⟨trivial, e, rfl, rfl⟩
    | unshut j b tail => exact mp_of_nomac (nm_map (nm_unshut ..)) (leaves_map _ fun _ => rfl)
  | bare k y => exact mp_of_nomac (nm_map (nm_ite (nm_text ..) (nm_pure _))) (leaves_map _ fun _ => rfl)
theorem mp_host (x : Call T) (o : Over G) :
    MacPath (PStep x o) (if o.lost then (·, o) <$> refused x else act 6 x o) := by
  refine mp_ite (fun _ => mp_of_nomac ?_ ?_) fun _ => mp_act x o
  · exact nm_map (by cases x <;> first | exact nm_below _ | exact nm_pure _)
  · exact leaves_bind (leaves_true _) fun _ _ => rfl
end Rime.Estimates.Repair.Moves.MacHop
