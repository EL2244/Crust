import Rime.BoundSessions.Proof.Sessions.ShareCountWorks
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {Q α β : Type} {R : Q → Type}

theorem leaves_any {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_ite {P : α → Prop} {b : Prop} [Decidable b] {p p' : Prog Q R α} (h : b → Leaves P p) (h' : ¬ b → Leaves P p') :
    Leaves P (if b then p else p') := by split_ifs with e <;> [exact h e; exact h' e]
theorem leaves_elim {P : α → Prop} {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Leaves P p) (h' : ∀ b, Leaves P (f b)) :
    Leaves P (o.elim p f) := by cases o <;> [exact h; exact h' _]
theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem under_map (l : List (Fin ρ.n × Note (Gs ρ W))) (gid : Dig) : under (G := Gs ρ W) (l.map (gid, ·)) gid = l := by
  simp [under, List.filter_map, Function.comp_def]
theorem room_commit_above (l : List (Fin ρ.n × Note (Gs ρ W))) (gid : Dig) :
    (room (G := Gs ρ W) (l.map (gid, ·)) gid).commit = decide (commits l < W.qC) := by
  simp only [room, under_map, commits]
  congr 3; funext x; rcases x with ⟨_, _ | _ | _ | _⟩ <;> rfl
theorem commits_append_above (i : Fin ρ.n) (ns : List (Note (Gs ρ W))) (l) :
    commits (ns.map (i, ·) ++ l) = ns.countP (· matches .commit) + commits l := by
  simp only [commits, List.countP_append, List.countP_map]; rfl
def waits (l : Link ρ W) : ℕ∞ := if ∃ a, l.other = some (a, none) then 1 else 0
def filled (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) : ℕ∞ := {p | cells p ≠ none}.encard
theorem filled_update (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) (p v) : filled (update cells p v) ≤ filled cells + 1 := by
  refine le_trans (Set.encard_le_encard (t := insert p {p | cells p ≠ none}) fun x hx => ?_) (Set.encard_insert_le _ _)
  by_cases e : x = p
  · exact Or.inl e
  · exact Or.inr (by simpa [update_of_ne e] using hx)
theorem waits_le (l : Link ρ W) : waits l ≤ 1 := by unfold waits; split_ifs <;> simp
def Spent {γ : Type} (s : Above ρ W) (room : Room) (l : Link ρ W) (r : (γ × Link ρ W × List (Note (Gs ρ W))) × Above ρ W) : Prop :=
  let n := r.1.2.2.countP (· matches .commit)
  filled r.2.cells + waits r.1.2.1 ≤ filled s.cells + waits l + n ∧ (n = 0 ∨ n = 1 ∧ room.commit)
theorem spent_same {γ : Type} {s s' : Above ρ W} {room l l'} {y : γ} {ns} (e : s'.cells = s.cells) (w : waits l' ≤ waits l)
    (n : ns.countP (· matches .commit) = 0) : Spent s room l ((y, l', ns), s') := by
  refine ⟨?_, Or.inl n⟩
  dsimp only; rw [e, n]; simpa using add_le_add_right w _
theorem waits_none (o : Option Dig) : waits (⟨o, none⟩ : Link ρ W) = 0 := by simp [waits]
theorem waits_gone (l : Link ρ W) : waits ({ l with other := none } : Link ρ W) ≤ waits l := by rw [waits_none]; exact bot_le
theorem spent_request (g i k s room x l) : Leaves (Spent s room l) (request (ρ := ρ) (W := W) g i k s room x l) := by
  have same {γ : Type} (y : γ) : Spent s room l ((y, l, []), s) := spent_same rfl le_rfl rfl
  have gone {γ : Type} (y : γ) (s' : Above ρ W) (e : s'.cells = s.cells) : Spent s room l ((y, { l with other := none }, []), s') :=
    spent_same e (waits_gone l) rfl
  cases x with
  | offer =>
    rw [request]
    exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => spent_same rfl le_rfl rfl) fun _ => same _
  | commit u salt =>
    rw [request]
    refine leaves_ite (fun h => leaves_any _ fun _ => leaves_elim ⟨?_, Or.inr ⟨rfl, h.2⟩⟩ fun _ =>
      leaves_any _ fun _ => leaves_any _ fun _ => ⟨?_, Or.inr ⟨rfl, h.2⟩⟩) fun _ => same _
    · exact le_self_add
    · exact (add_le_add_right (waits_le _) _).trans (add_le_add_left le_self_add _)
  | reveal u S cms sealed hds ctx M =>
    rw [request]
    split
    · next a e =>
      refine leaves_ite (fun _ => leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
        leaves_ite (fun _ => ?_) fun _ => gone _ _ rfl) fun _ => gone _ _ rfl) fun _ => same _
      extract_lets n jp
      have hj : ∀ s' : Above ρ W, s'.cells = s.cells → Leaves (Spent s room l) (jp s') := fun s' c =>
        leaves_any _ fun _ => leaves_any _ fun _ => leaves_elim (gone _ _ c) fun _ => leaves_any _ fun _ => by
          refine ⟨?_, Or.inl rfl⟩
          have w : waits l = 1 := if_pos ⟨a, e⟩
          have w' : ∀ o b y, waits (⟨o, some (b, some y)⟩ : Link ρ W) = 0 := fun _ _ _ => by simp [waits]
          dsimp only; rw [w, w', c, add_zero]
          exact (filled_update _ _ _).trans le_self_add
      exact leaves_ite (fun _ => hj _ rfl) fun _ => leaves_any _ fun _ => hj _ rfl
    · exact same _
  | sign u sd =>
    rw [request]
    split
    · refine leaves_ite (fun _ => leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ => leaves_ite (fun _ =>
        leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_elim (gone _ _ rfl) fun _ =>
          leaves_any _ fun _ => spent_same rfl (waits_gone l) rfl) fun _ => gone _ _ rfl) fun _ => gone _ _ rfl) fun _ => same _
    · exact same _
def waiting (links : Fin ρ.n × ℕ × ℕ → Link ρ W) : Set (Fin ρ.n × ℕ × ℕ) := {x | ∃ a, (links x).other = some (a, none)}
theorem waiting_eq (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (x) :
    (waiting links).encard = (waiting links \ {x}).encard + waits (links x) := by
  unfold waits
  split_ifs with h
  · exact (Set.encard_sdiff_singleton_add_one (s := waiting links) (a := x) h).symm
  · rw [Set.sdiff_singleton_eq_self (s := waiting links) (a := x) h, add_zero]
theorem waiting_update (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (x l) : waiting (update links x l) \ {x} = waiting links \ {x} := by
  ext y
  by_cases e : y = x
  · simp [e]
  · simp [waiting, e]
def Capped (s : Above ρ W) : Prop := filled s.cells + (waiting s.links).encard ≤ commits s.log ∧ commits s.log ≤ W.qC
theorem capped_host (C' : PieceSet (Gs ρ W)) (x s) (h : Capped s) : Leaves (fun r => Capped r.2) (host C' x s) := by
  cases x with
  | request i l free x =>
    rw [host]
    split
    · next g k _ _ =>
      refine leaves_bind (spent_request g i k s _ x _) fun r hr => ?_
      obtain ⟨h1, h2⟩ := hr
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [commits_append_above, waiting_eq _ (i, l), waiting_update, update_self, Nat.cast_add]
        have h0 := h.1
        rw [waiting_eq _ (i, l)] at h0
        calc _ = (filled r.2.cells + waits r.1.2.1) + (waiting s.links \ {(i, l)}).encard := by ring
          _ ≤ _ := add_le_add_left h1 _
          _ = (r.1.2.2.countP (· matches .commit) : ℕ∞) + (filled s.cells + ((waiting s.links \ {(i, l)}).encard + waits (s.links (i, l)))) := by ring
          _ ≤ _ := add_le_add_right h0 _
      · dsimp only
        rw [commits_append_above]
        rcases h2 with e | ⟨e, c⟩
        · rw [e, zero_add]; exact h.2
        · rw [e]; dsimp only at c; rw [room_commit_above] at c; have := of_decide_eq_true c; omega
    · exact h
  | deal img => exact leaves_map _ fun r => by cases r <;> exact h
  | load i E k => exact leaves_map _ fun r => by cases r <;> exact h
  | name gid vs =>
    show Capped _
    split
    · split_ifs <;> exact h
    · exact h
  | _ => exact leaves_map _ fun _ => h
theorem calls_host {c : Sums.Call ρ W ⊕ Low ρ W → Bool} {a b : ℕ} (hf : ∀ y, Law.Calls c (fips y) a)
    (hs : ∀ z, Law.Calls c (side z) a) (hb : ∀ x, ¬ x.isOra → Law.Calls c (box x) b) (C' : PieceSet (Gs ρ W)) (x s) (o : ¬ isOra x) :
    Law.Calls c (host C' x s) (a * work ρ + 2 * b) := by
  cases x with
  | s x => exact absurd rfl o
  | f y => exact absurd rfl o
  | request i l free x =>
    rw [host]
    split
    · exact Law.calls_map.2 (calls_request hf hs hb _ _ _ _ _ _ _)
    · exact calls_pure _
  | name gid vs => exact calls_pure _
  | _ => exact Law.calls_map.2 (Law.calls_mono (hb _ (by simp [Sums.Call.isOra])) (by omega))
theorem steps_toSums {c : Sums.Call ρ W ⊕ Low ρ W → Bool} {a b w : ℕ} (hf : ∀ y, Law.Calls c (fips y) a)
    (hs : ∀ z, Law.Calls c (side z) a) (hb : ∀ x, ¬ x.isOra → Law.Calls c (box x) b) (e : a * work ρ + 2 * b = w)
    (C' : PieceSet (Gs ρ W)) : (toSums C').Steps isOra c Capped w where
  first i := spends_of (P := fun y : _ × Above ρ W => Capped y.2) (Law.calls_map.2 (calls_sample _))
    (leaves_map _ fun _ => by simp [Capped, filled, waiting, commits])
  host x s o h := spends_of (P := fun y : _ × Above ρ W => Capped y.2) (e ▸ calls_host hf hs hb C' x s o) (capped_host C' x s h)
  last _ _ _ := calls_pure _
theorem shape : Shape := fun ρ W C' => by
  refine ⟨⟨fun s x o => ?_, fun t x k o => ?_⟩, Capped, fun s h => le_self_add.trans (h.1.trans (Nat.cast_le.2 h.2)),
    steps_toSums (a := 1) (b := 0) (fun _ => calls_one _) (fun _ => calls_one _) (fun x o => calls_call _ (by show x.isOra.toNat ≤ 0; simp [o])) (by omega) C',
    steps_toSums (a := 1) (b := 0) (fun _ => calls_one _) (fun _ => calls_one _) (fun x o => calls_call _ (by show x.isOra.toNat ≤ 0; simp [o])) (by omega) C',
    steps_toSums (a := 0) (b := 1) (fun _ => calls_call _ le_rfl) (fun _ => calls_call _ le_rfl) (fun x _ => calls_one _) (by omega) C'⟩
  · cases x <;> first | rfl | cases o
  · cases x with
    | s x =>
      refine weigh_mono (n := 1 + 1) ?_ (le_max_right _ _)
      cases x with
      | commit gid i sd =>
        show Weigh _ _ ((t ((gid, i), sd)).elim _ _) _
        cases t ((gid, i), sd) with
        | none => exact weigh_bind (weigh_side _ le_rfl) fun _ => weigh_map _ (weigh_side _ le_rfl)
        | some v => trivial
      | _ => exact weigh_side _ (by omega)
    | f y => exact weigh_below rfl (le_max_left _ _)
    | _ => cases o
end Rime.BoundSessions.Share
