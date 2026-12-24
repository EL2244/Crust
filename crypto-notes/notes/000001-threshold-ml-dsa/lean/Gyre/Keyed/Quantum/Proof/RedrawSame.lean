import Gyre.Keyed.Quantum.Proof.RedrawCode
import Common.Threshold.Proof.Simulate
/-! # Moves outside dealing keep the batches

A move other than a dealing keeps the party and the batch of each process, and a new process has no batch. So such a move deals
nowhere, and the addresses that have dealt stay the same. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α : Type}

/-- Each process keeps its party and batch, and each new one has no batch. -/
structure Same (t t' : State p π) : Prop where
  keep : ∀ (n : ℕ) (x : Proc p π), t.procs[n]? = some x → ∃ y : Proc p π, t'.procs[n]? = some y ∧ y.party = x.party ∧ y.batch = x.batch
  new : ∀ (n : ℕ) (y : Proc p π), t'.procs[n]? = some y → t.procs[n]? = none → y.batch = none
theorem Same.refl (t : State p π) : Same t t := ⟨fun _ x h => ⟨x, h, rfl, rfl⟩, fun _ _ h h' => by rw [h] at h'; cases h'⟩
theorem Same.procs {t t' : State p π} (h : t'.procs = t.procs) : Same t t' := by
  refine ⟨fun n x hx => ⟨x, by rw [h]; exact hx, rfl, rfl⟩, fun n y hy hn => ?_⟩
  rw [h] at hy; rw [hy] at hn; cases hn
theorem Same.set {t t' : State p π} {n : ℕ} {x y : Proc p π} (hx : t.procs[n]? = some x) (hp : y.party = x.party) (hb : y.batch = x.batch)
    (h : t'.procs = t.procs.set n y) : Same t t' := by
  refine ⟨fun k w hw => ?_, fun k w hw hk => ?_⟩
  · rw [h, List.getElem?_set]
    by_cases e : n = k
    · subst e; rw [hx] at hw; cases hw; exact ⟨y, by simp [(List.getElem?_eq_some_iff.1 hx).1], hp, hb⟩
    · rw [if_neg e]; exact ⟨w, hw, rfl, rfl⟩
  · rw [h, List.getElem?_set] at hw
    by_cases e : n = k
    · subst e; rw [hx] at hk; cases hk
    · rw [if_neg e, hk] at hw; cases hw
theorem Same.append {t t' : State p π} {y : Proc p π} (hy : y.batch = none) (h : t'.procs = t.procs ++ [y]) : Same t t' := by
  refine ⟨fun k w hw => ⟨w, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1]; exact hw, rfl, rfl⟩, fun k w hw hk => ?_⟩
  rw [h] at hw
  rw [List.getElem?_eq_none_iff] at hk
  rw [List.getElem?_append_right hk] at hw
  rcases List.getElem?_eq_some_iff.1 hw with ⟨hl, e⟩
  simp only [List.length_singleton] at hl
  have : k - t.procs.length = 0 := by omega
  simp only [this, List.getElem_singleton] at e
  rw [← e]; exact hy
theorem Same.trans {t t' t'' : State p π} (h : Same t t') (h' : Same t' t'') : Same t t'' := by
  refine ⟨fun n x hx => ?_, fun n y hy hn => ?_⟩
  · obtain ⟨y, hy, e1, e2⟩ := h.keep n x hx
    obtain ⟨w, hw, f1, f2⟩ := h'.keep n y hy
    exact ⟨w, hw, f1.trans e1, f2.trans e2⟩
  · cases e : t'.procs[n]? with
    | none => exact h'.new n y hy e
    | some w =>
      obtain ⟨v, hv, -, f2⟩ := h'.keep n w e
      rw [hy] at hv; cases hv; rw [f2]; exact h.new n w e hn
/-- The addresses that have dealt stay the same. -/
theorem Same.dealt {t t' : State p π} (h : Same t t') (sid : Digest) (i : Party p) : Dealt t' sid i ↔ Dealt t sid i := by
  constructor
  · rintro ⟨y, hy, hp, hb⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
    cases e : t.procs[n]? with
    | none => rw [h.new n _ (List.getElem?_eq_getElem hn) e] at hb; cases hb
    | some x =>
      obtain ⟨y', hy', e1, e2⟩ := h.keep n x e
      rw [List.getElem?_eq_getElem hn] at hy'; cases hy'
      exact ⟨x, List.mem_of_getElem? e, e1 ▸ hp, e2 ▸ hb⟩
  · rintro ⟨x, hx, hp, hb⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, e1, e2⟩ := h.keep n _ (List.getElem?_eq_getElem hn)
    exact ⟨y, List.mem_of_getElem? hy, e1.trans hp, by rw [e2]; exact hb⟩

/-- The process keeps its party and batch. -/
def KP (x y : Proc p π) : Prop := y.party = x.party ∧ y.batch = x.batch
theorem leaves_any {Q : Type} {R : Q → Type} {β : Type} (c : Prog Q R β) : Leaves (fun _ => True) c := Leaves.of_forall (fun _ => trivial) c
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem kp_test (c : Record p π) (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) (sg : Sigs p π) (a : Party p → Option (π.kem.CT × Key)) :
    Leaves (fun r => KP x r.2) (test enc mat c x b D h w sg a) := by
  unfold test
  refine Leaves.bind (leaves_any _) fun v _ => ?_
  try dsimp only
  split
  · exact ⟨rfl, rfl⟩
  refine Leaves.bind (leaves_any _) fun o _ => ?_
  obtain ⟨ok, γ⟩ := o
  try dsimp only
  split
  · exact ⟨rfl, rfl⟩
  refine Leaves.bind (leaves_any _) fun keys _ => ?_
  try dsimp only
  split
  · exact Leaves.bind (leaves_any _) fun _ _ => ⟨rfl, rfl⟩
  refine Leaves.bind (leaves_any _) fun _ _ => ?_
  split
  · split
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)
  · exact ⟨rfl, rfl⟩

theorem Same.mark {t t' : State p π} (h : Same t t') (c : Prop) [Decidable c] (f : List (Job × Digest × Digest × ℕ)) :
    Same t (if c then { t' with first := f } else t') := by
  split
  · exact h.trans (Same.procs rfl)
  · exact h
theorem sm_step (c₀ : Record p π) {n : ℕ} {x : Proc p π} (b : Batch p π) (mv : Move p π) {t : State p π} (hx : t.procs[n]? = some x) :
    Leaves (fun r => Same t r.2) (step enc mat Γ H E c₀ n x b mv t) := by
  have put (y : Proc p π) (hy : KP x y) : Same t { t with procs := t.procs.set n y } := Same.set hx hy.1 hy.2 rfl
  have mk (y : Proc p π) (hy : KP x y) (c : Prop) [Decidable c] (f : List (Job × Digest × Digest × ℕ)) :
      Same t (if c then { t with procs := t.procs.set n y, first := f } else { t with procs := t.procs.set n y }) :=
    (put y hy).mark c f
  unfold step
  generalize place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Same.refl t
      · exact Leaves.bind (leaves_any _) fun _ _ => Same.refl t
    · exact Same.refl t
  · split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => Same.refl t) _)
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Same.refl t
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl⟩) _)
  · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Same.refl t
  · split
    · exact Same.refl t
    · exact Leaves.map _ ((kp_test enc mat ..).mono fun r h => put _ h)
  split
  swap
  · exact Same.refl t
  split
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · split
      · exact Same.refl t
      exact Leaves.bind (leaves_any _) fun _ _ => Same.refl t
    · exact Same.refl t
  · split
    · split
      · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl⟩) _))
      · exact Same.refl t
    · exact Same.refl t
  · split
    · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl⟩) _))
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl⟩) _)
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl⟩) _))
      · exact Same.refl t
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · split
      · exact Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => by exact put _ ⟨rfl, rfl⟩) _))
      · exact Same.refl t
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · exact Leaves.bind (leaves_any _) fun _ _ => by
        show Same t _
        dsimp only
        split
        · exact (put { x with said := _ :: x.said } ⟨rfl, rfl⟩).trans (Same.procs rfl)
        · exact put _ ⟨rfl, rfl⟩
    · exact Leaves.bind (P := fun y => KP x y) (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)) fun y hy => by
        show Same t _
        dsimp only
        split
        · exact (put y hy).trans (Same.procs rfl)
        · exact put y hy
    · exact Same.refl t
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    split
    · refine Leaves.bind (leaves_any _) fun _ _ => ?_
      split
      · exact Same.refl t
      refine Leaves.bind (P := fun y => KP x y) (Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, rfl⟩) _)) fun y hy => ?_
      split
      · exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => (put y hy).trans (Same.procs rfl)
      · exact put y hy
    · exact Same.refl t
  · exact Same.refl t

theorem leaves_elim {Q : Type} {R : Q → Type} {γ β : Type} {P : β → Prop} (o : Option γ) {a : Prog Q R β} {f : γ → Prog Q R β}
    (ha : Leaves P a) (hf : ∀ c, Leaves P (f c)) : Leaves P (o.elim a f) := by
  cases o
  · exact ha
  · exact hf _
theorem sm_drive (keys : Public p.N π) (mv : Move p π) (t : State p π)
    (hmv : ∀ n M a o, mv = .deal n M a o → t.record = none ∨ t.procs[n]? = none) :
    Leaves (fun r => Same t r.2) (drive enc mat Γ H E keys mv t) := by
  unfold drive
  split
  · split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact Same.procs rfl) _)
    · exact Same.refl t
  · split
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by exact Same.procs rfl) _)
    · exact Same.refl t
  · exact Leaves.map _ (Leaves.of_forall (fun _ => Same.refl t) _)
  · exact leaves_elim _ (Same.refl t) fun _ => Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Same.procs rfl
  · refine Leaves.bind (leaves_any _) fun _ _ => ?_
    try dsimp only
    split
    · split
      · exact Same.procs rfl
      refine Leaves.bind (leaves_any _) fun td _ => ?_
      exact Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ => Leaves.bind (leaves_any _) fun _ _ =>
        Same.append rfl rfl
    · exact Same.procs rfl
  · exact Same.refl t
  · rename_i n mm x e1
    have hx : t.procs[n]? = some x := by simpa [Move.proc] using e1
    split
    · exact Leaves.map _ (Leaves.of_forall (fun d => by exact Same.set hx (y := { x with approved := some d }) rfl rfl rfl) _)
    · exact Same.refl t
  · rename_i n M a o c x e1 e2
    rcases hmv n M a o rfl with e | e
    · simp [e] at e1
    · simp [Move.proc, e] at e2
  · exact leaves_elim _ (Same.refl t) fun b => sm_step enc mat Γ H E _ b _ (by assumption)
  · exact Same.refl t
theorem sieve_leaves (m : Mem p π) (mv : Move p π) :
    Leaves (fun mv' => ∀ n M a o, mv' = .deal n M a o → mv = .deal n M a o) (sieve Γ H E m mv) := by
  unfold sieve
  split
  · split
    · split
      · exact fun _ _ _ _ e => e
      · split
        · exact Leaves.map _ (Leaves.of_forall (fun _ _ _ _ _ e => by cases e) _)
        · exact Leaves.map _ (Leaves.of_forall (fun _ _ _ _ _ e => by cases e) _)
        · exact Leaves.map _ (Leaves.of_forall (fun _ _ _ _ _ e => by cases e) _)
        · exact fun _ _ _ _ e => e
    · exact fun _ _ _ _ e => e
  · exact fun _ _ _ _ e => e
end Gyre.Keyed.Typed.Lifted
