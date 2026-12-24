import TraceInstance
/-! Four nullifier checks of Theorem 1, dropped one at a time. Each time a double spend passes, at the parameters of section 11. -/
namespace GenerationalTrace
open LedgerInvariants Generational

/-- the test c ≥ A_k, the second table slot, the life of an anchor, and the lookup of C3 -/
inductive Rule | horizon | slot | anchor | window
deriving DecidableEq

/-- `GValid` without rule r -/
structure Without {K : Type} (P : Params K) (Γ : GP K) (r : Rule) (s : L K) (E : List (Entry K)) (Tb : List (Tab K)) (g : Seg K) (k h : ℕ)
    (A : ℕ → ℕ) : Prop extends VCore P s g where
  isA : ∀ j ≤ k, IsA Γ j h (A j)
  inTree : match g.inst with | .pos p => P.ht p ≤ h | .gen _ => g.c ≤ h
  class_ok : (r ≠ .horizon → A k ≤ g.c) ∧ g.st.fl ≤ k
  slots : ∀ j, g.st.fl ≤ j → j < k → ∃ c1, Slot Γ Tb (kk g.mk' g.st) j (A j) g.c c1 ∧
    (r ≠ .slot → ∃ c2, Slot Γ Tb (kk g.mk' g.st) j (A j) c1 c2)
  anc : (r ≠ .anchor → s.e ≤ h + Γ.G) ∧ h < s.e
  win : r ≠ .window → ∀ x ∈ E, Retained Γ s.e x → A k ≤ x.h → x.nf ≠ Γ.nf (kk g.mk' g.st)

/-- A valid segment passes each weaker test, and two different weaker tests together give validity back. -/
theorem valid_iff {K : Type} {P : Params K} {Γ r r' s E Tb g k h A} (ne : r ≠ r') :
    GValid P Γ s E Tb g k h A ↔ Without P Γ r s E Tb g k h A ∧ Without P Γ r' s E Tb g k h A := by
  have of : ∀ r, GValid P Γ s E Tb g k h A → Without P Γ r s E Tb g k h A := fun r V =>
    ⟨V.toVCore, V.isA, V.inTree, ⟨fun _ => V.class_ok.1, V.class_ok.2⟩,
      fun j a b => have ⟨c1, c2, x, y⟩ := V.slots j a b; ⟨c1, x, fun _ => ⟨c2, y⟩⟩, ⟨fun _ => V.anc.1, V.anc.2⟩, fun _ => V.win⟩
  refine ⟨fun V => ⟨of r V, of r' V⟩, fun ⟨W, W'⟩ => ?_⟩
  have or : ∀ x, r ≠ x ∨ r' ≠ x := fun x => not_and_or.1 fun e => ne (e.1.trans e.2.symm)
  refine ⟨W.toVCore, W.isA, W.inTree, ⟨(or _).elim W.class_ok.1 W'.class_ok.1, W.class_ok.2⟩, fun j a b => ?_,
    ⟨(or _).elim W.anc.1 W'.anc.1, W.anc.2⟩, (or _).elim W.win W'.win⟩
  obtain ⟨c1, x, y⟩ := W.slots j a b
  obtain ⟨c1', x', y'⟩ := W'.slots j a b
  exact (or .slot).elim (fun n => (y n).elim fun c2 z => ⟨c1, c2, x, z⟩) fun n => (y' n).elim fun c2 z => ⟨c1', c2, x', z⟩

/-- the opening of the account, placed in block t -/
def gAt (t : ℕ) : Seg D := { g1 with ps := pos t 0, Q := {pos t 1} }
def first : L D := apply (wait s0 4101) (gAt 4101)
def E2 := [entry Γ0 (gAt 4101) 0 4100]
def T2 (t Pd : ℕ) : Tab D := ⟨0, Pd, 4096 * Pd, 4096 * Pd + 4096,
  {u | ∃ x ∈ E2, Retained Γ0 t x ∧ x.k = 0 ∧ per Γ0 0 x.h = Pd ∧ u = Γ0.key x.lab x.nf}⟩
theorem gticks {s E Tb} (h : GReach P0 Γ0 s E Tb) : ∀ n, GReach P0 Γ0 (wait s n) E Tb
  | 0 => h
  | n+1 => .tick (gticks h n)
theorem core {s : L D} {t} (h : pos t 0 ∉ s.dom ∧ pos t 1 ∉ s.dom) : VCore P0 s (gAt t) :=
  ⟨⟨rfl, ⟨Λ0.made0.2, rfl⟩, rfl, rfl, rfl⟩, ⟨Λ0.made0.1, rfl⟩, by simp [gAt, g1], rfl, by simp [gAt, g1, st1], rfl, rfl,
    by simpa [gAt, pos] using h⟩
theorem isA0 {h} (hh : h < 8192) : ∀ j ≤ 0, IsA Γ0 j h 0 := fun j hj x => by
  obtain rfl : j = 0 := by omega
  simp only [per0]; omega
/-- The account opens in block 4,101, in the second period of class 0. -/
theorem opened : GReach P0 Γ0 first E2 [] :=
  .seg (gAt 4101) 0 4100 (fun _ => 0) (gticks (.init _) 4101)
    ⟨core (by simp [wait, s0]), isA0 (by omega), Nat.zero_le _, ⟨le_rfl, le_rfl⟩, by simp, by decide, by simp⟩
def late : L D := wait (wait (wait first 4091) 4096) 2048
/-- In block 14,336 both tables stand, and the entry is no longer retained. -/
theorem waited : GReach P0 Γ0 late E2 [T2 12288 1, T2 8192 0] :=
  gticks (.table 0 1 _ _ (gticks (.table 0 0 _ _ (gticks opened 4091) (per0 _) (span 0)) 4096) (per0 _) (span 1)) 2048
theorem dropped : ∀ x ∈ E2, ¬ Retained Γ0 late.e x := List.forall_mem_singleton.2 fun z => by
  have z : per Γ0 0 12288 ≤ per Γ0 0 4100 + 1 := z
  simp only [per0] at z; omega

/-- Without any one of the four checks, the account's genesis is consumed a second time. -/
theorem rule_needed (r : Rule) : ∃ s E Tb g k h A, GReach P0 Γ0 s E Tb ∧ Without P0 Γ0 r s E Tb g k h A ∧ ¬ (apply s g).spent.Nodup := by
  have c : VCore P0 late (gAt 14336) := core (by simp [late, first, wait, apply, gAt, s0, pos])
  have w := fun (_ : r ≠ .window) (a : ℕ) x m (z : Retained Γ0 late.e x) (_ : a ≤ x.h) => (dropped x m z).elim (C := x.nf ≠ Γ0.nf (kk (gAt 14336).mk' (gAt 14336).st))
  have a0 : IsA Γ0 0 14335 8192 := fun x => by simp only [per0]; omega
  cases r with
  | horizon => exact ⟨_, _, _, _, 0, 14335, fun _ => 8192, waited, ⟨c, fun j hj => Nat.le_zero.1 hj ▸ a0, Nat.zero_le _,
      ⟨fun n => absurd rfl n, le_rfl⟩, by simp, by decide, fun n => w n _⟩, fun d => (List.nodup_cons.1 d).1 (.head _)⟩
  | slot =>
    refine ⟨_, _, _, _, 1, 14335, fun j => if j = 0 then 8192 else 0, waited, ⟨c, fun j hj => ?_, Nat.zero_le _,
      ⟨fun _ => le_rfl, Nat.zero_le _⟩, fun j _ hj => ?_, by decide, fun n => w n _⟩, fun d => (List.nodup_cons.1 d).1 (.head _)⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact a0
      · intro x; simp [per1]
    · obtain rfl : j = 0 := by omega
      refine ⟨4096, .inr ⟨by decide, T2 8192 0, by simp, rfl, by decide, by decide, ?_, rfl⟩, fun n => absurd rfl n⟩
      rintro ⟨x, hx, -, -, e, -⟩
      rw [List.mem_singleton.1 hx, per0] at e; revert e; decide
  | anchor => exact ⟨_, _, _, _, 0, 4100, fun _ => 0, waited, ⟨c, isA0 (by omega), Nat.zero_le _, ⟨fun _ => le_rfl, le_rfl⟩, by simp,
      ⟨fun n => absurd rfl n, by decide⟩, fun n => w n _⟩, fun d => (List.nodup_cons.1 d).1 (.head _)⟩
  | window => exact ⟨_, _, _, gAt 4102, 0, 4100, fun _ => 0, gticks opened 1, ⟨core (by simp [first, wait, apply, gAt, s0, pos]),
      isA0 (by omega), Nat.zero_le _, ⟨fun _ => le_rfl, le_rfl⟩, by simp, by decide, fun n => absurd rfl n⟩, fun d => (List.nodup_cons.1 d).1 (.head _)⟩
#print axioms valid_iff
#print axioms rule_needed
end GenerationalTrace
