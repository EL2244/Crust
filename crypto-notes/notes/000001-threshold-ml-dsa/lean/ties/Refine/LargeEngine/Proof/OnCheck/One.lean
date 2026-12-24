import Refine.LargeEngine.Proof.OnCheck.Kept
import Refine.LargeEngine.Proof.OnSide
import Refine.LargeEngine.Proof.CheckLawful
/-! # The part for one ring -/
noncomputable section
namespace Refine.LargeEngine.Checks
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open seed_engine (Abort)
open Common (Bytes)

/-- The plan is finished, all points stand, and the rank is that of a holder. -/
structure Ground (P : Plan) (d : Slice base.Data) (pts : List Vector) (me : Usize) : Prop where
  formed : Formed P
  data : AreData d.val pts
  stands : Stands P pts
  rank : me.val < P.terms.n.val
/-- The role belongs to a test with rows. -/
def Placed (P : Plan) (r : Role) : Prop := r.test ∈ withRows P ∧ r.ring = (testAt P r.test).ring

variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me : Usize} {x : check.One} {r : Role}

theorem four {me : ℕ} (h : IsRole P me x r) :
    (∃ y S, x = .Bit y ∧ r = ⟨.Bit, y.test.val, S⟩ ∧ IsSide readBit P me y.test.val y S) ∨
    (∃ y S, x = .Small y ∧ r = ⟨.Small, y.test.val, S⟩ ∧ IsSide (readPower .Small .U32) P me y.test.val y S) ∨
    (∃ y S, x = .Wide y ∧ r = ⟨.Wide, y.test.val, S⟩ ∧ IsSide (readPower .Wide .U64) P me y.test.val y S) ∨
    ∃ y S, x = .Q y ∧ r = ⟨.Q, y.test.val, S⟩ ∧ IsSide readQ P me y.test.val y S := by
  rcases x with y | y | y | y <;> rcases r with ⟨_ | _ | _ | _ | _, t, S⟩ <;> try exact False.elim h
  all_goals obtain rfl : y.test.val = t := IsSide.names h |>.1
  exacts [.inl ⟨y, S, rfl, rfl, h⟩, .inr (.inl ⟨y, S, rfl, rfl, h⟩), .inr (.inr (.inl ⟨y, S, rfl, rfl, h⟩)), .inr (.inr (.inr ⟨y, S, rfl, rfl, h⟩))]
theorem test_at {i : Usize} (h : i.val < P.tests.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Test) P.tests i ⦃ t => t = testAt P i.val ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec _ i (by scalar_tac)) fun t e => by rw [e, testAt, List.getD_eq_getElem _ _ h]
theorem one_levels {me : ℕ} (h : IsRole P me x r) : check.One.levels x ⦃ n => n.val = (layout P.steps.val r.ring).blocks.length ⦄ := by
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact (spec_ok _).2 (by rw [← h.names.2.2.2.2.2.2]; simp [nats])

variable [W : Fact Words64] (c : Ground P d pts me)
include c
theorem one_new {i : Usize} (hi : i.val ∈ withRows P) (g : Array U8 64#usize) (without : U64) {S}
    (e : Sided.start P pts me.val (testAt P i.val).ring i.val (bytes g.val) = some S) :
    check.One.new P d i me g without ⦃ y => IsRole P me.val y ⟨_, i.val, S⟩ ∧ Staged P S 0 False ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  obtain ⟨lt, some⟩ := mem_rows.1 hi
  obtain ⟨R, eR⟩ := Option.isSome_iff_exists.1 some
  have ok := (c.formed.tests _ (test_mem lt)).2
  rw [eR] at ok
  have huge := ok.1
  clear ok
  unfold check.One.new
  refine spec_bind (test_at lt) ?_
  rintro _ rfl
  generalize eρ : (testAt P i.val).ring = ρ at S e huge ⊢
  cases ρ
  case Huge => exact absurd rfl huge
  all_goals exact spec_bind ((onSide_holds _ _ _ P d pts me i c.formed c.data c.stands c.rank hi eρ).1 g without S e) fun y p => (spec_ok _).2 p

variable (h : IsRole P me.val x r) (k : Placed P r) {l : Usize} {sent : Prop} (s : Staged P r.state l.val sent)
include h k s
theorem one_level (hl : HasLevel P l.val r) : check.One.level x P d l ⦃ a x' => let y := r.state.level P pts me.val r.test l.val
    IsData a (some (r.ring, y.1)) ∧ IsRole P me.val x' { r with state := y.2 } ∧ Staged P y.2 l.val True ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact spec_bind (((onSide_holds _ _ _ P d pts me y.test c.formed c.data c.stands c.rank k.1 k.2.symm).2 y S l sent h s).1 hl)
      fun ⟨_, _⟩ p => (spec_ok _).2 p
theorem one_take (hl : HasLevel P l.val r) (hs : sent) {a : base.Data} {v : Vector} {g : Array U8 64#usize} {z} (ha : IsData a v)
    (hv : Sized v r.ring 1 (degreeOf r.ring * (2 * (layout P.steps.val r.ring).blocks[l.val]! - 2)))
    (e : r.state.takeLevel P pts me.val l.val v.grid (bytes g.val) = some z) : check.One.take_level x P d l a g ⦃ b x' =>
      b = z.1 ∧ IsRole P me.val x' { r with state := z.2 } ∧ Staged P z.2 (l.val + 1) False ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact spec_bind (((onSide_holds _ _ _ P d pts me y.test c.formed c.data c.stands c.rank k.1 k.2.symm).2 y S l sent h s).2.1 hl hs a v g z ha hv e)
      fun ⟨_, _⟩ p => (spec_ok _).2 p
theorem one_form {g : Array U8 64#usize} {z} (e : formOf P pts me.val r.ring r.test (bytes g.val) = some z) :
    check.One.form x P d g ⦃ a x' => IsData a (some (r.ring, z)) ∧ IsRole P me.val x' r ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact spec_bind (((onSide_holds _ _ _ P d pts me y.test c.formed c.data c.stands c.rank k.1 k.2.symm).2 y S l sent h s).2.2.1 g z e)
      fun ⟨_, _⟩ p => (spec_ok _).2 p
theorem one_open : check.One.open x ⦃ a => IsData a (some (r.ring, r.state.opened)) ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact ((onSide_holds _ _ _ P d pts me y.test c.formed c.data c.stands c.rank k.1 k.2.symm).2 y S l sent h s).2.2.2.1
theorem one_blind {a : base.Data} {v : Vector} (ha : IsData a v) (hv : Sized v r.ring (P.terms.slots.val * coords r.ring) (degreeOf r.ring)) :
    check.One.blind x P d a ⦃ b x' => IsData b (some (r.ring, r.state.blind P pts me.val r.test v.grid)) ∧ IsRole P me.val x' r ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact spec_bind (((onSide_holds _ _ _ P d pts me y.test c.formed c.data c.stands c.rank k.1 k.2.symm).2 y S l sent h s).2.2.2.2.1 a v ha hv)
      fun ⟨_, _⟩ p => (spec_ok _).2 p
theorem one_passes {a b : base.Data} {v w : Vector} (ha : IsData a v) (hv : Sized v r.ring (coords r.ring) (degreeOf r.ring / coords r.ring))
    (hb : IsData b w) (hw : Sized w r.ring 1 (degreeOf r.ring)) : check.One.passes x a b ⦃ o => (o = true ↔ Passes r.ring v.grid w.grid) ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := checkLawful_holds W.out
  rcases four h with ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ | ⟨y, S, rfl, rfl, h⟩ <;>
    exact ((onSide_holds _ _ _ P d pts me y.test c.formed c.data c.stands c.rank k.1 k.2.symm).2 y S l sent h s).2.2.2.2.2 a v b w ha hv hb hw

end Refine.LargeEngine.Checks
