import Refine.LargeEngine.Proof.Run.Stages
import Refine.LargeEngine.Proof.Run.Gather
/-! The parts of a reply that change no point: public values, the sum of MACs, notes and lists. -/
noncomputable section
namespace Refine.LargeEngine.Reply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof

theorem matches_cases {α β : Type} {R : α → β → Prop} {o : core.result.Result α Abort} {y : Except Abort β} (h : Matches R o y) :
    (∃ a b, o = .Ok a ∧ y = .ok b ∧ R a b) ∨ ∃ e, o = .Err e ∧ y = .error e := by
  rcases o with a | e <;> rcases y with e' | b
  exacts [h.elim, .inl ⟨a, b, rfl, rfl, h⟩, .inr ⟨e, rfl, congrArg _ (Eq.symm h)⟩, h.elim]
theorem ok_bind {α β : Type} (a : α) (f : α → Except Abort β) : Except.ok a >>= f = f a := rfl
theorem error_bind {α β : Type} (e : Abort) (f : α → Except Abort β) : Except.error e >>= f = .error e := rfl
theorem snoc₂ {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {x : α} {y : β} (h : List.Forall₂ R a b) (p : R x y) :
    List.Forall₂ R (a ++ [x]) (b ++ [y]) := List.rel_append h (.cons p .nil)
theorem width (ρ : Ring) {i : Usize} (h : i.val = bitsOf ρ) : Width ρ i.val := by rw [h]; cases ρ <;> simp [Width, bitsOf]

/-! ## Public values -/
/-- The public values of one test with rows. -/
def shownBy (P : Plan) (σ : Stage) (x : Ring × program.Rows) : List (Ring × ℕ × ℕ) := match σ with
  | .Level l => if l.val < x.2.blocks.val.length then [(x.1, 1, degreeOf x.1 * (2 * (nats x.2.blocks.val)[l.val]! - 2))] else []
  | .Form => [(x.1, P.terms.slots.val * coords x.1, degreeOf x.1)]
  | .Blind => [(x.1, 1, degreeOf x.1)]
  | _ => []
theorem shown_eq (P : Plan) (σ : Stage) : shown P σ = (rowsIn P).flatMap (shownBy P σ) := by
  unfold shown rowsIn
  induction P.tests.val with
  | nil => rfl
  | cons T l ih => rw [List.flatMap_cons, ih]; cases e : T.rows <;> simp [e]; cases σ <;> simp [shownBy]
theorem rowsIn_le {P : Plan} (h : Formed P) : (rowsIn P).length ≤ 5 := (List.length_filterMap_le ..).trans (tests_le h)
theorem ring_sizes (ρ : Ring) : 1 ≤ coords ρ ∧ coords ρ ≤ 8 ∧ degreeOf ρ ≤ 256 := by cases ρ <;> simp [coords, degreeOf]
variable [W : Fact Words64]
theorem shown_ok {P : Plan} (h : Formed P) (σ : Stage) :
    (shown P σ).length ≤ 5 ∧ ∀ y ∈ shown P σ, y.1 ≠ .Huge ∧ y.2.1 < 2 ^ 16 ∧ y.2.2 < 2 ^ 44 := by
  rw [shown_eq]
  refine ⟨?_, fun y hy => ?_⟩
  · rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 1 fun n hn => ?_).trans (by simpa using rowsIn_le h)
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn
    unfold shownBy; split <;> first | (split <;> simp) | simp
  · obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨-, -, -, -, h1, h2⟩ := rowsIn_ok h hx
    have := ring_sizes x.1
    have := Supply.sizes h.terms
    rcases σ with _ | _ | _ | l | _ | _ | _ | _ | _ <;> simp only [shownBy, List.not_mem_nil] at hy
    · split at hy
      · rename_i c
        have : (nats x.2.blocks.val)[l.val]! ≤ 8 := by
          refine ((Build.layouts_holds W.out P x.1 h.toShaped h.mass).2.2.1 _ ?_).2
          rw [← h2, getElem!_pos _ _ (by simpa using c)]; exact List.getElem_mem _
        obtain rfl := List.mem_singleton.1 hy
        exact ⟨h1, by simp, (Nat.mul_le_mul (show _ ≤ 256 by omega) (show _ ≤ 14 by omega)).trans_lt (by norm_num)⟩
      · cases hy
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨h1, (Nat.mul_le_mul (show _ ≤ 256 by omega) (show _ ≤ 8 by omega)).trans_lt (by norm_num), by dsimp only; omega⟩
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨h1, by simp, by dsimp only; omega⟩

theorem read_spec (t : Text) (l : Bits) (ht : Reads t l) (ρ : Ring) (planes count : Usize) (out : alloc.vec.Vec base.Data) (v : List Vector)
    (hρ : ρ ≠ .Huge) (hp : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 44) (ho : AreData out.val v) (hl : out.val.length < 2 ^ 32) :
    run.read t (ρ, planes, count) out ⦃ o t' out' => Matches (fun _ y => Reads t' y.2 ∧ AreData out'.val (v ++ [some (ρ, y.1)])) o
      (takeGrid ρ (bitsOf ρ) planes.val count.val l) ⦄ := by
  have := Build.umax
  cases ρ <;> first | exact absurd rfl hρ | skip
  all_goals
    simp only [run.read]
    step with Calls.Ring.bits_spec as ⟨i, hi⟩
    refine spec_bind (Calls.Text.take_all_spec _ t l ht planes count i (width _ hi) hp hc) ?_
    rintro ⟨o, t'⟩ ⟨h1, -⟩
    rw [hi] at h1
    obtain ⟨x, y, rfl, e, h1, h2⟩ | ⟨z, rfl, e⟩ := matches_cases h1 <;> rw [e]
    · simp only [uncurry_apply_pair, branchOk, bind_tc_ok]
      first | step with Calls.Held.hold_spec onBit as ⟨d, _, hd⟩ | step with Calls.Held.hold_spec onSmall as ⟨d, _, hd⟩
            | step with Calls.Held.hold_spec onWide as ⟨d, _, hd⟩ | step with Calls.Held.hold_spec onQ as ⟨d, _, hd⟩
      step as ⟨out', h3⟩
      exact ⟨h2, h3 ▸ snoc₂ ho ((hd _).2 h1)⟩
    · simp only [uncurry_apply_pair, branchErr, fromErr, bind_tc_ok]
      exact (spec_ok _).2 rfl
/-- One more vector of public values. -/
def readNext (x : List Vector × Bits) (y : Ring × ℕ × ℕ) : Except Abort (List Vector × Bits) :=
  (fun z => (x.1 ++ [some (y.1, z.1)], z.2)) <$> takeGrid y.1 (bitsOf y.1) y.2.1 y.2.2 x.2
theorem read_all_spec (t : Text) (l : Bits) (ht : Reads t l) (sizes : Slice (Ring × Usize × Usize)) (L : List (Ring × ℕ × ℕ))
    (hL : sizes.val.map (fun y => (y.1, y.2.1.val, y.2.2.val)) = L) (h5 : L.length ≤ 5)
    (hy : ∀ y ∈ L, y.1 ≠ .Huge ∧ y.2.1 < 2 ^ 16 ∧ y.2.2 < 2 ^ 44) :
    run.read_all t sizes (alloc.vec.Vec.new _) ⦃ o t' out => Matches (fun _ y => Reads t' y.2 ∧ AreData out.val y.1 ∧
      List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) L y.1) o (L.foldlM readNext ([], l)) ⦄ := by
  have len : L.length = sizes.val.length := by simp [← hL]
  unfold run.read_all run.read_all_loop
  refine exit_loop _ (fun i (s : Text × alloc.vec.Vec base.Data) => ∃ z, (L.take i).foldlM readNext ([], l) = .ok z ∧ Reads s.1 z.2 ∧
    AreData s.2.val z.1 ∧ List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) (L.take i) z.1) _ _ _ ⟨_, rfl, ht, .nil, .nil⟩ ?_ ?_
  · rintro i it it' ⟨t, out⟩ hi e ⟨z, h1, h2, h3, h4⟩
    have hi : i.val < sizes.val.length := by simpa using hi
    have hi' : i.val < L.length := len ▸ hi
    have ey : L[i.val] = (sizes.val[i.val].1, sizes.val[i.val].2.1.val, sizes.val[i.val].2.2.val) := by simp [← hL]
    obtain ⟨a1, a2, a3⟩ := hy _ (List.getElem_mem hi')
    rw [ey] at a1 a2 a3
    simp only [run.read_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [Build.sidx _ _ hi, bind_tc_ok]
    generalize sizes.val[i.val] = q at ey a1 a2 a3
    obtain ⟨ρ, p, n⟩ := q
    refine spec_bind (read_spec t z.2 h2 _ _ _ out z.1 a1 a2 a3 h3 (by
      rw [h3.length_eq, ← h4.length_eq, List.length_take]; omega)) ?_
    rintro ⟨o, t', out'⟩ h
    obtain ⟨x, y, rfl, e, b1, b2⟩ | ⟨x, rfl, e⟩ := matches_cases h
    · simp only [uncurry_apply_pair, branchOk, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, (_, y.2), by rw [foldlM_next hi' h1, ey, readNext, e]; rfl, b1, b2, ?_⟩)
      rw [List.take_succ_eq_append_getElem hi', ey]
      exact snoc₂ h4 ⟨_, rfl, (takeGrid_ok (g := y.1) (r := y.2) e).1, (takeGrid_ok (g := y.1) (r := y.2) e).2.1⟩
    · simp only [uncurry_apply_pair, branchErr, fromErr, bind_tc_ok]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [foldlM_error hi' h1 (e := x) (by rw [ey, readNext, e]; rfl)]
      exact rfl
  · rintro it it' ⟨t, out⟩ e ⟨z, h1, h2, h3, h4⟩
    simp only [run.read_all_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [len])] at h1 h4
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1]; exact ⟨h2, h3, h4⟩
theorem shown_spec (r : run.Run) (hP : Formed r.plan) (σ : Stage) (b : Slice U8) (hb : b.val.length < 2 ^ 56) :
    run.Run.shown r σ b ⦃ o => Matches (fun a v => AreData a.val v ∧ List.Forall₂ (fun x v => Sized v x.1 x.2.1 x.2.2) (shown r.plan σ) v) o
      (shownIn r.plan σ (bytes b.val)) ⦄ := by
  unfold run.Run.shown
  step with ((ordered_holds W.out r.plan hP).2.2.2.2 σ).1 as ⟨sizes, hs⟩
  step with Calls.Text.of_spec b hb as ⟨t, ht⟩
  refine spec_bind (read_all_spec t _ ht _ _ (by simpa using hs) (shown_ok hP σ).1 (shown_ok hP σ).2) ?_
  rintro ⟨o, t', out⟩ h
  have es : shownIn r.plan σ (bytes b.val) = (shown r.plan σ).foldlM readNext ([], textOf (bytes b.val)) >>= fun x =>
    if Spent x.2 then pure x.1 else throw .Malformed := rfl
  obtain ⟨x, y, rfl, e, b1, b2, b3⟩ | ⟨x, rfl, e⟩ := matches_cases h <;> rw [es, e]
  · simp only [uncurry_apply_pair, branchOk, bind_tc_ok]
    step with Calls.Text.done_spec t' _ b1 as ⟨o, ho⟩
    by_cases c : Spent y.2 <;> simp only [ho, c, if_true, if_false, branchOk, branchErr, fromErr, bind_tc_ok, ok_bind]
    exacts [(spec_ok _).2 ⟨b2, b3⟩, (spec_ok _).2 rfl]
  · simp only [uncurry_apply_pair, branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.LargeEngine.Reply
