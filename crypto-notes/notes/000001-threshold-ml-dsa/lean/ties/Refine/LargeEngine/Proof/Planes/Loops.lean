import Refine.LargeEngine.Proof.Planes.Plain
/-! The calls on planes that go plane by plane. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Planes
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
attribute [local step] new_spec
section
variable (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g)
include hx
theorem add_at_spec (y : Planes Self (UScalar ty)) (h : Grid) (hy : Holds ρ y h) (a : Usize) (hp : g.planes ≤ h.planes)
    (hc : a.val + h.count ≤ g.count) : Planes.add_at B x a y ⦃ r => Holds ρ r (g.addAt a.val h) ⦄ := by
  have := hx.caps
  have yc := hy.count
  refine index_loop _ (fun k s => Holds ρ s ⟨g.planes, g.count, fun c => if c < k then (g.addAt a.val h).val c else g.val c⟩) _ _ _ _
    (by simp) (by simpa using hx) (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · rw [hx.planes] at hi
    simp only [Planes.add_at_loop.body, e, bind_tc_ok]
    step with plane_mut_spec B s _ hs i hi as ⟨u, back, hu, hb⟩
    step with plane_spec B y h hy i (by omega) as ⟨v, hv⟩
    have := hu.room
    have := hv.room
    step with Base.add_lanes_spec B u v a 0#usize y.count (by omega) (by simp; omega) (by omega) (by simp; omega) hu.reduced hv.reduced
      as ⟨w, hw⟩
    refine ⟨_, rfl, (hb w ((g.addAt a.val h).val i.val) (hu.add hw (fun j _ => ?_) fun j hj _ => if_neg (by omega))).congr_int rfl rfl
      fun c _ j _ => ?_⟩
    · simp only [lt_irrefl, if_false, addAt_val, yc]
      split
      · simp [hv.see, show j - a.val < h.count by omega]
      · simp
    · rw [setPlane_val]; dsimp only
      split_ifs <;> first | rfl | omega | simp_all
  · simp only [Planes.add_at_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs.congr_int rfl rfl fun c k j _ => by simp [hx.planes, show c < g.planes from k]⟩
theorem part_spec (a len : Usize) (h : a.val + len.val ≤ g.count) : Planes.part B x a len ⦃ r => Holds ρ r (g.part a.val len.val) ⦄ := by
  have := hx.caps
  have xp := hx.planes
  unfold Planes.part
  step as ⟨out, ho⟩
  refine index_loop _ (fun k s => Holds ρ s ⟨g.planes, len.val, fun c i => if c < k then g.val c (a.val + i) else 0⟩) _ _ _ _
    (by simp) (by simpa [xp, Grid.zero] using ho) (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · rw [xp] at hi
    simp only [Planes.part_loop.body, e, bind_tc_ok]
    step with plane_mut_spec B s _ hs i hi as ⟨u, back, hu, hb⟩
    step with plane_spec B x g hx i hi as ⟨v, hv⟩
    have := hu.room
    have := hv.room
    step with Base.add_lanes_spec B u v 0#usize a len (by simpa) (by omega) (by simp; omega) (by omega) hu.reduced hv.reduced as ⟨w, hw⟩
    refine ⟨_, rfl, (hb w (fun j => g.val i.val (a.val + j)) (hu.add hw (fun j hj => ?_) fun j hj _ => if_neg (by simp; omega))).congr_int
      rfl rfl fun c _ j _ => ?_⟩
    · simp [hv.see, hj, show a.val + j < g.count by omega]
    · rw [setPlane_val]; dsimp only
      split_ifs <;> first | rfl | omega | simp_all
  · simp only [Planes.part_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs.congr_int rfl rfl fun c k j _ => by simp [xp, show c < g.planes from k]⟩
theorem encode_spec (out : alloc.vec.Vec U8) (bits : Usize) (hw : Width ρ bits.val) (hc : g.count < 2 ^ 40) (ho : out.val.length < 2 ^ 59)
    (h : g.planes * g.count < 2 ^ 52) : Planes.encode B x out bits ⦃ r => bytes r.val = bytes out.val ++ g.bytes ρ bits.val ⦄ := by
  have hb := width_le hw
  have xc := hx.count
  refine index_loop _ (fun k s => bytes s.val = bytes out.val ++ (List.range k).flatMap (fun c => pack bits.val (g.shown ρ bits.val c)) ∧
    s.val.length ≤ out.val.length + k * (16 * g.count)) _ _ _ _ (by simp) (by simp) (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · rw [hx.planes] at hi
    simp only [Planes.encode_loop.body, e, bind_tc_ok]
    step with plane_spec B x g hx i hi as ⟨v, hv⟩
    have : i.val * (16 * g.count) ≤ 16 * (g.planes * g.count) := by nlinarith
    step with Base.encode_spec B s v x.count bits hw (by omega) (by omega) (xc ▸ hv.room) hv.reduced as ⟨r, hr⟩
    rw [xc, ← hv.shown] at hr
    refine ⟨_, rfl, by rw [hr, hs.1, List.range_succ, List.flatMap_append, List.append_assoc]; simp, ?_⟩
    have l := congrArg List.length hr
    have : g.count * bits.val ≤ g.count * 104 := Nat.mul_le_mul_left _ hb
    simp only [bytes_length, List.length_append, pack, le_length, length_shown] at l
    rw [Nat.add_mul]; omega
  · simp only [Planes.encode_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hs.1, hx.planes, Grid.bytes]⟩
end

/-- The planes read so far. -/
def Read (ρ : Ring) (planes count : ℕ) (f : ℕ → Option (List ℕ)) (k : ℕ)
    (s : Planes Self (UScalar ty) × core.result.Result Unit Abort) : Prop :=
  match (List.range k).mapM f with
  | some l => l.length = k ∧ s.2 = .Ok () ∧ Holds ρ s.1 ⟨planes, count, (Grid.ofLists count l).val⟩
  | none => s.2 = .Err .Malformed
theorem decode_spec (b : Slice U8) (planes count bits : Usize) (h : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 40)
    (hw : Width ρ bits.val) : Planes.decode B b planes count bits ⦃ r =>
      Matches (Holds ρ) r (orElse .Malformed (gridOf ρ bits.val planes.val count.val (bytes b.val))) ⦄ := by
  have := Calls.wide
  have : count.val * bits.val ≤ 2 ^ 40 * 104 := Nat.mul_le_mul hc.le (width_le hw)
  unfold Planes.decode seed_engine.wire.bytes
  step as ⟨out, ho⟩
  step as ⟨n, hn⟩
  step as ⟨each, he⟩
  replace he : each.val = (count.val * bits.val + 7) / 8 := by rw [he, hn]; rfl
  have : planes.val * each.val ≤ 2 ^ 16 * 2 ^ 44 := Nat.mul_le_mul h.le (by omega)
  step as ⟨all, ha⟩
  simp only [gridOf, ← he, bytes_length]
  by_cases hl : b.val.length = planes.val * each.val
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg hl]; simp [Matches, orElse]
  rw [if_neg (by simp; scalar_tac), if_pos hl]
  generalize hf : (fun c => planeOf ρ bits.val count.val (((bytes b.val).drop (c * each.val)).take each.val)) = f
  have key : Planes.decode_loop B ⟨0#usize, planes⟩ b count bits out each (.Ok ()) ⦃ s => Read ρ planes.val count.val f planes.val s ⦄ := by
    refine index_loop _ (Read ρ planes.val count.val f) _ _ _ _ (by simp) ⟨rfl, rfl, ho⟩ (fun i it it' s hi e hs => ?_)
      fun it it' s e hs => ?_
    · obtain ⟨s, read⟩ := s
      simp only [Planes.decode_loop.body, e, bind_tc_ok]
      unfold Read at hs ⊢
      rw [List.range_succ, List.mapM_append]
      cases hm : (List.range i.val).mapM f with
      | none =>
        rw [hm] at hs
        obtain rfl : read = _ := hs
        simp [core.result.Result.is_ok]
      | some l =>
        rw [hm] at hs
        obtain ⟨ll, rfl, hs⟩ : l.length = i.val ∧ read = _ ∧ Holds ρ s _ := hs
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
        have := succ_mul_le (n := each.val) hi
        refine ends_spec (by omega) (by omega) fun u v hu hv => ?_
        step as ⟨t, ht, ht'⟩
        step with plane_mut_spec B s _ hs i hi as ⟨p, back, hp, hb⟩
        step with Base.decode_spec B t p count bits hw (by omega) hp.length as ⟨r, p', l1, hr⟩
        rw [ht, List.slice, bytes_take, bytes_drop, hu, show v.val - i.val * each.val = each.val by omega,
          show planeOf ρ bits.val count.val _ = f i.val from congrFun hf _] at hr
        refine ⟨_, rfl, ?_⟩
        cases hv : f i.val with
        | none =>
          rw [hv] at hr
          cases r <;> simp_all [Matches, orElse]
        | some w =>
          rw [hv] at hr
          cases r with
          | Err _ => exact hr.elim
          | Ok _ =>
            simp only [List.mapM_cons, List.mapM_nil, hv, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
            refine ⟨by simp [ll], trivial, (hb p' _ hr).congr_int rfl rfl fun c _ j _ => ?_⟩
            rw [setPlane_val]
            split
            · simp [‹c = _›, ← ll]
            · simp only [ofLists_val, List.getD_eq_getElem?_getD]
              rcases Nat.lt_or_ge c l.length with k | k
              · rw [List.getElem?_append_left k]
              · rw [List.getElem?_eq_none k, List.getElem?_eq_none (l := l ++ _) (by simp; omega)]
    · obtain ⟨s, read⟩ := s
      simp only [Planes.decode_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hs⟩
  step with key as ⟨s, read, hs⟩
  unfold Read at hs
  cases hm : (List.range planes.val).mapM f with
  | none =>
    rw [hm] at hs
    obtain rfl : read = _ := hs
    simp [core.result.Result.Insts.CoreOpsTry.branch, Matches, orElse,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some l =>
    rw [hm] at hs
    obtain ⟨ll, rfl, hs⟩ : l.length = planes.val ∧ read = _ ∧ Holds ρ s _ := hs
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
    exact hs.congr_int ll rfl fun _ _ _ _ => rfl

end Refine.LargeEngine.Proof.Planes
