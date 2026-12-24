import Refine.PingoHelped.Statement.Desk
import Refine.Pingo.Proof.Steering.Own
import Refine.Glaze.Proof.Game.Steer
/-! # The code's own steering at the coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Ow
open Common (Bytes)
open _root_.Pingo
open _root_.JointTest (Rules seedOf)
open Fips204 (real ml65)
open List (ofFn)
set_option maxRecDepth 20000

theorem flat_get {ty} : ∀ (l : List (Std.Array (UScalar ty) 256#usize)) (i j : ℕ), i < l.length → j < 256 →
    (l.flatMap (nats ·.val))[256 * i + j]! = ((l[i]!).val[j]!).val
  | a :: l, 0, j, _, hj => by
    have : a.val.length = 256 := a.property
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      ← List.getElem!_eq_getElem?_getD, List.getElem!_cons_zero, getElem!_pos _ _ (by simp; omega), getElem!_pos a.val _ (by omega)]
    simp [nats]
  | a :: l, i + 1, j, hi, hj => by
    have : (nats a.val).length = 256 := by rw [nats_length]; exact a.property
    rw [List.flatMap_cons, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, this,
      show 256 * (i + 1) + j - 256 = 256 * i + j by omega, flat_get l i j (by simpa using hi) hj, List.getElem!_cons_succ]

theorem formed_of {ρ : Rules} {k x mu j} {c : glaze.steer.Pick} {y : Fin 256 → ℤ}
    (h : IsPick ρ k x c (j, ⟨seedOf (shake (mu ++ Common.w1Encode (ρ.high k x j))), y⟩))
    (f : JointTest.Fit y) (ey : y = Ch.ballOf (mu ++ Common.w1Encode (ρ.high k x j))) : Formed mu c := by
  obtain ⟨h0, -, h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := Prod.mk.inj h2
  have l := congrArg List.length h3
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun a _ => by simp [nats], List.map_const', List.sum_replicate,
    List.length_ofFn, smul_eq_mul] at l
  have l6 : c.w1.val.length = 6 := by omega
  have ct : (bytes c.c_tilde.val).take 48 = real.h (mu ++ Common.w1Encode (ρ.high k x j)) 48 := by
    rw [h0, List.take_left' (by simp)]; rfl
  have enc : Fips204.w1Encode ml65 (Mldsa.vi c.w1.val 6) = Common.w1Encode (ρ.high k x j) := Glaze.Play.w1_bytes _ _ fun i => by
    have g := flat_get c.w1.val i.divNat i.modNat (by rw [l6]; exact i.divNat.2) i.modNat.2
    rw [h3, show 256 * i.divNat.val + i.modNat.val = i.val by rw [Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod],
      getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn] at g
    simp only [Fips204.toVec, Mldsa.vi, Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn]
    exact congrArg Nat.cast g.symm
  refine ⟨h1, l6, a ▸ ZMod.val_lt _, b ▸ (ρ.offset k x).2.2, ?_⟩
  dsimp only
  rw [enc, ct]
  have w := f.1
  rw [ey] at w
  exact ⟨rfl, w⟩

theorem ownPicks : OwnPicks := by
  intro hw g r k hr hk ht
  have d2 : 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16 :=
    (by decide +kernel : ∀ r ∈ PingoHelped.rows, 0 < r.dev2 ∧ r.dev2 ≤ 50000 ∧ r.active < 2 ^ 16) r hr.2
  have hs := steers hw _ k _ r.dev2 hr.1.dev2 d2.1 d2.2.1 hk
  rw [ht] at hs
  replace hs : SteersAs g.steering k r.dev2 := (spec_ok g.steering).1 hs
  refine ⟨steerOf (.spec r.active r.dev2) k, fun mu cells h1 h2 => ?_, steer_model _ _⟩
  have lt : g.d.row.active.val < 2 ^ 16 := hr.1.active ▸ d2.2.2
  obtain ⟨o, e, ho, -⟩ := spec_imp_exists (steer_code hs mu cells g.d.row.active lt h1 h2)
  generalize el : cells.val.flatMap (nats ·.val) = l at ho ⊢
  have ll : l.length = 6 * 256 := by
    rw [← el, List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun a _ => by simp [nats], List.map_const', List.sum_replicate,
      show cells.val.length = 6 from h1]; rfl
  have lb : ∀ v ∈ l, v < 1024 := fun v hv => by
    rw [← el] at hv
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact h2 p hp u hu
  have hp := hs mu cells g.d.row.active (padOf l) lt (el.trans (back_pad l ll lb))
  rw [e] at hp ⊢
  refine (spec_ok _).2 ⟨hr.1.active ▸ ho, fun c hc => ?_⟩
  replace hp := (spec_ok _).1 hp
  generalize Rules.spec g.d.row.active.val r.dev2 = ρ at hp
  obtain ⟨c1, -, c2⟩ := chosen_spec ρ k (bytes mu.val) (padOf l)
  have c3 := Ch.choose_eq ρ k (bytes mu.val) (padOf l)
  have same := (sure_pure c1).symm.trans (sure_pure c3)
  rw [show o = some c from hc, sure_pure c3] at hp
  rw [same] at c2
  generalize ρ.pick k (padOf l) _ = p at hp c2
  rcases p with _ | j
  · cases hp
  · have f := c2 _ (Option.mem_map_of_mem _ (Option.mem_def.2 rfl))
    rw [Option.map_some, Option.rel_some_some] at hp
    dsimp only at f hp
    exact formed_of hp f rfl

end Refine.PingoHelped
