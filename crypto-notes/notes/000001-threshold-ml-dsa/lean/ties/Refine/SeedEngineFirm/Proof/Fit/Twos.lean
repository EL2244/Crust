import Refine.SeedEngineFirm.Proof.Fit.Others
/-! # The charts of the rings modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.fit (At)
variable {t : keys.Terms} (W : Words64) (h : Valid t) (count : Usize) (hc : count.val < cap)

/-- Coordinate c of lane i lies at pos i c, and coordinates are fixed modulo 2^n. -/
structure Grid (n count : ℕ) (R : Type) [CommRing R] where
  z : R
  D : ℕ
  pos : ℕ → ℕ → ℕ
  lane : ℕ → ℕ
  lt : ∀ i < count, ∀ c < D, pos i c < D * count
  onto : ∀ p < D * count, lane p < count ∧ ∃ c < D, p = pos (lane p) c
  inj : ∀ f g, along z D f = along z D g → ∀ c < D, f c % 2 ^ n = g c % 2 ^ n
def Grid.Holds {n count} (G : Grid n count (Lam n)) (l : List U64) (u : ℕ → Lam n) : Prop :=
  l.length = G.D * count ∧ ∀ i < count, along G.z G.D (fun c => (l[G.pos i c]!).val) = u i
def Grid.Has {n count} (G : Grid n count (Lam n)) (d : store.Data) (u : ℕ → Lam n) : Prop := wordsOf d = [] ∧ flatOf d = [] ∧ G.Holds (rowOf d) u
include W hc in
theorem differs_grid {ring : program.Ring} {n : Usize} (hr : ring = .Z n ∨ ring = .L n) (hn : n.val < 64) (G : Grid n.val count.val (Lam n.val)) (hD : G.D ≤ 256) (a b u v)
    (ha : G.Has a u) (hb : G.Has b v) : firm.fit.differs ring count a b ⦃ Gap (fun i => u i ≠ v i) count.val False ⦄ := by
  have := cap_eq
  refine spec_mono (differs_row W (by rcases hr with rfl | rfl <;> simpa using hn) (by rcases hr with rfl | rfl <;> simp) hc
    (len := G.D * count.val) (by nlinarith) ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1, hb.2.2.1⟩) fun r k => ?_
  rw [show counted ring = n.val by rcases hr with rfl | rfl <;> rfl] at k
  cases r
  · refine fun i hi c => c ?_
    rw [← ha.2.2.2 i hi, ← hb.2.2.2 i hi]
    exact along_congr _ fun c hc => cast_of_modEq (two_pow_L le_rfl) (not_not.1 (k _ (G.lt i hi c hc)))
  · obtain ⟨h1, c, h2, e⟩ := G.onto _ k.1
    exact ⟨_, h1, fun z => k.2 (e ▸ G.inj _ _ ((ha.2.2.2 _ h1).trans (z.trans (hb.2.2.2 _ h1).symm)) c h2), False.elim⟩
variable (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ 41) (h0 : 0 < count.val)
def gridZ : Grid n.val count.val (Lam n.val) := ⟨zetaL (degreeOf t) n.val, degreeOf t, fun i c => c * count.val + i, (· % count.val),
  fun i hi c hc => by have := Gr.plane_le (count := count.val) hc; omega,
  fun p hp => ⟨Nat.mod_lt _ h0, p / count.val, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), (Nat.div_add_mod' ..).symm⟩,
  fun _ _ e _ => alongZ_inj (degree_of h).1 h1 e⟩
def gridL : Grid n.val count.val (Lam n.val) := ⟨genL n.val, 256, fun i c => 256 * i + c, (· / 256), fun i hi c hc => by omega,
  fun p hp => ⟨by omega, p % 256, by omega, by omega⟩, fun f g e c hc => by rw [← coordsL_along h1 f hc, e, coordsL_along h1 g hc]⟩
def readZ : Reading t (.Z n) count.val (Lam n.val) (Lam n.val) := ⟨pointZ (degreeOf t) n.val, (·.l n.val), .id _, 0, 1, Vec.ls n.val, .two n.val,
  free_one, one_pos, apart_Z h h1, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨map_readAt_self _, nofun⟩⟩
def readL : Reading t (.L n) count.val (Lam n.val) (Lam n.val) := ⟨pointZ (degreeOf t) n.val, (·.l n.val), .id _, 0, 1, Vec.ls n.val, .two n.val,
  free_one, one_pos, apart_Z h h1, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => .rfl, fun _ _ _ => rfl, fun _ => ⟨map_readAt_self _, nofun⟩⟩
def chartZ : Chart t (.Z n) count (Lam n.val) := (readZ h count n h1).chart count.val (one_mul _).symm False
  (fun d u => (∃ a, d = .Wide a) ∧ (gridZ h count n h1 h0).Has d u)
  (fun _ _ _ ⟨e, a, b, c, k⟩ e' => ⟨e, a, b, c, fun i hi => (k i hi).trans (e' i hi)⟩)
  (fun d y v k => by
    obtain ⟨a, b, rfl, rfl, k1, k2, -⟩ := v.z k
    refine ⟨_, ⟨⟨a, rfl⟩, rfl, rfl, by rw [row_wide]; exact ⟨k2, fun i _ => rfl⟩⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]
    show ((pointsZ _ _ _ _ _).map _).getD i 0 = _
    rw [map_pointsZ (degree_of h).1 h1 k1.2.1, pointsZ, getD_range, if_pos hi]
    exact along_congr _ fun c _ => by rw [nats_bang]; rfl)
  (fun a H U d v S k0 hd => by
    simp only [firm.fit.through, firm.fit.through_wide, bind_tc_ok, if_true]
    refine wide_start S nofun fun e all label x he ha hl hz _ => ?_
    step with through_z_spec S all.deref ha d k0 he n h1 (by omega) label hl (count := count.val) (v := v)
      (hd.imp fun _ _ ⟨⟨z, e⟩, k⟩ => ⟨z, e, by have := k.2.2; rw [e, row_wide] at this; exact this⟩) as ⟨r, r1, r2⟩
    rw [of_one count _ _ rfl]
    have := (degree_of h).1.bounds
    refine ⟨⟨n, rfl, h1, le_rfl, hn, fun _ => rfl⟩, r2.1, r1, List.map_congr_left fun i hi => ?_⟩
    rw [hz] at r2
    exact (along_congr _ fun c _ => by rw [nats_bang]).trans (r2.2 i (List.mem_range.1 hi)))
  fun a b u v ha hb => differs_grid W count hc (.inl rfl) (by omega) _ ((degree_of h).1.bounds.2.1.trans (by decide)) a b u v ha.2 hb.2
theorem holds_L (a : List lam.Lam) (u) : (gridL count n h1).Holds (a.flatMap (·.val)) u ↔ Cells (elL n.val · = ·) a count.val u := by
  refine and_congr (by rw [length_flat]; show 256 * _ = 256 * _ ↔ _; omega) Iff.rfl |>.trans (and_congr_right fun l => forall₂_congr fun i hi => ?_)
  refine iff_of_eq (congrArg (· = u i) (along_congr _ fun c hc => congrArg _ ?_))
  exact (congrArg UScalar.val (flat_at a (by omega) hc)).trans (nats_bang _ _)
def chartL : Chart t (.L n) count (Lam n.val) := (readL h count n h1).chart count.val (one_mul _).symm False
  (fun d u => (∃ a, d = .L a) ∧ (gridL count n h1).Has d u)
  (fun _ _ _ ⟨e, a, b, c, k⟩ e' => ⟨e, a, b, c, fun i hi => (k i hi).trans (e' i hi)⟩)
  (fun d y v k => by
    obtain ⟨a, rfl, rfl, -, k2, -⟩ := v.lam k
    refine ⟨fun i => elL n.val a.val[i]!, ⟨⟨a, rfl⟩, rfl, rfl, by rw [row_L, holds_L]; exact ⟨k2, fun i _ => rfl⟩⟩, fun i hi => ?_⟩
    rw [of_one count _ _ rfl]
    show ((a.val.map (elL n.val)).map _).getD i 0 = _
    rw [map_readAt_self]; exact getD_map (elL n.val) (by omega))
  (fun a H U d v S k0 hd => by
    simp only [firm.fit.through, firm.fit.through_wide, bind_tc_ok, if_true]
    refine wide_start S nofun fun e all label x he ha hl hz _ => ?_
    step with through_l_spec S all.deref ha d k0 he n h1 (by omega) label hl (count := count.val) (v := v) W
      (hd.imp fun _ _ ⟨⟨z, e⟩, k⟩ => by have := k.2.2; rw [e, row_L, holds_L] at this; exact e ▸ this) as ⟨r, hr⟩
    rw [of_one count _ _ rfl]
    rw [hz] at hr
    exact ⟨⟨n, rfl, rfl, h1, hn⟩, map_cells hr⟩)
  fun a b u v ha hb => differs_grid W count hc (.inr rfl) (by omega) _ le_rfl a b u v ha.2 hb.2

end Refine.SeedEngineFirm.Proof.Fit
