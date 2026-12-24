import MoulinProg.CPA3
import MoulinProg.CValP
import MoulinProg.CPart
/-! Weights, tail, rows and claim of the packed check. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind
attribute [local instance] Semiring.natCast
variable (O : Oracle)
theorem rowP_u (R : Par) (i : Place) (cs : List Common) (a : Nat → FP) (t : Nat) :
    (rowP R i cs a).u t = ((prods1 (R.lay cs) a).getD t (0, 0)).1 := by rw [rowP]
theorem rowP_v (R : Par) (i : Place) (cs : List Common) (a : Nat → FP) (t : Nat) :
    (rowP R i cs a).v t = ((prods1 (R.lay cs) a).getD t (0, 0)).2 := by rw [rowP]
theorem rowP_tx (R : Par) (i : Place) (cs : List Common) (a : Nat → FP) (r : Nat) : (rowP R i cs a).tx (r + 1) = -(R.lay cs).γ ^ (R.task.n4 + 1 - (r + 1)) *
    lsum (List.range (15 * R.task.K)) fun u => (R.lay cs).γ ^ (R.task.c * u) * XP.emb (evA a (Packed.Layout.mxA R.task (R.task.c * u + r))) := by
  rw [rowP]; dsimp only; rw [if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel]
theorem target_fix (X : EP) (κ b J : Nat) (w1 w2 : Nat → EP) (f1 f2 : Nat → Nat → FP) (s : Nat → EP) :
    X + lsum (List.range κ) (fun g => (lsum (List.range b) (fun p => w1 p * XP.emb (f1 ((b * g + p) % b) ((b * g + p) / b))) +
      lsum (List.range J) fun j => w2 j * XP.emb (f2 ((J * g + j) % J) ((J * g + j) / J))) * s g) =
    X + lsum (List.range κ) fun g => (lsum (List.range b) (fun p => w1 p * XP.emb (f1 p g)) + lsum (List.range J) fun j => w2 j * XP.emb (f2 j g)) * s g := by
  refine congrArg (X + ·) (lsum_congr fun g _ => congrArg (· * s g) ?_)
  have e1 : lsum (List.range b) (fun p => w1 p * XP.emb (f1 ((b * g + p) % b) ((b * g + p) / b))) = lsum (List.range b) fun p => w1 p * XP.emb (f1 p g) :=
    lsum_congr fun p hp => by rw [Index.divmod_div _ (List.mem_range.1 hp), Index.divmod_mod _ (List.mem_range.1 hp)]
  have e2 : lsum (List.range J) (fun p => w2 p * XP.emb (f2 ((J * g + p) % J) ((J * g + p) / J))) = lsum (List.range J) fun p => w2 p * XP.emb (f2 p g) :=
    lsum_congr fun p hp => by rw [Index.divmod_div _ (List.mem_range.1 hp), Index.divmod_mod _ (List.mem_range.1 hp)]
  rw [e1, e2]
section
variable {R : Par} {i : Place} {hd : Vec} (hp : R.pk) (ok : R.Ok) (H : Params R i hd) (cs : List Common)
include hp ok H
theorem lsig_spec {e sg : Vec} (he : e.size = 12) (hs : IsE XP sg (R.lay cs).ς) : j_lsig.Does O [] [e, hd, sg] fun _ out =>
    IsE XP (out 0) (scE * (R.lay cs).P.Lsig (fun j => XP.emb (ptP j)) R.places (R.lay cs).ς i) := by
  obtain ⟨-, -, -, -, a, b, c⟩ := dealer_iff H ok (by rw [hp.1]; decide)
  obtain ⟨-, -, e3, -, -, -, -, k, -⟩ := sizesP hp ok
  refine (lsig_run O H a (distinct_pt Md.P b (.inl c)) k he hs).mono fun _ _ h => T8.cast h ?_
  rw [← e3]
  exact congrArg (scE * ·) (lsum_congr fun g _ => congrArg _ (XP.hom.lag ptP R.places i (slP g)))
theorem ups_spec {tl gam sg : Vec} (a : Nat → FP) (ht : tl.size = 6240) (hγ : IsE XP gam (R.lay cs).γ) (hs : IsE XP sg (R.lay cs).ς) (h0 : (R.lay cs).ς ≠ 0) :
    j_ups.Does O [R.task.c] [tl, hd, gam, sg] fun _ out => (out 0).size = 6240 ∧ (∀ z, z < 24 ∨ z % 24 < 12 → rd (out 0) z = rd tl z) ∧
      ∀ r, r < R.task.c → IsE XP (slice (out 0) (24 * r + 36) 12) ((rowP R i cs a).ty (r + 1)) := by
  obtain ⟨-, -, e3, -, -, -, -, k, c1, c2, c3, -⟩ := sizesP hp ok
  have y : rd hd 2 % 2 ^ 7 + 1 = (ptP i).val := by
    rw [H.par.2.1, ptP, placePt, val_nat (by show _ < 16291530649; omega)]
  refine (ups_run O ht H.size H.bnd H.par.2.2.2.2.2.1 y k c1 ⟨c3, c2⟩ hγ hs h0).mono fun _ _ h => ⟨h.1, h.2.1, fun r hr => T8.cast (h.2.2 r hr) ?_⟩
  rw [← e3]
  exact ups_eq ((R.lay cs).P.log (Par.upE a) (Par.upE a)) rfl _ _ r (ptP i)
variable {f : OffP} {a b : Nat → FP} {u : Nat → Fq} {px sx d : Vec} (hd' : f.In R.task d) (G : LogP R i f cs a b u hd px sx) (bs : Bnd sx 256)
  (hs : sx.size < 2 ^ 40)
include hd' G bs hs
theorem rowp_spec {q tl gam sg : Vec} (hq : q = zeros 128) (ht : tl.size = 6240) (hγ : IsE XP gam (R.lay cs).γ) (hς : IsE XP sg (R.lay cs).ς)
    (h0 : (R.lay cs).ς ≠ 0) : j_rowp.Does O [] [q, tl, sx, hd, gam, sg, d] fun _ out => RowOk (rowP R i cs a) sx (out 1) (out 0) := by
  subst hq
  obtain ⟨-, -, e3, e4, -, e6, k1, k2, c1, -, -, g1, b1, m1, l1, l2, l3, l4, n1, -, nr, n4, -, sl⟩ := sizesP hp ok
  obtain ⟨-, -, -, -, -, -, -, p1, p2⟩ := elts_eq hp ok cs a b 0
  have D : ∀ k, rd d k = _ := fun k => rd_of_toList (i := k) hd'
  have eR : R.task.R = 5600 * R.task.c + 356 * R.task.G := rfl
  have eK : R.task.K = 4 * R.task.k := rfl
  have a1 := G.a.1
  have d0 : rd d 0 = f.a := D 0
  have d20 : rd d 20 = R.task.n0 := D 20
  have d25 : rd d 25 = R.task.wd * R.task.nmx := D 25
  have hl := G.lin
  rw [show R.task.nrel - 2 * R.task.R = 5 * R.task.b + 1890 * R.task.G by omega, ← (show rd d 5 = f.lin from D 5)] at hl
  have hm := G.mix
  rw [(show R.task.b = R.task.c * (15 * (4 * R.task.k)) from R.task.b_eqc), ← (show rd d 6 = f.mix from D 6)] at hm
  have d16 : rd d 16 = R.task.c := D 16
  have d17 : rd d 17 = R.task.G := D 17
  have d18 : rd d 18 = R.task.b := D 18
  have d19 : rd d 19 = R.task.R := D 19
  refine (rowp_run O (Y := fun r => (rowP R i cs a).ty (r + 1)) ht (size_of_toList hd') H.size H.bnd (by rw [H.par.2.2.2.2.1]; omega) d16 d17 d18 d19
    ⟨by omega, c1, g1, b1, by omega, by omega⟩ (by omega) hl hm bs hs hγ (T8.size hς)
    fun t h => ups_spec O hp ok H cs a h hγ hς h0).mono fun _ out ⟨S, ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q11⟩, t0, t1, t2, t3⟩ => ?_
  have en : (rowP R i cs a).n - 2 * R.task.R = 25 * R.task.b + 4346 * R.task.G := by show 2 * R.task.R + 25 * R.task.b + 4346 * R.task.G - _ = _; omega
  have rels := S.rels
  have prods := S.prods
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at rels prods
  refine ⟨bs, hs, ⟨by rw [q7]; show _ = 2 * R.task.R + 25 * R.task.b + 4346 * R.task.G; omega, q8, q9, q11.trans (D 15)⟩,
    ⟨l3, l4, n1, show R.task.c + 1 ≤ 260 by omega, show 0 < 2 ^ 30 by decide⟩, ⟨S, show 12 ≤ 32 by decide, by omega, by omega⟩,
    ⟨by rw [q1]; show _ ≤ 2 * R.task.R + 25 * R.task.b + 4346 * R.task.G; omega, ?_⟩, ?_, t0, fun r hr => ?_⟩
  · rw [q0, if_neg (by decide), q1, q2, q3, q4, d0, d20, d25]
    refine ⟨R.task.R, fun h => a (Packed.Lay.isrc R.task h), fun h => a (Packed.Lay.iρ R.task h), fun h => a (Packed.Lay.iρb R.task h), rfl,
      fun _ => ⟨Wd.sub (p := Fields.P) G.a (by omega), Wd.sub (p := Fields.P) G.a (by omega), ?_⟩, fun h hh => ?_⟩
    · rw [Nat.add_assoc, ← Nat.mul_add]; exact Wd.sub (p := Fields.P) G.a (by omega)
    · obtain ⟨e1, e2⟩ := headP hp ok cs a h hh
      rw [rowP_u, rowP_u, rowP_v, rowP_v, e1, e2]
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [q1, q5, q6, en, (show rd d 3 = f.x from D 3), (show rd d 4 = f.y from D 4)]
    simp only [rowP_u, rowP_v]
    exact ⟨G.x, G.y⟩
  · cases r with
    | zero => exact ⟨T8.cast t1 (linP hp ok i cs a).symm, t2⟩
    | succ r =>
      have hr' : r < R.task.c := Nat.lt_of_succ_lt_succ hr
      refine ⟨T8.cast (t3 r hr').1 ?_, (t3 r hr').2⟩
      rw [rowP_tx, n4, eK]
theorem rowq_spec {q tl : Vec} (hi : i ∈ R.S) (hq : q = zeros 128) (ht : tl.size = 6240) :
    j_rowq.Does O [] [q, hd, d] fun _ out => RowOk (rowQ R cs b) sx tl (out 0) ∧ rd (out 0) 1 = 0 ∧ rd (out 0) 5 = f.x' ∧ rd (out 0) 6 = f.y' := by
  subst hq
  obtain ⟨-, -, -, e4, -, -, k1, -, c1, -, -, g1, b1, m1, l1, l2, l3, l4, -, n2, nr, -⟩ := sizesP hp ok
  have D : ∀ k, rd d k = _ := fun k => rd_of_toList (i := k) hd'
  have eR : R.task.R = 5600 * R.task.c + 356 * R.task.G := rfl
  have d17 : rd d 17 = R.task.G := D 17
  have d18 : rd d 18 = R.task.b := D 18
  have d19 : rd d 19 = R.task.R := D 19
  refine (rowq_run O (size_of_toList hd') H.size H.bnd (H.par.2.2.2.2.1.trans e4.symm) (by omega)).mono
    fun _ out ⟨S, q0, q1, q5, q6, q7, q8, q9, q11⟩ => ⟨?_, q1, q5.trans (D 7), q6.trans (D 8)⟩
  refine ⟨bs, hs, ⟨q7, by rw [q8]; show _ = R.task.nrel; omega, q9, q11⟩,
    ⟨show 1 ≤ 330 by decide, show 330 ≤ 6655 by decide, show 9720 * R.task.K < 2 ^ 30 by omega, Nat.zero_le _, show R.task.nrel < 2 ^ 30 by omega⟩,
    ⟨S, show 1 ≤ 32 by decide, by rw [S.prods]; simp; omega, by rw [S.rels]; simp; omega⟩,
    ⟨by omega, ?_⟩, ?_, ht, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  · rw [q0, if_neg (by decide)]
    exact ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, q1, fun h => absurd h (by decide), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [q1, q5, q6, (show rd d 7 = f.x' from D 7), (show rd d 8 = f.y' from D 8), show (rowQ R cs b).n - 0 = 9720 * R.K from e4 ▸ rfl]
    simp only [Nat.zero_add]
    exact ⟨G.x' hi, G.y' hi⟩
theorem target_spec {z gam sg : Vec} (hi : i ∈ R.S) (hz : z.size = 12) (hγ : IsE XP gam (R.lay cs).γ) (hς : IsE XP sg (R.lay cs).ς) :
    j_target.Does O [] [z, sx, hd, gam, sg, d] fun _ out =>
      IsE XP (out 0) (((R.lay cs).P.log (Par.upE a) (Par.upE b)).target (R.lay cs).γ (R.lay cs).ς (XP.emb (ptP i))) := by
  obtain ⟨-, -, -, e4, -, -, k1, k2, c1, -, -, g1, b1, -⟩ := sizesP hp ok
  have D : ∀ k, rd d k = _ := fun k => rd_of_toList (i := k) hd'
  have eR : R.task.R = 5600 * R.task.c + 356 * R.task.G := rfl
  have d17 : rd d 17 = R.task.G := D 17
  have d18 : rd d 18 = R.task.b := D 18
  have d19 : rd d 19 = R.task.R := D 19
  have w1 := G.up hi
  have w2 := G.nc hi
  have w3 := G.td hi
  rw [← (show rd d 9 = f.up from D 9)] at w1
  rw [← (show rd d 10 = f.nc from D 10)] at w2
  rw [← (show rd d 11 = f.td from D 11)] at w3
  refine (target_run O hz (size_of_toList hd') H.size H.bnd H.par.2.2.2.2.1 H.par.2.2.2.2.2.1 d17 d18 d19 ⟨k1, k2, g1, b1, by omega⟩
    w1 w2 w3 bs hs hγ hς).mono fun _ _ h => T8.cast h ?_
  refine Eq.trans ?_ (target_eq hp ok i cs a b).symm
  rw [e4]
  exact target_fix _ _ _ _ _ _ (fun p g => evA b ((R.lay cs).ncA p g)) (fun p g => evA b ((R.lay cs).tdA p g)) _
end
end Threshold.JPf
