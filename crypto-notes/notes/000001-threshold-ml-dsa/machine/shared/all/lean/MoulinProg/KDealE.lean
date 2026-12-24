import MoulinProg.KDealD
/-! Contract: the shares of all deals. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kIn_two {a B C : Vec} {u w n m : Nat} {f : Nat → FP} {g : Nat → Fq} (ba : Bnd a 256) (sB : B.size = 8 * n) (hB : Bnd B 256 ∧ W8 B 0 n f)
    (sC : C.size = 4 * m) (hC : Bnd C 256 ∧ W4 C 0 m g) (h1 : u + 8 * n ≤ w) (h2 : w + 4 * m ≤ a.size) :
    Only a (splice (splice a u B) w C) [(u, u + 8 * n), (w, w + 4 * m)] ∧ W8 (splice (splice a u B) w C) u n f ∧ W4 (splice (splice a u B) w C) w m g := by
  refine ⟨⟨by simp, (ba.splice hB.1).splice hC.1, fun k hk => ?_⟩, ?_, ?_⟩
  · have a1 := hk (u, u + 8 * n) (by simp); have a2 := hk (w, w + 4 * m) (by simp)
    dsimp only at a1 a2
    rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  · exact w8_iff.2 (Wd.keep (o := u) ((w8_iff.1 hB.2).splice (a := a) (u := u) (by omega)) size_splice fun k _ _ => rd_splice_out (by omega))
  · exact w4_iff.2 ((w4_iff.1 hC.2).splice (a := splice a u B) (u := w) (by rw [size_splice]; omega))
theorem kIn_geo {R : Par} {i : Place} {hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd) (kept : Bool) (g : Vec) (k : Nat) (h : g.size = 7)
    (e : k = kept.toNat) : j_kgeo.Does O [k] [g, hd] fun _ out => IsGeo R kept (out 0) := e ▸ kgeo_spec O up ok hh h kept
section
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {hd px sx ks : Vec} (hO : Tied O o) (up : ¬ R.pk)
  (hh : HdrK R i hd px sx) (hk : Keys o R i rid v.s key hd ks)
include hO up hh hk
theorem kIn_both {inp ix : Vec} {y : Got} {rc : Nat} (hl : Located (runPlan R i 0 rc) y inp ix) (kept : Bool) (hi : i ∈ R.recv kept) :
    let del := fun j => if kept then y.1.x.prv.kept j else y.1.x.prv.plain j
    (∀ (a g : Vec) (k c : Nat), IsGeo R kept g → k = kept.toNat → c = R.cntP kept → a.size = 8 * c → Bnd a 256 →
      j_dealIn.Does O [k, 0, c, 8, 16291530649] [a, inp, ix, hd, ks, g] fun _ out => Bnd (out 0) 256 ∧
        W8 (out 0) 0 (R.cntP kept) (R.share ptP v.s.p kept (fun j => (del j).p) i)) ∧
    ∀ (a g : Vec) (k s c : Nat), IsGeo R kept g → k = kept.toNat → s = lenZ 16291530649 (ndeal (R.cntP kept) R.wd) → c = R.cntQ kept →
      a.size = 4 * c → Bnd a 256 → j_dealIn.Does O [k, s, c, 4, 8380417] [a, inp, ix, hd, ks, g] fun _ out => Bnd (out 0) 256 ∧
        W4 (out 0) 0 (R.cntQ kept) (R.share ptQ v.s.q kept (fun j => (del j).q) i) := by
  intro del
  have c := counts up hh.ok; have l := (geo up hh.ok).len
  have n1 := ndeal_le (c := R.cntP kept) (w := R.wd) (by omega); have n2 := ndeal_le (c := R.cntQ kept) (w := R.wd) (by omega)
  have c1 : R.cntP kept ≤ 2300200 ∧ R.cntQ kept ≤ 2300200 := by cases kept <;> omega
  have pc : ∀ j, R.Sends kept j i → (del j).Len (ndeal (R.cntP kept) R.wd, ndeal (R.cntQ kept) R.wd) ∧
      HasV inp (rd ix (264 + 256 * kept.toNat + j.val)) (del j) := fun j hj => by
    have f := hl.fits.2.2.2.2.1 j; have q := hl.parts j
    have e : piecePlan R i 0 kept j = (ndeal (R.cntP kept) R.wd, ndeal (R.cntQ kept) R.wd) := if_pos ⟨rfl, up, hj⟩
    cases kept
    · exact ⟨e ▸ f.2.1, q.2.1⟩
    · exact ⟨e ▸ f.2.2.1, q.2.2.1⟩
  refine ⟨fun a g k c hg e1 e2 e3 ba => ?_, fun a g k s c hg e1 e2 e3 e4 ba => ?_⟩
  · subst e1 e2
    exact (dealIn_spec O up hh.ok hh.toParams Md.P hO hk.size hk.bnd (fun j hj l hl => hk.srcP hj hl) hg hi (.inl rfl) e3 ba (by omega) (by omega)
      hl.bnd hl.small hl.size fun j hj => ⟨(pc j hj).1.1, by rw [encZ_P]; exact (pc j hj).2.1⟩).mono fun _ _ h => h.2
  · subst e1 e2 e3
    exact (dealIn_spec O up hh.ok hh.toParams Md.q hO hk.size hk.bnd (fun j hj l hl => hk.srcQ hj hl) hg hi (.inr ⟨rfl, rfl⟩) e4 ba (by omega) (by omega)
      hl.bnd hl.small hl.size fun j hj => ⟨(pc j hj).1.2, by
        rw [encZ_Q, show lenZ 16291530649 _ = lenP _ from lenZ_P _, ← (show (del j).p.length = ndeal (R.cntP kept) R.wd from (pc j hj).1.1)]; exact (pc j hj).2.2⟩).mono fun _ _ h => h.2
theorem shares_spec {inp ix d : Vec} {y : Got} {rc : Nat} {x : Reply} (hd' : IsD R d) (hl : Located (runPlan R i 0 rc) y inp ix)
    (e1 : x.prv.plain = y.1.x.prv.plain) (e2 : x.prv.kept = y.1.x.prv.kept) :
    j_shares.Does O [] [sx, inp, ix, hd, ks, d] fun _ out => Only sx (out 0) [(oA R, oX R)] ∧
      Shares R i (R.shP v i [x]) (R.shQ v i [x]) (out 0) := by
  have G := geo up hh.ok; have l := G.len; have c := counts up hh.ok; have ps := (places_small up hh.ok hh.toParams).1
  obtain ⟨sd, d0, d1, d2, d3, -, -, -, -, -, -, -, -, d12, d13, d14, d15, -, -⟩ := hd'.all
  have o1 : oB R = oA R + 8 * R.cntP false := rfl
  have o2 : oQ0 R = oB R + 8 * R.cntP true := rfl
  have o3 : oQ1 R = oQ0 R + 4 * R.cntQ false := rfl
  have o4 : oX R = oQ1 R + 4 * R.cntQ true := rfl
  have o5 : oX R ≤ oE R := by simp only [oE, oC, oN, oZ, oY]; omega
  have o6 : oX R ≤ sx.size := by
    have a := hh.eng; have : esK R = oE R - oA R := rfl
    have : oA R = outEnd R := rfl
    omega
  have sz := hh.size; have bh := hh.bnd; have bs := hh.bsx; have sk := hk.size; have si := hl.size
  obtain ⟨p1, p2⟩ := hh.toParams.pos
  have m0 : i ∈ R.recv false ↔ rd hd 10 < gE R false := by
    rw [← p2, G.mem_recv p1]; simp [gO]
  have m1 : i ∈ R.recv true ↔ gO R true ≤ rd hd 10 := by
    have : gE R true = R.places.length := by
      unfold gE; split
      · rfl
      · rename_i k
        have k : R.kind ≠ .reshare := by simpa using k
        simp [Par.recv, k, Par.places, (l.2.2.2.2.2.2.2.1 k).2]
    rw [← p2, G.mem_recv p1, this]; omega
  have sP : ∀ n, R.shP v i [x] (.inl n) = R.share ptP v.s.p false (fun j => (y.1.x.prv.plain j).p) i n ∧
      R.shP v i [x] (.inr n) = R.share ptP v.s.p true (fun j => (y.1.x.prv.kept j).p) i n := fun n => by rw [← e1, ← e2]; exact ⟨rfl, rfl⟩
  have sQ : ∀ n, R.shQ v i [x] (.inl n) = R.share ptQ v.s.q false (fun j => (y.1.x.prv.plain j).q) i n ∧
      R.shQ v i [x] (.inr n) = R.share ptQ v.s.q true (fun j => (y.1.x.prv.kept j).q) i n := fun n => by rw [← e1, ← e2]; exact ⟨rfl, rfl⟩
  vc_start
  vc_call fun g hg => kIn_geo O up hh.ok hh.toParams false g 0 hg rfl
  have A := h_j_kgeo
  obtain ⟨-, -, g1, -, -, -, -, g6⟩ := A.get
  have n1 : (rd d 12 + rd g 1 - 1) / rd g 1 = ndeal (R.cntP false) R.wd := by rw [d12, g1]; rfl
  have n2 := ndeal_le (c := R.cntP false) (w := R.wd) (by omega)
  vc_cut Only sx₀ sx [(oA R, oX R)] ∧ (i ∈ R.recv false → W8 sx (oA R) (R.cntP false) (fun n => R.shP v i [x] (.inl n)) ∧
    W4 sx (oQ0 R) (R.cntQ false) fun n => R.shQ v i [x] (.inl n))
  · vc_split
    · obtain ⟨cP, cQ⟩ := kIn_both O hO up hh hk hl false (m0.2 (by omega))
      vc_call fun a h1 h2 => cP a _ 0 (rd d 12) A rfl d12 h1 h2
      have B := h_j_dealIn; have sB := sz_sx'
      vc_step 1
      obtain ⟨rfl, -⟩ := h_j_bytes
      vc_call fun a h1 h2 => cQ a _ 0 _ (rd d 14) A rfl (congrArg _ n1) d14 h1 h2
      vc
      obtain ⟨t1, t2, t3⟩ := kIn_two (u := rd d 0) (w := rd d 2) bs (by omega) B (by omega) h_j_dealIn (by omega) (by omega)
      refine ⟨(Only.refl bs []).trans t1 (by simp; omega), fun _ => ⟨?_, ?_⟩⟩
      · exact d0 ▸ w8_iff.2 ((w8_iff.1 t2).congr fun n _ => (sP n).1.symm)
      · exact d2 ▸ w4_iff.2 ((w4_iff.1 t3).congr fun n _ => (sQ n).1.symm)
    · vc
      exact ⟨Only.refl bs _, fun h => absurd (m0.1 h) (by omega)⟩
  obtain ⟨u1, u2⟩ := hcut
  have b2 := u1.2.1; have s2 := u1.1
  vc_call fun g hg => kIn_geo O up hh.ok hh.toParams true g 1 hg rfl
  have A := h_j_kgeo
  obtain ⟨-, -, g1, -, -, -, g5, -⟩ := A.get
  have n1 : (rd d 13 + rd g 1 - 1) / rd g 1 = ndeal (R.cntP true) R.wd := by rw [d13, g1]; rfl
  have n2 := ndeal_le (c := R.cntP true) (w := R.wd) (by omega)
  vc_split
  · obtain ⟨cP, cQ⟩ := kIn_both O hO up hh hk hl true (m1.2 (by omega))
    vc_call fun a h1 h2 => cP a _ 1 (rd d 13) A rfl d13 h1 h2
    have B := h_j_dealIn; have sB := sz_sx'
    vc_step 1
    obtain ⟨rfl, -⟩ := h_j_bytes
    vc_call fun a h1 h2 => cQ a _ 1 _ (rd d 15) A rfl (congrArg _ n1) d15 h1 h2
    vc
    obtain ⟨t1, t2, t3⟩ := kIn_two (u := rd d 1) (w := rd d 3) b2 (by omega) B (by omega) h_j_dealIn (by omega) (by omega)
    refine ⟨u1.trans t1 (by simp; omega), fun h => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
    · exact w8_iff.2 (t1.w (w8_iff.1 (u2 h).1) (by simp; omega))
    · exact w4_iff.2 (t1.w (w4_iff.1 (u2 h).2) (by simp; omega))
    · exact d1 ▸ w8_iff.2 ((w8_iff.1 t2).congr fun n _ => (sP n).2.symm)
    · exact d3 ▸ w4_iff.2 ((w4_iff.1 t3).congr fun n _ => (sQ n).2.symm)
  · vc
    exact ⟨u1, u2, fun h => absurd (m1.1 h) (by omega)⟩
end
end Threshold.JPf
