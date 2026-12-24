import MoulinProg.CValK
import MoulinProg.CPart
/-! Numbers and the row of the check of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
/-- A contract at scalars that are equal to those of the call. -/
theorem _root_.Threshold.Lang.Proc.Does.at {p : Lang.Proc} {O : Oracle} {xs : List Nat} {bs : List Vec} {P : Nat → (Nat → Vec) → Prop} (h : p.Does O xs bs P)
    (xs' : List Nat) (e : xs' = xs) : p.Does O xs' bs P := e ▸ h
theorem Hdr.but {R i ep es mx hd px sx sx' p} (H : Hdr R i ep es mx hd px sx) (k : But p sx sx') : Hdr R i ep es mx hd px sx' :=
  { H with eng := by rw [k.size]; exact H.eng, bsx := k.bnd }
theorem LogK.but {R i f s u lg hd px sx px' sx'} (h : LogK R i f s u lg hd px sx) (hs : sx'.size = sx.size)
    (k : ∀ n, 8192 ≤ n → n < f.oc → rd sx' n = rd sx n) : LogK R i f s u lg hd px' sx' := by
  have l := h.low; have g := h.high
  exact ⟨Wd.keep h.b hs fun n _ _ => k n (by omega) (by omega), Wd.keep h.q1 hs fun n _ _ => k n (by omega) (by omega),
    fun d => Wd.keep (h.a d) hs fun n _ _ => k n (by omega) (by omega), fun d => Wd.keep (h.q0 d) hs fun n _ _ => k n (by omega) (by omega),
    fun d => Wd.keep (h.x d) hs fun n _ _ => k n (by omega) (by omega), fun d => Wd.keep (h.y d) hs fun n _ _ => k n (by omega) (by omega),
    fun d => Wd.keep (h.z d) hs fun n _ _ => k n (by omega) (by omega), l, g, h.room⟩
/-- The numbers that the programs read. -/
structure NumK (R : Par) (f : OffK) (hd d : Vec) : Prop where
  sd : d.size = 11
  dv : rd d 0 = f.a ∧ rd d 1 = f.b ∧ rd d 2 = f.q0 ∧ rd d 3 = f.q1 ∧ rd d 4 = f.x ∧ rd d 5 = f.y ∧ rd d 6 = f.z ∧ rd d 7 = f.oc ∧ rd d 8 = f.pc ∧
    rd d 9 = 972 ∧ rd d 10 = R.M2
  pw : True ∧ True ∧ True ∧ True ∧ True ∧ 1 ≤ R.M2 ∧ R.M2 ≤ 6655
  c1 : R.c1 = R.nsm + 12 * (4 + 1944 + 2 * R.M2)
  kind : R.k = 15 ∧ R.nsm = 31814 ∧ R.nP = 4265 ∧ R.nq = 3926 ∧ nsq R = 22628 ∧ nprod R = 45475 ∧ nrel R = 42646 ∧ R.M2 = 338
  f : rd hd 3 = R.f ∧ 1 ≤ R.f ∧ R.f ≤ 63 ∧ rd hd 5 = R.K ∧ rd hd 7 = R.S.length ∧ 2 * R.f + 1 ≤ R.S.length ∧ R.places = R.S
theorem numK {R : Par} {i f hd d} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (ok : R.Ok) (H : Params R i hd) (hd' : OffK.In f R d) : NumK R f hd d := by
  obtain ⟨-, -, a3, a4, -, -, a7, a8, -⟩ := sizesK hk hp ok
  obtain ⟨-, -, p3, -, p5, -, p7, -⟩ := H.par
  have g : ∀ k, rd d k = [f.a, f.b, f.q0, f.q1, f.x, f.y, f.z, f.oc, f.pc, 972, R.M2].getD k 0 := fun _ => rd_of_toList hd'
  exact ⟨size_of_toList hd', ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10⟩, ⟨trivial, trivial, trivial, trivial, trivial, a3, a4⟩,
    rfl, ⟨a7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, p3, ok.f_pos, ok.f_le, p5, p7, ok.S_len, by rw [Par.places, a8, List.append_nil]⟩
/-- The elements of the check among the working values. -/
theorem eltsK {R : Par} {i f s u lg hd px sx} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (ok : R.Ok) (G : LogK R i f s u lg hd px sx) (hi : i ∈ R.D)
    (k n : Nat) (h : k + n ≤ 1944 + 2 * R.M2 + 4) : WE sx (f.a + 8 * R.nsm + 96 * k) n fun j => R.layout.elt (k + j) s := by
  have a : W8 sx (f.a + 8 * R.nsm) (12 * (1944 + 2 * R.M2 + 4)) fun t => s (.inl (R.nsm + t)) :=
    Wd.sub (G.a hi) (by unfold Par.c1; omega)
  refine ((WE.of_w8 a).sub h).congr fun j hj => ?_
  rw [elt_eq hk hp ok s (by omega)]
  simp only [eltAt, Nat.add_assoc]
def SegAt (q0 q : Vec) (l : List (Nat × Nat)) (a : Nat) : Prop := SegOk q l ∧ (∀ z, z < 12 → rd q z = rd q0 z) ∧ rd q 13 ≤ a ∧ rd q 14 ≤ a
theorem seg_at {q0 q : Vec} {l a} (n k : Nat) (h : SegAt q0 q l a) (hl : l.length < 32) (hb : n ≤ 2 ^ 25 ∧ k < 128 ∧ a ≤ 2 ^ 38) :
    j_cseg.Does O [n, k] [q] fun _ out => SegAt q0 (out 0) (l ++ [(n, k)]) (a + 2 ^ 32) := by
  have m : n * k ≤ 2 ^ 25 * 128 := Nat.mul_le_mul hb.1 (Nat.le_of_lt hb.2.1)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact (seg_spec O n k h1 hl (by omega)).mono fun _ out ⟨a1, a2, a3, a4⟩ => ⟨a1, fun z hz => (a2 z hz).trans (h2 z hz), by omega, by omega⟩
theorem rowk_gen {R : Par} {i ep es mx hd px sx d f s u lg q n} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx)
    (hd' : OffK.In f R d) (G : LogK R i f s u lg hd px sx) (hq : q = zeros 128) (hn : n.size = 5)
    (sqs : ∀ t, t < nsq R → (prodsOf lg s).getD t (0, 0) = (s (.inl t), s (.inl t))) :
    j_rowk.Does O [] [q, n, d] fun _ out => rd (out 1) 0 = R.c1 - 12 ∧ rd (out 1) 1 = R.nP ∧ rd (out 1) 2 = R.nq ∧ rd (out 1) 3 = nrel R ∧
      rd (out 1) 4 = f.a + 8 * R.nsm ∧ (i ∈ R.D → ∀ tl : Vec, tl.size = 6240 → RowOk (rowK R lg s) sx tl (out 0)) := by
  subst hq
  obtain ⟨sd, ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩, ⟨w0, w1, w2, w3, w4, w5, w6⟩, c1, kd, f3, f1, f2, f5, f7⟩ := numK hk hp H.ok H.toParams hd'
  obtain ⟨-, -, -, -, a5, -, -, -, a9, a10⟩ := sizesK hk hp H.ok
  have sh := H.size; have bh := H.bnd; have hi := G.high; have ro := G.room; have en := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  unfold chkSec at ro
  vc_start
  vc_step 6
  vc_call seg_at O (a := 0) _ _ ⟨SegOk.nil (by simp) (by simp [rd_wr, rd_zeros]), fun _ _ => rfl, by simp [rd_wr, rd_zeros], by simp [rd_wr, rd_zeros]⟩ (by decide) (by decide)
  iterate 11 vc_call seg_at O _ _ h_j_cseg (by simp) (by decide)
  obtain ⟨so, same, -, -⟩ := h_j_cseg
  replace so : SegOk q (segK R) := by rw [segK, if_neg (by rw [kg_of hk hp H.ok]; decide)]; exact so
  have q13 := so.prods; have q14 := so.rels; have sq := so.size
  have v : rd q 0 = 1 ∧ rd q 1 = nsq R ∧ rd q 2 = f.a ∧ rd q 5 = f.x ∧ rd q 6 = f.y ∧ rd q 8 = 0 ∧ rd q 9 = 0 ∧ rd q 11 = R.M2 := by
    simp [same, rd_wr, rd_zeros, d0, d4, d5, nsq, Par.M2]
  vc
  have r : ∀ z, z ≠ 7 → rd (wr q 7 (rd q 13)) z = rd q z := fun z hz => rd_wr_ne hz
  refine ⟨by simp [rd_wr, hn]; omega, by simp [rd_wr, hn]; omega, by simp [rd_wr, hn]; omega, by simp [rd_wr, hn]; omega,
    by simp [rd_wr, hn]; omega, fun dl tl ht => ?_⟩
  refine ⟨H.bsx, en.2.2.2, ⟨by rw [rd_wr_same (by omega)]; exact q13.trans a9, by rw [r 8 (by decide)]; exact v.2.2.2.2.2.1,
    by rw [r 9 (by decide)]; exact v.2.2.2.2.2.2.1, by rw [r 11 (by decide)]; exact v.2.2.2.2.2.2.2⟩,
    ⟨w5, w6, a5, Nat.zero_le _, (by decide : 0 < 2 ^ 30)⟩,
    ⟨so.keep (by simp [sq]) fun k _ => r k (by omega), by show (segK R).length ≤ 32; unfold segK; split <;> decide, by rw [r 13 (by decide)]; omega,
      by rw [r 14 (by decide)]; omega⟩, ?_, ?_, ht, nofun⟩
  · rw [r 0 (by decide), r 1 (by decide), r 2 (by decide), v.1, v.2.1, v.2.2.1, if_pos rfl]
    refine ⟨by show nsq R ≤ nprod R; omega, ⟨by have := (G.a dl).1; omega, fun t ht => ?_⟩, fun t ht => ?_⟩
    · rw [(G.a dl).2 t (by omega)]; simp only [rowK, sqs t ht]
    · simp only [rowK, sqs t ht]
  · rw [r 1 (by decide), r 5 (by decide), r 6 (by decide), v.2.1, v.2.2.2.1, v.2.2.2.2.1]
    exact ⟨G.x dl, G.y dl⟩
theorem rowk_spec {R : Par} {i ep es mx hd px sx d f s u cs q n} (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx)
    (hd' : OffK.In f R d) (G : LogK R i f s u (R.log cs) hd px sx) (hq : q = zeros 128) (hn : n.size = 5) :
    j_rowk.Does O [] [q, n, d] fun _ out => rd (out 1) 0 = R.c1 - 12 ∧ rd (out 1) 1 = R.nP ∧ rd (out 1) 2 = R.nq ∧ rd (out 1) 3 = nrel R ∧
      rd (out 1) 4 = f.a + 8 * R.nsm ∧ (i ∈ R.D → ∀ tl : Vec, tl.size = 6240 → RowOk (rowK R (R.log cs) s) sx tl (out 0)) :=
  rowk_gen O hk hp H hd' G hq hn (squaresK hk hp H.ok cs s)
end Threshold.JPf
