import Faest.QProof.HopGateA
import Faest.QProof.HopGateFin
import Faest.QProof.Hybrid
/-! One signing query of the gate hop. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
namespace HG
open HG0
variable {C : Ctx} {k : C.Key} {pk : PK C.P}

theorem z_hash {t : Tag} (ht : t ≠ .H5) (inp n) : (C.hash t inp n).AtMost isH5 0 :=
  atMost_query.2 ⟨fun h => absurd (of_decide_eq_true h) ht, fun _ => trivial⟩
theorem z_bind {α β : Type} {p : Prog C.O α} {f : α → Prog C.O β} {n} (h : p.AtMost isH5 0)
    (hf : ∀ a, (f a).AtMost isH5 n) : (p.bind f).AtMost isH5 n := by
  simpa using AtMost.bind h hf
theorem z_sample (n) : (C.sampleUntil n : Prog C.O _).AtMost isH5 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine z_bind (atMost_bits _ _) fun a => ?_
    split
    · trivial
    · exact z_bind ih fun _ => trivial
theorem z_head (msg) : (head C pk msg).AtMost isH5 0 :=
  z_bind (z_hash (by decide) _ _) fun _ => z_bind (atMost_bits _ _) fun _ => z_bind (atMost_bits _ _) fun _ =>
    z_bind (z_sample _) fun _ => trivial
theorem z_vec (n l) : (vec (bits n) l : Prog C.O _).AtMost isH5 0 := by
  simpa using atMost_vec (p := isH5) (S := C.O) (atMost_bits n 0) l
theorem z_coins (n) : (coins C n).AtMost isH5 0 :=
  z_bind (atMost_bits _ _) fun _ => z_bind (z_vec _ _) fun _ => z_bind (atMost_bits _ _) fun _ =>
    z_bind (z_vec _ _) fun _ => z_bind (z_vec _ _) fun _ => trivial
theorem z_stageA (mu δ ivpre nodes coms) : (stageA C mu δ ivpre nodes coms).AtMost isH5 0 := by
  refine z_bind (z_hash (by decide) _ _) fun iv => z_bind ?_ fun uh => z_bind ?_ fun _ => trivial
  · unfold uhash; split
    · trivial
    · exact z_hash (by decide) _ _
  · refine z_bind ?_ fun _ => z_hash (by decide) _ _
    simpa using atMost_mapList (p := isH5) (S := C.O) (n := 0)
      (f := fun l => C.hash .H1 (bitsL l) (2 * C.P.lam)) fun _ _ => z_hash (by decide) _ _
theorem nc_hash (t i n) : NoCoin (C.hash t i n) := fun _ => trivial
theorem nc_stageA (mu δ ivpre nodes coms) : NoCoin (stageA C mu δ ivpre nodes coms) := by
  refine (nc_hash _ _ _).bind fun iv => NoCoin.bind ?_ fun uh => NoCoin.bind ?_ fun _ => noCoin_pure _
  · unfold uhash; split
    · trivial
    · exact nc_hash _ _ _
  · exact (noCoin_mapList (fun _ => nc_hash _ _ _) _).bind fun _ => nc_hash _ _ _
theorem nc_gatesReal (iv off l) : NoCoin (C.gatesReal iv off l) :=
  noCoin_mapList (fun _ => (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ => noCoin_pure _) _
theorem nc_gates4 (iv δ tail kn) : NoCoin (gates4 C iv δ tail kn) :=
  noCoin_mapList (fun _ => (nc_hash _ _ _).bind fun _ => noCoin_pure _) _

def xO (B : Fn C.P.M) (h : Hd C) {n} (ω : Om C n) : Mid C :=
  det B (stageA C h.mu (C.chalOf h.a3) ω.1 ω.2.1.toList ω.2.2.1)

theorem xO_iv (B h n) (ω : Om C n) : (xO B h ω).iv = (B (SimBad.enc4 C (ω.1, h.mu))).setWidth 128 := by
  simp only [xO, stageA, det_bind]; rfl
theorem xO_shape (B h n) (ω : Om C n) : C.Shape (xO B h ω).R := by
  simp only [xO, stageA, det_bind]; exact shaped_streams ..

def hidL (B : Fn C.P.M) (h : Hd C) {n} (ω : Om C n) : List Query :=
  if offO C h (xO B h ω) ω = 0 then [] else
    (List.range C.P.nmult).map (hidPt C (xO B h ω).iv
      (known C (C.chalOf h.a3) (preO C (C.chalOf h.a3) (xO B h ω) ω)) (offO C h (xO B h ω) ω))

theorem hid_prob (hC : C.OK) {B : Fn C.P.M} (hB : ¬ SimBad.Fat fun x => B (SimBad.enc4 C x)) (h n) (x0 : Query) :
    avg (fun ω : Om C n => ind (x0 ∈ hidL B h ω)) ≤ C.P.lam / 2 ^ 128 * (1 / 2 ^ C.P.lam) := by
  have hP := hC.params
  have hn := hP.nmult_lt
  let iv0 := ofBits 128 x0.inp
  let e0 := (ofBits 32 (x0.inp.drop 128)).toNat
  let X0 : C.Key := ofBits _ (x0.inp.drop 160)
  have key : ∀ ivpre (nodes : Vector C.Key n) coms,
      avg (fun p => ind (x0 ∈ hidL B h ((ivpre, nodes, coms, p) : Om C n))) ≤
        ind ((B (SimBad.enc4 C (ivpre, h.mu))).setWidth 128 = iv0) * (1 / 2 ^ C.P.lam) := by
    intro ivpre nodes coms
    let x := det B (stageA C h.mu (C.chalOf h.a3) ivpre nodes.toList coms)
    have hx : C.Shape x.R := xO_shape B h n (ivpre, nodes, coms, (.replicate _ 0, 0))
    have hu : avg (fun t : PreT C => ind ((C.labels (C.verifierCols (C.chalOf h.a3) t.2.1 x.R)).getD e0 0
        ^^^ t.1.setWidth _ = X0)) = 1 / 2 ^ C.P.lam := by
      rw [avg_prod, avg_comm]
      haveI : Nonempty (Vector (BitVec C.P.ell) (C.P.tau - 1) × Vector C.K 10) :=
        ⟨(.replicate _ 0, .replicate _ 0)⟩
      refine (avg_congr fun b => ?_).trans (avg_const _)
      have := ((Reg.xor_left ((C.labels (C.verifierCols (C.chalOf h.a3) b.1 x.R)).getD e0 0)).comp
        (Reg.setWidth hP.ell_ge)).ind_eq X0
      rw [this, card_bitVec]; simp
    rw [← hu, ← reg_signerPre hP hC.tables hx (C.chalOf h.a3), ← avg_mul_left]
    refine avg_mono fun p => ?_
    rw [← ind_and]
    refine ind_mono fun hm => ?_
    unfold hidL at hm
    split at hm
    · cases hm
    obtain ⟨e, he, hq⟩ := List.mem_map.1 hm
    have he := List.mem_range.1 he
    have hi := congrArg Query.inp hq
    simp only [hidPt] at hi
    refine ⟨?_, ?_⟩
    · rw [← xO_iv B h n (ivpre, nodes, coms, p)]; simp only [iv0, ← hi, parse_h5_iv]
    · have : e0 = e := by simp only [e0, ← hi]; exact parse_h5_e _ _ (by omega)
      simp only [X0, ← hi, parse_h5_lab, this]
      rw [← verifierCols_setHid _ _ _ p.1, T3_labels' hP (hx.setHid _ _)]
      rfl
  have hiv := SimBad.avg_iv (fun x => B (SimBad.enc4 C x)) h.mu iv0
  simp only [hB, not_false_eq_true, true_and] at hiv
  haveI : Nonempty (Vector C.Key n) := ⟨.replicate _ 0⟩
  haveI : Nonempty (Vector C.Com C.P.tau) := ⟨.replicate _ 0⟩
  rw [avg_prod]
  have h2 := Rat.mul_le_mul_of_nonneg_right hiv
    (Rat.le_of_lt (one_div_pos (t := 2 ^ C.P.lam) (Rat.pow_pos (by decide))))
  rw [← avg_mul_right] at h2
  refine Rat.le_trans (avg_mono fun ivpre => ?_) h2
  rw [avg_prod]
  refine avg_le fun nodes => ?_
  rw [avg_prod]
  exact avg_le fun coms => key _ _ _

variable {LT : List Query} {d : Nat}

theorem pull {α β : Type} (hT : ∀ x ∈ LT, isH5 x = true) {p : Prog C.O α} (hp : p.AtMost isH5 0)
    (g : α → Prog C.O β) (B : Fn C.P.M) (F : Fn C.P.M → β → Rat) :
    E0 LT (fun H => (p.bind g).ev (mix LT B H) (F H)) =
      p.ev B fun a => E0 LT fun H => (g a).ev (mix LT B H) (F H) := by
  unfold E0
  rw [← HG0.Es_ev]
  refine Es_congr fun H => ?_
  rw [HG0.ev_bind]
  refine HG0.ev_free hp (fun q hq => ?_) _
  have : q ∉ LT := fun e => by rw [hT q e] at hq; cases hq
  simp only [mix, this, ite_false]

theorem back_eq (hP : ParamsOK C.P) (hL : ∀ iv e X, (⟨.H5, C.h5Input iv e X⟩ : Query) ∈ LT) (B h n)
    (ω : Om C n) (s) (F : Option Bits → V C → Fn C.P.M → Rat) (H) :
    Es (hidL B h ω) (fun H' => (back C k pk false true h (xO B h ω) ω s).ev (mix LT B H')
      fun r => F r.1 r.2.1 (wr r.2.2 (mix LT B H'))) H =
    (back C k pk true true h (xO B h ω) ω s).ev (mix LT B H) fun r => F r.1 r.2.1 (wr r.2.2 (mix LT B H)) := by
  unfold hidL back
  by_cases h0 : offO C h (xO B h ω) ω = 0
  · simp only [h0, ite_true, BEq.rfl, Bool.and_self, Es_nil]
  · have hb : (offO C h (xO B h ω) ω == 0) = false := by simpa using h0
    simp only [h0, hb, ite_false, Bool.and_false, Bool.false_eq_true, ite_true]
    rw [Es_wr _ _ (hidPt_inj hP _ _ _), HG0.ev_bind, HG0.ev_vec_bits]
    refine avg_congr fun tail => ?_
    rw [mix_wr (by
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
      exact hL _ _ _)]
    simp only [HG0.ev_bind, HG0.ev_det _ (nc_gatesReal _ _ _), HG0.ev_det _ (nc_gates4 _ _ _ _), HG0.ev_pure]
    have := gates_eq hP (mix LT B H) (xO B h ω).iv (C.chalOf h.a3) (preO C (C.chalOf h.a3) (xO B h ω) ω) h0 tail
    unfold hidW at this
    unfold offO hidW
    rw [this]
    simp only [out, HG0.wr_append, HG0.wr_nil]

theorem step (hC : C.OK) (hn : LT.Nodup) (hT : ∀ x ∈ LT, isH5 x = true)
    (hL : ∀ iv e X, (⟨.H5, C.h5Input iv e X⟩ : Query) ∈ LT) {t : Nat} {r : Rat}
    (hr : C.P.lam / 2 ^ 128 * (1 / 2 ^ C.P.lam) * t ≤ r * r) (msg) :
    StepI (fun B => ¬ SimBad.Fat fun x => B (SimBad.enc4 C x)) (fun _ => True) LT t (2 * r) d
      (hW C k pk false true) (hW C k pk true true) (.sign msg) := by
  intro s B φ K hB _ hφ hK
  simp only [hW, sgn]
  rw [pull hT (z_head msg), pull hT (z_head msg), ← HG0.ev_const (head C pk msg) B (NN LT φ)]
  refine HG0.tri_ev _ _ fun h => ?_
  rw [pull hT (z_coins _), pull hT (z_coins _), ev_coins, ev_coins]
  have e : ∀ p (ω : Om C (C.revealed (C.chalOf h.a3)).length), (E0 LT fun H => (mid C k pk p true h ω s).ev (mix LT B H)
      fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H)) = E0 LT fun H =>
        (back C k pk p true h (xO B h ω) ω s).ev (mix LT B H)
          fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H) := fun p ω => by
    unfold mid
    rw [pull hT (z_stageA _ _ _ _ _), HG0.ev_det _ (nc_stageA _ _ _ _ _)]; rfl
  rw [avg_congr (e false), avg_congr (e true)]
  have := resample_avg hn hφ (hidL B h (n := (C.revealed (C.chalOf h.a3)).length)) (by
      intro ω x hx
      unfold hidL at hx
      split at hx
      · cases hx
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact hL _ _ _)
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))))
      (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))))
    (fun x _ => hid_prob hC hB h _ x) hr
    (fun ω H' ψ => (back C k pk false true h (xO B h ω) ω s).ev (mix LT B H')
      fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H')) ψ) (fun ω H' => HG0.ev_QF _ _ fun r => hK _ _ _)
  rw [avg_congr (g := fun ω => E0 LT fun H => (back C k pk true true h (xO B h ω) ω s).ev (mix LT B H)
          fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H)) (f := fun ω => E0 LT fun H => Es _ _ H) fun ω =>
    congrArg (E0 LT) (funext fun H => back_eq hC.params hL B h _ ω s (fun a b G => K a b G (φ H)) H)] at this
  exact this

end HG
end Ctx
end Faest
