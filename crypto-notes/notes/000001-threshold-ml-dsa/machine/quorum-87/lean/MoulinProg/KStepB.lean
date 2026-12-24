import MoulinProg.KStepA
import MoulinProg.KPlan
/-! Contract: the reply to round 2. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kEncM {m : Msg} (h1 : m.ent = .nil) (h2 : m.give = .nil) (h3 : m.plain = fun _ => .nil) (h4 : m.kept = fun _ => .nil) :
    encM (m, []) = body m.sum ++ body m.tell := by
  have z : body .nil = [] := rfl
  simp [encM, h1, h2, h3, h4, z]
theorem Shares.only {R i s u a b rs} (h : Shares R i s u a) (k : Only a b rs) (d : ∀ r ∈ rs, oX R ≤ r.1 ∨ r.2 ≤ oA R) : Shares R i s u b := by
  have e : oB R = oA R + 8 * R.cntP false ∧ oQ0 R = oB R + 8 * R.cntP true ∧ oQ1 R = oQ0 R + 4 * R.cntQ false ∧ oX R = oQ1 R + 4 * R.cntQ true :=
    ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨fun x => ⟨k.w (h.a x).1 fun r hr => by have := d r hr; omega, k.w (h.a x).2 fun r hr => by have := d r hr; omega⟩,
    fun x => ⟨k.w (h.b x).1 fun r hr => by have := d r hr; omega, k.w (h.b x).2 fun r hr => by have := d r hr; omega⟩⟩
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {k : Key} {hd px a ks d inp ix res : Vec} {s : Val → FP}
  {cs : List Common} (hO : Tied O o) (kb : KB R) (hh : HdrK R i hd px a) (hk : Keys o R i rid v.s key hd ks) (hd' : IsD R d)
variable {tr : List Reply} {y : Got} {rc t : Nat} {c : Common} {ok : Place → Bool} (hs : StepIn o R i rid v tr y rc c cs hd inp ix res t)
include hO kb hh hk hd' hs
set_option maxHeartbeats 800000 in
theorem step3_spec (h0 : tr = []) (hdi : Dithers o R i rid ks v.blk y.1.x.com.word) :
    let x : Reply := ⟨c, { y.1.x.prv with ok := ok }⟩
    j_step3.Does O [t] [a, hd, ks, inp, ix, d] fun e out => Only a (out 0) [(oA R, oC R), (t, a.size)] ∧
      Shares R i (R.shP v i [x]) (R.shQ v i [x]) (out 0) ∧ R.Form i 0 x ∧ R.test [] c ∧ (R.send v key i [x]).ent = .nil ∧ (R.send v key i [x]).seeds = [] ∧
      Text (out 0) t e (encM (R.send v key i [x], [])) ∧ e + 64 ≤ t + mxK R + 4096 ∧ e + 64 < t + (2 ^ 25 - 2 ^ 19) := by
  subst h0
  intro x
  have up := kb.unpacked.1; have nr := kb.unpacked.2; have ok' := hh.ok
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := row_lay up hh
  obtain ⟨sd, d0, d1, -, d3, d4, -, -, -, -, -, -, -, -, d16⟩ := hd'.row
  obtain ⟨-, -, -, -, -, -, pD, pS⟩ := places_small up ok' hh.toParams
  obtain ⟨pl, pS⟩ := pS nr
  obtain ⟨e1, -, e3, -, e5, -⟩ := hh.par
  have L : Located (runPlan R i 0 rc) y inp ix := hs.loc
  obtain ⟨f1, -, f3, -, f5, -⟩ := L.fits
  have st := hs.start
  have ba := hh.bsx; have bh := hh.bnd; have sh := hh.size; have fl := ok'.f_le
  have hg := kb.key ok'
  have nb : R.kind ≠ .batch := by rw [hg]; exact nofun
  obtain ⟨k15, -, -, n1, n2, -⟩ := numG hg ok'
  have c0 := (cntG hg).1
  have nq : nsq R = 22628 := rfl
  have wd : c.word = .none := by
    have hw := hs.word
    have : (runPlan R i 0 rc).word = (0, 0) := by simp [runPlan, wordPlan, nb]
    rw [this] at f3
    cases e : y.1.x.com.word <;> rw [e] at f3 hw <;> first | exact hw | cases f3.1 | cases f3
  have form : R.Form i 0 x := by
    rw [Par.Form, if_neg up]
    refine ⟨hs.sum ▸ f1, ?_, fun L h => ?_, fun _ j => ⟨fun h => ?_, fun h => ?_⟩⟩
    · show R.WordOk 0 c.word
      rw [wd]; simp [Par.WordOk, nb]
    · simp [Par.lst, up, nr, k15] at h
    · have := (f5 j).2.1; simpa [runPlan, piecePlan, up, h] using this
    · have := (f5 j).2.2.1; simpa [runPlan, piecePlan, up, h] using this
  have test : R.test [] c := by
    rw [Par.test, if_neg nr, if_neg up]; simp [Par.testKB, k15]
  have snd : R.send v key i [x] = { sum := if i ∈ R.D then ⟨R.reveal v i [c] (R.shP v i [x]), []⟩ else .nil } := by
    rw [Par.send, if_neg nr, if_neg up]
    by_cases hi : i ∈ R.D <;> simp [Par.sendKB, k15, nb, hi, x]
  have rev : R.reveal v i [c] (R.shP v i [x]) = addPad v.s.p (.show 3) R.D i
      (tab (nsq R) fun j => R.wt ptP i * (R.shP v i [x] (.inl j) * R.shP v i [x] (.inl j))) := by
    have e : R.lens.getD 0 0 = nsq R ∧ rel0 R 1 = 0 := ⟨n2 0 (by decide), n1 1 (by decide)⟩
    rw [reveal_eq [c] _ kb ok' v i (Nat.le_refl 1) (by show 1 < R.k; omega)]
    show addPad _ _ _ _ (tab (R.lens.getD 0 0) fun j => _ * relAt _ R _ (rel0 R 1 + j)) = _
    rw [e.1, e.2]
    exact congrArg _ (kl_tab_congr' fun j hj => by rw [Nat.zero_add, (squares [c] _ kb ok' hj).2.2])
  have txt := kEncM (m := R.send v key i [x]) (by rw [snd]) (by rw [snd]) (by rw [snd]) (by rw [snd])
  have lz : ∀ n, lenZ 16291530649 n = lenP n := fun n => by simp [lenZ]
  have iS : i ∈ R.recv true := by simpa [Par.recv, nr, ← pS] using hh.me
  vc_start
  vc
  vc_call (shares_spec O hO up hh hk (x := x) hd' L rfl rfl)
  obtain ⟨o1, S⟩ := h_j_shares
  have b1 := o1.2.1
  vc_split
  · have hi : i ∈ R.D := pD.2 (by omega)
    have iD : i ∈ R.recv false := by simpa [Par.recv, nr] using hi
    have sq : nsq R ≤ R.cntP false ∧ nsq R ≤ 512 * 4000 ∧ lenP (nsq R) ≤ 200000 := by
      unfold lenP; omega
    vc_call (squares_spec O b1 (by omega) hO kb ok' hh.toParams hk hi (f := fun n => R.shP v i [x] (.inl n))
      (W8.at (S.a iD).1 (k := 0) (by omega) (by omega) fun _ _ => by rw [Nat.zero_add]) (by omega) (by omega) (by rw [d16]; omega))
    obtain ⟨o2, t2⟩ := h_j_squares
    rw [d16] at o2 t2
    rw [← rev] at t2
    have ln : (encP (R.reveal v i [c] (R.shP v i [x]))).length = lenP (nsq R) := by rw [kl_length_encP, rev]; simp [addPad, tab]
    have S2 := S.only o2 (by simp; omega)
    have o3 := o1.trans o2 (ts := [(oA R, oC R), (t, a.size)]) (by simp; omega)
    have q0 : encQ [] = [] := rfl
    have p0 : encP [] = [] := rfl
    vc
    have ee := h_j_bytes.1
    rw [lz, d16] at ee
    refine ⟨by first | exact o3 | (rw [← sz_a]; exact o3), S2, form, test, by rw [snd], by rw [snd], ?_, by omega, by omega⟩
    rw [txt, snd, if_pos hi]
    simp only [body, Vec.nil, q0, p0, List.append_nil]
    exact ⟨t2, by rw [ln]; omega⟩
  · vc
    have hi : i ∉ R.D := fun h => by have := pD.1 h; omega
    refine ⟨o1.trans (Only.refl b1 []) (by simp; omega), S, form, test, by rw [snd], by rw [snd], ?_, by omega, by omega⟩
    rw [txt, snd, if_neg hi]
    exact ⟨⟨show t + 0 ≤ a.size by omega, rfl⟩, rfl⟩
end Threshold.JPf
