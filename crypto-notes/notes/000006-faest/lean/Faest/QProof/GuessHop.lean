import Faest.QProof.GuessStop
import Faest.QProof.HopChal
import Faest.QProof.HopH3
import Faest.QProof.HopCollA
import Faest.QProof.TreeMuQCl
/-! `hop_chal` with the computational form of A5. -/
namespace Faest
open Prog hiding pure bind
open HC
namespace GS
variable {d : Nat} {C : Ctx} {α : Type}

noncomputable def gG (C : Ctx) (H : Fn C.P.M) (z : Bits) : Rat :=
  avg fun r => ind (C.firstCorr r ((H ⟨.H4, C.zH4 (ofBits _ (z.drop (z.length - 128))) (ofBits _ z)⟩).setWidth 128)
    = ofBits _ (z.drop (4 * C.P.lam)))
noncomputable def gam (C : Ctx) (H : Fn C.P.M) (q : Query) : Rat :=
  if q.tag = .H21 ∧ q.inp.length = C.z1Len then gG C H q.inp else 0

theorem gG_nn (H z) : 0 ≤ gG C H z := avg_nonneg fun _ => ind_nonneg _
theorem gam_nn (H q) : 0 ≤ gam C H q := by unfold gam; split; exact gG_nn _ _; exact Rat.le_refl

theorem z1_iv (mu com c cm p) : ofBits 128 ((C.z1 mu com c cm p).drop ((C.z1 mu com c cm p).length - 128)) = p := by
  unfold Ctx.z1
  rw [List.length_append, toBits_length, Nat.add_sub_cancel, List.drop_left]
  simp
theorem z1_c (hP : Ctx.ParamsOK C.P) (mu com c cm p) :
    ofBits C.P.ell ((C.z1 mu com c cm p).drop (4 * C.P.lam)) = c.getD 0 0 := by
  have := hP.tau_ge
  unfold Ctx.z1
  simp only [List.append_assoc]
  rw [← List.append_assoc, List.drop_left' (by simp; omega)]
  obtain ⟨⟨l⟩, hl⟩ := c
  cases l with
  | nil => simp at hl; omega
  | cons a l => simp [bitsL, Vector.getD]

theorem p1G (hP : Ctx.ParamsOK C.P) (k pk msg) (B : Fn C.P.M) (y : Query) :
    avg (fun ω => ind (C.pt1 k pk (xOf B pk msg ω) = y)) ≤ gam C B y * (1 / 2 ^ 128) := by
  have form : ∀ ω : BitVec 128 × C.Key, ∃ com c cm, c.getD 0 0 =
      C.firstCorr ω.2 ((B ⟨.H4, C.zH4 ω.1 (muOf B pk msg)⟩).setWidth 128) ∧
      C.pt1 k pk (xOf B pk msg ω) = ⟨.H21, C.z1 (muOf B pk msg) com c cm ω.1⟩ := fun ω => by
    obtain ⟨iv, uh, com, hs, h1, _, _, _, e⟩ := val_phD B (muOf B pk msg) ω.1 ω.2
    refine ⟨com, (C.g1PreOf ω.2 iv uh).c, C.cmultOf (C.g1PreOf ω.2 iv uh).ubar (hs.map (·.1)) (hs.map (·.2)),
      h1 ▸ c_first ω.2 iv uh, ?_⟩
    unfold xOf; rw [e]; rfl
  by_cases h : ∃ ω, C.pt1 k pk (xOf B pk msg ω) = y
  · obtain ⟨ω0, h0⟩ := h
    obtain ⟨com0, c0, cm0, _, e0⟩ := form ω0
    rw [avg_prod, ← h0, e0]
    unfold gam gG
    rw [ite_eq_left ⟨rfl, Ctx.z1_length ..⟩]
    simp only [z1_iv, z1_c hP, Ctx.ofBits_z1]
    refine Rat.le_trans (avg_mono (g := fun p => ind (p = ω0.1) * avg fun r => ind (C.firstCorr r
        ((B ⟨.H4, C.zH4 ω0.1 (muOf B pk msg)⟩).setWidth 128) = c0.getD 0 0)) fun p => ?_) ?_
    · rw [← avg_mul_left]
      refine avg_mono fun r => ?_
      rw [← ind_and]; refine ind_mono fun hy => ?_
      obtain ⟨com, c, cm, hc, e⟩ := form (p, r)
      rw [e] at hy
      have := Ctx.z1_inj (congrArg Query.inp hy)
      have e1 : p = ω0.1 := this.2.2.2.2
      exact ⟨e1, by rw [← this.2.2.1, hc, ← e1]⟩
    · rw [avg_mul_right, avg_ind_eq, card_bitVec]; push_cast
      rw [Rat.mul_comm]; exact Rat.le_refl
  · rw [avg_congr (g := fun _ => 0) fun ω => ind_false fun hy => h ⟨ω, hy⟩, avg_zero]
    exact Rat.mul_nonneg (gam_nn _ _) (Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide))))

abbrev hS (C : Ctx) (k : C.Key) (pk : PK C.P) := C.logOracles (fun _ => bits _) k pk

theorem ev_log (k pk msg s) (H : Fn C.P.M) (F' : Option Bits → C.Log → Fn C.P.M → Rat) :
    ((hS C k pk (.sign msg) s).ev H fun r => F' r.1 r.2 H) =
      (C.hW false false false k pk (.sign msg) s).ev H fun r => F' r.1 r.2.1 (wr r.2.2 H) := by
  have := ev_sgn (d := 0) k pk msg s (fun r t G _ => F' r t G) false false false H (fun _ => 0)
  simp only [Ctx.hW]
  rw [this]
  simp only [Ctx.logOracles, Prog.ev_bind, Ctx.ev_hash, ev_bits, signRest_eq, ev_noCoin (phD_noCoin _ _ _), ev_pure]
  rw [avg_prod, avg_comm, ← avg_prod (fun p : C.Key × BitVec 128 => V1 k pk msg s (fun r t G _ => F' r t G)
    false false false (xOf H pk msg (p.2, p.1)) H (fun _ : Fin 0 => 0)),
    ← Reg.extract2 (m := C.P.lam + 128) 0 _ _ 128 (by omega) (Nat.le_refl _)]
  refine avg_congr fun t => (ev_tailX k pk msg s (xOf H pk msg (t.extractLsb' C.P.lam 128, t.extractLsb' 0 _)) H
    fun r => F' r.1 r.2 H).trans ?_
  simp only [V1, V2, V3, Z, ev_rd, ev_gr, Bool.false_eq_true, ite_false, List.append_nil, wr_nil]

theorem stepG (hP : Ctx.ParamsOK C.P) {LT} (hn : LT.Nodup) (hT : ∀ x ∈ LT, isT .H21 x = true)
    (hc : Cov LT .H21 C.z1Len) (k pk msg s) (B : Fn C.P.M) (φ : PState C.P.M d)
    (K : Option Bits → C.Log → Fn C.P.M → QState d → Rat) (hK : ∀ r s H, QF (K r s H)) :
    Tri (E0 LT fun H => (hS C k pk (.sign msg) s).ev (mix LT B H) fun r => K r.1 r.2 (mix LT B H) (φ H))
      (E0 LT fun H => (C.hW true false false k pk (.sign msg) s).ev (mix LT B H)
        fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H)) (2 / 2 ^ 64) (WI LT (gam C B) φ) := by
  simp only [fun H ψ => ev_log k pk msg s H fun r t G => K r t G ψ]
  simp only [Ctx.hW, ev_sgn, xOf_mix (Or.inl rfl) hT]
  unfold E0; rw [Es_avg, Es_avg]
  have mem : ∀ ω, C.pt1 k pk (xOf B pk msg ω) ∈ LT := fun ω => hc _ (Nat.le_of_eq (Ctx.z1_length ..))
  have key : ∀ ω, Tri (E0 LT fun H => V1 k pk msg s K false false false (xOf B pk msg ω) (mix LT B H) (φ H))
      (E0 LT fun H => V1 k pk msg s K true false false (xOf B pk msg ω) (mix LT B H) (φ H)) (1 + 1)
      (Inf LT (C.pt1 k pk (xOf B pk msg ω)) φ) := fun ω => by
    generalize hx : xOf B pk msg ω = x
    have mx : C.pt1 k pk x ∈ LT := hx ▸ mem ω
    have a : Tri (E0 LT fun H => V1 k pk msg s K false false false x (mix LT B H) (φ H))
        (E0 LT fun H => V1 k pk msg s K false false false x (mix LT B H) (PiS [C.pt1 k pk x] φ H)) 1 _ :=
      Tri.Es fun H => (qf1 k pk msg s hK ..).close (φ H) (PiS [C.pt1 k pk x] φ H)
    have b : Tri (E0 LT fun H => V1 k pk msg s K true false false x (mix LT B H) (PiS [C.pt1 k pk x] φ H))
        (E0 LT fun H => V1 k pk msg s K true false false x (mix LT B H) (φ H)) 1 (Inf LT (C.pt1 k pk x) φ) :=
      Tri.Es fun H => qnorm_qsub_comm _ _ ▸ (qf1 k pk msg s hK ..).close (PiS [C.pt1 k pk x] φ H) (φ H)
    have hf : Free (· ∈ [C.pt1 k pk x]) (PiS [C.pt1 k pk x] φ) :=
      fun H H' e => funext fun w => free_Es_self _ _ H H' e
    have e : (E0 LT fun H => V1 k pk msg s K false false false x (mix LT B H) (PiS [C.pt1 k pk x] φ H)) =
        E0 LT fun H => V1 k pk msg s K true false false x (mix LT B H) (PiS [C.pt1 k pk x] φ H) := by
      unfold V1
      simp only [ev_rd, Bool.false_eq_true, ite_false, ite_true, ← V2_upd]
      exact read_fresh mx B (free_one hf (List.mem_singleton.2 rfl)) fun a => V2 k pk msg s K false false _ a []
    rw [e] at a
    exact a.trans b (by decide) (by decide) (Inf_nn _)
  refine (Tri.avg key).scale ?_
  have i : avg (fun ω => Inf LT (C.pt1 k pk (xOf B pk msg ω)) φ) ≤ 1 / 2 ^ 128 * WI LT (gam C B) φ := by
    have e : ∀ x ∈ LT, Inf LT x φ = lsum LT fun y => ind (x = y) * Inf LT y φ := fun x hx => by
      rw [lsum_congr (g := fun y => ind (y = x) * Inf LT x φ) fun y _ => by
        by_cases h : x = y
        · subst h; rfl
        · rw [ind_false h, ind_false (Ne.symm h)]; grind, lsum_mul_right, lsum_ind_eq_of_nodup hn, ind_true hx,
        Rat.one_mul]
    rw [avg_congr fun ω => e _ (mem ω), avg_lsum]
    unfold WI; rw [← lsum_mul_left]
    refine lsum_mono fun y _ => ?_
    rw [avg_mul_right]
    have := Rat.mul_le_mul_of_nonneg_right (p1G hP k pk msg B y) (Inf_nn (LT := LT) (φ := φ) y)
    grind
  have : (2 : Rat) / 2 ^ 64 * (2 / 2 ^ 64) = 4 * (1 / 2 ^ 128) := by decide +kernel
  rw [this]; grind

theorem lift_h3 {β} {p : Prog C.O β} (h : p.AtMost (Ctx.hasTag .H3) 0) :
    p.lift (S := C.O) (fun q => if q.tag = .H3 then bits C.P.M else ask (S := C.O) q) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.lift]; congr 1; exact funext fun i => ih i (h i)
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 h
    have e : ¬ q.tag = .H3 := fun e => by have := h1 (by simp [Ctx.hasTag, e]); omega
    simp only [Prog.lift, ite_eq_right e]
    show Prog.query q _ = _
    congr 1; funext r
    exact ih r (by simpa [Ctx.hasTag, e] using h2 r)

theorem fresh_eq (k pk msg) : C.freshOracles k pk (.sign msg) =
    (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => (bits C.P.M).bind fun a =>
      (C.signRest k pk mu (a.setWidth _)).bind fun r => .pure r.1 := by
  simp only [Ctx.freshOracles]
  rw [Ctx.hc_sign_eq]
  have h := fun mu x => lift_h3 (H3.am_signRest (C := C) k pk mu x)
  simp only [lift_bind, h, Ctx.hash, lift_pure, bind_assoc', pure_bind']
  rw [lift_ask (S := C.O)]
  refine congrArg _ (funext fun a => ?_)
  rw [lift_ask (S := C.O)]; rfl

theorem reg_t (hP : Ctx.ParamsOK C.P) : Reg fun a : C.Ans => a.setWidth (C.P.lam + 128) :=
  Reg.setWidth (by have := hP.lam_ge; unfold Params.M; omega)

theorem mP_bits {γ} {m β} (H : Fn m) (n) (f : BitVec n → Prog (RO m) β) :
    mP γ H ((bits n).bind f) = avg fun a => mP γ H (f a) := by
  rw [mP_bind, ev_bits]; simp [bits, mP]

theorem mass_link (hP : Ctx.ParamsOK C.P) {γ} (k pk) (H : Fn C.P.M) (A : QProg C.WSig C.P.M d α) (s ψ) :
    Mass γ H (A.simulate (hS C k pk) (fun _ _ => none) s) ψ = Mass γ H (A.lift (C.freshOracles k pk)) ψ := by
  induction A generalizing s ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i s ψ
  | gate U h k ih => exact ih s _
  | measure b k ih => simp only [QProg.simulate, QProg.lift, Mass, ih]
  | qquery x put h k ih => simp only [QProg.simulate, QProg.lift, Mass, ih, Option.getD_none]
  | query q f ih =>
    simp only [QProg.simulate, QProg.lift, Mass_ofProg, ih]
    cases q with
    | ro q => rfl
    | sign msg =>
      rw [fresh_eq]
      simp only [Ctx.logOracles, mP_bind _ (C.hash ..), mP_bits, Prog.ev_bind, ev_bits, mP_bind _ (C.signRest ..),
        Ctx.ev_hash, ev_pure, mP]
      generalize BitVec.setWidth (2 * C.P.lam) (H ⟨.H20, C.z0 pk msg⟩) = mu
      have a := reg_t hP fun t => mP γ H (C.signRest k pk mu t) + (C.signRest k pk mu t).ev H fun _ => 0
      have b := reg_t hP fun t => (C.signRest k pk mu t).ev H
        fun r => Mass γ H ((f r.1).lift (C.freshOracles k pk)) ψ
      simp only [] at a b
      rw [a, b]

theorem fresh_count (k pk) {A : QProg C.WSig C.P.M d α} {q qs} (hA : C.QBnd A q qs) :
    (A.lift (C.freshOracles k pk)).AtMost (fun x : Query => x.tag = .H21) (·.tag = .H21) (q .H21 + 2 * qs) := by
  rw [qlift_eq]
  refine ((QProg.atMost_simulate (S := C.WSig) (S' := C.O) (P := fun x : Query => x.tag = .H21) (c := 1)
    (fun x _ => AtMost.map ?_ _) (hA.1 .H21) hA.2 ()).map _).mono (by omega)
  cases x with
  | ro x => exact (atMost_ask (S := C.O) (p := fun x : Query => x.tag = .H21) x).mono (by
      simp [Ctx.WQ.isRO, Ctx.WQ.isSign])
  | sign msg =>
    rw [fresh_eq]
    have h : ∀ mu x, (C.signRest k pk mu x).AtMost (Ctx.hasTag .H21) 1 := fun mu x =>
      (Ctx.hc_signRest (t := .H21) (by simp [Ctx.collTag]) k pk mu x).mono (by simp [Ctx.tg])
    have h0 : (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).AtMost (Ctx.hasTag .H21) 0 :=
      (Ctx.atMost_hash (t := .H21) .H20 _ _).mono (by simp [Ctx.tg])
    have h1 : ∀ mu, ((bits C.P.M).bind fun a => (C.signRest k pk mu (a.setWidth _)).bind
        fun r => .pure r.1).AtMost (S := C.O) (Ctx.hasTag .H21) (0 + 1) := fun mu =>
      AtMost.bind (atMost_bits _ _) fun a => (h mu _).map _
    exact (h0.bind h1).mono (by simp [Ctx.WQ.isRO, Ctx.WQ.isSign])

theorem gf_grind {t : Tag} (ch2 a fuel ctr) :
    AtMost (S := C.O) (Ctx.hasTag t) (C.grind ch2 a fuel ctr) (fuel * Ctx.tg .H23 t) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ n ih =>
    unfold Ctx.grind
    rw [Nat.succ_mul, Nat.add_comm (n * _)]
    refine (Ctx.atMost_hash ..).bind fun _ => ?_
    split
    · trivial
    · exact ih _

open Ctx in
theorem gf_signRest {t : Tag} (k pk mu x) : AtMost (S := C.O) (hasTag t) (C.signRest k pk mu x)
    (tg .H4 t + (tg .H0 t + ((C.P.tau + 1) * tg .H1 t + (C.P.nmult * (tg .H5 t + tg .H5 t) +
      (tg .H21 t + (tg .H22 t + (2 ^ 32 * tg .H23 t + 0))))))) := by
  unfold signRest
  simp only [bind_eq, pure_eq]
  refine (atMost_hash ..).bind fun _ => (atMost_uhash ..).bind fun _ =>
    AtMost.bind ((atMost_hashComs ..).mono (by simp)) fun _ =>
    AtMost.bind ((atMost_mapList (n := tg .H5 t + tg .H5 t) fun _ _ => ?_).mono (by simp [length_labels'])) fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (gf_grind ..).bind fun _ => ?_
  · exact (atMost_hash ..).bind fun _ => (atMost_hash ..).map _
  · split <;> trivial

theorem gf_count (k pk) {A : QProg C.WSig C.P.M d α} {q qs} (hA : C.QBnd A q qs) (t : Tag) :
    (A.lift (C.freshOracles k pk)).AtMost (fun x : Query => x.tag = t) (·.tag = t)
      (q t + (if t = .H23 then 2 ^ 32 else 2 * C.P.nmult + C.P.tau + 2) * qs) := by
  rw [qlift_eq]
  refine ((QProg.atMost_simulate (S := C.WSig) (S' := C.O) (P := fun x : Query => x.tag = t)
    (c := if t = .H23 then 2 ^ 32 else 2 * C.P.nmult + C.P.tau + 2)
    (fun x _ => AtMost.map ?_ _) (hA.1 t) hA.2 ()).map _)
  cases x with
  | ro x => exact (atMost_ask (S := C.O) (p := fun x : Query => x.tag = t) x).mono (by
      simp [Ctx.WQ.isRO, Ctx.WQ.isSign])
  | sign msg =>
    rw [fresh_eq]
    refine ((Ctx.atMost_hash (t := t) .H20 _ _).bind fun mu =>
      AtMost.bind (n := 0) (atMost_bits _ _) fun a => (gf_signRest k pk mu _).map _).mono ?_
    cases t <;> simp [Ctx.WQ.isRO, Ctx.WQ.isSign, Ctx.tg] <;> omega

/-- The guessing reduction for a fixed key. -/
def gRun (k : C.Key) (pk : PK C.P) (A : QProg C.WSig C.P.M d α) (n : Nat) : QProg C.O C.P.M d Bool :=
  .unif (n - 1) fun i => ((((A.lift (C.freshOracles k pk)).stopAt .H21
      (4 * C.P.lam + (C.P.tau - 1) * C.P.ell + 10 * C.P.nmult + 128) i).bind fun z => .pure (C.guessOf z)).bind
    fun g => .ofProg ((C.hash .H4 (C.zH4 g.1 g.2.1) 128).bind fun iv =>
      (bits C.P.lam).bind fun r => .pure (C.firstCorr r iv == g.2.2)))

theorem mass_le (k pk) {A : QProg C.WSig C.P.M d α} {q qs} (hA : C.QBnd A q qs) (H : Fn C.P.M) :
    Mass (gam C H) H (A.lift (C.freshOracles k pk)) (qinit d) ≤
      (q .H21 + 2 * qs : Nat) * (gRun k pk A (q .H21 + 2 * qs)).run H (qinit d) b2r := by
  refine Rat.le_trans (mass_stop (γ := gam C H) H .H21 C.z1Len (gG C H) (gG_nn H)
    (fun x h => ite_eq_right fun e => h e.1) (fun x => by unfold gam; split; exact Rat.le_refl; exact gG_nn _ _)
    (fun x => ?_) _ _ (fresh_count k pk hA) _) ?_
  · unfold gam; split
    · next e =>
      rw [show (List.range C.z1Len).map (x.inp.getD · false) = x.inp from by
        rw [← e.2]; exact List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD, h2]]
      exact Rat.le_refl
    · exact gG_nn _ _
  · rw [range_avg]
    refine le_eq' (congrArg _ ?_)
    unfold gRun QProg.run
    refine avg_congr fun i => ?_
    rw [runK_bind, runK_bind]
    congr 1; funext z χ
    simp only [QProg.runK, runK_ofProg, Ctx.guessOf, Prog.ev_bind, Ctx.ev_hash, ev_pure, ev_bits, gG, avg_mul_right, b2r_eq,
      beq_iff_eq]

theorem stage1 (hP : Ctx.ParamsOK C.P) {L : List Query} (hn : L.Nodup) (hc : Cov (L.filter (isT .H21)) .H21 C.z1Len)
    {A : QProg C.WSig C.P.M d α} (fin) {q qs} (hA : C.QBnd A q qs) (k pk) :
    Tri (E0 L fun H => (C.G1 k pk A fin).run H (qinit d) b2r) (E0 L (C.valW true false false A fin k pk))
      (qs * (2 / 2 ^ 64)) (E0 L fun H => Mass (gam C H) H (A.lift (C.freshOracles k pk)) (qinit d)) := by
  have hT : ∀ x ∈ L.filter (isT .H21), isT .H21 x = true := fun x hx => (List.mem_filter.1 hx).2
  have sp : ∀ (f : Fn C.P.M → Rat) B, Es (L.filter (isT .H21)) f B =
      E0 (L.filter (isT .H21)) fun H => f (mix (L.filter (isT .H21)) B H) := fun f B => by
    unfold E0
    generalize L.filter (isT .H21) = LT
    have fr : Free (· ∉ LT) fun H => f (mix LT B H) := fun H H' e => congrArg f (funext fun x => by
      unfold mix; split
      · next h => exact e x fun n => n h
      · rfl)
    calc Es LT f B = Es LT (fun H => f (mix LT B H)) B := Es_congr_on fun H sm => congrArg f (funext fun x => by
          unfold mix; split
          · rfl
          · next h => exact sm x h)
      _ = Es LT (fun H => f (mix LT B H)) (mix LT B fun _ => 0) :=
        (Es_inv _ fun x h => by unfold mix; rw [ite_eq_right h]).symm
      _ = _ := free_Es fr LT _ _ fun x h => by unfold mix; rw [ite_eq_left (Classical.not_not.1 h)]
  unfold E0
  rw [Es_filter L (isT .H21), Es_filter L (isT .H21) (C.valW true false false A fin k pk),
    Es_filter L (isT .H21) fun H => Mass _ _ _ _]
  refine Tri.Es fun B => ?_
  rw [sp, sp, sp]
  have := hybridG (hn.filter _) (gam_nn B) B (hS C k pk) (C.hW true false false k pk) Ctx.WQ.isSign
    (c := 2 / 2 ^ 64) (by decide +kernel)
    (fun x s H F h => by cases x with | ro x => rfl | sign => cases h)
    (fun x s φ K h hK => by
      cases x with
      | ro => cases h
      | sign msg => exact stepG hP (hn.filter _) hT hc k pk msg s B φ K hK)
    (C.finK fin) (fun a s H => QF.ev _ _ fun b => QF.mul (b2r_range b).1 (b2r_range b).2) A qs []
    (fun _ => qinit d) hA.2
  have w : WI (L.filter (isT .H21)) (gam C B) (fun _ : Fn C.P.M => qinit d) = 0 := by
    simp only [WI, Inf_const, Rat.mul_zero, lsum_zero]
  have g : ∀ H, gam C (mix (L.filter (isT .H21)) B H) = gam C B := fun H => funext fun x => by
    unfold gam gG; rw [mix_off hT B H _ rfl]
  rw [w, Rat.zero_add] at this
  simp only [mass_link hP] at this
  simp only [g]
  have e : ∀ H, (C.G1 k pk A fin).run H (qinit d) b2r = (A.simulate (hS C k pk) (fun _ _ => none) []).runK H
      (qinit d) fun r χ => C.finK fin r.1 r.2 H χ := fun H => by
    unfold Ctx.G1 Ctx.logGame
    rw [run_bind]
    congr 1; funext r χ
    simp only [QProg.run, runK_ofProg, Ctx.finK, Prog.ev_bind, ev_pure, Bool.not_false, Bool.true_or, Bool.and_true]
  simp only [e]
  exact this

theorem hop_chalG (hC : C.OK) {A : QProg C.WSig C.P.M d α} {q qs} (hA : C.QBnd A q qs) {rt} (hrt : Ctx.IsRoot rt)
    (fin) (k pk) : ∃ x, 0 ≤ x ∧
    Tri (probQROM (C.G1 k pk A fin)) x (qs * (2 / 2 ^ 64))
      ((q .H21 + 2 * qs : Nat) * probQROM (gRun k pk A (q .H21 + 2 * qs))) ∧
    Tri x (probQROM (C.G2 k pk A fin)) (2 * qs * (rt ((q .H22 + 2 * qs : Nat) / 2 ^ (8 * C.P.lam + 64))
      + rt ((q .H23 + 2 ^ 33 * qs : Nat) / 2 ^ (3 * C.P.lam + 64)))) 1 := by
  obtain ⟨N, hN⟩ := exists_within (gRun k pk A (q .H21 + 2 * qs))
  obtain ⟨L, hn, hc', w1, w2⟩ := exists_list (C.G1 k pk A fin) (C.G2 k pk A fin)
    (max N (C.z1Len + C.z2Len + C.z3Len))
  have hc := hc'.mono (Nat.le_max_right _ _)
  rw [probQROM_eq w1, probQROM_eq w2, probQROM_eq (hN L (hc'.mono (Nat.le_max_left _ _))),
    funext (link2 hC.params A fin k pk)]
  have cov : ∀ t n, n ≤ C.z1Len + C.z2Len + C.z3Len → Cov (L.filter (isT t)) t n := fun t n h inp hi =>
    List.mem_filter.2 ⟨hc _ (Nat.le_trans hi h), by simp [isT]⟩
  have hT : ∀ t, ∀ x ∈ L.filter (isT t), isT t x = true := fun t x hx => (List.mem_filter.1 hx).2
  have dv : ∀ (x : Rat) n, 0 ≤ x → 0 ≤ x / 2 ^ n := fun x n h => by
    rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))
  have r2 := hrt _ (dv _ (8 * C.P.lam + 64) (Rat.natCast_nonneg (a := q .H22 + 2 * qs)))
  have r3 := hrt _ (dv _ (3 * C.P.lam + 64) (Rat.natCast_nonneg (a := q .H23 + 2 ^ 33 * qs)))
  have two : ∀ x : Rat, 0 < x → 0 ≤ 2 * x := fun x h => by grind
  have s2 := stage (t := .H22) (L := L) (Or.inr (Or.inl rfl)) true false true true false (fun _ => nofun) nofun
    fin hA k pk (two _ r2.1) (tmax := q .H22 + 2 * qs) (by simp; omega) fun msg =>
      step2 (hn.filter _) (hT _) (cov _ _ (by omega))
        (Rat.le_trans (le_eq' (by simp only [Rat.div_def]; grind)) r2.2) k pk msg
  have s3 := stage (t := .H23) (L := L) (Or.inr (Or.inr rfl)) true true true true true (fun _ => nofun)
    (fun _ => nofun) fin hA k pk (two _ r3.1) (tmax := q .H23 + 2 ^ 33 * qs) (by simp; omega) fun msg =>
      step3 (hn.filter _) (hT _) (cov _ _ (by omega))
        (Rat.le_trans (le_eq' (by simp only [Rat.div_def]; grind)) r3.2) k pk msg
  have q0 : (0 : Rat) ≤ qs := Rat.natCast_nonneg
  have n := fun x h => Rat.mul_nonneg q0 (two x h)
  have v : ∀ a b c, 0 ≤ E0 L (C.valW a b c A fin k pk) := fun a b c => Es_nonneg fun H =>
    (runA_QF _ _ (fun a s H => QF.ev _ _ fun b => QF.mul (b2r_range b).1 (b2r_range b).2) _ _).nonneg _
  refine ⟨_, v true false false, (stage1 hC.params hn (cov _ _ (by omega)) fin hA k pk).mono Rat.le_refl Rat.le_refl
    ⟨Rat.mul_nonneg q0 (by decide +kernel), Rat.le_refl⟩ ⟨Es_nonneg fun H => Mass_nn (gam_nn H) _ _ _, ?_⟩,
    (s2.trans' s3 (n _ r2.1) (n _ r3.1) (by decide) (v ..) (v ..)).scale (le_eq' (by grind))⟩
  unfold E0; rw [← Es_mul_left]
  exact Es_mono fun H => mass_le k pk hA H

end GS
end Faest
