import Faest.QProof.HopAmbB
import Faest.QProof.Run
/-! The ambiguity hop. -/
namespace Faest
namespace Amb
open Prog Ctx
variable {C : Ctx} {d : Nat}

def muH (H : Fn C.P.M) (pk : PK C.P) (msg : Bits) : C.Mu := (H ⟨.H20, C.z0 pk msg⟩).setWidth _
def ivH (H : Fn C.P.M) (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : BitVec 128 :=
  (H ⟨.H4, C.zH4 σ.ivpre (muH H pk msg)⟩).setWidth _

theorem ev_hash {β : Type} (H : Fn C.P.M) (t inp n) (g : BitVec n → Prog C.O β) (f) :
    ((C.hash t inp n).bind g).ev H f = (g ((H ⟨t, inp⟩).setWidth n)).ev H f := rfl

def AmbAt (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128) (σ : Signature C.P) : Prop :=
  ∃ i j, i < C.P.tau ∧ j < C.P.N i ∧ j ≠ C.idx (σ.ch3.setWidth _) i ∧ ∃ r' : C.Key,
    let r := (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList).getD (C.P.pos i j) 0
    (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
      (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1

def uhH (H : Fn C.P.M) (iv : BitVec 128) : BitVec (3 * C.P.lam) :=
  if C.P.em then 0 else (H (h0q iv)).setWidth _

theorem ev_uhash {β : Type} (H : Fn C.P.M) (iv) (g : BitVec (3 * C.P.lam) → Prog C.O β) (f) :
    ((C.uhash iv).bind g).ev H f = (g (uhH H iv)).ev H f := by
  unfold uhash uhH; split <;> rfl

theorem b2r_ind (b : Bool) : b2r b = ind (b = true) := ind_bool b

theorem ev_finAmb (fin : C.Final (Bits × Bits)) (pk r v) (H : Fn C.P.M) (x : Rat) :
    (C.finAmb fin pk r v).ev H (fun b => b2r b * x) = (fin pk r v).ev H fun ok =>
      ind (ok = true ∧ AmbAt (uhH H (ivH H pk r.1 (Signature.read C.P r.2))) (ivH H pk r.1 (Signature.read C.P r.2))
        (Signature.read C.P r.2)) * x := by
  unfold finAmb
  simp only [bind_eq, pure_eq]
  rw [ev_bind]
  congr 1; funext ok
  simp only [ev_hash, ev_uhash]
  show b2r _ * _ = _
  rw [b2r_ind]; congr 1
  exact ind_congr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl)

theorem ivH_ovr {st : QSt C} (h : No4 st) (H : Fn C.P.M) (pk msg σ) :
    ivH (ovr (C.override (nosel C) st) H) pk msg σ = ivH H pk msg σ := by
  unfold ivH muH; rw [ovr_h4 h, ovr_tag h H (.inr (.inr rfl))]

theorem uhH_ovr {st : QSt C} (h : No4 st) (H : Fn C.P.M) (iv) :
    uhH (ovr (C.override (nosel C) st) H) iv = uhH H iv := by
  unfold uhH h0q; rw [ovr_tag h H (.inr (.inl rfl))]

theorem injWin_em (hP : ParamsOK C.P) (hem : C.P.em = true) {uh iv} {σ : Signature C.P} (h : AmbAt uh iv σ) :
    C.InjWin iv (C.injList σ (C.leaves uh iv (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList))) := by
  obtain ⟨i, j, hi, hj, hne, r', hc, hs⟩ := h
  generalize C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList = keys at *
  refine ⟨injList_length hP _ _ _ _, (i, (C.leafCommit uh iv i (keys.getD (C.P.pos i j) 0)).2), ?_, hi, r',
    keys.getD (C.P.pos i j) 0, ?_, ?_, ?_⟩
  · refine List.mem_flatMap.2 ⟨((List.range (C.P.N i)).map fun j =>
      C.leafCommit uh iv i (keys.getD (C.P.pos i j) 0), i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [leaves, hi]
    · refine List.mem_map.2 ⟨_, List.mem_eraseIdx_iff_getElem.2 ⟨j, by simpa using hj, hne, rfl⟩, ?_⟩
      simp
  · simpa [leafCommit, hem] using hs
  · simpa [leafCommit, hem, Nat.add_comm] using hc
  · simp [leafCommit, hem]

/-! ### The flagged game -/
abbrev hF (C : Ctx) (pk : PK C.P) (q : WQ) (st : QSt C) := flag (WQ.isSign q) (hnd C pk q st)
def preF (pk : PK C.P) (msg s : Bits) : Prog C.O (BitVec 128) :=
  (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => C.hash .H4 (C.zH4 (Signature.read C.P s).ivpre mu) 128
open Classical in
noncomputable def finO (st : QSt C) (iv : BitVec 128) : Prog C.O Bool :=
  .query (h0q iv) fun a => .pure (@decide (C.BadU iv a ∧ ∀ r ∈ st.recs, r.masks.iv ≠ iv) (Classical.propDecidable _))
noncomputable def gameF (A : QProg C.WSig C.P.M d (Bits × Bits)) (pk : PK C.P) : QProg (FRO C.P.M) C.P.M d Bool :=
  (A.simulate (hF C pk) (C.override (nosel C)) {}).bind fun r =>
    .ofProg (flag false ((preF pk r.1.1 r.1.2).bind (finO r.2)))

theorem erase_gameF (A : QProg C.WSig C.P.M d (Bits × Bits)) (pk) : (gameF A pk).erase = (sim A pk).bind fun r =>
    .ofProg ((preF pk r.1.1 r.1.2).bind (finO r.2)) := by
  unfold gameF QProg.erase
  rw [lift_qbind _ _ _ qbind_assoc, lift_qsimulate]
  simp only [lift_ofProg, flag_erase]

def PH0 (C : Ctx) (_ : Fn C.P.M) (c : Cache C.P.M) : Prop := ∃ iv a, (h0q iv, a) ∈ c ∧ C.BadU iv a

theorem recP (hC : C.OK) (hem : C.P.em = false) (n) :
    RecP [.H0] (PH0 C) n fun _ => (C.P.tau : Rat) / 2 ^ (C.P.lam + 1) where
  off _ _ _ _ h := h
  mono _ _ _ hc := fun ⟨iv, a, h, hb⟩ => ⟨iv, a, hc _ h (by simp [h0q]), hb⟩
  nil _ := fun ⟨_, _, h, _⟩ => nomatch h
  step H c x _ _ _ _ _ hn := by
    have nn := Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (badU_avg hC hem 0)
    by_cases hx : ∃ iv, x = h0q iv
    · obtain ⟨iv, rfl⟩ := hx
      refine Rat.le_trans (avg_mono fun a => ind_mono ?_) (badU_avg hC hem iv)
      rintro ⟨iv', a', h, hb⟩
      rcases List.mem_cons.1 h with e | h
      · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        obtain rfl : iv' = iv := toBits_inj.1 (congrArg Query.inp e1)
        exact hb
      · exact absurd ⟨iv', a', h, hb⟩ hn
    · refine avg_le fun a => ?_
      rw [ind_false]; exact nn
      rintro ⟨iv', a', h, hb⟩
      rcases List.mem_cons.1 h with e | h
      · exact hx ⟨iv', (Prod.mk.inj e).1.symm⟩
      · exact hn ⟨iv', a', h, hb⟩

def IgnOK (st : QSt C) (ign : List Query) : Prop :=
  ∀ x ∈ ign, hasTag .H0 x → ∃ r ∈ st.recs, x = h0q r.masks.iv

theorem ign_step (H : Fn C.P.M) (pk : PK C.P) (q) (st : QSt C) (c i) (h : IgnOK st i) :
    (QProg.ofProg (hF C pk q st) : QProg (FRO C.P.M) C.P.M d _).AllLogF H c i fun r _ i' => IgnOK r.2 i' := by
  cases q with
  | ro q =>
    refine (allLogF_counted H (P := fun r : C.Ans × QSt C => r.2 = st) 
      (all_true (f := fun a => .pure (a, st)) fun _ => Eq.refl st)).mono ?_
    rintro r _ _ ⟨e, rfl⟩; exact e ▸ h
  | sign msg =>
    refine (allLogF_free H (tr_sign pk msg st i) fun x hx _ => hx).mono ?_
    rintro r _ i' ⟨l, ⟨rc, e, h1⟩, h2⟩ x hx ht
    rw [e]
    rcases h1 x (h2 x hx ht) with k | k
    · obtain ⟨r', m, k⟩ := h x k ht; exact ⟨r', List.mem_cons_of_mem _ m, k⟩
    · exact ⟨rc, List.mem_cons_self, k⟩

theorem leaf (A : QProg C.WSig C.P.M d (Bits × Bits)) (pk) (H : Fn C.P.M) :
    (gameF A pk).AllLogF H [] [] fun b c ign => b = true → PH0 C H (c.filter fun e => e.1 ∉ ign) := by
  refine (QProg.allLogF_bind ..).2 ((allLogF_simulate H (ign_step H pk) _ _ _ _ nofun).mono fun r c i h hb => ?_)
  have hb := @of_decide_eq_true _ (Classical.propDecidable _) hb
  refine ⟨_, _, List.mem_filter.2 ⟨List.mem_cons_self, decide_eq_true fun hi => ?_⟩, hb.1⟩
  obtain ⟨r', m, e⟩ := h _ hi rfl
  exact hb.2 r' m (toBits_inj.1 (congrArg Query.inp e)).symm

theorem atMost_flag {α : Type} {P : Query × Bool → Bool} {z : Query → Bool} {b : Bool} (hz : ∀ q, P (q, b) = z q)
    {p : Prog C.O α} {n} (h : AtMost (S := C.O) z p n) : AtMost (S := FRO C.P.M) P (flag b p) n :=
  AtMost.lift (S := C.O) (fun q => hz q ▸ atMost_ask (S := FRO C.P.M) (p := P) (q, b)) h

theorem atMost_fin (pk : PK C.P) (msg s) (st : QSt C) :
    AtMost (S := C.O) (hasTag .H0) ((preF pk msg s).bind (finO st)) 1 :=
  AtMost.bind (n := 0) (m := 1) (AtMost.bind0 (atMost_hash .H20 _ _) fun _ => atMost_hash .H4 _ _)
    fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩

theorem atMost_ro (pk : PK C.P) (x st) :
    AtMost (S := C.O) (hasTag .H0) (hnd C pk (.ro x) st) (if hasTag .H0 x then 1 else 0) :=
  (atMost_qrun (P := hasTag .H0) atMost_ask_tag (atMost_ask_tag x) st).map _

theorem atMost_sign (pk : PK C.P) (msg st) : AtMost (S := C.O) (hasTag .H0) (hnd C pk (.sign msg) st) 1 :=
  AtMost.mono (atMost_qSign (S := C.O) (ro := ask (S := C.O)) (p' := hasTag .H0) (P := hasTag .H0)
    (G := fun _ => True) (body := bodyS C pk) (b0 := 0) (b := C.qCostBody .H0) atMost_ask_tag (fun _ => trivial)
    (fun inp => atMost_hash .H20 inp _) (fun _ _ _ _ _ => trivial)
    (fun mu δ c1 c2 => atMost_qSimBody pk mu δ c1 c2) msg st) (by simp [qCostBody, costBody, costRec, tg])

theorem count1 {A : QProg C.WSig C.P.M d (Bits × Bits)} {q qs} (hA : C.QBnd A q qs) (pk) :
    (gameF A pk).AtMost (fun x : Query × Bool => !x.2 && x.1.tag = .H0) (·.tag = .H0) (q .H0 + 2) := by
  refine (QProg.AtMost.bind (n' := 1) (QProg.atMost_simulate (c := 0) (fun x st => ?_) (hA.1 .H0) hA.2 _)
    fun r => QProg.atMost_ofProg (atMost_flag (z := hasTag .H0) (fun _ => rfl) (atMost_fin pk r.1.1 r.1.2 r.2))).mono (by omega)
  cases x with
  | ro x => exact (atMost_flag (b := false) (z := hasTag .H0) (fun _ => rfl) (atMost_ro pk x st)).mono (by simp [WQ.isRO, hasTag])
  | sign msg => exact atMost_flag (b := true) (z := fun _ => false) (fun _ => rfl) (atMost_false _ _)

theorem count2 {A : QProg C.WSig C.P.M d (Bits × Bits)} {q qs} (hA : C.QBnd A q qs) (pk) :
    (gameF A pk).AtMost (fun x : Query × Bool => x.1.tag ∈ [Tag.H0]) (·.tag ∈ [Tag.H0]) (q .H0 + qs + 2) := by
  simp only [List.mem_singleton]
  refine (QProg.AtMost.bind (n' := 1) (QProg.atMost_simulate (c := 1) (fun x st => ?_) (hA.1 .H0) hA.2 _)
    fun r => QProg.atMost_ofProg (atMost_flag (z := hasTag .H0) (fun _ => rfl) (atMost_fin pk r.1.1 r.1.2 r.2))).mono (by omega)
  cases x with
  | ro x => exact (atMost_flag (b := false) (z := hasTag .H0) (fun _ => rfl) (atMost_ro pk x st)).mono (by simp [WQ.isRO, hasTag])
  | sign msg => exact atMost_flag (b := true) (z := hasTag .H0) (fun _ => rfl) (atMost_sign pk msg st)

theorem split (hem : C.P.em = false) (fin : C.Final (Bits × Bits)) (A : QProg C.WSig C.P.M d (Bits × Bits))
    (pk) (H : Fn C.P.M) (ψ) :
    (C.G6 pk A (C.finAmb fin pk)).run H ψ b2r ≤ (gameF A pk).erase.run H ψ b2r
      + (sim A pk).runK H ψ fun r χ => Phi H r.2 * qnorm χ := by
  rw [erase_gameF]
  unfold QProg.run G6 qSimGame qSimRun
  rw [runK_bind, runK_bind, ← runK_add]
  refine runK_sim_mono H (no4_step pk) (fun r χ hn => ?_) A {} (fun _ h => absurd h List.not_mem_nil) ψ
  obtain ⟨⟨msg, s⟩, st⟩ := r
  simp only [runK_ofProg]
  rw [Amb.ev_qrun, ev_finAmb, ivH_ovr hn, uhH_ovr hn]
  refine ev_le _ _ fun ok => ?_
  show ind _ * _ ≤ b2r _ * _ + _
  rw [← Rat.add_mul, b2r_ind]
  refine Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (ind_mono ?_) (ind_or_le ..)) (qnorm_nn _)
  rintro ⟨-, i, j, hi, -, -, r', h⟩
  have hb : BadIv H (ivH H pk msg (Signature.read C.P s)) := ⟨i, hi, _, r', by simpa [uhH, hem, Clash] using h⟩
  by_cases e : ∃ r ∈ st.recs, r.masks.iv = ivH H pk msg (Signature.read C.P s)
  · obtain ⟨r, m, e⟩ := e; exact .inr ⟨r, m, e ▸ hb⟩
  · exact .inl (@decide_eq_true _ (Classical.propDecidable _) ⟨hb, fun r m k => e ⟨r, m, k⟩⟩)

end Amb
open Amb Prog Ctx
variable {C : Ctx} {d : Nat} {q : Tag → Nat} {qs : Nat} {rt : Rat → Rat}

/-- Any final test. -/
theorem hop_amb_gen (hC : C.OK) (hem : C.P.em = false) {A : QProg C.WSig C.P.M d (Bits × Bits)} (hA : C.QBnd A q qs)
    (hrt : IsRoot rt) (fin : C.Final (Bits × Bits)) (pk) :
    probQROM (C.G6 pk A (C.finAmb fin pk)) ≤ C.qEpsAmb rt q qs := by
  have nn := Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (badU_avg hC hem 0)
  have h1 := recordF (tags := [.H0]) (by simp) (recP hC hem (q .H0 + qs + 2))
    (r := fun _ => rt (5 * ((C.P.tau : Rat) / 2 ^ (C.P.lam + 1)))) (fun _ _ => hrt _ (by grind))
    (hrt _ (by
      have := div_le_div_right' (c := 2 ^ C.P.M) (Rat.le_of_lt (Rat.pow_pos (by decide)))
        (Rat.natCast_nonneg (a := q .H0 + qs + 2))
      simpa [Rat.div_def] using this))
    (gameF A pk) (fun _ => q .H0 + 2) (fun t ht => by obtain rfl := List.mem_singleton.1 ht; exact count1 hA pk)
    (count2 hA pk) (leaf A pk)
  obtain ⟨L, -, hc, a, b⟩ := exists_list (C.G6 pk A (C.finAmb fin pk)) (gameF A pk).erase (128 + 2 * C.P.lam)
  have h2 := E0_signer hC hem (L := L) qs (fun x => hc _ (by simp [SimBad.enc4, zH4, toBits]))
    (fun v => hc _ (by simp [h0q, toBits]))
  rw [probQROM_eq b] at h1
  rw [probQROM_eq a]
  have h3 : E0 L (fun H => (C.G6 pk A (C.finAmb fin pk)).run H (qinit _) b2r) ≤
      E0 L (fun H => (gameF A pk).erase.run H (qinit _) b2r) + E0 L fun H : Fn C.P.M => ind (FatH H) + qs * rho H := by
    unfold E0
    rw [← Es_add]
    exact Es_mono fun H => Rat.le_trans (split hem fin A pk H _) (Rat.add_le_add_left.2 (signer_bad hA pk H))
  simp only [lsum_cons, lsum_nil, Rat.add_zero] at h1
  unfold qEpsAmb
  dsimp only
  generalize ((q Tag.H0 + 2 : Nat) * rt _ + rt _) ^ 2 = X at *
  generalize C.qEpsK + _ = Y at *
  grind

theorem hop_amb (hC : C.OK) (hem : C.P.em = false) {B : QProg C.WSig C.P.M d (Bits × Bits)} (hB : C.QBnd B q qs)
    (hrt : IsRoot rt) (pk) : probQROM (C.G6 pk B (C.finAmb C.finEuf pk)) ≤ C.qEpsAmb rt q qs :=
  hop_amb_gen hC hem hB hrt _ pk

theorem hop_amb_em (hC : C.OK) (hem : C.P.em = true) {F : C.QFam d (Bits × Bits)} {fin : C.Final (Bits × Bits)} :
    avg (fun x => avg fun y => probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb fin ⟨x, y⟩))) ≤
      C.advQInj (C.qInjAdv F fin) := by
  unfold advQInj qInjAdv
  simp only [qbind_assoc]
  rw [probQROM_bits]
  refine avg_mono fun x => ?_
  rw [probQROM_bits]
  refine avg_mono fun y => probQROM_mono fun H => ?_
  unfold QProg.run G6 qSimGame qSimRun
  rw [Amb.runK_bind, Amb.runK_bind, Amb.runK_bind]
  refine runK_sim_mono (S := C.WSig) H (h := hnd C ⟨x, y⟩) (I := No4) (no4_step ⟨x, y⟩) (fun r χ hn => ?_) _ ({} : QSt C) (fun _ h => absurd h List.not_mem_nil) _
  obtain ⟨⟨msg, s⟩, st⟩ := r
  simp only [Amb.runK_ofProg]
  rw [Amb.ev_qrun, Amb.ev_qrun, ev_finAmb, ivH_ovr hn, uhH_ovr hn]
  simp only [reopen, bind_eq, pure_eq, bind_assoc', pure_bind', Amb.ev_bind]
  refine Amb.ev_mono _ _ fun ok => ?_
  have eu : ∀ G iv (f : _ → Rat), (C.uhash iv).ev G f = f (uhH G iv) := fun G iv f => by
    unfold uhash uhH; split <;> rfl
  have ep : ∀ {β : Type} G (a : β) (f : β → Rat), (Prog.pure a : Prog C.O β).ev G f = f a := fun _ _ _ => rfl
  simp only [Ctx.ev_hash, eu, ep, b2r_ind, decide_eq_true_eq, ovr_h4 hn, uhH_ovr hn,
    ovr_tag hn H (.inr (.inr rfl))]
  refine Rat.mul_le_mul_of_nonneg_right (ind_mono ?_) (qnorm_nn _)
  rintro ⟨rfl, h⟩
  rw [ite_eq_left rfl]
  exact injWin_em hC.params hem h

end Faest
