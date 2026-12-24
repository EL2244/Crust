import Faest.Proof.RealG1BodyA
/-! The commitment phase of the real signer against the body of the tree game. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

/-- The relation and the absorbing event of `simLe_body`. -/
def BodyR (C : Ctx) (k : C.Key) (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (Hd : Query → Prop) (st0 : St C) (x : PhA C × Cache C.P.M)
    (y : (Transcript C × St C) × Cache C.P.M) : Prop :=
  y.1.1 = C.trOf k pk x.1 δ ch1 ch2 ∧
    C.RelC (fun q => Hd q ∨ C.HidT k y.1.1 q) x.2 y.1.2 y.2 ∧ C.Frame st0 y.1.2
def BodyB (C : Ctx) (k : C.Key) (Hd : Query → Prop) (y : (Transcript C × St C) × Cache C.P.M) : Prop :=
  (∃ q ∈ y.1.2.log, Hd q ∨ C.HidT k y.1.1 q) ∨ ∃ q, Hd q ∧ C.HidT k y.1.1 q

theorem bodyB_of_log {k Hd} {p : Prog C.O (Transcript C)} {st : St C} {g} (h : ∃ q ∈ st.log, Hd q) :
    All (C.BodyB k Hd) (Faest.run (C.run (ask (S := C.O)) p st) g) :=
  (frame_run p st g).mono fun _ hy =>
    have ⟨q, hq, hd⟩ := h; .inl ⟨q, hy.2.2.2.2 q hq, .inl hd⟩

theorem simLe_gateStage (hC : C.OK) {k pk δ ch1 ch2} {Hd cR st g} (h : C.RelC Hd cR st g) {st0}
    (hf : C.Frame st0 st) (ivpre r iv uh com) :
    SimLe (C.BodyR k pk δ ch1 ch2 Hd st0) (C.BodyB k Hd)
      (Faest.run ((C.gatesReal iv ((C.g1PreOf r iv uh).u.setWidth _)
        (C.labels (C.g1PreOf r iv uh).Y).zipIdx).bind fun hs => .pure (C.mkD ivpre r iv uh com hs)) cR)
      (Faest.run (C.run (ask (S := C.O))
        ((C.gatesTree iv (C.gamma δ).getLsbD ((C.labels (C.g1PreOf r iv uh).Y).zipIdx.map fun le =>
          (if (C.gamma δ).getLsbD le.2 then le.1 ^^^ (C.g1PreOf r iv uh).u.setWidth _ else le.1, le.2))).bind
          fun hs => .pure (C.trOf k pk (C.mkD ivpre r iv uh com hs) δ ch1 ch2)) st) g) := by
  let T := fun hs => C.trOf k pk (C.mkD ivpre r iv uh com hs) δ ch1 ch2
  have hT : ∀ hs q, C.HidT k (T hs) q ↔ C.HidT k (T []) q := fun _ _ => Iff.rfl
  have hmem : ∀ le ∈ (C.labels (C.g1PreOf r iv uh).Y).zipIdx, le.2 < C.P.nmult ∧ C.HidT k (T [])
      (C.hidQ iv ((C.g1PreOf r iv uh).u.setWidth _) (C.gamma δ).getLsbD le) :=
    fun le hle => hidT_of_mem hC (C.mkD ivpre r iv uh com []) hle
  by_cases hall : ∀ le ∈ (C.labels (C.g1PreOf r iv uh).Y).zipIdx,
      cR.lookup (C.hidQ iv ((C.g1PreOf r iv uh).u.setWidth _) (C.gamma δ).getLsbD le) = none
  · have h' : C.RelC (fun q => Hd q ∨ C.HidT k (T []) q) cR st g :=
      h.bmono (fun _ => .inl) fun q hq => hq.elim (h.hdTag q) fun ⟨_, _, e⟩ => .inr (by rw [e])
    rw [brun_bind, bcrun_bind]
    refine (simLe_gates h' iv _ (C.gamma δ).getLsbD _ ?_ ?_ ?_).bind ?_ ?_
    · rw [List.zipIdx_map_snd]; exact List.nodup_range'
    · exact fun le hle => Nat.lt_trans (hmem le hle).1 hC.params.nmult_lt
    · exact fun le hle => ⟨.inr (hmem le hle).2, hall le hle⟩
    · rintro x y ⟨e, hr, hfr⟩
      exact SimLe.pure ⟨by rw [← e], hr, hf.btrans hfr⟩
    · exact fun y hy => .inl hy
  · apply SimLe.of_bad
    have ⟨le, hle⟩ := Classical.not_forall.1 hall
    have ⟨hle, hne⟩ := Classical.not_imp.1 hle
    have hH := (hmem le hle).2
    generalize hq : C.hidQ iv ((C.g1PreOf r iv uh).u.setWidth _) (C.gamma δ).getLsbD le = q at hH hne
    have htag : q.tag = .H5 := by rw [← hq]; rfl
    refine (ball_crun (P := fun t => C.HidT k t q)
      (all_bind.2 (all_of_forall (fun hs => (hT hs q).2 hH) _)) st g).mono fun y hy => ?_
    by_cases hd : Hd q
    · exact .inr ⟨q, hd, hy.2⟩
    · rw [h.view q hd] at hne
      cases hp : st.prog.lookup q with
      | some a => have := h.progTag q a hp; simp [htag] at this
      | none =>
        cases hg : g.lookup q with
        | none => simp [hp, hg] at hne
        | some a =>
          have := h.logged q a hg
          simp only [htag, reduceCtorEq, false_or] at this
          exact .inl ⟨q, hy.1.2.2.2.2 q this, .inr hy.2⟩

theorem simLe_rest (hC : C.OK) {k pk δ ch1 ch2} {Hd cR st g} (h : C.RelC Hd cR st g) {st0}
    (hf : C.Frame st0 st) (ivpre r iv uh) :
    SimLe (C.BodyR k pk δ ch1 ch2 Hd st0) (C.BodyB k Hd)
      (Faest.run (C.restR ivpre r iv uh) cR)
      (Faest.run (C.run (ask (S := C.O)) (C.restT k pk δ ch1 ch2 ivpre r iv uh) st) g) := by
  unfold restR restT
  rw [brun_bind, bcrun_bind]
  refine (simLe_logged h _).bind ?_ fun y hy => bodyB_of_log hy
  rintro x y ⟨e, hr, hfr⟩
  rw [← e]
  exact simLe_gateStage hC hr (hf.btrans hfr) ivpre r iv uh x.1

theorem noCoin_bhash (t i n) : NoCoin (C.hash t i n) := fun _ => trivial

theorem noCoin_ivUh (ivpre mu) : NoCoin (C.ivUh ivpre mu) := by
  unfold ivUh uhash
  refine (noCoin_bhash _ _ _).bind fun iv => NoCoin.bind ?_ fun _ => noCoin_pure _
  split
  · exact noCoin_pure _
  · exact noCoin_bhash _ _ _

theorem atMost_ivUh (ivpre mu) :
    (C.ivUh ivpre mu).AtMost (fun q : Query => !(q.tag = .H0 || q.tag = .H4)) 0 := by
  unfold ivUh uhash hash
  cases C.P.em <;> simp [ask, AtMost]

theorem simLe_ivStage (hC : C.OK) {k pk mu δ ch1 ch2} {Hd cR st g} (h : C.RelC Hd cR st g) (ivpre r) :
    SimLe (C.BodyR k pk δ ch1 ch2 Hd st) (C.BodyB k Hd)
      (Faest.run ((C.ivUh ivpre mu).bind fun p => C.restR ivpre r p.1 p.2) cR)
      (Faest.run ((C.ivUh ivpre mu).bind fun p => C.run (ask (S := C.O)) ((C.ivUh ivpre mu).bind fun p' =>
        C.treeRest k pk δ ch1 ch2 (C.outOfTree δ ivpre r p.1 p.2) p'.1 p'.2) st) g) := by
  rw [brun_bind, brun_bind]
  refine ((simLe_unlogged h _ (atMost_ivUh ivpre mu)).and_all (run_evalIn (noCoin_ivUh ivpre mu) cR)
    (all_of_forall (P := fun _ => True) (fun _ => trivial) _)).bind ?_ fun _ hy => hy.elim
  rintro x y ⟨⟨e, hr⟩, hev, -⟩
  have hs := simLe_logged hr (C.ivUh ivpre mu)
  rw [run_of_evalIn hev] at hs
  rw [bcrun_bind, ← e]
  have hs' := hs.and_all (P := fun x' => x' = (x.1, x.2)) (Q := fun _ => True) (all_pure.2 rfl)
    (all_of_forall (fun _ => trivial) _)
  have := SimLe.bind (R' := C.BodyR k pk δ ch1 ch2 Hd st) (bad' := C.BodyB k Hd)
    (g₁ := fun x' => Faest.run (C.restR ivpre r x.1.1 x.1.2) x'.2)
    (g₂ := fun y' => Faest.run (C.run (ask (S := C.O)) (C.treeRest k pk δ ch1 ch2
      (C.outOfTree δ ivpre r x.1.1 x.1.2) y'.1.1.1 y'.1.1.2) y'.1.2) y'.2) hs' ?_
    (fun y hy => bodyB_of_log hy)
  · rwa [pure_bind'] at this
  · rintro x' y' ⟨⟨e', hr', hfr⟩, hx, -⟩
    have : y'.1.1 = x.1 := by rw [← e', hx]
    rw [this, treeRest_honest hC.params]
    exact simLe_rest hC hr' hfr ivpre r x.1.1 x.1.2

theorem simLe_body (hC : C.OK) {k pk mu rho} {Hd cR st g} (h : C.RelC Hd cR st g)
    (h3 : cR.lookup ⟨.H3, C.zH3 pk.x k mu rho⟩ = none) (δ ch1 ch2) :
    SimLe (fun x y => y.1.1 = C.trOf k pk x.1 δ ch1 ch2 ∧
        C.RelC (fun q => Hd q ∨ q = ⟨.H3, C.zH3 pk.x k mu rho⟩ ∨ C.HidT k y.1.1 q) x.2 y.1.2 y.2 ∧
        C.Frame st y.1.2)
      (fun y => (∃ q ∈ y.1.2.log, Hd q ∨ q = ⟨.H3, C.zH3 pk.x k mu rho⟩ ∨ C.HidT k y.1.1 q) ∨
        ∃ q, Hd q ∧ C.HidT k y.1.1 q)
      (Faest.run (C.phaseA k pk mu rho) cR) (Faest.run (C.body1 k pk mu δ ch1 ch2 st) g) := by
  have h' : C.RelC (fun q => Hd q ∨ q = ⟨.H3, C.zH3 pk.x k mu rho⟩) cR st g :=
    h.bmono (fun _ => .inl) fun q hq => hq.elim (h.hdTag q) fun e => .inl (by rw [e])
  have hreg : Reg fun a : BitVec C.P.M =>
      ((a.setWidth (C.P.lam + 128)).extractLsb' 0 C.P.lam,
        (a.setWidth (C.P.lam + 128)).extractLsb' C.P.lam 128) :=
    (Reg.extract2 0 C.P.lam C.P.lam 128 (by omega) (Nat.le_refl _)).comp
      (Reg.setWidth (by have := hC.params.lam_ge; unfold Params.M; omega))
  intro f₁ f₂ b₁ b₂ hR hB
  change wp _ cR f₁ ≤ wp _ g f₂
  rw [phaseA_eq, body1_eq]
  unfold hash
  rw [bind_assoc', wp_bind, wp_ask_miss h3, wp_bind, wp_bits]
  simp only [pure_bind']
  conv => rhs; arg 1; intro ivpre; rw [wp_bind, wp_bits]
  rw [avg_comm, ← avg_prod (fun p : C.Key × BitVec 128 => wp ((C.ivUh p.2 mu).bind fun p' =>
      C.run (ask (S := C.O)) ((C.ivUh p.2 mu).bind fun p'' =>
        C.treeRest k pk δ ch1 ch2 (C.outOfTree δ p.2 p.1 p'.1 p'.2) p''.1 p''.2) st) g f₂), ← hreg]
  refine avg_mono fun a => ?_
  refine simLe_ivStage hC (h'.add_hid (.inr rfl) a) _ _ f₁ f₂ b₁ b₂ ?_ ?_
  · rintro x y ⟨e, hr, hf⟩
    exact hR x y ⟨e, by simpa only [or_assoc] using hr, hf⟩
  · rintro y (hy | ⟨q, hq | hq, ht⟩)
    · exact hB y (.inl (by simpa only [or_assoc] using hy))
    · exact hB y (.inr ⟨q, hq, ht⟩)
    · obtain ⟨_, _, e⟩ := ht
      rw [hq] at e; cases e

theorem body1_all (k pk mu δ ch1 ch2) (st : St C) (g) :
    All (fun y => C.Frame st y.1.2 ∧ y.1.1.labels.length = C.P.nmult)
      (Faest.run (C.body1 k pk mu δ ch1 ch2 st) g) := by
  unfold body1
  refine all_run_bind.2 (all_of_forall (fun o => ?_) _)
  refine ball_crun (P := fun t : Transcript C => t.labels.length = C.P.nmult) ?_ st o.2
  rw [treeBody_eq]
  refine all_bind.2 (all_of_forall (fun p => ?_) _)
  unfold treeRest
  refine all_bind.2 (all_of_forall (fun com => ?_) _)
  refine all_bind.2 (all_of_forall (fun hs => ?_) _)
  simp [labels_length]

end Ctx
end Faest
