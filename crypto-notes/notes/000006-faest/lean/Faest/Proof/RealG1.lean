import Faest.Proof.RealG1Fresh
import Faest.Proof.G2SimLift
/-! The real game is dominated by the real tree world. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

abbrev G1Signed (C : Ctx) := List (Bits × Option (Signature C.P))

/-- The simulation relation between signing queries. -/
structure Rel1 (k : C.Key) (pk : PK C.P) (s : C.G1Signed × Cache C.P.M) (t : St C × Cache C.P.M) : Prop where
  rel : C.RelC (C.Hid k pk t.1.recs) s.2 t.1 t.2
  len : ∀ r ∈ t.1.recs, r.masks.vals.length = C.P.nmult
  sigs : ∀ r ∈ t.1.recs, evalIn s.2 (C.signPost k pk r.mu r.rho) = some r.sig
  signed : s.1.map (·.1) = t.1.signed

theorem G1Bad.frame {k} {st st' : St C} (h : C.G1Bad k st) (hf : C.Frame st st') : C.G1Bad k st' := by
  rcases h with h | h
  · exact .inl (hf.2.2.2.1 ▸ h)
  · exact .inr (hf.2.1 ▸ candidates_mono hf.2.2.2.2 (fun _ h => h) h)

theorem g1_simSign_eq (k pk msg rho) (st : St C) :
    C.simSign (ask (S := C.O)) pk (C.body1 k pk) msg rho st =
      (C.run (ask (S := C.O)) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st).bind fun r =>
        match r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho with
        | some x => .pure (x.sig, { r.2 with signed := msg :: r.2.signed })
        | none => C.fresh1 k pk r.1 rho { r.2 with signed := msg :: r.2.signed } := rfl

theorem bad1_fresh {k pk mu rho} {st : St C} (h : C.G1Bad k st) (g) :
    All (fun y => C.G1Bad k y.1.2) (Faest.run (C.fresh1 k pk mu rho st) g) := by
  unfold fresh1
  rw [all_run_bind]; refine all_of_forall (fun a1 => ?_) _
  rw [all_run_bind]; refine all_of_forall (fun a2 => ?_) _
  rw [all_run_bind]; refine all_of_forall (fun a3 => ?_) _
  rw [all_run_bind]; refine (body1_all k pk mu _ _ _ st a3.2).mono fun y hy => ?_
  show C.G1Bad k (C.g1Finish mu rho a1.1 a2.1 a3.1 y.1.1 y.1.2).2
  rcases h.frame hy.1 with h | h
  · left; simp [g1Finish, h]
  · exact .inr (candidates_mono (fun _ h => h) (List.subset_cons_self _ _) h)

theorem bad1_after {k pk msg rho} (y : (C.Mu × St C) × Cache C.P.M) (h : C.G1Bad k y.1.2) :
    All (fun z => C.G1Bad k z.1.2) (Faest.run
      (match y.1.2.recs.find? fun x => x.mu == y.1.1 && x.rho == rho with
        | some x => .pure (x.sig, { y.1.2 with signed := msg :: y.1.2.signed })
        | none => C.fresh1 k pk y.1.1 rho { y.1.2 with signed := msg :: y.1.2.signed }) y.2) := by
  split
  · exact h
  · exact bad1_fresh (st := { y.1.2 with signed := msg :: y.1.2.signed }) h _

theorem simLe_ro (hC : C.OK) {α} {k pk s t} (h : C.Rel1 k pk s t) (p : Prog C.O α) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.Rel1 k pk (s.1, x.2) (y.1.2, y.2) ∧ C.Frame t.1 y.1.2)
      (fun y => C.G1Bad k y.1.2) (Faest.run p s.2) (Faest.run (C.run (ask (S := C.O)) p t.1) t.2) := by
  intro f₁ f₂ b1 b2 hR hB
  classical
  have hall := frame_run p t.1 t.2
  refine Rat.le_trans (((simLe_logged h.rel p).and_all (run_suffix p s.2) hall) f₁
    (fun y => if C.Frame t.1 y.1.2 then f₂ y else 1) b1 ?_ ?_ ?_) ?_
  · intro y; split
    · exact b2 _
    · exact ⟨by decide, Rat.le_refl⟩
  · rintro x y ⟨⟨e, hr, hf⟩, hx, _⟩
    rw [ite_eq_left hf]
    refine hR _ _ ⟨e, ⟨?_, ?_, ?_, ?_⟩, hf⟩
    · show C.RelC (C.Hid k pk y.1.2.recs) _ _ _; rw [hf.2.1]; exact hr
    · show ∀ r ∈ y.1.2.recs, _; rw [hf.2.1]; exact h.len
    · show ∀ r ∈ y.1.2.recs, _; rw [hf.2.1]; exact fun r hr => (evalIn_ext hx.2 (h.sigs r hr)).1
    · exact h.signed.trans hf.2.2.1.symm
  · rintro y ⟨q, hq, hd⟩
    split
    · rename_i hf; rw [← hf.2.1] at hd; exact hB _ (bad1_of_hid hC.params hq hd)
    · rfl
  · refine expect_mono_on hall fun y hy => ?_
    rw [ite_eq_left hy]; exact Rat.le_refl

theorem simLe_sign (hC : C.OK) {k pk s t} (h : C.Rel1 k pk s t) (msg rho) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.Rel1 k pk ((msg, x.1) :: s.1, x.2) (y.1.2, y.2))
      (fun y => C.G1Bad k y.1.2) (Faest.run (C.sign k pk msg rho) s.2)
      (Faest.run (C.simSign (ask (S := C.O)) pk (C.body1 k pk) msg rho t.1) t.2) := by
  rw [sign_eq, g1_simSign_eq]
  unfold Faest.run
  rw [simulate_bind, simulate_bind]
  refine (simLe_ro hC h _).bind ?_ fun y hy => bad1_after y hy
  rintro ⟨mu, cR⟩ ⟨⟨mu', st⟩, g⟩ ⟨e, hr, _⟩
  dsimp only at e hr ⊢
  subst e
  by_cases hb : C.G1Bad k st
  · exact SimLe.of_bad _ (bad1_after ((mu, st), g) hb)
  have hs : (((msg, (none : Option (Signature C.P))) :: s.1).map (·.1)) = msg :: st.signed :=
    congrArg (msg :: ·) hr.signed
  split
  · rename_i x hx
    have hm := List.mem_of_find?_eq_some hx
    have hp := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have he := hr.sigs x hm
    rw [hp.1, hp.2] at he
    have := run_of_evalIn he
    unfold Faest.run at this
    rw [this]
    exact SimLe.pure ⟨rfl, ⟨⟨hr.rel.1, hr.rel.2, hr.rel.3, hr.rel.4⟩, hr.len, hr.sigs, hs⟩⟩
  · rename_i hx
    rw [List.find?_eq_none] at hx
    have hf := simLe_fresh hC (k := k) (pk := pk) (mu := mu) (rho := rho) (cR := cR) (g := g)
      (st := { st with signed := msg :: st.signed }) ⟨hr.rel.1, hr.rel.2, hr.rel.3, hr.rel.4⟩ hr.len
      (fun r h e => hx r h (by simp [e.1, e.2])) hb
    refine (hf.and_all ((run_suffix _ cR).and (run_evalIn (noCoin_signPost k pk mu rho) cR))
      (all_of_forall (P := fun _ => True) (fun _ => trivial) _)).mono ?_ fun _ h => h
    rintro x y ⟨⟨e, h1, h2, r, h3, h4, h5, h6, h7⟩, ⟨⟨_, hx⟩, hev⟩, _⟩
    refine .inl ⟨e, h1, ?_, ?_, hs.trans h2.symm⟩
    · show ∀ r ∈ y.1.2.recs, _
      rw [h3]; exact List.forall_mem_cons.2 ⟨h7, hr.len⟩
    · show ∀ r ∈ y.1.2.recs, _
      rw [h3]
      exact List.forall_mem_cons.2 ⟨by rw [h4, h5, h6]; exact hev,
        fun r h => (evalIn_ext hx (hr.sigs r h)).1⟩

theorem logged_eq_run (q : Query) (st : St C) :
    C.logged (ask (S := C.O)) q st = C.run (ask (S := C.O)) (ask (S := C.O) q) st := by
  unfold run; rw [simulate_ask]

theorem simLe_forger (hC : C.OK) {α} (k pk) (A : Prog C.AdvSig α) :
    SimLe (fun x y => x.1 = y.1 ∧ C.Rel1 k pk x.2 y.2) (fun y => C.G1Bad k y.2.1)
      (A.simulate (comp (C.realOracles k pk) lazyRO) ([], []))
      (A.simulate (comp (C.simOracles (ask (S := C.O)) pk (C.body1 k pk)) lazyRO) ({}, [])) := by
  refine SimLe.simulate (bad := fun t : St C × Cache C.P.M => C.G1Bad k t.1) ?_ ?_ A ?_
  · rintro q ⟨st, g⟩ hb
    refine (all_comp _ _ _ _ _).2 ?_
    cases q with
    | ro q =>
      show All _ (Faest.run (C.logged _ q st) g)
      rw [logged_eq_run]; exact (frame_run _ st g).mono fun y hy => hb.frame hy
    | sign msg rho =>
      show All _ (Faest.run (C.simSign _ pk _ msg rho st) g)
      rw [g1_simSign_eq]
      exact all_run_bind.2 ((frame_run _ st g).mono fun y hy => bad1_after y (hb.frame hy))
  · rintro q ⟨s, cR⟩ ⟨st, g⟩ hr _ f₁ f₂ b1 b2 hR hB
    rw [expect_comp, expect_comp]
    cases q with
    | ro q =>
      show wp ((ask (S := C.O) q).bind _) _ _ ≤ wp (C.logged _ q st) _ _
      rw [wp_bind, logged_eq_run]
      exact simLe_ro hC hr _ _ _ (fun _ => b1 _) (fun _ => b2 _)
        (fun x y h => hR _ _ ⟨h.1, h.2.1⟩) fun y h => hB _ h
    | sign msg rho =>
      show wp ((C.sign k pk msg rho).bind _) _ _ ≤ wp (C.simSign _ pk _ msg rho st) _ _
      rw [wp_bind]
      exact simLe_sign hC hr msg rho _ _ (fun _ => b1 _) (fun _ => b2 _)
        (fun x y h => hR _ _ ⟨h.1, h.2⟩) fun y h => hB _ h
  · refine ⟨⟨fun _ _ => rfl, ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩, ?_, ?_, rfl⟩
    · rintro q ⟨r, hr, _⟩; cases hr
    · cases h
    · cases h
    · intro r hr; cases hr
    · intro r hr; cases hr

theorem lift_simRun_tree (k pk) (A : C.Forger) :
    (C.simRun (fun q => ask (S := C.TreeSig) (.ro q)) pk (fun mu δ ch1 ch2 st =>
      (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
        C.run (fun q => ask (S := C.TreeSig) (.ro q)) (C.treeBody k pk mu δ ch1 ch2 o) st) A).lift C.treeReal
      = C.simRun (ask (S := C.O)) pk (C.body1 k pk) A := by
  have e1 : (fun q => (ask (S := C.TreeSig) (.ro q)).lift C.treeReal) = ask (S := C.O) :=
    funext fun q => lift_ask (S := C.TreeSig) C.treeReal (TreeQ.ro q)
  rw [simRun_lift, e1]
  congr 1
  funext mu δ c1 c2 st
  rw [lift_bind, lift_ask]
  unfold body1
  congr 1
  funext o
  rw [run_lift, e1]

/-- Per-key form, for any winning condition on the signed messages, the forgery and the verdict. -/
theorem real_le_tree_gen (hC : C.OK) (A : C.Forger) (k pk)
    (W : List Bits → Bits × Signature C.P → Bool → Prop) :
    wp (((A pk).simulate (C.realOracles k pk) []).bind fun r =>
        (C.verify pk r.1.1 r.1.2).bind fun ok => .pure (r, ok)) []
      (fun x => ind (W (x.1.1.2.map (·.1)) x.1.1.1 x.1.2)) ≤
    wp (C.simRun (ask (S := C.O)) pk (C.body1 k pk) A) []
      (fun x => ind (W x.1.2.signed (x.1.1.1, x.1.1.2.1) x.1.1.2.2 ∨ C.G1Bad k x.1.2)) := by
  show _ ≤ wp (((A pk).simulate (C.simOracles (ask (S := C.O)) pk (C.body1 k pk)) {}).bind fun r =>
    (C.run (ask (S := C.O)) (C.verify pk r.1.1 r.1.2) r.2).bind fun o =>
      .pure ((r.1.1, r.1.2, o.1), o.2)) [] _
  rw [wp_bind, wp_bind, wp_simulate, wp_simulate]
  have b : ∀ p : Prop, 0 ≤ ind p ∧ ind p ≤ 1 := fun p => ⟨ind_nonneg p, ind_le_one p⟩
  refine simLe_forger hC k pk (A pk) _ _
    (fun _ => ⟨wp_nonneg _ _ fun _ => (b _).1, wp_le _ _ fun _ => (b _).2⟩)
    (fun _ => ⟨wp_nonneg _ _ fun _ => (b _).1, wp_le _ _ fun _ => (b _).2⟩) ?_ ?_
  · rintro ⟨o, s, cR⟩ ⟨o', st, g⟩ ⟨e, hr⟩
    dsimp only at e hr ⊢
    subst e
    rw [wp_bind, wp_bind]
    refine simLe_ro hC hr _ _ _ (fun _ => b _) (fun _ => b _) ?_ fun y h => ind_true (.inr h)
    rintro x y ⟨e, h1, _⟩
    refine ind_mono fun hw => .inl ?_
    have := h1.signed
    dsimp only at this hw ⊢
    rw [← this, ← e]; exact hw
  · rintro ⟨o', st, g⟩ hb
    dsimp only at hb ⊢
    rw [wp_bind]
    exact (wp_congr_on (g := fun _ => 1) (frame_run _ st g)
      fun y hy => ind_true (.inr (hb.frame hy))).trans (wp_const _ _ _)

theorem wp_keyGen' {α : Type} (k : C.Key × PK C.P → Prog C.O α) (c f) :
    wp (C.keyGen.bind k) c f = (C.keyGen (S := Sig.empty)).expect fun kp => wp (k kp) c f := by
  rw [wp_bind, ← keyGen_lift (S := Sig.empty) (S' := C.O) (fun (q : Empty) => nomatch q)]
  exact wp_embed _ _ _

theorem real_le_tree (hC : C.OK) (A : C.Forger) :
    C.advEUF A ≤ probROM ((C.treeAdv A).lift C.treeReal) := by
  unfold advEUF eufGame treeAdv
  simp only [probROM_eq, bind_eq, pure_eq]
  rw [lift_bind, keyGen_lift, wp_keyGen', wp_keyGen']
  refine expect_mono _ fun kp => ?_
  rw [lift_bind, lift_simRun_tree]
  simp only [lift_pure]
  have := real_le_tree_gen hC A kp.1 kp.2 fun l f ok => ok = true ∧ f.1 ∉ l
  simp only [wp_bind, wp_pure] at this ⊢
  refine Rat.le_trans (wp_mono _ _ fun r => wp_mono _ _ fun o => ind_mono ?_)
    (Rat.le_trans this (wp_mono _ _ fun r => ind_mono ?_))
  · simp
  · simp only [G1Bad, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
    rintro (h | h | h)
    · exact .inl (.inl ⟨h.1, by simpa using h.2⟩)
    · exact .inl (.inr h)
    · exact .inr h

end Ctx
end Faest
