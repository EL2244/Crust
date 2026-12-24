import Sylvanite.Proof.Math.Final.DefinedPop
import Sylvanite.Proof.Math.Final.Secure
import Sylvanite.Proof.Math.Live.EndFinal
/-! The liveness cores for Sylvanite in the random-oracle model. -/
open ENNReal Function
namespace Sylvanite.Final
open Model Privacy Suite Seeding Bridge Consts Scheme
open _root_.Sylvanite.Comp hiding pure

section typed
variable {S : Suite} {Z : Seeding S} {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk} {ε f : ℝ≥0∞} {cp cv : ℕ}

theorem firstSomeN_ne {Q R T α} {c : T → Comp Q R (Option α)} {t ts H o}
    (m : May H (firstSomeN c (t :: ts)) o) : o.1 ≠ 0 := by
  obtain ⟨_ | a, -, m'⟩ := may_bind m
  · obtain ⟨_, -, rfl⟩ := may_map m'; simp
  · cases may_pure m'; simp

/-- A bound on the chance that all attempts of Blind fail, from any small table. -/
theorem pr_tired (hZ : Z.Faithful Dcl Dpk ε) (hc : S.cl.Costs cp cv) {T T₀} (hf : S.BlindFails T₀ f)
    (ck t xs) {s : Z.Logs} (hs : Small T s) (hT : T + S.P.blindTries * cp ≤ T₀) :
    Pr ((coin (PMF.uniformOfFintype Z.Sd) >>= Z.blindN ck t xs).run Z.rom s)
      (fun o => o.1.1 ≠ 0 ∧ o.1.2 = none) ≤ f ^ S.P.blindTries + Z.seedErr ε T := by
  have := (blindN_CC hZ T 0 ck t xs _ pure (fun _ => .pure _ _) s hs.2.2
    (fun o => o.1 ≠ 0 ∧ o.2 = none)).1
  simp only [Pr_map, add_zero, _root_.bind_pure] at this
  refine this.trans (add_le_add ?_ le_rfl)
  change Pr (Comp.run Z.rom _ s) _ ≤ _
  rw [run_lift_quiet ((quiet_blindN ..).mono_weight wKid_le), Pr_map, Suite.blindN, run_bind,
    pr_bind_ex]
  refine ex_le_of_le _ fun a ha => ?_
  cases hh : S.H.toH a.1 with
  | none => exact (pr_eq_zero (by simp)).le.trans zero_le
  | some h =>
  simp only
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun x hx => ?_
  split_ifs with h0
  · exact (pr_eq_zero (by simp)).le.trans zero_le
  have hl : x.2.2.1.length ≤ s.1.2.1.length := by
    have := Client.run_clLen (Client.points_cl ck.kid t xs) _ _ hx
    rwa [(mem_hash ha).2] at this
  rw [Client.run_liftCl, Pr_map]
  exact (Pr_mono _ fun _ _ e => e.2).trans (pr_blind_none hc hf ck t xs (S.H.toH_short _ _ hh)
    (not_exists.1 h0) _ _ (by have := hs.2.1; omega))
end typed

theorem zero_fresh {Q R Leak} {S : Scheme Q R Leak} {M : Model Q R} {L : S.Last} {ε}
    (h : S.ZeroCore M L ε) : S.fresh.ZeroCore M { L with } ε := by
  have e : ∀ c, S.fresh.undefined { L with } c = S.undefined L c := fun c => by
    unfold undefined
    refine congrArg (Comp.bind _) (funext ?_)
    rintro ⟨_, _ | _⟩ <;> rfl
  intro A qH u n a
  simp only [e]
  exact h A qH u n a

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
namespace Setting

abbrev ok (_ : Setting C N) := Final.Allowed P.nMain (P.e != 0)

theorem ok_iff {t xs} : T.ok t xs ↔ Admissible T.W t xs := by
  rw [Setting.W, admissible_iff, ok, Final.Allowed]; simp

theorem inj : T.W.Inj := codec_inj T.fits.q T.fits.p T.hwcl T.E.hw

theorem admits : T.sch.fresh.Admits T.ok where
  len _ _ h := h.2.2.1
  mem _ _ h x hx := ⟨h.1, h.2.1, List.length_replicate .., fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact h.2.2.2 x hx⟩

theorem refusing {Leak} (f : ℕ → Leak) (O) :
    ((scheme T.W (attempts T.W) T.Good T.β).mapLeak f).Refusing T.ok O where
  lens t xs ys e h := ⟨h.1, h.2.1, by rw [← h.2.2.1]; simpa using congrArg List.length e.symm,
    fun y hy => by
      obtain ⟨x, hx, e'⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := List.length) hy)
      exact e' ▸ h.2.2.2 x hx⟩
  blind ck t xs n o m := by
    obtain ⟨o, m', rfl⟩ := may_map m
    erw [May, T.eval_subst_lower] at m'
    obtain ⟨rnd, -, m1⟩ := may_bind m'
    obtain ⟨r, m2, rfl⟩ := may_map m1
    have m3 := may_liftR m2
    simp only [attempts, wBlind] at m3
    split at m3
    · rename_i a b h1 h2
      exact absurd (T.ok_iff.2 ⟨⟨a, (T.inj.tag.isPartialInv _ _).1 h1⟩,
        b, (T.inj.inputs.isPartialInv _ _).1 h2⟩) n
    · cases may_pure m3; rfl

noncomputable def lstF : T.sch.fresh.Last := { T.lst with }

theorem defLaws (hL : T.Lens) (u : T.Uncut) (hY : (C.seeding N).Yields) (hb : P.blindTries ≠ 0) {H}
    (hH : T.Ok H) : T.sch.fresh.DefLaws T.ok (· != 0) T.lstF H where
  last := ⟨(lastLaws hH).name, (lastLaws hH).point⟩
  loads := (honestLaws hL).toLoads
  consistent := consistent T.plain_attempts hL
  blind sk pk hk l ck v t xs o g r m := by
    obtain ⟨s, -, l', hk⟩ := hk
    obtain ⟨_, v'⟩ := loads T.plain_attempts hL hk
    cases eq_of_pure (v.symm.trans v')
    obtain ⟨seed, a, hv, -⟩ := of_keyGen T.plain_attempts hk
    obtain ⟨-, -, k2, km, -, -⟩ := keyFacts T.supported hv
    obtain ⟨⟨t, rfl⟩, xs, rfl⟩ := T.ok_iff.1 o
    have d : ∀ i, ∃ y, ((C.suite N).direct sk.1 t (xs i)).eval (induced (zf H)) = PMF.pure (some y) :=
      fun i => by
        obtain ⟨_ | y, e⟩ := (det_prf sk.1.kid sk.1.coins.k t (xs i)).eval_pure (induced (zf H))
        swap; · exact ⟨y, e⟩
        refine absurd ⟨T.W.input (xs i), List.mem_ofFn.2 ⟨i, rfl⟩, 0, ?_⟩ g
        simp only [Gives, fresh, sch, typed, attempts, wPrf, partialInv_left T.inj.tag _,
          partialInv_left T.inj.input _, eval_map, eval_zf]
        erw [eval_map, eval_induced, e, PMF.pure_map, PMF.pure_map]; rfl
    obtain ⟨rnd, -, m1⟩ := may_bind m
    obtain ⟨r, m2, rfl⟩ := may_map m1
    have m3 := may_liftR m2
    simp only [attempts, wBlind, partialInv_left T.inj.tag _, partialInv_left T.inj.inputs _] at m3
    obtain ⟨⟨n, r⟩, m4, rfl⟩ := may_map m3
    refine ⟨fun e => ?_, ?_⟩
    · obtain rfl : r = none := by
        cases r
        exacts [rfl, by cases e]
      obtain ⟨ts, -, m5⟩ := may_bind m4
      have z : ∀ i, (symAt (induced (zf H)) sk.1.kid sk.1.coins.k t (xs i)).isSome := fun i => by
        obtain ⟨y, e⟩ := d i
        have := (eval_pre (induced (zf H)) sk.1.kid sk.1.coins.k t (xs i) fun F => some <$>
          hash (S := C.suite N) (.h2 sk.1.kid t (xs i) F)).symm.trans e
        rcases h : symAt (induced (zf H)) sk.1.kid sk.1.coins.k t (xs i) with _ | F
        · rw [h] at this; cases eq_of_pure this
        · rfl
      simp only [May, eval_induced, blindOn, eval_bind, eval_hash, PMF.pure_bind] at m5
      have i₀ : Fin (C.suite N).P.nMain := ⟨0, Nat.pos_of_ne_zero T.W_ok.main.ne'⟩
      rcases hh : (C.suite N).H.toH (induced (zf H) (.inl (.ht sk.1.kid t))) with _ | h
      · simpa [symAt, hh] using z i₀
      simp only [hh, eval_bind, PMF.mem_support_bind_iff] at m5
      obtain ⟨x, hx, m5⟩ := m5
      rw [eval_forFin_det _ (a := fun i => (C.suite N).H.toX (induced (zf H)
        (.inl (.h1 sk.1.kid t (xs i))))) fun i => by simp [PMF.pure_map]] at hx
      cases (PMF.mem_support_pure_iff ..).1 hx
      rw [if_neg fun ⟨i, e⟩ => by simpa [symAt, hh, e] using z i] at m5
      rw [liftCl, eval_subst_of _ _ _ (fun q => show _ = PMF.pure (induced (zf H) (.inr (.inl q)))
        from rfl)] at m5
      rcases e : List.ofFn ts with _ | ⟨t', ts'⟩
      · exact absurd (List.length_ofFn.symm.trans (congrArg List.length e)) hb
      simpa using firstSomeN_ne (e ▸ m5)
    rintro _ _ e w mw
    rcases r with _ | ⟨req, st⟩ <;> cases e
    obtain ⟨z, h1, h2⟩ := finalize_evaluate T.noWrap T.bounded T.completeCl k2 km (facts_blindN hY m4)
    choose y hy using d
    rw [directAll, eval_map, eval_forFin_det _ hy, PMF.pure_map, if_pos (by simp)] at h2
    cases eq_of_pure h2
    simp only [May, fresh, sch, typed, attempts, wEvaluate, id_eq, u.req _ _ _ _ _ _ _ _ m4,
      partialInv_left T.inj.tag _, partialInv_left T.inj.req _, eval_map, eval_zf, eval_induced,
      PMF.mem_support_map_iff] at mw
    obtain ⟨_, ⟨resp, mr, rfl⟩, rfl⟩ := mw
    have all : ∀ b ∈ ((resp.elim (pure none) ((C.suite N).finalize st)).eval
        (induced (zf H))).support, b.isSome := fun b hb' => by
      rw [eval_bind] at h1
      have := (PMF.mem_support_bind_iff _ (fun r => (r.elim (pure none)
        ((C.suite N).finalize st)).eval (induced (zf H))) b).2 ⟨resp, mr, hb'⟩
      rw [h1] at this
      cases (PMF.mem_support_pure_iff ..).1 this; rfl
    rcases resp with _ | resp
    · cases all none (by simp)
    refine ⟨_, rfl, fun z mz => ?_⟩
    simp only [May, fresh, sch, typed, attempts, wFinalize, partialInv_left T.inj.resp _, eval_map,
      eval_zf, eval_induced] at mz
    obtain ⟨_, mz', rfl⟩ := (PMF.mem_support_map_iff ..).1 mz
    obtain ⟨b, mb, rfl⟩ := (PMF.mem_support_map_iff ..).1 mz'
    simpa using all b mb

variable {a f εt : ℝ≥0∞}

theorem keyFail {T₀} (ha : (C.suite N).KeyRate T₀ a) (h₀ : P.keyTries * (T.cpk + 1) ≤ T₀) :
    Pr (T.model.run (hon T.sch.fresh.make)) (·.2 = none) ≤
      (1 - a) ^ P.keyTries + (C.seeding N).keyErr T.ε 0 := by
  refine le_trans ?_ (Seeding.pr_keyGen_none T.faithful T.costPk ha h₀)
  have e : T.model.run (hon (liftR (coin (PMF.uniformOfFintype (C.seeding N).Sd) >>=
      (C.seeding N).keyGen))) = _ := romT_typed ..
  rw [flat_hon, liftR_raise, Functor.map_map, id_map'] at e
  rw [← Pr_map _ Prod.fst (· = none), ← e]
  refine (T.pointwise.pr_le (ε := 0) fun H _ _ e t => ?_).trans_eq (add_zero _)
  rw [at_run_hon, at_run_hon, add_zero, make, eval_zf, eval_bind, eval_bind, eval_coin, eval_coin]
  erw [PMF.bind_map]
  rw [pr_bind_ex, pr_bind_ex]
  refine ex_mono _ fun s _ => ?_
  simp only [Function.comp, fresh, sch, typed, partialInv_left encD_injective _, attempts, eval_zf,
    eval_bind, pr_bind_ex]
  erw [eval_map]
  rw [pr_eq_ex, ex_map]
  refine ex_mono _ fun o _ => ?_
  rcases o with _ | ⟨i, k⟩
  · exact (Pr_le_one _ _).trans_eq (if_pos rfl).symm
  · exact (pr_eq_zero fun x hx => by
      obtain ⟨_, -, h⟩ := may_bind hx
      cases may_pure h; simp).le.trans zero_le

theorem tiredCore {T₀} (hf : (C.suite N).BlindFails T₀ f) {cB} (hB : ∀ k t xs,
    (T.sch.blind k t xs).QBound cB) : T.sch.fresh.TiredCore (· != 0) T.model fun qH n =>
      if qH + cB * n + P.blindTries * T.cp ≤ T₀ then
        n * (f ^ P.blindTries + (C.seeding N).seedErr T.ε (qH + cB * n)) else 1 := by
  intro α B qH n hH hn
  dsimp only
  split_ifs with hT
  swap; · exact Pr_le_one _ _
  rw [romT_typed, serve_eq_drive, drive, flat]
  erw [subst_sim, sim_sim]
  rw [Functor.map_map, run_map, run_sim]
  simp only [Pr_map]
  refine run_hazard (σ := (Bool × T.β.Tab) × (C.seeding N).Logs)
    (fun m s => ∃ k, k + m ≤ qH + cB * n ∧ Small k s.2) (fun s => s.1.1 = true)
    (fun q m s ⟨k, a, b⟩ _ o ho => .inr ?_) (fun q m s ⟨k, a, b⟩ nb => ?_) hn
    (Cost.add hH (hn.smul cB)) _ ⟨0, by omega, le_rfl, le_rfl, le_rfl⟩ (by simp)
  · obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    refine ⟨_, ?_, Small.run (Cost.map (T.β.raise_qbound (n := wHash T.model _ q +
      wCall T.model (fun _ => cB * 1) q) ?_ _) _) b o ho'⟩
    · exact (add_assoc ..).trans_le a
    rcases q with (e | q) | q
    · exact e.elim
    · exact (Cost.ask (w := fun _ => 1) q).map _
    · exact (flat_qbound T.β (cost_hon ((hB ..).map _))).mono (by simp)
  rw [compose, Pr_map, run_map, Pr_map]
  rcases q with (e | q) | ⟨ck, t, xs⟩
  · exact e.elim
  · refine (pr_eq_zero fun o ho => ?_).le.trans zero_le
    erw [subst_map, sim_map, run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho; exact nb
  have e : (hon (T.sch.fresh.blinder (· != 0) (ck, t, xs) s.1.1) : T.model.Prog _).subst plain = _ :=
    flat_hon ..
  erw [e]
  simp only [blinder, fresh, sch, typed, attempts, sim_map, sim_bind, sim_coin, liftR_raise,
    bind_map_left, _root_.map_bind, Functor.map_map, wBlind]
  simp only [Sum.elim_inr, Nat.cast_one, one_mul]
  split
  · rename_i t' xs' _ _
    refine le_trans (le_of_eq ?_) (pr_tired T.faithful T.costCl hf ck t' xs'
      (show Small (qH + cB * n) s.2 from ⟨b.1.trans (by omega), b.2.1.trans (by omega),
        b.2.2.trans (by omega)⟩) hT)
    rw [run_bind, run_bind, pr_bind_ex, pr_bind_ex]
    refine congrArg _ (funext fun a => ?_)
    erw [run_map, run_map, Pr_map, Pr_map]
    refine congrArg _ (funext fun o => ?_)
    simp [nb]
  · refine (pr_eq_zero fun o ho => ?_).le.trans zero_le
    simp at ho
    obtain ⟨-, rfl⟩ := ho; simpa using nb

theorem tagCore (ht : (C.suite N).TagFails εt) : T.sch.fresh.TagCore T.ok T.lstF T.model fun q =>
    (q + 1 : ℕ) * stuckRate εt (wideMax P) (64 * wideMax P) (q + 1) := by
  intro B q hB
  rw [romT_typed, flat_bind, sim_bind, Pr_map, run_map, Pr_map]
  have c := T.β.raise_qbound (flat_qbound T.β hB) ([], [])
  have j : ∀ x t, ((flat T.β (hon (T.sch.fresh.tagJudge T.ok T.lstF x))).sim T.β.raise t).QBound 1 :=
    fun x t => by
      refine T.β.raise_qbound ?_ _
      rw [flat_hon]
      rcases x with _ | x <;> simp only [tagJudge]
      · exact .pure ..
      split_ifs
      swap; · exact .pure ..
      refine Cost.map ?_ _
      simp only [lstF, lst, lastT]
      split
      · split_ifs
        exacts [.pure .., Cost.map (Cost.ask ..) _]
      · exact .pure ..
  refine le_trans (Pr_mono _ fun o ho e => ?_) (pr_stuck (k := 0) ht C.spread
    ((c.bind fun x => j x.1 x.2).mono_weight ?_) (c.bind fun x => j x.1 x.2) (by simp)
    (by simp [Stuck]))
  swap; · rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> simp [wPt]
  rw [run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨⟨_ | x, tb⟩, s⟩, -, ho⟩ := ho <;> rw [flat_hon] at ho <;> simp only [tagJudge] at ho
  · simp at ho; simp [ho] at e
  split_ifs at ho with k
  swap; · simp at ho; simp [ho] at e
  obtain ⟨⟨t, ht'⟩, -⟩ := T.ok_iff.1 k
  have l : ¬ 65535 ≤ x.2.2.length := not_le.2 (k.2.2.2 _
    (List.mem_replicate.2 ⟨T.W_ok.main.ne', rfl⟩))
  have kr : Injective (kref C) := fun _ _ h => encD_injective (List.cons.inj h).2
  have kp : partialInv (kref C) (T.sch.fresh.ref x.1.1) = some x.1.1.1.kid := partialInv_left kr _
  simp only [lstF, lst, lastT, ← ht', kp,
    partialInv_left T.inj.tag _, l, if_false, sim_map, liftR_raise, Functor.map_map, run_map,
    PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho', rfl⟩ := ho
  rw [run_lift_quiet (Cost.ask _), PMF.mem_support_map_iff] at ho'
  obtain ⟨o, ho'', rfl⟩ := ho'
  exact .inl ⟨_, _, _, (mem_hash ho'').1, by simpa using e⟩

/-- The rates of Proof/Math/Live in the form needed here. -/
structure Rates (f t : ℕ) : Prop where
  uncut : T.Uncut
  yields : (C.seeding N).Yields
  tries : P.blindTries = 32
  eps : T.ε = Suites.epsCoins
  cp : P.blindTries * T.cp ≤ 2 ^ 38
  key : Pr (T.model.run (hon T.sch.fresh.make)) (·.2 = none) ≤ 1 / 2 ^ 230
  blind : ∃ r, (C.suite N).BlindFails (2 ^ num(digestBits - 24)) r ∧ r ^ 32 ≤ 1 / 2 ^ f
  tag : (C.suite N).TagFails (2 ^ t)⁻¹

theorem keyFail_closed {a b : ℕ} (ha : (C.suite N).KeyRate (2 ^ 41) (a / 1000)) (ab : a + b = 1000)
    (h₀ : P.keyTries * (T.cpk + 1) ≤ 2 ^ 41) (ht : P.keyTries = 256) (he : T.ε = Suites.epsCoins)
    (hb : b ^ 256 * 2 ^ 231 ≤ 1000 ^ 256) :
    Pr (T.model.run (hon T.sch.fresh.make)) (·.2 = none) ≤ 1 / 2 ^ 230 := by
  refine (T.keyFail ha h₀).trans ?_
  have cd : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = 2 ^ num(digestBits) := Nizk.KeyCfg.card_digest
  have kt : (C.suite N).P.keyTries = 256 := ht
  have h : (C.seeding N).keyErr Suites.epsCoins 0 ≤ 1 / 2 ^ 231 := by
    have num : 2 * (768 * (2 * 768)) + (257 * 256 + 2 ^ num(digestBits - 232)) ≤ 2 ^ num(digestBits - 231) := by norm_num
    have := mul_le_mul_left (show _ ≤ ((_ : ℕ) : ℝ≥0∞) from Nat.cast_le.2 num) kap
    simp only [Seeding.keyErr, kidErr, cd, kt, div_eq_mul_inv, Suites.epsCoins,
      inv_two_pow 256 num(digestBits - 256) rfl, inv_two_pow 231 num(digestBits - 231) rfl]
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> simp only [kap] <;> ring
  rw [ht, he, one_sub_div ab]
  refine (add_le_add (pow_le_inv_two_pow hb) h).trans (le_of_eq ?_)
  simp only [one_div, inv_two_pow 231 num(digestBits - 231) rfl, inv_two_pow 230 num(digestBits - 230) rfl]; ring

variable {T}

theorem fail_num {f t} (r : T.Rates f t) (hp : 2 ^ num(fpBits) ≤ P.p) {ρ : ℝ≥0∞} (hρ : ρ ^ 32 ≤ 1 / 2 ^ f)
    {n : Count} {U V W : ℕ} (w1 : V + 64 ≤ U) (w2 : W + 9 ≤ U) (w3 : n.session ≤ U) :
    n.key * (1 / 2 ^ 230) + n.session * (ρ ^ P.blindTries + (C.seeding N).seedErr T.ε V) +
      (zeroBound W 1 1 + (W + 1 : ℕ) * stuckRate (2 ^ t)⁻¹ (wideMax P) (64 * wideMax P) (W + 1)) +
      tau U ≤ failBound f t n U := by
  have t1 : n.session * (C.seeding N).seedErr T.ε V ≤ 34 * tau U + n.session / 2 ^ 230 := by
    have cd : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = 2 ^ num(digestBits) := Nizk.KeyCfg.card_digest
    have bt : (C.suite N).P.blindTries = 32 := r.tries
    rw [seedErr, cd, bt, r.eps, mul_add, ← mul_div_assoc, ← Nat.cast_mul, div_eq_mul_inv _ (2 ^ 230)]
    refine add_le_add (le_tau (c := 34) ?_) (mul_le_mul_right ?_ _)
    · have := Nat.mul_le_mul w3 w1
      nlinarith
    · rw [Suites.epsCoins, inv_two_pow 256 num(digestBits - 256) rfl, inv_two_pow 230 num(digestBits - 230) rfl, ← mul_assoc]
      rw [← mul_assoc]
      exact mul_le_mul_left (show _ ≤ (2 : ℝ≥0∞) ^ num(digestBits - 230) by norm_num) _
  have t2 : zeroBound W 1 1 ≤ 6 * tau U := by
    rw [zeroBound, tau, mul_div_assoc]; gcongr
  have t3 : (W + 1 : ℕ) * stuckRate (2 ^ t)⁻¹ (wideMax P) (64 * wideMax P) (W + 1) ≤
      U / 2 ^ t + tau U := by
    have hw := wideMax_le hp
    have u : ((W + 1 : ℕ) : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega : W + 1 ≤ U)
    rw [stuckRate, add_assoc, mul_add, div_eq_mul_inv, tau, div_eq_mul_inv]
    refine add_le_add (by gcongr) ?_
    calc _ ≤ (U : ℝ≥0∞) * (3 * wideMax P + U * (64 * wideMax P)) := by gcongr
      _ = U * (3 * wideMax P) + U ^ 2 * (64 * wideMax P) := by ring
      _ ≤ U ^ 2 * (3 * wideMax P) + U ^ 2 * (64 * wideMax P) := by gcongr; exact nat_le_sq U
      _ = U ^ 2 * (67 * wideMax P) := by ring
      _ ≤ _ := by gcongr
  rw [r.tries, mul_add, failBound, tau_shift U 6 (by norm_num), ENNReal.add_div]
  grw [t1, t2, t3, hρ]
  simp only [mul_one_div]
  calc _ = n.session / 2 ^ f + U / 2 ^ t + 42 * tau U + (n.key / 2 ^ 230 + n.session / 2 ^ 230) := by
        ring
    _ ≤ _ := by gcongr; norm_num

theorem zeroF (hp : 2 ^ num(fpBits) ≤ P.p) : T.sch.fresh.ZeroCore T.model T.lstF zeroBound :=
  zero_fresh (T.zeroCore hp)

omit T in
theorem fail_work {n : Count} {U cF m W W' : ℕ} (hU : n.work ≤ U) (hF : cF ≤ 32) (hm : m ≤ 32)
    (hW : W = n.hash + allWork (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3 n.key n.upkeep
      n.eval n.value n.check n.session n.close)
    (hW' : W' = n.hash + (allWork (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3 n.key n.upkeep
      n.eval n.value n.check n.session n.close + (3 * n.value + 3 * m * n.session))) :
    W + 2 ^ 38 * n.session + 64 ≤ U ∧ W' + 9 ≤ U ∧ n.session ≤ U := by
  have n1 := Nat.mul_le_mul_right n.session hm
  have n2 := Nat.mul_le_mul_right n.session hF
  have n3 := Nat.mul_le_mul_right n.close hF
  rw [Count.work] at hU
  simp only [allWork, add_mul, mul_assoc] at hW hW'
  omega

theorem failing_fresh {b f t} (c : T.ClientCores b) (r : T.Rates f t) (hp : 2 ^ num(fpBits) ≤ P.p)
    {B : T.model.Adv Srv (Srv.Ans ℕ) Unit} {n : Count} {U}
    (b : SrvBound B n.hash n.key n.upkeep n.eval n.value n.check n.session n.close)
    (hU : n.work ≤ U) (small : U ≤ 2 ^ num(digestBits / 2 + 8)) :
    T.sch.fresh.real (T.sch.fresh.failing T.ok B) true + tau U ≤ failBound f t n U := by
  obtain ⟨cF, hF, hC⟩ := c.costs
  obtain ⟨ρ, hρ, hρ'⟩ := r.blind
  obtain ⟨W, hW⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3⟩ := fail_work (m := T.sch.fresh.nOut) hU hF (c.main.2.trans (by norm_num)) hW hW'
  have w : W + 2 ^ 38 * n.session + P.blindTries * T.cp ≤ 2 ^ num(digestBits - 24) :=
    (Nat.add_le_add (le_self_add.trans (w1.trans small)) r.cp).trans
      (show 2 ^ num(digestBits / 2 + 8) + 2 ^ 38 ≤ 2 ^ num(digestBits - 24) by decide +kernel)
  have l : ∀ H, T.Ok H → T.sch.fresh.DefLaws T.ok (· != 0) T.lstF H :=
    fun H o => T.defLaws c.lens r.uncut r.yields (by rw [r.tries]; simp) o
  have m := failing_le hC.fresh b T.pointwise (fresh_fresh _) T.admits l r.key
    (T.tiredCore hρ hC.blind) (zeroF hp) (T.tagCore r.tag) hW hW'
  beta_reduce at m
  rw [if_pos w] at m
  exact (add_le_add m le_rfl).trans (fail_num r hp hρ' w1 w2 w3)

theorem failing_closed {b f t} (c : T.ClientCores b) (r : T.Rates f t) (hK : T.KdfApart)
    (hp : 2 ^ num(fpBits) ≤ P.p) {A : Rom.Adv Srv (Srv.Ans ℕ) Unit} {n U} (a : AtServers A n)
    (hU : n.work ≤ U) : (scheme T.W (attempts T.W) T.Good T.β).real
      ((scheme T.W (attempts T.W) T.Good T.β).failing T.ok A) true ≤ failBound f t n U := by
  classical
  let : ∀ q, Fintype (TR C N q) := fun q => by cases q <;> infer_instance
  have : ∀ q, Nonempty (TR C N q) := fun q => by cases q <;> infer_instance
  refine le_of_small (PMF.coe_le_one ..) (le_add_right le_add_self) fun small => ?_
  have b := bound_typed T.β.lower a.bound
  have e : (scheme T.W (attempts T.W) T.Good T.β).failing T.ok A =
      downA T.β.lower (T.sch.failing T.ok (typedAdv T.β.lower A)) := by
    rw [failing, failing, downA_map, downA_wrap, typedAdv, downA_upA fun _ => rfl]
    congr 2
  rw [e, scheme, real_down]
  have kd := (T.kdfCore (attempts T.W) hK (T.sch.failing T.ok (typedAdv T.β.lower A)) n.hash n.key
    ((Hashes.wrap (w := fun _ => 0) (m := 0) (fun q _ => (Hashes.call q).map _) b.hash
      (Calls.zero _) _).map _) ((Calls.wrap (fun q _ => (Calls.call _ q).map _) b.key _).map _)
    (· = true)).1
  rw [pr_true_eq, pr_true_eq] at kd
  exact kd.trans ((add_le_add le_rfl (kdf_tau (T := U) (by rw [Count.work] at hU; omega))).trans
    (failing_fresh c r hp b hU small))

theorem defined [Nonempty (Fin (C.suite N).P.m)] {setup k f t Leak} {φ : ℕ → Leak}
    (s : (T.data setup).Secure φ (((T.data setup).spec.mapLeak φ).play (T.data setup).good Rom) k)
    (c : T.ClientCores k.b) (r : T.Rates f t) (hK : T.KdfApart) (hp : 2 ^ num(fpBits) ≤ P.p) :
    (T.data setup).Defined φ (((T.data setup).spec.mapLeak φ).play (T.data setup).good Rom) k f t :=
  Defined.of s (T.refusing φ) fun A n U a w => by
    refine le_trans (le_of_eq ?_) (failing_closed c r hK hp (a.seeing (Srv.relabel φ)) w)
    rw [real_mapLeak, failing, failing, seeing_map, seeing_wrap_of (Srv.relabel φ) (Srv.relabel φ)]
    · rfl
    intro q s
    simp only [Scheme.watch, seeing_map, seeing_call, Functor.map_map]
    cases q <;> rfl

end Setting
end Sylvanite.Final
