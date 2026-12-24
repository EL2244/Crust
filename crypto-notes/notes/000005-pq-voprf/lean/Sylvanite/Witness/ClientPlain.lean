import Sylvanite.Witness.ClientPlainTail
import Sylvanite.Witness.ClientLive
/-! Request privacy is lost when clients do not check the key proof, by an attack that fits the parameters of the plain suite. -/
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind
open Function (partialInv)

theorem eval_lookExp {Q K Leak : Type} {R : Q → Type} (S : Scheme Q R Leak) (H) (mk : Comp Q R (Option (K × Final.Bytes)))
    (t xs judge) : (S.lookExp mk t xs judge).eval H = (mk.eval H).bind fun o => o.elim (PMF.pure false) fun p =>
      ((S.validate p.2 none).eval H).bind fun v => v.2.elim (PMF.pure false) fun ck =>
        ((S.blind ck t xs).eval H).bind fun r => r.2.elim (PMF.pure false) fun a => (judge p.1 a.1).eval H := by
  simp only [lookExp, loaded, eval_bind, PMF.bind_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · simp
  simp only [eval_map, PMF.bind_map, Option.elim_some]
  congr 1; funext ⟨l, v⟩
  rcases v with _ | ck
  · rfl
  simp only [Function.comp, Option.map_some, eval_bind, Option.elim_some]
  congr 1; funext ⟨l, r⟩
  rcases r with _ | ⟨_, _⟩ <;> rfl

section typed
variable {S : Suite} {Z : Seeding S} {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk} {ε δ : ℝ≥0∞} (a b : ℕ)
  (t : S.H.Tag) (i : Fin S.P.nMain)

open Classical in
/-- The ciphertext shows the point of `x`. -/
noncomputable def showsAt (x : S.H.Input) (ck : S.ClientKey) (ct : S.P.Ct) : S.M Bool :=
  (fun p => decide (Shows a b (S.P.main i) ck.K ct p)) <$> point ck.kid t x

variable (Z) in
/-- Blind, then `k` on the ciphertext; `d` if Blind fails. -/
noncomputable def thenCt (d : Bool) (xs : S.Inputs) (k : S.P.Ct → S.M Bool) (ck : S.ClientKey) : Z.M Bool :=
  coin (PMF.uniformOfFintype Z.Sd) >>= Z.blindN ck t xs >>= fun o => Z.lift (o.2.elim (pure d) fun r => k r.1.ct)

open Classical in
noncomputable def idealShows (xs : S.Inputs) (ck : S.ClientKey) : S.M Bool := do
  let some h := S.H.toH (← hash (.ht ck.kid t)) | pure true
  let x ← forFin fun i => S.H.toX <$> hash (.h1 ck.kid t (xs i))
  if ∃ i, x i = 0 then pure true else
  (fun o => decide (¬ ∃ r, o.2 = some r ∧ ¬ Shows a b (S.P.main i) ck.K r.1.ct (x i))) <$>
    liftCl (retryN (S.blindAttempt ck t xs h x) S.P.blindTries)

variable {a b t i}

theorem pr_idealShows (hδ : Typically S a b δ) (xs ck) (L : S.Logs) :
    Pr ((idealShows a b t i xs ck).run S.rom L) (·.1 = false) ≤ S.P.blindTries * δ := by
  classical
  simp only [idealShows, run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun u _ => ?_
  split
  swap; · exact (pr_eq_zero (by simp)).le.trans zero_le
  rename_i h _
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun x _ => ?_
  split_ifs with h0
  · exact (pr_eq_zero (by simp)).le.trans zero_le
  rw [run_map, Client.run_liftCl, Pr_map, Pr_map]
  simp only [decide_eq_false_iff_not, not_not]
  refine pr_retryN_le S.cl.ro (E := fun r : S.Request × S.ClientState => ¬ Shows a b (S.P.main i) ck.K r.1.ct (x.1 i))
    (fun s => ?_) _ _
  simp only [Suite.blindAttempt, coin_bind, run_sample, pr_bind_ex]
  refine ex_le_of_le _ fun sel _ => ?_
  refine le_trans (ex_mono _ (g := fun o => if ∃ c, o = some c ∧ ¬ Typical a b c then 1 else 0) fun o ho => ?_)
    ((ex_ite_eq_pr _ _).trans_le (hδ ..))
  split_ifs with e
  · exact Pr_le_one _ _
  refine (pr_eq_zero ?_).le
  rintro p hp ⟨r, hr, hn⟩
  rcases o with _ | c
  · simp at hp; simp [hp] at hr
  simp only [run_bind, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨_ | π, L'⟩, -, hp⟩ := hp
  · simp at hp; simp [hp] at hr
  dsimp only at hp
  split_ifs at hp <;> simp at hp <;> simp [hp] at hr
  subst hr
  refine hn ⟨c, not_not.1 fun n => e ⟨c, rfl, n⟩, rfl, (Suite.mem_encCoins ho).2.1 _, ?_⟩
  rw [Suite.slots_β ho]
  simp [muOf, slotX, mult, div_mul_cancel₀ _ (not_exists.1 h0 i)]

theorem quiet_idealShows (xs ck) : (idealShows a b t i xs ck).Cost wKid 0 := by
  refine .bind0 (Cost.ask _) fun r => ?_
  split
  swap; · exact .pure _ _
  refine .bind0 ((cost_forFin (m := 0) fun _ => (Cost.ask (w := wKid) _).map _).mono (by simp)) fun x => ?_
  split_ifs
  · exact .pure _ _
  exact Cost.map (Cost.subst (fun q => Cost.ask (w := wKid) (.inr (.inl q))) (Cost.zero _)) _

/-- A request shows its own point, except with small probability. -/
theorem shows_fails (hZ : Z.Faithful Dcl Dpk ε) (hδ : Typically S a b δ) {X} {c : Z.M (Option X)} {T}
    (hq : c.QBound T) (ck : X → S.ClientKey) (xs) :
    fails (c >>= fun o => o.elim (pure true) fun x => thenCt Z t true xs (showsAt a b t i (xs i) (ck x)) (ck x))
      ≤ S.P.blindTries * δ + Z.seedErr ε T := by
  classical
  let K := fun (k : S.ClientKey) (o : ℕ × Option (S.Request × S.ClientState)) =>
    Z.lift (o.2.elim (pure true) fun r => showsAt a b t i (xs i) k r.1.ct)
  have h1 : fails (c >>= fun o => o.elim (pure true) fun x => Z.lift (S.blindN (ck x) t xs) >>= K (ck x))
      ≤ S.P.blindTries * δ := by
    refine (fails_mono (c' := c >>= fun o => o.elim (pure true) fun x => Z.lift (idealShows a b t i xs (ck x)))
      fun H => le_of_eq ?_).trans ?_
    · simp only [failsAt, eval_bind]
      congr 2; funext o
      rcases o with _ | x
      · rfl
      have hf : (forFin fun j => S.H.toX <$> hash (.h1 (ck x).kid t (xs j))).eval (induced H) =
          PMF.pure fun j => S.H.toX (induced H (.inl (.h1 (ck x).kid t (xs j)))) :=
        eval_forFin fun j => by simp [PMF.pure_map]
      simp only [Option.elim_some, eval_bind, Witness.eval_lift, Suite.blindN, idealShows, eval_hash, PMF.pure_bind, K]
      cases S.H.toH (induced H (.inl (.ht (ck x).kid t))) with
      | none => simp
      | some h =>
      simp only [eval_bind, hf, PMF.pure_bind]
      split_ifs
      · simp
      rw [eval_map]
      refine congrArg _ (funext ?_)
      rintro ⟨n, _ | r⟩
      · simp
      · obtain ⟨r, st⟩ := r
        simp [showsAt, eval_point, PMF.pure_map]
    · rw [fails_eq, run_bind, pr_bind_ex]
      refine ex_le_of_le _ ?_
      rintro ⟨_ | x, s⟩ -
      · exact (pr_eq_zero (by simp)).le.trans zero_le
      simp only [Option.elim_some]
      rw [run_lift_quiet (quiet_idealShows ..), Pr_map]
      exact pr_idealShows hδ ..
  refine le_trans ?_ (add_le_add h1 le_rfl)
  rw [fails_eq, fails_eq, run_bind, run_bind, pr_bind_ex, pr_bind_ex]
  refine ex_le_add _ fun o ho => ?_
  have hw := (Small.run hq (n := 0) ⟨le_rfl, le_rfl, le_rfl⟩ o ho).2.2
  obtain ⟨_ | x, s⟩ := o
  · exact le_self_add
  have := (blindN_CC hZ T 0 (ck x) t xs Bool (K (ck x)) (fun _ => cost_lift_seed _) s
    (hw.trans_eq (zero_add T)) (· = false)).1
  simp only [Pr_map, add_zero] at this
  exact this

variable {T : ∀ q, Z.R q} {W : S.Codec} {mat : S.P.PubMat}

theorem eval_checkNothing {sk} (k : KeyFacts (induced T) sk) :
    (checkNothing ⟨sk.pk.seed, mat⟩ sk.π).eval (induced T) =
      PMF.pure (some ⟨induced T (.inl (.kid ⟨sk.pk.seed, mat⟩ sk.π)), ⟨mat, sk.A⟩⟩) := by
  simp [checkNothing, k.hA]

theorem mem_swapped (hk : ∀ sk, some sk ∈ ((fullKey Z).eval T).support → KeyFacts (induced T) sk) {ck pk}
    (h : some (ck, pk) ∈ ((asClient Z W checkNothing (swapped Z mat)).eval T).support) :
    ck.K.toPubMat = mat ∧ ∃ sk, KeyFacts (induced T) sk ∧ pk = W.pk (⟨sk.pk.seed, mat⟩, sk.π) ∧
      (checkNothing ⟨sk.pk.seed, mat⟩ sk.π).eval (induced T) = PMF.pure (some ck) := by
  simp only [asClient, swapped, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨_, ⟨_ | sk, hs, rfl⟩, h⟩ := h
  · simp at h
  have e := eval_checkNothing (mat := mat) (hk _ hs)
  simp only [Option.map_some, eval_map, Witness.eval_lift, e, PMF.pure_map, PMF.mem_support_pure_iff,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, _, hk _ hs, rfl, e⟩

theorem swapped_some (hk : ∀ sk, some sk ∈ ((fullKey Z).eval T).support → KeyFacts (induced T) sk) (xs) :
    failsAt T (asClient Z W checkNothing (swapped Z mat) >>= fun o => pure o.isSome) ≤
      failsAt T (keyed fun sk => Z.blindOnly sk t xs) := by
  simp only [failsAt, asClient, swapped, keyed, eval_map, eval_bind, PMF.bind_map, PMF.bind_bind, pr_bind_ex]
  refine ex_mono _ ?_
  rintro (_ | sk) hs
  · simp [ex_pure]
  refine le_trans (le_of_eq ?_) zero_le
  simp [Witness.eval_lift, eval_checkNothing (hk _ hs), PMF.pure_map, ex_pure]

theorem thenCt_le (xs k c) : failsAt T (thenCt Z t false xs k c) ≤
    failsAt T (returns id c t xs) + failsAt T (thenCt Z t true xs k c) := by
  classical
  simp only [failsAt, thenCt, returns, Seeding.blind, eval_bind, eval_map, eval_coin, pr_bind_ex, Pr_map, ← ex_add,
    ex_bind, id]
  refine ex_mono _ fun r _ => ?_
  rw [pr_eq_ex, ← ex_add]
  refine ex_mono _ ?_
  rintro ⟨n, _ | o⟩ -
  · exact le_add_right (by simp)
  · exact le_add_self

theorem thenCt_not {c : S.ClientKey} (hu : ∀ ct x x', Shows a b (S.P.main i) c.K ct x →
    Shows a b (S.P.main i) c.K ct x' → x = x') {x₀ : S.Inputs} {x} (hne : x₀ i ≠ x) :
    failsAt T ((!·) <$> thenCt Z t false x₀ (showsAt a b t i x c) c) ≤
      failsAt T (noClash valX (pure (some (.inl (.inl (.h1 c.kid t (x₀ i))), .inl (.inl (.h1 c.kid t x)))))) +
      failsAt T (thenCt Z t true x₀ (showsAt a b t i (x₀ i) c) c) := by
  refine le_trans ?_ (add_le_add (apart_le hne) le_rfl)
  by_cases hp : S.H.toX (induced T (.inl (.h1 c.kid t (x₀ i)))) = S.H.toX (induced T (.inl (.h1 c.kid t x)))
  · exact le_add_right ((Pr_le_one ..).trans (failsAt_false (by simp [Witness.eval_lift, eval_apart, hp])).ge)
  refine le_add_left ?_
  simp only [failsAt, thenCt, eval_bind, eval_map, PMF.map_bind, pr_bind_ex, Pr_map]
  refine ex_mono _ ?_
  rintro ⟨n, _ | o⟩ -
  · simp [Witness.eval_lift]
  simp only [Option.elim_some, Witness.eval_lift, showsAt, eval_map, eval_point, PMF.pure_map, Pr_pure]
  split_ifs with u v
  · rfl
  · exact absurd (hu _ _ _ (by simpa using v) (by simpa using u)) hp
  all_goals exact zero_le
end typed

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}
  (F : Facts W Good) {β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R}

variable (W) in
/-- Runs `k` on the ciphertext of a request. -/
noncomputable def onCt (k : P.Ct → (C.suite N).M Bool) (req : Final.Bytes) : (C.seeding N).M Bool :=
  (C.seeding N).lift ((partialInv W.req req).elim (pure false) fun r => k r.ct)

include F

theorem swapped_ok {mat T ck pk}
    (h : some (ck, pk) ∈ ((asClient (C.seeding N) W checkNothing (swapped _ mat)).eval T).support) :
    ck.K.toPubMat = mat ∧ ∃ key, pk = W.pk key ∧ Final.cut pk = pk ∧
      (checkNothing (S := C.suite N) key.1 key.2).eval (induced T) = PMF.pure (some ck) :=
  have ⟨a, _, k, b, c⟩ := mem_swapped (fun _ => facts_fullKey F) h
  have ⟨_, hm⟩ := k.proof
  ⟨a, _, b, b ▸ F.short _ _ _ _ _ _ _ hm, c⟩

theorem look_eval {mat fin} (t xs) (k : (C.suite N).ClientKey → P.Ct → (C.suite N).M Bool) (O) :
    let mk := asClient (C.seeding N) W checkNothing (swapped _ mat)
    ((scheme W (changed W (checkNothing (S := C.suite N)) fin id) Good β).lookExp (mk.subst β.read) (W.tag t)
      (W.inputs xs) fun ck req => (onCt W (k ck) req).subst β.read).eval O =
    (mk >>= fun o => o.elim (pure false) fun p => thenCt _ t false xs (k p.1) p.1).eval (β.typedFn O) := by
  intro mk
  have rd : ∀ {α} (c : (C.seeding N).M α), (c.subst β.read).eval O = c.eval (β.typedFn O) :=
    fun c => eval_subst_of _ _ _ (β.eval_read O) c
  rw [eval_lookExp, rd, eval_bind]
  refine bind_congr_support _ ?_
  rintro (_ | ⟨ck, pk⟩) hk
  · rfl
  obtain ⟨-, key, rfl, hc, e⟩ := swapped_ok F hk
  have h1 : ((scheme W (changed W (checkNothing (S := C.suite N)) fin id) Good β).validate (W.pk key) none).eval O =
      PMF.pure (0, some ck) := by
    change ((expect none <$> liftR ((changed W _ fin id).validate (W.pk key))).subst β.lower).eval O = _
    simp only [subst_map, eval_map, eval_up, changed, hc, Function.partialInv_left F.pk, Witness.eval_lift]
    erw [e, PMF.pure_map, PMF.pure_map]; rfl
  have h2 : ((scheme W (changed W (checkNothing (S := C.suite N)) fin id) Good β).blind ck (W.tag t)
      (W.inputs xs)).eval O = ((coin (PMF.uniformOfFintype Digest) >>= (C.seeding N).blindN ck t xs).eval
        (β.typedFn O)).map fun r => (r.1, r.2.map fun o => (W.req o.1, some o.2)) := by
    change ((Comp.coin (PMF.uniformOfFintype Digest) >>= fun rnd =>
      Prod.map id (Option.map (Prod.map id some)) <$>
        liftR ((C.seeding N).wBlind W ck (W.tag t) (W.inputs xs) rnd)).subst β.lower).eval O = _
    simp only [subst_bind, subst_coin, eval_bind, eval_coin, subst_map, eval_map, eval_up, wBlind,
      Function.partialInv_left F.ok.tag, Function.partialInv_left (inputs_inj F), PMF.map_comp]
    erw [PMF.map_bind]
    congr 1; funext r; congr 1; funext ⟨n, o⟩; cases o <;> rfl
  erw [Option.elim_some, h1, PMF.pure_bind, Option.elim_some, h2, PMF.bind_map, Option.elim_some]
  refine Eq.trans ?_ (eval_bind _ (coin (PMF.uniformOfFintype Digest) >>= (C.seeding N).blindN ck t xs) _).symm
  congr 1; funext ⟨n, o⟩
  rcases o with _ | ⟨req, st⟩
  · rfl
  · exact (rd _).trans (by rw [onCt, Function.partialInv_left F.req]; rfl)

/-- **Request privacy is lost** under a key with one scaled row. -/
theorem plain_unchecked (hs : Small W β) {e α δ' δ ε : ℝ≥0∞} (hA : Alive (C.seeding N) W e α δ') {Dcl Dpk}
    (hZ : (C.seeding N).Faithful Dcl Dpk ε) {a b : ℕ} (hδ : Typically (C.suite N) a b δ) (i : Fin P.nMain)
    {Δ E : ℤ} (hE : E = a + (∑ k, |Neg.coeff P.t k|) * P.compErr P.dv) (h1 : 2 * E < Δ)
    (h2 : Δ * (2 * b) + 2 * E < P.q) (t : (C.suite N).H.Tag) {x₀ x₁ : (C.suite N).Inputs} (hx : SameLengths (W.inputs x₀) (W.inputs x₁))
    (hne : x₀ i ≠ x₁ i) :
    ∃ A, Few A ∧ 1 ≤
      (scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β).privAdv (M := Final.rom _ _) A
        + (3 * e + 2 * ((C.suite N).P.blindTries * δ + (C.seeding N).seedErr ε (2 ^ 44))) := by
  classical
  let mk := asClient _ W checkNothing (swapped (C.seeding N) (badKey P (P.slotPos (P.main i)).1.2 fun _ => Δ))
  have hq' : mk.QBound (2 ^ 43 + 3 * 2) := qb_asClient (hs.full.map _) qb_checkNothing
  have hq : mk.QBound (2 ^ 44) := hq'.mono (by norm_num)
  let k := showsAt (S := C.suite N) a b t i
  refine ⟨atkLook (mk.subst β.read) (W.tag t) (W.inputs x₀) (W.inputs x₁)
    fun ck req => (onCt W (k (x₁ i) ck) req).subst β.read, ?_, ?_⟩
  · refine ⟨(hashes_look (qb_read β hs.card hq') fun _ r => qb_read β hs.card (BW.qb_lift (n := 1) ?_)).mono
      (by norm_num), calls_look ..⟩
    cases partialInv W.req r
    · exact .pure _ _
    · exact Cost.map (Cost.map (Cost.ask _) _) _
  rw [privAdv, leftRight_look _ _ hx, leftRight_look _ _ hx]
  let G := fun xs => (scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β).lookExp
    (mk.subst β.read) (W.tag t) (W.inputs xs) fun ck req => (onCt W (k (x₁ i) ck) req).subst β.read
  have hG : ∀ xs O, (G xs).eval O = (mk >>= fun o => o.elim (pure false) fun p =>
    thenCt _ t false xs (k (x₁ i) p.1) p.1).eval (β.typedFn O) := fun xs O => look_eval F t xs (k (x₁ i)) O
  change 1 ≤ adv ((Final.rom _ _).run (Model.hon (G x₀))) ((Final.rom _ _).run (Model.hon (G x₁))) + _
  let g := fun (f : (C.suite N).ClientKey → (C.seeding N).M Bool) (o : Option ((C.suite N).ClientKey × Final.Bytes)) =>
    o.elim (pure true) fun p => f p.1
  have g1 := le_sum (β := β) (c := G x₁) (l := [fun o => pure o.isSome, g fun c => returns id c t x₁,
      g fun c => thenCt _ t true x₁ (k (x₁ i) c) c].map (mk >>= ·)) fun O => by
    rw [hG, List.map_map]
    refine failsAt_bind ?_
    rintro (_ | ⟨c, pk⟩) -
    · exact le_self_add
    exact le_add_left ((thenCt_le ..).trans_eq (congrArg _ (add_zero _).symm))
  have g0 := le_sum (β := β) (c := (!·) <$> G x₀)
      (l := [g fun c => noClash valX (pure (some (.inl (.inl (.h1 c.kid t (x₀ i))), .inl (.inl (.h1 c.kid t (x₁ i)))))),
      g fun c => thenCt _ t true x₀ (k (x₀ i) c) c].map (mk >>= ·)) fun O => by
    rw [eval_map, hG, ← eval_map, _root_.map_bind, List.map_map]
    refine failsAt_bind ?_
    rintro (_ | ⟨c, pk⟩) hk
    · exact (pr_eq_zero (by simp)).le.trans zero_le
    have hm := (swapped_ok F hk).1
    refine (thenCt_not (fun ct x x' u v => ?_) hne).trans_eq (congrArg _ (add_zero _).symm)
    obtain ⟨κ, m, A⟩ := c
    obtain rfl : m = _ := hm
    exact Shows.unique (S := C.suite N) hE h1 h2 u v
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at g0 g1
  have b1 := shows_fails (t := t) (i := i) hZ hδ hq Prod.fst x₁
  have b0 := shows_fails (t := t) (i := i) hZ hδ hq Prod.fst x₀
  have b2 : fails (mk >>= fun o => pure o.isSome) ≤ e :=
    (fails_mono fun _ => swapped_some (fun _ => facts_fullKey F) x₀).trans (hA.honest t x₀)
  have b3 := hA.blind mk Prod.fst t x₁ hq
  have b4 := hA.clashX (mk >>= fun o => o.elim (pure none) fun p => pure (some
      (.inl (.inl (.h1 p.1.kid t (x₀ i))), .inl (.inl (.h1 p.1.kid t (x₁ i))))))
    (hq.bind (m := 0) fun o => by cases o <;> exact .pure _ _)
  rw [← noClash_elim] at b4
  replace g1 := g1.trans (add_le_add b2 (add_le_add b3 b1))
  replace g0 := g0.trans (add_le_add b4 b0)
  rw [rom_hon, out, run_map, PMF.map_comp, Pr_map] at g0
  rw [adv_comm]
  refine (Pr_add_not _ (· = true)).ge.trans ((add_le_add ((pr_true_eq _).trans_le (le_add_adv _ _))
    ((Pr_mono _ fun _ _ h => by simpa using h).trans g1)).trans ((add_le_add (add_le_add
      (le_trans (le_of_eq ?_) g0) le_rfl) le_rfl).trans_eq (by ring)))
  rw [← pr_true_eq, rom_hon, out, Pr_map]
  congr 1; funext o; simp

set_option exponentiation.threshold 500 in
/-- With numbers: a server with `Few` calls has advantage at least `7 / 10`. -/
theorem plain_lost (hs : Small W β) {e α δ' : ℝ≥0∞} (hA : Alive (C.seeding N) W e α δ') (he : e ≤ 1 / 100)
    {Dcl Dpk} (hZ : (C.seeding N).Faithful Dcl Dpk Suites.epsCoins) (hb : P.blindTries = 32) (hp : 2 ^ num(fpBits) ≤ P.p)
    {a b : ℕ} (hδ : Typically (C.suite N) a b (1 / 256)) (i : Fin P.nMain)
    {Δ E : ℤ} (hE : E = a + (∑ k, |Neg.coeff P.t k|) * P.compErr P.dv) (h1 : 2 * E < Δ)
    (h2 : Δ * (2 * b) + 2 * E < P.q) (t : (C.suite N).H.Tag) {x₀ x₁ : (C.suite N).Inputs}
    (hx : SameLengths (W.inputs x₀) (W.inputs x₁)) (hne : x₀ i ≠ x₁ i) :
    ∃ A, Few A ∧ 7 / 10 ≤
      (scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β).privAdv
        (M := Final.rom _ _) A := by
  obtain ⟨A, hq, h⟩ := plain_unchecked F hs hA hZ hδ i hE h1 h2 t hx hne
  refine ⟨A, hq, ?_⟩
  have s := blind_closed (C.seeding N) Nizk.KeyCfg.card_digest hb hp (εt := 0) (n := 0) (q := 0) (T := 2 ^ 44)
    (Nat.zero_le _) (Nat.zero_le _)
  rw [Nat.cast_zero, zero_mul, zero_add, mul_zero, zero_add] at s
  rw [show (C.suite N).P.blindTries = 32 from hb] at h
  have s' : (C.seeding N).seedErr Suites.epsCoins (2 ^ 44) ≤ 1 / 100 := s.trans (by
    refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num)
  have n : (7 / 10 : ℝ≥0∞) + (3 * (1 / 100) + 2 * ((32 : ℕ) * (1 / 256) + 1 / 100)) ≤ 1 := by
    refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
    repeat first
      | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      | simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  exact (ENNReal.add_le_add_iff_right (by finiteness)).1 (n.trans (h.trans (by gcongr)))

end Sylvanite.Witness
