import Sylvanite.Spec.Leak.Defined
import Sylvanite.Proof.Math.Final.DefinedOne
import Sylvanite.Proof.Math.Final.DefinedRom
import Sylvanite.Proof.Math.Leak.Secure
import Sylvanite.Proof.Math.Leak.ExtraMain
/-! Liveness in the server games for the parties with the leakage of the code. -/
open ENNReal Function
namespace Sylvanite.Final
open Model Privacy Suite Seeding Bridge Scheme
open _root_.Sylvanite.Comp hiding pure

section generic
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {α : Type}
  {S : Scheme Q R Leak} {tired : Leak → Bool}

/-- One run of Blind from many. -/
theorem Scheme.TiredCore.one {ε} (h : S.TiredCore tired M ε) (B : M.Prog (Option S.Blinding)) (q)
    (hB : B.Cost (Sum.elim M.cost fun _ => 1) q) :
    Pr (M.run (B >>= fun c => hon (S.rested tired c))) (· = false) ≤ ε q 1 := by
  let k : Option S.Blinding → M.Adv S.Blinding (fun _ => Leak × Option (Bytes × S.St)) Unit :=
    fun c => c.elim (pure ()) fun c => (fun _ => ()) <$> call c
  have := h (alone B >>= k) q 1
    ((Hashes.alone hB).bind (m := 0) fun c => by
      cases c
      exacts [Hashes.pure .., (Hashes.call _).map _])
    (Cost.bind' (m := 1) (Calls.alone _ _) (fun c => by
      cases c
      exacts [Calls.pure .., (Calls.call (fun _ => 1) _).map _]) le_rfl)
  refine le_of_eq_of_le ?_ this
  have e : (fun o => !o.2) <$> serve (S.blinder tired) (alone B >>= k) false =
      B >>= fun c => hon (S.rested tired c) := by
    simp only [serve_bind, serve_alone, bind_map_left, _root_.map_bind]
    congr 1; funext c
    cases c
    · rfl
    · simp [k, blinder, rested]
  rw [← e, run_map', Pr_map]; simp

theorem Scheme.Refusing.addLeak {ok H} {E : View → Comp Q R (Leak → Leak')} (h : S.Refusing ok H) :
    (S.addLeak E).Refusing ok H where
  lens := h.lens
  blind ck t xs n o m := by
    obtain ⟨o, m', rfl⟩ := may_map m
    obtain ⟨r, m1, m2⟩ := may_bind m'
    obtain ⟨_, -, rfl⟩ := may_map m2
    simp [h.blind ck t xs n r m1]

theorem failing_told (ok) (E : View → Comp Q R (Leak → Leak')) (A : M.Adv Srv (Srv.Ans Leak') α) :
    Tell.srv.told E ((S.addLeak E).failing ok A) = S.failing ok (Tell.srv.told E A) := by
  simp only [Teller.told, failing, wrap_map, Functor.map_map]
  generalize Tell.srv.init = s
  generalize ({} : Alive) = a
  induction A generalizing s a with
  | pure x => rfl
  | sample p k ih => exact congrArg (Comp.sample _) (funext fun _ => ih _ _ _)
  | query q k ih =>
    rcases q with q | q
    · exact congrArg (Comp.query _) (funext fun _ => ih _ _ _)
    have e : Comp.query (.inr q) k = call (M := M) (RG := Srv.Ans Leak') q >>= k := rfl
    rw [e]
    simp only [wrap_bind, wrap_call, Scheme.watch, wrap_map, wrap_alone, wrap_pure, bind_assoc, bind_map_left,
      _root_.map_bind, pure_bind, Functor.map_map]
    congr 1; funext r; congr 1; funext fs
    refine (ih _ _ _).trans ?_
    cases q <;> rfl
end generic

section
variable {Leak : Type} {M : Model Bytes (RB Bytes Block)} {S : Scheme Bytes (RB Bytes Block) Leak}
  {good ok seen g} {F P : Count → ℕ → ℝ≥0∞}

theorem DefinedIn.of (hM : M.Pointwise fun _ => True) (h : ∀ H, S.Refusing ok H)
    (r : ∀ (A : M.Adv Srv _ Unit) n T, AtServers A n → (seen n).work ≤ T →
      S.real (S.failing ok A) true ≤ F n T)
    (p : ∀ A n T, Within A Pop1.calls (fun _ => []) n → (seen n).work + g * n.session ≤ T →
      gap ((S.play good M).servers (Prod.fst <$> wrap (trans false) A ()))
        ((S.play good M).servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * P (seen n) T) :
    DefinedIn (S.play good M) S ok (fun A s a _ => Within A s (fun _ => []) a) seen g
      (fun a _ T => F a T) fun a _ T => P a T where
  real A n _ T := r A n T
  counts _ _ _ := within_failing
  ideal A n _ T I ε a w x := (tsub_le_iff_left.1 (le_sup_right.trans (x _ (within_failing a)))).trans
    (add_le_add (r A n T a w) le_rfl)
  popriv1 A n _ T a w := by
    have c := fun b => (each_close hM (fun H _ => h H) b A).mono
      (show _ ≤ F n T by
        rw [failing_map, ← failing_map fun _ => ()]
        exact r _ n T ((within_each a b).map _) (by omega))
    have p := p _ n T (a.seeing Scheme.apart) w
    have a0 := c false (· = true)
    have a1 := c true (· = true)
    simp only [pr_true_eq] at a0 a1
    have p0 := tsub_le_iff_left.1 (le_sup_left.trans p)
    have p1 := tsub_le_iff_left.1 (le_sup_right.trans p)
    refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
    · exact a0.1.trans ((add_le_add (p0.trans (add_le_add a1.2 le_rfl)) le_rfl).trans_eq (by
        simp only [play]; ring))
    · exact a1.1.trans ((add_le_add (p1.trans (add_le_add a0.2 le_rfl)) le_rfl).trans_eq (by
        simp only [play]; ring))

theorem failing_addLeak {Leak' c} {E : View → Comp Bytes (RB Bytes Block) (Leak → Leak')}
    (hM : M.Pointwise fun _ => True) (hE : Completes E c)
    (A : M.Adv Srv _ Unit) {n ε} (a : AtServers A n)
    (r : AtServers (Tell.srv.told E A) (n.told c) → S.real (S.failing ok (Tell.srv.told E A)) true ≤ ε) :
    (S.addLeak E).real ((S.addLeak E).failing ok A) true ≤ ε := by
  rw [real_told hM fun H _ => hE.det H, failing_told]
  exact r (within_srv hE.cost a)
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {L : N.Shows}
namespace Setting

theorem validate_leak (pk r) : Prod.map Prod.fst id <$> (T.SL L).validate pk r = T.sch.validate pk r := by
  simp only [SL, sch, typed, Leak.parties, attempts, liftR, subst_map, Functor.map_map]; rfl

theorem blindEval_leak (k t r) :
    Prod.map Prod.fst id <$> (T.SL L).blindEval k t r = T.sch.blindEval k t r := by
  simp only [SL, sch, typed, Leak.parties, attempts, liftR, subst_map, Functor.map_map]; rfl

theorem finalize_leak (st r) : (fun o => ((o.1.1.1, o.1.2), o.2)) <$> (T.SL L).finalize st r =
    T.sch.finalize st r := by
  cases st
  · rfl
  simp only [SL, sch, typed, Leak.parties, attempts, liftR, subst_map, Functor.map_map]

theorem blind_leak (hL : L.Ok) (k t xs) :
    Prod.map Prod.fst id <$> (T.SL L).blind k t xs = T.sch.blind k t xs := by
  refine (_root_.map_bind ..).trans (congrArg _ (funext fun rnd => ?_))
  dsimp only [attempts]
  erw [← Leak.count_blind hL, liftR, liftR, subst_map, Functor.map_map, Functor.map_map]; rfl

theorem keyGen_leak (hL : L.Ok) (H s) :
    (((T.SL L).keyGen s).eval H).map Prod.snd = ((T.sch.keyGen s).eval H).map Prod.snd := by
  simp only [SL, sch, typed]
  split
  · simp [PMF.pure_map]
  rename_i s _
  rw [eval_zf, eval_zf, eval_bind, eval_bind]
  dsimp only [attempts]
  erw [eval_map, ← (T.plain_leak hL).keyGen, PMF.map_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  congr 1; funext ⟨l, o⟩
  rcases o with _ | ⟨a, k⟩ <;> simp [PMF.pure_map, PMF.map_bind]

noncomputable def lstL (L : N.Shows) : (T.SL L).fresh.Last := { T.LL L with }

theorem admitsL : (T.SL L).fresh.Admits T.ok := ⟨T.admits.len, T.admits.mem⟩

theorem refusingL (hL : L.Ok) (O) : (scheme T.W (Leak.parties L T.W) T.Good T.β).Refusing T.ok O where
  lens := (T.refusing id O).lens
  blind ck t xs n o m := by
    have e : Prod.map Prod.fst id <$> (scheme T.W (Leak.parties L T.W) T.Good T.β).blind ck t xs =
        (scheme T.W (attempts T.W) T.Good T.β).blind ck t xs :=
      (subst_map ..).symm.trans (congrArg (Comp.subst _) (T.blind_leak hL ..))
    exact (T.refusing id O).blind ck t xs n _ (may_map_of _ (e ▸ may_map_of _ m))

theorem defLawsL {b} (c : T.LeakCores L b) {H} (hH : T.Ok H)
    (d : T.sch.fresh.DefLaws T.ok (· != 0) T.lstF H) :
    (T.SL L).fresh.DefLaws T.ok (·.1 != 0) (T.lstL L) H where
  last := ⟨(lastLaws_leak (L := L) hH).name, (lastLaws_leak hH).point⟩
  loads := (honestLaws_leak c.ok c.tries c.lens).toLoads
  consistent := consistent (T.plain_leak c.ok) c.lens
  blind sk pk hk l ck v t xs o g r m := by
    obtain ⟨s, hs, l', hk⟩ := hk
    obtain ⟨⟨l₀, _⟩, hk', rfl⟩ := (PMF.mem_support_map_iff ..).1 (may_snd (T.keyGen_leak c.ok H s) hk)
    have v' : Gives H (T.sch.validate pk (some (T.sch.ref sk))) (l.1, some ck) := by
      rw [← T.validate_leak (L := L)]
      exact (eval_map ..).trans ((congrArg _ v).trans (PMF.pure_map ..))
    have g' : ¬ T.sch.fresh.Gap H sk t xs := fun ⟨x, hx, l₁, e⟩ => g ⟨x, hx, by
      obtain ⟨p, a, -, _, -, -, a', -⟩ := d.last.point sk t x
      obtain ⟨p', b, -, l₂, -, -, b', -⟩ := (lastLaws_leak (L := L) hH).point sk t x
      cases eq_of_pure (a.symm.trans b)
      have := (Prod.ext_iff.1 (eq_of_pure (a'.symm.trans e))).2
      obtain rfl : p = none := by simpa using this
      exact ⟨l₂, b'⟩⟩
    have := d.blind sk pk ⟨s, hs, l₀, hk'⟩ _ ck v' t xs o g' _ (T.blind_leak c.ok .. ▸ may_map_of _ m)
    refine ⟨this.1, fun req st e w mw => ?_⟩
    obtain ⟨resp, e', z⟩ := this.2 req st e _ (T.blindEval_leak (L := L) .. ▸ may_map_of _ mw)
    exact ⟨resp, e', fun y my => z _ (T.finalize_leak (L := L) .. ▸ may_map_of _ my)⟩

variable {M : Model (TQ C N) (TR C N)} (hL : L.Ok)
include hL

theorem keyFailL {ok} (hM : M.Pointwise ok) :
    Pr (M.run (hon (T.SL L).fresh.make)) (·.2 = none) ≤
      Pr (M.run (hon T.sch.fresh.make)) (·.2 = none) := by
  refine (hM.pr_le (ε := 0) fun H _ _ e t => ?_).trans_eq (add_zero _)
  rw [at_run_hon, at_run_hon, add_zero, make, make, eval_bind, eval_bind, pr_bind_ex, pr_bind_ex]
  refine ex_mono _ fun s _ => le_of_eq ?_
  rw [← Pr_map _ Prod.snd (· = none), ← Pr_map _ Prod.snd (· = none)]
  exact congrArg (Pr · _) (T.keyGen_leak hL H s)

theorem tiredCoreL {ε cB} (hB : ∀ k t xs, ((T.SL L).blind k t xs).QBound cB)
    (h : T.sch.fresh.TiredCore (· != 0) M ε) :
    (T.SL L).fresh.TiredCore (·.1 != 0) M fun qH n => n * ε (qH + cB * n) 1 := by
  refine tiredCore_of_one (S := (T.SL L).fresh) (ε := (ε · 1)) hB fun B q hq => ?_
  refine le_of_eq_of_le ?_ (h.one B q hq)
  congr 3; funext c
  rcases c with _ | c
  · rfl
  exact congrArg hon ((Functor.map_map (Prod.map Prod.fst id) 
    (fun r : ℕ × Option (Bytes × T.sch.St) => !(r.1 != 0 && r.2.isNone)) _).symm.trans
    (congrArg _ (T.blind_leak hL ..)))

omit hL in
theorem tagJudgeL (c) : (T.SL L).fresh.tagJudge T.ok (T.lstL L) c = T.sch.fresh.tagJudge T.ok T.lstF c := by
  rcases c with _ | c
  · rfl
  simp only [tagJudge]
  by_cases k : T.ok c.2.1 (List.replicate P.nMain c.2.2)
  swap; · erw [if_neg k, if_neg k]
  erw [if_pos k, if_pos k]
  have l : c.2.2.length < 65535 := k.2.2.2 _ (List.mem_replicate.2 ⟨T.W_ok.main.ne', rfl⟩)
  simp only [lstL, lstF, LL, lst, Leak.lastT, lastT, Leak.afterTag, fresh, SL, sch, typed]
  generalize partialInv (kref C) _ = a
  generalize partialInv T.W.tag _ = b
  cases a <;> cases b <;> simp only [l, not_le.2 l, if_false, Functor.map_map, decide_true, Bool.and_true] <;> rfl

omit hL T in
theorem fail_workL {n : Count} {U cF m W W' : ℕ} (hU : n.work ≤ U) (hF : cF ≤ 32) (hm : m ≤ 32)
    (hW : W = n.hash + allWork (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 4 n.key n.upkeep
      n.eval n.value n.check n.session n.close)
    (hW' : W' = n.hash + (allWork (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 4 n.key n.upkeep
      n.eval n.value n.check n.session n.close + (4 * n.value + 4 * m * n.session))) :
    W + 2 ^ 39 * n.session + 64 ≤ U ∧ W' + 13 ≤ U ∧ n.session ≤ U := by
  have n1 := Nat.mul_le_mul_right n.session hm
  have n2 := Nat.mul_le_mul_right n.session hF
  have n3 := Nat.mul_le_mul_right n.close hF
  rw [Count.work] at hU
  simp only [allWork, add_mul, mul_assoc] at hW hW'
  omega

omit hL
variable {T}

theorem failing_freshL {b b' f t} (c : T.LeakCores L b) (c₀ : T.ClientCores b') (r : T.Rates f t)
    (hp : 2 ^ num(fpBits) ≤ P.p) {B : T.model.Adv Srv (Srv.Ans Leak.Shown) Unit} {n : Count} {U}
    (b : SrvBound B n.hash n.key n.upkeep n.eval n.value n.check n.session n.close)
    (hU : n.work ≤ U) (small : U ≤ 2 ^ num(digestBits / 2 + 8)) :
    (T.SL L).fresh.real ((T.SL L).fresh.failing T.ok B) true + tau U ≤ failBound f t n U := by
  obtain ⟨cF, hF, hC⟩ := c.costs
  obtain ⟨_, -, hC₀⟩ := c₀.costs
  obtain ⟨ρ, hρ, hρ'⟩ := r.blind
  obtain ⟨W, hW⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3⟩ :=
    fail_workL (m := (T.SL L).fresh.nOut) hU hF (c.main.2.trans (by norm_num)) hW hW'
  have w : W + 2 ^ 38 * n.session + 2 ^ 38 * 1 + P.blindTries * T.cp ≤ 2 ^ num(digestBits - 24) := by
    have := r.cp
    have : 2 ^ num(digestBits / 2 + 8) + 2 ^ 39 ≤ 2 ^ num(digestBits - 24) := by decide +kernel
    omega
  have l : ∀ H, T.Ok H → (T.SL L).fresh.DefLaws T.ok (·.1 != 0) (T.lstL L) H :=
    fun H o => T.defLawsL c o (T.defLaws c.lens r.uncut r.yields (by rw [r.tries]; simp) o)
  have tg : (T.SL L).fresh.TagCore T.ok (T.lstL L) T.model _ := fun B q h => by
    simp only [tagJudgeL]; exact T.tagCore r.tag B q h
  have m := failing_le hC.fresh b T.pointwise (fresh_fresh _) T.admitsL l
    ((T.keyFailL c.ok T.pointwise).trans r.key) (T.tiredCoreL c.ok hC.blind (T.tiredCore hρ hC₀.blind))
    (zero_fresh (Leak.zeroCore T.permits_leak hp)) tg hW hW'
  beta_reduce at m
  rw [if_pos w, Nat.cast_one, one_mul] at m
  refine (add_le_add m le_rfl).trans ?_
  rcases Nat.eq_zero_or_pos n.session with z | z
  · have := fail_num (V := 0) r hp hρ' (by omega) (by omega : W' + 9 ≤ U) w3
    simpa [z] using this
  · exact fail_num r hp hρ' (by omega) (by omega) w3

theorem failing_closedL {b b' f t} (c : T.LeakCores L b) (c₀ : T.ClientCores b') (r : T.Rates f t)
    (hK : T.KdfApart) (hp : 2 ^ num(fpBits) ≤ P.p) (A : Rom.Adv Srv (Srv.Ans Leak.Shown) Unit) (n U)
    (a : AtServers A n) (hU : n.work ≤ U) : (scheme T.W (Leak.parties L T.W) T.Good T.β).real
      ((scheme T.W (Leak.parties L T.W) T.Good T.β).failing T.ok A) true ≤ failBound f t n U := by
  classical
  let : ∀ q, Fintype (TR C N q) := fun q => by cases q <;> infer_instance
  have : ∀ q, Nonempty (TR C N q) := fun q => by cases q <;> infer_instance
  refine le_of_small (PMF.coe_le_one ..) (le_add_right le_add_self) fun small => ?_
  have b := bound_typed T.β.lower a.bound
  have e : (scheme T.W (Leak.parties L T.W) T.Good T.β).failing T.ok A =
      downA T.β.lower ((T.SL L).failing T.ok (typedAdv T.β.lower A)) := by
    rw [failing, failing, downA_map, downA_wrap, typedAdv, downA_upA fun _ => rfl]
    congr 2
  rw [e, scheme, real_down]
  have kd := (T.kdfCore (Leak.parties L T.W) hK ((T.SL L).failing T.ok (typedAdv T.β.lower A)) n.hash n.key
    ((Hashes.wrap (w := fun _ => 0) (m := 0) (fun q _ => (Hashes.call q).map _) b.hash
      (Calls.zero _) _).map _) ((Calls.wrap (fun q _ => (Calls.call _ q).map _) b.key _).map _)
    (· = true)).1
  rw [pr_true_eq, pr_true_eq] at kd
  exact kd.trans ((add_le_add le_rfl (kdf_tau (T := U) (by rw [Count.work] at hU; omega))).trans
    (failing_freshL c c₀ r hp b hU small))

end Setting
end Sylvanite.Final
