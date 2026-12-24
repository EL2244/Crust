import Graupel.Proof.IdealKeygen.Outer
import Graupel.Turns.Request.Witness.Claims
import Graupel.Witness.IdealKeygen.Premise
import Graupel.Witness.Release.Claims
import Graupel.Witness.Tamper.Game
/-! # Graupel after the ideal key generation: the game can be played and won, proved -/
noncomputable section
namespace Graupel.IdealKeygen.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Tamper (Change Short mm mb bm)
open Graupel.Tamper.Release (Test entries)
open Graupel.Tamper.Control (dealt changed pr_first law_drop opening_eq config_start)
open Graupel.Release (Entry nearest)
open Graupel.Live (may_keyGen may_sample)
open scoped ENNReal
attribute [local irreducible] Short
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type} (test : Test E) {g : (z : Oracle) → z.Ans}

/-- The answers after the change, with the record. -/
def noting (κ : Keys) (x : Move (scheme F T N)) (s : Conf F T N × List Entry) : Prog Oracle Oracle.Ans (x.Reply × Conf F T N × List Entry) :=
  (fun r => (r.1, r.2, entries F T N test κ s.1 x r.1 ++ s.2)) <$> (model F T N).answer x s.1
theorem serve_after (p : Player F T N α) (κ w l) : (p.via fun x => call (Sum.inl (Sum.inl x))).serve (answer F T N C test)
    (true, (true, κ, w), l) = (fun r => (r.1, true, (true, κ, r.2.1), r.2.2)) <$> p.serve (noting F T N test κ) (w, l) := by
  induction p generalizing w l with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b w l)
  | ask x f ih =>
    refine (bm ..).trans ((bm ..).trans ((bm ..).trans (Eq.trans ?_ ((mb ..).trans (bm ..)).symm)))
    exact bind_congr fun r => ih _ _ _
/-- The keys and the dealt values after the choice c and the change d. -/
def moved (c : Choice) (d : Change) : Prog Oracle Oracle.Ans (Keys × Dealt) := keyGen >>= fun κ => sample (unif _) >>= fun a =>
  sample (unif _) >>= fun K => (fun κ' => (d.moved κ', changed F T N C d κ'
    { dealt F T N κ a K with table := fill (κ'.table.bodiesSk, κ'.table.bodiesOk) κ.table })) <$> sample (c.draw κ)
def rest (p : PK → Player F T N (Forgery types)) (y : Keys × Dealt) : Prog Oracle Oracle.Ans Prop :=
  (p y.2.table.pk).serve (noting F T N test y.1) (y.2.start F C, []) >>= fun r => Release.goal F T N r.2.2 r.1 r.2.1
theorem forge_after (c d) (p : PK → Player F T N (Forgery types)) : forge F T N C test (fun y => after F T N c d (p y.1.pk)) =
    (Env.random Oracle.dist).Pr (moved F T N C c d >>= fun y => (Short y.1 ∧ ·) <$> rest F T N C test p y) := by
  refine congrArg (Env.random Oracle.dist).Pr ?_
  simp only [opening, opening_eq, moved, bm, mb, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => congrArg (Prog.draw (c.draw κ)) (funext fun κ' => ?_)
  refine (congrArg (· >>= _) (serve_after F T N C test (p κ.table.pk) (d.moved κ') (d.config F T N C κ' (Dealt.start F C
    { dealt F T N κ a K with table := fill (κ'.table.bodiesSk, κ'.table.bodiesOk) κ.table })) [])).trans ((bm ..).trans ?_)
  rw [config_start]
  refine Eq.trans (bind_congr fun r => ?_) (mb ..).symm
  exact congrArg (· <$> Release.goal F T N r.2.2 r.1 r.2.1) (funext fun _ => propext (and_iff_right rfl))
theorem measure_moved (c d) (P : Keys → Prop) : ((Env.random Oracle.dist).law (moved F T N C c d)).toOuterMeasure {y | P y.1} =
    (keyGenDist.bind c.draw).toOuterMeasure {κ | P (d.moved κ)} := by
  have : ((Env.random Oracle.dist).law (moved F T N C c d)).map (·.1) = (keyGenDist.bind c.draw).map d.moved := by
    rw [Out.law_random, moved, lazy_bind, keyGenDist, lazy_eq_map keyGen, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  have e := congrArg (fun p : PMF Keys => p.toOuterMeasure {κ | P κ}) this
  simp only [PMF.toOuterMeasure_map_apply] at e
  exact e
theorem sure_opens (c d) : Sure g (moved F T N C c d) fun y => ∃ s, Opens y.2.table.pk s :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
theorem after_sure (c d) (p : PK → Player F T N (Forgery types))
    (h : ∀ g y, (∃ s, Opens y.2.table.pk s) → Sure g (rest F T N C test p y) id) :
    forge F T N C test (fun y => after F T N c d (p y.1.pk)) = passes c d := by
  rw [forge_after, passes, ← measure_moved F T N C c d Short]
  exact pr_first _ _ _ _ fun g => (sure_opens F T N C c d).mono fun y o => sure_map.2 ((h g y o).mono fun _ v => and_iff_left v)
variable {F T N C test}
theorem plays_noting {p : Player F T N α} {κ P} : ∀ {w l}, Plays g p w P → Sure g (p.serve (noting F T N test κ) (w, l)) fun r => P (r.1, r.2.1) := by
  induction p with
  | ret a => exact id
  | draw q f ih => exact fun h b m => ih b (h b m)
  | ask x f ih => exact fun h => sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun r u => ih r.1 u))
theorem won : Won := fun _ F T N C test c d msg few =>
  ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ =>
      ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩, ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ =>
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩,
    after_sure F T N C test c d (breaker F T N · msg) fun _ y opens => Sure.bind (plays_noting (plays_breaker _)) (by
      rintro ⟨_, _, l⟩ ⟨rfl, rfl⟩
      exact sure_unreleased (shape_start y.2) few opens (fun _ _ _ _ _ => id) fun _ _ _ _ _ => False.elim)⟩
theorem often : Often := fun centre => by
  obtain ⟨c, e, rare⟩ := drawable centre
  refine ⟨c, e, fun g => ?_⟩
  let d : Change := ⟨payloadSk (0, 0) 0 g, 0, 0, g, false, 0, 0, none⟩
  have h (κ) := Tamper.Premise.moves κ d rfl rfl
  refine ⟨d, rfl, ?_⟩
  let μ := keyGenDist.bind c.draw
  have few : μ.toOuterMeasure {κ | ¬ Short κ} ≤ .ofReal (2 ^ (-993 : ℝ)) := by
    rw [PMF.toOuterMeasure_bind_apply]
    exact (mean_mono _ fun κ _ => rare κ).trans_eq (mean_const ..)
  have all : 1 ≤ μ.toOuterMeasure {κ | Short (d.moved κ)} + μ.toOuterMeasure {κ | ¬ Short κ} := by
    refine le_trans ?_ (MeasureTheory.measure_union_le ..)
    refine ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun κ _ => (Classical.em (Short κ)).imp_left fun u => h κ u fun b => ?_).ge
    unfold Short at u; simpa [d] using u.2.1 b
  have top (s) : μ.toOuterMeasure s ≠ ⊤ := ((μ.toOuterMeasure.mono (Set.subset_univ s)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))).trans_lt ENNReal.one_lt_top |>.ne
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top _, ENNReal.ofReal_ne_top⟩) (all.trans (add_le_add_right few _))
  rw [ENNReal.toReal_add (top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
  exact sub_le_iff_le_add.2 this

/-! ## A release -/
/-- For fixed ciphertexts with c1 = 0, the reading under the opening key is the reading by the shares. -/
theorem entries_eq {x y} (fixed : Constant E x y) (pos : 0 < T) {D} {w : Conf F T N} (kept : Kept' D w) (κ m r) :
    entries F T N Tamper.Release.Opens κ w m r = Release.entries F T N w m r := by
  rcases m with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, m⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold entries Release.entries
  dsimp only
  cases told : State.run (w.state i) run with
  | told t rid view live =>
    have := (kept i).run run
    rw [told] at this
    refine List.filterMap_congr fun a _ => congrArg _ (funext fun k => congrArg _ (funext fun v => if_congr ?_ rfl rfl))
    rw [opens_constant fixed kept.ids (card_pos.1 (pos.trans_le this.1)), Tamper.Release.Opens, fixed.1, fixed.2.1]
    simp only [phase, zero_mul, add_zero]
  | _ => rfl
theorem noted_noting {D κ P} (same : ∀ {w : Conf F T N}, Kept' D w → ∀ m r, entries F T N test κ w m r = Release.entries F T N w m r)
    {p : Player F T N α} : ∀ {w l}, Kept' D w → Noted g p w l P → Sure g (p.serve (noting F T N test κ) (w, l)) P := by
  induction p with
  | ret a => exact fun _ => id
  | draw q f ih => exact fun k h b m => ih b k (h b m)
  | ask m f ih =>
    intro w l k h
    have e : noting F T N test κ m (w, l) = Release.answer F T N m (w, l) := by simp only [noting, Release.answer, same k]
    have kept : Sure g (Release.answer F T N m (w, l)) fun r => Kept' D r.2.1 := sure_map.2 (k.move m)
    exact sure_bind.2 (e ▸ ((sure_bind.1 h).and kept).mono fun r u => ih r.1 u.2 u.1)
theorem pr_lt {β : Type} (p : Prog Oracle Oracle.Ans β) (q : β → Prog Oracle Oracle.Ans Prop) (c : β → Prop)
    (h : May g (p >>= fun a => (fun v => c a ∧ ¬ v) <$> q a) id) : (Env.random Oracle.dist).Pr (p >>= fun a => (c a ∧ ·) <$> q a) <
      (((Env.random Oracle.dist).law p).toOuterMeasure {a | c a}).toReal := by
  let both := p >>= fun a => (a, ·) <$> q a
  have form (f : β → Prop → Prop) : (Env.random Oracle.dist).law (p >>= fun a => f a <$> q a) True =
      mean ((Env.random Oracle.dist).law both) fun r => ind (f r.1 r.2) := by
    rw [show (p >>= fun a => f a <$> q a) = (fun r => f r.1 r.2) <$> both from Eq.symm ((mb ..).trans (bind_congr fun a => mm ..)),
      Env.law_map, ← mean_ind_true, mean_map]
  have whole : ((Env.random Oracle.dist).law p).toOuterMeasure {a | c a} = mean ((Env.random Oracle.dist).law both) fun r => ind (c r.1) := by
    rw [← law_drop _ p q, ← mean_ind, show (p >>= fun a => (fun _ => a) <$> q a) = Prod.fst <$> both from
      Eq.symm ((mb ..).trans (bind_congr fun a => mm ..)), Env.law_map, mean_map]
  have pos := chance_pos _ (law_full g) h
  refine (lt_add_of_pos_right _ pos).trans_eq ?_
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), form, form fun a v => c a ∧ ¬ v, whole, ← mean_add]
  refine congrArg _ (congrArg _ (funext fun r => ?_))
  by_cases u : c r.1 <;> by_cases v : r.2 <;> simp [ind, u, v]
/-- Each key of the dealer comes on a path on which all values of the hash give good challenges. -/
theorem may_keys {κ : Keys} (m : κ ∈ keyGenDist.support) : ∃ g, (∀ x, GoodChallenge (sampleInBall (g (Oracle.H x)))) ∧
    May (V := Oracle.Ans) g keyGen (· = κ) := by
  obtain ⟨o, ho⟩ := Proof.Sign.cok_chal.1
  have sure (g) : Sure g keyGen fun κ => κ.s ∈ testedKey.support ∧ κ.Γ ∈ (roundedGamma (gammaCentre κ.s)).support ∧
      κ.g ∈ (each 5 fun _ => lockSecret).support ∧ κ.sk ∈ rowsSk.secret.support ∧ κ.ok ∈ rowsOk.secret.support ∧
      κ.table.bodiesSk ∈ (rowsSk.body κ.table.halvesSk κ.sk (payloadSk κ.sk κ.s κ.Γ)).support ∧
      κ.table.bodiesOk ∈ (rowsOk.body κ.table.halvesOk κ.ok (payloadOk κ.sk κ.s.1 κ.g κ.ok)).support ∧
      κ.table.t = image κ.table.A κ.s := fun _ _ _ _ _ a _ b _ c _ d _ e _ f _ h => ⟨a, b, c, d, e, f, h, rfl⟩
  obtain ⟨a, b, c, d, e, f, h, t⟩ := law_sure Oracle.dist sure κ (Out.law_random Oracle.dist keyGen ▸ m)
  let g : (z : Oracle) → z.Ans := fun
    | .H _ => o | .expandA _ => κ.table.A | .halvesSk _ => κ.table.halvesSk | .halvesOk _ => κ.table.halvesOk
    | z => z.dist.support_nonempty.some
  refine ⟨g, fun _ => (ho ▸ Proof.Sign.cok_chal : GoodChallenge (sampleInBall o)), ?_⟩
  have := may_keyGen g κ.table.ρ κ.table.seed a b c d e f h
  dsimp only [g] at this
  rwa [← t] at this
theorem excused : Excused := fun E F T N C t I msg few many good any has passes x y fixed v' c d => by
  dsimp only
  have pos : 0 < T := by omega
  split_ifs with opens
  swap
  · refine after_sure F T N C _ c d (fun pk => stopped F T N (fun _ => v') pk t I msg t.signers >>= fun _ => breaker F T N pk msg)
      fun g z o => sure_bind.2 (noted_noting (fun k => entries_eq fixed pos k _) .start (wins_after (K := fun _ => False) z.2 (fun _ => passes ..) few many good any
        has o (fun w _ _ u kept e m => ?_) (valued_stopped v' _) fun _ all => ?_))
    · obtain ⟨i, run, vs, t', rid, view, live, a, k, v, rfl, told, value, o, -⟩ := mem_entries m
      obtain rfl := u Output.refused [] a v value
      have := (kept i).run run
      rw [told] at this
      exact opens ((opens_constant fixed kept.ids (card_pos.1 (pos.trans_le this.1)) ..).1 o)
    · obtain ⟨j, m⟩ := card_pos.1 (show 0 < #t.signers by omega)
      exact (all j m).elim fun _ => id
  intro some
  obtain ⟨κ', pass, m⟩ : ∃ κ', Short (d.moved κ') ∧ κ' ∈ (keyGenDist.bind c.draw).support := by_contra fun none => some.ne' (by
    rw [Control.passes, (PMF.toOuterMeasure_apply_eq_zero_iff _ {κ | Short (d.moved κ)}).2 (Set.disjoint_left.2 fun κ m u => none ⟨κ, u, m⟩),
      ENNReal.toReal_zero])
  obtain ⟨κ, m, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨g, lucky, may⟩ := may_keys m
  refine (forge_after F T N C _ c d fun pk => stopped F T N (fun _ => v') pk t I msg t.signers >>= fun _ =>
    breaker F T N pk msg).trans_lt ((pr_lt (g := g) _ _ _ ?_).trans_eq (congrArg _ (measure_moved F T N C c d Short)))
  refine May.next (may.next (may_sample (PMF.mem_support_uniformOfFintype 0) (may_sample (PMF.mem_support_uniformOfFintype 0)
    ⟨κ', m', rfl⟩))) (Sure.may (sure_map.2 (Sure.mono (P := Not) ?_ fun _ u => ⟨pass, u⟩)))
  dsimp only
  generalize changed .. = D
  refine sure_bind.2 (noted_noting (D := D) (fun k => entries_eq fixed pos k _) .start (Noted.bind (Sure.and (Plays.lift (((plays_stopped D (fun _ => passes ..) few
    many good any has _ (Subset.refl _)).and (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)).and (OnRequest.plays_picks D (fun _ => passes ..) few many good any has lucky _)) .start)
        (noted_stopped D (fun _ => passes ..) few many good any has fixed opens)) ?_))
  rintro ⟨c, w, l⟩ ⟨⟨⟨⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩, picked⟩, kept, -⟩, got⟩
  refine Sure.mono ((plays_breaker _).lift kept) ?_
  rintro ⟨_, w, l'⟩ ⟨⟨rfl, rfl⟩, -, sub⟩
  refine sure_map.2 (sure_all _ fun _ u => ?_)
  obtain ⟨a, pick⟩ := any.imp picked
  obtain ⟨z, got⟩ := got a pick
  have did (i) (n : i ∈ t.signers) : Release.Released F T N l' w.log (view, o, vs) z i (request T N D.table.pk t rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
    obtain rfl : run = 1 := placed _ s
    exact ⟨⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, 1, ⟨_, _, s⟩, sub (got _ n)⟩
  refine u.2 (view, o, vs) z _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
    fun i n _ => did i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
  rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
  · cases u
  · exact e ▸ m
section
open Common.Hop Graupel.Proof.Text Graupel.Proof.Hops.Tool Graupel.Out
open Common (avg via_call)
variable (F T N C) {Z : Type} {V : Z → Type}
theorem free (ora : (z : Oracle) → Prog Z V z.Ans) (h h' : (c : PrfCall) → Prog Z V c.Ans) (c d msg) :
    Top.routed F T N C ora h (fun y => after F T N c d (breaker F T N y.1.pk msg)) =
    Top.routed F T N C ora h' (fun y => after F T N c d (breaker F T N y.1.pk msg)) := by
  unfold Top.routed Top.kept
  congr 1
def none' {Z : Type} {V : Z → Type} (c : PrfCall) : Prog Z V c.Ans := pure (F.prf 0 c.2)
/-- Control for Random: in the game with random functions the forger of Won wins with at least the chance that the keys pass. -/
theorem random_won (c d msg) (few : C.card < T) :
    passes c d ≤ (prf F false).chance (fun _ => (toPrf F T N C).run (fun y => after F T N c d (breaker F T N y.1.pk msg)) ()) := by
  let A : Adversary F T N := fun y => after F T N c d (breaker F T N y.1.pk msg)
  have w := (won E F T N C Tamper.Release.Opens c d msg few).2
  have b := (Top.forge_le F T N C A).trans (Top.real_le F T N C A)
  refine w.ge.trans (b.trans_eq ?_)
  rw [Top.prf_false, prf_true, Top.toPrf_run, free F T N C cell Out.tabled (none' F)]
  simp only [fixed_side, Top.routed_via, via_call, settle]
  have one (K : Party × Party → Key) := free F T N C (fun z => call z) (fun c => pure (F.prf (K c.1) c.2)) (none' F) c d msg
  have two := Common.Hop.Moment.tables.1 _ _ _ _ Cell.Ans Oracle.dist Cell.dist Sum.inl (fun _ => id)
    (Top.routed F T N C (fun z => call z) (none' F) A) Sum.inl_injective fun _ => PMF.map_id _
  rw [Top.routed_via] at two
  refine congrArg ENNReal.toReal ((congrArg (avg _) (funext fun K => congrArg (fun p => lazy Oracle.dist p (fun _ => none) true) (one K))).trans
    ((avg_const ..).trans (congrArg (fun p : PMF Bool => p true) two.symm)))
end
theorem witnesses : Witnesses := ⟨circuit, met, metBlind, everyBlock, wider, needed, drawable, samplers, within, fits, won, fun _ F T N C => random_won F T N C, often, excused⟩
end Graupel.IdealKeygen.Control
