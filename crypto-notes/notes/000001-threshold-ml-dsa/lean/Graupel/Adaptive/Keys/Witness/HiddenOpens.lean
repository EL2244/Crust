import Graupel.Adaptive.Keys.Witness.Claims
import Graupel.Adaptive.Keys.Witness.HiddenSpec
import Graupel.Adaptive.Whole.Proof.HopTools
/-! # The private table opens at a corruption, and not before -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Adaptive.After.Control (History first opening_eq)
open Graupel.Adaptive.Control (start can_real fallen mem_fallen)
open scoped ENNReal
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type}
attribute [local irreducible] Tamper.Short

/-- Marks the public calls of the PRF. -/
def outside : Cell → Bool | .inr (.inr _) => true | _ => false
theorem none_via {Q : Type} {R : Q → Type} {r : (x : Q) → Prog Cell Cell.Ans (R x)} (h : ∀ x, Law.Calls outside (r x) 0) (p : Prog Q R α) :
    Law.Calls outside (p.via r) 0 := by
  induction p with
  | ret _ => trivial
  | draw _ k ih => exact fun b _ => ih b
  | ask x k ih => exact Hop.calls_add (p := r x) (n := 0) (m := 0) (h x) ih
/-- With no party fallen at the change, a step reads the PRF from the private table alone. -/
def inside : (z : Query) → Prog Cell Cell.Ans z.Ans | .inr (_, y) => call (Sum.inl y) | z => shared z
theorem reads_inside (w : Config (scheme F T N)) {x} (h : x.isOracle = false) : reads F T N ∅ w x = inside := by
  funext z
  rcases z with z | ⟨k, y⟩
  · rfl
  · exact if_pos ⟨⟨notMem_empty _, notMem_empty _⟩, fun u => nomatch h.symm.trans u⟩
theorem none_inside (p : Prog Query Query.Ans α) : Law.Calls outside (p.via inside) 0 :=
  none_via (fun | .inl _ => ⟨le_rfl, fun _ => trivial⟩ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) p
variable (c : S.Choice) (d : Change) (j : Party) (t : Task) (fall : Bool)
/-- The run up to the last call. -/
def upTo : Prog Cell Cell.Ans (Option (History E) × Kept F T N) := (opening F T N).via shared >>= fun y =>
  (begins S F T N c d j t fall).serve (answer S F T N Tamper.Release.Opens) ⟨⟨false, false, y.2.1, y.2.2, []⟩, ∅, []⟩
/-- The answer to a move that is no oracle call, after a change with no fallen party. -/
def moved (κ : Keys) (x : Move (scheme F T N)) (w : Config (scheme F T N)) (l : List Release.Entry) (u : List (HashInput E)) :
    Prog Cell Cell.Ans (x.Reply × Kept F T N) :=
  (fun r => (r.1, ⟨⟨true, true, κ, r.2.1, entries F T N Tamper.Release.Opens κ w x r.1 ++ l⟩, ∅, r.2.2⟩)) <$>
    (Falls.hosting F T N x (w, u)).via inside
theorem upTo_eq : upTo (F := F) (T := T) (N := N) c d j t fall = dealing.via shared >>= fun κ => sample (unif _) >>= fun a =>
    sample (unif _) >>= fun K => sample (S.draw c κ) >>= fun z => let κ' := d.moved (withParts κ z)
      moved κ' (.step j 0 (.inl (.other (.inl t)))) (changed F T N d (withParts κ z) (first F T N κ a K)) [] [] >>= fun r =>
        if fall then moved κ' (.corrupt j) r.2.play.g r.2.play.record r.2.hashed else pure (none, r.2) := by
  unfold upTo
  rw [opening_eq]
  simp only [via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => congrArg (Prog.draw _) (funext fun z => ?_)
  have empty : univ.filter (first F T N κ a K).log.Corrupt = ∅ := filter_false_of_mem fun _ _ => List.not_mem_nil
  show answer S F T N Tamper.Release.Opens (.inl (.inl (.step j 0 (.inl (.other (.inl t))))))
    ⟨⟨true, true, d.moved (withParts κ z), changed F T N d (withParts κ z) (first F T N κ a K), []⟩,
      univ.filter (first F T N κ a K).log.Corrupt, []⟩ >>= _ = _
  rw [empty, answer, reads_inside _ rfl]
  refine (Tamper.bm ..).trans (Eq.trans (bind_congr fun r => ?_) (Tamper.bm ..).symm)
  cases fall
  · rfl
  · refine (bind_pure (m := Prog Cell Cell.Ans) (answer S F T N Tamper.Release.Opens (.inl (.inl (.corrupt j))) _)).trans ?_
    rw [answer, reads_inside _ rfl]; rfl
theorem none_upTo : Law.Calls outside (upTo (F := F) (T := T) (N := N) c d j t fall) 0 := by
  have one (κ x w l u) : Law.Calls outside (moved (F := F) (T := T) (N := N) κ x w l u) 0 := Law.calls_map.2 (none_inside _)
  rw [upTo_eq]
  refine Hop.calls_add (p := dealing.via shared) (n := 0) (m := 0) ?_ fun κ a _ K _ z _ => ?_
  · rw [dealing, via_via]; exact none_via (r := fun z => shared (.inl z)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) _
  refine Hop.calls_add (p := moved _ (.step j 0 (.inl (.other (.inl t)))) _ [] []) (n := 0) (m := 0) (one ..) fun r => ?_
  cases fall; exacts [trivial, one ..]
/-- What holds then, where v gives the values of the private table. -/
def Begun (v : (y : PrfInput) → y.Ans → Prop) (r : Option (History E) × Kept F T N) : Prop := let h : History E := r.2.play.g.state j
  (∃ κ w l u, r.2 = ⟨⟨true, true, κ, w, l⟩, ∅, u⟩) ∧ (r.2.play.g.log.Corrupt j ↔ fall) ∧ (fall → r.1 = some h) ∧
    ∃ u tid o x, h.1.run 0 = .coinCommitted t u tid o x ∧ v (.coins j u .coinOpener ⟨tid, 0, 0⟩) o
variable {c d j t fall} (two : 2 ≤ T) (many : T ≤ #t.signers) (m : j ∈ t.signers) (good : ∀ k ∈ t.signers, k.val < N)
include two many m good
theorem sure_upTo (g : (z : Cell) → z.Ans) :
    Sure g (upTo (F := F) (T := T) (N := N) c d j t fall) (Begun j t fall fun y o => o = g (.inl y)) := by
  rw [upTo_eq]
  refine sure_skip fun κ a _ K _ z _ => ?_
  let w := changed F T N d (withParts κ z) (first F T N κ a K)
  have ok : Falls.Steps F T N w.log j 0 (.inl (.other (.inl t))) :=
    ⟨List.not_mem_nil, (Adaptive.Control.allows_down (prf := F.prf)).1 (allows_short (by simp [Adaptive.Control.downLog, w, changed, start]) ..),
      fun _ _ ⟨_, _, e⟩ => nomatch e⟩
  have step : Sure g (moved (d.moved (withParts κ z)) (.step j 0 (.inl (.other (.inl t)))) w [] []) fun r => ∃ w' l u y n s tid x,
      r.2 = ⟨⟨true, true, d.moved (withParts κ z), w', l⟩, ∅, u⟩ ∧ w'.log = w.log.add (.step j 0 (.inl (.other (.inl t))) y n) ∧
        (w'.state j : History E).1.run 0 = .coinCommitted t s tid (g (.inl (.coins j s .coinOpener ⟨tid, 0, 0⟩))) x := by
    unfold moved
    rw [Falls.hosting]; erw [if_pos ok]
    show Sure g (_ <$> Prog.via _ (_ <$> _ <$> Prog.serve _ (Graupel.step (w.state j).1 0 (.start t)) [])) _
    unfold Graupel.step
    simp only [show State.run (w.state j).1 0 = .idle from rfl]
    rw [if_pos ⟨m, many, good⟩]
    exact fun s _ => ⟨_, _, _, _, _, s, F.hash (.task (w.state j : History E).1.secrets.handle t), _, rfl, rfl,
      (congrArg (fun h : History E => h.1.run 0) (dif_pos rfl)).trans rfl⟩
  refine (sure_bind (p := moved _ (.step j 0 (.inl (.other (.inl t)))) w [] [])).2 (step.mono ?_)
  rintro ⟨_, _⟩ ⟨w', l, u, y, n, s, tid, x, rfl, log, run⟩
  have none (k) : ¬ w'.log.Corrupt k := by rw [log]; simp [Log.Corrupt, Log.add, w, changed, start]
  cases fall
  · exact ⟨⟨_, _, _, _, rfl⟩, iff_of_false (none j) nofun, nofun, s, tid, _, x, run, rfl⟩
  have can : (model F T N).corruptible w'.log j := can_real _ _ (by
    rw [eq_empty_of_forall_notMem (s := fallen _) fun k u => none k (mem_fallen.1 u), card_empty]; omega)
  show Sure g (moved _ (.corrupt j) w' l u) _
  simp only [moved, Falls.hosting, Model.answer, if_pos (And.intro can (none j))]
  exact ⟨⟨_, _, _, _, rfl⟩, iff_of_true List.mem_cons_self rfl, fun _ => rfl, s, tid, _, x, run, rfl⟩
omit two many m good
theorem again_eq : again S F T N c d j t fall =
    (Env.random (laws PrfInput.dist Query.law)).Pr (upTo c d j t fall >>= recalls S F T N j fall) :=
  congrArg (Env.random (laws PrfInput.dist Query.law)).Pr (Eq.symm (LawfulMonad.bind_assoc ..))
/-- The last call reads the private table if j has fallen, and the public oracle if not. -/
theorem recalls_eq {v} {r : Option (History E) × Kept F T N} (h : Begun j t fall v r) : ∃ k u tid o,
    v (.coins j u .coinOpener ⟨tid, 0, 0⟩) o ∧ recalls S F T N j fall r = (fun (a : Opener) => a = o) <$>
      if fall then call (R := Cell.Ans) (Sum.inl (.coins j u .coinOpener ⟨tid, 0, 0⟩)) else shared (.inr (k, .coins j u .coinOpener ⟨tid, 0, 0⟩)) := by
  obtain ⟨s, _⟩ := r
  obtain ⟨⟨κ, w, l, hs, rfl⟩, bad, shown, u, tid, o, x, run, val⟩ := h
  refine ⟨(w.state j : History E).1.secrets.keys j, u, tid, o, val, ?_⟩
  have e : reads F T N ∅ w (.oracle (.inr ((w.state j : History E).1.secrets.keys j, .coins j u .coinOpener ⟨tid, 0, 0⟩)))
      (.inr ((w.state j : History E).1.secrets.keys j, .coins j u .coinOpener ⟨tid, 0, 0⟩)) = if fall then
      call (R := Cell.Ans) (Sum.inl (.coins j u .coinOpener ⟨tid, 0, 0⟩)) else shared (.inr (_, .coins j u .coinOpener ⟨tid, 0, 0⟩)) :=
    if_congr ⟨fun a => bad.1 ((a.2 rfl).2.1.elim id id), fun a => ⟨⟨notMem_empty _, notMem_empty _⟩, fun _ => ⟨le_rfl, .inl (bad.2 a), rfl⟩⟩⟩
      rfl rfl
  unfold recalls
  dsimp only at run ⊢
  erw [run]
  rw [← e, show (fun (a : Opener) => a = o) = fun a => (fall → s = some (w.state j : History E)) ∧ a = o from
    funext fun _ => propext (and_iff_right shown).symm]
  refine (Tamper.mm ..).trans ?_
  exact (LawfulMonad.bind_assoc (m := Prog Cell Cell.Ans) ..).trans (bind_congr fun _ => rfl)
theorem guess (o : Opener) : ((unif Opener).map fun a => a = o) True = (256 ^ 48 : ℝ≥0∞)⁻¹ := by
  refine (PMF.map_apply ..).trans ((tsum_eq_single o fun a n => if_neg fun q : True = (a = o) => n (cast q trivial)).trans ?_)
  rw [if_pos (eq_true rfl).symm, PMF.uniformOfFintype_apply]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
set_option exponentiation.threshold 400 in
theorem opens : Opens := fun S E F T N c d j t two many m good => by
  refine ⟨again_eq.trans (chance_one _ fun g => sure_bind.2 ((sure_upTo two many m good g).mono fun r h => ?_)), ?_⟩
  · obtain ⟨k, u, tid, o, val, e⟩ := recalls_eq (S := S) h
    rw [e]; exact val.symm
  have all : ∀ r ∈ (lazyT (laws PrfInput.dist Query.law) (upTo (F := F) (T := T) (N := N) c d j t false) fun _ => none).support,
      lazy (laws PrfInput.dist Query.law) (recalls S F T N j false r.1) r.2 True = (256 ^ 48 : ℝ≥0∞)⁻¹ := fun r hr => by
    have sure := law_sure (laws PrfInput.dist Query.law) (P := Begun j t false fun _ _ => True) fun g =>
      (sure_upTo (F := F) (c := c) (d := d) two many m good g).mono fun _ ⟨a, b, e, u, tid, o, x, run, _⟩ => ⟨a, b, e, u, tid, o, x, run, trivial⟩
    rw [Out.law_random, lazy_eq_map] at sure
    obtain ⟨k, u, tid, o, -, e⟩ := recalls_eq (S := S) (sure r.1 ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩))
    have free := Falls.lazyT_untouched _ (none_upTo c d j t false) _ r hr (.inr (.inr (k, .coins j u .coinOpener ⟨tid, 0, 0⟩))) rfl
    rw [e]
    refine (congrArg (· True) (lazy_ask_none _ free)).trans ?_
    exact guess o
  rw [again_eq, Env.Pr, Out.law_random, lazy_bind, PMF.bind_apply]
  rw [tsum_congr fun r => show _ = _ * (256 ^ 48 : ℝ≥0∞)⁻¹ from by
    by_cases hr : r ∈ (lazyT (laws PrfInput.dist Query.law) (upTo (F := F) (T := T) (N := N) c d j t false) fun _ => none).support
    exacts [congrArg _ (all r hr), by rw [not_not.1 hr, zero_mul, zero_mul]]]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv]
  norm_num
end Graupel.Adaptive.After.Hidden
