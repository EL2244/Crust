import Graupel.Adaptive.Keys.Witness.Base
import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Witness.Tamper.Every
/-! # The witnesses and controls of the game in three stages -/
noncomputable section
namespace Graupel.Adaptive.After.Control
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Adaptive.Control (Fell fallen mem_fallen corrupt_fall sure_falls can_real falls_few few_falls few_asks few_breaker sure_asks
  sure_breaker sure_forged sure_valid forged_mono unsigned_down laterStill alike downLog prfOf oraOf step_down answer_step)
open Graupel.Release (Reached)
open Graupel.Tamper (mm mb bm away)
open Graupel.Tamper.Control (pr_split)
open scoped ENNReal
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type} {g : (z : Query) → z.Ans} {M : Model (scheme F T N)}
attribute [local irreducible] Tamper.Short

theorem passes_eq : Passes := by
  refine ⟨fun d => ?_, fun c d => congrArg (fun p : PMF Keys => (p.toOuterMeasure _).toReal) (congrArg _ (funext fun κ => ?_))⟩
  · refine congrArg (fun p : PMF Keys => (p.toOuterMeasure _).toReal) ?_
    exact (congrArg _ (funext fun κ => PMF.pure_map ..)).trans (PMF.bind_pure _)
  · rw [PMF.map_comp]
    refine PMF.ext fun κ' => (PMF.map_apply ..).trans ((tsum_eq_single κ' fun k n => ?_).trans ?_)
    · by_cases m : k ∈ (c.draw κ).support
      · obtain ⟨b, Γ, w, -, rfl⟩ := IdealKeygen.of_draw m
        exact if_neg n.symm
      · rw [not_not.1 m, ite_self]
    · by_cases m : κ' ∈ (c.draw κ).support
      · obtain ⟨b, Γ, w, -, rfl⟩ := IdealKeygen.of_draw m
        exact if_pos rfl
      · rw [not_not.1 m, ite_self]

/-! ## The tie to the game with a dealer -/
theorem moved_nothing (κ : Keys) : nothing.moved κ = κ := by simp [nothing, Tamper.Change.moved, Tamper.Change.table]
theorem changed_nothing (κ a K) : changed F T N nothing κ (first F T N κ a K) = first F T N κ a K := by
  have t : nothing.table κ.table = κ.table := congrArg (·.table) (moved_nothing κ)
  unfold changed
  rw [t]
  refine congrArg (fun s => (⟨_, s, ()⟩ : Conf F T N)) (funext fun i => congrArg₂
    (fun x k => ((⟨⟨_, _, _, _, _, x, k⟩, _, _⟩ : State E), [])) (add_zero _) (funext fun j => if_pos ⟨nofun, nofun⟩))
/-- The run of A after the dealer, with a record by notes and the goal win. -/
def rest (notes : Keys → Conf F T N → (x : Move (scheme F T N)) → x.Reply → List Entry)
    (win : List Entry → Goal (scheme F T N) (Forgery types)) (A : Adaptive.Adversary F T N) (κ : Keys) :
    Prog Query Query.Ans Prop := do
  let a ← sample (unif _); let K ← sample (unif _)
  let r ← (A (κ.table, fun _ => none)).serve (reading (model F T N) notes κ) (first F T N κ a K, [])
  win r.2.2 r.1 r.2.1
theorem plain_near (test new) (A : Adaptive.Adversary F T N) :
    let old := (Env.random Query.law).Pr (dealing >>= rest (entries F T N test) (fun l => (model F T N).forged 4 (new l)) A)
    chance dealer F T N test new (plain F T N A) ≤ old ∧ old ≤ chance dealer F T N test new (plain F T N A) + 2 ^ (-993 : ℝ) := by
  let f := rest (entries F T N test) (fun l => (model F T N).forged 4 (new l)) A
  have e : chance dealer F T N test new (plain F T N A) = (Env.random Query.law).Pr (dealing >>= fun κ => (Short κ ∧ ·) <$> f κ) := by
    have nil (w : Conf F T N) : fell (model F T N) (∅ : Finset Party).toList w = (fun _ => none, w) := by
      have := (falls_pure (model F T N) (∅ : Finset Party).toList w).choose_spec.1
      rw [fell]; generalize (falls_pure (model F T N) (∅ : Finset Party).toList w).choose = r at this ⊢
      rw [toList_empty] at this
      exact (Prog.ret.inj this).symm
    unfold chance plain
    simp only [answer_eq, opening_eq, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, nil, bm]
    rw [Env.Pr, Env.Pr, Tamper.Control.law_bind, Tamper.Control.law_bind]
    refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun ⟨κ, t⟩ => congrArg _ ?_))
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun K => (PMF.pure_bind ..).trans ?_))
    have step (k : Keys) (e : k = κ) (u : Table) (e' : u = κ.table) (w) (e'' : w = first F T N κ a K) :
        ((A (u, fun _ => none)).serve (reading (model F T N) (entries F T N test) k) (w, []) >>= fun r =>
          (fun forged => True ∧ Short k ∧ forged) <$> (model F T N).forged 4 (new r.2.2) r.1 r.2.1) =
        (Short κ ∧ ·) <$> ((A (κ.table, fun _ => none)).serve (reading (model F T N) (entries F T N test) κ) (first F T N κ a K, []) >>=
          fun r => (model F T N).forged 4 (new r.2.2) r.1 r.2.1) := by
      subst e e' e''
      simp only [true_and, mb]
    exact congrArg (lawWith _ · t) (step _ (moved_nothing κ) _ (congrArg (·.table) (moved_nothing κ)) _ (changed_nothing κ a K))
  rw [e]
  constructor
  · let both := dealing >>= fun κ => (κ, ·) <$> f κ
    rw [show dealing >>= f = Prod.snd <$> both from ((mb ..).trans (bind_congr fun a => (mm ..).trans (id_map' _))).symm,
      show (dealing >>= fun κ => (Short κ ∧ ·) <$> f κ) = (fun r => Short r.1 ∧ r.2) <$> both from
        Eq.symm (by exact (mb ..).trans (bind_congr fun a => mm ..))]
    exact Env.pr_mono_map _ _ fun _ _ => And.right
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (-993 : ℝ) by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    ((pr_split _ _ f Short).trans (add_le_add_right ?_ _))
  rw [Out.law_random, law_dealing]; exact Tamper.Premise.dealt
theorem drop_record (notes κ) (p : Adaptive.Control.Player F T N α) : ∀ w l,
    (fun r => (r.1, r.2.1)) <$> p.serve (reading M notes κ) (w, l) = p.serve M.answer w := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun w l => congrArg _ (funext fun b => ih b w l)
  | ask x k ih => exact fun w l => (mb ..).trans ((bm ..).trans (bind_congr fun r => ih r.1 r.2 _))
theorem readings : Readings := fun E F T N κ w => by
  refine ⟨fun a Z one many dealt => ⟨fun p b k v => ?_, fun d ct => ?_⟩, fun test i r t rid view live v' y notes h e => ?_⟩
  · have sum := Release.phase_sum (state := fun j => (w.state j : History E).1) (c := a) (ok := κ.ok) one many dealt
    unfold Release.Opens Release.plaintext Tamper.Release.Opens
    rw [sum, sum]
  · exact Tamper.Release.moved_sum (state := fun j => ((changed F T N d κ w).state j : History E).1) (c := a) one many d.shares
      (fun j m => ⟨(dealt j m).1, congrArg (· + d.shares j) (dealt j m).2⟩) ct
  · simp only [entries, show State.run (E := E) (w.state i).1 r = _ from h, List.mem_filterMap, List.mem_finRange, true_and,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨a, k, hk, l, hl, o, e⟩ => ⟨a, k, l, hk, hl, o, e.symm⟩, fun ⟨a, k, l, hk, hl, o, e⟩ => ⟨a, k, hk, l, hl, o, e.symm⟩⟩
/-- On the dealer's shares, the opening key reads what the shares of all signers read. -/
theorem opens_entries {κ : Keys} (one : 1 ≤ T) (a K) (w : Conf F T N) (h : ∀ i, Reached (Release.dealt F T N κ a K i) (w.state i).1) (x r) :
    entries F T N Tamper.Release.Opens κ w x r = Adaptive.entries F T N w x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold entries Adaptive.entries
  dsimp only
  cases told : State.run (w.state i).1 run with
  | told t rid view live =>
    have now := (h i).sound.run run
    rw [told] at now
    exact List.filterMap_congr fun b _ => congrArg _ (funext fun k => congrArg _ (funext fun l => if_congr
      (((readings E F T N κ w).1 a _ one now.1 fun j _ => (h j).sound.secrets ▸ ⟨rfl, rfl⟩).1 ..) rfl rfl))
  | _ => rfl
theorem covers : Covers := fun E F T N A => by
  refine ⟨fun mo => ?_, ?_, fun one => ?_⟩
  · have e : Adaptive.forge F T N mo A = (Env.random Query.law).Pr (dealing >>= rest (entries F T N fun _ _ _ _ _ => True)
        (fun _ => (model F T N).forged 4 (Unsigned F T N mo)) A) := by
      rw [Adaptive.forge, Model.adv, Adaptive.Control.game_eq, deal]
      simp only [via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      refine congrArg _ (bind_congr fun κ => bind_congr fun a => bind_congr fun K => ?_)
      erw [← drop_record (entries F T N fun _ _ _ _ _ => True) κ _ _ []]
      exact bm ..
    rw [e]; exact plain_near _ _ A
  · have e : forgeClear F T N A = (Env.random Query.law).Pr (dealing >>= fromKeys F T N A (clearing F T N)) := by
      unfold forgeClear Tamper.dealer
      simp only [via_bind, via_sample, via_pure]
      rfl
    rw [e]; exact plain_near _ _ A
  · have e : forgeUnreleased F T N A = (Env.random Query.law).Pr (dealing >>= fromKeys F T N A fun _ => Adaptive.answer F T N) := by
      unfold forgeUnreleased
      simp only [scheme, deal, via_bind, via_sample, via_pure]
      rfl
    have same (κ) : fromKeys F T N A (reading (model F T N) (entries F T N Tamper.Release.Opens)) κ =
        fromKeys F T N A (fun _ => Adaptive.answer F T N) κ := by
      unfold fromKeys
      refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg (· >>= _) ?_))
      refine Release.serve_eq (I := fun w => ∀ i, Reached (Release.dealt F T N κ a K i) (w.1.state i).1) (fun x w u => ?_)
        (fun x w u => Leaves.map _ (stays F T N x w.1 u)) _ _ fun _ => .start
      exact congrArg (· <$> _) (funext fun r => by rw [opens_entries one a K w.1 u])
    rw [e, ← funext same]; exact plain_near _ _ A

/-! ## Corruptions before and after the change -/
theorem sure_move {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Prog Query Query.Ans (R x × σ)} {x : Q} {k : R x → Prog Q R α} {s P}
    (u : Sure g (h x s) fun r => Sure g ((k r.1).serve h r.2) P) : Sure g ((call x >>= k).serve h s) P := sure_bind.2 u
theorem sure_fall {w : Conf F T N} {i P} (c : M.corruptible w.log i ∧ ¬ w.log.Corrupt i)
    (h : P (some (w.state i), { w with log := w.log.add (.corrupt i) })) : Sure g (M.answer (.corrupt i) w) P := by
  rw [Model.answer, if_pos c]; exact h
theorem served : Served := fun S E F T N c d i j t three ne many m good => chance_one _ fun g => by
  rw [opening_eq]
  refine sure_bind.2 (sure_skip fun κ => sure_skip fun a => sure_skip fun K => sure_pure.2 (sure_bind.2 ?_))
  let w₀ := first F T N κ a K
  have none (k) : ¬ w₀.log.Corrupt k := List.not_mem_nil
  have can : (model F T N).corruptible w₀.log i := can_real _ _ (by
    rw [eq_empty_of_forall_notMem (s := fallen _) fun k u => none k (mem_fallen.1 u), card_empty]; omega)
  unfold probe
  refine sure_move ?_
  refine sure_pure.2 ?_
  refine sure_move ?_
  refine sure_map.2 (sure_map.2 (sure_pure.2 ?_))
  rw [if_pos ⟨can, none i⟩]
  refine sure_move ?_
  intro z _
  refine sure_move ?_
  refine sure_pure.2 ?_
  let w₁ := changed F T N d (withParts κ z) { w₀ with log := w₀.log.add (.corrupt i) }
  have bad (k) : w₁.log.Corrupt k ↔ k = i := by simp [w₁, w₀, changed, Log.Corrupt, Log.add, start]
  have first : Sure (Graupel.Control.answers (Adaptive.Control.keyed F (prfOf g)) (oraOf g) (w₁.state j).1.secrets.keys)
      (step (w₁.state j).1 0 (.start t)) fun y => ∃ u o x, y.2 = State.put (w₁.state j).1 0
        (.coinCommitted t u (F.hash (.task (w₁.state j).1.secrets.handle t)) o x) := by
    unfold step; simp only [show State.run (w₁.state j).1 0 = .idle from rfl]; rw [if_pos ⟨m, many, good⟩]
    exact fun u _ => ⟨u, _, _, rfl⟩
  refine sure_move ?_
  refine sure_map.2 ((answer_step (w := w₁) (x' := .start t) (fun u => ne ((bad j).1 u).symm)
    (by simp [w₁, w₀, changed, Log.add, start]) (fun _ _ ⟨_, _, e⟩ => by simp [w₁, w₀, changed, Log.add, start] at e) rfl first).mono ?_)
  rintro ⟨_, w₂⟩ ⟨_, _, ⟨u, o, x, rfl⟩, s₂, l₂⟩
  dsimp only at s₂ l₂
  have bad' (k) : w₂.log.Corrupt k ↔ k = i := by rw [← bad, l₂]; simp [Log.Corrupt, Log.add]
  refine sure_move ?_
  refine sure_map.2 (sure_fall (w := w₂) ⟨can_real _ _ (by
    rw [show fallen w₂.log = {i} from ext fun k => by simp [mem_fallen, bad'], card_singleton]; omega), fun u => ne ((bad' j).1 u).symm⟩ ?_)
  have early (k) : (w₀.log.add (.corrupt i)).Corrupt k ↔ k = i := by simp [corrupt_fall, none]
  refine ⟨rfl, ⟨_, rfl, rfl⟩, _, _, congrArg some s₂, rfl, rfl, rfl, if_neg ?_, fun k n => if_pos ?_, u, o, x, rfl⟩
  · simp only [early]; simp [ne.symm]
  · simp only [early]; simp [ne.symm, n]
theorem few_moves {p : Adaptive.Control.Player F T N α} {q m : ℕ} (a : Law.Calls Move.isOracle p q) (b : Law.Calls (!Move.isOracle ·) p m) :
    Law.Calls (isOracle F T N) (moves S F T N p) q ∧ Law.Calls (!isOracle F T N ·) (moves S F T N p) m := by
  induction p generalizing q m with
  | ret _ => exact ⟨trivial, trivial⟩
  | draw _ k ih => exact ⟨fun y u => (ih y (a y u) (b y u)).1, fun y u => (ih y (a y u) (b y u)).2⟩
  | ask x k ih => exact ⟨⟨a.1, fun r => (ih r (a.2 r) (b.2 r)).1⟩, b.1, fun r => (ih r (a.2 r) (b.2 r)).2⟩
theorem few_around {C c d} {p : Table → ByParty (History E) → Adaptive.Control.Player F T N (Forgery types)} {q m : ℕ}
    (h : ∀ t r, Law.Calls Move.isOracle (p t r) q ∧ Law.Calls (!Move.isOracle ·) (p t r) m) :
    Bounded F T N (around S F T N C c d p) q (#C + m + 2) := fun y => by
  have a := few_falls (F := F) (T := T) (N := N) (k := pure) (q := 0) (m := 0) C.toList fun _ => ⟨trivial, trivial⟩
  rw [bind_pure, length_toList] at a
  have b := few_moves (S := S) a.1 a.2
  have e (t r) := few_moves (S := S) (h t r).1 (h t r).2
  exact ⟨Hop.calls_le b.1 (fun r => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => (e _ r).1⟩⟩) (Nat.zero_add q).le,
    Hop.calls_le b.2 (m := m + 2) (fun r => ⟨by simp, fun _ => ⟨by simp, fun _ => (e _ r).2⟩⟩) (by omega)⟩
/-- The log holds the corruptions of C and nothing else. -/
def Only (C : Finset Party) (w : Conf F T N) : Prop := (∀ e ∈ w.log.events, ∃ i, e = .corrupt i) ∧ (∀ i, w.log.Corrupt i ↔ i ∈ C) ∧
  w.log.events.length ≤ #C
theorem Only.idle {C} {w : Conf F T N} (h : Only C w) (i run c) : ¬ w.log.Started i run c := fun ⟨_, _, u⟩ => nomatch (h.1 _ u).choose_spec
theorem Only.fallen {C} {w : Conf F T N} (h : Only C w) : fallen w.log = C := ext fun i => mem_fallen.trans (h.2.1 i)
theorem Only.falls {b : ℕ} (can : ∀ w j, #(Adaptive.Control.fallen w) + 1 ≤ b → M.corruptible w j) {C C'} {w : Conf F T N} (h : Only C w)
    (apart : Disjoint C C') (room : #C + #C' ≤ b) : Sure g ((falls F T N C'.toList).serve M.answer w) fun r =>
      Only (C ∪ C') r.2 ∧ r.2.state = w.state ∧ r.2.log.pub = w.log.pub ∧ ∀ j ∈ C', r.1 j = some (w.state j) :=
  (sure_falls can _ w C'.nodup_toList (fun j m u => disjoint_left.1 apart ((h.2.1 j).1 u) (mem_toList.1 m))
    (by rwa [h.fallen, length_toList])).mono fun r ⟨f, got⟩ => ⟨⟨fun e u => by
      rw [f.events, List.mem_append, List.mem_map] at u
      exact u.elim (fun ⟨i, _, e⟩ => ⟨i, e.symm⟩) (h.1 e), fun i => by
      have := h.2.1 i
      simp only [Log.Corrupt] at this
      simp [Log.Corrupt, f.events, this, or_comm], by
      have := h.2.2
      simp only [f.events, List.length_append, List.length_map, List.length_reverse, length_toList, card_union_of_disjoint apart]; omega⟩,
      f.state, f.pub, fun j m => got j (mem_toList.2 m)⟩
/-- The corruptions before the change. -/
theorem early_falls {b : ℕ} (can : ∀ w j, #(fallen w) + 1 ≤ b → M.corruptible w j) {C κ a K r} (room : #C ≤ b)
    (e : (falls F T N C.toList).serve M.answer (first F T N κ a K) = pure r) : Only C r.2 ∧ r.2.state = (first F T N κ a K).state ∧
      ∀ j ∈ C, r.1 j = some ((first F T N κ a K).state j) := by
  have := Only.falls (g := fun z => (Query.law z).support_nonempty.some) can (C := ∅) (C' := C) (w := first F T N κ a K)
    ⟨nofun, fun i => ⟨nofun, nofun⟩, le_rfl⟩ (disjoint_empty_left _) (by simpa)
  rw [e, empty_union] at this
  exact ⟨this.1, this.2.1, this.2.2.2⟩
theorem Keyed.opens {κ : Keys} (h : Keyed κ) : Opens κ.table.pk (modq κ.s.1) := by rw [Table.pk, h.2]; exact opens_key _ _ h.1
theorem won : Won := fun S E F T N C C' c d msg apart few => by
  intro A
  have key (test new) (le : ∀ l w f, Unsigned F T N .opened w f → new l w f) : chance S F T N test new A = passes S c d := by
    unfold chance; rw [answer_eq]
    refine (around_chance _ _ _ C c d _ (fun l => (model F T N).forged 4 (new l)) True fun g κ a K z r key e _ => ?_).trans (if_pos trivial)
    obtain ⟨o, -, got⟩ := early_falls can_real (by omega) e
    refine sure_serve_bind.2 ((Only.falls can_real (w := changed F T N d (withParts κ z) r.2) o apart (by omega)).mono fun r' ⟨o', _, pub, got'⟩ => ?_)
    have all : (∀ j ∈ C, (shown r.1 j).isSome) ∧ ∀ j ∈ C', (r'.1 j).isSome :=
      ⟨fun j m => by rw [shown, got j m]; rfl, fun j m => by rw [got' j m]; rfl⟩
    simp only [if_pos all, id_map']
    refine (sure_breaker ..).mono ?_
    rintro _ ⟨e, e'⟩ l; rw [e, e']
    refine Sure.mono (forged_mono (le l _ _) (sure_forged unsigned_down (sure_wins (w := Adaptive.Control.down _ r'.2) (C := C ∪ C') (n := #(C ∪ C'))
      (cmd := fun _ _ _ => False) ⟨pub, by simpa [Adaptive.Control.down, downLog] using o'.2.2, fun i => ?_, fun i run x u => ?_⟩
      (by rwa [card_union_of_disjoint apart]) ⟨_, key.opens⟩ (fun _ _ _ _ _ => id) nofun))) fun _ => (iff_true _).mpr
    · exact ((congrFun (alike (prf := prfOf g)).corrupt i).to_iff.symm).trans (o'.2.1 i)
    · exact o'.idle i run x ((congrFun₃ (alike (prf := prfOf g)).started i run x).mpr u)
  refine ⟨?_, fun mo => key _ _ fun _ _ _ h => by cases mo; exacts [h, Adaptive.Control.later h],
    fun test => key _ _ fun l _ _ h => laterStill (Adaptive.Control.later h) l⟩
  refine few_around fun t r => ?_
  rw [← length_toList]; exact few_falls (m := 0) _ fun _ => ⟨Law.calls_map.2 few_breaker.1, Law.calls_map.2 few_breaker.2⟩
end Graupel.Adaptive.After.Control
