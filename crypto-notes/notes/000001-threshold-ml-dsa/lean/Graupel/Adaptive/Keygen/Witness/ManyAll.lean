import Graupel.Adaptive.Keygen.Witness.ManySpec
import Graupel.Adaptive.Keygen.Witness.NetAll
import Graupel.Adaptive.Keygen.Proof.Many.Splits
/-! # Many key generations: the witnesses -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many.Control
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Whole.Mirror (with_left map_same)
open Net (Base World Tables tables later)
open Plays (Real)
open scoped ENNReal
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}

/-! ## The first session -/
variable (loads c n) in
/-- The answers of the game, where the first session starts from the state a. -/
def first (s : Crs (Base N)) (a : Real T N D F) : (x : Move T N F) → Stand T N D F → Net.Code N (x.Ans T N D F × Stand T N D F)
  | .pass d, (w, L, S) => if (d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d) ∧ S = [] then
      pure (some (replay L a).1, w, L, S ++ [(d, entered (w.rows s d) (replay L a).2)]) else plainly loads c n s (.pass d) (w, L, S)
  | x, u => plainly loads c n s x u
theorem first_eq (s) (p : Prog (Move T N F) (Move.Ans T N D F) (ℕ × Forgery types)) (φ) :
    mean (lawWith (under (ro (tables N)) (plainly loads c n s)) p (start, fun _ => none)) φ = mean (Real.law T N D F) fun a =>
      mean (lawWith (under (ro (tables N)) (first loads c n s a)) p (start, fun _ => none)) φ := by
  have same (a x) (u : Stand T N D F) (q : ∀ d, x = .pass d → ¬ ((d ∉ u.2.2.map (·.1) ∧ u.1.Tagged u.2.1.toFinset .final d) ∧ u.2.2 = [])) :
      first loads c n s a x u = plainly loads c n s x u := by
    cases x <;> first | rfl | exact if_neg (q _ rfl)
  refine early _ _ (fun a => under (ro (tables N)) (first loads c n s a)) (fun u => u.1.2.2 ≠ []) ?_ ?_ ..
  · refine fun x u q => ⟨fun a => congrArg (fun p => PMF.map _ (lawWith _ p _)) (same a x _ fun _ _ e => q e.2), fun r hr e => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases (plainly_moves hy).2.2 with f | ⟨_, -, f⟩ <;> rw [show y.1.2.2.2 = [] from e] at f
    exacts [q (List.map_eq_nil_iff.1 f.symm), List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) f.symm]
  · rintro x ⟨⟨w, L, S⟩, X⟩
    by_cases q : ∃ d, x = .pass d ∧ (d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d) ∧ S = []
    swap
    · exact .inl fun a => congrArg (fun p => PMF.map _ (lawWith _ p _)) (same a x _ fun d e f => q ⟨d, e, f⟩)
    obtain ⟨d, rfl, q⟩ := q
    have e (a) : under (ro (tables N)) (first loads c n s a) (.pass d) ((w, L, S), X) =
        .pure (some (replay L a).1, (w, L, S ++ [(d, entered (w.rows s d) (replay L a).2)]), X) := by
      simp only [under, first, if_pos q]; exact PMF.pure_map ..
    refine .inr ⟨?_, fun a r hr => ?_⟩
    · simp only [e]
      rw [under, plainly_pass, if_pos q.1, Net.split X]
      refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) ((Net.law_later ..).trans
        (congrArg (PMF.map _) (law_opening ..)))))).trans ?_
      exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
    · rw [e, PMF.mem_support_pure_iff] at hr
      exact hr ▸ List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
/-- The network is the same but for the flag, no party has fallen, and the first session is the later game of Network. -/
def Twin (a₀ : Real T N D F) (u : (World N × Real T N D F) × Tables N) (v : Stand T N D F × Tables N) : Prop :=
  v.2 = u.2 ∧ v.1.1 = { u.1.1 with passed := false } ∧ v.1.2.1 = [] ∧ fallen T N F u.1.2.2.2.1 = ∅ ∧
    if u.1.1.passed then ∃ d, v.1.2.2[0]? = some (d, u.1.2) else v.1.2.2 = [] ∧ u.1.2 = a₀ ∧ ∀ j, a₀.2.1.round j = 21
theorem run_unmarked {Q α σ τ : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q) → τ → PMF (R x × τ)} {o : Q → Bool}
    {Rel : σ → τ → Prop} (step : ∀ x s t, o x = false → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (H x s) (H' x t))
    (p : Prog Q R α) (u : Law.Calls o p 0) {s t} (e : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith H p s) (lawWith H' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, e⟩
  | draw l k ih => exact Keygen.Whole.Mirror.bind_same l fun b hb => ih b (u b hb) e
  | ask x k ih =>
    have := (step x s t (by simpa using u.1) e).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (k₂ := 1) (ε₂ := 0)
      (f := fun r => lawWith H (k r.1) r.2) (f' := fun r => lawWith H' (k r.1) r.2) fun r r' q => q.1 ▸ ih r.1 (by simpa using u.2 r.1) q.2
    rw [one_mul, add_zero] at this; exact this
def unflag (w : World N) : World N := { w with passed := false }
theorem engine_flag (s C y) (w : World N) (X : Tables N) :
    let g := Net.engine N n C (fun e d => (call (Sum.inr (e, Net.root d)) : Net.Code N _)) (fun j i w => sample (Net.begin N s j i w))
      (fun j i r x a w => sample (Net.goes N j i r x a w)) y
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.2 = r.2 ∧ r'.1.2 = unflag r.1.2 ∧ r.1.2.passed = w.passed) 1 0
      (lawWith (ro (tables N)) (g w) X) (lawWith (ro (tables N)) (g (unflag w)) X) := by
  have settle (w : World N) (j i d p X) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r'.2 = r.2 ∧ r'.1.2 = unflag r.1.2 ∧ r.1.2.passed = w.passed) 1 0
      (lawWith (ro (tables N)) (sample (w.settle j i d p)) X) (lawWith (ro (tables N)) (sample ((unflag w).settle j i d p)) X) := by
    rw [lawWith_sample, lawWith_sample, Net.settle_eq, Net.settle_eq, PMF.map_comp, PMF.map_comp]
    refine map_same _ ?_
    rintro ⟨(_ | k) | ⟨v, k⟩, l⟩ - <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rcases y with j | ⟨j, i, r, held⟩ <;> simp only [Net.engine]
  · refine Eq.mpr (congrArg (fun p => Coupled _ 1 0 _ (lawWith _ p _)) (ite_congr (b := j.party ∉ C ∧ _) (c := j.party ∉ C ∧ (w.runs j).length < n)
      rfl (fun _ => rfl) fun _ => rfl)) ?_
    split_ifs
    exacts [settle (w.fresh j) _ _ _ _ _, Coupled.pure ⟨rfl, rfl, rfl, rfl⟩]
  rw [show (unflag w).runs = w.runs from rfl]
  rcases Option.filter _ (w.runs j)[i]? with _ | a
  · exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
  simp only [Option.elim_some]
  rcases a.wait with _ | y
  · exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
  simp only [Option.elim_some]
  by_cases q : w.Takes C j i a.dg y.1 r
  · rw [if_pos q, if_pos (show (unflag w).Takes C j i a.dg y.1 r from q), lawWith_seq, lawWith_seq]
    exact Keygen.Whole.Mirror.bind_same _ fun x _ => settle w _ _ _ _ _
  · rw [if_neg q, if_neg (show ¬ (unflag w).Takes C j i a.dg y.1 r from q)]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl⟩
theorem twin_step (s) (a₀ : Real T N D F) (x : Net.Move T N F) (u v) (calm : isFall T N F x = false) (e : Twin a₀ u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Twin a₀ r.2 r'.2) 1 0 (under (ro (tables N)) (Net.plainly loads c n s) x u)
      (lawWith (under (ro (tables N)) (first loads c n s a₀)) (lifted T N D F x) v) := by
  obtain ⟨⟨w, a⟩, X⟩ := u
  obtain ⟨⟨_, _, S⟩, _⟩ := v
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, none, now⟩ := e
  dsimp only at none now
  have keep {X} : Twin a₀ ((w, a), X) (({ w with passed := false }, [], S), X) := ⟨rfl, rfl, rfl, none, now⟩
  have oracle (z : Ask) (p : Keygen.Code z.Ans) (e : p = call z) : Coupled (fun r r' => r.1 = r'.1 ∧ Twin a₀ r.2 r'.2) 1 0
      ((lawWith (ro (tables N)) ((fun r => (r.1, w, r.2)) <$> later N ((·, a) <$> p)) X).map fun r => (r.1.1, r.1.2, r.2))
      (lawWith (under (ro (tables N)) (first loads c n s a₀)) (move T N D F (.ask z)) (({ w with passed := false }, [], S), X)) := by
    subst e
    rw [move, lawWith_call, under, show first loads c n s a₀ (.ask z) _ = _ from plainly_ask .., later, later, via_map, Functor.map_map,
      lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    exact map_same _ fun r _ => ⟨rfl, keep⟩
  have inside (y : Call T N F) (q : ∀ i, y ≠ .fall i) (f : Option (y.Ans T N D F) → y.Ans T N D F) (some : ∀ r, f (some r) = r)
      (idle : (∀ j, a.2.1.round j = 21) → Plays.real loads c y a = pure (f Option.none, a)) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Twin a₀ r.2 r'.2) 1 0 (under (ro (tables N)) (Net.plainly loads c n s) (.base y) ((w, a), X))
        (lawWith (under (ro (tables N)) (first loads c n s a₀)) (f <$> move T N D F (.within 0 y)) (({ w with passed := false }, [], S), X)) := by
    rw [lawWith_map, move, lawWith_call, under, under, Net.plainly_base, show first loads c n s a₀ (.within 0 y) _ = _ from plainly_within ..]
    split_ifs at now with b
    · obtain ⟨d, run⟩ := now
      rw [run, Option.filter_some, if_pos (decide_eq_true q), Option.elim_some, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp,
        PMF.map_comp, Net.split X, Net.law_later, PMF.map_comp, PMF.map_comp]
      refine map_same _ fun r hr => ⟨(some _).symm, rfl, rfl, rfl, (real_still q hr).trans none, ?_⟩
      exact (if_pos b).mpr ⟨d, List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1⟩
    · obtain ⟨rfl, rfl, waits⟩ := now
      rw [idle waits]
      refine Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) ((PMF.map_comp ..).trans (PMF.pure_map ..))) (Coupled.pure ⟨rfl, keep⟩)
  have go (y) : Coupled (fun r r' => r.1 = r'.1 ∧ Twin a₀ r.2 r'.2) 1 0
      ((lawWith (ro (tables N)) ((fun r => (r.1, r.2, a)) <$> Net.engine N n (fallen T N F a.2.2.1)
        (fun e d => (call (Sum.inr (e, Net.root d)) : Net.Code N _)) (fun j i w => sample (Net.begin N s j i w))
        (fun j i r x a w => sample (Net.goes N j i r x a w)) y w) X).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (ro (tables N)) ((fun r => (r.1, r.2, [], S)) <$> Net.engine N n ∅
        (fun e d => (call (Sum.inr (e, Net.root d)) : Net.Code N _)) (fun j i w => sample (Net.begin N s j i w))
        (fun j i r x a w => sample (Net.goes N j i r x a w)) y (unflag w)) X).map fun r => (r.1.1, r.1.2, r.2)) := by
    rw [none, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((engine_flag s ∅ y w X).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨e₁, e₂, e₃, e₄⟩
    exact ⟨e₁, e₂, e₃, rfl, none, by show ite (r.1.2.passed = true) _ _; rw [e₄]; exact now⟩
  rcases x with ((z | ⟨i, r, y⟩ | i | ⟨_, y⟩) | z | ⟨i, r, O, pad⟩ | i) | j | ⟨j, i, r, cells⟩ | ⟨e, d⟩ | d | j
  · have e : Plays.real loads c (.move (.oracle z)) a = (·, a) <$> call (Sum.inl z) := (if_pos trivial).trans rfl
    rw [under, Net.plainly_base, e]
    exact oracle (.inl z) _ rfl
  · exact inside (.move (.step i r y)) nofun _ (fun _ => rfl) fun waits => if_neg (by simp [Open, waits])
  · exact inside (.move (.corrupt i)) nofun _ (fun _ => rfl) fun _ => if_neg id
  · exact y.elim
  · have e : Plays.real loads c (.stream z) a = (·, a) <$> call (Sum.inr z) := rfl
    rw [under, Net.plainly_base, e]
    exact oracle (.inr z) _ rfl
  · refine inside (.reply i r O pad) nofun _ (fun r => by cases r <;> rfl) fun waits => ?_
    obtain ⟨ω, s', g, l⟩ := a
    rw [Plays.real, Plays.answer_reply, Plays.step_none O (by rw [show s'.round i = 21 from waits i]; cases r <;> rfl)]
    split_ifs <;> rfl
  · cases calm
  · exact (lawWith_call ..).symm ▸ go (.inl j)
  · exact (lawWith_call ..).symm ▸ go (.inr (j, i, r, cells))
  · rw [lifted, move, lawWith_call, under, under, Net.plainly_coin, show first loads c n s a₀ (.coin e d) _ = _ from plainly_coin .., none]
    by_cases q : Net.Opens e ∧ w.Opened ∅ e d
    · rw [if_pos q, if_pos (by exact q), lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
      exact map_same _ fun r _ => ⟨rfl, keep⟩
    · rw [if_neg q, if_neg (by exact q)]
      exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) (PMF.pure_map ..)) (Coupled.pure ⟨rfl, keep⟩)
  · rw [lifted, lawWith_map, move, lawWith_call, under, under, Net.plainly_pass, none, first]
    by_cases b : w.passed
    · rw [if_pos b] at now
      obtain ⟨d', run⟩ := now
      rw [if_neg fun q => q.1 b, if_neg fun q => by simp [q.2] at run, PMF.map_comp]
      refine Eq.mpr (congrArg (Coupled _ 1 0 · _) (PMF.pure_map ..)) ?_
      rw [plainly_pass]
      split_ifs
      swap
      · exact Eq.mpr (congrArg (Coupled _ 1 0 _) (PMF.pure_map ..)) (Coupled.pure ⟨rfl, keep⟩)
      rw [Net.split X]
      refine Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.map_const (Real.law T N D F) _).symm ((congrArg (PMF.map _) ((lawWith_map ..).trans
        (congrArg (PMF.map _) ((Net.law_later ..).trans (congrArg (PMF.map _) (law_opening ..)))))).trans
        ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))))) (map_same _ fun y _ => ⟨rfl, rfl, rfl, rfl, none, ?_⟩)
      exact (if_pos b).mpr ⟨d', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 run).1).trans run⟩
    · rw [if_neg b] at now
      obtain ⟨rfl, rfl, waits⟩ := now
      by_cases q : w.Tagged ∅ .final d
      · rw [if_pos ⟨b, q⟩, if_pos ⟨⟨nofun, q⟩, rfl⟩]
        exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) ((PMF.map_comp ..).trans (PMF.pure_map ..)))
          (Coupled.pure ⟨rfl, rfl, rfl, rfl, none, (if_pos rfl).mpr ⟨d, rfl⟩⟩)
      · rw [if_neg fun u => q u.2, if_neg fun u => q u.1.2, plainly_pass, if_neg fun u => q u.2]
        exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) ((PMF.map_comp ..).trans (PMF.pure_map ..))) (Coupled.pure ⟨rfl, keep⟩)
  · rw [lifted, move, lawWith_call, under, under, Net.plainly_tape, none]
    exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) (PMF.pure_map ..)) (Coupled.pure ⟨rfl, keep⟩)
theorem holds : Holds := fun T N loads D E F c n A calm => by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ forge T N loads D F c n _ from Env.pr_nonneg ..), Net.forge_eq, forge_eq]
  refine mean_mono _ fun s _ => ?_
  rw [first_eq]
  refine mean_mono _ fun a ha => ?_
  have waits (j) : a.2.1.round j = 21 := by
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    rw [(PMF.mem_support_pure_iff ..).1 ha]; rfl
  have handle : a.2.1.handle = none := by
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨_, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    rw [(PMF.mem_support_pure_iff ..).1 ha]; rfl
  have run := run_unmarked (twin_step (loads := loads) (c := c) (n := n) s a) (A s) (calm s) (s := ((.empty N, a), fun _ => none))
    (t := (start, fun _ => none)) ⟨rfl, rfl, rfl, Plays.fallen_start ha, (if_neg nofun).mpr ⟨rfl, rfl, waits⟩⟩
  rw [mean_lawWith_serve, embedded, mean_lawWith_map, lawWith_via]
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, ⟨w, u⟩, X⟩ ⟨_, ⟨w', L, S⟩, _⟩ ⟨⟨⟩, ⟨⟩, -, -, -, now⟩
  dsimp only at now ⊢
  split_ifs at now
  · obtain ⟨d, e⟩ := now
    refine le_of_eq ?_
    show _ = mean (lawWith _ (S[0]?.elim _ _) _) _
    rw [e]; rfl
  · obtain ⟨-, rfl, -⟩ := now
    refine le_of_eq_of_le ?_ zero_le
    rw [Net.split X]
    refine (Net.verdicts_merge f u _ _).trans ?_
    refine (congrArg (mean · _) (lawWith_map ..)).trans ((mean_map ..).trans ((congrArg _ (funext fun r => ind_neg fun q => ?_)).trans (mean_const ..)))
    simp [handle] at q

/-! ## The relay makes no fall -/
section
open Net.Control
variable (T N D F) in
abbrev Calm {α : Type} (p : Player T N D F α) : Prop := p.Calls (isFall T N F) 0
theorem Calm.then {α β : Type} {p : Player T N D F α} {f : α → Player T N D F β} (a : Calm T N D F p) (b : ∀ x, Calm T N D F (f x)) :
    Calm T N D F (p >>= f) := Prog.Calls.bind (a := 0) (b := 0) a b
theorem calm_forging (msg s) : Calm T N D F (Net.Control.forging T N D F ∅ 0 msg s) := by
  have round (L S z i) : Calm T N D F (round T N D F L S z i) := by
    unfold Net.Control.round
    refine Calm.then ?_ fun _ => Calm.then (each_free fun j => .ite (.map (.sample _ _)) (.ite (.map (calls_free rfl)) (.pure ..))) fun _ => .pure ..
    cases opens i
    exacts [.pure .., calls_free rfl]
  have one (O ι v r) : Calm T N D F (deliver T N D F O ι v r) := by
    unfold deliver
    refine Calm.then (each_free fun i => calls_free rfl) fun _ => Calm.then ?_ fun _ => Prog.Calls.pure ..
    refine (Prog.Calls.via (k := 0) ?_ (Keygen.Whole.Relay.Rates.take_calls ..)).mono (Nat.zero_mul _).le
    rintro (z | z) <;> exact calls_move (Nat.zero_le _)
  unfold Net.Control.forging
  refine Calm.then (.map (each_free fun j => calls_free rfl)) fun _ => Calm.then (calls_fold (round _ _) _ _) fun _ =>
    Calm.then (.map (each_free fun j => (if_pos (notMem_empty j)).symm ▸ .pure ..)) fun _ => Calm.then (calls_fold (round _ _) _ _) fun _ =>
    Calm.then (calls_free rfl) fun _ => Calm.then ?_ fun _ => ?_
  · unfold closing
    iterate 9 refine (one ..).then fun _ => ?_
    exact (one ..).map
  · exact Calm.then (calls_free rfl) fun _ => Calm.then (calls_free rfl) fun _ => Calm.then (calls_free rfl) fun _ =>
      Calm.then (calls_free rfl) fun _ => Prog.Calls.pure ..
end
theorem won : Won := fun T N D E F c n two room most one msg =>
  (Net.Control.claims.1 T N D E F c n two room most one ∅ 0 msg (by simp; omega) (Nat.zero_le _)).1.trans_le
    (holds T N _ D E F c n _ fun s => (calm_forging msg s).law)
theorem reaches : Reaches := fun T N loads D E F c n s w L S i q all => by
  refine ⟨_, _, (plainly_fall s w L S i).trans (congrArg pure (if_pos q)), List.length_map .., fun a m => ?_, fun u m => ?_⟩
  · obtain ⟨u, m', rfl⟩ := List.mem_map.1 m
    rw [fell, if_pos ⟨q.1, by rw [all u m']; exact (Nat.add_le_add_right (List.toFinset_card_le L) 1).trans_lt q.2.2,
      by rw [all u m']; exact mt List.mem_toFinset.1 q.2.1⟩]
    rfl
  · obtain ⟨u, m', rfl⟩ := List.mem_map.1 m
    rw [fell_fallen (all u m') q]
    simp
theorem claims : Claims := ⟨holds, won, reaches⟩
end Graupel.Adaptive.Keygen.Many.Control
