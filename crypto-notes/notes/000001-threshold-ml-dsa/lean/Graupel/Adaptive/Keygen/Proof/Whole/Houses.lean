import Graupel.Adaptive.Keygen.Statement.Houses
import Graupel.Adaptive.Keygen.Proof.Committees.Splits
import Graupel.Adaptive.Keygen.Proof.Whole.KeyGames
/-! # Many committees on real messages: a win is a win in the game of one committee -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Houses
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Whole.Mirror (map_same of_left)
open Net (Seat Base)
open RoundsKeyed (Stays stays)
open Committees (law_keeps mean_filled reading_filled)
open scoped ENNReal
set_option exponentiation.threshold 600
set_option linter.unusedSectionVars false

theorem mean_apiece : ∀ {K : ℕ} {α : Fin K → Type} (p : (k : Fin K) → PMF (α k)) (k : Fin K) (φ : ((k : Fin K) → α k) → ℝ≥0∞),
    mean (apiece p) φ = mean (p k) fun a => mean (apiece p) fun f => φ (update f k a)
  | 0, _, _, k, _ => k.elim0
  | K + 1, α, p, k, φ => by
    simp only [apiece, bind, pure, mean_bind, mean_pure]
    cases k using Fin.cases with
    | zero => simp only [Fin.update_cons_zero, mean_const]
    | succ k =>
      simp only [← Fin.cons_update]
      exact (mean_congr _ fun a _ => mean_apiece _ k _).trans (mean_comm ..)
theorem serve_same {X Y α σ : Type} {R : X → Type} {R' : Y → Type} {G : X → Prop} {P} {p : Prog X R α} (h : Keyed.Keeps G P p)
    {g g' : (x : X) → σ → Prog Y R' (R x × σ)} (e : ∀ x s, G x → g x s = g' x s) (s) : p.serve g s = p.serve g' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih => exact congrArg₂ Prog.bind (e x s h.1) (funext fun r => ih r.1 (h.2 _) r.2)

/-! ## One committee -/
section
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} (d : Drawn n κ N) (s : Crs (Base N))
variable (loads Q) in
def handler : (y : ManyRounds.Move T (RoundsKeyed.joint J (2 * n)) F ⊕ Made.Side κ N) → SessionsKeyed.Stage T J (2 * n) F →
    Cells κ N (Two (ManyRounds.Move.Ans T _ F) (Made.Side.Ans κ) y × SessionsKeyed.Stage T J (2 * n) F)
  | .inl y, v => raised J n κ d (SessionsKeyed.inner T J _ loads F n Q s y v)
  | .inr (.inl z), v => (·, v) <$> call (Sum.inl (Sum.inr (Sum.inr z))) | .inr (.inr z), v => (·, v) <$> call (Sum.inr z)
variable (loads Q) in
/-- One call in the game of Whole. -/
def tight (x : Entire.Call T J F n κ) (u : Inside T J F n) : Cells κ N (x.Ans × Inside T J F n) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Entire.answer T J F n κ d.1 d.2.2 x u.1).serve (handler loads Q d s) u.2
abbrev listed (u : Inside T J F n) : List Party := u.2.1.2.2.1
theorem no_fall {x : Entire.Call T J F n κ} (nf : ∀ j, x ≠ .fall j) (u) :
    Keyed.Keeps (fun y => ∀ i, y ≠ .inl (.fall i)) (fun _ => True) (Entire.answer T J F n κ d.1 d.2.2 x u) := by
  obtain ⟨b, w⟩ := u
  cases x with
  | fall j => exact absurd rfl (nf j)
  | move x =>
    rcases x with ⟨a, x | x | x | ⟨i, _ | _⟩ | x | x | _⟩ | _ | _ | (_ | _ | _ | ⟨j, i, _⟩ | _ | _ | _ | _ | _) <;>
      first | trivial | exact ⟨nofun, fun _ => trivial⟩ | skip
    simp only [Entire.answer, Entire.named]
    cases w j i
    exacts [trivial, ⟨nofun, fun _ => trivial⟩]
  | pair | tag => exact Keyed.Keeps.map (P := fun _ => True) (.ite (fun _ => trivial) fun _ => ⟨nofun, fun _ => trivial⟩) fun _ _ => trivial
  | own | half => exact ⟨nofun, fun _ => trivial⟩
  | hand => exact .ite (fun _ => trivial) fun _ => Keyed.Keeps.bind (P := fun _ => True) (Keyed.Keeps.each fun _ => .ite (fun _ => trivial)
      fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩) fun _ _ => trivial
theorem step_eq {x : Entire.Call T J F n κ} (nf : ∀ j, x ≠ .fall j) (u) : step T J loads F n Q κ d s x u = tight loads Q d s x u :=
  congrArg _ (serve_same (no_fall d nf _) (by
    rintro (y | z | z) v g
    · cases y <;> first | rfl | exact absurd rfl (g _)
    all_goals rfl) _)
def felled (j : Seat N) (u : Inside T J F n) : (Entire.Call.fall j : Entire.Call T J F n κ).Ans × Inside T J F n :=
  (some (u.2.1.2.2.2.map fun y => ManyRounds.shown j.party y.2, d.2.2 j.party, (d.1.1 j).2, fun i p => (d.1.2 (j, i, p)).2),
    ({ u.1.1 with fallen := insert j.party u.1.1.fallen }, u.1.2), ({ u.2.1.1 with fallen := insert j.party u.2.1.1.fallen }, u.2.1.2.1,
      j.party :: listed u, u.2.1.2.2.2.map fun y => (y.1, ManyRounds.fell j.party y.2)), u.2.2)
theorem step_fall (j u) : step T J loads F n Q κ d s (.fall j) u =
    pure (if j.party.val < N ∧ j.party ∉ listed u then felled d j u else (none, u)) := by
  obtain ⟨⟨b, w⟩, ⟨a, e, L, l⟩, z⟩ := u
  simp only [step, Entire.answer, serve_map, serve_call, loose]
  split_ifs <;> rfl
theorem tight_fall (j) (u : Inside T J F n) : tight loads Q d s (.fall j) u = pure (if Many.Falls T N (listed u) j.party then felled d j u else (none, u)) := by
  obtain ⟨⟨b, w⟩, v⟩ := u
  simp only [tight, Entire.answer, serve_map, serve_call, handler, RoundsKeyed.Sessions.inner_fall]
  split_ifs <;> rfl
theorem inner_still {m} {y : ManyRounds.Move T (RoundsKeyed.joint J m) F} (nf : ∀ i, y ≠ .fall i) (v) :
    Stays (fun _ => True) (fun r => r.2.1.2.2.1 = v.1.2.2.1) (SessionsKeyed.inner T J m loads F n Q s y v) := by
  have any {α X : Type} {R : X → Type} (p : Prog X R α) : Stays (fun _ => True) (fun _ => True) p := stays (Keyed.keeps_all p)
  let G (x : ManyRounds.Among T (RoundsKeyed.joint J m) F ⊕ Rounds.Below (RoundsKeyed.joint J m)) : Prop := ∀ i, x ≠ .inl (.fall i)
  have far {α : Type} (p) : Stays G (fun _ : α => True) (Prog.via (Entire.across T (RoundsKeyed.joint J m) F) p) :=
    (any p).via fun x _ => by cases x; exacts [trivial, ⟨nofun, fun _ => trivial⟩]
  have top : Stays G (fun _ => True) (ManyRounds.ownMoves T _ F n s y v.1.1) := by
    rcases y with ⟨a, x⟩ | i | ⟨j, i, t⟩ | x
    · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _ <;> first | exact ⟨nofun, fun _ => trivial⟩ | skip
      simp only [ManyRounds.ownMoves, ManyRounds.moves]
      cases v.1.1.went i a
      exacts [trivial, ⟨nofun, fun _ => trivial⟩]
    · exact absurd rfl (nf i)
    · simp only [ManyRounds.ownMoves, ManyRounds.moves]
      rcases Option.bind _ _ with _ | ⟨y, k, a⟩
      · trivial
      refine .ite (fun _ => trivial) fun _ => Stays.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => trivial) fun _ => ⟨nofun, fun _ => trivial⟩
      rw [Entire.own_tested]; exact far _
    · by_cases e : Entire.Early x
      · rw [ManyRounds.ownMoves, Entire.early_moves _ _ _ e, Entire.own_moves s e]; exact (far _).map fun _ _ => trivial
      · cases x <;> first | trivial | exact absurd trivial e
  rw [RoundsKeyed.Sessions.inner_eq]
  refine (((top.serve (G' := fun _ => True) (I := fun w => w.2.1 = v.1.2.2.1) (fun x w g q => ?_) rfl).serve (G' := fun _ => True)
    (I := fun _ => True) (fun _ _ _ _ => any _) trivial)).map fun _ e => e.1.2
  obtain ⟨a, L, l⟩ := w
  rcases x with (⟨b, x⟩ | i | b | _) | z
  · refine Stays.via (G := fun _ => True) (.ite (fun _ => (any _).map fun _ _ => q) fun _ => ?_) fun _ _ => any _
    cases Option.filter _ _
    exacts [q, (any _).map fun _ _ => q]
  exacts [absurd rfl (g i), q, q, (any _).map fun _ _ => q]
theorem tight_still {x : Entire.Call T J F n κ} (nf : ∀ j, x ≠ .fall j) (u) :
    Stays (fun _ => True) (fun r => listed r.2 = listed u) (tight loads Q d s x u) := by
  have any {α X : Type} {R : X → Type} (p : Prog X R α) : Stays (fun _ => True) (fun _ => True) p := stays (Keyed.keeps_all p)
  refine ((stays (no_fall d nf _)).serve (I := fun v => v.1.2.2.1 = listed u) (fun y v g q => ?_) rfl).map fun _ e => e.2
  rcases y with y | z | z
  · exact ((inner_still s (fun i e => g i (by rw [e])) v).mono fun _ e => e.trans q).via fun _ _ => any _
  all_goals exact (any _).map fun _ _ => q
abbrev ν (κ : Capsule K₀) (N : ℕ) := laws (RoundsKeyed.Cell.law (N := N)) fun _ : K₀ × Made.Label κ N => unif Key
abbrev joined (t : Answers) (τ : Kept κ N) := merge (merge t τ.2) τ.1
omit d s in
theorem law_kept {α : Type} (p : Cells κ N α) (t τ) : lawWith (ro (ν κ N)) p (joined t τ) =
    (lawWith (ro dist) (kept κ p τ) t).map fun r => (r.1.1, joined r.2 r.1.2) := by
  rw [law_keeps]
  erw [law_keeps RoundsKeyed.Cell.law]
  rw [kept, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem tight_ask (z u) : (asking T J F n κ z).serve (tight loads Q d s) u = (·, u) <$> call (Sum.inl (Sum.inl z)) := by
  obtain ⟨⟨b, w⟩, ⟨a, e, L, l⟩, y⟩ := u
  cases z <;> simp only [asking, serve_map, serve_call, tight, Entire.answer, Entire.named, SessionsKeyed.moving, handler,
    RoundsKeyed.Sessions.inner_eq, ManyRounds.ownMoves, ManyRounds.moves, ManyRounds.below, ManyRounds.halls, ManyRounds.Shared,
    RoundsKeyed.cells_pot, Functor.map_map]
  · erw [if_pos trivial, Wire.answer, if_pos trivial]; rfl
  · erw [if_pos trivial]; rfl
theorem law_under {X Y α σ τ : Type} {R : X → Type} {R' : Y → Type} (g : (y : Y) → τ → PMF (R' y × τ)) (k : (x : X) → σ → Prog Y R' (R x × σ))
    (p : Prog X R α) (v t) : lawWith (under g k) p (v, t) = (lawWith g (p.serve k v) t).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [lawWith_serve, PMF.map_comp]; exact (PMF.map_id _).symm
theorem law_asks {α : Type} (p : Keygen.Code α) (v : Inside T J F n) (t τ) : lawWith (under (ro (ν κ N)) (tight loads Q d s))
    (p.via (asking T J F n κ)) (v, joined t τ) = (lawWith (ro dist) p t).map fun r => (r.1, v, joined r.2 τ) := by
  rw [lawWith_via]
  refine (lawWith_abs (h := ro dist) (fun t => (v, joined t τ)) (fun y t => ?_) p t).symm
  rw [law_under, tight_ask, law_kept, show kept κ ((·, v) <$> call (Sum.inl (Sum.inl y))) τ = (fun a => ((a, v), τ)) <$> call y from rfl,
    lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
  rfl
variable (c) in
def closing (f : Rounds.Nonces N × Forgery types) (u : Inside T J F n) : Cells κ N Prop :=
  raised J n κ d ((ManyRounds.won T _ F c f u.2.1.2).via fun y => call (Sum.inl y))
omit d s in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws SessionsKeyed.inner Entire.answer ManyRounds.won in
theorem entire_eq (A : Entire.Adversary T J F n κ) : .ofReal (Entire.forge T J loads F c n Q κ A) = mean (Drawn.law n κ N) fun d =>
    mean (stringP (Base N)) fun s => mean (lawWith (under (ro (ν κ N)) (tight loads Q d s)) (A (s, fun j => (d.1.1 j).1, fun x => (d.1.2 x).1))
      ((Hall.start T J F n κ).1, fun _ => none)) fun r => mean (lawWith (ro (ν κ N)) (closing c d r.1 r.2.1) r.2.2) fun y => ind y.1 := by
  rw [Entire.forge, Env.ofReal_pr, Env.law_true]
  refine Eq.trans ?_ (by simp only [Drawn.law, bind, pure, mean_bind, mean_pure]; rfl)
  refine (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (mean_congr _ fun a _ => (mean_lawWith_sample_seq ..).trans (mean_congr _ fun K _ => ?_)))
  unfold SessionsKeyed.played
  refine Eq.trans (congrArg (fun p => mean (lawWith (ro (ν κ N)) p fun _ => none) fun r => ind r.1)
    ((via_bind ..).trans (congrArg (· >>= _) (RoundsKeyed.via_draws ..)))) ((Net.mean_draws ..).trans ?_)
  rw [lawM_string]
  refine mean_congr _ fun s _ => Eq.trans (congrArg (fun p => mean (lawWith (ro (ν κ N)) p fun _ => none) fun r => ind r.1)
    (show _ = (A (s, fun j => (a.1 j).1, fun x => (a.2 x).1)).serve (tight loads Q (a, K) s) (Hall.start T J F n κ).1 >>=
      fun r => closing c (a, K) r.1 r.2 from ?_)) ((mean_lawWith_seq ..).trans (mean_lawWith_serve ..))
  rw [via_bind, serve_map, serve_serve_pair, Functor.map_map, via_map, bind_map_left, via_serve]
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext₂ fun x u => ?_)) (funext fun r => ?_)
  · rw [via_map, via_serve, tight]
    refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ ?_)
    rintro (x | z | z) v
    · exact (via_via ..).trans (congrArg (Prog.via · _) (funext fun z => via_call ..))
    all_goals exact (via_map ..).trans (congrArg _ (via_call ..))
  · exact (via_via ..).trans (congrArg (Prog.via · _) (funext fun z => via_call ..))
omit s in
theorem step_cases (s) (x) {u : Inside T J F n} (few : (listed u).length < T) : (step T J loads F n Q κ d s x u = tight loads Q d s x u ∧
    Stays (fun _ => True) (fun r => (listed r.2).length < T) (tight loads Q d s x u)) ∨
      Stays (fun _ => True) (fun r => T ≤ (listed r.2).length) (step T J loads F n Q κ d s x u) := by
  by_cases e : ∃ j, x = .fall j
  swap
  · exact .inl ⟨step_eq d s (fun j q => e ⟨j, q⟩) u, (tight_still d s (fun j q => e ⟨j, q⟩) u).mono fun _ q => q ▸ few⟩
  obtain ⟨j, rfl⟩ := e
  rw [step_fall, tight_fall]
  by_cases q : j.party.val < N ∧ j.party ∉ listed u
  · by_cases l : (listed u).length + 1 < T
    · rw [if_pos q, if_pos ⟨q.1, q.2, l⟩]; exact .inl ⟨rfl, l⟩
    · rw [if_pos q]; exact .inr (not_lt.1 l)
  · rw [if_neg q, if_neg fun f => q ⟨f.1, f.2.1⟩]; exact .inl ⟨rfl, few⟩
theorem step_grows (x) (u : Inside T J F n) : Stays (fun _ => True) (fun r => (listed u).length ≤ (listed r.2).length)
    (step T J loads F n Q κ d s x u) := by
  by_cases e : ∃ j, x = .fall j
  · obtain ⟨j, rfl⟩ := e
    rw [step_fall]; split_ifs; exacts [Nat.le_succ _, le_rfl]
  · rw [step_eq d s fun j q => e ⟨j, q⟩]; exact (tight_still d s (fun j q => e ⟨j, q⟩) u).mono fun _ q => q ▸ le_rfl
omit d s in
theorem mem_kept {α : Type} {P : α → Prop} {p : Cells κ N α} (h : Stays (fun _ => True) P p) {τ t r}
    (hr : r ∈ (lawWith (ro dist) (kept κ p τ) t).support) : P r.1.1 :=
  h.mem (r.1.1, joined r.2 r.1.2) ((congrArg (_ ∈ PMF.support ·) (law_kept p t τ)).mpr ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩))
end

/-! ## The two games -/
variable {K : ℕ} {T N : Fin K → ℕ} {J : (k : Fin K) → Rounds.Joint (N k)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {c : Count} {n Q : ℕ} {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} {k : Fin K} (d d' : (k : Fin K) → Drawn n κ (N k))
  (z : Crs (Base 128))
def Lost (k : Fin K) (u : Halls T N J F n κ × Answers) : Prop := T k ≤ (listed (u.1 k).1).length
def Alike (u : Halls T N J F n κ × Answers) (v : Halls T N J F n κ × Inside (T k) (J k) F n ×
    Tab (Two (RoundsKeyed.Cell.Ans (N := N k)) fun _ : K₀ × Made.Label κ (N k) => Key)) : Prop :=
  (∀ j ≠ k, u.1 j = v.1 j) ∧ (u.1 k).1 = v.2.1 ∧ v.2.2 = joined u.2 (u.1 k).2 ∧ (listed v.2.1).length < T k
theorem near_eq (j x) (u : Halls T N J F n κ) (t : Answers) : under (ro dist) (answer T N J loads F n Q κ d z) ⟨j, x⟩ (u, t) =
    (lawWith (ro dist) (kept κ (step (T j) (J j) loads F n Q κ (d j) (Committees.reading _ z) x (u j).1) (u j).2) t).map
      fun r => (r.1.1.1, update u j (r.1.1.2, r.1.2), r.2) := (congrArg (PMF.map _) (lawWith_map ..)).trans (PMF.map_comp ..)
theorem stays_lost (x u) (lost : Lost k u) : ∀ r ∈ (under (ro dist) (answer T N J loads F n Q κ d z) x u).support, Lost k r.2 := fun r hr => by
  obtain ⟨j, x⟩ := x
  obtain ⟨u, t⟩ := u
  rw [near_eq] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  unfold Lost; dsimp only
  by_cases e : k = j
  · subst e; rw [update_self]; exact lost.trans (mem_kept (step_grows ..) hy)
  · rw [update_of_ne e]; exact lost
variable (loads Q) in
abbrev far (k : Fin K) := under (under (ro (ν κ (N k))) (tight (T := T k) (J := J k) (F := F) loads Q (d k) (Committees.reading _ z)))
  (serving T N J loads F n Q κ k d' z)
theorem both (same : ∀ j ≠ k, d j = d' j) (x u v) (e : Alike u v) : Coupled (fun r r' => Lost k r.2 ∨ r.1 = r'.1 ∧ Alike r.2 r'.2) 1 0
    (under (ro dist) (answer T N J loads F n Q κ d z) x u) (far loads Q d d' z k x v) := by
  obtain ⟨u, t⟩ := u
  obtain ⟨u', v, X⟩ := v
  obtain ⟨others, e₁, e₂, few⟩ := e
  obtain ⟨j, x⟩ := x
  dsimp only at others e₁ e₂ few
  subst e₁ e₂
  rw [near_eq]
  by_cases e : j = k
  · subst e
    rcases step_cases (loads := loads) (Q := Q) (d j) (Committees.reading _ z) x few with ⟨q, q'⟩ | q
    · rw [q, far, under, show serving T N J loads F n Q κ j d' z ⟨j, x⟩ u' = (·, u') <$> call x from dif_pos rfl, lawWith_map, lawWith_call,
        under, law_kept, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine map_same _ fun r hr => .inr ⟨rfl, fun i ne => (update_of_ne ne ..).trans (others i ne), ?_, ?_, mem_kept q' hr⟩
      · exact congrArg Prod.fst (update_self j _ u)
      · exact congrArg (fun y : Hall _ _ F n κ => joined r.2 y.2) (update_self j (r.1.1.2, r.1.2) u).symm
    · refine of_left _ fun a ha _ => .inl ?_
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      unfold Lost; dsimp only
      rw [update_self]; exact mem_kept q hr
  · rw [far, under, show serving T N J loads F n Q κ k d' z ⟨j, x⟩ u' = (answer T N J loads F n Q κ d' z ⟨j, x⟩ u').via _ from dif_neg e,
      law_asks, answer, lawWith_map, PMF.map_comp, PMF.map_comp, ← others j e, ← same j e]
    refine map_same _ fun r _ => .inr ⟨rfl, fun i ne => ?_, ?_, ?_, few⟩
    · show update u j _ i = update u' j _ i
      by_cases q : i = j
      · subst q; rw [update_self, update_self]
      · rw [update_of_ne q, update_of_ne q, others i ne]
    · exact congrArg Prod.fst (update_of_ne (Ne.symm e) _ u)
    · exact congrArg (fun y : Hall _ _ F n κ => joined r.2 y.2) (update_of_ne (Ne.symm e) (r.1.1.2, r.1.2) u).symm
variable (c) in
def verdict (f : (k : Fin K) × Rounds.Nonces (N k) × Forgery types) (u : Halls T N J F n κ × Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) (kept κ (closing c (d f.1) f.2 (u.1 f.1).1) (u.1 f.1).2) u.2) fun r => ind ((listed (u.1 f.1).1).length < T f.1 ∧ r.1.1)
variable (A : Adversary T N J F n κ)
variable (loads Q) in
def run := lawWith (under (ro dist) (answer T N J loads F n Q κ d z)) (A (z, shown N n κ d)) (fun _ => .start .., fun _ => none)
omit d d' z in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws answer kept in
theorem forge_eq : .ofReal (forge T N J loads F c n Q κ A) = mean (apiece fun k => Drawn.law n κ (N k)) fun d => mean (stringP (Base 128)) fun z =>
    mean (run loads Q d z A) fun r => verdict c d r.1 r.2 := by
  rw [forge, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans ((mean_lawWith_sample_seq ..).trans (mean_congr _ fun d _ => (Net.mean_draws ..).trans ?_))
  rw [lawM_string]
  exact mean_congr _ fun z _ => (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans (mean_congr _ fun r _ => mean_lawWith_map ..))
def named (k : Fin K) (f : (k : Fin K) × Rounds.Nonces (N k) × Forgery types) : Rounds.Nonces (N k) × Forgery types :=
  (if e : f.1 = k then e ▸ f.2.1 else default, f.2.2)
theorem share_le (same : ∀ j ≠ k, d j = d' j) (pos : 0 < T k) : (mean (run loads Q d z A) fun r => ind (r.1.1 = k) * verdict c d r.1 r.2) ≤
    mean (lawWith (far loads Q d d' z k) (A (z, shown N n κ d)) (fun _ => .start .., (Hall.start _ _ F n κ).1, fun _ => none)) fun r =>
      mean (lawWith (ro (ν κ (N k))) (closing c (d k) (named k r.1) r.2.2.1) r.2.2.2) fun y => ind y.1 := by
  have go := Keygen.Whole.Mirror.run (stays_lost (k := k) d z) (both (loads := loads) (Q := Q) d d' z same) (A (z, shown N n κ d))
    (s := (fun _ => .start .., fun _ => none)) (t := (fun _ => .start .., (Hall.start _ _ F n κ).1, fun _ => none))
    ⟨fun _ _ => rfl, rfl, (merge_none.symm.trans (congrArg (merge · _) merge_none.symm)), pos⟩
  refine (go _ _ (fun _ => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => ind_le_one _)) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨⟨j, f⟩, u, t⟩ ⟨f', u', v, X⟩ e
  by_cases q : j = k
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  subst q
  rw [ind_pos rfl, one_mul]
  obtain e | ⟨rfl, -, rfl, rfl, -⟩ := e
  · exact le_of_eq_of_le ((mean_congr _ fun y _ => ind_neg fun l => l.1.not_ge e).trans (mean_const ..)) zero_le
  refine (mean_mono _ fun y _ => ind_mono And.right).trans_eq ?_
  dsimp only
  rw [law_kept, mean_map, show named j ⟨j, f⟩ = f from Prod.ext (dif_pos rfl) rfl]
omit d d' z in
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws serving tight closing in
theorem layer_eq (l : N k ≤ 128) : .ofReal (Entire.forge (T k) (J k) loads F c n Q κ (layer T N J loads F n Q κ k A)) =
    mean (Drawn.law n κ (N k)) fun a => mean (apiece fun k => Drawn.law n κ (N k)) fun d' => mean (stringP (Base 128)) fun z =>
      mean (lawWith (far loads Q (update d' k a) d' z k) (A (z, shown N n κ (update d' k a))) (fun _ => .start .., (Hall.start _ _ F n κ).1, fun _ => none))
        fun r => mean (lawWith (ro (ν κ (N k))) (closing c (update d' k a k) (named k r.1) r.2.2.1) r.2.2.2) fun y => ind y.1 := by
  rw [entire_eq]
  refine mean_congr _ fun a _ => Eq.trans ?_ (mean_congr _ fun d' _ => (mean_filled l _).symm)
  refine Eq.trans (mean_congr _ fun s _ => (mean_lawWith_sample_seq ..).trans (mean_congr _ fun d' _ => (Net.mean_draws ..).trans ?_)) (mean_comm ..)
  rw [lawM_string]
  refine mean_congr _ fun z _ => ?_
  have pub : shown N n κ (update d' k a) = update (shown N n κ d') k (fun j => (a.1.1 j).1, fun x => (a.1.2 x).1) := funext fun j => by
    by_cases e : j = k
    · subst e; simp only [shown, update_self]
    · simp only [shown, update_of_ne e]
  rw [far, update_self, reading_filled l, pub, mean_lawWith_seq, mean_lawWith_serve]
  exact mean_congr _ fun r _ => mean_pure ..
omit d d' z A in
theorem splits : Splits := fun K T N J loads E F c n Q K₀ _ _ κ A fit => by
  have nonneg (k) : 0 ≤ Entire.forge (T k) (J k) loads F c n Q κ (layer T N J loads F n Q κ k A) := Env.pr_nonneg ..
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun k _ => nonneg k), ENNReal.ofReal_sum_of_nonneg fun k _ => nonneg k, forge_eq]
  refine le_trans ?_ (sum_le_sum fun k _ => ((mean_apiece (fun k => Drawn.law n κ (N k)) k fun d => mean (stringP (Base 128)) fun z => mean (run loads Q d z A) fun r =>
    ind (r.1.1 = k) * verdict c d r.1 r.2).trans_le (mean_mono _ fun a _ => mean_mono _ fun d' _ => mean_mono _ fun z _ =>
      share_le _ d' z A (fun j e => update_of_ne e ..) (zero_lt_two.trans_le (fit k).1))).trans_eq (layer_eq A (fit k).2.2).symm)
  simp only [← mean_sum]
  refine mean_mono _ fun d _ => mean_mono _ fun z _ => mean_mono _ fun r _ => ?_
  exact le_trans (by rw [ind_pos rfl, one_mul]) (single_le_sum (f := fun k => ind (r.1.1 = k) * verdict c d r.1 r.2)
    (fun _ _ => zero_le) (mem_univ r.1.1))
end Graupel.Adaptive.Keygen.Houses
