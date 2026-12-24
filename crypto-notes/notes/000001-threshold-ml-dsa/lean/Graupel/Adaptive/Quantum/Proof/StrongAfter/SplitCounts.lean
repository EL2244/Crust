import Graupel.Adaptive.Quantum.Proof.Strong.Split
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Outer
open Common Common.Hop Graupel.Proof
/-! # The strong form after influenced keys: the order of the three counts -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Adaptive.After.Mirror
open Common (avg avg_pure)
open Graupel.Adaptive.After.Order (Le entries_sub)
open Graupel.Adaptive.Strong (Mark pointGoal ReleasedOn)
open Graupel.Adaptive.Strong.Split (Off fixed_point pickedVal eventPoints)
open Graupel.Falls.Mirror (pure_le)
open Graupel.Out (play_le)
open Graupel.Proof.Text (lazy_of_fixed)
open Graupel.Tamper (mm bm)
open Graupel.Tamper.Release (Test Opens Clear Answered)
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
attribute [local irreducible] Tamper.Short
namespace Front

/-! ## A longer record excuses more points -/
section
variable {F T N} {g : (z : Query) → z.Ans} {w : Log (scheme F T N)} {l l' : List Mark} (h : l ⊆ l')
include h
theorem releasedOn {r o a z} (u : ReleasedOn F T N w l r o a z) : ReleasedOn F T N w l' r o a z := by
  obtain ⟨view, v', e, enough, all⟩ := u
  have up {c} (m : Released F T N (l.map (·.1)) w (view, o, v') z c r) : Released F T N (l'.map (·.1)) w (view, o, v') z c r :=
    let ⟨f, run, st, e⟩ := m; ⟨f, run, st, List.map_subset _ h e⟩
  exact ⟨view, v', e, enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))),
    fun c m u => up (all c m u)⟩
theorem picked_sub {k msg} : pickedVal F T N g w l k msg ⊆ pickedVal F T N g w l' k msg := by
  intro z m
  obtain ⟨_, m', u⟩ := List.mem_flatten.1 m
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 m'
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, ?_⟩
  unfold eventPoints at u ⊢
  split at u
  swap; · cases u
  next c run o _ _ =>
  revert u
  rcases Adaptive.Strong.requestOf F T N w c run with _ | ⟨r, rid⟩
  · exact id
  dsimp only [Option.elim]
  cases Adaptive.Strong.bodiesOf F T N w c rid
  · exact id
  intro u
  obtain ⟨a, m, u⟩ := List.mem_filterMap.1 u
  refine List.mem_filterMap.2 ⟨a, m, ?_⟩
  split_ifs at u with p
  exact (if_pos ⟨p.1, p.2.1, p.2.2.1.imp fun _ => releasedOn h, p.2.2.2⟩).trans u
theorem off {a} (u : Off F T N g l' a w) : Off F T N g l a w :=
  ⟨u.1, u.2.imp_left (.imp fun _ v => ⟨v.1, v.2.1, fun m => v.2.2 (picked_sub h m)⟩)⟩
end
attribute [local irreducible] opening in
theorem answered_le (test : Test E) (A : Plays F T N S Many) : forge F T N Answered A ≤ forge F T N test A := by
  rw [forge, forge, success_play, success_play]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  refine play_le g (fun (s t : Play F T N) => ∃ l, s = ⟨t.chosen, t.changed, t.κ, t.g, l⟩ ∧ t.record ⊆ l)
    (opening_le F T N (fun y => ⟨false, false, y.1, y.2, []⟩) (fun y => ⟨false, false, y.1, y.2, []⟩) g _
      fun _ => ⟨_, rfl, List.Subset.refl _⟩) ?_ ?_ A
  · rintro ((x | d) | c) _ ⟨a, b, κ, s, l'⟩ G G' ⟨l, rfl, sub⟩ le
    · cases b
      · erw [answer_early, answer_early, fixed_map, fixed_map, avg_map, avg_map]; exact avg_le_avg fun r _ => le _ _ _ ⟨l, rfl, sub⟩
      · erw [answer_late, answer_late, fixed_map, fixed_map, avg_map, avg_map]
        exact avg_le_avg fun r _ => le _ _ _ ⟨_, rfl, List.append_subset.2 ⟨List.Subset.trans
          (entries_sub F T N (fun _ _ _ _ _ _ => trivial) _ _ _ _) (List.subset_append_left ..), List.Subset.trans sub (List.subset_append_right ..)⟩⟩
    · refine (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ _ ?_) (Eq.symm (avg_pure ..)))
      cases a <;> cases b <;> exact ⟨l, rfl, sub⟩
    · cases a
      · exact (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun y _ =>
          (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ ⟨true, b, withParts κ y, s, l'⟩ ⟨l, rfl, sub⟩) (Eq.symm (avg_pure ..)))) (avg_bind ..).symm)
      · exact (avg_pure ..).trans_le (le_of_le_of_eq (by exact le _ _ _ ⟨l, rfl, sub⟩) (Eq.symm (avg_pure ..)))
  · rintro a _ ⟨_, _, κ, s, l'⟩ ⟨l, rfl, sub⟩
    rw [verdict, verdict, fixed_map, fixed_map, fixed_point, fixed_point, PMF.pure_map, PMF.pure_map]
    exact pure_le (.imp_right (.imp_right (off (List.map_subset _ sub))))

/-! ## The record in the clear -/
theorem le_bind {P : α → Prop} {p : Prog Query Query.Ans α} {f g : α → Prog Query Query.Ans Prop} (h : Leaves P p)
    (e : ∀ a, P a → Le (f a) (g a)) : Le (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact Le.bind (p := sample q) fun b => ih b (h b)
  | ask x k ih => exact Le.bind (p := call x) fun r => ih r (h r)
theorem le_draw (q : PMF α) {f g : α → Prog Query Query.Ans Prop} (e : ∀ a ∈ q.support, Le (f a) (g a)) : Le (.draw q f) (.draw q g) := by
  intro t
  show ((PMF.bind q _).map _) True ≤ ((PMF.bind q _).map _) True
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases m : a ∈ q.support
  · exact mul_le_mul_right (e a m t) _
  · rw [not_not.1 m, zero_mul, zero_mul]
theorem le_never {f : α → Prop} (h : ∀ a, ¬ f a) (p : Prog Query Query.Ans α) (p') : Le (f <$> p) p' := fun t => by
  refine le_of_eq_of_le ?_ zero_le
  rw [lawWith_map, PMF.map_comp, PMF.apply_eq_zero_iff]
  intro m
  obtain ⟨r, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact h r.1 (cast e.symm trivial)
theorem near {f f' : Keys → Prog Query Query.Ans Prop} {bad : Keys → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (same : ∀ κ, ¬ bad κ → Le (f κ) (f' κ))
    (h : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε) :
    (Env.random Query.law).Pr (dealing >>= f) ≤ (Env.random Query.law).Pr (dealing >>= f') + ε := by
  have a := After.near (f := f) (f' := fun κ => if bad κ then f' κ else f κ) h0 (fun κ u _ => by rw [if_neg u]) h
  have e (p : Prog Query Query.Ans Prop) : (Env.random Query.law).Pr p =
      (((lawWith (Env.random Query.law).answer p (fun _ => none)).map Prod.fst) True).toReal :=
    congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)
  refine a.trans (add_le_add_left ?_ ε)
  rw [e, e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Le.bind (fun κ => ?_) _)
  split_ifs with u
  exacts [fun _ => le_rfl, same κ u]
variable (win : List Mark → Goal (scheme F T N) α)
/-- The rest of the game, from the state s. -/
def remains (test : Test E) (p : Prog _ (Reply S F T N) α) (s : Play F T N) : Prog Query Query.Ans Prop :=
  p.serve (answer S F T N test) s >>= fun r => (fun won => r.2.changed ∧ Short r.2.κ ∧ won) <$> win (r.2.record.map (·, none)) r.1 r.2.g
theorem remains_le (p : Prog _ (Reply S F T N) α) : ∀ s l, Agree S F T N s l →
    Le (remains F T N win Clear p s) (remains F T N win Opens p { s with record := l }) := by
  induction p with
  | ret a =>
    rintro s l (⟨-, -, long⟩ | ⟨rfl, -⟩)
    exacts [le_never (fun _ u => long u.2.1) _ _, fun _ => le_rfl]
  | draw q k ih => exact fun s l h => le_draw q fun b _ => ih b s l h
  | ask x k ih =>
    rintro ⟨a, b, κ, g, l₀⟩ l h
    have step {γ : Type} {q : Prog Query Query.Ans γ} {f f'} {P} (e : answer S F T N Clear x ⟨a, b, κ, g, l₀⟩ = f <$> q)
        (e' : answer S F T N Opens x ⟨a, b, κ, g, l⟩ = f' <$> q) (u : Leaves P q) (v : ∀ r, P r → ∃ l', f' r =
          ((f r).1, { (f r).2 with record := l' }) ∧ Agree S F T N (f r).2 l') :
        Le (remains F T N win Clear (.ask x k) ⟨a, b, κ, g, l₀⟩) (remains F T N win Opens (.ask x k) ⟨a, b, κ, g, l⟩) := by
      have w : remains F T N win Clear (.ask x k) ⟨a, b, κ, g, l₀⟩ = _ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e).trans (bm ..))
      have w' : remains F T N win Opens (.ask x k) ⟨a, b, κ, g, l⟩ = _ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e').trans (bm ..))
      rw [w, w']
      refine le_bind u fun r m => ?_
      obtain ⟨l', c, d⟩ := v r m
      rw [c]; exact ih _ _ l' d
    rcases x with (x | d) | c
    · cases b
      · obtain ⟨-, u, -⟩ | ⟨rfl, h⟩ := h
        · cases u
        refine step (answer_early ..) (answer_early ..) (P := fun r => r.2.state = g.state) ?_ fun r m => ⟨_, rfl, .inr ⟨rfl, ?_⟩⟩
        · rcases x with z | _ | _ | ⟨_, x⟩
          exacts [fun _ => rfl, rfl, by simp only [early, Model.answer]; split_ifs <;> rfl, x.elim]
        · exact (if_neg nofun).mpr ⟨m ▸ ((if_neg nofun).mp h).1, ((if_neg nofun).mp h).2⟩
      · obtain dead | ⟨rfl, ch, right, p, h⟩ := h
        · exact step (answer_late ..) (answer_late ..) (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _)
            fun r _ => ⟨_, rfl, .inl dead⟩
        refine step (answer_late ..) (answer_late ..) (stays F T N x g fun i => (h i).2) fun r m =>
          ⟨_, rfl, .inr ⟨?_, ch, right, p, fun i => ⟨(h i).1, m i⟩⟩⟩
        exact congrArg (· ++ _) (same_entries F T N (fun i _ _ _ _ _ e =>
          Tamper.Release.Reading.reads right (h i).1 (h i).2 e) x r.1)
    · by_cases c : a ∧ ¬ b
      swap
      · exact step (q := pure ()) (P := fun _ => True) (f := fun _ => ((), ⟨a, b, κ, g, l₀⟩)) (f' := fun _ => ((), ⟨a, b, κ, g, l⟩))
          (congrArg (fun s => pure ((), s)) (if_neg c)) (congrArg (fun s => pure ((), s)) (if_neg c)) trivial fun _ _ => ⟨l, rfl, h⟩
      refine step (q := pure ()) (P := fun _ => True) (f := fun _ => ((), ⟨a, true, d.moved κ, changed F T N d κ g, l₀⟩))
        (f' := fun _ => ((), ⟨a, true, d.moved κ, changed F T N d κ g, l⟩))
        (congrArg (fun s => pure ((), s)) (if_pos c)) (congrArg (fun s => pure ((), s)) (if_pos c)) trivial fun _ _ => ⟨l, rfl, ?_⟩
      obtain ⟨-, u, -⟩ | ⟨e, h⟩ := h
      · exact (c.2 u).elim
      by_cases ok : Short (d.moved κ)
      swap; · exact .inl ⟨c.1, rfl, ok⟩
      replace h := (if_neg c.2).mp h
      refine .inr ⟨e, c.1, (if_pos c.1).mp h.2 d ok, fun i => ((changed F T N d κ g).state i).1.secrets, fun i => ⟨rfl, ?_⟩⟩
      obtain ⟨p, e⟩ := h.1 i
      simp only [changed]
      erw [e]; exact .start
    · cases a
      swap
      · exact step (q := pure ()) (P := fun _ => True) (f := fun _ => (none, ⟨true, b, κ, g, l₀⟩)) (f' := fun _ => (none, ⟨true, b, κ, g, l⟩))
          rfl rfl trivial fun _ _ => ⟨l, rfl, h⟩
      refine le_draw (S.draw c κ) fun y m => ih _ ⟨true, b, withParts κ y, g, l₀⟩ l ?_
      obtain ⟨u, -⟩ | ⟨e, h⟩ := h
      · cases u
      cases b
      · exact .inr ⟨e, h.1, h.2 c y m⟩
      · cases h.1
theorem clear_le (A : Plays F T N S α) {ε : ℝ} (pos : 0 ≤ ε) (right : Right S E ε) :
    success F T N Clear win A ≤ success F T N Opens win A + ε := by
  let go (test : Test E) (κ : Keys) : Prog Query Query.Ans Prop := do
    let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    remains F T N win test (A (fill 0 κ.table, fun _ => none)) ⟨false, false, κ, ⟨⟨κ.table, []⟩,
      fun i => (⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, []⟩
  have e (test) : success F T N test win A = (Env.random Query.law).Pr (dealing >>= go test) := by
    unfold success opening Tamper.dealer
    simp only [Hop.via_bind, Common.via_sample, Hop.via_pure]
    rfl
  rw [e, e]
  refine near pos (fun κ h => le_draw _ fun a _ => le_draw _ fun K _ => remains_le F T N win _ _ [] (.inr ⟨rfl, ?_⟩)) right
  exact ⟨fun _ => ⟨_, rfl⟩, fun c y m d ok => by_contra fun u => h ⟨c, y, m, d, ok, u⟩⟩
end Front
theorem counts : Counts := fun _ _ F T N A => ⟨Front.answered_le F T N Opens A, fun _ pos right => Front.clear_le F T N _ A pos right⟩
end Graupel.Adaptive.After.Strong
