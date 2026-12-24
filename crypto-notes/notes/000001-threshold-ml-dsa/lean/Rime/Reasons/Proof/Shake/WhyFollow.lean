import Rime.Proof.Shake.MarkMove
import Rime.Reasons.Proof.Explain.All
import Rime.Reasons.Proof.Shake.WhyKeys
import Rime.Reasons.Statement.Shake.Claims
open Common.Hop Rime.Model Rime.Model.Adaptive Rime.Reasons
noncomputable section
namespace Rime.Shake.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Shake.Mk
open Rime.Reasons (Why blankInst Lens val_attempt on_eq bind_congr)
open Rime.Model.Adaptive (twice serve_serve serve_bind serve_map bind_assoc' map_bind' bind_map' map_map')
variable {ρ : Row} {W : World ρ.n} {σ α D : Type} {C : Whole.Coding (signer ρ W)} {S : Coded C.L W.identity.VK σ}
  (G : (z : Hash) → Ans C.L z) (x : Tests)

theorem three_form {g : Control.Table (signer ρ W)} {p i run rs vw e₁ e y} (h : Live.val g (toThree x p i run rs vw e₁ e) = some y) :
    ∃ v u, Live.val g (view vw 2 fun j => .two (e j)) = some v ∧ y.2.2 = .three run rs vw v e₁
      (g (.h (.rho vw fun j => (e j).coin))).1 (g (.h (.rho vw fun j => (e j).coin))).2 u y.1 := by
  simp only [toThree, val_bind, val_H, Option.bind_some, val_ite, val_pure, val_expand, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, v, hv, _, -, _, -, _, -, h⟩ := h
  split at h <;> simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, -, rfl⟩ := h; exact ⟨v, _, hv, rfl⟩
  · obtain ⟨_, -, _, -, rfl⟩ := h; exact ⟨v, _, hv, rfl⟩
theorem next_round {p seed j} {a : Run ρ W σ} {r y} (h : sval C G (round x C S p seed j a r) = some y) :
    Live.val (tab C G) (after p (blankRun a) r y.1) = y.2.map blankRun ∧ ∀ b ∈ y.2, LensRun j b := by
  have three (a e l) (h : sval C G (round x C S p seed j (.other a) (.three e l)) = some y) :
      Live.val (tab C G) (after p (blankRun (.other a)) (.three e l) y.1) = y.2.map blankRun ∧ ∀ b ∈ y.2, LensRun j b := by
    rw [sround_three] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨op, b, rfl, -⟩ := round_three _ _ _ _ _ _ _ _ _ hz
    cases h
    cases a <;> try (cases hz; done)
    have n := Post.of_val (next_three (g := tab C G) x seed j _ _ _ _ _ _ _ _ _ e l) hz
    exact ⟨congrArg (Option.map Run.other) n.same, by rintro _ ⟨⟩; exact n.lens _ rfl⟩
  rcases a with ⟨run, rs, vw, e₁, mine⟩ | a
  · cases r <;> try (cases h; done)
    rw [sround_two] at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
    obtain ⟨v, u, hv, e⟩ := three_form x hz
    refine ⟨?_, by rintro _ ⟨⟩; rw [e]; trivial⟩
    simp only [after, blankRun, val_bind, hv, Option.bind_some, val_H, val_pure, Option.map_some, e, blankInst]
  cases r with
  | three e l => exact three a e l h
  | two e => cases a <;> cases h
  | one e =>
    cases a <;> try (cases h; done)
    rw [sround_one] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨?_, by rintro _ ⟨⟩; trivial⟩
    simp only [after, blankRun, blankInst, val_bind, val_H, Option.bind_some, Mk.val_view, val_pure, Option.map_some,
      (two_of _ _ _ _ _ _ _ _ _ hz).1, first]
  | four e =>
    cases a <;> try (cases h; done)
    rw [sround_four] at h
    obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, nofun⟩
attribute [local irreducible] Key.Post in
theorem post_load {g : Control.Table (signer ρ W)} (P : Public (setting ρ W)) (i s) : Key.Post g (load P i s) fun k => k.i = i := by
  simp only [load]
  repeat' first | exact .pure rfl | apply Key.Post.bind | apply Key.Post.ite | intro _
theorem recovered {p seed j} {r : Rec ρ W σ} {y} (h : sval C G (recover C S p seed j r) = some y) :
    y.1.gid = gidOf (tab C G) p r.V r.pub ∧ y.2.i = j := by
  rw [sval_recover, sval_check] at h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨b, -, hl⟩ := Option.bind_eq_some_iff.1 h'
  cases (Option.ite_none_right_eq_some.1 hk).2
  exact ⟨rfl, Post.of_val (post_load r.pub j (keys b)) hl⟩
theorem tracks (few : ρ.n ≤ 5) (hS : S.Each Drawless) (y : Move ρ W σ) {s : State ρ W σ} (h : Inv s) :
    ∀ r ∈ (fixed G (Shake.answer x C S y s)).support,
    Inv r.2 ∧ (Live.val (tab C G) (track y r.1 (blank s))).getD (blank s) = blank r.2 := by
  have base (y : Model.Move ρ W) (u) (hu : u ∈ (fixed (tab C G) (Model.answer x y s.base)).support)
      (k : u.2.runs = s.base.runs ∧ (s.base.description.isSome → u.2.description.isSome)) :
      Inv (⟨u.2, s.live⟩ : State ρ W σ) ∧ (Live.val (tab C G) ((⟨·, (blank s).live⟩) <$> _root_.Rime.Reasons.track y u.1 (blank s).base)).getD (blank s) =
        blank ⟨u.2, s.live⟩ := by
    obtain ⟨a, b, -⟩ := _root_.Rime.Reasons.tracks (g := tab C G) few x y h.base u hu
    refine ⟨⟨a, fun m c e => ⟨k.2 (h.live m c e).1, k.1 ▸ (h.live m c e).2⟩⟩, ?_⟩
    rw [val_map]
    refine Eq.trans ?_ (congrArg (State.mk · (blank s).live) b)
    show (Option.map _ (Live.val (tab C G) (_root_.Rime.Reasons.track y u.1 (_root_.Rime.Reasons.blank s.base)))).getD _ = _
    cases Live.val (tab C G) (_root_.Rime.Reasons.track y u.1 (_root_.Rime.Reasons.blank s.base)) <;> rfl
  intro r hr
  cases y with
  | name p =>
    rw [Shake.answer, fixed_map, fixed_text, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine base (.name p) u hu ?_
    cases (PMF.mem_support_pure_iff _ _).1 hu
    dsimp only; split
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, id⟩
  | request m q =>
    rw [Shake.answer, fixed_map, fixed_text, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    obtain ⟨-, a, b⟩ := request_keeps x m q s.base u hu
    exact base (.request m q) u hu ⟨b, fun c => a ▸ c⟩
  | ack j gid =>
    have : r.2 = s := by
      refine Caps.fixed_leaves G (P := fun r => r.2 = s) ?_ r hr
      simp only [Shake.answer]; split
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
      · rfl
    exact ⟨this ▸ h, this ▸ rfl⟩
  | start j =>
    obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
    simp only [track, blank, _root_.Rime.Reasons.blank, val_bind, val_test]
    rcases params with _ | p
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, by simp⟩
    simp only [Shake.answer] at hr
    split at hr
    · next c =>
      rw [Hop.fixed_bind, fixed_round1, PMF.bind_map, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, ho, hr⟩ := hr
      obtain ⟨_, rfl, run, rs, e, rfl⟩ := gives_round1 p _ j o ho
      cases (PMF.mem_support_pure_iff _ _).1 hr
      refine ⟨⟨⟨h.base.label, List.forall_mem_append.2 ⟨h.base.lens, List.forall_mem_singleton.2 nofun⟩⟩, fun m a e => ⟨rfl, ?_⟩⟩, ?_⟩
      · by_cases k : m = runs.length
        · subst k
          cases (update_self ..).symm.trans e
          exact ⟨j, none, List.getElem?_concat_length, c, trivial⟩
        · obtain ⟨-, i, u, b, d⟩ := h.live m a ((update_of_ne k ..).symm.trans e)
          exact ⟨i, u, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1).trans b, d⟩
      · simp only [Option.isSome_some, true_and, if_pos c, Option.bind_some, val_pure, Option.getD_some, List.map_append, List.map_cons,
          List.map_nil, List.length_map]
        exact congrArg (State.mk _) (comp_update (Option.map blankRun) live runs.length (some (.other (.one run rs e)))).symm
    · next c => cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, by simp [c]⟩
  | recover j q =>
    obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
    simp only [track, blank, _root_.Rime.Reasons.blank]
    rcases params with _ | p
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl⟩
    simp only [Shake.answer] at hr
    split at hr
    · rw [Hop.fixed_bind, fixed_of_noDraw G (still_recover C p _ j hS q), PMF.pure_bind] at hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      refine ⟨⟨⟨h.base.label, h.base.lens⟩, h.live⟩, ?_⟩
      have u := fun y => recovered (S := S) G (p := p) (seed := seed j) (j := j) (r := q) (y := y)
      rw [sval] at u
      rcases e : ev G (recover C S p (seed j) j q).run with _ | y
      · simp [val_test]
      · obtain ⟨a, b⟩ := u y e
        simp [val_test, val_named, a, b]
    · cases (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨h, by simp [val_test]⟩
  | deliver m q =>
    obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
    simp only [track, blank, _root_.Rime.Reasons.blank, List.getElem?_map, val_bind, val_need, val_test]
    simp only [Shake.answer] at hr
    rcases params with _ | p
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl⟩
    rcases e : runs[m]? with _ | ⟨j, u⟩ <;> rw [e] at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, by simp⟩
    rcases e' : live m with _ | a <;> rw [e'] at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, by simp⟩
    dsimp only at hr
    rw [Hop.fixed_bind, fixed_of_noDraw G (still_round C x p _ j hS a q), PMF.pure_bind] at hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    have u := fun y => next_round (S := S) G x (p := p) (seed := seed j) (j := j) (a := a) (r := q) (y := y)
    rw [sval] at u
    generalize ev G (round x C S p (seed j) j a q).run = o at u ⊢
    refine ⟨⟨h.base, fun k b c => ⟨rfl, ?_⟩⟩, ?_⟩
    · by_cases d : k = m
      · subst d
        obtain ⟨y, f, w⟩ := Option.bind_eq_some_iff.1 ((update_self k (o.bind (·.2)) live).symm.trans c)
        obtain ⟨-, i, v, t, n, -⟩ := h.live k a e'
        cases e.symm.trans t
        exact ⟨_, _, e, n, (u y f).2 b w⟩
      · exact (h.live k b ((update_of_ne d ..).symm.trans c)).2
    · simp only [Option.map_some, Option.isSome_some, if_true, Option.bind_some, val_attempt, val_pure, Option.getD_some, val_bind, val_need]
      refine congrArg (State.mk _) (Eq.trans ?_ (comp_update (Option.map blankRun) live m _).symm)
      rcases o with _ | y
      · rfl
      · simp only [Option.map_some, Option.bind_some, (u y rfl).1]; rfl
theorem opens : ∀ y ∈ (fixed G (opening C S)).support, Inv y.2 ∧ blank y.2 = opened y.1 :=
  Caps.fixed_leaves G (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    ⟨⟨⟨nofun, nofun⟩, nofun⟩, rfl⟩)

theorem serve_here (τ : Tell ρ W σ C.L D) (p : Code C.L α) (t : State ρ W σ) :
    (here p).serve (host x C S τ) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem joint_move (τ : Tell ρ W σ C.L ShownValues) (y : Move ρ W σ) (e s : State ρ W σ) :
    twice (explains C S) (host x C S τ) (.inr y) (e, s) = answer x C S τ y s >>= fun r =>
      (if refuses y r.1.1 then (whyFrom C S r.1.2 y e).run else pure none) >>= fun w =>
        (fun s' => ((r.1.1, w), s'.getD e, r.2)) <$> (up C (track y r.1.1 e)).run := by
  show _ <$> (answer x C S τ y s >>= fun r => Prog.serve _ _ r.2) = _
  rw [bind_map']
  refine congrArg _ (funext fun r => ?_)
  show _ <$> Prog.serve (host x C S τ) ((if refuses y r.1.1 then here (whyFrom C S r.1.2 y e).run else pure none) >>= fun w =>
    (fun s' => ((r.1.1, w), s'.getD e)) <$> here (up C (track y r.1.1 e)).run) r.2 = _
  rw [serve_bind, bind_map']
  split
  · simp only [serve_here, Adaptive.serve_map, map_bind', map_map']
  · show _ <$> Prog.serve _ _ r.2 = _
    rw [Adaptive.serve_map, serve_here, map_map', map_map']; rfl
theorem follows : Follows := fun ρ hρ W σ C S hS x α last A => by
  have few : ρ.n ≤ 5 := (allowed_sizes ρ hρ).1.2.2
  have : ∀ z, Countable (Ans C.L z) := fun z => by cases z <;> infer_instance
  have joint : (Game.on (law C.L) (opening C S) (host x C S (Shown.shows x C S)) last).chance (explain C S A) =
      (Game.on (law C.L) ((fun y => (y.1, opened y.1, y.2)) <$> opening C S) (twice (explains C S) (host x C S (Shown.shows x C S)))
        fun a u => last a u.2).chance A := by
    rw [chance_on, chance_on]
    congr 2
    unfold play explain
    simp only [map_bind', map_map', Adaptive.serve_map, serve_serve]
  rw [joint]
  refine on_eq (law C.L) (fun s => (blank s, s)) Inv (fun G => ?_) (fun G y s inv => ?_) (fun _ _ => by rfl) A
  · rw [fixed_map]
    exact ⟨Reasons.bind_congr fun y m => by simp only [comp_apply, (opens G y m).2], fun y m => (opens G y m).1⟩
  rcases y with o | y
  · refine ⟨(PMF.pure_map (fun y : Ans C.L o × State ρ W σ => (y.1, blank y.2, y.2)) (G o, s)).symm, fun r m => ?_⟩
    cases (PMF.mem_support_pure_iff _ _).1 m; exact inv
  have told : fixed G (host x C S (reasons C S) (.inr y) s) = _ := fixed_told G x (reasons C S) (still_why hS) y s
  refine ⟨?_, fun r m => ?_⟩
  · rw [told, joint_move, Hop.fixed_bind, fixed_told G x _ (still_shows hS x), PMF.bind_map, PMF.map_comp, PMF.map]
    refine Reasons.bind_congr fun r m => ?_
    obtain ⟨-, next⟩ := tracks G x few hS y inv r m
    have at' : fixed G (up C (track y r.1 (blank s))).run = .pure (Live.val (tab C G) (track y r.1 (blank s))) :=
      (fixed_of_noDraw G (Still.up (sure_track ..))).trans (congrArg _ (sval_up ..))
    simp only [comp_apply, Hop.fixed_bind, fixed_map, at', PMF.pure_map, next]
    split
    · rw [fixed_of_noDraw G (still_whyFrom hS ..), PMF.pure_bind]
      exact congrArg (fun w => PMF.pure ((r.1, w), blank r.2, r.2)) (why_from G x y inv)
    · exact PMF.pure_bind ..
  · rw [told, PMF.mem_support_map_iff] at m
    obtain ⟨r, m, rfl⟩ := m
    exact (tracks G x few hS y inv r m).1
end Rime.Shake.Reasons
