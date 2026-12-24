import Rime.Proof.Game.CapsBase
import Rime.Proof.Game.KeyB
import Rime.Proof.KeyGeneration.ShellRunList
import Rime.Reasons.Proof.Explain.Keys
import Rime.Reasons.Proof.Explain.Only
open Common.Hop Rime.Masked Rime.Model
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control
open Rime.Model.Key (Post)
variable {ρ : Row} {W : World ρ.n} {α β : Type} {g : Control.Table (Model.signer ρ W)}

theorem post_val {u : Y (Model.signer ρ W) α} (h : Sure u) : Post g u fun a => Live.val g u = some a := fun o ho y hy => by
  rw [fixed_of_noDraw g h, PMF.mem_support_pure_iff] at ho
  exact ho.symm.trans hy
theorem post_test (b : Prop) : Post g (test b) fun _ => b := fun o ho y hy => (val_test_some g b y).1 (post_val (Sure.test b) o ho y hy)
theorem Post.of_val {u : Y (Model.signer ρ W) α} {P : α → Prop} (h : Post g u P) {a} (e : Live.val g u = some a) : P a := h _ (ev_mem g _) a e
theorem mapM_at {ι : Type} {l : List ι} {f : ι → Y (Model.signer ρ W) α} {v} (h : Live.val g (l.mapM f) = some v) (d : α) :
    v = l.map (fun a => (Live.val g (f a)).getD d) ∧ ∀ a ∈ l, Live.val g (f a) = some ((Live.val g (f a)).getD d) := by
  rw [val_mapM'] at h
  exact (Keygen.Shell.On.mapM_each d h).symm

structure Next (g : Control.Table (Model.signer ρ W)) (p : Description (Model.setting ρ W)) (i : Party (Model.setting ρ W)) (a : Run (Model.setting ρ W)) (r : Reply (Model.setting ρ W))
    (y : Model.Message ρ W × Option (Run (Model.setting ρ W))) : Prop where
  same : Live.val g (after p (blankInst a) r y.1) = y.2.map blankInst
  lens : ∀ a' ∈ y.2, Lens i a'
  only : Only (after p (blankInst a) r y.1)
section
attribute [local irreducible] Post
variable (few : ρ.n ≤ 5) (x : Tests) {p : Description (Model.setting ρ W)} (h : p.name.length < 256) (seed : Key) (i : Party (Model.setting ρ W))
theorem post_round1 : Post g (round1 p seed i) fun y => ∃ e run rs, y = (.one e, .one run rs e) := by
  unfold round1
  repeat' first | exact .pure ⟨_, _, _, rfl⟩ | apply Post.bind | intro _
include few h
theorem next_one (run rs mine e) : Post g (Model.round x p seed i (.one run rs mine) (.one e)) (Next g p i (.one run rs mine) (.one e)) := by
  simp only [Model.round]
  refine Post.H ((post_test _).after fun _ t => ?_)
  have rest : Post g (do
      let vw₁ ← view (g (.h (.description p))) 1 fun j => .one (e j)
      let m : SecondEntry (Model.setting ρ W) := ⟨(W.kem.gen (← H (.draw run vw₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
      let s ← Model.identitySign seed "round" (← H (.round vw₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw run vw₁ .sig))
      pure (.two (m, s), some (.two run rs vw₁ e (m, s)))) (Next g p i (.one run rs mine) (.one e)) := by
    refine (post_val (sure_view ..)).after fun v hv => ?_
    iterate 6 refine Post.bind fun _ => ?_
    refine .pure ⟨by simp only [after, blankInst, val_bind, val_H, Option.bind_some, hv, val_pure]; rfl, by rintro _ ⟨⟩; trivial, ?_⟩
    exact (Only.H (x := .description _) h).bind fun _ => (only_view few _ (by omega) (es := fun j => .one (e j)) fun j =>
      (t.2 j).trans_lt (Whole.above_len few j)).bind fun _ => .pure _
  exact .ite (.bind fun _ => rest) rest
omit h in
theorem next_two (run rs v e₁ mine e) :
    Post g (Model.round x p seed i (.two run rs v e₁ mine) (.two e)) (Next g p i (.two run rs v e₁ mine) (.two e)) := by
  simp only [Model.round]
  iterate 5 refine Post.bind fun _ => ?_
  refine (post_val (sure_view ..)).after fun v₂ hv => Post.H ?_
  have last (m l u) : Next g p i (.two run rs v e₁ mine) (.two e) (.three m l, some (.three run rs v v₂ e₁
      (g (.h (.rho v fun j => (e j).1.coin))).1 (g (.h (.rho v fun j => (e j).1.coin))).2 u m)) :=
    ⟨by simp only [after, blankInst, val_bind, val_H, Option.bind_some, hv, val_pure]; rfl, by rintro _ ⟨⟩; trivial,
      (only_view few _ (by omega) (es := fun j => .two (e j).1) fun _ => trivial).bind fun _ => (Only.H (x := .rho ..) trivial).bind fun _ => .pure _⟩
  repeat' first | exact .pure (last ..) | apply Post.bind | apply Post.ite | intro _
omit few h in
theorem next_three (run rs v v₂ e₁ rho sid u mine e parcel) : Post g (Model.round x p seed i (.three run rs v v₂ e₁ rho sid u mine) (.three e parcel))
    (Next g p i (.three run rs v v₂ e₁ rho sid u mine) (.three e parcel)) := by
  simp only [Model.round]
  refine Post.bind fun pid => (post_test _).after fun _ t => Post.bind fun dk => (post_val ?_).after fun got hg => Post.bind fun v₃ => ?_
  · repeat' first | exact Sure.H _ | exact Sure.test _ | exact Sure.pure _ | apply Sure.bind | apply Sure.mapM | intro _
  have last (op) : Next g p i (.three run rs v v₂ e₁ rho sid u mine) (.three e parcel) (.four op, some (.four run rs v₂ v₃ rho sid e
      (fun j => (got[j.val]?.map (·.2)).getD (u j)) (fun j => (got[j.val]?.map (·.1)).getD []) op)) := by
    refine ⟨rfl, ?_, .pure _⟩
    rintro _ ⟨⟩ j m
    obtain ⟨rfl, a⟩ := mapM_at hg ([], 0)
    have b := a j m
    beta_reduce
    rw [Keygen.Shell.On.below_idx, if_pos (Keygen.Shell.On.mem_below.1 m)]
    generalize Option.getD _ (([] : List Key), (0 : Dig)) = y at b ⊢
    simp only [val_bind, val_H, Option.bind_some, Option.bind_eq_some_iff, val_pure, Option.some.injEq] at b
    obtain ⟨_, -, _, -, rfl⟩ := b
    have : (sent j i).length ≤ (Model.setting ρ W).width := len_filter (len_led j)
    simp only [Option.map_some, Option.getD_some, hide, List.length_zipWith, List.length_ofFn, t.2.1 j m]
    dsimp only [Model.setting] at *; omega
  exact .ite (.bind fun _ => .pure (last _)) (.bind fun _ => .pure (last _))
omit few h in
theorem next_four (run rs v v' rho sid e₃ ps got mine e) : Post g (Model.round x p seed i (.four run rs v v' rho sid e₃ ps got mine) (.four e))
    (Next g p i (.four run rs v v' rho sid e₃ ps got mine) (.four e)) := by
  simp only [Model.round]
  repeat' first | exact .pure ⟨rfl, nofun, .failure⟩ | apply Post.bind | intro _
theorem next_round (a r) : Post g (Model.round x p seed i a r) (Next g p i a r) := by
  cases a <;> cases r <;> first
    | exact .failure | exact next_one few x h .. | exact next_two few .. | exact next_three .. | exact next_four ..
omit few h in
theorem post_recover (r) : Post g (recover p seed i r) fun y =>
    y.1.gid = g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))) ∧ y.2.i = i ∧
    ∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 := by
  have a : Post g (check p r) fun k => k.gid = g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))) ∧
      ∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 :=
    (post_test _).after fun _ t => Post.H (Post.H (Post.H (.bind fun _ => .bind fun _ => .pure ⟨rfl, fun j => (t j).1⟩)))
  have b (s) : Post g (load r.publicValues i s) fun k => k.i = i := by
    simp only [load]
    repeat' first | exact .pure rfl | apply Post.bind | apply Post.ite | intro _
  exact a.after fun _ u => .bind fun _ => (b _).after fun _ v => .pure ⟨u.1, v, u.2⟩
end

theorem session_stored (k : Group (Model.setting ρ W)) (a : Share (Model.setting ρ W)) (y : Masked.Req ρ W) (s : Store ρ W) :
    Leaves (fun r => blankStore r.2.1 = stored a.i y r.1 (blankStore s)) (session k a y s) := by
  have up {γ δ : Type} (f : γ → δ) (u : Dig → γ) (hd c) : (fun h => f (update u hd c h)) = update (fun h => f (u h)) hd (f c) :=
    comp_update f u hd c
  cases y with
  | offer => exact leaves_bind (leaves_true _) fun _ _ => rfl
  | commit hd salt =>
    simp only [session]
    split
    · refine leaves_bind (leaves_true _) fun v _ => ?_
      split
      · refine leaves_bind (leaves_true _) fun hd' _ => ?_
        show blankStore _ = _
        simp only [blankStore, stored, Option.elim_some, up (Option.map fun _ => bare), Option.map_some]
      · rfl
    · next c =>
      show blankStore s = _
      simp only [blankStore, stored, Option.elim_none, ← Bool.eq_false_iff.2 c, update_eq_self]
  | reveal hd S cms sum ctx msg =>
    simp only [session]
    split
    · split
      · next c =>
        split
        · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
          show blankStore _ = _
          simp only [blankStore, stored, if_pos c, up (Option.map fun _ => bare), Option.map_none, Option.isSome_some, if_true]
          exact congrArg _ (up (Option.map fun y : Masked.Values ρ × Session ρ W => (bare, (⟨y.2.S, [], 0, y.2.commits, 0⟩ : Session ρ W))) ..)
        · show blankStore _ = _
          simp only [blankStore, stored, if_pos c, up (Option.map fun _ => bare), Option.map_none, Option.isSome_none, Bool.false_eq_true,
            if_false]
      · next c => show blankStore s = _; rw [stored, if_neg c]
    · next e =>
      show blankStore s = _
      rw [stored]
      split
      · have : (blankStore s).committed hd = none := by simp only [blankStore, e, Option.map_none]
        simp only [← this, update_eq_self, Option.isSome_none, Bool.false_eq_true, if_false]
      · rfl
  | sign hd sd =>
    have gone : blankStore { s with revealed := update s.revealed hd none } = stored a.i (.sign hd sd) none (blankStore s) :=
      congrArg _ (up (Option.map fun y : Masked.Values ρ × Session ρ W => (bare, (⟨y.2.S, [], 0, y.2.commits, 0⟩ : Session ρ W))) ..)
    simp only [session]
    split
    · refine leaves_bind (leaves_true _) fun _ _ => ?_
      split
      · refine leaves_bind (leaves_true _) fun _ _ => ?_
        split
        · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => gone
        · exact gone
      · exact gone
    · next e => refine Eq.trans ?_ gone; rw [← e, update_eq_self]

theorem tracks (few : ρ.n ≤ 5) (x : Tests) (y : Move ρ W) {s : Model.State ρ W} (h : Inv s) : ∀ r ∈ (fixed g (Model.answer x y s)).support,
    Inv r.2 ∧ (Live.val g (track y r.1 (blank s))).getD (blank s) = blank r.2 ∧ Only (track y r.1 (blank s)) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  intro r hr
  cases y with
  | name p =>
    cases (PMF.mem_support_pure_iff _ _).1 hr
    refine ⟨?_, ?_, (Only.test _).bind fun _ => .pure _⟩
    · dsimp only; split
      · next c => exact ⟨by rintro _ ⟨⟩; exact c.2.1, h.lens⟩
      · exact h
    · simp only [track, blank, val_bind, val_test]; split <;> rfl
  | start j =>
    refine (fun u : _ ∧ _ => ⟨u.1, u.2, (Only.test _).bind fun _ => .pure _⟩) ?_
    simp only [track, blank, val_bind, val_test]
    rcases params with _ | p
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, by simp⟩
    simp only [Model.answer] at hr
    split at hr
    · next c =>
      rw [Live.fixed_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, ho, hr⟩ := hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      have u := post_round1 (g := g) (p := p) (seed j) j o ho
      refine ⟨⟨h.label, List.forall_mem_append.2 ⟨h.lens, List.forall_mem_singleton.2 fun a m => ?_⟩⟩, ?_⟩
      · obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 m
        obtain ⟨_, _, _, rfl⟩ := u y e; trivial
      · simp only [Option.isSome_some, true_and, if_pos c, Option.bind_some, val_pure, Option.getD_some, List.map_append, List.map_cons,
          List.map_nil]
        rcases o with _ | y
        · rfl
        · obtain ⟨_, _, _, rfl⟩ := u y rfl; rfl
    · next c => cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, by simp [c]⟩
  | deliver m q =>
    simp only [track, blank, List.getElem?_map]
    simp only [Model.answer] at hr
    rcases params with _ | p
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl, .failure⟩
    rcases e : runs[m]? with _ | ⟨j, _ | a⟩ <;> rw [e] at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl, .failure⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl, .failure⟩
    dsimp only at hr
    rw [Live.fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨o, ho, hr⟩ := hr
    cases (PMF.mem_support_pure_iff _ _).1 hr
    have u := next_round (g := g) few x (h.label p rfl) (seed j) j a q o ho
    refine ⟨⟨h.label, fun y m => (List.mem_or_eq_of_mem_set m).elim (h.lens y) ?_⟩, ?_, ?_⟩
    · rintro rfl b v
      obtain ⟨y, e, w⟩ := Option.bind_eq_some_iff.1 v; exact (u y e).lens b w
    · simp only [Option.map_some, val_bind, val_need, Option.bind_some, val_attempt, val_pure, Option.getD_some, List.map_set]
      rcases o with _ | y
      · rfl
      · simp only [Option.map_some, Option.bind_some, (u y rfl).same]
    · refine .needed fun _ e => .needed fun _ e' => ?_
      cases e; cases e'
      refine .needed fun _ e => ?_
      cases e
      refine (Only.attempt (.needed fun z e => ?_)).bind fun _ => .pure _
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 (show o.map (·.1) = some z from e)
      exact (u y e').only
  | recover j q =>
    simp only [track, blank]
    rcases params with _ | p
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl, .failure⟩
    simp only [Model.answer] at hr
    split at hr
    · rw [Live.fixed_bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, ho, hr⟩ := hr
      cases (PMF.mem_support_pure_iff _ _).1 hr
      have u := post_recover (g := g) (p := p) (seed j) j q o ho
      refine ⟨⟨h.label, h.lens⟩, ?_, ?_⟩
      · rcases o with _ | y
        · simp [val_test]
        · obtain ⟨a, b, -⟩ := u y rfl
          simp [val_test, a, b]
      · refine .needed fun _ e => .tested fun t => ?_
        cases e
        obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 t
        exact (Only.H (x := .description _) (h.label p rfl)).bind fun _ => (Only.H (x := .publicValues _) (u y rfl).2.2).bind fun _ =>
          (Only.H (x := .group ..) trivial).bind fun _ => .pure _
    · cases (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨h, by simp [val_test], .needed fun _ _ => .tested nofun⟩
  | ack j gid =>
    have : r.2 = ⟨seed, vk, params, runs, procs, kept, log⟩ := by
      refine Caps.fixed_leaves g (P := fun r => r.2 = _) ?_ r hr
      simp only [Model.answer]; split
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
      · rfl
    exact ⟨this ▸ h, this ▸ rfl, .failure⟩
  | request m q =>
    refine (fun u : _ ∧ _ => ⟨u.1, u.2, (Only.need _).bind fun ⟨_, _⟩ => .pure _⟩) ?_
    simp only [track, blank, List.getElem?_map, val_bind, val_need]
    simp only [Model.answer] at hr
    rcases e : procs[m]? with _ | ⟨k, a⟩ <;> rw [e] at hr
    · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨h, rfl⟩
    dsimp only at hr
    rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    have u := Caps.fixed_leaves g (Caps.leaves_via _ (session_stored k a.toShare q (kept m))) z hz
    refine ⟨⟨h.label, h.lens⟩, ?_⟩
    simp only [Option.map_some, Option.bind_some, process, val_pure, Option.getD_some, ← u]
    exact congrArg (fun f => Model.State.mk _ _ _ _ _ f _) (comp_update blankStore kept m z.2.1).symm
theorem opens : ∀ y ∈ (fixed g (setup (W := W))).support, Inv y.2 ∧ blank y.2 = opened y.1 :=
  Caps.fixed_leaves g (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    ⟨⟨nofun, nofun⟩, rfl⟩)
end Rime.Reasons
