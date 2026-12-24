import Gyre.Async.Quantum.Proof.Hashed.LocalSize
import Gyre.Async.Quantum.Proof.Hashed.LocalStep
import Gyre.Async.Quantum.Proof.Hashed.LocalTurn
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L]
namespace Loc
variable {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out} {τ : Place (V L) → V L} {ς : SaltName (V L) → ℕ}
  {π : PadName L → V L} {h h' : In (V L) → Ans L} {U : In (V L) → Prop} {σ : State ℕ (V L)} {way : Way (V L)}
attribute [local irreducible] game
local notation "𝔤" => gm p u H τ π
def Kept (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (τ : Place (V L) → V L) (π : PadName L → V L)
    (h : In (V L) → Ans L) (U : In (V L) → Prop) (σ : State ℕ (V L)) : Prop := ∀ x ∈ σ.procs, Inv p (gm p u H τ π h) h U x
theorem reads_eq (a) : reads p u H h τ ς π (.act a way) σ = (named p τ ς σ a).elim [] (stepPts p h (𝔤 h) way σ) := by
  simp only [reads]
  rcases named p τ ς σ a with _ | a
  · rfl
  · cases a <;> rfl
theorem msg_in_turn (m) : Adapt (msgPts · m) h (fun _ => True) ∧ (msgPts h m).length ≤ 31 := by
  unfold msgPts
  split
  · exact ⟨ptsK_adapt _ _ _ _, ptsK_le ..⟩
  · exact ⟨adapt_const [], by simp⟩
theorem step_in_turn {G : (In (V L) → Ans L) → Ctx Fq (V L) ℕ} (F : Family G h) (k : ∀ x ∈ σ.procs, Inv p (G h) h U x) (a) :
    Adapt (fun h => stepPts p h (G h) way σ a) h (fun _ => True) ∧ (stepPts p h (G h) way σ a).length ≤ 2 ^ 16 ∧
    ((stepPts p h (G h) way σ a).filter fun y => (part y).isSome).length ≤ 31 := by
  have msg (m) : Adapt (msgPts · m) h (fun _ => True) ∧ (msgPts h m).length ≤ 2 ^ 16 ∧
      ((msgPts h m).filter fun y => (part y).isSome).length ≤ 31 := ⟨(msg_in_turn m).1, (msg_in_turn m).2.trans (by norm_num),
    (List.length_filter_le ..).trans (msg_in_turn m).2⟩
  cases a with
  | loc pid b =>
    simp only [stepPts]
    rcases e : σ.running pid with _ | x
    · exact ⟨adapt_const [], by simp⟩
    have := k x (List.mem_of_getElem? (Basic.running_some.1 e).1)
    exact ⟨act_in_turn F this, act_size this⟩
  | arrive pid n =>
    simp only [stepPts]
    rcases σ.net[n]? with _ | y
    · exact ⟨adapt_const [], by simp⟩
    · exact msg _
  | inject pid q m => exact msg m
  | _ => exact ⟨adapt_const [], by simp [stepPts]⟩
theorem levels_on : ∀ d ds, On h (nodePts p h d ds) h' → levels (digs p h' h') d ds = levels (digs p h h) d ds
  | 0, _, _ => rfl
  | d + 1, ds, e => by
    rw [levels, levels, tree_on _ _ e, levels_on d _ fun y hy => e y (by simp [nodePts, hy]),
      levels_on d _ fun y hy => e y (by simp [nodePts, hy])]
theorem see_on {c c' : Ctx Fq (V L) ℕ} (al : Alike c c') (k : ∀ x ∈ σ.procs, Inv p c h U x) (hU : ∀ y, U y → h' y = h y)
    (hw : ∀ s i Hd, On h (ptsD h s i Hd) h' → c'.weighs s i Hd = c.weighs s i Hd) :
    see p (digs p h' h') c' σ = see p (digs p h h) c σ := by
  refine Prod.ext rfl (List.flatMap_congr fun x hx => List.filterMap_congr fun y hy => ?_)
  split
  · have := (met_of k).made x hx _ _ _ _ _ hy
    obtain ⟨e1, e2, e3⟩ := root_parts fun z hz => hU z (this z hz)
    simp only [al.mkRoot]
    rw [e1, levels_on _ _ e2, List.map_congr_left fun z hz => (e3 z (Option.mem_toList.1 hz)).1]
  · refine Option.map_congr fun z hz => ?_
    obtain ⟨e1, e2⟩ := (met_of k).dealt x hx _ _ _ z hy hz
    simp only [hw _ _ _ fun y hy => hU y (e1 y hy), al.totals]
    rw [totalDigs_on fun y hy => hU y (e2 y (List.mem_append_left _ hy)),
      levels_on _ _ fun y hy => hU y (e2 y (List.mem_append_right _ hy))]
  · rfl
theorem step_congr {c c' : Ctx Fq (V L) ℕ} {D D' a} (al : Alike c c')
    (o : ∀ pid b x, a = .loc pid b → σ.running pid = some x → Agree c c' D D' x way b) : step D' c' way a σ = step D c way a σ := by
  cases a with
  | loc pid b =>
    simp only [step, al.auth]
    exact Option.bind_congr fun x e => by rw [act_congr al (o pid b x rfl e)]
  | _ => simp only [step]; exact al.step _ _ (by simp)
variable (hp : p.Ok) (k : Kept p u H τ π h U σ)
include hp k
theorem step_on {a} (hU : ∀ y, U y → h' y = h y) (o : On h (stepPts p h (𝔤 h) way σ a) h') :
    step (digs p h' h') (𝔤 h') way a σ = step (digs p h h) (𝔤 h) way a σ :=
  step_congr alike fun pid b x e0 e => agree hp (k x (List.mem_of_getElem? (Basic.running_some.1 e).1)) hU
    (by simpa only [e0, stepPts, e, Option.elim] using o)
theorem move_kept {a σ'} (hU : ∀ y ∈ reads p u H h τ ς π (.act a way) σ, U y)
    (e : move p τ ς (step (digs p h h) (𝔤 h) way) a σ = some σ') : Kept p u H τ π h U σ' := by
  obtain ⟨a', e1, e2⟩ := Option.bind_eq_some_iff.1 (Basic.filter_some e)
  exact step_inv hp k (by rwa [reads_eq, e1] at hU) e2
omit k in
theorem good : (look p u H τ ς π (Kept p u H τ π)).Good oracle (fun x => (part x).isSome) (2 ^ 16) 31 where
  still h x σ o := by cases x <;> first | rfl | cases o
  ask h h' x σ o e := by
    cases x with
    | hash y => exact congrArg (·, σ) (e y rfl)
    | act => cases o
    | _ => rfl
  loc U h h' x σ o k hU e := by
    cases x with
    | act a way =>
      have e1 : move p τ ς (step (digs p h' h') (𝔤 h') way) a σ = move p τ ς (step (digs p h h) (𝔤 h) way) a σ :=
        congrArg (Option.filter _) (Option.bind_congr fun a' ha => step_on hp k hU (by
          have e : On h (reads p u H h τ ς π (.act a way) σ) h' := e
          rwa [reads_eq, ha] at e))
      show (Option.map _ (move p τ ς (step (digs p h' h') (𝔤 h') way) a σ), Option.getD (move p τ ς (step (digs p h' h') (𝔤 h') way) a σ) σ) =
        (Option.map _ (move p τ ς (step (digs p h h) (𝔤 h) way) a σ), Option.getD (move p τ ς (step (digs p h h) (𝔤 h) way) a σ) σ)
      rw [e1]
      refine Prod.ext (Option.map_congr fun σ' e' => see_on (U := fun y => U y ∨ y ∈ reads p u H h τ ς π (.act a way) σ) alike
        (move_kept hp (fun x hx => (k x hx).move Alike.refl (fun _ _ => rfl) (fun _ => .inl) fun _ _ _ _ => rfl) (fun _ => .inr) e')
        (fun y hy => hy.elim (hU y) (e y)) fun _ _ _ o => colW_on (o _ List.mem_cons_self)) rfl
    | _ => exact (o rfl).elim
  ord U h h' x σ j o k _ e := by
    cases x with
    | act a way =>
      simp only [look, reads_eq] at e ⊢
      rcases ha : named p τ ς σ a with _ | a'
      · simp only [Option.elim]
      · exact (step_in_turn (family hp) k a').1 h' j trivial (by rwa [ha] at e)
    | _ => exact (o rfl).elim
  len U h x σ o k := by
    cases x with
    | act a way =>
      simp only [look, reads_eq]
      rcases named p τ ς σ a with _ | a'
      · simp
      · exact (step_in_turn (family hp) k a').2
    | _ => exact (o rfl).elim
  stay U h h' σ k hU x hx := (k x hx).move alike hU (fun _ => id) fun _ _ _ o => colW_on (o _ List.mem_cons_self)
  mono U U' h σ k hU x hx := (k x hx).move Alike.refl (fun _ _ => rfl) hU fun _ _ _ _ => rfl
  keep U h x σ o k hU := by
    cases x with
    | act a way =>
      show Kept p u H τ π h U (Option.getD (move p τ ς (step (digs p h h) (𝔤 h) way) a σ) σ)
      rcases e : move p τ ς (step (digs p h h) (𝔤 h) way) a σ with _ | σ'
      · exact k
      · exact move_kept hp k hU e
    | _ => exact (o rfl).elim
end Loc
theorem local_ : Local L := fun p u H τ _ π hp => ⟨Loc.Kept p u H τ π, Loc.good hp, fun _ _ => nofun, fun _ _ _ => Loc.met_of⟩
theorem Scene.kept (S : Scene L) (hp : S.p.Ok) (k : ℕ) : Loc.Kept S.p S.u S.H S.τ S.π S.h (· ∈ (S.at' k).2) (S.at' k).1 := by
  have G := Loc.good (u := S.u) (H := S.H) (τ := S.τ) (ς := S.ς) (π := S.π) hp
  unfold Scene.at'
  induction S.l.take k using List.reverseRecOn with
  | nil => exact fun _ => nofun
  | append_singleton l y ih =>
    rw [List.foldl_append]
    exact G.keep _ S.h (.act y.1 y.2) _ Bool.false_ne_true (G.mono _ _ _ _ ih fun _ => List.mem_append_right _)
      fun _ => List.mem_append_left _
theorem Scene.met (S : Scene L) (hp : S.p.Ok) (k : ℕ) : Met S.p S.c S.h (· ∈ (S.at' k).2) (S.at' k).1 := Loc.met_of (S.kept hp k)
theorem Scene.joined (S : Scene L) (hp : S.p.Ok) (k : ℕ) : ∀ x ∈ (S.at' k).1.procs, ∀ s j sh, .joined s j sh ∈ x.mem →
    Coupling.Luck.Ranges S.p s ∧ Rename.Mv.position x.party s = j ∧ j ∈ s.members := fun x hx _ _ _ e =>
  have := (S.kept hp k x hx).need _ e
  ⟨this.2.2.2, this.1, this.2.1⟩
end Gyre.Async.Hashed
