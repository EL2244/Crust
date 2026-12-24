import Rime.Proof.Shake.TurnHeld
import Rime.Proof.Shake.TurnSim
import Rime.Reasons.Proof.Shake.Relabel
open Common.Hop Rime.Model Rime.Reasons Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret)
open Shared.Games.Roster.Core.Sim (lawWith_map lawWith_via)
open Rime.Model.Sim (nested val_zero)
open scoped ENNReal
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}
variable (x : Tests) (S : Coded (code w).L VK σ) (g : (z : Hash) → Ans (code w).L z)
namespace Shown
theorem told_name {W : World ρ.n} {D : Type} (τ : Tell ρ W D) (x p) (s : Model.State ρ W) :
    _root_.Rime.Reasons.answer τ x (.name p) s = (fun r => ((r.1, τ.quiet), r.2)) <$> Model.answer x (.name p) s := rfl
theorem told_keeps {W : World ρ.n} {D : Type} (τ : Tell ρ W D) (x) (s : Model.State ρ W) (y) (n : ∀ p, y ≠ .name p) :
    Leaves (fun o => o.2.seed = s.seed ∧ o.2.vk = s.vk ∧ o.2.description = s.description) (_root_.Rime.Reasons.answer τ x y s) :=
  leaves_bind (P := fun o : y.Reply × Model.State ρ W => o.2.seed = s.seed ∧ o.2.vk = s.vk ∧ o.2.description = s.description)
    (Shake.answer_keeps x s y n) fun _ h => leaves_map _ fun _ => h
theorem spill_turn {W : World ρ.n} (τ : Equiv.Perm W.identity.VK) {Z : Type} {V : Z → Type} {r r' : (z : Ora (signer ρ W)) → Prog Z V z.Ans}
    (a : Agree r r') (s : Model.State ρ W) (h : ∀ p ∈ s.description, Twins r r' p (turn τ p)) (y : Model.Move ρ W) :
    Tw r r' (Reasons.shownAt y s) (Reasons.shownAt y (turned τ s)) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases y
  case deliver m e =>
    simp only [Reasons.shownAt, turned, Option.isSome_map]
    exact .bind (.test _) fun _ => .bind (.need _) fun _ => .bind (.need _) fun _ => .bind (.lift (a.spill ..)) fun _ => .pure _
  case recover j e =>
    cases params with
    | none => rfl
    | some p =>
      show Tw r r' (test (j ∉ W.C) >>= fun _ => unboxed p (seed j) j e >>= fun b => pure (⟨[], 0, [], b⟩ : ShownValues))
        (test (j ∉ W.C) >>= fun _ => unboxed (turn τ p) (seed j) j e >>= fun b => pure (⟨[], 0, [], b⟩ : ShownValues))
      exact .bind (.test _) fun _ => .bind ((h p rfl).unboxed ..) fun _ => .pure _
  all_goals rfl
theorem told_turn {W : World ρ.n} (τ : Equiv.Perm W.identity.VK) (x) {Z : Type} {V : Z → Type} {r r' : (z : Ora (signer ρ W)) → Prog Z V z.Ans}
    (a : Agree r r') (s : Model.State ρ W) (h : ∀ p ∈ s.description, Twins r r' p (turn τ p)) (y : Model.Move ρ W) (n : ∀ p, y ≠ .name p) :
    (_root_.Rime.Reasons.answer (secrets W) x y (turned τ s)).via r' =
      (fun o => (o.1, turned τ o.2)) <$> (_root_.Rime.Reasons.answer (secrets W) x y s).via r := by
  have t : ((secrets W).tell y (turned τ s)).via r' = ((secrets W).tell y s).via r :=
    (Common.via_map ..).trans ((congrArg _ (spill_turn τ a s h y).symm).trans (Common.via_map ..).symm)
  rw [_root_.Rime.Reasons.answer, _root_.Rime.Reasons.answer, Common.via_bind, Common.via_bind, answer_turn τ x a s h y n, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rw [Common.via_map, Common.via_map, Functor.map_map]
  split
  · rw [t]
  · rfl
def midHost : (y : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Model.State ρ (marked W₀ lab σ) →
    Code (code w).L (Mid ρ (marked W₀ lab σ) σ (code w).L y × Model.State ρ (marked W₀ lab σ))
  | .inl (.inl z), s => (·, s) <$> call z
  | .inl (.inr y), s => (_root_.Rime.Reasons.answer (secrets _) x y s).via (guarded (code w))
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else
      text (code w) (.h (.identity (s.seed j))) >>= fun xi => S.sign xi y.1 y.2 rnd
def lowHost (y : Hash ⊕ Model.Move ρ (marked W₀ lab σ)) (s : Model.State ρ (marked W₀ lab σ)) :
    PMF (Two (Ans (code w).L) (Told ShownValues) y × Model.State ρ (marked W₀ lab σ)) :=
  fixed g (_root_.Rime.Reasons.host (secrets _) x (guard (code w)) y s)
theorem law_called (p : Code (code w).L α) (t) : lawWith (Sim.bare (lowHost x g)) (called p) t = (fixed g p).map (·, t) :=
  lawWith_via (Sim.bare (lowHost x g)) (a := fun z => .ask (.inl (.inl z)) .ret) (g := g) (t := t) (fun z => (PMF.bind_pure _).trans (fixed_map g (·, t) (call z) |>.trans (PMF.pure_map ..))) p
def relHost : (y : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Kept ρ VK →
    Above ρ (marked W₀ lab σ) (code w).L (Mid ρ (marked W₀ lab σ) σ (code w).L y × Kept ρ VK) := (relabel (code w) S).host
theorem rel_hash (z s) : relHost S (.inl (.inl z)) s = (·, s) <$> called (swap (code w) (s.2.getD 1) z) := rfl
theorem rel_want (j y rnd s) : relHost S (.inr (j, y, rnd)) s =
    (·, s) <$> (s.1 j).elim (pure none) fun xi => called ((S.sign xi y.1 y.2 rnd).via (swap (code w) (s.2.getD 1))) := rfl
theorem rel_name (p xi τ) : relHost S (.inl (.inr (.name p))) (xi, some τ) =
    .ask (.inl (.inr (.name (turn τ p)))) fun r => .ret (r, xi, some τ) := rfl
theorem rel_move (y s) (n : ∀ p, y ≠ .name p) : relHost S (.inl (.inr y)) s = .ask (.inl (.inr y)) fun r => .ret (r, s) := by
  cases y <;> first | exact (n _ rfl).elim | rfl
end Shown
variable (xi : Fin ρ.n → Option Key) (τ : Equiv.Perm VK)
namespace Shown
theorem step_turn (hw : Wired w) (y) (s) (h : Tame g xi s) :
    nested (Sim.bare (lowHost x g)) (relHost S) y ((xi, some τ), turned (W := marked W₀ lab σ) τ s) =
      (fixed g ((midHost x S y s).via (swap (code w) τ))).map (fun r => (r.1, (xi, some τ), turned (W := marked W₀ lab σ) τ r.2)) ∧
    ∀ r ∈ (fixed g ((midHost x S y s).via (swap (code w) τ))).support, Tame g xi r.2 := by
  rcases y with (z | y) | ⟨j, y, rnd⟩
  · simp only [nested, rel_hash, midHost, Common.via_map, via_call, Roster.Core.Sim.lawWith_map, law_called, fixed_map, PMF.map_comp, Option.getD_some]
    exact ⟨rfl, fun r hr => by obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h⟩
  · by_cases n : ∃ p, y = .name p
    · obtain ⟨p, rfl⟩ := n
      have e : lowHost x g (.inr (.name (turn τ p))) (turned (W := marked W₀ lab σ) τ s) =
          (fixed g ((_root_.Rime.Reasons.answer (secrets _) x (.name p) s).via (guarded (code w)))).map fun o => (o.1, turned (W := marked W₀ lab σ) τ o.2) := by
        show fixed g ((_root_.Rime.Reasons.answer (secrets _) x (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) (turned (W := marked W₀ lab σ) τ s)).via (guarded (code w))) = _
        rw [told_name, told_name, name_turn (W := marked W₀ lab σ), Functor.map_map, Common.via_map, Common.via_map, fixed_map, fixed_map, PMF.map_comp]; rfl
      refine ⟨?_, fun r hr => ?_⟩
      · rw [nested, rel_name]
        show PMF.map _ (PMF.bind (lowHost x g (.inr (.name (turn τ p))) (turned (W := marked W₀ lab σ) τ s)) _) = _
        rw [e]
        simp only [midHost, told_name, Model.answer, map_pure, Common.via_pure, fixed_pure, PMF.pure_map, PMF.pure_bind, lawWith]
      · simp only [midHost, told_name, Model.answer, map_pure, Common.via_pure, fixed_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        dsimp only
        split_ifs with c
        · exact ⟨fun q e => by cases e; exact c.2.1, h.2⟩
        · exact h
    · have n' : ∀ p, y ≠ .name p := fun p e => n ⟨p, e⟩
      have e : (midHost x S (.inl (.inr y)) s).via (swap (code w) τ) = (_root_.Rime.Reasons.answer (secrets _) x y s).via (swung (code w) τ) := via_via ..
      refine ⟨?_, fun r hr => ?_⟩
      · have b : lowHost x g (.inr y) (turned (W := marked W₀ lab σ) τ s) = _ := congrArg (fixed g)
          (told_turn (W := marked W₀ lab σ) τ x (agree (W := marked W₀ lab σ) τ hw) s (h.twins g xi τ hw) y n')
        rw [nested, rel_move S y _ n', e]
        show PMF.map _ (PMF.bind (lowHost x g (.inr y) (turned (W := marked W₀ lab σ) τ s)) _) = _
        rw [b, fixed_map, PMF.bind_map, PMF.map_bind]
        simp only [lawWith, comp_def, PMF.pure_map]; rfl
      · rw [e] at hr
        have k := leaves_fixed g (Whole.leaves_through (told_keeps _ x s y n') _) r hr
        exact ⟨k.2.2 ▸ h.1, k.1 ▸ h.2⟩
  · simp only [nested, rel_want, midHost, Common.via_map, Roster.Core.Sim.lawWith_map, fixed_map, PMF.map_comp, Option.getD_some, h.2 j]
    refine ⟨?_, fun r hr => by obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h⟩
    split_ifs
    · rw [Common.via_pure, fixed_pure, PMF.pure_map]; exact PMF.pure_map ..
    · rw [Option.elim_some, law_called, PMF.map_comp, Common.via_bind, text_host hw]; rfl
end Shown
variable (k : Counts) (least : Prop) (weak : Bool)
namespace Shown
theorem val_turn (hw : Wired w) (p : Prog _ (Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ))) (s)
    (h : Tame g xi s) : val (fun y s => fixed g ((midHost x S y s).via (swap (code w) τ)))
      (fun f s => fixed g (((Model.final k least weak (f, 0) s).via (guarded (code w))).via (swap (code w) τ)) true) p s ≤
    val (nested (Sim.bare (lowHost x g)) (relHost S)) (fun f u => lowEnd g k least weak f u.2) p ((xi, some τ), turned (W := marked W₀ lab σ) τ s) := by
  refine (simulates _ _ _ _ _ _ _ _ _ p).1 (fun s u => Tame g xi s ∧ u = ((xi, some τ), turned (W := marked W₀ lab σ) τ s)) ?_ ?_ s _ ⟨h, rfl⟩
  · rintro f s _ ⟨h, rfl⟩
    rw [via_via, lowEnd]
    exact (congrArg (fixed g · true) (final_turn (W := marked W₀ lab σ) τ (agree (W := marked W₀ lab σ) τ hw) s (h.twins g xi τ hw) ..)).ge
  · rintro y s _ F F' ⟨h, rfl⟩ le
    obtain ⟨a, b⟩ := step_turn x S g xi τ hw y s h
    rw [a, avg_map]
    exact avg_le_avg fun r hr => le _ _ _ ⟨b r hr, rfl⟩
theorem val_none {i j : Fin ρ.n} (ne : i ≠ j) (hi : i ∉ W₀.C) (hj : j ∉ W₀.C) (t : (z : Hash) → Code (code w).L (Ans (code w).L z))
    (p : Prog _ (Mid ρ (marked W₀ lab σ) σ (code w).L) (Model.Output ρ (marked W₀ lab σ))) (s : Model.State ρ (marked W₀ lab σ))
    (h : s.description = none ∧ s.vk i = s.vk j) : val (fun y s => fixed g ((midHost x S y s).via t))
      (fun f s => fixed g (((Model.final k least weak (f, 0) s).via (guarded (code w))).via t) true) p s = 0 := by
  refine val_zero _ (D := fun s => s.description = none ∧ s.vk i = s.vk j) (fun f s d => ?_) (fun y s d r hr => ?_) p s h
  · simp only [Model.final, d.1, Option.elim_none, Common.via_pure, fixed_pure]; simp
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    · simp only [midHost, Common.via_map, fixed_map] at hr
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact d
    · by_cases n : ∃ p, y = .name p
      · obtain ⟨p, rfl⟩ := n
        simp only [midHost, told_name, Model.answer, map_pure, Common.via_pure, fixed_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        dsimp only
        rw [if_neg fun c => ne (c.2.2.1 (Option.some.inj ((c.2.2.2 i hi).symm.trans (d.2.trans (c.2.2.2 j hj)))))]
        exact d
      · have k := leaves_fixed g (Whole.leaves_through (Whole.leaves_through (told_keeps _ x s y fun p e => n ⟨p, e⟩) _) _) r hr
        exact ⟨k.2.2.trans d.1, k.2.1 ▸ d.2⟩
    · simp only [midHost, Common.via_map, fixed_map] at hr
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact d
end Shown
end Rime.Shake
