import Flurry.Proof.Mirror
import Flurry.Proof.Plan
import Common.Prog
import Common.Oracle
import Common.Basic
import Common.MLDSA
import Common.Dist
import Common.Hardness
/-! # The simulator with its own keys: a step reads the maker at the count alone -/
noncomputable section
open Common
namespace Flurry.Shift
open Classical Finset Function Mirror
open scoped ENNReal
variable {G : Setting} {Z α β ρ ρ' : Type} {V : Z → Type}

/-- Fixed oracles as a game with no state. -/
def still (g : (z : Z) → V z) : Kernel V Unit := fun z u => .pure (g z, u)
theorem run_still (g : (z : Z) → V z) (p : Prog Z V α) (u : Unit) : run (still g) p u = (Common.fixed g p).map (·, u) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw q k ih => rw [run_draw, fx_draw, PMF.map_bind]; exact congrArg _ (funext ih)
  | ask z k ih => rw [run_ask, still, PMF.pure_bind, fx_ask]; exact ih _
abbrev Ora (G : Setting) := (z : Bytes ⊕ Own G) → Plain G z
variable (g : Ora G) (A : Mat)
abbrev code (mk : Maker) : Code G (Kept G) (Plain G) := guard (sim A (solo mk))
/-- The state with another count. -/
def recount (n : ℕ) (K : Kept G) (_ : Unit) : Kept G := { K with count := n }
section
variable {φ : Kept G → Unit → Kept G}
theorem up_all (p : Prog _ (Plain G) α) : All (still g) g φ (up p) (up p) := .up fun _ => run_still ..
theorem byPair_all (m i j x) : All (still g) g φ (byPair m i j x) (byPair m i j x) := up_all g _
theorem baseOf_all (m k w s) : All (still g) g φ (baseOf m k w s) (baseOf m k w s) :=
  .bind (.each fun _ => .ite _ (byPair_all g _ _ _ _) (.pure _)) fun _ => .pure _
end
/-- No part of the simulator but Open reads the maker or the count. -/
theorem hooks_solo (mk mk' : Maker) (n : ℕ) : Hooks (still g) g (recount n) (code A mk) (code A mk') := Hooks.guard {
  onH := fun x _ _ => by cases x <;> exact run_still ..
  onF := fun _ _ _ => run_still ..
  note := fun _ _ _ _ => rfl
  offer := fun m grp i => .bind (.sample _) fun _ => .bind (.each fun _ => .ite _ (byPair_all g _ _ _ _) (.sample _)) fun _ =>
    .bind (.modify fun _ _ => rfl) fun _ => .pure _
  keep := fun m κ k r w s => .bind (baseOf_all g _ _ _ _) fun _ => .bind (.modify fun _ _ => rfl) fun _ => byPair_all g _ _ _ _
  enter := fun m κ k r w s v => .bind (baseOf_all g _ _ _ _) fun _ => .get fun K F => .bind (byPair_all g _ _ _ _ K F) fun _ =>
    .bind (.test _) fun _ => .bind (.modify fun _ _ => rfl) fun _ => .sample _
  commit := fun m k => .bind (.sample _) fun _ => .bind (.modify fun _ _ => rfl) fun _ => .pure _
  reveal := fun m τ k a ct => by
    refine .bind (.sample _) fun sd => .bind (.map (up_all g _) _) fun w => .ite _ (.bind (.test _) fun _ => .get fun K F => ?_)
      (.bind (.act fun K F => ?_) fun _ => .bind (.modify fun _ _ => rfl) fun _ => .pure _)
    · refine .bind (All.need _ K F) fun p => .bind (p := padsOf k ct) (p' := padsOf k ct)
        (.each fun _ => .ite _ (up_all g _) (.get fun K F => All.pure _ K F)) fun pads => .bind (.sample _) fun out =>
        .get fun K F => .bind (up_all g _ K F) fun o => .bind (.act fun K F => ?_) fun _ =>
        .bind (.modify fun _ _ => rfl) fun _ => .bind (.need _) fun _ => .bind (.modify fun _ _ => rfl) fun _ => .pure _
      unfold At
      simp only [solo, ownHint, run_still, fx_map, PMF.map_comp]; rfl
    · unfold At
      simp only [solo, putOff, run_still, fx_map, PMF.map_comp]; rfl
  answer := fun m τ k a ct w e β => by
    refine .get fun K F => .bind (All.test _ K F) fun _ => .bind (.each fun _ => .ite _ (byPair_all g _ _ _ _) (.pure _))
      fun _ => .bind (.map (up_all g _) _) fun _ => .get fun K F => ?_
    dsimp only
    split_ifs
    · exact All.pure _ K F
    · exact At.up (.sample _) fun _ => .bind (At.set rfl) fun _ => .pure _
  give := fun m k j x => byPair_all g _ _ _ _
  take := fun m k j x tag => .bind (byPair_all g _ _ _ _) fun _ => .pure _ }
def value (W : Forgery G → Prop → Read → Mem G → Kept G → α) (𝒜 : Attacker G) (mk : Maker) : PMF α :=
  Common.fixed g (play (code A mk) A .empty 𝒜 (reading (code A mk) A W))

/-- The distribution T does not read the maker and leaves the count n, or it reads the maker once, at n, and raises the count. -/
def Either (n : ℕ) (cnt : ρ → ℕ) (T : Maker → PMF ρ) : Prop :=
  ((∀ mk mk', T mk = T mk') ∧ ∀ mk, ∀ r ∈ (T mk).support, cnt r = n) ∨
  ∃ (pre : PMF Pair) (t : Vec 6 Fq) (fin : Seed → Pair → Vec 6 Fq → ρ), (∀ mk, T mk =
    (unif Seed).bind fun y => pre.bind fun s => (mk n t s).bind fun p => .pure (fin y s p)) ∧ ∀ y s p, cnt (fin y s p) = n + 1
theorem Either.map {n : ℕ} {cnt : ρ → ℕ} {cnt' : ρ' → ℕ} {T : Maker → PMF ρ} (h : Either n cnt T) (e : ρ → ρ')
    (he : ∀ r, cnt' (e r) = cnt r) : Either n cnt' fun mk => (T mk).map e := by
  rcases h with ⟨h, h'⟩ | ⟨pre, t, fin, h, h'⟩
  · refine .inl ⟨fun mk mk' => congrArg _ (h mk mk'), fun mk r hr => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [he]; exact h' mk y hy
  · exact .inr ⟨pre, t, fun y s p => e (fin y s p), fun mk => by simp only [h, PMF.map_bind, PMF.pure_map],
      fun y s p => (he _).trans (h' y s p)⟩
theorem Either.pure {n : ℕ} {cnt : ρ → ℕ} {r : ρ} (h : cnt r = n) : Either n cnt fun _ => .pure r :=
  .inl ⟨fun _ _ => rfl, fun _ _ hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr, h]⟩
theorem fx_own (x : Own G) : Common.fixed g (own x) = .pure (g (.inr x)) := rfl
theorem either_open (m : Mem G) (o : ℕ) (k : Key G) (K : Kept G) :
    Either K.count (·.2.count) fun mk => Common.fixed g (((code A mk).open m o k).run K) := by
  dsimp only [code, guard, sim]
  simp only [act_run_bind, test_run, fx_bind, fx_pure, PMF.pure_bind]
  split_ifs with h1 h2
  · have pad := each_known (g := g) (v := fun j => if j ∈ k.D ∩ G.C then g (.inr (.pad (.piece k.grp j) (k.ds j))) else K.opens k.kid j)
      (f := fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (K.opens k.kid j)) K fun j => by
        split_ifs <;> rfl
    refine .inr ⟨gauss₂ G.π1 G.π2, ?t, ?fin, fun mk => ?_, ?_⟩
    case' refine_1 =>
      simp only [act_run_bind, up_run, turnsOf, act_run_map, fx_bind, fx_map, fx_sample, fx_pure, get_run,
        PMF.bind_map, PMF.pure_map, PMF.pure_bind, Function.comp_def, Option.map, pad, act_act_run, solo, ownKey, modify_run,
        act_run_pure, PMF.bind_bind, PMF.map_bind]
      refine congrArg _ (funext fun sp => ?_)
      erw [fx_own, PMF.pure_bind]
    exact fun _ _ _ => rfl
  · refine .inl ⟨fun _ _ => rfl, fun mk r hr => ?_⟩
    simp only [act_run_bind, up_run, fx_bind, fx_map, fx_sample, fx_pure, PMF.bind_map, Function.comp_def, modify_run,
      act_run_pure, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨_, -, _, -, rfl⟩ := hr; rfl
  all_goals exact .pure rfl
theorem either_step (rho : Rho) (x : Call G) (s : Mem G × Kept G) :
    Either s.2.count (·.2.2.count) fun mk => atFixed g (code A mk) rho A x s := by
  obtain ⟨m, K⟩ := s
  by_cases hx : IsOpen x
  · cases x with
    | «open» o e' sum =>
      refine Eq.mpr (congrArg _ (funext fun mk => (congrArg (Common.fixed g) (step_run (code A mk) rho A m _ K)).trans
        (fx_map ..))) (Either.map (cnt := fun r => r.2.count) ?_ _ fun _ => rfl)
      simp only [inner, act_run_bind, need_run, test_run, fx_bind, fx_pure, PMF.pure_bind]
      cases m.offers o with
      | none => exact .pure rfl
      | some a =>
        simp only [fx_bind, fx_pure, PMF.pure_bind]
        split_ifs
        · have e (mk : Maker) : Common.fixed g (((code A mk).callG (.key e')).run K) =
              .pure (some (g (.inr (.g (.key e')))), { K with log := (.inl (.key e'), g (.inr (.g (.key e')))) :: K.log }) := rfl
          simp only [fx_bind, e, PMF.pure_bind]
          refine Eq.mp (congrArg _ (funext fun mk => ?_)) ((either_open g A m o (newKey e' a sum (g (.inr (.g (.key e')))))
            { K with log := (.inl (.key e'), g (.inr (.g (.key e')))) :: K.log }).map (cnt' := fun r => r.2.count)
            (fun r => (r.1.map (·, m.afterOpen o (newKey e' a sum (g (.inr (.g (.key e')))))), r.2)) fun _ => rfl)
          refine congrArg _ (funext fun r => ?_)
          rcases r with ⟨_ | _, _⟩ <;> rfl
        · exact .pure rfl
    | _ => exact hx.elim
  · have e (mk mk' : Maker) := (hooks_solo g A mk mk' K.count).step rho A x (fun h => (hx h).elim) (m, K) ()
    refine .inl ⟨fun mk mk' => (e mk mk).symm.trans (e mk mk'), fun mk r hr => ?_⟩
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((congrArg (r ∈ PMF.support ·) (e mk mk)).mpr hr)
    rfl
end Flurry.Shift
