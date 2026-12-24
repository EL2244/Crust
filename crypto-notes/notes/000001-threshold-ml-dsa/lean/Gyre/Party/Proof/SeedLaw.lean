import Gyre.Party.Proof.SeedProjectTop
import Common.Ladder.Proof.Convolve
/-! # The game with drawn secrets, with one uniform draw for each move -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids : Fin p.N → Seed)

/-- The parts of a draw. -/
def parts : Draw p ≃ Seed × Seed × (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32 × (Seed → Seed32) × (Fin p.N → Fin p.N → Seed32) ×
    (Bool → Seed32) × (Bool → Seed32) × (Bool → Seed32) where
  toFun e := (glue (e (.spare false)) (e (.spare true)), glue (e (.nonce false)) (e (.nonce true)), fun l => e (.key l), fun l => e (.coin l),
    e .session, fun y => e (.sign y), fun i l => e (.link i l), fun b => e (.batch b), fun b => e (.hedgeSeed b), fun b => e (.hedge b))
  invFun y := fun
    | .spare b => if b then hi y.1 else lo y.1 | .nonce b => if b then hi y.2.1 else lo y.2.1 | .key l => y.2.2.1 l | .coin l => y.2.2.2.1 l
    | .session => y.2.2.2.2.1 | .sign d => y.2.2.2.2.2.1 d | .link i l => y.2.2.2.2.2.2.1 i l | .batch b => y.2.2.2.2.2.2.2.1 b
    | .hedgeSeed b => y.2.2.2.2.2.2.2.2.1 b | .hedge b => y.2.2.2.2.2.2.2.2.2 b
  left_inv e := by funext j; rcases j with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (funext k; simp [glue, lo, hi])
  right_inv y := by
    have (v : Seed) : glue (lo v) (hi v) = v := funext fun k => by unfold glue lo hi; split; rfl; congr 1; ext; simp; omega
    simp [this]
theorem mean_draw (G : Seed → Seed → (Fin p.N → Seed32) → (Fin p.N → Seed32) → Seed32 → (Seed → Seed32) → (Fin p.N → Fin p.N → Seed32) → ℝ≥0∞) :
    mean (unif (Seed × Draw p)) (fun w => G (glue (w.2 (.spare false)) (w.2 (.spare true))) (glue (w.2 (.nonce false)) (w.2 (.nonce true)))
      (fun l => w.2 (.key l)) (fun l => w.2 (.coin l)) (w.2 .session) (fun y => w.2 (.sign y)) fun i l => w.2 (.link i l)) =
    mean (unif _) fun a => mean (unif _) fun b => mean (unif _) fun c => mean (unif _) fun d => mean (unif _) fun e => mean (unif _) fun f =>
      mean (unif _) fun h => G a b c d e f h := by
  have := mean_unif_congr (parts (p := p)) fun y : Seed × Seed × (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32 × (Seed → Seed32) ×
    (Fin p.N → Fin p.N → Seed32) × (Bool → Seed32) × (Bool → Seed32) × (Bool → Seed32) => G y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1
  simp only [mean_unif_prod, mean_const] at this ⊢
  exact this
/-- The host that draws once for each move. -/
def once := both (σ := Drawn.State p) (fun x s => .pure (reply g s x, s)) fun x s =>
  (unif (Seed × Draw p)).map fun w => apply κ g H E Ends wide ids x s w.2
theorem law_answer (x : Move) (s : Drawn.State p) (h : ∀ c, x = .record c → ¬ Records κ ids s c) :
    Env.closed.law (Drawn.answer κ g H E Ends wide ids x s) = once κ g H E Ends wide ids x s := by
  refine ext_mean fun φ => ?_
  cases x with
  | hash x => exact congrArg (mean · φ) (Env.law_pure ..)
  | record c =>
    have := h c rfl
    simp only [Drawn.answer, once, both, apply, mean_map, if_neg this]
    rw [mean_const]
    split
    · exact absurd ‹_› this
    · rw [Env.law_pure, mean_pure]
  | link i u =>
    simp only [Drawn.answer, once, both, apply, mean_map]
    split
    · rw [Env.law_map, Env.law_sample, mean_map]
      exact ((mean_draw fun _ _ _ _ _ R _ => φ (pure (linkRecord (Drawn.oracles κ g _ s.vault i _ R) (mine κ ids i) [] u), _)).trans
        (by simp only [mean_const]; rfl)).symm
    · rw [Env.law_pure, mean_pure, mean_const]
  | join i job =>
    simp only [Drawn.answer, once, both, apply, mean_map]
    cases s.record with
    | none => simp only [Option.elim, Env.law_pure, mean_pure, mean_const]
    | some c =>
      simp only [Option.elim_some]
      split
      · simp only [Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
        let G (a b : Seed) (R : Seed → Seed32) := φ ((Party.join (Drawn.oracles κ g c s.vault i ⟨a, b, 0, 0, 0⟩ R) (mine κ ids i)
          (job.task c wide ((heldBy s i job).map (·.sharing))) i [] (heldBy s i job) []).elim (throw .outOfTurn, s) fun y =>
            (pure y.2, { s with record := some c, procs := s.procs ++ [⟨i, job, y.1, ⟨a, b, 0, 0, 0⟩⟩] }))
        have := mean_draw (p := p) fun a b _ _ _ R _ => G a b R
        simp only [mean_const] at this
        refine Eq.trans ?_ this.symm
        refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun R => ?_)))
        cases job <;> rfl
      · rw [Env.law_pure, mean_pure, mean_const]
  | deliver n b =>
    simp only [Drawn.answer, once, both, apply, mean_map]
    split
    · rw [Env.law_pure, mean_pure, mean_const]
    cases s.procs[n]? with
    | none => simp only [Option.elim, Env.law_pure, mean_pure, mean_const]
    | some x =>
      simp only [Option.elim_some]
      let G (w : Wallet p) (R : Seed → Seed32) := φ (
        let y := x.member.step (Drawn.oracles κ g x.member.task.who s.vault x.party w R) H E Ends (some (mine κ ids x.party)) b
        let z := y.2.takeShare ((s.disk.find? (·.1 = x.party)).map (·.2))
        (z.1.elim (patch (List.ofFn w.seed) y.1) (pure ·.2),
          { s with procs := s.procs.set n ⟨x.party, x.job, z.2, w⟩, disk := s.disk ++ z.1.toList.map (x.party, ·.1) }))
      split
      · next t e =>
        simp only [if_pos (show Waits x.member from ⟨t, e⟩), LawfulMonad.bind_assoc, pure_bind, Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
        exact ((mean_draw fun _ _ c d e R _ => G { x.wallet with keys := c, coins := d, seed := e } R).trans (by simp only [mean_const]; rfl)).symm
      · next e =>
        simp only [if_neg (show ¬ Waits x.member from fun ⟨t, k⟩ => e t k), pure_bind, Env.law_sample_seq, Env.law_pure, mean_bind, mean_pure]
        exact ((mean_draw fun _ _ _ _ _ R _ => G x.wallet R).trans (by simp only [mean_const]; rfl)).symm
  | approve n c m =>
    simp only [Drawn.answer, once, both, mean_map, Env.law_pure, mean_pure]
    exact (mean_const (unif (Seed × Draw p)) _).symm
  | endorse i name m =>
    simp only [Drawn.answer, once, both, apply, mean_map]
    split
    · rw [Env.law_pure, mean_pure, mean_const]
    cases s.stored i name with
    | none => simp only [Option.elim, Env.law_pure, mean_pure, mean_const]
    | some k =>
      simp only [Option.elim_some]
      rw [Env.law_map, Env.law_sample, mean_map]
      exact ((mean_draw fun _ _ _ _ _ R _ => φ (let O := Drawn.oracles κ g _ s.vault i _ R; (pure ((mine κ ids i).sign O "gyre/approval"
        (O.digest 21 ((s.record.map (·.name O)).getD [] ++ keyName O k.sharing.rho k.sharing.t ++ m))), _))).trans (by simp only [mean_const]; rfl)).symm
theorem law_each {α : Type} {n : ℕ} (f : Fin n → Prog Empty (fun _ => Unit) α) :
    Env.closed.law (each n f) = each n fun i => Env.closed.law (f i) := by
  have bd {α β : Type} (c : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
      Env.closed.law (c >>= f) = (Env.closed.law c).bind fun a => Env.closed.law (f a) :=
    ext_mean fun φ => by simp only [Env.mean_law, Env.closed, Env.fixed, mean_pure, mean_bind, mean_lawWith_seq]
  induction n with
  | zero => exact Env.law_pure ..
  | succ n ih => simp only [each_succ, bd, ih, Env.law_pure]; rfl
/-- Coins drawn at the start, with fresh ones for the corrupt keys, are uniform. -/
theorem mean_mixed (G : (Fin p.N → Fin p.N → Seed32) → ℝ≥0∞) : mean (unif (Fin p.N → Fin p.N → Seed32)) (fun c =>
    mean (Env.closed.law (each p.N fun l => if l ∈ p.C then some <$> sample (unif (Fin p.N → Seed32)) else pure none : Prog Empty (fun _ => Unit) _))
      fun f => G fun i l => (f l).elim (c i l) (· i)) = mean (unif _) G := by
  have e (l : Fin p.N) : Env.closed.law (if l ∈ p.C then some <$> sample (unif (Fin p.N → Seed32)) else pure none : Prog Empty (fun _ => Unit) _) =
      (unif (Fin p.N → Seed32)).map fun v => if l ∈ p.C then some v else none := by
    split
    · rw [Env.law_map, Env.law_sample]
    · rw [Env.law_pure]; exact (PMF.map_const ..).symm
  let q : (Fin p.N → Fin p.N → Seed32) × (Fin p.N → Fin p.N → Seed32) ≃ (Fin p.N → Fin p.N → Seed32) × (Fin p.N → Fin p.N → Seed32) :=
    ⟨fun y => (fun i l => if l ∈ p.C then y.2 l i else y.1 i l, fun l i => if l ∈ p.C then y.1 i l else y.2 l i),
      fun y => (fun i l => if l ∈ p.C then y.2 l i else y.1 i l, fun l i => if l ∈ p.C then y.1 i l else y.2 l i),
      fun y => Prod.ext (by funext i l; dsimp only; split_ifs <;> rfl) (by funext l i; dsimp only; split_ifs <;> rfl),
      fun y => Prod.ext (by funext i l; dsimp only; split_ifs <;> rfl) (by funext l i; dsimp only; split_ifs <;> rfl)⟩
  have h := mean_unif_equiv q fun y => G y.1
  simp only [mean_unif_prod, mean_const] at h
  simp only [law_each, e, Ladder.each_map, Ladder.each_unif, mean_map]
  refine Eq.trans (congrArg _ (funext fun c => congrArg _ (funext fun f => congrArg G ?_))) h
  funext i l; dsimp only [q, Equiv.coe_fn_mk]; split_ifs <;> rfl
/-- The coins of links may all be drawn at the record. -/
theorem run_once {α : Type} (F : α × Drawn.State p → ℝ≥0∞) (hF : ∀ a s c, s.record = none → F (a, { s with vault.coins := c }) = F (a, s))
    (P : Prog Move Move.Reply α) (s : Drawn.State p) (hs : s.record = none ∧ s.procs = [] ∧ s.disk = []) :
    mean (unif _) (fun c => mean (lawWith (fun x u => Env.closed.law (Drawn.answer κ g H E Ends wide ids x u)) P { s with vault.coins := c }) F) =
      mean (lawWith (once κ g H E Ends wide ids) P s) F := by
  induction P generalizing s with
  | ret a => simp only [lawWith, mean_pure, hF _ _ _ hs.1, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind, ← ih _ s hs]; exact mean_comm ..
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases c : ∃ c, x = .record c ∧ Records κ ids s c
    · obtain ⟨c, rfl, hc⟩ := c
      have el {β : Type} {o : Option β} {a : Except Abort Bytes × Drawn.State p} {f} (h : a.2.record ≠ none) (hf : ∀ x, (f x).2.record ≠ none) :
          (o.elim a f).2.record ≠ none := by cases o; exacts [h, hf _]
      have later (r u) (hu : u.record ≠ none) : lawWith (fun x u => Env.closed.law (Drawn.answer κ g H E Ends wide ids x u)) (k r) u =
          lawWith (once κ g H E Ends wide ids) (k r) u := by
        refine lawWith_congr (Inv := fun u => u.record ≠ none) (fun x u hu => law_answer κ g H E Ends wide ids x u fun _ _ d => hu d.1)
          (fun x u hu r hr => ?_) _ hu
        rw [law_answer κ g H E Ends wide ids x u fun _ _ d => hu d.1] at hr
        cases x <;> simp only [once, both, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
        · rw [hr]; exact hu
        all_goals
          obtain ⟨w, -, rfl⟩ := hr
          simp only [apply]
          repeat' first | exact hu | exact Option.some_ne_none _ | split | with_reducible apply el | intro _
      generalize hL : (fun x u => Env.closed.law (Drawn.answer κ g H E Ends wide ids x u)) = L at later
      simp only [Drawn.answer, once, both, apply, mean_map, if_pos hc]
      refine Eq.trans (congrArg _ (funext fun v => ?_)) ((mean_mixed fun d => mean (lawWith (once κ g H E Ends wide ids) (k (pure []))
        { s with record := some c, vault.coins := d }) F).trans (by
          have := mean_draw (p := p) fun _ _ _ _ _ _ d =>
            mean (lawWith (once κ g H E Ends wide ids) (k (pure [])) { s with record := some c, vault.coins := d }) F
          simp only [mean_const] at this; exact this.symm))
      split
      swap; · exact absurd hc ‹_›
      rw [bind_pure_comp, Env.law_map, mean_map]
      exact congrArg _ (funext fun f => by rw [later _ _ (Option.some_ne_none _)])
    · have same (v) : once κ g H E Ends wide ids x { s with vault.coins := v } =
          (once κ g H E Ends wide ids x s).map fun r => (r.1, { r.2 with vault.coins := v }) := by
        obtain ⟨_, _, _, _, _, _⟩ := s
        obtain ⟨rfl, rfl, rfl⟩ := hs
        cases x <;> simp only [once, both, PMF.map_comp, PMF.pure_map]
        · rfl
        all_goals
          refine congrArg (PMF.map · _) (funext fun w => ?_)
          simp only [apply, Function.comp]
        · split <;> rfl
        · split
          · exact (c ⟨_, rfl, ‹_›⟩).elim
          · split; exact (c ⟨_, rfl, ‹_›⟩).elim; rfl
        · rfl
        all_goals split <;> rfl
      have pre : ∀ r ∈ (once κ g H E Ends wide ids x s).support, r.2.record = none ∧ r.2.procs = [] ∧ r.2.disk = [] := fun r hr => by
        obtain ⟨_, _, _, _, _, _⟩ := s
        obtain ⟨rfl, rfl, rfl⟩ := hs
        cases x <;> simp only [once, both, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
        · rw [hr]; exact ⟨rfl, rfl, rfl⟩
        all_goals obtain ⟨w, -, rfl⟩ := hr; simp only [apply]
        · split <;> exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg fun d => c ⟨_, rfl, d⟩]; exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        all_goals split <;> exact ⟨rfl, rfl, rfl⟩
      have la (v) := law_answer κ g H E Ends wide ids x { s with vault.coins := v } fun d e k => c ⟨d, e, k⟩
      refine Eq.trans (congrArg _ (funext fun v => by rw [la, same, mean_map])) ?_
      rw [mean_comm]
      exact mean_congr _ fun r hr => ih r.1 r.2 (pre r hr)
theorem recorded : Recorded := fun p κ g H E Ends wide ids kem s NG N 𝒜 => by
  have e : whole' κ g H E Ends wide ids s = once κ (merge g s) H E Ends wide ids := by funext x u; cases x <;> rfl
  rw [e]
  exact (run_once κ (merge g s) H E Ends wide ids (fun r => ind (Won H E NG N r.1 r.2 ∨ r.2.Clash)) (fun _ _ _ _ => rfl) 𝒜 (blank kem)
    ⟨rfl, rfl, rfl⟩).ge
theorem project : Project := project_of recorded
end Gyre.Party.Seeds
