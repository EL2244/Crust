import Cost.Proof.Stock.Top
import Cost.Statement.StockNamed
/-! # The three programs, with the reductions that they play -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa
open Data (code)
theorem stockNamed : StockNamed := fun L hL => by
  refine ⟨simulating L hL start_made.code (.comp (accepts_made 55 (by decide)).code stateArgs_made.code),
    simulating L hL start_made.code (.comp target_made.code stateArgs_made.code),
    simulating L hL drawn_made.code (.comp msisCode (.pair .id stateArgs_made.code)),
    (size_simulating ..).trans ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)),
    (size_simulating ..).trans ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)),
    (size_simulating ..).trans ((Nat.add_le_add_right (Nat.add_le_add Sized.out Sized.out) _).trans (by decide)),
    fun O ν qs w B hB hw => ?_⟩
  have hq (k) : Law.Calls Sum.isRight (B k) qs := by simpa using hB k
  have first (i : Instance) := (Ex.pure (δ := 0) (J := O.port) (h := start_made.spec O.library i)).mono (n' := 320000000)
    (fun _ _ => id) (by decide)
  have one := simulates (O := O) (α' := Prop) L hL (last := fun (a : Bytes × Sig) s => accepts O.hash 55 (.of s.1.1 s.1.2) a.1 a.2)
    (b := 71000) (n' := fun k => 767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) size_instance first
    (fun a s t u => by
      have := Ex.from (stateArgs_made.spec O.library a s t u) ((accepts_made 55 (by decide)).spec O (code a).size _ a.1 a.2)
      exact this.mono (fun _ _ => sized_le (by decide)) (by omega)) (fun k => O.steps_ge L qs) hq (fun k => (hw k).1) fun k => (hw k).2
  have two := simulates (O := O) (α' := World.Target) L hL
    (last := fun (a : Bytes × Sig) s => recompute O.hash (.of s.1.1 s.1.2) a.1 a.2 >>= fun r => pure (r.1, r.2.1, a.2.z))
    (b := 71000) (n' := fun k => 767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) size_instance first
    (fun a s t u => by
      have := Ex.from (stateArgs_made.spec O.library a s t u) (target_made.spec O (code a).size _ a.1 a.2)
      exact this.mono (fun _ _ => sized_le (by decide)) (by omega)) (fun k => O.steps_ge L qs) hq (fun k => (hw k).1) fun k => (hw k).2
  have three := simulates (O := O) (α' := Vec 5 Fq × Vec 6 Fq) L hL (last := lastMsis O) (b := 71000)
    (n' := fun k => 767000000 + 4 * O.fix + 23000 * O.slope + 20 * k + 2 * (O.slope * k)) size_seed (drawn_made.spec O)
    (fun a s t u => lastMsis_ex a u) (fun k => O.steps_ge L qs) hq (fun k => (hw k).1) fun k => (hw k).2
  have e₁ := mlwe_same (W := .romWith ν) (χ := Stock.key) (D' := toMlwe (.romWith ν) true 55 (toKeyOnly ν L B)) fun a t =>
    (one.2 (a, t)).trans (.of_eq ((congrArg (Prog.bind · _) (serve_simul (ν := ν) L (a, t) (B (a, t)) [])).trans
      ((Law.map_bind ..).trans (Law.map_bind Prod.fst ((B (a, t)).serve (simHost ν L (a, t)) [])
        fun r => accepts O.hash 55 (.of a t) r.1 r.2).symm)))
  have e₂ := stmsis_same (W := .romWith ν) (b₁ := 724481) (b₂ := 724481) (B' := toStmsis (.romWith ν) true (toKeyOnly ν L B)) fun a t =>
    (two.2 (a, t)).trans (.of_eq ((congrArg (Prog.bind · _) (serve_simul (ν := ν) L (a, t) (B (a, t)) [])).trans
      ((Law.map_bind ..).trans (Law.map_bind Prod.fst ((B (a, t)).serve (simHost ν L (a, t)) [])
        fun r => recompute O.hash (.of a t) r.1 r.2 >>= fun y => pure (y.1, y.2.1, r.2.z)).symm)))
  have e₃ := msis_same (W := .romWith ν) (b₁ := 1048182) (b₂ := 1047554) (B' := toMsisStrong ν Stock.key L B) fun a =>
    (three.2 a).trans (.of_eq (congrArg (Prog.draw Stock.key) (funext fun s => by
      refine (congrArg (Prog.bind · _) (serve_simul (ν := ν) L (a, image a.2 s) (B (a, image a.2 s)) [])).trans
        ((Law.map_bind ..).trans (congrArg (Prog.bind _) (funext fun r => ?_)))
      change lastMsis O r.1 ((a, image a.2 s), r.2) = Prog.bind (recompute (overlay ν r.2) _ r.1.1 r.1.2) _
      rw [overlay_layered]
      refine congrArg (Prog.bind _) (funext fun y => congrArg Prog.ret ?_)
      change short a.2 r.1.2.z ((r.2.lookup (y.1 ++ w1Encode y.2.1)).map (·.2.z)) = _
      cases r.2.lookup (y.1 ++ w1Encode y.2.1) <;> rfl)))
  exact ⟨one.1, two.1, three.1, e₁, e₂, e₃⟩
theorem keyOnlyNamed : KeyOnlyNamed := fun full ω hω => by
  obtain ⟨M₁, s₁, h₁⟩ := toMlwe_runs full ω hω; obtain ⟨M₂, s₂, h₂⟩ := toStmsis_runs full
  exact ⟨M₁, M₂, s₁, s₂, fun O env matrix B w hB => ⟨(h₁ O env matrix B w hB).1, (h₂ O env matrix B w hB).1,
    fun _ => mlwe_same (W := O.world env matrix) (h₁ O env matrix B w hB).2, stmsis_same (W := O.world env matrix) (h₂ O env matrix B w hB).2⟩⟩
end Cost.Ladder
