import Stateless.Steps.Proof.Realizes.HopBase
import Stateless.Steps.Proof.Tables
/-! # The chain of coins, level by level

The chain of a proof as five steps in turn, as a program on the oracles alone, and what a table that fixes it holds. -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64 Stream LevelVals FinalPair Weights dealer_level_congr)
open Nunatak.Engine.Check.Field (level pair₁ pair₂ test)
open Nunatak.Engine.Tools (replay)

variable {P : Setup} {Q Memo : Type} {R : Q → Type}
/-- A rule for the levels, from the weights and the points. -/
abbrev Rule (P : Setup) := (ℕ → P.F.E) → (Fin 5 → P.F.E) → Levels P
/-- Each level reads the points before it alone. -/
def Causal (lv : Rule P) : Prop := ∀ w pts pts' (i : Fin 5), (∀ k < i, pts k = pts' k) → lv w pts i = lv w pts' i
theorem causal_const (ms : Levels P) : Causal fun _ _ => ms := fun _ _ _ _ _ => rfl
/-- The honest prover's rule. -/
abbrev honest (T₁ T₂ : Side) (st : Stream P.F) (pv : P.F.E) : Rule P :=
  fun w pts => level P.F T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2 w st pv pts
theorem causal_honest (T₁ T₂ : Side) (st : Stream P.F) (pv : P.F.E) : Causal (honest T₁ T₂ st pv) :=
  fun w pts pts' i h => dealer_level_congr P.F _ _ _ _ _ w st pv pts pts' i h
/-- One level: the next hash and its point. -/
def link (ro : (x : Call P) → Prog Q R (Call.Reply P x)) (salt : B32) (h : B64) (m : LevelVals P.F) :
    Prog Q R (B64 × P.F.Point) := do
  let h' ← ro (.chain salt h m); let z ← ro (.point h'); pure (h', z)
theorem weightsAt_eq (h : Hook P Q R Memo) (VP h₀ : B64) : weightsAt h VP h₀ = weightSeq <$> h.ro (.weights VP h₀) := by
  rw [← bind_pure_comp]; rfl
/-- **The chain in five steps.** -/
theorem chain_eq (h : Hook P Q R Memo) (salt : B32) (VP : B64) {lv : Rule P} (c : Causal lv) : chain h salt VP lv = (do
    let h₀ ← h.ro (.start salt VP)
    let w ← h.ro (.weights VP h₀)
    let a₀ ← link h.ro salt h₀ (lv (weightSeq w) 0 0)
    let a₁ ← link h.ro salt a₀.1 (lv (weightSeq w) ![a₀.2.1, 0, 0, 0, 0] 1)
    let a₂ ← link h.ro salt a₁.1 (lv (weightSeq w) ![a₀.2.1, a₁.2.1, 0, 0, 0] 2)
    let a₃ ← link h.ro salt a₂.1 (lv (weightSeq w) ![a₀.2.1, a₁.2.1, a₂.2.1, 0, 0] 3)
    let a₄ ← link h.ro salt a₃.1 (lv (weightSeq w) ![a₀.2.1, a₁.2.1, a₂.2.1, a₃.2.1, 0] 4)
    pure (lv (weightSeq w) ![a₀.2.1, a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1], (h₀, ![a₀.2.1, a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1]),
      weightSeq w)) := by
  have u₀ (a : P.F.E) : update (0 : Fin 5 → P.F.E) 0 a = ![a, 0, 0, 0, 0] := by funext i; fin_cases i <;> rfl
  have u₁ (a b : P.F.E) : update ![a, 0, 0, 0, 0] 1 b = ![a, b, 0, 0, 0] := by funext i; fin_cases i <;> rfl
  have u₂ (a b d : P.F.E) : update ![a, b, 0, 0, 0] 2 d = ![a, b, d, 0, 0] := by funext i; fin_cases i <;> rfl
  have u₃ (a b d e : P.F.E) : update ![a, b, d, 0, 0] 3 e = ![a, b, d, e, 0] := by funext i; fin_cases i <;> rfl
  have u₄ (a b d e f : P.F.E) : update ![a, b, d, e, 0] 4 f = ![a, b, d, e, f] := by funext i; fin_cases i <;> rfl
  have fold : chain h salt VP lv = (do
      let h₀ ← h.ro (.start salt VP)
      let w ← weightsAt h VP h₀
      let z ← (List.finRange 5).foldlM (fun (z : B64 × (Fin 5 → P.F.E) × Levels P) i => link h.ro salt z.1 (lv w z.2.1 i) >>= fun a =>
        pure (a.1, update z.2.1 i a.2.1, update z.2.2 i (lv w z.2.1 i))) (h₀, 0, 0)
      pure (z.2.2, (h₀, z.2.1), w)) := by simp only [chain, link, bind_assoc, pure_bind]
  simp only [fold, weightsAt_eq, show List.finRange 5 = [0, 1, 2, 3, 4] from rfl, List.foldlM_cons, List.foldlM_nil,
    bind_assoc, pure_bind, bind_map_left, u₀, u₁, u₂, u₃, u₄]
  iterate 7 refine congrArg _ (funext fun _ => ?_)
  congr 2
  funext i
  fin_cases i <;> refine c _ _ _ _ fun k hk => ?_ <;> fin_cases k <;> first | rfl | exact absurd hk (by decide)
/-- The hook on the oracles alone, with the values that `J` names. -/
def onCalls (held : Held P) : Hook P (Call P) (Call.Reply P) Unit := bare call fun x => pure (held x)
theorem link_via (ro : (x : Call P) → Prog Q R (Call.Reply P x)) (salt : B32) (h : B64) (m : LevelVals P.F) :
    (link call salt h m).via ro = link ro salt h m := by simp [link]
theorem weightsAt_via (held : Held P) (h : Hook P Q R Memo) (VP h₀ : B64) :
    weightsAt h VP h₀ = (weightsAt (onCalls held) VP h₀).via h.ro := by simp [weightsAt_eq, onCalls, bare]
theorem chain_via (held : Held P) (h : Hook P Q R Memo) (salt : B32) (VP : B64) {lv : Rule P} (c : Causal lv) :
    chain h salt VP lv = (chain (onCalls held) salt VP lv).via h.ro := by
  simp only [chain_eq _ _ _ c, onCalls, bare, via_bind, via_call, via_pure, link_via]
theorem noDraw_chain {h : Hook P Q R Memo} (hk : ∀ x, NoDraw (h.ro x)) (salt : B32) (VP : B64) {lv : Rule P} (c : Causal lv) :
    NoDraw (chain h salt VP lv) := by
  have l (a m) : NoDraw (link h.ro salt a m) := noDraw_bind (hk _) fun _ => noDraw_bind (hk _) fun _ => trivial
  rw [chain_eq _ _ _ c]
  exact noDraw_bind (hk _) fun _ => noDraw_bind (hk _) fun _ => noDraw_bind (l _ _) fun _ => noDraw_bind (l _ _) fun _ =>
    noDraw_bind (l _ _) fun _ => noDraw_bind (l _ _) fun _ => noDraw_bind (l _ _) fun _ => trivial
/-- A table that fixes a chain fixes its weights, and the chain on its levels; the levels follow the rule, and no point is a node. -/
theorem replay_chain {h : Hook P Q R Memo} {T : Tab R} {salt : B32} {VP : B64} {lv : Rule P} (c : Causal lv) {z}
    (e : replay T (chain h salt VP lv) = some z) : replay T (weightsAt h VP z.2.1.1) = some z.2.2 ∧
      replay T (chain h salt VP fun _ _ => z.1) = some z ∧ z.1 = lv z.2.2 z.2.1.2 ∧ ∀ j x, z.2.1.2 j ≠ P.F.nd x := by
  simp only [chain_eq _ _ _ c, replay_bind_some, replay_pure, Option.some.injEq] at e
  obtain ⟨h₀, e₀, w, ew, a₀, e₁, a₁, e₂, a₂, e₃, a₃, e₄, a₄, e₅, rfl⟩ := e
  refine ⟨by rw [weightsAt_eq, replay_map, ew]; rfl, ?_, rfl, fun j => ?_⟩
  · simp only [chain_eq _ _ _ (causal_const _), replay_bind_some, replay_pure, Option.some.injEq]
    refine ⟨h₀, e₀, w, ew, a₀, ?_, a₁, ?_, a₂, ?_, a₃, ?_, a₄, ?_, rfl⟩
    all_goals
      first | rw [← e₁] | rw [← e₂] | rw [← e₃] | rw [← e₄] | rw [← e₅]
      congr 2
      exact c _ _ _ _ fun k hk => by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  · fin_cases j
    exacts [a₀.2.2, a₁.2.2, a₂.2.2, a₃.2.2, a₄.2.2]

/-! ## Draws under `ahead` -/
variable {J : Party} {held : Held P}
theorem plainDraw_held {x : Draw P} (h : (x.key P).HeldBy J) : plainDraw J held x = pure (held x) := if_pos h
theorem plainDraw_hidden {x : Draw P} (h : ¬ (x.key P).HeldBy J) :
    plainDraw J held x = call (R := Plain.Reply P) (.inr x) := if_neg h
theorem noDraw_plainDraw (x : Draw P) : NoDraw (plainDraw J held x) := by
  unfold plainDraw; split_ifs
  exacts [trivial, noDraw_call _]
theorem noDraw_plainRo (x : Call P) : NoDraw (along plainRo x) := noDraw_along (fun x => noDraw_call (Sum.inl x)) x
theorem noDraw_proveD (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) : NoDraw (onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂)) :=
  noDraw_bind (noDraw_plainDraw _) fun _ => noDraw_bind (noDraw_plainDraw _) fun _ => noDraw_bind (noDraw_plainDraw _) fun _ =>
    noDraw_bind (noDraw_chain noDraw_plainRo _ _ (causal_honest _ _ _ _)) fun _ => trivial
/-- A hidden salt is its cell. -/
theorem salt_tied (Cl : Table P → B64 → Inst P → Prop) {k : KeyName} (hk : ¬ k.HeldBy J) (V₀ : B64) {T : PTab P} {g : Mem P}
    {β : Tabs P} (h : Tied J held T (g, β)) :
    Cp (fun r r' => r.1 = r'.1 ∧ Tied J held r.2 (g, r'.2) ∧ r.2 (.inr (.salt k V₀)) = some r.1 ∧ r'.2.C (.salt (k, V₀)) = some r.1)
      (lawWith (ro (Plain.law P)) (plainDraw J held (.salt k V₀)) T) (lawWith (base Cl) (cell (.salt (k, V₀))) β) := by
  have e : T (.inr (.salt k V₀)) = β.C (.salt (k, V₀)) := h.piece (.salt (k, V₀))
  rw [plainDraw_hidden (x := .salt k V₀) hk, lawWith_call]
  cases c : β.C (.salt (k, V₀)) with
  | some s => rw [cell_old Cl c, ro_some _ (e.trans c)]; exact Coupled.pure ⟨rfl, h, e.trans c, c⟩
  | none =>
    rw [cell_new Cl c, ro_new _ (e.trans c)]
    refine Cp.maps _ fun s => ?_
    dsimp only
    refine ⟨rfl, h.one (.salt (k, V₀)) (.draw (e.trans c) (by rfl) s) (.cell c (by rfl) s) (.refl g) ?_ ?_, put_self .., put_self ..⟩
    · rw [pubOf_draw]; exact h.pub.more (fun _ _ => id) (fun _ _ => id) (extends_put c s) fun x _ => ⟨rfl, rfl⟩
    · simp only [Piece, put_self]
/-- An honest proof on tables of a session's sizes passes the test. -/
theorem honest_test {T₁ T₂ : Side} (hF : Fine T₁ T₂) (hH : Holds T₁ T₂) (st : Stream P.F) (pv : P.F.E) (w : ℕ → P.F.E)
    (pts : Fin 5 → P.F.E) :
    test P.F (pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 w st pts) (pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 w (honest T₁ T₂ st pv w pts) pv pts) := by
  open Nunatak.Engine in
  obtain ⟨-, hfit, hct, -⟩ := sizes_of_le hF.2.1
  have hv : (fun i => Check.Field.vals P.F (honest T₁ T₂ st pv w pts i)) = Check.level (Check.Field.ofBit P.F)
      (Check.Field.nodes P.F) T₁.1 T₁.2.1 T₂.2.1 T₁.2.2 T₂.2.2 w (Check.Field.stream P.F st) pv pts := by
    funext i p
    unfold Check.Field.vals
    split_ifs with hp
    · rfl
    · have := hct i i.isLt
      simp only [Check.level]
      rw [if_neg (by omega)]
  unfold pair₂
  rw [hv, hF.1]
  exact Check.complete _ _ (dealer_nodes_injOn P.F) _ hfit _ _ _ _ hH w _ pv pts
end Stateless.Steps.Ops.Hop
