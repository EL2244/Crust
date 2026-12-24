import Graupel.Adaptive.Quantum.Proof.StrongAfter.KeysTools
/-! # After influenced keys: hidden keys are drawn when they are shown, for any verdict -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Common (onBelow)
open Graupel.Adaptive.After.Steady (keyedExtra message_spent cacheOf)
open Graupel.Adaptive.After.Steady.KeyHop (code Cached gatedExtra late_fin)
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Falls.Wide (Dealt Table' Ground Both names pair count_moves side_free)
open Graupel.Falls.Wide.Steady.Ended (closing)
open Graupel.Falls.Wide.Steady.SealHop (goes_pure)
open Graupel.Proof.Whole (sided)
variable {α : Type} {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (fin : Verdict E α) (B : Asking S E α)
namespace Upper
/-- The layer's own steps call the PRF at a picked key at most 512 times for each request. -/
theorem asks {o : Keyed.Call Key names → Bool} (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) (n1 : 1 ≤ n)
     (o1 : ∀ h x k, o (.eval h x k) = false) (o2 : ∀ h, o (.show h) = false) {m : ℕ} (h : Sends (isOra S) B m) :
    (keyed S F n N fin).Own (isOra S) (onBelow o) B (11 * 0 + 512 * m) := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  let w (x : Keyed.Call Key names) : ℕ := (o x).toNat
  have below (x : Keyed.Call Key names) (c : ℕ) (l : w x ≤ c) : (countJudge (sided w 0)).Still (· ≤ ·) c
      (call (Sum.inl x) : Prog _ (Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans) _) (call (Sum.inl x)) := by
    simpa using still_count (φ := 0) (Whole.costs_call (R := Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans)
      (w := sided w 0) (Sum.inl x) l)
  have prf (K x) : (countJudge (sided w 0)).Still (· ≤ ·) 1 ((keyedTools K).prf x) ((keyedTools K).prf x) :=
    .elim (below _ 1 (Bool.toNat_le _)) fun k => below (.ask k x) 1 (Bool.toNat_le _)
  have follows (K P κ) := plain_counts (E := E) (w := sided w 0) P κ (t := keyedTools K) (fun z => side_free w (Ground.top z))
    (fun z => side_free w (Ground.seal z)) (fun z => side_free w (Ground.coin z)) (prf K) (fun k x => below (.ask k x) 1 (Bool.toNat_le _))
    (fun h => below (.show h) 0 (by simp [w, o2])) fun x s => by
      have value (e : Falls.Gate.Edge) := prf K (.gate e.1.1 e.1.2 e.2.1 e.2.2)
      cases x
      · exact (side_free w (Ground.mask _)).map _
      · exact (value _).map _
      · exact Still.mono le (c := 0 + 0 + 128 * 1 + 128 * 1) ((Still.each le fun _ => .ite (.map _ (value _)) (.pure le _)).bind fun _ =>
          (Still.each le fun _ => .ite (.map _ (value _)) (.pure le _)).bind fun _ =>
          (Still.each0 le fun _ => .ite (.map _ (side_free w (Ground.mask _))) (.pure le _)).bind (c' := 0) fun _ => .pure le _) le_rfl
      · exact .pure le _
  have value (K P κ e s) : (countJudge (sided w 0)).Still (· ≤ ·) 0 ((code (E := E) K P κ).value e s) ((code K P κ).value e s) := by
    dsimp only
    split_ifs with c; · exact .pure le _
    have c : K (pair (.gate e.1.1 e.1.2 e.2.1 e.2.2)) = none := Option.not_isSome_iff_eq_none.1 c
    refine .map _ ?_
    simp only [c]
    exact below _ 0 (by simp [w, o1])
  erw [show keyed S F n N fin = _ from ended_eq ..]
  refine closed_own S F n N fin (w := sided w 0) (c := onBelow o) (by rintro (x | z) <;> exact le_rfl) 0 512 n1 (fun k _ _ _ n => k ≤ n)
    (fun _ k _ _ _ n => k ≤ n) (fun _ _ _ _ _ _ => le_trans) (fun _ _ _ _ _ _ _ => le_trans) (fun z => side_free w (Ground.top z))
    (fun _ _ _ _ z => side_free w (Ground.top z)) (fun P κ _ i k s s' m _ => (follows _ P κ).mark (fun _ => none, []) i k s s' m)
    (fun K P κ => message_spent (c := code K P κ) (ρ := ⟨0, 1, 0, 0, 512, 0, 0⟩)
      { follows K P κ with value := fun _ e => count_moves fun s => (value K P κ e s).mono le zero_le_one }
      (fun _ e => count_moves fun s => value K P κ e s) (a := 0) (b := 0) (fun _ _ => goes_pure) (fun _ _ => goes_pure) le_rfl)
    (fun _ => le_rfl) (fun C d k s s' m r => ?_) plain h
  exact ⟨s', (Nat.le_add_right ..).trans r⟩
/-- The order on the last stages. -/
theorem after_le {g₀ g₁ g g₂} (a : Matches g₀ g₁ g g₂) (κ : Dealt) (K : Picked) (own : ∀ i, K (i, i) = none) (F : Primitives E)
     (C) (s : Falls.Gate.Record) (p) :
    let L := ((Keyed.late names PrfInput.dist).fix g₁).under (closing F n N fin Ground.law (fun z => call (Sum.inr (Ground.top z)))
      (code K) (fun _ => keyedExtra K) .start (¬ ·.bad)) g₀
    let L' := (gateAt g₂).under (closing F n N fin Table'.law (fun z => Wide.table (.top z)) (fun P κ => Wide.plain P κ gatedTools)
      (fun _ => gatedExtra) () fun _ => True) (covered g K)
    val L.host L.fin p ((κ, fresh C K, { s with read := fun e => (K e.1).isSome }, 0), []) ≤
      val L'.host L'.fin p ((κ, fresh C K, (), cacheOf g K), some true, { s with read := fun e => (valuesOf g K e).isSome }, valuesOf g K) := by
  intro L L'
  have late := late_fin (g₁ := g₁)
  refine Wide.Steady.Ended.vault_from _ n N fin _ (gateAt g₂) g₀ (covered g K) κ
    (fun m s s' w => Steady.KeyHop.Held g K m.view s.1 () w ∧ Cached g K s.2 s'.2) (fun _ => False) (fun _ _ => False.elim) ?_
    (fun _ z => still_pure _ (fun _ => lawWith_call ..) (law_table (g := covered g K) (z := .top z) (a.top z))) ?_
    (fun x m s s' w r _ _ => Steady.KeyHop.step a _ κ K own x m s.1 s.2 s'.2 w r.1 r.2) p _ _ _ _ _
    ⟨⟨⟨?_, nofun, fun _ _ u => u⟩, fun p k (u : K p = some k) v => (nomatch u.symm.trans v), fun _ => id⟩, fun e u => ?_, fun e x u => ?_⟩
  · rintro b t (u | rfl); exacts [u.elim, late false t]
  · rintro m s _ t _ b ⟨⟨⟨rfl, -⟩, -⟩, -⟩
    refine (late ..).trans_le (le_of_le_of_eq (indB_le ?_) (gate_fin ..).symm)
    simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
  · simp only [valuesOf, Option.isSome_map]; rfl
  · show (0 : Key) = (valuesOf g K e).getD 0
    rw [valuesOf, u]; rfl
  · show (valuesOf g K e).getD 0 = x
    rw [u]; rfl
/-- The two layers, written in stages. -/
def keyedStages := closed S F n N fin Ground.law (fun z => call (Sum.inr (Ground.top z))) (fun P κ => Wide.plain P κ (keyedTools fun _ => none))
  (fun _ => keyedExtra fun _ => none) code (fun K _ => keyedExtra K) .start (¬ ·.bad) fun K γ => pure (K, { γ with read := fun e => (K e.1).isSome }, 0)
def gatedStages := laden S F n N fin (fun z => Wide.table (.top z)) (fun P κ => Wide.plain P κ gatedTools) (fun _ => gatedExtra) ()
  (fun _ => True) fun v _ => call (Sum.inl (Sum.inr v))
theorem keyed_eq : keyed S F n N fin = keyedStages S F n N fin := ended_eq ..
theorem gated_eq : gated S F n N fin = gatedStages S F n N fin := loaded_eq ..
def leftPart : Up.Part ((keyedStages S F n N fin).comp (Keyed.late names PrfInput.dist)) Both.law :=
  ⟨(Wide.leftPart F n N true).e, (Wide.leftPart F n N true).m, (Wide.leftPart F n N true).inj, (Wide.leftPart F n N true).law⟩
def rightPart : Up.Part ((gatedStages S F n N fin).comp Gate.real) Both.law :=
  ⟨(Wide.rightPart F n N true).e, (Wide.rightPart F n N true).m, (Wide.rightPart F n N true).inj, (Wide.rightPart F n N true).law⟩
attribute [local irreducible] padsAt valuesAt in
theorem entry (n1 : 1 ≤ n) :
    (Keyed.late names PrfInput.dist).chance ((keyed S F n N fin).run B) ≤ Game.chance Gate.real ((gated S F n N fin).run B) := by
  rw [keyed_eq, gated_eq, ← chance_comp, ← chance_comp]
  refine Up.compare' (leftPart S F n N fin) (rightPart S F n N fin) B B fun G => (congrArg (·.worth B) (Up.fix_comp ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (·.worth B) (Up.fix_comp ..)).symm)
  let g₀ (z : Ground) : z.Ans := (leftPart S F n N fin).pull G (.inl z)
  let g₁ (z : Keyed.Cell Key (Party × Party) PrfInput) : z.Ans PrfInput.Ans := (leftPart S F n N fin).pull G (.inr z)
  let g (z : Table') : z.Ans := (rightPart S F n N fin).pull G (.inl z)
  let g₂ (z : (Gate.real).Z) : (Gate.real).V z := (rightPart S F n N fin).pull G (.inr z)
  have a : Matches g₀ g₁ g g₂ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  refine closed_le S F n N fin ((Keyed.late names PrfInput.dist).fix g₁) (gateAt g₂) g₀ g rfl (gate_first g₂) n1 (late_fin false)
    (fun _ s _ w => w = (([] : List _), none, s, fun _ => none)) ?_ ?_ ?_ ?_ B
  · exact fun z => still_pure _ (fun _ => lawWith_call ..) (law_table (a.top z))
  · exact fun P κ => Steady.KeyHop.early a P κ
  · rfl
  rintro C d s u _ - rfl G G' l
  refine (congrArg (avg · G) (lawWith_pure ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · G')
    ((Steady.law_load (enter := fun v _ => call (Sum.inl (Sum.inr v))) (picked d C) u g (gateAt g₂).host _).trans
    ((congrArg _ ((lawWith_call ..).trans (gate_load g₂ _ _))).trans (PMF.pure_map ..)))).symm)
  rw [avg_pure, avg_pure]
  let K := picked d C
  refine l _ _ fun h κ p => le_of_le_of_eq ?_ (Wide.Steady.Ended.under_ahead _ n N fin (gateAt g₂) _ (fun _ => rfl) g p _).symm
  exact after_le n N fin a κ _ (fun i => if_pos .rfl) _ C s p
end Upper
set_option exponentiation.threshold 600 in
theorem keyed_le : Keyed := fun S _ F n N _ fin B n1 _ _ plain v m _ gains sends => by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (keyed S F n N fin).σ := .inl (false, (κ, 0), .start, .start)
  have near := keysApart Key _ _ PrfInput.Ans names PrfInput.dist ((keyed S F n N fin).run B) _ (fun _ _ _ a b => a.symm.trans b)
    (Pass.bounds_layer (L := keyed S F n N fin) s₀ (Steady.KeyHop.profile S F n N true fun _ _ => rfl)
      (Upper.asks S F n N fin B plain n1 (fun _ _ _ => rfl) (fun _ => rfl) sends) gains)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  simp only [Gains.under, max_self, mul_zero, zero_add, one_mul, c, show 512 = 2 ^ 9 from rfl] at near
  rw [← chance_comp] at near
  exact Common.chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (Upper.entry S F n N fin B n1) _) le_rfl near
end Graupel.Adaptive.After.Strong
