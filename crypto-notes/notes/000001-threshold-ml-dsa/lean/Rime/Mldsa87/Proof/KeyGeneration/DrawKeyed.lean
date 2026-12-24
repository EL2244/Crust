import Rime.Mldsa87.Proof.KeyGeneration.CountBox
import Rime.Mldsa87.Proof.KeyGeneration.CountGame
import Rime.Mldsa87.Proof.KeyGeneration.DrawWorth
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {X : Type} {Y : X → Type}
abbrev every (G : Setting) (X : Type) : Fin G.W.qRun → X → Prop := fun _ _ => True
abbrev KCall (G : Setting) (X : Type) := Keyed.Call Dig (every G X)
abbrev Route (T : Signer G) (Y : X → Type) := (z : Ora T ⊕ Cell G) →
  Prog (KCall G X ⊕ Ora T ⊕ Cell G) (Two (Keyed.Call.Reply Y (every G X)) (Below T)) (Below T z)
abbrev KProg (T : Signer G) (Y : X → Type) := Prog (KCall G X ⊕ Ora T ⊕ Cell G) (Two (Keyed.Call.Reply Y (every G X)) (Below T))
def side (z : Ora T ⊕ Cell G) : KProg T Y (Below T z) := call (Sum.inr z)
def toBox (x : KCall G X) : KProg T Y (x.Reply Y (every G X)) := call (Sum.inl x)
abbrev isAsk : KCall G X → Bool := (· matches .ask ..)
abbrev KTab (G : Setting) (Y : X → Type) := Tab (Keyed.Cell.Ans (N := Dig) (H := Fin G.W.qRun) Y)
variable (ν : (x : X) → PMF (Y x))
def earlyHost : (x : KCall G X) → Unit → Prog (Keyed.Cell Dig (Fin G.W.qRun) X) (Keyed.Cell.Ans Y) (x.Reply Y (every G X) × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def lateGen {N H : Type} [Fintype N] [Nonempty N] (may : H → X → Prop) : (x : Keyed.Call N may) → List (H × N) →
    Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (x.Reply Y may × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif N) fun n => .ret (n, s ++ [(h, n)])
abbrev lateHost := lateGen (Y := Y) (N := Dig) (every G X)
abbrev early (ρ : Route T Y) := through (lawOf T) ρ (Keyed.Cell.law ν) (earlyHost (G := G) (Y := Y))
abbrev late (ρ : Route T Y) := through (lawOf T) ρ (Keyed.Cell.law ν) (lateHost (G := G) (Y := Y))
theorem keyed_hop (tl : Tools) [∀ x, Countable (Y x)] (fit : Fit T C' ld w) (c : Win) {lv : ℕ} (l : lv < 5) (ρ : Bool → Route T Y)
    (one : ∀ z k, Weigh isAsk k (ρ true (.inl z)) (max k 1)) (few : ∀ b z, Law.Calls (onBelow isAsk) (ρ b z) 1) (B : Caller T) (v : Gains) (M : ℕ) (hv : v.Bounds Op.isOra B)
    (hs : Sends Op.isOra B M) :
    Hop v (calls G w M) (worth₂ C' ld c lv (early ν (ρ true)) (early ν (ρ false)) (fun _ => none, (), fun _ => none) B).toReal
      (worth₂ C' ld c lv (late ν (ρ true)) (late ν (ρ false)) (fun _ => none, [], fun _ => none) B).toReal G.W.qRun G.W.qRun 512 := by
  let L := routed C' ld c lv (lawOf T) ρ
  let o' : KCall G X → Bool := isAsk
  have pr : L.Profile Op.isOra o' fun k => max k 1 := routed_profile C' ld c fun s z k => by
    rw [ask_low C' ld l]; exact weigh_mono (weigh_bind (m := 0) (one z k) fun _ => trivial) le_rfl
  have cut {α : Type} {p : Low T α} (b) (e : Law.Calls (fun _ => true) p (work G w)) : Law.Calls (onBelow o') (p.via (ρ b)) (work G w) := by
    have := calls_via (c' := onBelow o') (k := 1) e fun z => few b z
    rwa [one_mul] at this
  have ow : L.Own Op.isOra (onBelow o') B (calls G w M) := (tl.owns _ _ _ _ _ _ _ _ L _ _ B M hs).1 (fun _ => True) _
    ⟨fun _ _ _ => trivial, fun x s _ _ => spends_of (cut _ (answer_calls fit lv x s)) (leaves_true _), fun a s _ => cut _ (by
      refine Cost.le (cost_ite (cost_pure _) (cost_ite (m := 14) (cost_pure _) ?_)) (by simp only [work]; have := Nat.one_le_pow 2 (G.width + 1) (by omega); omega)
      split
      · exact cost_verdict (fun _ => cost_call _) ..
      · exact (cost_pure _).le (Nat.zero_le _))⟩
  have k := tl.keyed Dig (Fin G.W.qRun) X Y (every G X) ν G.W.qRun (L.run B) (v.under (fun k => max k 1) (calls G w M)) (fun _ => by simp) (by
    convert (tl.passes _ _ _ _ _ _ _ _ L _ o' _ pr).1 ⟨fresh T 0⟩ B v _ ow hv using 2 with x; cases x <;> rfl)
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  simp only [Gains.under, card, Fintype.card_fin, max_self, zero_add, one_mul] at k
  have e := routed_worth C' ld c lv (lawOf T) ρ (Keyed.Cell.law ν) earlyHost () B
  have e' := routed_worth C' ld c lv (lawOf T) ρ (Keyed.Cell.law ν) lateHost [] B
  have a : Keyed.early (every G X) ν = Hop.box (Keyed.Cell.law ν) () (earlyHost (G := G)) fun _ => True := by
    unfold Keyed.early; congr; funext x s; cases x <;> rfl
  have b : Keyed.late (every G X) ν = Hop.box (Keyed.Cell.law ν) [] (lateHost (G := G)) fun _ => True := by
    unfold Keyed.late; congr; funext x s; cases x <;> simp only [lateHost, lateGen] <;> split <;> simp only [*]
  unfold Hop; rw [← e, ← e', ← a, ← b]; generalize (2 : ℝ) ^ 512 = y at k ⊢; exact k
theorem tabled_le {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {μ : (z : Z) → PMF (V z)} {μ' : (z : Z') → PMF (V' z)} {z z'}
    {U : Tab V} {U' : Tab V'} (c : V z → V' z') (law : (μ z).map c = μ' z') (e : (U z).map c = U' z') {F F'}
    (old : ∀ v, U z = some v → F (v, U) ≤ F' (c v, U'))
    (new : U z = none → ∀ v, F (v, update U z (some v)) ≤ F' (c v, update U' z' (some (c v)))) :
    avg (tabled μ z U) F ≤ avg (tabled μ' z' U') F' := by
  cases i : U z with
  | some v => rw [i] at e; rw [tabled_some i, tabled_some e.symm]; exact old v i
  | none => rw [i] at e; rw [tabled_none i, tabled_none e.symm, ← law, avg_map]; exact avg_le_avg fun v _ => new i v
section
variable {σ : Type} {g : (x : KCall G X) → σ → Prog (Keyed.Cell Dig (Fin G.W.qRun) X) (Keyed.Cell.Ans Y) (x.Reply Y (every G X) × σ)}
  {ρ : Route T Y} {z : Ora T ⊕ Cell G} {U : Tab (Below T)} {s : σ} {K : KTab G Y} {F : Below T z → Tab (Below T) × σ × KTab G Y → ℝ≥0∞}
theorem val_through : val (through (lawOf T) ρ (Keyed.Cell.law ν) g) F (call z) (U, s, K) =
    val (beside (beside (tabled (Keyed.Cell.law ν)) g) (keeps (lawOf T))) F (ρ z) (U, s, K) := val_call ..
theorem through_side (e : ρ z = side z) : val (through (lawOf T) ρ (Keyed.Cell.law ν) g) F (call z) (U, s, K) =
    avg (tabled (lawOf T) z U) fun r => F r.1 (r.2, s, K) := by
  rw [val_through, e]; refine (val_call _ (Sum.inr z) ..).trans ((avg_beside ..).trans ?_)
  cases i : U z with
  | some v => simp only [keeps, i, tabled_some i, val_pure]
  | none => simp only [keeps, i, tabled_none i, val_map, val_sample]
theorem through_box {x : KCall G X} (f) (e : ρ z = f <$> toBox x) :
    val (through (lawOf T) ρ (Keyed.Cell.law ν) g) F (call z) (U, s, K) =
    val (tabled (Keyed.Cell.law ν)) (fun r K' => F (f r.1) (U, r.2, K')) (g x s) K := by
  rw [val_through, e, val_map]; refine (val_call _ (Sum.inl x) ..).trans ((avg_beside ..).trans ?_)
  simp only [keeps, val_map, val_call, avg_beside]
theorem through_pure {a} (e : ρ z = pure a) : val (through (lawOf T) ρ (Keyed.Cell.law ν) g) F (call z) (U, s, K) = F a (U, s, K) := by
  rw [val_through, e, val_pure]
end
end Rime.Mldsa87.Keygen.Couple
