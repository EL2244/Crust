import Gyre.Async.Proof.Keys.Chance
import Gyre.Async.Proof.Keys.ReduceRest
import Gyre.Async.Quantum.Proof.Rule.LuckClass
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Gyre.Async.Coupling.Luck
open Gyre.Async.Base.CoverRun (nodes nodes_loc nodes_finite)
open Gyre.Async.Coupling.Cover (hz hz_loc hz_pack pack)
open Common (mean ind mean_le mean_mono mean_add mean_comm)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {I : Idx L} {E : Coupling.Env L} {a : Foe L}

theorem le_swap {α β : Type} {p : PMF α} {p' : PMF β} {g : α → β → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ b, mean p (fun a => g a b) ≤ c) : mean p (fun a => mean p' fun b => g a b) ≤ c := by
  rw [mean_comm]
  exact mean_le _ fun b _ => h b
def valC (E : Coupling.Env L) (a : Foe L) (C : EnvU L → (Bytes → Common.Out) → Luck.Cls L) (ω : Ω I) : ℝ≥0∞ :=
  let U : EnvU L := ⟨E, ω.υ, ω.ς, ω.π⟩
  worth (reshare U ω.H ω.τ) (fun _ σ => ind ((creader (C U ω.H) U ω.H).E ω.τ σ)) a .init
def valM (E : Coupling.Env L) (a : Foe L) (ω : Ω I) : ℝ≥0∞ := let U : EnvU L := ⟨E, 0, ω.ς, ω.π⟩
  worth (reshare (U.at ω.υ) ω.H ω.τ) (fun _ σ => ind ((readerM U ω.H ω.τ E.p.eps).E ω.υ σ)) a .init
theorem luck_split (hE : E.Fit) (ω : Ω I) :
    worth (realH E ω) (fun _ σ => ind (¬ (E.c ω).NoLuck σ)) a .init ≤
      valC E a clsD ω + valC E a clsG ω + valC E a clsK ω + valM E a ω := by
  let h := realH E ω
  show worth h _ a .init ≤ worth h _ a .init + worth h _ a .init + worth h _ a .init + worth h _ a .init
  rw [← worth_add, ← worth_add, ← worth_add]
  refine worth_mono (J := fun σ => ∃ l : List (Call₂ (V L)), l.foldl (fun s c => (h c s).2) .init = σ)
    (fun c s ⟨l, e⟩ => ⟨l ++ [c], by rw [List.foldl_append, e]; rfl⟩) (fun f σ ⟨l, e⟩ => ?_) a _ ⟨[], rfl⟩
  have e' : (stage h (play f l) .init l.length).st = σ := (stage_play f l _).trans e
  by_cases hn : (E.c ω).NoLuck σ
  · exact le_trans (le_of_eq (if_neg (not_not.2 hn))) zero_le
  have k := luck_cases (ω := ω) (a := play f l) (n := l.length) hE (fun k => hn (e' ▸ k))
  subst e'
  exact (ind_le_one _).trans k

attribute [local irreducible] creader readerM worth in
theorem lucky : Lucky L := fun E H a b x e hE hn hR => by
  obtain ⟨V₀, hV₀⟩ := Cover.named (fun z₀ => nodes_loc (fun c s => hz_loc E H z₀ c s) a .init)
    fun z => nodes_finite (hz E H z) a .init
  let U₀ : EnvU L := ⟨E, 0, 0, 0⟩
  refine ⟨cands V₀ (cand (clsD U₀ H)) ∪ cands V₀ (cand (clsG U₀ H)) ∪ cands V₀ (cand (clsK U₀ H)),
    cands V₀ (candM E.p.toSetup), fun I hH hS hM => ?_⟩
  subst hH
  have hV (τ υ r π) : ∀ v ∈ CoverRun.nodes (reshare ⟨E, υ, bytes I.R r, π⟩ I.H τ) a .init, v ∈ V₀ :=
    hV₀ (Cover.pack τ υ (table I.R r) π)
  have pos (k : ℝ) (hk : 0 ≤ k) : 0 ≤ k * E.p.eps / (6 * q ^ 16) := by positivity
  have one (C : EnvU L → (Bytes → Common.Out) → Luck.Cls L) (w k : ℕ)
      (hC : ∀ υ ς π, CFit (C ⟨E, υ, ς, π⟩ I.H) ⟨E, υ, ς, π⟩ I.H w ((k * E.p.eps : ℕ) / sixQ))
      (hb : ∀ U τ y a, drop (degree (sidOf y).committee) a ∈ (C U I.H).bad τ y → a ∈ (C U I.H).bad τ y)
      (hc : ∀ U, cands V₀ (cand (C U I.H)) ⊆ I.S) : let ε : ℝ := k * E.p.eps / (6 * q ^ 16)
      avg (I := I) (valC E a C) ≤ .ofReal ((√(b * w * ε + e ε) + x ε) ^ 2) := by
    intro ε
    rw [avg, mean_omega]
    refine le_swap fun y => le_swap fun v => le_swap fun r => le_swap fun π => le_swap fun z => le_swap fun t =>
      le_swap fun β => le_swap fun o => ?_
    let U : EnvU L := ⟨E, inField (·.s) (table I.M v), bytes I.R r, table I.P π⟩
    have fit : CFit (C U I.H) U I.H w (.ofReal ε) := by
      rw [← share_eq]
      exact hC _ _ _
    exact class_near (C := C U I.H) (U := U) (S := I.S) (pos k k.cast_nonneg) fit (hb U)
      (hR ε (pos k k.cast_nonneg)).2.2 hn (fun τ => hV τ _ r _) (hc U)
  have hD := one clsD 30 7 (fun _ _ _ => fitD hE) (fun _ _ => badD_drop) fun U => by
    rw [(cand_eq U U₀ _).1]
    exact (Finset.subset_union_left.trans Finset.subset_union_left).trans hS
  have hG := one clsG 1 28 (fun _ _ _ => fitG hE) (fun _ _ => badG_drop) fun U => by
    rw [(cand_eq U U₀ _).2.1]
    exact (Finset.subset_union_right.trans Finset.subset_union_left).trans hS
  have hK := one clsK 29 4 (fun _ _ _ => fitK hE) (fun _ _ => badK_drop) fun U => by
    rw [(cand_eq U U₀ _).2.2]
    exact Finset.subset_union_right.trans hS
  have hM' : let ε : ℝ := 6 * E.p.eps / (6 * q ^ 16)
      avg (I := I) (valM E a) ≤ .ofReal ((√(b * 31 * ε + e ε) + x ε) ^ 2) := by
    intro ε
    rw [avg, mean_omega]
    refine mean_le _ fun f _ => mean_le _ fun y _ => le_swap fun r => le_swap fun π => le_swap fun z => le_swap fun t =>
      le_swap fun β => le_swap fun o => ?_
    exact classM_near (U := ⟨E, 0, bytes I.R r, table I.P π⟩) (τ := inField sidOf (table I.S f)) (S := I.M) (hR ε (pos 6 (by norm_num))).2.2 hn
      (fun υ => hV _ υ r _) hM
  refine (mean_mono _ fun ω _ => luck_split hE ω).trans ?_
  rw [mean_add, mean_add, mean_add]
  refine (add_le_add (add_le_add (add_le_add hD hG) hK) hM').trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  simp only [luck, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc, Nat.cast_ofNat,
    Nat.cast_one]
end Gyre.Async.Rule
