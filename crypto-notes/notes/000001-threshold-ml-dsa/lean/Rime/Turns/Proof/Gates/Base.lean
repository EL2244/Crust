import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Move
import Common.Hops.Proof.Table
import Common.Tools.Prog
import Rime.Turns.Proof.Plan
/-! # Rime in turns: facts on the inputs of gates, and tables that are fixed in part -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {T : ℕ}
namespace Gate
variable (x : Gate ρ W T) (k k' : Fin ρ.n → Key)
@[simp] theorem needs_fill : (x.fill k).needs = x.needs := rfl
@[simp] theorem fill_fill : (x.fill k).fill k' = x.fill k' := by
  unfold fill; congr 1; funext p; show (if p.1 ∈ x.needs then _ else if p.1 ∈ x.needs then _ else _) = _
  split_ifs <;> rfl
theorem fill_eq : x.fill k = x ↔ ∀ p : ↥(x.S.1 \ x.Wk.1), p.1 ∈ x.needs → k p = x.keys p := by
  constructor
  · intro h p hp
    have : (fun p : ↥(x.S.1 \ x.Wk.1) => if p.1 ∈ x.needs then k p else x.keys p) = x.keys := by
      obtain ⟨a, b, c, d, e, f, g⟩ := x
      simpa [fill] using h
    simpa [hp] using congrFun this p
  · intro h
    obtain ⟨a, b, c, d, e, f, g⟩ := x
    unfold fill; congr 1; funext p
    split_ifs with hp
    · exact h p hp
    · rfl
theorem fill_congr (h : ∀ p ∈ x.needs, k p = k' p) : x.fill k = x.fill k' := by
  unfold fill; congr 1; funext p; split_ifs with hp
  · exact h p hp
  · rfl
theorem fill_none (h : x.needs = ∅) : x.fill k = x := (fill_eq x k).2 fun p hp => by simp [h] at hp
theorem mem_of_needs {p : Fin ρ.n} (h : p ∈ x.needs) : p ∈ x.S.1 \ x.Wk.1 := by
  unfold needs at h; split_ifs at h
  · simp at h
  · exact mem_of_mem_erase (mem_sdiff.1 h).1
end Gate
instance boxCountable1 (z : Side ρ W T) : Countable z.Ans := by cases z <;> infer_instance

section Half
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
/-- The first family is read from the table t. -/
def fixL (t : (z : Z) → V z) : (c : Z ⊕ Z') → Prog Z' V' (Two V V' c) | .inl z => pure (t z) | .inr z => call z
theorem fixed_kept (t : (z : Z) → V z) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T' : Tab V') :
    fixed t (p.serve (keeps ν') T') = lazyT ν' (p.via (fixL t)) T' := by
  induction p generalizing T' with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T')
  | ask c k ih =>
    rcases c with z | z
    · exact ih _ T'
    · show fixed t ((keeps ν' (.inr z) T').bind fun r => (k r.1).serve (keeps ν') r.2) = lazyT ν' (.ask z fun v => (k v).via (fixL t)) T'
      simp only [keeps]
      cases h : T' z with
      | some v => rw [lazyT_ask_some _ h]; exact ih v T'
      | none => rw [lazyT_ask_none _ h]; exact congrArg (ν' z).bind (funext fun v => ih v _)
/-- A bound at each table of the first family, with the second drawn as it is read. -/
theorem split_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) {p p' : Prog (Z ⊕ Z') (Two V V') Bool}
    (h : ∀ t, lazy ν' (p.via (fixL t)) (fun _ => none) true ≤ lazy ν' (p'.via (fixL t)) (fun _ => none) true) :
    lazy (laws ν ν') p (fun _ => none) true ≤ lazy (laws ν ν') p' (fun _ => none) true := by
  have e (q : Prog (Z ⊕ Z') (Two V V') Bool) : lazy (laws ν ν') q (fun _ => none) = lazy ν (aside ν' q) fun _ => none := by
    refine Eq.trans ?_ (moved _ _ _ _ _ ν ν' q _ _).symm
    congr 1
    · funext z; cases z <;> rfl
    · funext z; cases z <;> rfl
  rw [e, e, ← avg_true, ← avg_true]
  refine averaged _ _ _ _ ν _ _ indB indB fun t => ?_
  have f (q : Prog (Z ⊕ Z') (Two V V') Bool) : fixed t (aside ν' q) = lazy ν' (q.via (fixL t)) fun _ => none := by
    rw [aside, fixed_map, fixed_kept, lazy_eq_map]
  change avg _ indB ≤ avg _ indB
  rw [f, f, avg_true, avg_true]; exact h t
/-- A program with no draw that is false on each table that agrees with T is false. -/
theorem lazy_zero (ν : (z : Z) → PMF (V z)) {p : Prog Z V Bool} (hp : NoDraw p) {T : Tab V}
    (h : ∀ g, Agrees T g → eval g p = false) : lazy ν p T true = 0 := by
  rw [PMF.apply_eq_zero_iff, lazy_eq_map, PMF.mem_support_map_iff]
  rintro ⟨r, hr, e⟩
  obtain ⟨g, hg⟩ := exists_agrees ν r.2
  have a := fixed_of_path hp hr hg
  rw [fixed_eval g hp, h g ((grows _ _ r hr).agrees hg), e] at a
  simpa using congrArg (· true) a
/-- Calls that c does not mark leave the marked cells as they are. -/
theorem cells_same {ν : (z : Z) → PMF (V z)} {c : Z → Bool} {p : Prog Z V α} (hp : p.Calls c 0) {T : Tab V} :
    ∀ r ∈ (lazyT ν p T).support, ∀ z, c z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  | draw q k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (hp b) r hb
  | ask y k ih =>
    intro r hr z hz
    have hy : c y = false := by have := hp.1; cases e : c y <;> simp_all
    have hk (v) : (k v).Calls c 0 := by simpa using hp.2 v
    cases e : T y with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (hk v) r hr z hz
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      rw [ih v (hk v) r hv z hz, update_of_ne fun q => by rw [q, hy] at hz; cases hz]
end Half
end Rime.Turns
