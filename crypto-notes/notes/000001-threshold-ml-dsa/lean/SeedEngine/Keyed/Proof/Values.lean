import SeedEngine.Keyed.Proof.VeiledCalls
import SeedEngine.Keyed.Proof.Exposed
import SeedEngine.Keyed.Proof.Origin
import SeedEngine.Keyed.Proof.Streams
/-! From streams to values. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

/-- The veiled run asks for values under the veiled keys only. -/
theorem veiled_congr (F : K.Fn) (g : K.Streams) {w w' : (y : G.Program × G.Use) → Use.Ans G y.2}
    (e : ∀ P u, u.key ∈ hiddenKeys {G.plus} → w (P, u) = w' (P, u)) (A : K.Holder α) :
    (veiled X S F g A).via (answering w) = (veiled X S F g A).via (answering w') := by
  have route (k : K.Named) (c : G.Ask) : (routeV S F g k c).via (answering w) = (routeV S F g k c).via (answering w') := by
    rcases c with z | ⟨j, P, u⟩
    · rfl
    · simp only [routeV]
      split_ifs with h
      · simp only [via_call, answering, e P u h]
      all_goals rfl
  have host (c : KCall K) (s) : (openedV X S F g c s).via (answering w) = (openedV X S F g c s).via (answering w') := by
    rcases c with c | k | ⟨a, x⟩
    · cases c <;> simp only [openedV, via_map, via_via, via_pure, route]
    all_goals rfl
  simp only [veiled, via_map, via_serve, host]

/-- The streams r under the veiled keys, and g under all others. -/
def merged (g : K.Streams) (r : (u : G.Use) → K.Raw u) : K.Streams
  | .inl u => if u.key ∈ hiddenKeys {G.plus} then r u else g (.inl u)
  | .inr y => g (.inr y)

theorem mean_merged (φ : K.Streams → ℝ≥0∞) :
    mean (unif K.Streams) φ = mean (unif K.Streams) fun g => mean (unif ((u : G.Use) → K.Raw u)) fun r => φ (merged g r) := by
  let f (z : K.Streams × ((u : G.Use) → K.Raw u)) : K.Streams × ((u : G.Use) → K.Raw u) :=
    (merged z.1 z.2, fun u => if u.key ∈ hiddenKeys {G.plus} then z.1 (.inl u) else z.2 u)
  have inv : Involutive f := fun z => by
    refine Prod.ext (funext fun l => ?_) (funext fun u => ?_)
    · rcases l with u | y
      · by_cases h : u.key ∈ hiddenKeys {G.plus} <;> simp only [f, merged, h, if_true, if_false]
      · rfl
    · by_cases h : u.key ∈ hiddenKeys {G.plus} <;> simp only [f, merged, h, if_true, if_false]
  have h := mean_unif_equiv inv.toPerm fun z => φ z.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

theorem mean_oracle {β : Type} (p : Prog G.Hash (Hash.Ans G) β) (φ : β → ℝ≥0∞) :
    mean (G.oracle.law p) φ = mean (lawWith G.oracle.answer p fun _ => none) fun r => φ r.1 := by
  rw [Env.mean_law]; exact mean_pure _ _

theorem mean_drawn (hS : G.plus ∈ S) (F : K.Fn) (A : K.Holder α) (φ : α → ℝ≥0∞) :
    mean (unkeyed X S F A) φ = mean (unif K.Streams) fun g => mean (unif ((u : G.Use) → K.Raw u)) fun r =>
      mean (lawWith G.oracle.answer ((veiled X S F g A).via
        (answering fun y : G.Program × G.Use => K.read y.1 y.2 (r y.2))) fun _ => none) fun o => φ o.1 := by
  rw [unkeyed, mean_bind, mean_merged]
  refine mean_congr _ fun g _ => mean_congr _ fun r _ => ?_
  rw [runOn, exposed_veiled hS F (g := g) fun l hl => ?_, mean_oracle,
    veiled_congr F g (w' := fun y => K.read y.1 y.2 (r y.2)) fun P u h => by simp only [merged, h, if_true]]
  rcases l with u | y
  · simp only [merged, hl u rfl, if_false]
  · rfl

theorem mean_streamed (hX : X.Shaped) (F : K.Fn)
    (A : K.Holder α) (φ : α → ℝ≥0∞) :
    mean (streamed S F (real X) A) φ = mean (unif K.Streams) fun g => mean (unif G.Answers) fun t =>
      mean (lawWith G.oracle.answer ((veiled X S F g A).via
        (answering fun y : G.Program × G.Use => t y.2)) fun _ => none) fun o => φ o.1 := by
  rw [streamed, mean_bind]
  refine mean_congr _ fun g _ => ?_
  rw [sameGame, mean_bind, ← mean_unif_congr tableEquiv]
  refine mean_congr _ fun t _ => ?_
  rw [veiled_tables hX F g (tableEquiv t) _ fun P' u _ _ => (congrFun (entries_table t) u).symm, mean_oracle]

theorem readCost_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (N : Counts) (m apart : ℕ) : 0 ≤ G.readCost N m δ apart := by
  unfold readCost; positivity

theorem ofReal_readCost {δ : ℝ} (hδ : 0 ≤ δ) (N : Counts) (m apart : ℕ) : ENNReal.ofReal (G.readCost N m δ apart) =
    (G.perStep * m : ℕ) * ENNReal.ofReal δ + apart * ((N.calls G : ℝ≥0∞) ^ 2 / Fintype.card G.Dg) := by
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  unfold readCost
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), mul_div_assoc]
  simp only [ENNReal.ofReal_natCast, Nat.cast_mul]

theorem toValues : ToValues := by
  intro G _ X hX K δ apart hK F S hS α A N m hN hm
  refine (statDist_le_iff (readCost_nonneg hK.pos N m apart)).2 (excess_le_of_means fun φ hφ => ?_)
  rw [mean_drawn hS, mean_streamed hX, ofReal_readCost hK.pos, ← mean_add_const]
  refine mean_mono _ fun g _ => ?_
  refine (decode K.read G.oracle.answer (Owns := Owns X) (Bad := fun T => apart = 1 ∧ Clash T) hK.pos
    (fun z T P u h => owns_keep z T P u h) (fun z T h r hr => ⟨h.1, clash_stay z T h.2 r hr⟩) (fun T P₁ P₂ u hb h₁ h₂ => ?_)
    (fun T P₁ u h => ?_) (veiled_reads F g hm) (owned_veiled F g A) hφ).trans ?_
  · rcases hK.one with e | ⟨P, e⟩
    · rw [owns_one (fun c => hb ⟨e, c⟩) h₁ h₂]
    · obtain ⟨x, y, -, hx, rfl, -⟩ := h₁
      obtain ⟨x', y', -, hx', rfl, -⟩ := h₂
      rw [e x y hx, e x' y' hx']
  · obtain ⟨x, y, -, hx, rfl, -⟩ := h
    exact hK.near x y hx u
  · rw [add_comm (_ * ENNReal.ofReal δ), ← add_assoc]
    refine add_le_add_left ?_ _
    rw [← mean_add_const]
    refine mean_mono _ fun t _ => ?_
    rw [mean_add]
    refine add_le_add_right ?_ _
    by_cases e : apart = 1
    · subst e
      simp only [true_and, Nat.cast_one, one_mul]
      refine clash_le ?_
      have := Prog.Calls.via (o' := fun _ => true) (k := 1) (g := answering fun y : G.Program × G.Use => t y.2)
        (fun c => by rcases c with z | y; exacts [Prog.Calls.call z, trivial]) (veiled_hashes (S := S) hX F g hN)
      rwa [one_mul] at this
    · exact (mean_le _ fun r _ => (ind_neg fun h => e h.1).le).trans zero_le

end SeedEngine.Keyed.Proof
