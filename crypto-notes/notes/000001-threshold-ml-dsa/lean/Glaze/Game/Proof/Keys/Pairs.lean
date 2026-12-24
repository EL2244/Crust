import Glaze.Game.Proof.Keys.Plan
import Common.Tools.OracleTable
/-! # Channel keys from the table, against keys that are drawn apart -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Piece)
open MoulinUnaided.EngineWire (Suite Wider Input PadInput)
open scoped ENNReal

theorem under_left {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} (E : (z : Z) → σ → PMF (V z × σ)) (ν : (z : Z') → PMF (V' z)) (z T e) :
    under E (keeps ν) (.inl z) (T, e) = (E z e).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_right {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} (E : (z : Z) → σ → PMF (V z × σ)) (ν : (z : Z') → PMF (V' z)) (z T e) :
    under E (keeps ν) (.inr z) (T, e) = (ro ν z T).map fun r => (r.1, r.2, e) := by
  cases h : T z with
  | some v => rw [ro_some _ h, PMF.pure_map]; simp only [under, keeps, h]; exact PMF.pure_map _ _
  | none => rw [ro_none _ h]; simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

variable {G : Setup} {α β : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] {Ψ : Wider Φ} (Ξ : Widest Ψ) (K : After F α)
  (p : Fin G.n → Fin G.n → B32)
abbrev Asked (K : After F α) := (K.Z ⊕ Peers G × ((Input G Piece Piece ⊕ PadInput G) ⊕ VeilInput G)) ⊕ Ora₆ G
/-- Streams under the keys in the table. -/
def fromTable : (x : Asked K) → Table F Φ × Tab K.V → PMF (Two (Streams K Φ) (Ora₆.Ans F Φ) x × Table F Φ × Tab K.V)
  | .inl (.inl z), t => (ro K.ν z t.2).map fun r => (r.1, t.1, r.2)
  | .inl (.inr x), t => (ro Ora₆.law (.pair (p x.1.1 x.1.2)) t.1).map fun r => (Ξ.F r.1 x.2, r.2, t.2)
  | .inr z, t => (ro Ora₆.law z t.1).map fun r => (r.1, r.2, t.2)
/-- Streams under keys that are drawn apart. -/
def apart : (x : Asked K) → Table F Φ × (Peers G → Option Φ.K) × Tab K.V →
    PMF (Two (Streams K Φ) (Ora₆.Ans F Φ) x × Table F Φ × (Peers G → Option Φ.K) × Tab K.V)
  | .inl (.inl z), t => (ro K.ν z t.2.2).map fun r => (r.1, t.1, t.2.1, r.2)
  | .inl (.inr x), t => (ro (V := fun _ => Φ.K) (fun _ => Common.unif _) x.1 t.2.1).map fun r => (Ξ.F r.1 x.2, t.1, r.2, t.2.2)
  | .inr z, t => (ro Ora₆.law z t.1).map fun r => (r.1, r.2, t.2)
def Paired (h : Peers G) : Prop := h.1 ∉ G.C ∧ h.2 ∉ G.C ∧ h.1 < h.2
/-- The table holds a value at the key of an honest pair. -/
def Met (T : Table F Φ) : Prop := ∃ h : Peers G, Paired h ∧ T (.pair (p h.1 h.2)) ≠ none
def Tied (s : Table F Φ × Tab K.V) (t : Table F Φ × (Peers G → Option Φ.K) × Tab K.V) : Prop :=
  (∀ z, (∀ h : Peers G, Paired h → z ≠ .pair (p h.1 h.2)) → s.1 z = t.1 z) ∧ (∀ h : Peers G, Paired h → s.1 (.pair (p h.1 h.2)) = t.2.1 h) ∧ s.2 = t.2.2
theorem met_stays (x) (t) (h : Met p t.1) : ∀ r ∈ (apart Ξ K x t).support, Met p r.2.1 := by
  intro r hr
  rcases x with (z | x) | z <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact h
  · exact h
  · obtain ⟨a, f, n⟩ := h
    refine ⟨a, f, ?_⟩
    rw [show y.2 = _ from (mem_ro _ hy).1]
    by_cases c : Ora₆.pair (p a.1 a.2) = z
    · subst c; simp
    · dsimp only; rwa [update_of_ne c]
theorem keys_le (inj : ∀ h h' : Peers G, Paired h → Paired h' → p h.1 h.2 = p h'.1 h'.2 → h = h')
    (q : Prog (Asked K) (Two (Streams K Φ) (Ora₆.Ans F Φ)) Prop)
    (hq : Only (fun | .inl (.inr x) => x.1.1 ∉ G.C ∧ x.1.2 ∉ G.C ∧ x.1.1 < x.1.2 | _ => True) q) (s t) (h : Tied K p s t ∨ Met p t.1) :
    mean (lawWith (fromTable Ξ K p) q s) (fun r => ind r.1) ≤ mean (lawWith (apart Ξ K) q t) fun r => ind (r.1 ∨ Met p r.2.1) := by
  have sure (q : Prog (Asked K) (Two (Streams K Φ) (Ora₆.Ans F Φ)) Prop) (s t) (m : Met p t.1) :
      mean (lawWith (fromTable Ξ K p) q s) (fun r => ind r.1) ≤ mean (lawWith (apart Ξ K) q t) fun r => ind (r.1 ∨ Met p r.2.1) :=
    (mean_ind_le_one _ _).trans (le_mean _ fun r hr => (ind_pos (.inr (lawWith_inv (Inv := fun t => Met p t.1) (met_stays Ξ K p) q m r hr))).ge)
  induction q generalizing s t with
  | ret a => rw [mean_lawWith_ret, mean_lawWith_ret]; exact ind_mono Or.inl
  | draw l k ih => rw [mean_lawWith_draw, mean_lawWith_draw]; exact mean_mono _ fun b _ => ih b (hq b) s t h
  | ask x k ih =>
    by_cases m : Met p t.1
    · exact sure _ s t m
    obtain ⟨a, b, c⟩ := h.resolve_right m
    rw [mean_lawWith_ask, mean_lawWith_ask]
    rcases x with (z | x) | z
    · simp only [fromTable, apart, mean_map, c]
      exact mean_mono _ fun r _ => ih _ (hq.2 _) _ _ (.inl ⟨a, b, rfl⟩)
    · have f : Paired x.1 := hq.1
      simp only [fromTable, apart, mean_map]
      cases e : t.2.1 x.1 with
      | some v =>
        rw [ro_some _ e, ro_some _ ((b _ f).trans e), mean_pure, mean_pure]
        exact ih _ (hq.2 _) _ _ (.inl ⟨a, b, c⟩)
      | none =>
        rw [ro_none _ e, ro_none _ ((b _ f).trans e), mean_map, mean_map]
        refine mean_mono _ fun v _ => ih _ (hq.2 _) _ _ (.inl ⟨fun z n => ?_, fun g fg => ?_, c⟩)
        · exact (update_of_ne (n _ f) _ _).trans (a z n)
        · by_cases u : g = x.1
          · subst u; simp
          · exact (update_of_ne (fun w => u (inj _ _ fg f (Ora₆.pair.inj w))) _ _).trans ((b g fg).trans
              (MoulinUnaided.EngineWire.update_other _ u _).symm)
    · simp only [fromTable, apart, mean_map]
      by_cases u : ∃ h : Peers G, Paired h ∧ z = .pair (p h.1 h.2)
      · obtain ⟨g, fg, rfl⟩ := u
        refine (mean_le_one _ fun _ => mean_ind_le_one _ _).trans (le_mean _ fun y hy => le_mean _ fun r hr => (ind_pos (.inr ?_)).ge)
        refine lawWith_inv (Inv := fun t => Met p t.1) (met_stays Ξ K p) _ ⟨g, fg, ?_⟩ r hr
        dsimp only; rw [show y.2 = _ from (mem_ro _ hy).1]; simp
      · have n : ∀ h : Peers G, Paired h → z ≠ .pair (p h.1 h.2) := fun h f w => u ⟨h, f, w⟩
        cases e : t.1 z with
        | some v =>
          rw [ro_some _ e, ro_some _ ((a z n).trans e), mean_pure, mean_pure]
          exact ih _ (hq.2 _) _ _ (.inl ⟨a, b, c⟩)
        | none =>
          rw [ro_none _ e, ro_none _ ((a z n).trans e), mean_map, mean_map]
          refine mean_mono _ fun v _ => ih _ (hq.2 _) _ _ (.inl ⟨fun y ny => ?_, fun g fg => ?_, c⟩)
          · by_cases w : y = z
            · subst w; simp
            · dsimp only; rw [update_of_ne w, update_of_ne w]; exact a y ny
          · exact (update_of_ne (n g fg).symm _ _).trans (b g fg)
/-- The real game reads its streams from the table. -/
theorem mean_fromTable (q : Prog (Asked K) (Two (Streams K Φ) (Ora₆.Ans F Φ)) β) (T e) (φ : β → ℝ≥0∞) :
    mean (lawWith (under (ro K.ν) (keeps Ora₆.law)) (q.via (R' := Two K.V (Ora₆.Ans F Φ)) fun
      | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr x) => (Ξ.F · x.2) <$> .ask (.inr (.pair (p x.1.1 x.1.2))) .ret
      | .inr z => .ask (.inr z) .ret) (T, e)) (fun r => φ r.1) = mean (lawWith (fromTable Ξ K p) q (T, e)) fun r => φ r.1 := by
  rw [lawWith_via]
  congr 2; funext x t
  rcases x with (z | x) | z
  · exact (lawWith_call _ (Sum.inl z) _).trans (under_left ..)
  · dsimp only; rw [lawWith_map]
    erw [lawWith_call _ (Sum.inr (Ora₆.pair _)), under_right, PMF.map_comp]; rfl
  · exact (lawWith_call _ (Sum.inr z) _).trans (under_right ..)
/-- The game after the write reads them under keys that are drawn apart. -/
theorem mean_apart (q : Prog (Asked K) (Two (Streams K Φ) (Ora₆.Ans F Φ)) β) (T U e) (φ) :
    mean (lawWith (ro K.ν) ((q.serve (keeps Ora₆.law) T).serve (underKeys Ξ.F) U) e) φ =
      mean (lawWith (apart Ξ K) q (T, U, e)) fun r => φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  congr 2; funext x t
  rcases x with (z | x) | z
  · erw [under_left]; simp only [under, underKeys, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · erw [under_left]
    simp only [under, underKeys, lawWith_map, Suite.lookup, apart]
    cases e : t.2.1 x.1 with
    | some v => rw [ro_some _ e]; simp only [lawWith_pure, PMF.pure_map]
    | none => rw [ro_none _ e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · exact under_right ..

end Glaze.Game.OnKeys
