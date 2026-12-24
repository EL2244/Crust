import MoulinUnaided.Proof.Whole.Crs.ChainExit
import MoulinUnaided.Proof.Whole.Crs.ChainPhase
open Common Common.Hop MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open Function (update)
open scoped ENNReal
open Common (avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' avg_mono avg_comm avg_const avg_add avg_le_one)
open MoulinUnaided.Whole.LatticeCommit (comKeys)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.KeyStore (Store upTo mem_store)
open MoulinUnaided.Whole.KeyStore.Chain (Couples flatRows)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β : Type} {D : Finset (Fin 256)}
attribute [local irreducible] rows Moulin.Engine.Maj.Com.late asked Supply.block Supply.total freshly

abbrev Boxed := Written × (ℕ × Blocks) × Blocks
def Before (i : ℕ) (z : Boxed) (z' : Written × Blocks) : Prop := z.1 = z'.1 ∧ z.2.1 = (0, fun _ => none) ∧ z.2.2 = z'.2 ∧
  ∃ l : Finset Moulin.Engine.Piece, #l ≤ i ∧ ∀ s, z.1.1 (some s) ≠ none → s ∈ l
def Later (z : Boxed) (z' : Written × Blocks) : Prop :=
  (∀ s, z'.1.1 s = (z.1.1 s).or (z.2.1.2 s)) ∧ z.1.2 = z'.1.2 ∧ z.2.2 = z'.2
variable {k : Supply D G} {n i : ℕ} {z : Boxed} {z' : Written × Blocks} {m : Lead G}
theorem read_couples {Rel : Boxed → Written × Blocks → Prop} (s) (h : Later z z')
    (hr : ∀ t, Rel (z.1, z.2.1, t) (z'.1, t)) : Couples ((boxer true n k).read s z) ((keeper (· = n) (n + 1) k).read s z') Rel := by
  obtain ⟨T, c, t⟩ := z
  obtain ⟨T', t'⟩ := z'
  obtain ⟨h1, -, rfl⟩ : _ ∧ _ ∧ t = t' := h
  have h1 : T'.1 s = (T.1 s).or (c.2 s) := h1 s
  simp only [boxer, keeper, h1]
  cases T.1 s
  · cases c.2 s
    exacts [.map _ fun _ _ => ⟨rfl, hr _⟩, .pure (hr _)]
  · exact .pure (hr _)
theorem Before.later (h : Before i z z') : Later z z' :=
  ⟨fun s => by rw [h.2.1, ← h.1, Option.or_none], congrArg _ h.1, h.2.2.1⟩
theorem before_moment (h : Before i z z') (l : i ≤ m.n) (e : m.n ≠ n) :
    Couples ((boxer true n k).lead m z) ((keeper (· = n) (n + 1) k).lead m z') (Before (m.n + 1)) := by
  obtain ⟨T, c, t⟩ := z
  obtain ⟨T', t'⟩ := z'
  obtain ⟨rfl, rfl, rfl, L, hL, hs⟩ : T = T' ∧ c = _ ∧ t = t' ∧ _ := h
  simp only [boxer, keeper, e, if_false, PMF.pure_bind, show m.n < n + 1 ↔ m.n < n by omega]
  refine .map _ fun W hW => ⟨rfl, rfl, rfl, rfl, ?_⟩
  split at hW
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hW
    refine ⟨insert (k.total m) L, (card_insert_le ..).trans (by omega), fun s h => ?_⟩
    by_cases q : s = k.total m
    · exact q ▸ mem_insert_self ..
    · exact mem_insert_of_mem (hs s (by dsimp only at h; rwa [Function.update_of_ne (by simpa using q)] at h))
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hW
    exact ⟨L, by omega, hs⟩
theorem later_moment (h : Later z z') (l : n < m.n) :
    Couples ((boxer true n k).lead m z) ((keeper (· = n) (n + 1) k).lead m z') Later := by
  simp only [boxer, keeper, l.ne', if_false, PMF.pure_bind, show ¬ m.n < n + 1 by omega, show ¬ m.n < n by omega, PMF.pure_map]
  exact .pure h
variable {j : Fin G.R}
theorem again_moment {c} (hk : k.1.blocks j ∈ flatRows.support) (hc : c ∈ (freshly D G).support) (e : m.n ≠ j) :
    (keeper (· = j.val) (j + 1) (renew k j c)).lead m = (keeper (· = j.val) (j + 1) k).lead m := by
  funext z
  simp only [keeper, e, if_false, PMF.pure_bind, Supply.write, renew_total hk (mem_freshly hc), renew_block e]
theorem at_moment (hk : k.1.blocks j ∈ flatRows.support) (h : Before i z z') (l : i ≤ m.n) (e : m.n = j) {φ}
    {φ' : Fresh D G → (Moulin.Engine.Piece × LatticeCommit.Bits) × Written × Blocks → ℝ≥0∞} (one : ∀ r, φ r ≤ 1)
    (hφ : ∀ c ∈ (freshly D G).support, ∀ r s t, Later s t → φ (r, s) ≤ φ' c (r, t)) :
    avg ((boxer true j k).lead m z) φ ≤
      avg (freshly D G) (fun c => avg ((keeper (· = j.val) (j + 1) (renew k j c)).lead m z') (φ' c)) + G.R / 2 ^ 512 := by
  obtain ⟨T, c, t⟩ := z
  obtain ⟨T', t'⟩ := z'
  obtain ⟨rfl, rfl, rfl, L, hL, hs⟩ : T = T' ∧ c = _ ∧ t = t' ∧ _ := h
  have met := (meets_le (k := k) (m := m) L T hs).trans (show (#L : ℝ≥0∞) / 2 ^ 512 ≤ G.R / 2 ^ 512 by
    gcongr; have := j.2; omega)
  have lt : m.n < j + 1 := by omega
  simp only [boxer, keeper, if_pos e, if_pos lt, zero_lt_one, if_true, avg_bind', Shared.Gauss.Tool.Hyb.avg_map, Supply.write]
  rw [avg_comm (freshly D G)]
  refine le_trans ?_ (add_le_add le_rfl met)
  rw [← avg_add]
  refine avg_mono _ fun y => ?_
  cases q : T.1 (some (k.total { m with y := y })) with
  | some b => exact (avg_le_one _ fun _ => one _).trans le_add_self
  | none =>
    refine le_trans ?_ le_self_add
    rw [← block_law (k := k) (m := { m with y := y }) (i := j) e]
    refine avg_le_avg fun c hc => avg_mono _ fun b => hφ c hc _ _ _ ⟨fun s => ?_, ?_, rfl⟩
    · simp only [renew_total hk (mem_freshly hc)]
      by_cases p : s = some (k.total { m with y := y })
      · rw [p, Function.update_self, Function.update_self, q, Option.none_or]
      · rw [Function.update_of_ne p, Function.update_of_ne p, Option.or_none]
    · simp only [renew_total hk (mem_freshly hc), q, Option.isSome_none, Bool.or_false]
variable (name : Moulin.Engine.Digest G → Moulin.Engine.Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Moulin.Engine.Rules G)
theorem worth_exit (hk : k.1.blocks j ∈ flatRows.support) (μ B) (b : Base K) :
    worth D name gate K ρ (boxer true j k) μ B .empty (b, k.first, (0, fun _ => none), fun _ => none) ≤ avg (freshly D G) (fun c =>
      worth D name gate K ρ (keeper (· = j.val) (j + 1) (renew k j c)) μ B .empty (b, k.first, fun _ => none)) + G.R / 2 ^ 512 := by
  have lost (c) : ending K (keeper (· = j.val) (j + 1) (renew k j c)) = ending K (keeper (· = j.val) (j + 1) k) := by
    funext a z; simp only [ending, show (keeper (· = j.val) (j + 1) (renew k j c)).lost = (keeper (· = j.val) (j + 1) k).lost from rfl]
  have rd (c) : (keeper (· = j.val) (j + 1) (renew k j c)).read = (keeper (· = j.val) (j + 1) k).read := rfl
  have first : Before 0 (k.first, (0, fun _ => none), fun _ => none) (k.first, fun _ => none) :=
    ⟨rfl, rfl, rfl, ∅, le_rfl, fun s h => (h rfl).elim⟩
  simp only [worth, lost]
  refine Twin.phases (n := j) (freshly D G) (f := fun r z => ending K (boxer true j k) r.1 z) (h := host K ρ (boxer true j k)) (h' := host K ρ (keeper (· = j.val) (j + 1) k))
    (H := fun c => host K ρ (keeper (· = j.val) (j + 1) (renew k j c))) (Rel := fun i => Both K (Before i)) (Rel' := Both K Later)
    (g := fun r z => ending K (keeper (· = j.val) (j + 1) k) r.1 z)
    (fun c hc x hx => ?_) (fun x i _ _ hx r => host_couples K ρ (fun s z z' r => read_couples s r.later fun _ => ?_) x hx r)
    (fun m i _ _ q l e r => moment_couples K ρ q r.1 (before_moment r.2 l e)) (fun m i z z' φ φ' key l e r one hφ => ?_)
    (fun x _ _ hx r => ?_) (fun a _ _ _ r => ending_le K r.1 (fun h => r.2.later.2.1.trans h) a.1)
    (fun a _ _ r => ending_le K r.1 (fun h => r.2.2.1.trans h) a.1) (fun a _ => ending_one K a.1 _) (serve_twin B (.refl .empty))
    (s := (b, _)) (t := (b, _)) ⟨rfl, first⟩
  · funext z
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | _ | (_ | _) | m
    iterate 9 simp only [host, rd]
    by_cases q : m.Keys
    · simp only [host, again_moment hk hc (hx m rfl q)]
    · simp only [host, if_neg q]
  · exact ⟨r.1, r.2.1, rfl, r.2.2.2⟩
  · simp only [host, if_pos key, Shared.Gauss.Tool.Hyb.avg_map]
    exact at_moment hk r.2 l e (fun _ => one _) fun c hc _ _ _ q => hφ c hc _ _ _ ⟨r.1, q⟩
  · by_cases e : Plain x
    · exact host_couples K ρ (fun s z z' r => read_couples s r fun _ => ⟨r.1, r.2.1, rfl⟩) x e r
    · obtain ⟨m, rfl, q⟩ : ∃ m, x = .lead m ∧ m.Keys := by simpa [Plain] using e
      exact moment_couples K ρ q r.1 (later_moment r.2 (hx m rfl q))
theorem mem_supply {x : Moulin.Engine.M (Store D G)} {k} (h : k ∈ (Moulin.Engine.distM 0 (supply D x)).support) : k.1 ∈ (Moulin.Engine.distM 0 x).support := by
  rw [supply, Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨a, ha, h⟩ := h
  rw [Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨_, -, h⟩ := h
  rw [Moulin.Engine.lawM_pure, PMF.mem_support_pure_iff] at h
  exact h ▸ ha
theorem exits : Exits := fun G F α D name gate K ρ A n hn => by
  obtain ⟨j, rfl⟩ : ∃ j : Fin G.R, j.val = n := ⟨⟨n, hn⟩, rfl⟩
  rw [← avg_renew (i := j) (kept name gate K ρ A _ _ _), ← Shared.Gauss.Tool.Hyb.avg_const (Moulin.Engine.distM 0 (supply D (upTo D j (comKeys 0)))) (_ / _), ← avg_add]
  refine avg_le_avg fun k hk => ?_
  have h := (mem_store (mem_supply hk)).2.1 j
  rw [if_neg (lt_irrefl _), if_pos rfl] at h
  simp only [boxed, kept, played, start, renew_first]
  rw [avg_comm (freshly D G), ← Shared.Gauss.Tool.Hyb.avg_const (lazyT K.ν K.init fun _ => none) (_ / _), ← avg_add]
  exact avg_mono _ fun y => worth_exit name gate K ρ h ..
theorem keying : Keying := fun G D n k h => KeyStore.Chain.keying G D n k.1 (mem_supply h)
end MoulinUnaided.Whole.CrsLayer.Chain
