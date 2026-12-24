import ExactSeeds.SlotBatch.Proof.Joined.TransferHosts
import ExactSeeds.SlotBatch.Proof.Joined.WholeSingleReads
import SeedEngine.Keyed.Proof.Local
/-! # A chance that holds on all known streams holds on uniform streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash asks give Real real engine Answers)
open SeedEngine.Proof.Honest (rh)
open SeedEngine.Keyed.Proof
open scoped ENNReal
namespace Many

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) {H : Bytes → Out} {α : Type} {k : ℕ}
/-- The streams give these tables. -/
def Gives (g₀ : Raw₀ Y) (g : Raw₁ Y) (t₀ : S.E.Table) (t : Tables S) : Prop :=
  (∀ x z, S.X.parse x = some z → Answers.table (fun u => Y.read₀ z.prog u (g₀ u)) = t₀) ∧ ∀ kid : S.Kid,
    (∀ x z, kid.J.X.parse x = some z → Answers.table (batchValues Y g kid z.prog) = (t kid).1) ∧ Use.table (runValues Y g kid) = (t kid).2
def mixed (h κ : Tables S) : Tables S := fun kid => ((h kid).1.mix (κ kid).1, (h kid).2.mix ∅ (κ kid).2)
variable {Y}
theorem asked_step (given : Whole.Given Y ∅ k 0 0) {g₀ : Raw₀ Y} {h₀ κ₀ : S.E.Table}
    (gives : ∀ x z, S.X.parse x = some z → Answers.table (fun u => Y.read₀ z.prog u (g₀ u)) = h₀.mix κ₀) (c : S.E.Call) (e : Floor S)
    (i : Inv S.X e.1 ∧ e.1.known.isSome) :
    (asked Y g₀ c e).map (fun r => (r.1, dressed r.2.1 h₀ (some fun _ => κ₀), r.2.2)) = rh S.X c (dressed e.1 h₀ (some fun _ => κ₀), e.2) ∧
      ∀ r ∈ (asked Y g₀ c e).support, Inv S.X r.2.1 ∧ r.2.1.known.isSome := by
  have one : (fun r => (r.1, dressed r.2 h₀ (some fun _ => κ₀))) <$> (asks S.X c e.1).via (give fun p u => Y.read₀ p u (g₀ u)) =
      engine S.X c (dressed e.1 h₀ (some fun _ => κ₀)) := by
    by_cases hc : IsFix c
    · obtain ⟨_, rfl⟩ := hc
      simp only [asks, hashOnly_give, engine, map_pure]; rfl
    · refine SeedEngine.Keyed.Proof.step (fun x y h => (given.keys.programs x y h).2.2.1) i.1 hc _ _ _ i.2.symm ?_
      rintro - P - u ⟨x, y, hy, rfl⟩ - -
      rw [Option.getD_some, ← gives x y hy, entries_table]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [SeedEngine.Proof.Honest.rh_eq, ← one, lawWith_map, asked, Common.under, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_leaves (Ends.via (Ends.and (inv_asks i.1 c) (Ends.mono (stepped_asks c e.1) fun _ ⟨_, e⟩ => e.known i.2)) _) _ z hz
theorem early_le (one : OneKey) (given : Whole.Given Y ∅ k 0 0) (B : S.Caller α) {φ : S.Test α} (blind : φ.Blind) {g₀ g h₀ κ₀ h κ}
    (gives : Gives Y g₀ g (h₀.mix κ₀) (mixed h κ)) : early H B φ h₀ κ₀ h κ ≤
      mean (lawWith (asked Y g₀) (played Y H g B φ) (opened S)) fun r => ind r.1 := by
  choose Rel start party step using fun kid => one H Γ G S Y k given g kid (h kid) (κ kid) (gives.2 kid).1 (gives.2 kid).2
  have c := Whole.ToReal.couple_quiet (o := fun _ => false) (h := Tools.early (fun _ => first) keyOf (go H κ) h) (h' := raw Y H g₀ g)
    (Rel := fun u v => u.2 = (dressed v.2.1 h₀ (some fun _ => κ₀), v.2.2) ∧ (Inv S.X v.2.1 ∧ v.2.1.known.isSome) ∧
      ∀ kid, Rel kid (v.1 kid) ((u.1 kid).getD (first (h kid)))) (fun c u v _ r => ?_) (Prog.Calls.none (upper B) 0)
    (s := (fun _ => none, dressed (opened S).1 h₀ (some fun _ => κ₀), fun _ => none)) (t := (Stores.start, opened S))
    ⟨rfl, ⟨(Inv.first _).dressed _ fun _ => rfl, rfl⟩, start⟩
  · rw [played_raw]
    refine (c _ _ (fun _ => ind_le_one _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro ⟨a, w, e⟩ ⟨_, w', e'⟩ ⟨⟨⟩, -, -, r⟩
    refine ind_mono (blind _ _ _ _ fun kid => Eq.trans ?_ (party kid _ _ (r kid)).symm)
    dsimp only
    cases w kid <;> rfl
  · obtain ⟨w, e⟩ := u
    obtain ⟨w', e'⟩ := v
    obtain ⟨rfl, i, r⟩ := r
    rcases c with c | ⟨kid, key, x⟩
    · obtain ⟨a, b⟩ := asked_step given gives.1 c e' i
      simp only [Tools.early, keyOf, Option.elim, go, raw, Common.under, Keys.Ends.both, lawWith_map, lawWith_call, PMF.map_comp, ← a]
      refine fun F F' h1 hF => ?_
      rw [one_mul, add_zero, mean_map, mean_map]
      exact mean_mono _ fun y hy => hF _ _ ⟨rfl, rfl, b y hy, r⟩
    · simp only [Tools.early, keyOf, Option.elim, go, raw, Common.under, Keys.Ends.both, Tools.fill, update_self, Option.getD_some]
      rw [stored_via, closed_still, PMF.map_comp]
      refine .map ((step kid key x w' _ (r kid)).mono ?_ le_rfl le_rfl)
      rintro ⟨a, v⟩ ⟨a', w₁⟩ ⟨e₁, e₂, e₃⟩
      refine ⟨e₁, rfl, i, fun kid' => ?_⟩
      by_cases d : kid' = kid
      · subst d; simpa using e₂
      · have := r kid'
        dsimp only at this e₃
        rw [← e₃ kid' d] at this
        simpa [d] using this

/-! ## The averages -/
theorem table_mix {E : SeedEngine.Setting} [E.Chosen] (a b : E.Table) : (a.mix b).mix (b.mix a) = a :=
  tableEquiv.symm.injective (funext fun u => by
    show entries _ u = entries _ u
    simp only [entries_mix]
    split_ifs <;> rfl)
theorem streams_mix (a b : G.Streams) : (a.mix ∅ b).mix ∅ (b.mix ∅ a) = a := by
  cases a
  simp only [Engine.Streams.mix, Engine.Streams.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext <;> split_ifs <;> rfl
variable (Y) in
/-- The values under all labels of keys. -/
@[reducible] def Val : Y.keying.Other → Type
  | ⟨_, .inl u⟩ => u.Ans
  | ⟨_, .inr u⟩ => u.Ans
instance : (x : Y.keying.Other) → Fintype (Val Y x) | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => inferInstance
instance : (x : Y.keying.Other) → Nonempty (Val Y x) | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => inferInstance
instance vals : Fintype ((x : Y.keying.Other) → Val Y x) := inferInstance
variable (Y) in
def valEquiv : ((x : Y.keying.Other) → Val Y x) ≃ Tables S where
  toFun w kid := (Answers.table fun u => w ⟨kid, .inl u⟩, Use.table fun u => w ⟨kid, .inr u⟩)
  invFun t := fun | ⟨kid, .inl u⟩ => entries (t kid).1 u | ⟨kid, .inr u⟩ => Whole.valuesOf (t kid).2 u
  left_inv w := funext fun | ⟨kid, .inl u⟩ => by cases u <;> rfl | ⟨kid, .inr u⟩ => by cases u <;> rfl
  right_inv _ := rfl
theorem valEquiv_apply (w kid) : valEquiv Y w kid =
    (Answers.table fun u => w ⟨kid, .inl u⟩, Use.table fun u => w ⟨kid, .inr u⟩) := rfl
theorem reads_exact {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {X : E.Profile} (r : K.Reads X 0 0) :
    ∃ Q, K.Alike X Q ∧ ((∃ x y, X.parse x = some y) → ∀ u, (unif (K.Raw u)).map (K.read Q u) = unif u.Ans) := by
  obtain ⟨Q, a⟩ := r.one.resolve_left nofun
  exact ⟨Q, a, fun ⟨x, y, h⟩ u => a x y h ▸ statDist_eq_zero.1 (le_antisymm (r.near x y h u) (statDist_nonneg ..))⟩
theorem mean_gives (given : Whole.Given Y ∅ k 0 0) (ψ : Raw₀ Y → Raw₁ Y → ℝ≥0∞) :
    mean (unif S.E.Table) (fun t₀ => mean (unif (Tables S)) fun t => ⨅ (g₀) (g) (_ : Gives Y g₀ g t₀ t), ψ g₀ g) ≤
      mean (unif (Raw₀ Y)) fun g₀ => mean (unif (Raw₁ Y)) (ψ g₀) := by
  obtain ⟨Q₀, a₀, n₀⟩ := reads_exact given.reads.key
  choose Q a n using fun A => reads_exact (given.reads.batches A)
  let P : Y.keying.Other → Prop := fun | ⟨kid, .inl _⟩ => ∃ x y, kid.J.X.parse x = some y | ⟨_, .inr _⟩ => True
  let f : (x : Y.keying.Other) → Y.keying.Out x → Val Y x := fun | ⟨_, .inl u⟩ => Y.read₁ _ (Q _) u | ⟨_, .inr u⟩ => Y.read₂ u
  have hf (x) (p : P x) : (unif (Y.keying.Out x)).map (f x) = unif (Val Y x) := by
    rcases x with ⟨kid, u | u⟩
    · exact n _ p u
    · exact statDist_eq_zero.1 (le_antisymm (given.reads.runs u) (statDist_nonneg ..))
  rw [← mean_unif_congr tableEquiv, ← Tools.mean_spare (fun _ => ∃ x y, S.X.parse x = some y) (fun u => Y.read₀ Q₀ u) (fun u p => n₀ p u)
    inferInstance inferInstance]
  refine mean_mono _ fun g₀ _ => mean_le _ fun s₀ _ => ?_
  rw [← mean_unif_congr (valEquiv Y), ← Tools.mean_spare P f hf inferInstance inferInstance]
  refine mean_mono _ fun g _ => mean_le _ fun s _ => iInf_le_of_le g₀ (iInf₂_le g ⟨fun x z hz => ?_, fun kid => ⟨fun x z hz => ?_, ?_⟩⟩)
  · simp only [tableEquiv, Equiv.coe_fn_mk]
    refine congrArg Answers.table (funext fun u => ?_)
    rw [if_pos ⟨x, z, hz⟩]
    exact congrFun (congrFun (a₀ x z hz) u) _
  · rw [valEquiv_apply]
    dsimp only
    refine congrArg Answers.table (funext fun u => ?_)
    have p : P ⟨kid, .inl u⟩ := ⟨x, z, hz⟩
    rw [if_pos p]
    exact congrFun (congrFun (a _ x z hz) u) _
  · rw [valEquiv_apply]
    dsimp only
    refine congrArg Use.table (funext fun u => ?_)
    have p : P ⟨kid, .inr u⟩ := trivial
    rw [if_pos p]
    rfl
end Many
open Many

theorem fromRaw_of (one : OneKey) : FromRaw := by
  intro H Γ G S Y k α B φ c given blind all
  let ψ (g₀ : Raw₀ Y) (g : Raw₁ Y) := mean (lawWith (asked Y g₀) (played Y H g B φ) (opened S)) fun r => ind r.1
  let θ (t₀ : S.E.Table) (t : Tables S) := ⨅ (g₀) (g) (_ : Gives Y g₀ g t₀ t), ψ g₀ g
  have fin : onRaw Y H B φ ≠ ⊤ := mean_ne_top _ fun _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
  refine ENNReal.ofReal_le_iff_le_toReal fin |>.1 (le_trans ?_ (mean_gives given ψ))
  rw [← Tools.mean_mix _ table_mix]
  refine le_trans (le_mean _ fun κ₀ _ => ?_) (mean_mono _ fun κ₀ _ => mean_mono _ fun h₀ _ =>
    (Tools.mean_mix mixed (fun a b => funext fun kid => Prod.ext (table_mix ..) (streams_mix ..)) (θ (h₀.mix κ₀))).le)
  rw [mean_comm]
  refine le_mean _ fun κ _ => (ENNReal.ofReal_le_of_le_toReal ((all κ₀ κ).trans_eq (keys_early H B φ κ₀ κ))).trans ?_
  exact mean_mono _ fun h₀ _ => mean_mono _ fun h _ => le_iInf fun g₀ => le_iInf₂ fun g gives => early_le one given B blind gives
end ExactSeeds.SlotBatch.Joined.Proof.Transfer
