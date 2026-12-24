import Block.Engine.Proof.RunLaw
import Block.Engine.Proof.Witness.CopyMember
import Block.Engine.Proof.Witness.CopySeat
import Block.Engine.Proof.Witness.SumKo
import MoulinUnaided.Proof.EngineWitness.Copy
open Common Common.Coin Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (mem_support_family)
export MoulinUnaided.Engine (Witness.mean_entry Witness.mean_parts)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ι α β : Type}

theorem lawD_family_pair [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (p : ι → PartyProg G α) :
    lawD false (family fun i => p i >>= fun a => (a, ·) <$> Coin.unif β) =
      (lawD false (family p)).bind fun a => (PMF.uniformOfFintype (ι → β)).map fun b i => (a i, b i) := by
  rw [lawD_eq, lawD_eq, Moulin.Engine.lawOf_family_bind, Moulin.Engine.lawOf_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [Moulin.Engine.lawOf_family_map, Moulin.Engine.Ker.lawOf_family_flat _ id _ (by rw [Moulin.Engine.lawOf_unif, PMF.map_id]), PMF.map_comp]
  rfl
theorem run_pair (p : PartyProg G α) (q : PartyProg G β) {γ : Type} (f : α → β → Steps G γ) :
    (OptionT.lift p >>= fun a => OptionT.lift q >>= f a).run = (p >>= fun a => (a, ·) <$> q) >>= fun x => (f x.1 x.2).run := by
  simp only [MoulinBlock.Engine.run_lift_bind, bind_assoc, bind_map_left]
attribute [local irreducible] Coin.unif taped drawn family
theorem lifts : Lifts := by
  intro G D g
  let q (j : Party G) : PartyProg G (Tape G × (Fin 3 → Coins G)) :=
    taped j D.L.block >>= fun τ => (τ, ·) <$> Coin.unif (Fin 3 → Coins G)
  have hq (j) : Quiet (q j) := (quiet_taped j).bind fun _ => (Quiet.unif _).map _
  let f (j : Party G) (x : Tape G × (Fin 3 → Coins G)) : PartyProg G (Option (Kept G)) :=
    (if j ∈ D.t.old then x.1.replay D j ∅ x.2 else MoulinBlock.Engine.newcomer j (D.t.to.getD 0)).run
  have h1 (j) : Same false (if j ∈ D.t.old then (do D.party j (← drawn j D.L.block) : Steps G _)
      else MoulinBlock.Engine.newcomer j (D.t.to.getD 0)).run (q j >>= f j) := by
    by_cases hj : j ∈ D.t.old
    · simp only [f, if_pos hj]
      rw [← run_pair (taped j D.L.block) (Coin.unif (Fin 3 → Coins G)) fun τ c => τ.replay D j ∅ c]
      exact fun σ h u => (copied G D j false σ h u).symm
    · simp only [f, if_neg hj]
      exact (Same.drop (hq j) _).symm
  refine (lawD_together_same _ _ _ h1).trans ((lawD_together_quiet _ _ 31 q hq f).trans ?_)
  rw [lawD_family_pair, PMF.bind_bind]
  exact congrArg _ (funext fun τ => PMF.bind_map _ _ _)

theorem mean_family_apart [Fintype ι] [DecidableEq ι] (p : ι → PartyProg G α) (j : ι) (F : (ι → α) → ℝ≥0∞) :
    mean (lawD false (family p)) F = mean (lawD false (family p)) fun v => mean (lawD false (p j)) fun x =>
      F (Function.update v j x) := by
  conv_lhs => rw [lawD_family_first p j]
  simp only [lawD_family_update_pure, mean_bind, mean_map]
  exact mean_comm _ _ _
theorem mean_secs (b : Bool) (F : (Party G → FirstDraws G) → ℝ≥0∞) :
    mean (lawD false (family (taped · b))) (fun τ => F (τ · |>.x)) = mean (lawD false (family (drawn · b))) F := by
  have h (j : Party G) : lawOf (portLaw false) (Tape.x <$> taped j b) = lawOf (portLaw false) (drawn j b) := by
    rw [lawOf_map, ← lawD_eq, ← lawD_eq, lawD_taped, PMF.map_bind]
    refine .trans (congrArg _ (funext fun x => ?_)) (PMF.bind_pure _)
    rw [PMF.map_comp]; exact PMF.map_const _ _
  rw [lawD_eq, lawD_eq, ← Moulin.Engine.lawOf_family_congr _ _ h, Moulin.Engine.lawOf_family_map, mean_map]

section
variable {X Y : Crew G} {D : Scene G}
  (hτ : ∀ j, D.phase (X.τ j).x = D.phase (Y.τ j).x ∧ (X.τ j).x.loose = (Y.τ j).x.loose) (hg : X.g = Y.g)
include hτ
theorem shown_congr : X.val D = Y.val D ∧ X.shown D = Y.shown D := by
  have hv : X.val D = Y.val D := by
    refine congrArg D.L.exact (funext fun x => ?_)
    simp only [Crew.fresh, fresh, fun j => (hτ j).1]
  exact ⟨hv, by funext p c; simp only [Crew.shown, hv]⟩
include hg
theorem ran_congr (hc : X.coins D = Y.coins D) : X.ran D = Y.ran D := by
  have hi : handed D (fun j => (X.τ j).x) = handed D fun j => (Y.τ j).x := by
    funext i; simp only [handed, fun j => (hτ j).1, fun j => (hτ j).2]
  have hf : fresh D (fun j => (X.τ j).x) = fresh D fun j => (Y.τ j).x := by
    funext i; simp only [fresh, fun j => (hτ j).1]
  unfold Crew.ran ran
  rw [hg, hi, hf, hc]
theorem lane_congr (hc : X.coins D = Y.coins D) : (X.late D).lane = (Y.late D).lane := by
  have h (Z : Crew G) : (Z.late D).lane = fun l =>
      ∑ x : Fin 728 × Moulin.Engine.Cell with D.L.Shown D.t x.1 x.2, (Z.coins D).2.1.2 l (.inl x) • (MoulinBlock.Engine.one (.inr x), Z.shown D x.1 x.2) +
        ∑ i : Fin 8388608, (Z.coins D).2.1.2 l (.inr i) • (Z.ran D).2.2.getD i 0 := rfl
  rw [h, h, hc, (shown_congr hτ).2, ran_congr hτ hg hc]
end
theorem late_congr {X Y : Crew G} (D : Scene G) (hτ : X.τ = Y.τ) (hg : X.g = Y.g)
    (hc : X.coins D = Y.coins D) : X.late D = Y.late D := by
  have h : ∀ j, D.phase (X.τ j).x = D.phase (Y.τ j).x ∧ (X.τ j).x.loose = (Y.τ j).x.loose := fun j => by rw [hτ]; exact ⟨rfl, rfl⟩
  have ha : X.after = Y.after := by funext D γ n; simp only [Crew.after, hτ]
  unfold Crew.late
  rw [ran_congr h hg hc, hc, (shown_congr h).2, ha]

def declined (D : Scene G) (X : Crew G) (j : Party G) : ℝ≥0∞ :=
  if (X.τ j).Goes (X.late D) j (Moulin.Engine.challenge (X.coins D).2.2) then 0 else 1
attribute [local irreducible] Crew.ran Crew.shown Tape.Goes Tape.sent
section
variable (W : Crs G → (Party G → Tape G) → Party G → Tape G) (hx : ∀ s τ j, (W s τ j).x = (τ j).x)
  (hw : ∀ s τ j D γ, (W s τ j).Goes D j γ ↔ (τ j).Goes D j γ)
include hx hw
theorem mean_declined (hD : Declines) {t : Task G} {L : Layout G} (g) (hG : G.Ok) (ht : t.Ok) (hL : L.Fits t)
    {j : Party G} (hj : j ∈ t.old) : mean (lawH 0 crs) (fun s => mean (lawD false (family (taped · L.block))) fun τ =>
      mean (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)) fun c =>
        declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨W s τ, c, g⟩ j) ≤ 41 / 100000 := by
  obtain ⟨l, hl⟩ : ∃ l, (t.old.sort (· ≤ ·)).head? = some l := by
    cases h : t.old.sort (· ≤ ·) with
    | nil => exact absurd ((mem_sort (· ≤ ·)).2 hj) (by rw [h]; exact List.not_mem_nil)
    | cons l _ => exact ⟨l, rfl⟩
  have hc (s : Crs G) (X : Crew G) : X.coins ⟨s, t, L, 0, 0, 0, 0⟩ = ((X.c l 0).1, (X.c l 1).2.1, (X.c l 2).2.2) := by
    unfold Crew.coins; rw [hl]; rfl
  have h1 (s : Crs G) (τ : Party G → Tape G) : (mean (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)) fun c =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, c, g⟩ j) = mean (PMF.uniformOfFintype (Coins G)) fun k =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, fun _ _ => k, g⟩ j := by
    refine .trans (congrArg _ (funext fun c => ?_)) ((mean_entry l fun a : Fin 3 → Coins G =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, fun _ _ => ((a 0).1, (a 1).2.1, (a 2).2.2), g⟩ j).trans
      (mean_parts fun k : Coins G => declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, fun _ _ => k, g⟩ j))
    have e : Crew.coins ⟨τ, c, g⟩ ⟨s, t, L, 0, 0, 0, 0⟩ =
        Crew.coins ⟨τ, fun _ _ => ((c l 0).1, (c l 1).2.1, (c l 2).2.2), g⟩ ⟨s, t, L, 0, 0, 0, 0⟩ := by rw [hc, hc]
    unfold declined
    rw [late_congr (Y := ⟨τ, fun _ _ => ((c l 0).1, (c l 1).2.1, (c l 2).2.2), g⟩) _ (by rfl) (by rfl) e, e]
  simp only [h1]
  have h2 (s : Crs G) := mean_family_apart (taped · L.block) j fun τ => mean (PMF.uniformOfFintype (Coins G)) fun k =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨W s τ, fun _ _ => k, g⟩ j
  rw [funext h2, mean_comm]
  refine mean_le _ fun v _ => le_of_eq_of_le ?_ (hD G t L j (fun s x k =>
    Crew.late ⟨W s (Function.update v j x), fun _ _ => k, g⟩ ⟨s, t, L, 0, 0, 0, 0⟩) hG ht hL hj fun s x k =>
      ⟨rfl, rfl, rfl, congrArg Prod.fst (hc s _), fun cu gm => lane_congr (fun i => ?_) rfl (by rw [hc, hc])⟩)
  · simp only [declined, hw, Function.update_self, hc]
  · simp only [hx]
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact ⟨rfl, trivial⟩
    · simp only [Function.update_of_ne hi, and_self]
theorem completes_of (hD : Declines) {t : Task G} {L : Layout G} (g) (hG : G.Ok) (ht : t.Ok) (hF : L.Fits t)
    (whole : Crs G → PMF (Party G → Option (Kept G)))
    (run : Crs G → (Party G → Tape G) → (Party G → Fin 3 → Coins G) → PMF (Party G → Option (Kept G)))
    (hL : ∀ s, whole s = (lawD false (family (taped · L.block))).bind fun τ =>
      (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)).bind fun c => run s τ c)
    (hC : ∀ s ∈ (lawH 0 crs).support, ∀ τ ∈ (lawD false (family (taped · L.block))).support, ∀ c,
      let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨W s τ, c, g⟩
      ∀ out ∈ (X.ran D).1, (∀ j ∈ t.old, (X.τ j).Goes (X.late D) j (Moulin.Engine.challenge (X.coins D).2.2)) →
        ∃ k, run s τ c = .pure k ∧ Settled D k) :
    1 ≤ #t.old * (41 / 100000) + mean (lawH 0 crs) fun s => let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
      mean (whole s) (fun k => if Settled D k then 1 else 0) + halting D g := by
  let D (s : Crs G) : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
  let T := lawD false (family (taped (G := G) · L.block))
  let U := PMF.uniformOfFintype (Party G → Fin 3 → Coins G)
  let ends (s : Crs G) (τ : Party G → Tape G) (c : Party G → Fin 3 → Coins G) : ℝ≥0∞ :=
    mean (run s τ c) fun k => if Settled (D s) k then 1 else 0
  have key : ∀ s ∈ (lawH 0 crs).support, ∀ τ ∈ T.support, ∀ c, 1 ≤ ∑ j ∈ t.old, declined (D s) ⟨W s τ, c, g⟩ j +
      (ends s τ c + if Halts (D s) g (tossed (D s) c) (τ · |>.x) then 1 else 0) := by
    intro s hs τ hτ c
    have h1 := hC s hs τ hτ c
    cases ho : (Crew.ran ⟨W s τ, c, g⟩ (D s)).1 with
    | none =>
      rw [if_pos (show Halts (D s) g (tossed (D s) c) (τ · |>.x) by
        unfold Crew.ran at ho; rw [← Crew.tossed_eq] at ho; simp only [hx] at ho; exact ho)]
      exact le_add_left le_add_self
    | some out =>
      by_cases hall : ∀ j ∈ t.old, (W s τ j).Goes (Crew.late ⟨W s τ, c, g⟩ (D s)) j
          (Moulin.Engine.challenge (Crew.coins ⟨W s τ, c, g⟩ (D s)).2.2)
      · obtain ⟨k, hk, hS⟩ := h1 out ho hall
        have : ends s τ c = 1 := (congrArg (mean · _) hk).trans ((mean_pure _ _).trans (if_pos hS))
        rw [this]; exact le_add_left le_self_add
      · obtain ⟨j, hj⟩ := not_forall.1 hall
        obtain ⟨hj, hn⟩ := Classical.not_imp.1 hj
        refine le_add_right (le_trans (if_neg hn).ge (single_le_sum (f := declined (D s) ⟨W s τ, c, g⟩)
          (fun _ _ => zero_le) hj))
  have lift (s : Crs G) : mean (whole s) (fun k => if Settled (D s) k then 1 else 0) =
      mean T fun τ => mean U (ends s τ) := by
    rw [hL s, mean_bind]
    exact congrArg _ (funext fun τ => mean_bind _ _ _)
  have sign (s : Crs G) (F : Signs → ℝ≥0∞) : (mean U fun c => F (tossed (D s) c)) =
      mean (PMF.uniformOfFintype (Coins G)) fun k => F k.1.2 := by
    obtain ⟨l, hl⟩ : ∃ l, (t.old.sort (· ≤ ·)).head? = some l := by
      obtain ⟨j, hj⟩ := card_pos.1 (two_pos.trans_le (Sum.card_old (D := D s) hG ht).1)
      cases h : t.old.sort (· ≤ ·) with
      | nil => exact absurd ((mem_sort (· ≤ ·)).2 hj) (by rw [h]; exact List.not_mem_nil)
      | cons l _ => exact ⟨l, rfl⟩
    refine .trans (congrArg _ (funext fun c => ?_)) ((mean_entry l fun a : Fin 3 → Coins G => F (a 0).1.2).trans
      (mean_parts fun k : Coins G => F k.1.2))
    unfold tossed; rw [hl]; rfl
  calc (1 : ℝ≥0∞) = mean (lawH 0 (crs (G := G))) fun _ => mean T fun _ => mean U fun _ => 1 := by simp only [mean_const]
    _ ≤ mean (lawH 0 crs) fun s => mean T fun τ => mean U fun c => ∑ j ∈ t.old, declined (D s) ⟨W s τ, c, g⟩ j +
        (ends s τ c + if Halts (D s) g (tossed (D s) c) (τ · |>.x) then 1 else 0) :=
      mean_mono _ fun s hs => mean_mono _ fun τ hτ => mean_mono _ fun c _ => key s hs τ hτ c
    _ = ∑ j ∈ t.old, mean (lawH 0 crs) (fun s => mean T fun τ => mean U fun c => declined (D s) ⟨W s τ, c, g⟩ j) +
        mean (lawH 0 crs) fun s => mean T (fun τ => mean U (ends s τ)) +
          mean T fun τ => mean U fun c => if Halts (D s) g (tossed (D s) c) (τ · |>.x) then 1 else 0 := by
      simp only [mean_add, mean_sum]
    _ ≤ _ := by
      refine add_le_add ((sum_le_card_nsmul _ _ _ fun j hj => mean_declined W hx hw hD g hG ht hF hj).trans
        (nsmul_eq_mul _ _).le) (le_of_eq (congrArg _ (funext fun s => ?_)))
      rw [← lift s, mean_secs L.block fun x => mean U fun c => if Halts (D s) g (tossed (D s) c) x then 1 else 0]
      exact congrArg _ (congrArg _ (funext fun x => sign s fun z => if Halts (D s) g z x then 1 else 0))
end
theorem ranged_family (hR : RangedOf) {b : Bool} {τ : Party G → Tape G}
    (hτ : τ ∈ (lawD false (family (taped · b))).support) (j : Party G) : (τ j).Ranged j :=
  hR G j b (τ j) (by rw [lawD_eq]; exact (mem_support_family _).1 (lawD_eq false (family (taped · b)) ▸ hτ) j)
theorem completes (hC : Calm) (hD : Declines) (hR : RangedOf) (hL : Lifts) : Completes := by
  intro G t L n g hG ht hF hP
  refine ⟨(Sum.card_old (D := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, t, L, 0, 0, 0, 0⟩) hG ht).2, ?_⟩
  refine completes_of (fun _ τ => τ) (fun _ _ _ => rfl) (fun _ _ _ _ _ => .rfl) hD g hG ht hF _ _
    (fun s => hL G ⟨s, t, L, 0, 0, 0, 0⟩ g) fun s hs τ hτ c out ho hall => ?_
  obtain ⟨a, hk, hS, -⟩ := hC G ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, c, g⟩ ⟨hG, ht, ⟨hF, n, hP⟩, rfl, MoulinBlock.Engine.rings_string hs⟩
    (fun j _ => ranged_family hR hτ j) out ho hall
  exact ⟨_, hk, hS⟩
end MoulinBlock.Engine.Witness
