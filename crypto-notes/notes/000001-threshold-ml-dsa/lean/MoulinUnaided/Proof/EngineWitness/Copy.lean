import Moulin.Proof.Engine.KerLaw
import Moulin.Proof.Engine.RunLaw
import MoulinUnaided.Proof.EngineWitness.CopyMember
import MoulinUnaided.Proof.EngineWitness.CopySeat
import MoulinUnaided.Proof.EngineWitness.SumKo
open Common Common.Coin Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Moulin.Engine.Setup} {ι α β : Type}

theorem lawD_family_pair [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (p : ι → Moulin.Engine.PartyProg G α) :
    Moulin.Engine.lawD false (Moulin.Engine.family fun i => p i >>= fun a => (a, ·) <$> Coin.unif β) =
      (Moulin.Engine.lawD false (Moulin.Engine.family p)).bind fun a => (PMF.uniformOfFintype (ι → β)).map fun b i => (a i, b i) := by
  rw [Moulin.Engine.lawD_eq, Moulin.Engine.lawD_eq, Moulin.Engine.lawOf_family_bind, Moulin.Engine.lawOf_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [Moulin.Engine.lawOf_family_map, Moulin.Engine.Ker.lawOf_family_flat _ id _ (by rw [Moulin.Engine.lawOf_unif, PMF.map_id]), PMF.map_comp]
  rfl
theorem run_pair (p : Moulin.Engine.PartyProg G α) (q : Moulin.Engine.PartyProg G β) {γ : Type} (f : α → β → Moulin.Engine.Steps G γ) :
    (OptionT.lift p >>= fun a => OptionT.lift q >>= f a).run = (p >>= fun a => (a, ·) <$> q) >>= fun x => (f x.1 x.2).run := by
  simp only [Moulin.Engine.run_lift_bind, bind_assoc, bind_map_left]
attribute [local irreducible] Coin.unif taped Moulin.Engine.drawn Moulin.Engine.family
theorem lifts : Lifts := by
  intro G D g
  let q (j : Moulin.Engine.Party G) : Moulin.Engine.PartyProg G (Tape G × (Fin 3 → Moulin.Engine.Coins G)) := taped j >>= fun τ => (τ, ·) <$> Coin.unif (Fin 3 → Moulin.Engine.Coins G)
  have hq (j) : Moulin.Engine.Quiet (q j) := (quiet_taped j).bind fun _ => (Moulin.Engine.Quiet.unif _).map _
  let f (j : Moulin.Engine.Party G) (x : Tape G × (Fin 3 → Moulin.Engine.Coins G)) : Moulin.Engine.PartyProg G (Option (Moulin.Engine.Kept G)) :=
    (if j ∈ D.t.old then x.1.replay D j ∅ x.2 else Moulin.Engine.newcomer j (D.t.to.getD 0)).run
  have h1 (j) : Moulin.Engine.Same false (if j ∈ D.t.old then (do D.party j (← Moulin.Engine.drawn j) : Moulin.Engine.Steps G _)
      else Moulin.Engine.newcomer j (D.t.to.getD 0)).run (q j >>= f j) := by
    by_cases hj : j ∈ D.t.old
    · simp only [f, if_pos hj]
      rw [← run_pair (taped j) (Coin.unif (Fin 3 → Moulin.Engine.Coins G)) fun τ c => τ.replay D j ∅ c]
      exact fun σ h u => (copied G D j false σ h u).symm
    · simp only [f, if_neg hj]
      exact (Moulin.Engine.Same.drop (hq j) _).symm
  refine (lawD_together_same _ _ _ h1).trans ((lawD_together_quiet _ _ 31 q hq f).trans ?_)
  rw [lawD_family_pair, PMF.bind_bind]
  exact congrArg _ (funext fun τ => PMF.bind_map _ _ _)

theorem mean_entry [Fintype ι] [Fintype α] [Nonempty α] [i : Fintype (ι → α)] (l : ι) (f : α → ℝ≥0∞) :
    mean (PMF.uniformOfFintype (ι → α)) (fun v => f (v l)) = mean (PMF.uniformOfFintype α) f := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [mean_flat_update l]
  simp only [Function.update_self, mean_const]
theorem mean_parts {A B C : Type} [Fintype (A × B × C)] [Nonempty (A × B × C)] (f : A × B × C → ℝ≥0∞) :
    mean (PMF.uniformOfFintype (Fin 3 → A × B × C)) (fun a => f ((a 0).1, (a 1).2.1, (a 2).2.2)) =
      mean (PMF.uniformOfFintype (A × B × C)) f := by
  let e : (Fin 3 → A × B × C) ≃ (Fin 3 → A × B × C) :=
    ⟨fun a i => ((a i).1, (a (i + 1)).2.1, (a (i + 2)).2.2), fun b i => ((b i).1, (b (i + 2)).2.1, (b (i + 1)).2.2),
      fun a => by funext i; fin_cases i <;> rfl, fun a => by funext i; fin_cases i <;> rfl⟩
  exact (mean_flat_perm e fun b => f (b 0)).trans (mean_entry 0 f)
theorem mean_family_apart [Fintype ι] [DecidableEq ι] (p : ι → Moulin.Engine.PartyProg G α) (j : ι) (F : (ι → α) → ℝ≥0∞) :
    mean (Moulin.Engine.lawD false (Moulin.Engine.family p)) F = mean (Moulin.Engine.lawD false (Moulin.Engine.family p)) fun v => mean (Moulin.Engine.lawD false (p j)) fun x =>
      F (Function.update v j x) := by
  conv_lhs => rw [lawD_family_first p j]
  simp only [lawD_family_update_pure, mean_bind, mean_map]
  exact mean_comm _ _ _
theorem mean_secs (F : (Moulin.Engine.Party G → Moulin.Engine.FirstDraws G) → ℝ≥0∞) :
    mean (Moulin.Engine.lawD false (Moulin.Engine.family taped)) (fun τ => F (τ · |>.x)) = mean (Moulin.Engine.lawD false (Moulin.Engine.family Moulin.Engine.drawn)) F := by
  have h (j : Moulin.Engine.Party G) : Moulin.Engine.lawOf (Moulin.Engine.portLaw false) (Tape.x <$> taped j) = Moulin.Engine.lawOf (Moulin.Engine.portLaw false) (Moulin.Engine.drawn j) := by
    rw [Moulin.Engine.lawOf_map, ← Moulin.Engine.lawD_eq, ← Moulin.Engine.lawD_eq, lawD_taped, PMF.map_bind]
    refine .trans (congrArg _ (funext fun x => ?_)) (PMF.bind_pure _)
    rw [PMF.map_comp]; exact PMF.map_const _ _
  rw [Moulin.Engine.lawD_eq, Moulin.Engine.lawD_eq, ← Moulin.Engine.lawOf_family_congr _ _ h, Moulin.Engine.lawOf_family_map, mean_map]

section
variable {X Y : Crew G} {D : Moulin.Engine.Scene G}
  (hτ : ∀ j, D.phase (X.τ j).x = D.phase (Y.τ j).x ∧ (X.τ j).x.loose = (Y.τ j).x.loose) (hg : X.g = Y.g)
include hτ
theorem shown_congr : X.val D = Y.val D ∧ X.shown D = Y.shown D := by
  have hv : X.val D = Y.val D := by
    refine congrArg D.L.exact (funext fun x => ?_)
    simp only [Crew.fresh, fresh, fun j => (hτ j).1]
  exact ⟨hv, by funext p c; simp only [Crew.shown, hv]⟩
include hg
theorem ran_congr : X.ran D = Y.ran D := by
  have hi : handed D (fun j => (X.τ j).x) = handed D fun j => (Y.τ j).x := by
    funext i; simp only [handed, fun j => (hτ j).1, fun j => (hτ j).2]
  have hf : fresh D (fun j => (X.τ j).x) = fresh D fun j => (Y.τ j).x := by
    funext i; simp only [fresh, fun j => (hτ j).1]
  unfold Crew.ran ran
  rw [hg, hi, hf]
theorem lane_congr (hc : X.coins D = Y.coins D) : (X.late D).lane = (Y.late D).lane := by
  have h (Z : Crew G) : (Z.late D).lane = fun l =>
      ∑ x : Fin 192 × Moulin.Engine.Cell with D.L.Shown D.t x.1 x.2, (Z.coins D).2.1.2 l (.inl x) • (Moulin.Engine.one (.inr x), Z.shown D x.1 x.2) +
        ∑ i : Fin 2097152, (Z.coins D).2.1.2 l (.inr i) • (Z.ran D).2.2.getD i 0 := rfl
  rw [h, h, hc, (shown_congr hτ).2, ran_congr hτ hg]
end
theorem late_congr {X Y : Crew G} (D : Moulin.Engine.Scene G) (hτ : X.τ = Y.τ) (hg : X.g = Y.g)
    (hc : X.coins D = Y.coins D) : X.late D = Y.late D := by
  have h : ∀ j, D.phase (X.τ j).x = D.phase (Y.τ j).x ∧ (X.τ j).x.loose = (Y.τ j).x.loose := fun j => by rw [hτ]; exact ⟨rfl, rfl⟩
  have ha : X.after = Y.after := by funext D γ n; simp only [Crew.after, hτ]
  unfold Crew.late
  rw [hc, (shown_congr h).2, ran_congr h hg, ha]

def declined (D : Moulin.Engine.Scene G) (X : Crew G) (j : Moulin.Engine.Party G) : ℝ≥0∞ :=
  if (X.τ j).Goes (X.late D) j (Moulin.Engine.challenge (X.coins D).2.2) then 0 else 1
attribute [local irreducible] Crew.ran Crew.shown Tape.Goes Tape.sent
section
variable (W : Moulin.Engine.Crs G → (Moulin.Engine.Party G → Tape G) → Moulin.Engine.Party G → Tape G) (hx : ∀ s τ j, (W s τ j).x = (τ j).x)
  (hw : ∀ s τ j D γ, (W s τ j).Goes D j γ ↔ (τ j).Goes D j γ)
include hx hw
theorem mean_declined (hD : Declines) {t : Moulin.Engine.Task G} {L : Moulin.Engine.Layout G} (g) (hG : G.Ok) (ht : t.Ok) (hL : L.Fits t)
    {j : Moulin.Engine.Party G} (hj : j ∈ t.old) : mean (lawH 0 Moulin.Engine.crs) (fun s => mean (Moulin.Engine.lawD false (Moulin.Engine.family taped)) fun τ =>
      mean (PMF.uniformOfFintype (Moulin.Engine.Party G → Fin 3 → Moulin.Engine.Coins G)) fun c =>
        declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨W s τ, c, g⟩ j) ≤ 197 / 1000000 := by
  obtain ⟨l, hl⟩ : ∃ l, (t.old.sort (· ≤ ·)).head? = some l := by
    cases h : t.old.sort (· ≤ ·) with
    | nil => exact absurd ((mem_sort (· ≤ ·)).2 hj) (by rw [h]; exact List.not_mem_nil)
    | cons l _ => exact ⟨l, rfl⟩
  have hc (s : Moulin.Engine.Crs G) (X : Crew G) : X.coins ⟨s, t, L, 0, 0, 0, 0⟩ = ((X.c l 0).1, (X.c l 1).2.1, (X.c l 2).2.2) := by
    unfold Crew.coins; rw [hl]; rfl
  have h1 (s : Moulin.Engine.Crs G) (τ : Moulin.Engine.Party G → Tape G) : (mean (PMF.uniformOfFintype (Moulin.Engine.Party G → Fin 3 → Moulin.Engine.Coins G)) fun c =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, c, g⟩ j) = mean (PMF.uniformOfFintype (Moulin.Engine.Coins G)) fun k =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, fun _ _ => k, g⟩ j := by
    refine .trans (congrArg _ (funext fun c => ?_)) ((mean_entry l fun a : Fin 3 → Moulin.Engine.Coins G =>
      declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, fun _ _ => ((a 0).1, (a 1).2.1, (a 2).2.2), g⟩ j).trans
      (mean_parts fun k : Moulin.Engine.Coins G => declined ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, fun _ _ => k, g⟩ j))
    have e : Crew.coins ⟨τ, c, g⟩ ⟨s, t, L, 0, 0, 0, 0⟩ =
        Crew.coins ⟨τ, fun _ _ => ((c l 0).1, (c l 1).2.1, (c l 2).2.2), g⟩ ⟨s, t, L, 0, 0, 0, 0⟩ := by rw [hc, hc]
    unfold declined
    rw [late_congr (Y := ⟨τ, fun _ _ => ((c l 0).1, (c l 1).2.1, (c l 2).2.2), g⟩) _ (by rfl) (by rfl) e, e]
  simp only [h1]
  have h2 (s : Moulin.Engine.Crs G) := mean_family_apart taped j fun τ => mean (PMF.uniformOfFintype (Moulin.Engine.Coins G)) fun k =>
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
theorem completes_of (hD : Declines) {t : Moulin.Engine.Task G} {L : Moulin.Engine.Layout G} (g) (hG : G.Ok) (ht : t.Ok) (hF : L.Fits t)
    (whole : Moulin.Engine.Crs G → PMF (Moulin.Engine.Party G → Option (Moulin.Engine.Kept G)))
    (run : Moulin.Engine.Crs G → (Moulin.Engine.Party G → Tape G) → (Moulin.Engine.Party G → Fin 3 → Moulin.Engine.Coins G) → PMF (Moulin.Engine.Party G → Option (Moulin.Engine.Kept G)))
    (hL : ∀ s, whole s = (Moulin.Engine.lawD false (Moulin.Engine.family taped)).bind fun τ =>
      (PMF.uniformOfFintype (Moulin.Engine.Party G → Fin 3 → Moulin.Engine.Coins G)).bind fun c => run s τ c)
    (hC : ∀ s ∈ (lawH 0 Moulin.Engine.crs).support, ∀ τ ∈ (Moulin.Engine.lawD false (Moulin.Engine.family taped)).support, ∀ c,
      let D : Moulin.Engine.Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨W s τ, c, g⟩
      ∀ out ∈ (X.ran D).1, (∀ j ∈ t.old, (X.τ j).Goes (X.late D) j (Moulin.Engine.challenge (X.coins D).2.2)) →
        ∃ k, run s τ c = .pure k ∧ Settled D k) :
    1 ≤ #t.old * (197 / 1000000) + mean (lawH 0 Moulin.Engine.crs) fun s => let D : Moulin.Engine.Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
      mean (whole s) (fun k => if Settled D k then 1 else 0) +
        mean (Moulin.Engine.lawD false (Moulin.Engine.family Moulin.Engine.drawn)) fun x => if Halts D g x then 1 else 0 := by
  let D (s : Moulin.Engine.Crs G) : Moulin.Engine.Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
  let T := Moulin.Engine.lawD false (Moulin.Engine.family (taped (G := G))); let U := PMF.uniformOfFintype (Moulin.Engine.Party G → Fin 3 → Moulin.Engine.Coins G)
  let ends (s : Moulin.Engine.Crs G) (τ : Moulin.Engine.Party G → Tape G) (c : Moulin.Engine.Party G → Fin 3 → Moulin.Engine.Coins G) : ℝ≥0∞ :=
    mean (run s τ c) fun k => if Settled (D s) k then 1 else 0
  have key : ∀ s ∈ (lawH 0 Moulin.Engine.crs).support, ∀ τ ∈ T.support, ∀ c, 1 ≤ ∑ j ∈ t.old, declined (D s) ⟨W s τ, c, g⟩ j +
      (ends s τ c + if Halts (D s) g (τ · |>.x) then 1 else 0) := by
    intro s hs τ hτ c
    have h1 := hC s hs τ hτ c
    cases ho : (Crew.ran ⟨W s τ, c, g⟩ (D s)).1 with
    | none =>
      rw [if_pos (show Halts (D s) g (τ · |>.x) by unfold Crew.ran at ho; simp only [hx] at ho; exact ho)]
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
  have lift (s : Moulin.Engine.Crs G) : mean (whole s) (fun k => if Settled (D s) k then 1 else 0) =
      mean T fun τ => mean U (ends s τ) := by
    rw [hL s, mean_bind]
    exact congrArg _ (funext fun τ => mean_bind _ _ _)
  calc (1 : ℝ≥0∞) = mean (lawH 0 (Moulin.Engine.crs (G := G))) fun _ => mean T fun _ => mean U fun _ => 1 := by simp only [mean_const]
    _ ≤ mean (lawH 0 Moulin.Engine.crs) fun s => mean T fun τ => mean U fun c => ∑ j ∈ t.old, declined (D s) ⟨W s τ, c, g⟩ j +
        (ends s τ c + if Halts (D s) g (τ · |>.x) then 1 else 0) :=
      mean_mono _ fun s hs => mean_mono _ fun τ hτ => mean_mono _ fun c _ => key s hs τ hτ c
    _ = ∑ j ∈ t.old, mean (lawH 0 Moulin.Engine.crs) (fun s => mean T fun τ => mean U fun c => declined (D s) ⟨W s τ, c, g⟩ j) +
        mean (lawH 0 Moulin.Engine.crs) fun s => mean T (fun τ => mean U (ends s τ)) +
          mean T fun τ => if Halts (D s) g (τ · |>.x) then 1 else 0 := by
      simp only [mean_add, mean_sum, mean_const]
    _ ≤ _ := by
      refine add_le_add ((sum_le_card_nsmul _ _ _ fun j hj => mean_declined W hx hw hD g hG ht hF hj).trans
        (nsmul_eq_mul _ _).le) (le_of_eq (congrArg _ (funext fun s => ?_)))
      rw [← lift s, mean_secs fun x => if Halts (D s) g x then 1 else 0]
end
theorem ranged_family (hR : RangedOf) {τ : Moulin.Engine.Party G → Tape G} (hτ : τ ∈ (Moulin.Engine.lawD false (Moulin.Engine.family taped)).support) (j : Moulin.Engine.Party G) :
    (τ j).Ranged j :=
  hR G j (τ j) (by rw [Moulin.Engine.lawD_eq]; exact (Moulin.Engine.mem_support_family _).1 (Moulin.Engine.lawD_eq false (Moulin.Engine.family taped) ▸ hτ) j)
theorem completes (hC : Calm) (hD : Declines) (hR : RangedOf) (hL : Lifts) : Completes := by
  intro G t L n g hG ht hF hP
  refine ⟨(Sum.card_old (D := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, t, L, 0, 0, 0, 0⟩) hG ht).2, ?_⟩
  refine completes_of (fun _ τ => τ) (fun _ _ _ => rfl) (fun _ _ _ _ _ => .rfl) hD g hG ht hF _ _
    (fun s => hL G ⟨s, t, L, 0, 0, 0, 0⟩ g) fun s hs τ hτ c out ho hall => ?_
  obtain ⟨a, hk, hS, -⟩ := hC G ⟨s, t, L, 0, 0, 0, 0⟩ ⟨τ, c, g⟩ ⟨hG, ht, ⟨hF, n, hP⟩, rfl, Moulin.Engine.rings_string hs⟩
    (fun j _ => ranged_family hR hτ j) out ho hall
  exact ⟨_, hk, hS⟩
end MoulinUnaided.Engine.Witness
