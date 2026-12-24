import RobustTables.Proof.Joined.RowsPlan
import RobustTables.Proof.Both.RowsCleared

/-! # The joined account of a run: if all accounts hold on one view with honest replies, the entries sum to zero -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Firm.Course
open SeedEngine.Points (Shares)
open RobustTools (Checks Wording word holding)
open RobustTables.Run.Points (words_zero frame_crew)
open RobustTables.Rowing (mixed sent_packed sent_loose entered_eq trueAt_last)
open RobustTables.Passes (Lays Doubles shares_form form_value)

/-- Decoding is linear. -/
theorem decode_list {H R S T : Type} [CommRing R] {π : Points H R} (Z : Slots π S) (M : Finset H) (B : List T) (k : T → R) (m : H → T → R) (s : S) :
    Z.decode M (fun j => (B.map fun z => k z * m j z).sum) s = (B.map fun z => k z * Z.decode M (m · z) s).sum := by
  induction B with
  | nil => simp [Slots.decode]
  | cons a B ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    simp only [Slots.decode, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {w : (J.R.words C).Table} {G : J.R.Ground} {b : Name} {ε : ℝ} {u : J.R.Sight} {m : p.Party → J.R.Msg} {θ : List J.Bundle}

/-- The terms of a group decode in a slot of the batch to the value of its attempt there, or to zero. -/
theorem decode_slot (hR : X.R.Ok ε) (tw : Doubles J.R) (lay : Lays J.R b) (j₀ : p.Party) (g : Fin J.R.most) (c : Fin 256) {s} (hs : s ∈ J.R.zone b)
    (r : Sets p.Party p.f → RobustTools.Coeffs p.Party X.R.R₁) :
    J.R.slots₁.decode (X.crew b) (fun j => u.terms U.1 G b j (.inl (g, c)) + word J.R.slots₁ (X.crew b) (J.R.zone b) r j) s =
      ∑ a ∈ (X.attempts b).toFinset with J.R.group a = g ∧ J.R.slotOf a = s, X.R.up₁ ((product (G.under.x a) G.under.s c : Short) - G.under.r a c) := by
  let S := {a' ∈ (X.attempts b).toFinset | J.R.group a' = g}
  have := (RobustTools.Proof.wordDecodes _ _ _ _ J.R.slots₁ p.f (X.crew b) r (fun t j => ∑ a' ∈ S with J.R.slotOf a' = t, G.form U.1 j a' c)
    fun t => ∑ a' ∈ S with J.R.slotOf a' = t, G.form ∅ j₀ a' c).1 (J.R.zone b) (by omega) (fun s _ => Shares.sum _ fun a' h => by
      obtain rfl := (mem_filter.1 h).2; have := (shares_form (C' := U.1) (G := G) j₀ hR tw a' c).of_univ (X.crew b); rwa [U.2] at this) _ hs
  simp only [form_value j₀ tw, S, filter_filter] at this
  refine Eq.trans (congrArg (J.R.slots₁.decode _ · _) (funext fun j => congrArg (· + _) ?_)) this
  refine (sum_fiberwise_of_maps_to (s := S) (t := J.R.zone b) (g := J.R.slotOf) (fun a' h => (lay.2 a' (List.mem_toFinset.1 (mem_filter.1 h).1)).1) _).symm.trans ?_
  refine sum_congr rfl fun t _ => ?_
  rw [← filter_filter, mul_sum]
  exact sum_congr rfl fun a' h => by rw [(mem_filter.1 h).2]
/-- Words drop out of a sum at an unpacked place. -/
theorem sum_loose (sent : ∀ j ∈ X.crew b, ∀ x, j ∈ (u.frame b (.inr x)).P → m j (.inr x) = Wording.real w (u.sending C U.1 G b j) (.inr x)) {x}
    (h : (u.frame b (.inr x)).P ≠ ∅) : ∑ j ∈ X.crew b, m j (.inr x) = ∑ j ∈ X.crew b, u.terms U.1 G b j (.inr x) := by
  have crew := frame_crew h
  have σ : (u.frame b (.inr x)).σ = {default} := by cases x <;> rfl
  rw [sum_congr rfl fun j hj => (sent j hj _ (crew ▸ hj)).trans (sent_loose (crew ▸ hj)), sum_add_distrib, crew, σ,
    words_zero _ (card_pos.2 (nonempty_iff_ne_empty.2 (crew ▸ h))), add_zero]
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
/-- In round 1 a preparer sends the elements of the groups of the batch. -/
theorem sentOf_first (new : u.said.length = 0) {j} (hj : j ∈ X.crew b) (B : J.Bundle) :
    sentOf b j u B = B.filter fun z => decide (z.2.1.val < J.R.width b) := List.filter_congr fun z _ => by
  by_cases h : z.2.1.val < J.R.width b <;> simp [Sight.frame, new, h, hj]
/-- A reply that is formed from true bundles and true later elements is true. -/
theorem trueAt_of (hX : X.Ok ε) (ok : J.R.Ok) (cover : ∀ a ∈ X.attempts b, ∀ c, ∃ B ∈ θ, ∃ z ∈ B, z.2 = (J.R.group a, c))
    (packed : ∀ j ∈ X.crew b, ∀ B ∈ θ, (sentOf b j u B).sum (m j) = (sentOf b j u B).sum (Wording.real w (u.sending C U.1 G b j)))
    (sent : ∀ j ∈ X.crew b, ∀ x, j ∈ (u.frame b (.inr x)).P → m j (.inr x) = Wording.real w (u.sending C U.1 G b j) (.inr x))
    {y} (due : u.Takes b y) (adds : Gathers θ b u m y) : u.TrueAt U.1 G b y := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide hX U.2 (b := b); omega)
  cases y with
  | first e K =>
    intro a ha c
    obtain ⟨B, hB, z, hz, ez⟩ := cover a ha c
    have lay := (ok.layout b).2 a ha
    rw [Passes.true_first hX.rings ok.twice (ok.layout b) U.2 j₀ ha]
    refine congrArg _ ?_
    have := adds B hB (J.R.slotOf a) lay.1 (fun a c => (product (G.under.x a) G.under.s c : Short) - G.under.r a c) ?_ z
      (List.mem_filter.2 ⟨hz, by simpa [ez] using lay.2.1⟩) a (by simp [ez, ha])
    · simpa only [ez] using this
    · refine (sum_congr rfl fun j hj => congrArg _ ((sentOf_first due.1 hj B).symm ▸ packed j hj B hB)).trans ?_
      refine (decode_list J.R.slots₁ (X.crew b) _ (fun z : X.R.R₁ × Fin J.R.most × Fin 256 => z.1)
        (fun j z => Wording.real w (u.sending C U.1 G b j) (.inl z.2)) _).trans (congrArg List.sum (List.map_congr_left fun z hz => congrArg _ ?_))
      have crew : (u.frame b (.inl z.2)).P = X.crew b := if_pos ⟨due.1, of_decide_eq_true (List.mem_filter.1 hz).2⟩
      rw [← decode_slot (u := u) (U := U) hX.rings ok.twice (ok.layout b) j₀ z.2.1 z.2.2 lay.1
        (mixed (holding p.f C) (w u.label (.inl z.2)) (G.known.words u.label (.inl z.2)))]
      refine sum_congr rfl fun j hj => congrArg _ ?_
      beta_reduce
      rw [sent_packed (crew ▸ hj), crew]; rfl
  | level g => exact fun i hi => (adds i hi).trans (sum_loose sent hi)
  | opened x =>
    refine fun s hs => (adds s hs).trans (sum_loose sent ?_)
    rw [show (u.frame b (.inr (.inr s))).P = X.crew b from if_pos ⟨due.1, hs⟩]
    exact ne_empty_of_mem h₀

theorem cleared_of (rows : RowsAny) : JoinedCleared := by
  intro p X J _ _ C U ε W G θ b u d m e h y fine ok ties hand len cover v adds sound
  have true' (j) (hj : j ∈ X.crew b) := rows p X J C U ε W G θ b j _ (h j) (y j) fine ok ties (hand j) (sound j hj)
  have all : u.AllTrue U.1 G b := fun n hn => by
    have due := (adds n hn).1
    have at' (j) (hj : j ∈ X.crew b) := (true' j hj).1 (v n, m n j) (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)
    have := trueAt_of (u := v n) (m := m n) fine.ok ok.course cover (fun j hj => (at' j hj).1) (fun j hj => (at' j hj).2) due (adds n hn).2
    refine ⟨?_, (trueAt_last (u := { u with said := u.said.take n }) (d n) _).1 this⟩
    generalize u.said[n].1 = y at due
    cases y <;> exact due
  rw [sum_congr rfl fun j hj => ((true' j hj).2 (e j) rfl).trans entered_eq]
  dsimp only
  exact (runPasses p X J.R C U ε G b u fine ok.course).2 len all _ _

end RobustTables.Knots
