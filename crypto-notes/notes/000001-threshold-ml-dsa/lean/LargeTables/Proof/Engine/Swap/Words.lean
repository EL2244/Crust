import LargeTables.Proof.Engine.Swap.Right

/-! The base change consists of words that vanish on C'. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {ρ : G.Rg} {B : G.H → G.Drafts}
theorem slots_mem (d : Data C C' Pr e δ h v) (x : G.Wire ρ) : slots C C' Pr y e δ h B ρ x ∈ (Pr.shape ρ x).domain := by
  have w := (d.good.wires ρ x).2.2
  unfold slots
  cases c : Pr.role ρ x with
  | drawn => exact neg_mem (d.piece ρ x)
  | chosen feed => rw [c] at w; exact sum_mem fun p _ => w p _
  | kept _ =>
    refine add_mem (neg_mem (d.piece ρ x)) (sum_mem fun a _ => ?_)
    rcases c' : Pr.value ρ a with _ | u
    · exact zero_mem _
    · simp only [Option.map_some, Option.getD_some]; split_ifs with c''
      exacts [Ring.Shape.smul_mem _ (c'' ▸ (d.good.values ρ a u c').2.2.1), zero_mem _]
  | _ => exact zero_mem _
theorem deg_lt (ok : G.Ok) (s : (G.kind ρ).Shape) : s.deg G.f < Fintype.card G.H := by
  have := s.deg_le G.f; have := ok.holders; unfold f' at this; omega
theorem prog_word (d : Data C C' Pr e δ h v) (x : G.Wire ρ) : let a := fun j => (next C C' Pr y e δ h B j).1 ρ (.prog x)
    (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) a ∧ (Pr.shape ρ x).values univ a = slots C C' Pr y e δ h B ρ x :=
  Ring.fill_shape _ d.card (deg_lt d.ok _) 0 (slots_mem d x).1
/-- A value of a kept wire moves by the change of what it should hold. -/
theorem value_moves (d : Data C C' Pr e δ h v) {a u} (hu : Pr.value ρ a = some u) :
    (G.kind ρ).out (slotsOf ρ (fun j => (next C C' Pr y e δ h B j).1 ρ (.prog u.wire)) u.pos.1) u.pos.2 = rise C C' Pr y e B ρ u := by
  obtain ⟨role, pos, -⟩ := d.good.values ρ a u hu
  rw [slotsOf, ← Ring.Shape.values_on _ _ _ pos, (prog_word d u.wire).2, slots, role]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, map_add, map_neg, map_sum]
  rw [sum_eq_single a (fun b _ ne => ?_) (by simp)]
  · have := (d.good.values ρ a u hu).2.2.2.1 a u hu rfl
    simp only [hu, Option.map_some, Option.getD_some, if_true, Pi.smul_apply, map_smul, this, smul_eq_mul, mul_one]; ring
  · rcases c : Pr.value ρ b with _ | u'
    · simp
    · simp only [Option.map_some, Option.getD_some]; split_ifs with c'
      · have := (d.good.values ρ b u' c).2.2.2.1 a u hu c'.symm
        simp only [Pi.smul_apply, map_smul, this, if_neg ne.symm, smul_zero]
      · simp
theorem seed_roots (d : Data C C' Pr e δ h v) {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) :
    ∃ p, Roots C' Pr y ρ l (parity C' Pr y e h B ρ l) p ∧ seed C' Pr y e h B ρ l = laned C' ρ p :=
  ⟨_, epsilon_spec (roots_exist' d.ok d.good d.card hl _), if_neg hl⟩
theorem laned_slots (d : Data C C' Pr e δ h v) (p : G.σ → (G.kind ρ).Lane → G.V ρ) (s : G.σ) : slotsOf ρ (laned C' ρ p) s = (G.kind ρ).inn (p s) :=
  (laned_has d.card p).extend subset_rfl (by have := d.ok.two_lt; omega) s
theorem round_of_formed (g : Pr.Good) {l : G.Lift ρ} (hl : Pr.Formed l) : Pr.liftRound l ≠ 0 := by
  rcases c : Pr.lift ρ l with _ | u
  · unfold Setting.Program.Formed at hl; simp [c] at hl
  · have := g.liftRound c; omega
theorem next_zero {j} (hj : j ∈ C') : next C C' Pr y e δ h B j = 0 := by
  refine Prod.ext (funext₂ fun ρ x => ?_) (Prod.ext (funext₂ fun ρ t => ?_) (funext₂ fun ρ l => ?_))
  · cases x with
    | prog x => exact (G.kind ρ).fill_mem _ _ _ hj
    | seed l => simp only [next, seed]; split_ifs; exacts [rfl, laned_mem _ hj]
    | _ => simp only [next]; rfl
  · cases t <;> simp [next, cover, square, squared, hj, laned_mem _ hj]
  · simp [next, bits, hj]
theorem zero_word (s : (G.kind ρ).Shape) : (G.kind ρ).Fits univ (s.deg G.f) (fun _ => 0) ∧ s.values univ (fun _ => 0) ∈ s.domain :=
  ⟨(Ring.Has.zero _ _ _).fits, by
    have : s.values univ (fun _ : G.H => 0) = 0 := funext fun a => by simp [Ring.Shape.values, Ring.extend_zero]
    rw [this]; exact zero_mem _⟩
theorem seed_word (d : Data C C' Pr e δ h v) (l : G.Lift ρ) : (G.kind ρ).Fits univ ((G.laned ρ).deg G.f) (seed C' Pr y e h B ρ l) ∧
    (G.laned ρ).values univ (seed C' Pr y e h B ρ l) ∈ (G.laned ρ).domain := by
  have la := (d.ok.shapes ρ).1
  unfold seed; split_ifs
  · exact zero_word _
  · have dg : (G.laned ρ).deg G.f = G.f' := by rw [Ring.Shape.deg, la.1, card_univ]; rfl
    exact ⟨dg ▸ (laned_has d.card _).fits, (la.2 _).2 fun s => ⟨_, (Ring.Shape.values_on _ _ _ (la.1 ▸ mem_univ s)).trans (laned_slots d _ s)⟩⟩
theorem next_words (d : Data C C' Pr e δ h v) : Pr.Words (next C C' Pr y e δ h B) δ := by
  refine fun ρ => ⟨fun x _ => ?_, fun x feed c => ?_, fun a u l hu c => ?_, fun l hl s => ?_, fun l _ s => ?_, fun _ t s => Ring.extend_zero ..⟩
  · cases x with
    | prog x => exact ⟨(prog_word d x).1, (prog_word d x).2 ▸ slots_mem d x⟩
    | seed l => exact seed_word d l
    | _ => exact zero_word _
  · rw [(prog_word d x).2, slots, c]
  · rw [value_moves d hu, rise, c]; rfl
  · obtain ⟨p, a, b⟩ := seed_roots (y := y) (B := B) d (round_of_formed d.good hl)
    funext c
    obtain ⟨c, rfl⟩ := (G.down ρ l).lane.surjective c
    have := (a s c).2.1
    rw [parity, if_pos hl] at this
    show (G.kind G.bit).out (slotsOf G.bit (bits C' Pr y e B ρ l) s) _ = (G.kind G.bit).out ((G.down ρ l).red (slotsOf ρ (seed C' Pr y e h B ρ l) s)) _
    rw [(G.down ρ l).out, b, laned_slots d, Ring.out_inn, this]
  · show (G.kind ρ).out (slotsOf ρ (square C' Pr y e h B ρ l) s) = 0
    unfold square
    rw [slotsOf, Ring.extend_sub, map_sub, ← slotsOf, ← slotsOf, laned_slots d, Ring.out_inn, sub_self]
/-- The change of points under a step fits on all wires. -/
theorem next_fit (d : Data C C' Pr e δ h v) : ∃ m, Fit (fun _ _ => True) univ (fun j => Pr.moved (next C C' Pr y e δ h B j) (e j)) m := by
  have lt : G.f' < #(univ : Finset G.H) := by have := d.ok.two_lt; omega
  refine ⟨_, Fit.through (fun ρ x _ => ?_) lt⟩
  have up {ρ} {s : (G.kind ρ).Shape} {a} (f : (G.kind ρ).Fits univ (s.deg G.f) a) : (G.kind ρ).Fits univ G.f' a :=
    let ⟨g, b, c⟩ := f; ⟨g, b.trans (s.deg_le _), c⟩
  have z : (G.kind ρ).Fits univ G.f' fun _ => 0 := (Ring.Has.zero _ _ _).fits
  cases x with
  | prog x =>
    simp only [moved]
    cases Pr.role ρ x with
    | parity ρ' l b => cases b; exact (((up (seed_word d l).1).has lt).red _).fits
    | drawn | chosen _ | kept _ => exact up (prog_word d x).1
    | stored _ | carried _ _ _ _ => exact up (d.given ρ x)
    | _ => exact z
  | seed l => exact up (seed_word d l).1
  | _ => exact z
end LargeTables.Engine.Swap
