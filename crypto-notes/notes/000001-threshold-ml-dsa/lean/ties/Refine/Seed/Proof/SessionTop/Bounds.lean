import Refine.Seed.Proof.SessionTop.Carries
import Refine.Seed.Proof.SessionTop.Rare
import Refine.Seed.Proof.SessionTop.Costs
import Seed.Main

/-! # SessionTop: Bounds, from Carries, Rare, Costs and the model's KClaim -/

namespace Refine.Seed.SessionTop.Proof

open Refine.Seed Refine.Seed.SessionTop

/-- The frame's own KEM gives each ciphertext its key, so its exactness holds; KClaim does not read it. -/
theorem frame_exact (st : varve.setup.Setup) {Pr : Type} (G : Given Pr) :
    ∀ r i j, (∀ ρ, (frame st G).attempt ρ = r.1 → (frame st G).point ρ = j → r.2 j = some ((frame st G).keys ρ) →
      ∀ c ∈ (frame st G).dealt r i j, (frame st G).decaps (.inl ρ) c.1 = c.2) ∧
      (frame st G).decaps (.inr ((Session.model st).party r.1 j)) ((frame st G).filed r i j).1 =
        ((frame st G).filed r i j).2 := by
  intro r i j
  refine ⟨fun ρ _ _ _ c hc => ?_, ?_⟩
  · simp only [_root_.Seed.Session.Frame.dealt, Option.mem_def, Option.map_eq_some_iff] at hc
    obtain ⟨x, -, rfl⟩ := hc
    rfl
  · rfl

set_option exponentiation.threshold 1000 in
theorem card_dig : Fintype.card Dig = 2 ^ 384 := by
  simp [Dig, Fintype.card_fun, Fintype.card_fin]

set_option exponentiation.threshold 1000 in
theorem card_key : Fintype.card Key = 2 ^ 256 := by
  simp [Key, Fintype.card_fun, Fintype.card_fin]

theorem card_f : Fintype.card F = 3329 := ZMod.card 3329

/-- A bound on sizes holds for any two listings of the same types. -/
theorem card_le_any {α β : Type} {i i' : Fintype α} {j j' : Fintype β} (h : @Fintype.card α i ≤ @Fintype.card β j) :
    @Fintype.card α i' ≤ @Fintype.card β j' := by
  rwa [Subsingleton.elim i' i, Subsingleton.elim j' j]

theorem calls_congr {Q α : Type} {R : Q → Type} {p : Common.Prog Q R α} {o o' : Q → Bool} {n : ℕ} (h : p.Calls o n)
    (e : ∀ x, o x = o' x) : p.Calls o' n := funext e ▸ h

theorem abs_three {x x' y y' a b c : ℝ} (h : |x - y| ≤ a) (k : |y - y'| ≤ b) (l : |x' - y'| ≤ c) :
    |x - x'| ≤ a + b + c := by
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, k.1, k.2, l.1, l.2]

theorem width_big (st : varve.setup.Setup) (h : SetupOk st) : 33 ≤ Session.width st 3329 := by
  obtain ⟨h1, h2, h3, -, hp⟩ := h
  have hr : 1 ≤ rowsOf st.plan := by unfold rowsOf; exact le_add_right hp.1
  have hf : st.f.val ≤ 42 := by omega
  unfold Session.width columnsOf Session.entriesLen
  apply (Nat.le_div_iff_mul_le (by omega)).2
  have : 21 * 3329 ≤ 21 * 3329 * rowsOf st.plan := Nat.le_mul_of_pos_right _ hr
  nlinarith

set_option exponentiation.threshold 1000 in
theorem bounds : Bounds := by
  intro Pr _ st G γ hok hsp
  have hok' := hok
  obtain ⟨h64, hset, hlaws, hpt, hcalls⟩ := hok
  have hOk := Session.Proof.plan_fits st hset Pr _ (frame st G)
    rfl (fun _ _ _ => rfl) rfl (frame_exact st G) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hpt
  have hN : 2 * st.n.val < Fintype.card F := by rw [card_f]; have := hset.2.1; omega
  have hP : Fintype.card Dig ≤ Fintype.card (_root_.Seed.Session.Point (Session.model st) (frame st G).τ) := by
    rw [card_dig, Fintype.card_prod]
    have h0 : 0 < Fintype.card (Session.model st).Row := Fintype.card_pos
    have h1 : Fintype.card (_root_.Seed.Session.Blind (F := F) (frame st G).τ) = 3329 ^ 36 := by
      simp [_root_.Seed.Session.Blind, Fintype.card_fun, card_f]
    rw [h1]
    calc (2 : ℕ) ^ 384 ≤ 3329 ^ 36 := by norm_num
      _ ≤ _ := Nat.le_mul_of_pos_left _ h0
  have hC : Fintype.card Dig ≤ Fintype.card (Session.Columns st → F) := by
    rw [card_dig, Fintype.card_fun, card_f, Fintype.card_fin]
    calc (2 : ℕ) ^ 384 ≤ 3329 ^ 33 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (width_big st hset)
  have KC := _root_.Seed.Session.Real.kclaim (Y := Key) (Dg := Dig) (frame st G) (kem G)
  obtain ⟨K1, K2⟩ := KC _ _ _ _ γ hOk hsp hN (card_le_any hP) (card_le_any hC)
  refine ⟨fun real 𝒜 q c D n l hc hn hl => ?_, fun 𝒜 q c D n l m hc hn hl hm => ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := K1 real (wrap 𝒜) (calls st.n.val q c D) c n (l + st.n.val * c) (wrap_all hc)
      (calls_congr (wrap_rounds hc)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl) (calls_congr (wrap_pads hc hn)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl) (calls_congr (wrap_weighs hc hl)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
    have R := rare_bound Pr Unit st G hok' real 𝒜 q c D hc
    have C := fun E => (abs_sub_le_iff.1 (carries Pr Unit st G hok' real 𝒜 E)).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := C fun _ _ _ σ => _root_.Seed.Session.Real.TwoRecords σ
      linarith
    · have := C fun _ _ z σ => _root_.Seed.Session.Real.Untrue z σ
      linarith
    · have := C fun _ _ z σ => _root_.Seed.Session.Real.OtherValue z σ
      linarith
    · have := C fun _ _ z σ => _root_.Seed.Session.Real.FalseField z σ
      linarith
  · have k := K2 (wrap 𝒜) (calls st.n.val q c D) c n (l + st.n.val * c) m (wrap_all hc) (calls_congr (wrap_rounds hc)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
      (calls_congr (wrap_pads hc hn)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl) (calls_congr (wrap_weighs hc hl)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl) (calls_congr (wrap_seeds hc hm)
        fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
    have Rt := rare_bound Pr Bool st G hok' true 𝒜 q c D hc
    have Rf := rare_bound Pr Bool st G hok' false 𝒜 q c D hc
    have Ct := carries Pr Bool st G hok' true 𝒜 fun b _ _ _ => b = true
    have Cf := carries Pr Bool st G hok' false 𝒜 fun b _ _ _ => b = true
    rw [card_key, card_f, show (Session.model st).a = 21 from rfl, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at k
    rw [Fintype.sum_bool]
    refine (abs_three Ct k Cf).trans ?_
    linarith

end Refine.Seed.SessionTop.Proof
