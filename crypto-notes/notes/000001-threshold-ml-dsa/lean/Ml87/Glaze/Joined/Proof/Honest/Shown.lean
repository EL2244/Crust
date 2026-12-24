import Ml87.Glaze.Centred.Game.Witness.Shown
import Ml87.Glaze.Joined.Proof.Honest.Runs
import Ml87.Glaze.Joined.Statement.Controls
-- A copy of `Glaze.Joined.Proof.Honest.Shown` at the constants of ML-DSA-87.
/-! # The joined form: the controls on responses, shares and the ring of verifiers -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open Game.Witness (fixed_serve_each)
variable {Γ : Setting}

/-- What is certain at each fixed table is certain under random oracles. -/
theorem certain (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) (h : ∀ t, ∀ a ∈ (fixed t p).support, a) : (world Γ).env.Pr p = 1 := by
  let : ∀ z, MeasurableSpace (Hashes Γ z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Hashes Γ z) := fun _ => ⟨fun _ => trivial⟩
  refine (congrArg (fun l : PMF Prop => (l True).toReal) (Env.law_random _ p)).trans ?_
  simp [lazy_eq_lintegral, fun t => fixed_true_of_support t (h t)]
/-- At a fixed table the masks of a party have one value. -/
theorem masks_fixed (t : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) (key : Party Γ.ρ → B32) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) :
    ∃ m, ∀ bad z, fixed t ((masks (fun l => ora (.mask (key l) 0)) S i).serve ((careless Γ).link bad i) z) = .pure (m, z) := by
  let v (l : Party Γ.ρ) : Response := if l ∈ S.erase i then t (.inr (.mask (key l) 0)) else 0
  refine ⟨signed S i v, fun bad z => ?_⟩
  rw [masks, serve_map, fixed_map, forMembers, fixed_serve_each t _ z _ v fun l => by unfold v; split_ifs <;> rfl, PMF.pure_map]
/-- The model of the control. -/
abbrev static (Γ : Setting) : Model (careless Γ) := .static fun c => c.T - 1
/-- A careless response at a fixed table: nonce and masks do not depend on the challenge, and the state of the party stays. -/
theorem respond_fixed (t : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) (i : Party Γ.ρ) (id S n) (s : (careless Γ).State) :
    ∃ m, ∀ c (g : Config (careless Γ)), ¬ g.log.Corrupt i → g.state i = s →
      ∀ r ∈ (fixed t ((static Γ).answer (.step i 0 (.inr (.inr (id, S, n, c)))) g)).support,
        r.1 = some (.response (m + timesShare (Γ := Γ) c (s.2.2.key.share S i)), []) ∧ r.2.state i = s := by
  obtain ⟨m, hm⟩ := masks_fixed t s.2.2.pair S i
  refine ⟨modp ((s.2.2.drawn (id, n)).elim 0 (·.2.1)) + m, fun c g hi e r hr => ?_⟩
  rw [Model.answer, if_pos ⟨hi, trivial, by simp⟩, e] at hr
  simp only [operate, fixed_bind, serve_map, serve_seq, fixed_map, hm, PMF.pure_bind, Pg.serve_pure, fixed_ret, PMF.pure_map,
    PMF.bind_const] at hr
  rw [(PMF.mem_support_pure_iff ..).1 hr, add_right_comm]
  exact ⟨rfl, by simp⟩
/-- No move corrupts an honest party. -/
theorem stays_honest (i : Party Γ.ρ) (x : Move (careless Γ)) (g : Config (careless Γ)) (hi : ¬ g.log.Corrupt i) :
    Leaves (fun r => ¬ r.2.log.Corrupt i) ((static Γ).answer x g) := by
  cases x with
  | oracle x => exact fun _ => hi
  | corrupt j => rw [Model.answer, if_neg fun h => h.1]; exact hi
  | ideal j x =>
    rw [Model.answer]; split_ifs
    exacts [leaves_map _ _ (leaves_all _ fun _ => hi), hi]
  | step j run x =>
    rw [Model.answer]; split_ifs
    · exact leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => by simpa [Leaves, Log.Corrupt, Log.add] using hi))
    · exact hi

/-- Two responses on one nonce show the share. -/
theorem twiceShows : TwiceShows := by
  intro Γ α A C i id S n c hi
  refine certain _ fun t a ha => ?_
  simp only [Model.game, Model.play, twice, serve_seq, serve_call, serve_pure, bind_assoc, pure_bind, bind_map_left,
    mem_support_fixed_bind] at ha
  obtain ⟨_, -, r, hr, r₁, hr₁, r₂, hr₂, ha⟩ := ha
  have h0 := leaves_support t _ (leaves_serve _ (fun g : Config (careless Γ) => ¬ g.log.Corrupt i) (stays_honest i) _ _
    (by exact fun h => hi (by simpa [Log.Corrupt] using h))) r hr
  obtain ⟨m, hm⟩ := respond_fixed t i id S n (r.2.state i)
  obtain ⟨f₁, e₁⟩ := hm c r.2 h0 rfl r₁ hr₁
  obtain ⟨f₂, e₂⟩ := hm 0 r₁.2 (leaves_support t _ (stays_honest i _ _ h0) r₁ hr₁) e₁ r₂ hr₂
  rw [(PMF.mem_support_pure_iff ..).1 ha, f₁, f₂, e₂]
  simp [timesShare, zero_scale]
theorem residueShows : ResidueShows := fun x hx i => by
  have := abs_lt.1 (hx i)
  simp only [modp, ZMod.intCast_eq_intCast_iff, Int.ModEq, q, Nat.cast_ofNat] at this ⊢
  omega
theorem ringExact : RingExact := by
  intro Γ S two hS j hj
  let r (i : Party Γ.ρ) := #{l ∈ S | l < i}
  have mono {a b} (ha : a ∈ S) (lt : a < b) : r a < r b :=
    card_lt_card ⟨monotone_filter_right _ fun l _ h => h.trans lt, fun s => by simpa using s (x := a) (by simp [ha, lt])⟩
  have small {a} (ha : a ∈ S) : r a < #S := card_lt_card ⟨filter_subset _ _, fun s => by simpa using s ha⟩
  let D (i) := (r i + #S - r j) % #S
  have inj : Set.InjOn D S := fun a ha b hb e => by
    have : r a = r b := (Nat.ModEq.add_right_cancel' (#S - r j) (by simpa only [D, Nat.ModEq, Nat.add_sub_assoc (small hj).le] using e)).eq_of_lt_of_lt (small ha) (small hb)
    rcases lt_trichotomy a b with h | h | h
    exacts [absurd this (mono ha h).ne, h, absurd this (mono hb h).ne']
  have onto : S.image D = range #S :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun a _ => mem_range.2 (Nat.mod_lt _ (by omega))) (by rw [card_image_of_injOn inj, card_range])
  have count (m) (h : m < #S) : #{i ∈ S | D i ∈ Icc 1 m} = m := by
    rw [← card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset ..))), ← filter_image (p := (· ∈ Icc 1 m)), onto,
      show {x ∈ range #S | x ∈ Icc 1 m} = Icc 1 m from ext fun x => by simp; omega, Nat.card_Icc, add_tsub_cancel_right]
  refine ⟨fun C few mem => ?_, insert j {i ∈ S | D i ∈ Icc 1 (Γ.ρ.T - 2)}, insert_subset hj (filter_subset ..), ?_, mem_insert_self .., fun i hi near => ?_⟩
  · obtain ⟨i, hi, out⟩ := exists_mem_notMem_of_card_lt_card (s := C.erase j) (t := {i ∈ S | D i ∈ Icc 1 (Γ.ρ.T - 1)}) (by
      have := card_pos.2 ⟨j, mem⟩
      rw [count _ (by omega), card_erase_of_mem mem]; omega)
    obtain ⟨hi, d⟩ := mem_filter.1 hi
    refine ⟨i, mem_sdiff.2 ⟨hi, fun c => out (mem_erase.2 ⟨fun e => ?_, c⟩)⟩, mem_filter.2 ⟨hj, d⟩⟩
    simp [e, D] at d
  · exact (card_insert_le ..).trans_lt (by rw [count _ (by omega)]; omega)
  · exact (mem_sdiff.1 hi).2 (mem_insert_of_mem (mem_filter.2 ⟨(mem_sdiff.1 hi).1, (mem_filter.1 near).2⟩))

end Glaze.Game.Joined.Run
