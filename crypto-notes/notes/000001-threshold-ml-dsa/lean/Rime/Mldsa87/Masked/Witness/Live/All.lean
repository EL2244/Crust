import Rime.Mldsa87.Masked.Witness.Live.Box
import Rime.Mldsa87.Masked.Witness.Live.Session
import Rime.Mldsa87.Masked.Witness.Live.Toy
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds Case sizes)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each goes_lower free take_const msgOf byte)
open Rime.Mldsa87.Live (Width fine zeroStr toyF use_id use_piece use_nonce use_coins use_abort toyWorld toyTable Toy forged ev_pointOf game_wins group0 held0 keyState plays_key keyed_key)
open Rime.Mldsa87.Live.Sign (Move Handler Runs logOf ballOf chal w1_length key_length world take_zero Single shareOf_zero image_zero Zero group zero_mem_pieceLaw plays_dealt tableOf)
open Rime.Mldsa87.Live.Sign (signer_at recovered_at requests mem_dealt dealt_wins)
open Rime.Mldsa87.MaskedForm.Live.Sign
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept pointOf verdict
theorem fair {n t l} (y : Case n t l) (F Q) : Fair (world n y.C y.h F Q) t l := ⟨y.card, y.few, y.honest, toyScheme_binds⟩
namespace Sign.M
open Rime.Mldsa87.MaskedForm.Masked
structure Rowed (ρ : Row) : Prop where
  (mem : ρ ∈ rows.take 2) (width : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (pos : 0 < ρ.K)
def row (k : ℕ) : Row := rows.getD k ⟨0, 0, .uniform, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem rowed : Rowed (row 0) ∧ Rowed (row 1) := by
  constructor <;> exact ⟨by simp [row, rows], by decide +kernel, by decide⟩
theorem Rowed.listed {ρ} (h : Rowed ρ) : ρ ∈ rows := List.mem_of_mem_take h.mem
theorem Rowed.fit {ρ} (h : Rowed ρ) (C i) : (rowToy ρ C i (F ρ)).Fit :=
  rowToy_fit ρ h.mem C i _ (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
theorem Rowed.zero {ρ} (h : Rowed ρ) (W : World ρ.n) : Live.Sign.Zero (setting ρ W) :=
  let f := h.fit W.C W.h; ⟨⟨_, f.piece 0 0⟩, f.redraw, f.check⟩
variable {ρ : Row} {l : ℕ} (h : Rowed ρ) (y : Case ρ.n ρ.t l)
abbrev W0 := Wd y.C y.h 99
abbrev Y0 := rowToy ρ y.C y.h (F ρ)
def g0 : Group (setting ρ (W0 y)) := group0 (Y0 y)
def a0 (i : Fin ρ.n) : Held (setting ρ (W0 y)) := held0 (Y0 y) i
def s0 : State (signer ρ (W0 y)) := keyState (y := Y0 y) (signer ρ (W0 y))
include h
theorem dealt_run (c) : ∃ x, Plays (dealtGame (signer ρ (W0 y)) c ⟨y.C', y.part⟩) x ∧
    ∃ S : SignerSet (setting ρ (W0 y)), ∃ cms sealed ctx M m, ∀ j ∈ S.1, Honest j →
    ∃ k f u salt sd o n, (∃ r n, ⟨.request j k f (.commit u salt), (some r, n)⟩ ∈ x) ∧
      (∃ r n, ⟨.request j k f (.reveal u S cms sealed ctx M), (some r, n)⟩ ∈ x) ∧
      ⟨.request j k f (.sign u sd), (some o, n)⟩ ∈ x ∧ (o m).isSome := by
  obtain ⟨x, x', L, r, hm, hl, hl', s, u, q⟩ := session (g := group (G := setting ρ (W0 y)) fun _ => none)
    (a := Live.Sign.share (G := setting ρ (W0 y))) y.ms y.nodup
    ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) h.mem h.width ⟨0, h.pos⟩
  refine ⟨_, plays_dealt _ ⟨rfl, rfl, rfl⟩ (h.zero _) c (fun _ _ => rfl) sess_support _ r
    (fun m t => ((y.mem _).1 (hm m t)).2) (by have := y.short; rw [List.length_append]; omega),
    ⟨y.S, y.quorum⟩, 0, 0, [], msgOf false, ⟨0, h.pos⟩, fun j hj hh => ?_⟩
  obtain ⟨⟨r₁, n₁, s₁, e₁⟩, ⟨r₂, n₂, s₂, e₂⟩, o, n, a, e⟩ := q j ((y.mem j).2 ⟨hj, hh⟩)
  obtain ⟨r₁, rfl⟩ := Option.isSome_iff_exists.1 s₁; obtain ⟨r₂, rfl⟩ := Option.isSome_iff_exists.1 s₂
  exact ⟨_, _, u, 0, 0, o, n, ⟨r₁, n₁, List.mem_append_right _ (mem_dealt (List.mem_append_left _ e₁))⟩,
    ⟨r₂, n₂, List.mem_append_right _ (mem_dealt (List.mem_append_left _ e₂))⟩,
    List.mem_append_right _ (mem_dealt (List.mem_append_right _ e)), a⟩
theorem whole_run (c) : ∃ x, Plays (game (signer ρ (W0 y)) c) x ∧ Keyed x ∧ SessionMasked x := by
  obtain ⟨x, x', L, r, hm, h₁, h₂, s, u, q⟩ := session (g := g0 y) (a := fun i => (a0 y i).toShare)
    y.ms y.nodup ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) h.mem h.width ⟨0, h.pos⟩
  obtain ⟨s', go⟩ := Runs.whole (T := signer ρ (W0 y)) ⟨rfl, rfl, rfl⟩ (toyTable _ sess hash)
    (a0 y) r (s0 y) (fun m t => ⟨signer_at (y := Y0 y) y rfl _ _ (hm m t), rfl⟩)
    (fun i x => by rcases x with x | x | x | x <;> rfl) (fun _ => rfl)
    (by have := y.short; change 0 + _ < _; rw [List.length_append]; omega)
  exact ⟨_, plays_key (y := Y0 y) (h.fit ..) sess_support c go, keyed_key (y := Y0 y) _ (requests (y := Y0 y) _),
    sessionMasked_of (fun j a b => (y.mem j).2 ⟨a, b⟩) (recovered_at (y := Y0 y) y rfl _ (x ++ x')) q⟩
theorem wins : (∀ c, (∃ A, 0 < (game (signer ρ (W0 y)) c).chance A) ∧ ∃ B, 0 < (dealtGame (signer ρ (W0 y)) c ⟨y.C', y.part⟩).chance B) ∧
    ∀ weak, ∃ B, 0 < (triesMasked ρ (W0 y) ⟨y.C', y.part⟩ weak).chance B :=
  ⟨fun c => ⟨game_wins (y := rowToy ρ y.C y.h (F ρ)) (h.fit ..) _ (masked_given _ _) c,
    dealt_wins _ (h.zero _) (masked_given _ _) c⟩, box_wins _ (h.zero _)⟩
omit h
def three : Case 3 2 1 := ⟨{2}, {0, 1}, {2}, 0, [0, 1], rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
  by decide, by decide, by decide⟩
theorem cases : ∀ z ∈ sizes, ∃ ρ, Rowed ρ ∧ ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ y : Case ρ.n ρ.t z.2.2,
    ρ.t - z.2.2 ≤ y.ms.length ∧ ∀ i ∉ y.C, i ∈ y.S := by
  simp only [sizes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rowed.2, rfl, rfl, three, by decide, by decide⟩, ⟨_, rowed.1, rfl, rfl, Rime.Live.Sign.O.two, by decide, by decide⟩,
    _, rowed.1, rfl, rfl, Rime.Live.Sign.O.both, by decide, by decide⟩
end Sign.M
theorem claims : Claims := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨ρ, h, a, b, y, p, -⟩ := M.cases z hz; exact ⟨ρ, h.listed, a, b, _, fair y _ _, fun _ _ => rfl, M.whole_run h y⟩
  · obtain ⟨ρ, h, a, b, y, -⟩ := M.cases z hz; exact ⟨ρ, h.listed, a, b, _, fair y _ _, _, y.sub, M.dealt_run h y⟩
  · obtain ⟨ρ, h, a, b, y, -, p⟩ := M.cases z hz
    obtain ⟨l, j, e⟩ := (List.eq_nil_or_concat y.ms).resolve_left (List.ne_nil_of_mem y.first)
    rw [List.concat_eq_append] at e
    exact ⟨ρ, h.listed, a, b, M.W0 y, fair y _ _, ⟨y.C', y.part⟩, y.sub, M.box_plays _ ⟨y.S, y.quorum⟩ (h.zero _) (Nat.succ_pos 98) h.mem
      h.width ⟨0, h.pos⟩ l j (e ▸ y.nodup) (fun i => e ▸ (y.mem i).trans ⟨(·.2), fun t => ⟨p i t, t⟩⟩) p⟩
  · obtain ⟨ρ, h, a, b, y, -⟩ := M.cases z hz; exact ⟨ρ, h.listed, a, b, _, fair y _ _, _, y.sub, M.wins h y⟩
end Rime.Mldsa87.MaskedForm.Live
