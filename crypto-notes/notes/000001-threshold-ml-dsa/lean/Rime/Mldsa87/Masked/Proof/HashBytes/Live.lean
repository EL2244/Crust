import Rime.Mldsa87.Masked.Proof.HashBytes.LiveBase
import Rime.Mldsa87.Masked.Proof.HashBytes.Served
import Rime.Mldsa87.Masked.Witness.Live.All
import Rime.Mldsa87.Witness.Live.Win
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole Rime.Mldsa87.Wide
open Rime.Live (Case)
open Rime.Mldsa87.Live (toyF toyWorld toyTable keyed_key fine use_piece use_id lead_some toy_verifies)
open Rime.Mldsa87.Live.Sign (Move Runs signer_at recovered_at requests ballOf)
open Rime.Mldsa87.MaskedForm.Live (rowToy rowToy_fit masked_given)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
theorem const_plain : ∀ b : Fin 256, ¬ Headed (B.bytes (fun _ => b : Out)) := by unfold Headed; decide +kernel
theorem hash_plain (x : Bytes) : ¬ Headed (B.bytes (Live.Sign.hash x)) := by
  have a : ¬ Headed (B.bytes fine) ∧ ¬ Headed (B.bytes (Rime.Live.Sign.flip fine)) := by unfold Headed; decide +kernel
  unfold Live.Sign.hash ballOf; split_ifs
  exacts [a.2, a.1, const_plain _, const_plain _, const_plain _]
theorem orderly {ρ : Row} {W : World ρ.n} (h : ρ ∈ allowed) {w : Wire (Masked.setting ρ W)} (i : Wired w w.suite "rime/masked-87/") {e} (he : Ends e) :
    ∃ Inv, Orderly (code w) e Inv :=
  have sv := served h i.masked
  orders _ _ _ e sv.sound sv.sizes sv.clean (ending_ends he)
open Rime.Mldsa87.MaskedForm.Live.Sign.M in
theorem run_at {ρ : Row} {l : ℕ} (h : Rowed ρ) (y : Case ρ.n ρ.t l) : ∃ w : Wire (Masked.setting ρ (W0 y)), Wired w w.suite "rime/masked-87/" ∧
    ∀ whole e, Ends e → ∃ l ok, Rime.Live.Plays (both (code w) whole e) (Wide.sent (code w) l ok) ∧ Live.Keyed l ∧ Live.SessionMasked l := by
  let w : Wire (Masked.setting ρ (W0 y)) := Carry.wire (Y0 y) 3 "rime/masked-87/"
  have i : Wired w w.suite "rime/masked-87/" := Carry.wired (Y0 y) 3 "rime/masked-87/"
  refine ⟨w, i, fun whole e he => ?_⟩
  have sv := served (W := W0 y) h.listed i.masked
  obtain ⟨Inv, O⟩ := orderly h.listed i he
  obtain ⟨x, x', L, r, hm, h₁, h₂, s, u, q⟩ := Live.Sign.M.session (g := g0 y) (a := fun i => (a0 y i).toShare)
    y.ms y.nodup ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) h.mem h.width ⟨0, h.pos⟩
  obtain ⟨s', go⟩ := Runs.whole (T := Masked.signer ρ (W0 y)) ⟨rfl, rfl, rfl⟩ (toyTable _ Live.Sign.M.sess Live.Sign.hash)
    (a0 y) r (s0 y) (fun m t => ⟨signer_at (y := Y0 y) y rfl _ _ (hm m t), rfl⟩)
    (fun i x => by rcases x with x | x | x | x <;> rfl) (fun _ => rfl)
    (by have := y.short; change 0 + _ < _; rw [List.length_append]; omega)
  have req := requests (y := Y0 y) (T := Masked.signer ρ (W0 y)) (x ++ x')
  exact ⟨_, _, plays_at (y := Y0 y) (T := Masked.signer ρ (W0 y)) (C := code w) (h.fit ..) sv.sound O whole hash_plain go req,
    keyed_key (y := Y0 y) _ req, Live.Sign.sessionMasked_of (fun j a b => (y.mem j).2 ⟨a, b⟩)
      (recovered_at (y := Y0 y) y rfl _ (x ++ x')) q⟩
theorem runs : Runs := fun z hz => by
  obtain ⟨ρ, h, a, b, y, -⟩ := Live.Sign.M.cases z hz
  exact ⟨ρ, h.listed, a, b, _, Live.fair y _ _, fun _ _ => rfl, run_at h y⟩
theorem met_at (ρ) (hl : ρ ∈ rows.take 2) (C : Finset (Fin ρ.n)) (h) (hh : h ∉ C) (a : #C ≤ ρ.t - 1) (b : ρ.t - 1 ≤ ρ.n) :
    ∃ (W : World ρ.n) (w : Wire (Masked.setting ρ W)) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n),
      #W.C = #C ∧ 1 ≤ W.qG ∧ 1 ≤ W.qS ∧ Wired w w.suite "rime/masked-87/" ∧ Bound.Fit C' ld ∧ ∀ whole e, Ends e →
      ∃ (A : Quantum.Attacker _ (Wide.Ask (Wide.Bare (code w))) _ _) (h N : ℕ), let o := hashes (code w);
        A.Caps o 1 1 1 h ∧ (∀ i, Law.Calls o (A.shadow i) (h + 1)) ∧ Sends o A.shadow N ∧ 0 < (both (code w) whole e).chance A.shadow := by
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) a (by simpa using b)
  let F := toyF ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => 0) fun _ _ => 0
  let y := rowToy ρ C h F
  let T := Masked.signer ρ (toyWorld ρ.n C h F)
  have f := rowToy_fit ρ hl C h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
  obtain ⟨ld, e⟩ := lead_some (G := y.G) f.one f.le ⟨D, d⟩
  let w : Wire (Masked.setting ρ (toyWorld ρ.n C h F)) := Carry.wire y 3 "rime/masked-87/"
  have i : Wired w w.suite "rime/masked-87/" := Carry.wired y 3 "rime/masked-87/"
  refine ⟨toyWorld ρ.n C h F, w, ⟨D, d⟩, ld, rfl, by show 1 ≤ 99; decide, by show 1 ≤ 99; decide, i,
    ⟨hh, s, e, by show 99 ≤ _; norm_num, toy_verifies⟩, fun whole l he => ?_⟩
  have sv := served (W := toyWorld ρ.n C h F) (allowed_of_listed (List.mem_of_mem_take hl)) i.masked
  obtain ⟨Inv, O⟩ := orderly (allowed_of_listed (List.mem_of_mem_take hl)) i he
  exact wins_at (y := y) (T := T) (C := code w) f sv.sound O whole (masked_given ρ _) (he.imp_right fun u => ⟨_, u⟩)
theorem met : Met := by
  have m₀ : rows[0]'(by decide) ∈ rows.take 2 := List.mem_iff_getElem.2 ⟨0, by decide, by simp⟩
  have m₁ : rows[1]'(by decide) ∈ rows.take 2 := List.mem_iff_getElem.2 ⟨1, by decide, by simp⟩
  refine ⟨⟨⟨2, 2, 1⟩, le_rfl, le_rfl, by norm_num, le_rfl⟩, ?_⟩
  simp only [Bound.sizes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, List.mem_of_mem_take m₁, rfl, rfl, met_at _ m₁ ({1} : Finset (Fin 3)) (0 : Fin 3)
      (notMem_singleton.2 (by decide : (0 : Fin 3) ≠ 1)) (by decide) (by decide)⟩,
    ⟨_, List.mem_of_mem_take m₀, rfl, rfl, met_at _ m₀ ({1} : Finset (Fin 2)) (0 : Fin 2)
      (notMem_singleton.2 (by decide : (0 : Fin 2) ≠ 1)) (by decide) (by decide)⟩,
    _, List.mem_of_mem_take m₀, rfl, rfl, met_at _ m₀ (∅ : Finset (Fin 2)) (0 : Fin 2) (notMem_empty _) (by decide) (by decide)⟩
end Rime.Mldsa87.MaskedForm.Joined
