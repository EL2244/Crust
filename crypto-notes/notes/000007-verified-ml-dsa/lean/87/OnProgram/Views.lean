import OnProgram.Fips
import Signer.View
import Game.Red
import Basic.Numbers
import Orc.PointTools
import Orc.GenHideB
import Routines.Proof.Hint
import Game.BytesFacts
import Lang.CostErase
import Lang.CostBudget
import Orc.RunOut
import Lang.Link
import Lang.LogicRefl
import Lang.CNames
import Lang.CTime
/-! The specification shows what the views list. -/
namespace MlDsa.PPf
open Sig Sig.Encode MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass pattern packed unpacked rows hintOk events)
open MlDsa.Signer (taken keyView opening tries muView signView)
open Problems (tab polysQ)
variable (O : Oracle)

theorem taken_eq {s : Bytes} (h : ∀ b ∈ s, b < 256) : taken s = pattern s :=
  List.map_congr_left fun b hb => (by decide +kernel : ∀ b < 256, (Fips.halves [b % 16]).length - 1 + 2 * ((Fips.halves [b / 16 % 16]).length - 1) =
    (if b % 16 < 15 then 1 else 0) + if b / 16 < 15 then 2 else 0) b (h b hb)
attribute [local irreducible] stream MlDsa.hash Fips.keyGen taken pattern Fips.halves rowsA Signer.Spec.pkOf Signer.Spec.skOf
theorem key_view (ξ : Bytes) : Gives O (keyView ξ) ((keygenO O ξ).map outside) := by
  unfold keyView
  refine gives_bind O (hash_gives O ..) (gives_bind O (gives_streams O ..) (gives_bind O (gives_keyGen O ξ) ?_))
  unfold keygenO keyO streamsS
  dsimp only
  have e : ∀ x : Nat → Bytes, (tab 15 fun r => stream O .shake256 (x r) 512).map (fun s => (Ev.reveal (taken s) : Ev)) =
      ((tab 15 fun r => stream O .shake256 (x r) 512).map fun s => (Ev.reveal (pattern s) : Ev)).map outside := fun x => by
    rw [List.map_map]
    refine List.map_congr_left fun s hs => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hs
    rw [taken_eq (stream_lt O _ _ _)]; rfl
  rw [e]
  by_cases c : Short (rowsA O ((stream O .shake256 (ξ ++ [8, 7]) 128).take 32)) ∨ Short ((tab 15 fun r => stream O .shake256
    (((stream O .shake256 (ξ ++ [8, 7]) 128).drop 32).take 64 ++ [r, 0]) 512).map Fips.halves)
  · rw [if_pos c, if_pos c, List.map_append]; rfl
  · rw [if_neg c, if_neg c, List.map_append]; rfl
/-- The number of tests that an attempt passes before one fails. -/
def passed (p : Pass) : Fin 3 := if !p.okR then 0 else if !p.okZ then 1 else 2
/-- The events of an attempt before z and h. -/
def before (quick : Bool) (p : Pass) : Seen := (p.shows quick).map outside |>.take ((p.shows quick).length - if p.accepts then 2 else 0)
theorem tries_view (quick : Bool) {f : Nat → Orc (Option (Option Bytes))} {o} {g : Nat → Pass} (h : ∀ κ, Gives O (f κ) (resOf (g κ)))
    (ho : ∀ κ, Gives O (o κ (resOf (g κ))) (before quick (g κ)))
    (k : ∀ κ, (g κ).accepts = true → (g κ).ct.length = 64 ∧ IsBytes (g κ).ct ∧ weight (g κ).h ≤ 75) (n κ : Nat) :
    Gives O (tries f o n κ) ((events quick (upToO Pass.stops g n κ)).map outside) := by
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    unfold tries upToO
    refine gives_bind O (h κ) (gives_bind O (ho κ) ?_)
    unfold resOf before
    cases a : (g κ).accepts
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Nat.sub_zero, List.take_of_length_le (by simp)]
      cases hf : (g κ).full
      · rw [if_neg Bool.false_ne_true, if_pos (by simp [Pass.stops, hf])]
        simp [events, Pass.sig, a, outside, Gives, pure]
      · rw [if_pos rfl, if_neg (by simp [Pass.stops, hf, a])]
        refine gives_bind O (ih _) ?_
        rw [← List.map_append]
        refine congrArg (List.map outside) ?_
        rw [events, events, List.getLast?_cons]
        cases (upToO Pass.stops g n (κ + 7)).getLast? <;> simp [Pass.sig, a]
    · obtain ⟨k1, k3, k2⟩ := k κ a
      obtain ⟨-, -, h', r3, r4⟩ := sig_roundtrip _ (rows (g κ).z) _ k1 k3 k2
      have r2 : ((sigEncode (g κ).ct (rows (g κ).z) (g κ).h).drop 64).take 4480 = packed 20 524288 7 (g κ).z := by
        rw [sigEncode_rows k1 k3 _ k2, List.drop_left' k1, ← Fips.bitPack_eq]; exact List.take_left' (length_packed ..)
      have a' := a
      simp only [Pass.accepts, Bool.and_eq_true] at a'
      rw [a'.1.1.1, if_pos (c := Pass.stops _ = true) (by simp [Pass.stops, a])]
      simp only [events, Pass.sig, a, if_true, r2, r3, List.flatMap_singleton, List.getLast?_singleton, Option.elim, Option.any_some]
      rw [List.map_congr_left (g := fun n => ((g κ).h (n / 256) (n % 256)).toNat) fun n hn => by
        rw [r4 _ _ (by have := List.mem_range.1 hn; omega) (by omega)]]
      cases quick <;> simp only [Pass.shows, a, a'] <;> rfl
attribute [local irreducible] maskO rowY polysQ Polys.matVec Signer.Spec.high Fips.expandMask weight in
theorem opening_view (quick : Bool) (ρA μ ρ : Bytes) (κ : Nat) {p : Pass} {k : Nat → Fin 3} (hk : k κ = passed p) (hw : p.accepts = true → weight p.h ≤ 75)
    (hc : p.ct = stream O .shake256 (μ ++ Signer.Spec.high (Polys.matVec (matA O ρA) (polysQ (maskO O ρ κ)))) 64) :
    Gives O (opening (if quick then some k else none) (rowsA O ρA) μ ρ κ (resOf p)) (before quick p) := by
  unfold opening
  cases quick
  · have := fun a => (sig_roundtrip p.ct (rows p.z) p.h (hc ▸ length_stream ..) (hc ▸ stream_lt _ _ _ _) (hw a)).1
    unfold resOf before Pass.shows Pass.sig
    cases a : p.accepts
    · cases p.full <;> rfl
    · rw [show p.full = true by simp only [Pass.accepts, Bool.and_eq_true] at a; exact a.1.1.1]
      simp only [if_true, Bool.false_eq_true, if_false, this a]; rfl
  refine gives_bind O (gives_expandMask O ρ κ) ?_
  dsimp only
  rw [w1Encode_congr (b := fun i j => Rounding.highBits 261888 (Polys.coef (Polys.matVec (matA O ρA) (polysQ (maskO O ρ κ)) i) j)) fun i j hi hj => by
    rw [times_coef _ _ hi hj, matA_eq, matVec_congr _ fun l hl => rowY_eq O ρ κ hl]]
  refine gives_bind O (hash_gives O ..) ?_
  unfold Signer.Spec.high at hc
  rw [← hc, hk]
  obtain ⟨ct, a, b, c, d, z, h⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
attribute [local irreducible] Fips.pass tries upToO unpacked bitUnpack events Fips.expandA hintOk maskO matA sib Polys.toq Polys.matVec polysQ
  Signer.Spec.hint Signer.Spec.cent Signer.Spec.failZ Signer.Spec.failR ballO weight opening before passed in
theorem mu_view (quick : Bool) (sk μ rnd : Bytes) :
    ∃ k, Gives O (muView (if quick then some k else none) sk μ rnd) ((signMuO O quick sk μ rnd).map outside) := by
  refine ⟨fun κ => passed (passO O (matA O (sk.take 32)) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) μ
    (stream O .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64) κ), ?_⟩
  unfold muView signMuO
  rw [Fips.secrets_eq]
  refine gives_bind O (gives_expandA O _) ?_
  by_cases c : Short (rowsA O (sk.take 32))
  · rw [if_pos c]; exact (if_pos c).symm ▸ rfl
  rw [if_neg c]
  have w : ∀ A s t ρ κ, (passO O A s t μ ρ κ).accepts = true → weight (passO O A s t μ ρ κ).h ≤ 75 := fun A s t ρ κ a => by
    unfold Pass.accepts passO at a
    unfold passO
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a
    have := a.2
    unfold hintOk at this
    exact this.2
  exact (if_neg c).symm ▸ gives_bind O (hash_gives O ..) (gives_bind O (tries_view O quick (gives_fpass O (sk.take 32) _ _ _ _ _ (polysQ_unpacked 3 2 sk 128)
    (fun i => (congrArg (fun o => Polys.ofInts (bitUnpack 3 2 ((sk.drop o).take (32 * 3))))
      (show 800 + 32 * 3 * i = 128 + 32 * 3 * (7 + i) by omega)).trans (polysQ_unpacked 3 2 sk 128 (7 + i)))
    (polysQ_unpacked 13 4096 sk 1568) μ _) (fun κ => opening_view O quick _ _ _ κ rfl (w _ _ _ _ _) rfl)
    (fun κ a => ⟨length_stream .., stream_lt _ _ _ _, w _ _ _ _ _ a⟩) 1024 0) rfl)
attribute [local irreducible] muView signMuO in
theorem sign_view (quick ext : Bool) (sk M rnd : Bytes) :
    ∃ k, Gives O (signView (if quick then some k else none) ext sk M rnd) ((signO O quick ext sk M rnd).map outside) := by
  unfold signView signO
  cases ext
  · rw [if_neg Bool.false_ne_true]
    obtain ⟨k, g⟩ := mu_view O quick sk (stream O .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd
    refine ⟨k, ?_⟩
    rw [if_neg Bool.false_ne_true]
    split
    · rfl
    · exact gives_bind O (hash_gives O ..) g
  · obtain ⟨k, g⟩ := mu_view O quick sk M rnd
    refine ⟨k, ?_⟩
    rw [if_pos rfl, if_pos rfl]
    split
    · exact g
    · rfl
end MlDsa.PPf
