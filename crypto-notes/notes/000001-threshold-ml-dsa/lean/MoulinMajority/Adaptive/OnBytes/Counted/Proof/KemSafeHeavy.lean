import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeCalls
import MoulinMajority.Counted.Proof.Programs.SafeTop
/-! # The calls of the safe that read whole streams -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
open MoulinMajority.Counted.Programs (draws ev_drawn ev_refused named)
variable {G : Setup} (k : Kit G)

abbrev load₁ (_ : ℕ) (φ : Fees) : ℕ := 22200000000 + φ.sec
abbrev load₈ (_ : ℕ) (φ : Fees) : ℕ := 26900000000 + 8 * φ.sec
theorem late_made : Made 4000 (Does k (fun x : ℕ × List Bytes × Bool => .onlinePad x.1 x.2.1 x.2.2) true load₁) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y, h⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (2 ^ 12)) y b := ⟨hb⟩
    have : Has (sized 2) h (code h) := ⟨rfl, Small.out h⟩
    apply exLe
    · apply exMap (r := stream) (g := fun u => (draws u h, s.1)) (exPrf (z := true) Ev.want Ev.want (encShort (evLe (evApp (a := 2 ^ 12) Ev.want
        (evCons Ev.wantCode evNil)))) short_le)
      exact fun u => evBoth (ev_drawn Ev.want Ev.wantCode) (same s)
    · norm_num [wd_eq, size_lit, load₁]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem draws_made : Made 6000 (Does k (fun x : ℕ × StreamId => .draws x.1 x.2) true load₁) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, x⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, rfl, ha⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized 52) x (code x) := ⟨rfl, (Small.out x).trans (by decide +kernel)⟩
    apply exLe
    · apply Relay.exOpt (r := Cost.both named (many (sized 98) 4)) Ev.want (exPure (evBoth noDraws (same s)))
      exact fun y => exMap (r := stream) (g := fun u => (draws u x.2.1, s.1)) (exG (z := true) Ev.want (encShort (evLe (evCons (a := 520) Ev.want
        (Ev.coded (b := 98) (k := 4) Ev.want)))) short_le) fun u => evBoth (ev_drawn Ev.want Ev.wantCode) (same s)
    · norm_num [wd_eq, size_lit, load₁]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem dith_made : Made (2 ^ 17) (Does k (fun x : ℕ × List Bytes × Row => .dither x.1 x.2.1 x.2.2) true load₈) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y, r⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (2 ^ 12)) y b := ⟨hb⟩
    have : Has thin r c := ⟨hc⟩
    apply exLe
    · apply exMap (Ex.each (N := 8) (s := fun _ => stream) (e := ⟨rfl⟩) (h := fun i => exG (z := true) Ev.want (encShort (evLe (evApp
        (evCons (a := 520) (b := 2 ^ 12) Ev.want Ev.want) (evCons Ev.wantCode evNil)))) short_le))
      exact fun u => evBoth Ev.want (same s)
    · norm_num [wd_eq, size_lit, load₈]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem wide_made : Made (2 ^ 17) (Does k .wide true load₈) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p n v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨u, rfl, hu⟩ : ∃ u, v = pair (num 25) u ∧ cnt n u := ⟨_, tagged hv.1, hv.2⟩
    have : Has cnt n u := ⟨hu⟩
    apply exLe
    · apply exMap (Ex.each (N := 4) (s := fun _ => stream) (e := ⟨rfl⟩) (h := fun i => exG (z := true) Ev.want (encShort (evLe
        (evCons (a := 520) Ev.want (evCons Ev.wantCode (evCons Ev.wantCode evNil))))) short_le))
      exact fun u => evBoth Ev.want (same s)
    · norm_num [wd_eq, size_lit, load₈]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem show_made : Made 200 (Does k (fun x : ℕ × List Disclosure => .disclose x.1 x.2) true load₈) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, -⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    apply exLe
    · exact exPure (evBoth Ev.want (same s))
    · norm_num [wd_eq, size_lit, load₈]; omega
  · exact Sized.out.trans (by decide +kernel)
attribute [local irreducible] Stream.refused
theorem refusedSpot_made : Made 8000 (Does k (fun x : ℕ × StreamId => .refused x.1 (.inl x.2)) true load₁) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, x⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, _, rfl, ha, rfl, -⟩ := hv
    change Cost.Ex E δ _ (pair (pair _ (pair a (pair (pair (num 0) (code x)) (num 0)))) t) _ _ _ _
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized 52) x (code x) := ⟨rfl, (Small.out x).trans (by decide +kernel)⟩
    apply exLe
    · rw [Safe.answer]
      apply Relay.exOpt (r := Cost.both named (many (sized 98) 4)) Ev.want
      · exact exPure (evBoth ⟨_, 2, (rfl : run E (.num 1) _ = _), sized_pack.2 ⟨rfl, by decide⟩, le_rfl⟩ (same s))
      · exact fun y => exMap (r := stream) (exG (z := true) Ev.want (encShort (evLe (evCons (a := 520) Ev.want
          (Ev.coded (b := 98) (k := 4) Ev.want)))) short_le) fun u => evBoth (ev_refused Ev.want Ev.wantCode) (same s)
    · simp only [load₁, cond]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem refusedPad_made : Made 6000 (Does k (fun x : ℕ × List Bytes × Bool => .refused x.1 (.inr x.2)) true load₁) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y, h⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, _, rfl, ha, rfl, hb⟩ := hv
    change Cost.Ex E δ _ (pair (pair _ (pair a (pair (pair (num 1) (pair (code y) (code h))) (num 0)))) t) _ _ _ _
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (2 ^ 12)) y (code y) := ⟨rfl, (le_pair (le_pair hb).2).1⟩
    have : Has (sized 2) h (code h) := ⟨rfl, Small.out h⟩
    apply exLe
    · apply exMap (r := stream) (g := fun u => (u.refused (modulus h), s.1)) (exPrf (z := true) Ev.want Ev.want (encShort (evLe (evApp (a := 2 ^ 12) Ev.want
        (evCons Ev.wantCode evNil)))) short_le)
      exact fun u => evBoth (ev_refused Ev.want Ev.wantCode) (same s)
    · norm_num [wd_eq, size_lit, load₁]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem refused_made : Made 14100 (Does k (fun x : ℕ × (StreamId ⊕ List Bytes × Bool) => .refused x.1 x.2) true fun π φ => load₁ π φ + 100) :=
  ⟨Cost.pick (.comp .fst (.comp .fst (.comp .snd (.comp .snd .fst)))) [(refusedSpot_made k).code, (refusedPad_made k).code] 0,
    fun E β π L δ φ b j p ⟨n, x⟩ v s t hv hs hr => by
    obtain ⟨a, b', e, -, e', -⟩ := id hv
    cases x with
    | inl x => exact exLe (Ex.pick (k := 0) (m := 9) (by rw [e, e']; rfl) rfl
        ((refusedSpot_made k).spec E β π δ φ b j p (n, x) v s t hv hs hr)) (by norm_num)
    | inr y => exact exLe (Ex.pick (k := 1) (m := 9) (by rw [e, e']; rfl) rfl
        ((refusedPad_made k).spec E β π δ φ b j p (n, y) v s t hv hs hr)) (by norm_num), Sized.out.trans (by decide +kernel)⟩
theorem enc_made : Made 5100 (Does k .enc false fun π φ => fee π φ + 100) :=
  ⟨Cost.pick (.comp .fst (.comp .snd .fst)) [(encHost_made k).code, (encKey_made k).code] 0, fun E β π L δ φ b j p a v s t hv hs hr => by
    have e : v.snd = code a := hv.2.1
    cases a with
    | inl h => exact exLe (Ex.pick (k := 0) (m := 5) (congrArg (fun w : Val => Prog.ret (w.fst, 5)) e) rfl
        ((encHost_made k).spec E β π δ φ b j p h v s t hv hs hr)) (by norm_num)
    | inr y => exact exLe (Ex.pick (k := 1) (m := 5) (congrArg (fun w : Val => Prog.ret (w.fst, 5)) e) rfl
        ((encKey_made k).spec E β π δ φ b j p y v s t hv hs hr)) (by norm_num), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
