import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesRead
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Committee
/-! # The values of the further points at fixed tables -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn Sound RoundOk)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike)
open MoulinHelped.Sessions (Memory Mac)
open Refine.MoulinHelpedSealed.Keys (restep renum Rests keying_renum follows_next done_at rounding_key tests_key bytes_key knows_key early_key late_key tidy_keep Fit xor_bytes first_fields first_own first_common pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (key_later sending_facts sending_quiet sending_restep)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
variable {G : Setup} {α : Type}
open Moulin.Engine (nth)
namespace Machine
variable {M : Machine G} {b : Wallet G} {i j : Party G}
/-- The party is in the committee. -/
abbrev In (M : Machine G) (j : Party G) : Prop := j ∈ G.members M.home
theorem gOf_fn {w} (h : label w ≠ label "tie") (parts) : M.X.gOf w parts = M.X.fn (Sealed.OnBytes.xofIn w parts) := dif_neg fun u => h u.1
/-- The value at a point outside a resharing. -/
theorem point_spot (hS : M.Ok) {z} (hz : M.Listed z M.home) (κ nm l) (x : Point G) (f : M.Usual x) : (M.under b z κ nm l).point x = unspot M.i bare' x (M.spot (Sealed.OnBytes.ChosenMoves.spot M.i bare' x)) :=
  (under_point hS hz x f).symm
theorem secret_spot (hS : M.Ok) {z} (hz : M.Listed z M.home) (κ nm l) (s : Source) : (M.under b z κ nm l).secret s = Move.secretOf M s := by
  have e : (M.under b z κ nm l).drawn s = M.spot (.draw M.hedge s) := point_spot hS hz κ nm l (.draw M.hedge s) trivial
  rw [Fixed.secret, e, Move.secretOf]
  generalize M.spot (.draw M.hedge s) = v
  exact point_spot hS hz κ nm l (.secret v M.i (s.1 % 2 ^ 64)) rfl
theorem proper_plain (h : Option (Handle G)) (a c : Party G) : Proper h ∅ a c ↔ Proper none ∅ a c := by simp [Proper]
theorem nums_plain (h : Option (Handle G)) (a c : Party G) : nums h ∅ a c = nums none ∅ a c := by simp only [Sealed.OnBytes.ChosenMoves.nums, proper_plain h]
theorem marks_plain (h : Option (Handle G)) (a c : Party G) : marks h ∅ a c = marks none ∅ a c := by simp only [marks, proper_plain h]
theorem rising_plain (h : Option (Handle G)) (p : Party G × Party G) : rising h ∅ p = rising none ∅ p := by simp only [rising, proper_plain h, marks_plain h]
theorem run_spot (hS : M.Ok) {z} (hz : M.Listed z M.home) {κ : Ring G} (pl : κ.new = ∅) (nm l rid) (j : Party G) : (M.under b z κ nm l).runKey j rid =
    M.spot (.keyed (M.keyAt b j (κ j)) (.run rid (rising (κ j) ∅ (Sessions.pairOf M.i j)))) := by
  refine ((wishes G M b).2.2.1 hS z κ nm l (.runKey j rid) hz pl rfl).symm.trans (((further G M b).2.2.2.2 κ (.runKey j rid)).trans ?_)
  show M.spot (.keyed _ (.run rid (rising _ κ.new _))) = _
  rw [pl, rising_plain, rising_plain (κ j)]
theorem marks_in (hG : G.Ok) (hi : M.In i) (hj : M.In j) (h) : marks h ∅ i j = (.inl (G.point i), .inl (G.point j)) := by
  have e : G.committee i = G.committee j := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
  have : Proper h ∅ i j := .inl ⟨e, by simp, by_contra fun n => by
    rw [not_or, not_not] at n; exact n.2 ((hG.2 M.home).1.injOn hi hj n.1)⟩
  simp only [marks, if_pos this, Sealed.OnBytes.ChosenMoves.number, notMem_empty, if_false, if_true, Nat.add_zero]
theorem made_of {l} {x : More G} {f} (h : Making.further M.pk l.read x = some f) : M.more l x = cutMore x (Sealed.OnBytes.bytesOf f (M.X.fn f)) := by
  have e : valueMore M.pk l.read x = (Making.further M.pk l.read x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f =>
      (fun y => cutMore x (Sealed.OnBytes.bytesOf f y)) <$> Making.fn f := by
    cases x <;> first | rfl | cases h
  rw [more, e, h]; rfl
theorem made_half {y} (kn : M.Knows b y M.home) {k : Sealed.OnBytes.ChosenMoves.Short} {u v : Ct} (hi : M.In i) (hj : M.In j) : M.more b.tops (.half k i j (⟨(M.cx y).drop 2, 0, M.home, M.home⟩, u, v)) =
    HelpedLayer.first 64 (M.X.prfOf (List.ofFn k) "pair" [Sealed.OnBytes.part i, Sealed.OnBytes.part j, M.cx y, List.ofFn u, List.ofFn v]) := by
  have t : b.tops.read ⟨(M.cx y).drop 2, 0, M.home, M.home⟩ = (M.cx y).take 2 := by rw [Tops.read, show b.tops.lookup _ = _ from kn]; rfl
  have e : Making.further M.pk b.tops.read (.half k i j (⟨(M.cx y).drop 2, 0, M.home, M.home⟩, u, v)) =
      some (.prf (List.ofFn k) (label "pair") (encode [le 1 (G.point i), le 1 (G.point j), M.cx y, List.ofFn u, List.ofFn v])) := by
    refine (if_pos ⟨rfl, by rw [List.length_drop, M.cx_length], mem_union_left _ hi, mem_union_left _ hj, ⟨_, hi⟩, ⟨_, hi⟩, by rw [t, List.length_take, M.cx_length]; rfl⟩).trans ((if_pos rfl).trans ?_)
    rw [t, List.take_append_drop]
  exact made_of e
theorem made_source {l} (seed : Dig) : M.more l (.source seed) = HelpedLayer.first 64 (M.X.gOf "source" [List.ofFn seed, [], le 8 3]) := by
  rw [gOf_fn (by decide)]
  exact made_of (x := .source seed) rfl
theorem made_wide {l} (key : Dig) : M.more l (.wide key) = fun j : Fin 4 => M.X.gOf "draw" [List.ofFn key, text "wide", le 2 j] := by
  refine (Hop.eval_each (α := MoulinHelped.Stream) _ _).trans (funext fun j => ?_)
  rw [gOf_fn (by decide)]; rfl
theorem made_pad (hG : G.Ok) {k rid : Dig} (hi : M.In i) (hj : M.In j) (h n) : M.spot (.keyed k (.pad rid (marks h ∅ i j))) n =
    let at' (h : Bool) := (M.X.prfOf (List.ofFn k) "pad" [List.ofFn rid, Sealed.OnBytes.part i, Sealed.OnBytes.part j, le 8 (modulus h)]).draw (modulus h) n
    ((at' false : Moulin.Fp), (at' true : Fq)) := by
  have a := hG.1 i; have c := hG.1 j
  have e (u) : padIn k rid ((.inl (G.point i), .inl (G.point j)) : Labels G) u =
      some (Sealed.OnBytes.prfIn k "pad" [List.ofFn rid, Sealed.OnBytes.part i, Sealed.OnBytes.part j, le 8 (modulus u)]) := by
    simp only [padIn, inParts, if_pos (show G.point i < 256 ∧ G.point j < 256 by omega)]; rfl
  rw [marks_in hG hi hj, spot, value, Hop.eval_ask, e, e]
  have one (f : Bytes) (u : Bool) : Hop.eval M.octet (Making.drawnAt (G := G) (some (Sealed.OnBytes.prfIn k "pad" [List.ofFn rid, Sealed.OnBytes.part i, Sealed.OnBytes.part j, f])) u) =
      some fun n : Fin (2 ^ 21) => (M.X.prfOf (List.ofFn k) "pad" [List.ofFn rid, Sealed.OnBytes.part i, Sealed.OnBytes.part j, f]).draw (modulus u) n := by
    rw [Making.drawnAt, Option.elim_some, Hop.eval_map]
    exact congrArg (fun s : MoulinHelped.Stream => some fun n : Fin (2 ^ 21) => s.draw (modulus u) n) (Fixed.nth_self _)
  rw [Hop.eval_bind, one, Hop.eval_bind, one, Hop.eval_pure]
  simp only [Option.elim_some]
theorem wideOf_eq (s : Fin 4 → MoulinHelped.Stream) : Sealed.OnBytes.ChosenMoves.wideOf s = MoulinHelped.wideOf s := funext fun k => by
  unfold Sealed.OnBytes.ChosenMoves.wideOf MoulinHelped.wideOf
  by_cases c : k < 1301
  · rw [if_pos c, nth, dif_pos c]
  · rw [if_neg c, nth, dif_neg c]; simp
/-- The wide integers of the process are those of the state after round 23. -/
theorem wide_eq (hS : M.Ok) {z} (hz : M.Listed z M.home) {H : Here G} {ρ} (ht : H.l.task = .keygen ρ) (hn : H.l.n = 22) {κ nm l} {u : Source} {th seed : Dig}
    (hs : seed = (M.under b z κ nm l).asks (.seeds u th) 0) (kem x c tail) : M.asks b (.wide u th) = (keyAfter M.X H kem seed x c tail).wide := by
  have e : (keyAfter M.X H kem seed x c tail).wide =
      MoulinHelped.wideOf fun j : Fin 4 => M.X.gOf "draw" [(M.X.gOf "source" [List.ofFn seed, [], le 8 3]).read 0 64, text "wide", le 2 j] := by
    show (if (H.landingAt M.X x c).n = 22 ∧ _ then _ else _) = _
    rw [if_pos ⟨hn, by
      show ((if (H.landingAt M.X x c).n = 0 then _ else _ : Here G).l.task matches .keygen _) = true
      rw [if_neg (by show ¬ H.l.n = 0; omega)]
      show (H.l.task matches .keygen _) = true
      rw [ht]⟩]
    rfl
  have sd : (M.under b z κ nm l).asks (.seeds u th) = M.spot (.seeds (Move.secretOf M u) th (G.point M.i)) :=
    ((wishes G M b).2.2.1 hS z bare' nm l (.seeds u th) hz rfl rfl).symm.trans ((further G M b).2.2.2.2 bare' (.seeds u th))
  rw [e, (further G M b).2.2.1, wideOf_eq, made_wide, made_source, Fixed.ofFn_first, hs, sd]
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
