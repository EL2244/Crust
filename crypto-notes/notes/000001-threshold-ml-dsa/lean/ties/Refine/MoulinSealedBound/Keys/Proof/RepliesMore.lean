import Refine.MoulinSealedBound.Keys.Proof.RepliesRead
/-! # The values of the further points at fixed tables -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn Sound RoundOk)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinMajority.ByteBlame.Road.Sight (Alike)
open MoulinMajority.Sessions (Memory Mac)
open MoulinMajority.Sealed.Core (sendP tookLate)
variable {G : Setup} {α : Type}
open Moulin.Engine (nth)
namespace Machine
variable {M : Machine G} {b : Purse G} {i j : Party G}
/-- The party is in the committee. -/
abbrev In (M : Machine G) (j : Party G) : Prop := j ∈ G.members M.T.home
theorem eval_lifted (p : Sealed.OnBytes.Octets G α) : Hop.eval M.octet (Making.lifted p) = Hop.eval (M.under b (fun _ => none) [] []).octet p := by
  rw [Making.lifted, Hop.eval_via]
  exact congrArg (Hop.eval · p) (funext fun z => by rcases z with z | z | z <;> rfl)
theorem gOf_fn {w} (h : label w ≠ label "tie") (parts) : M.X.gOf w parts = M.X.fn (Sealed.OnBytes.xofIn w parts) := dif_neg fun u => h u.1
theorem names_two (hi : M.In i) (hj : M.In j) : (M.T.setting M.pk).Names [i, j] := ⟨by simp; exact ⟨hi, hj⟩, by simp, nofun⟩
theorem more_of {x : More G} {f} (h : M.T.input M.pk M.cx x = some f) : M.more x = x.cut (Sealed.OnBytes.bytesOf f (M.X.fn f)) := by
  have e : M.T.value M.pk M.cx x = (M.T.input M.pk M.cx x).elim (.ask (.inr x) .ret) fun f =>
      Making.lifted ((fun y => x.cut (Sealed.OnBytes.bytesOf f y)) <$> Sealed.OnBytes.fn f) := by
    cases x <;> first | rfl | cases h
  show Hop.eval M.octet (M.T.value M.pk M.cx x) = _
  rw [e, h]; rfl
theorem more_half {k : Sealed.OnBytes.Keys.Short} {u v : Ct} (hi : M.In i) (hj : M.In j) : M.more (.half k i j (.keygen M.T.home, u, v)) =
    MoulinSealed.first 64 (M.X.prfOf (List.ofFn k) "pair" [Sealed.OnBytes.part i, Sealed.OnBytes.part j, M.cx, List.ofFn u, List.ofFn v]) :=
  more_of (x := .half k i j (.keygen M.T.home, u, v)) (if_pos ⟨rfl, names_two hi hj⟩)
theorem more_coins {sv : Dig} (hi : M.In i) (hj : M.In j) : M.more (.coins sv (.keygen M.T.home) i j) = MoulinSealed.first 32 (M.X.prfOf (List.ofFn sv) "sealed coins"
    [encode (M.T.making (G := G) M.cx), Sealed.OnBytes.num i, Sealed.OnBytes.num j, keyIn (M.T.bytes M.pk) j]) :=
  more_of (x := .coins sv (.keygen M.T.home) i j) (if_pos ⟨rfl, names_two hi hj⟩)
theorem more_source (seed : Dig) : M.more (.source seed) = MoulinSealed.first 64 (M.X.gOf "source" [List.ofFn seed, [], le 8 3]) := by
  rw [gOf_fn (by decide)]
  exact more_of (x := .source seed) rfl
theorem more_wide (key : Dig) : M.more (.wide key) = fun j : Fin 4 => M.X.gOf "draw" [List.ofFn key, text "wide", le 2 j] := by
  show Hop.eval M.octet (Making.lifted _) = _
  rw [eval_lifted (b := ⟨0, fun _ => [], []⟩)]
  refine (Hop.eval_each (α := MoulinMajority.Stream) _ _).trans (funext fun j => ?_)
  rw [gOf_fn (by decide)]; rfl
theorem more_pad {k rid : Dig} (hi : M.In i) (hj : M.In j) (n) : M.more (.pad k rid i j) n =
    let at' (h : Bool) := (M.X.prfOf (List.ofFn k) "pad" [List.ofFn rid, Sealed.OnBytes.part i, Sealed.OnBytes.part j, le 8 (modulus h)]).draw (modulus h) n
    ((at' false : Moulin.Fp), (at' true : Fq)) := by
  have : M.more (.pad k rid i j) = Hop.eval M.octet (M.T.value M.pk M.cx (.pad k rid i j)) := rfl
  rw [this, Site.value, if_pos (names_two hi hj), eval_lifted (b := ⟨0, fun _ => [], []⟩)]
  rfl
theorem wideOf_eq (s : Fin 4 → MoulinMajority.Stream) : Sealed.OnBytes.Keys.wideOf s = MoulinMajority.wideOf s := funext fun k => by
  unfold Sealed.OnBytes.Keys.wideOf MoulinMajority.wideOf
  by_cases c : k < 1301
  · rw [if_pos c, nth, dif_pos c]
  · rw [if_neg c, nth, dif_neg c]; simp
/-- The wide integers of the process are those of the state after round 23. -/
theorem wide_eq {H : Here G} {ρ} (ht : H.l.task = .keygen ρ) (hn : H.l.n = 22) {κ nm l} {u : Source} {th seed : Dig}
    (hs : seed = (M.under b κ nm l).asks (.seeds u th) 0) (kem x c tail) : M.asks b (.wide u th) = (keyAfter M.X H kem seed x c tail).wide := by
  have e : (keyAfter M.X H kem seed x c tail).wide =
      MoulinMajority.wideOf fun j : Fin 4 => M.X.gOf "draw" [(M.X.gOf "source" [List.ofFn seed, [], le 8 3]).read 0 64, text "wide", le 2 j] := by
    show (if (H.landingAt M.X x c).n = 22 ∧ _ then _ else _) = _
    rw [if_pos ⟨hn, by
      show ((if (H.landingAt M.X x c).n = 0 then _ else _ : Here G).l.task matches .keygen _) = true
      rw [if_neg (by show ¬ H.l.n = 0; omega)]
      show (H.l.task matches .keygen _) = true
      rw [ht]⟩]
    rfl
  rw [e, (further G M b).2.2.1, wideOf_eq, more_wide, more_source, Fixed.ofFn_first, hs]
  rfl
end Machine
end Refine.MoulinSealedBound.Keys
