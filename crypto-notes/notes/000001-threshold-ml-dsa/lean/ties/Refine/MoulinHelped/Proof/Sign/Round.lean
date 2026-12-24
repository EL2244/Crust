import Refine.MoulinHelped.Proof.Sign.Round3
import Refine.MoulinHelped.Proof.Sign.Round4
import Refine.MoulinHelped.Proof.Sign.Round5
import Refine.MoulinHelped.Proof.Sign.Round6
open Common MoulinMajority MoulinHelped
/-! # The rounds of an online phase -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {pub : ℕ → ℕ → Fq} {H0 H : Here G} {keep : OutputShares} {p : ReadyBatch} {ts : List ℕ} {mu : Bytes}
  {r : ℕ} {wt} {s : sign.Signing} {k : Rest G} {b : sign.Batch} {y : Slice U8} {o : Host} {x : Cut G} {common : Bytes} {d c}

/-- A round on a reply that the channel took. A follower has no symbols of a spread vector, so any values that fit stand for them. -/
theorem round_took (h : SignAt X role pub H0 keep p ts mu r wt s H k) (hb : Loaded role b H0 keep p)
    (ht : Took X role s H y o x common d c) {l : Party G → Vals}
    (hl : if role = .follower ∧ r = 1 then (fit G.point H0.l.task.parties H0.l.task.f l).isSome = true else l = (H.landingAt X x common).lst) :
    sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu (r + 1) (digitsAfter H0 p ts r wt l)
      (takenAfter X H0 p ts mu wt l) (H.afterAt X o x common) (answered X (k (H.landingAt X x common).r l)) ⦄ := by
  have hh := h.holds
  cases hh with
  | one a1 a2 _ => exact round2 h hb ht rfl a1 a2
  | two a1 a2 a3 a4 =>
    have e : answered X (after2 H0.l.task H0.l.party p ts mu (H.landingAt X x common).r l) =
        after2 H0.l.task H0.l.party p ts mu (H.landingAt X x common).r l := by
      unfold after2; cases fit G.point H0.l.task.parties H0.l.task.f l <;> rfl
    rw [e]
    exact round3 h hb ht rfl a1 a2 a3 (fun u => (a4 u).1) (fun u => (a4 u).2) (by simpa using hl)
  | three a1 a2 a3 =>
    rw [if_neg (by simp)] at hl; subst hl
    exact round4 h hb ht rfl a1 a2 a3
  | four a0 a1 a2 a3 a4 a5 =>
    rw [if_neg (by simp)] at hl; subst hl
    refine (congrArg (fun f => sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 4 wt _ _ f ⦄) ?_).mpr
      (round5 h hb ht rfl a0 a1 a2 a3 a4 a5)
    unfold after4; cases fit G.point H0.l.task.parties H0.l.task.f (H.landingAt X x common).lst <;> rfl
  | five a0 _ a2 a3 a4 a5 =>
    rw [if_neg (by simp)] at hl; subst hl
    refine (congrArg (fun f => sign.Signing.round (X := X.ext) s b y ⦃ Goes X role pub H0 keep p ts mu 5 wt _ _ f ⦄) ?_).mpr
      (round6 h hb ht rfl a0 a2 a3 a4 a5)
    unfold after5
    cases fit G.point H0.l.task.parties H0.l.task.f (H.landingAt X x common).lst with
    | none => rfl
    | some a => simp only [Option.elim]; split <;> rfl
/-- A round on a reply that the channel refused. -/
theorem round_refused (h : Belongs role H0 s) (hb : Loaded role b H0 keep p) {a c}
    (ht : channel.Channel.take (X := X.ext) s.ch y = ok (.Err a, c)) :
    sign.Signing.round (X := X.ext) s b y = ok (.Err a, { s with ch := c }) := by
  unfold sign.Signing.round
  simp only [belongs_eq h hb, req_true, try_ok, try_err, try_back, bind_tc_ok, ht, uncurry_apply_pair]
end Refine.Helped.Sign
