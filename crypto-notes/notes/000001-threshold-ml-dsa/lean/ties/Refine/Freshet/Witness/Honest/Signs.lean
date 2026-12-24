import Refine.Freshet.Witness.Honest.StandIns
import Refine.Freshet.Witness.Honest.Signs.Steer
import Refine.Freshet.Witness.Honest.Signs.Kernel
import Refine.RangeKeys.Proof.Honest.Blocks
import Refine.RangeKeys.Proof.Honest.Published
/-! # A prepared view signs under a published key -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys.Spec (cut zeros shuffled)
open Refine.RangeKeys.Honest (Published giving layered spread drawn_layered)
open Refine.Nilas (label first used drawnVec FullBall)
open Refine.Nilas.Signs (take_real bitPack_zero)
open Fips204.Keccak (cshake256)

namespace Signing
theorem drawn_more {w₁ w₂ : Fin 6 → ℤ} (h₁ : w₁ 0 = 1 ∧ 0 < used w₁) (h₂ : w₂ 0 = 1 ∧ 0 < used w₂) {x : Pair}
    (hx : Common.size x.1 ≤ 4 ∧ Common.size x.2 ≤ 4) : let s := first (giving (used w₁) (used w₂) x) (4096 * used w₁ * 5 + 4096 * used w₂ * 6 + 48)
    (drawnVec 5 w₁ s 0, drawnVec 6 w₂ s (4096 * used w₁ * 5)) = x := by
  have sm : ∀ {n : ℕ} {v : Fin n → ℤ}, Common.size v ≤ 4 → ∀ i, (spread v i).natAbs ≤ 4 := fun h i => by
    unfold spread; split
    exacts [size_le_iff.1 h _, by decide]
  refine Prod.ext ((drawn_layered h₁.1 h₁.2 (sm hx.1) (fun p hp => ?_) (by omega)).trans (funext fun i => dif_pos i.isLt))
    ((drawn_layered h₂.1 h₂.2 (sm hx.2) (fun p _ => ?_) (by omega)).trans (funext fun i => dif_pos i.isLt))
  · rw [Nat.zero_add, giving, if_pos hp]
  · rw [giving, if_neg (by omega), Nat.add_sub_cancel_left]
/-- The commitment hash on a salt of zeros and the message of the first view, where w₁ is 0. -/
def plainCt (pk : Bytes) : Bytes := open Fips204 in
  real.h (real.h (real.h pk 64 ++ ([0, 0] ++ (.replicate 48 0 ++ (.replicate 8 0 ++ [1, 1])))) 64 ++ .replicate 768 0) 48
variable (P : Published) (d : ℕ)
open Fips204 Fips204.Witness Fips204.Twin in
theorem full_ball : FullBall (plainCt (PK.of P.a (image P.a.2 P.s)).encode) := by
  have h := fills_check
  rw [now_eq] at h
  obtain ⟨_, pk, sk, e, -, h⟩ := key_spec Derived.stock65 h
  obtain ⟨sk', e'⟩ := P.key
  rw [← (Prod.mk.inj (Option.some.inj ((keyGenInternal_keeps _ _ _ le_least _ e).symm.trans e'))).1]
  rw [fills, Twin.hash_eq, Twin.hash_eq, Twin.hash_eq] at h
  obtain ⟨c, C, hc, -⟩ := ball_spec h
  exact Option.isSome_iff_exists.2 ⟨c, sampleInBall_keeps _ bnd ⟨256, 408, 280, 8⟩ (by unfold Bound.Le; decide) _ hc ▸
    Refine.Nilas.ball_congr _ _ rfl _⟩

/-- Dealer d draws the published key in its key lots and the nonce back in its nonce lots. All other lots are 0. -/
def drawing (x : Bytes) : ℕ → Fin 256 :=
  if numberAt x 65 2 < 16 then giving (used ![1, 7, 0, 0, 0, 0]) (used ![1, 3, 0, 0, 0, 0]) (if x[64]!.val = d then P.s else 0)
  else giving (used ![1, 7, 49, 346, 519, 0]) (used ![1, 7, 49, 160, 0, 0]) (if x[64]!.val = d then back else 0)
def chosen (l x : Bytes) : ℕ → Fin 256 :=
  if l = label "freshet/rho" then ((List.ofFn P.a.1)[·]!) else if l = label "freshet/draw" then drawing P d x
  else if l = label "freshet/spins" ∨ l = label "freshet/salt" then fun _ => 0 else cshake256 l x
theorem chosen_off : ∀ l ∉ ["freshet/rho", "freshet/draw", "freshet/spins", "freshet/salt"].map label,
    chosen P d l = cshake256 l := fun l h => funext fun x => by
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [chosen, if_neg h.1, if_neg h.2.1, if_neg (not_or.2 h.2.2)]
theorem chosen_zero {l : String} (h : l = "freshet/spins" ∨ l = "freshet/salt") (x : Bytes) :
    (oracles (chosen P d)).g (label l) x = fun _ => 0 := by
  show chosen P d (label l) x = _
  rcases h with rfl | rfl <;> rw [chosen, if_neg (by decide), if_neg (by decide), if_pos (by decide)]

variable {P d} {g : Group} {u : Inputs}
theorem lot_eq (n : g.s = ⟨4⟩) (sh : shapeOf u.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩) {i a : ℕ} (hi : i < 256) (ha : a < 256) :
    ((runOf (oracles (chosen P d)) g u).lot i a).x = if i = d then (if a < 16 then P.s else back) else 0 := by
  set R := runOf (oracles (chosen P d)) g u
  have st : ∀ σ, (oracles (chosen P d)).g (label "freshet/draw") (R.sid ++ lotName i a ++ σ) =
      if a < 16 then giving (used ![1, 7, 0, 0, 0, 0]) (used ![1, 3, 0, 0, 0, 0]) (if i = d then P.s else 0)
      else giving (used ![1, 7, 49, 346, 519, 0]) (used ![1, 7, 49, 160, 0, 0]) (if i = d then back else 0) := fun σ => by
    have l64 : R.sid.length = 64 := List.length_ofFn
    have e1 : (R.sid ++ lotName i a ++ σ)[64]!.val = i := by
      rw [lotName, List.append_assoc, List.append_assoc, Refine.RangeKeys.append_get!, l64, if_neg (by omega)]
      simp [le, Nat.mod_eq_of_lt hi]
    have e2 : numberAt (R.sid ++ lotName i a ++ σ) 65 2 = a := by
      rw [lotName, ← List.append_assoc, numberAt, Refine.RangeKeys.Bridge.cut_append _ _ _ (by rw [List.length_append, l64, le_length])
        (be_length ..), be, List.reverse_reverse, number_le, Nat.mod_eq_of_lt (by omega)]
    show chosen P d (label "freshet/draw") (R.sid ++ lotName i a ++ σ) = _
    rw [chosen, if_neg (by decide), if_pos rfl, drawing, e1, e2]
  have kl : R.sh.keyLots = 16 := by rw [show R.sh = _ from sh]; rfl
  have last : ((R.g.s.last : ℕ) : ℤ) = 160 := by rw [show R.g.s = _ from n]; rfl
  rw [Run.lot, form, kl, last, show R.O = oracles (chosen P d) from rfl]
  split
  · next c =>
    simp only [draw, bytesG, st, if_pos c]
    exact drawn_more (by decide) (by decide) (by split; exacts [P.short, zero_short])
  · next c =>
    simp only [draw, bytesG, st, if_neg c]
    exact drawn_more (by decide) (by decide) (by split; exacts [back_short, zero_short])
theorem sum_one {L : List ℕ} (nd : L.Nodup) (h : d ∈ L) (x : Pair) : (L.map fun i => if i = d then x else 0).sum = x := by
  rw [← List.sum_toFinset _ nd, Finset.sum_ite_eq', if_pos (List.mem_toFinset.2 h)]
/-- The key is the published one, and the first nonce has the lots back and 0, with no rotation. -/
theorem lots_eq (n : g.s = ⟨4⟩) (sh : shapeOf u.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩) (S : u.S = [1, 2, 3, 4])
    (L : (runOf (oracles (chosen P d)) g u).Lays) (hd : d = (runOf (oracles (chosen P d)) g u).order[0]!) :
    (runOf (oracles (chosen P d)) g u).key 0 = P.s ∧ (runOf (oracles (chosen P d)) g u).nonce 0 = [(0, back), (0, 0)] := by
  set R := runOf (oracles (chosen P d)) g u
  have eS : R.S = [1, 2, 3, 4] := S
  have f : R.g.s.f = 1 := by rw [show R.g.s = _ from n]; rfl
  have lots : R.sh.lots R.g = 65 := by rw [Shape.lots, Shape.kept, f, show R.g.s = _ from n, show R.sh = _ from sh]; rfl
  have kl : R.sh.keyLots = 16 := by rw [show R.sh = _ from sh]; rfl
  have small : ∀ i ∈ R.S, i < 256 := by rw [eS]; decide
  obtain ⟨a, b, c, e, o⟩ : ∃ a b c e, R.order = [a, b, c, e] := by
    have := L.order.length_eq
    rw [eS] at this
    match R.order, this with
    | [a, b, c, e], _ => exact ⟨a, b, c, e, rfl⟩
  have nd : [a, b, c, e].Nodup := o ▸ L.order.nodup_iff.2 (by rw [eS]; decide)
  have ab : b ≠ a := fun e => by simp [e] at nd
  obtain rfl : d = a := by rw [hd, o]; rfl
  refine ⟨?_, ?_⟩
  · have md : d ∈ R.S := L.order.subset (o ▸ List.mem_cons_self ..)
    have mem : d ∈ R.makers := List.mem_filter.2 ⟨by rw [show R.g.s = _ from n]; rw [eS] at md; exact md,
      by rw [o, f]; exact decide_eq_true (List.mem_cons_self ..)⟩
    rw [Run.key, List.map_congr_left (g := fun i => if i = d then P.s else 0) fun i hi => by
      have := kl ▸ L.keyLot i 0 L.sizes.2.2.1
      rw [lot_eq n sh (small i (L.makers.2.2.2 hi)) (by omega), if_pos this]]
    exact sum_one (rising_nodup L.makers.2.1) mem P.s
  · have pos : 0 < R.supply := by rw [Run.supply, Shape.nonces, Shape.kept, f, eS, show R.g.s = _ from n, show R.sh = _ from sh]; decide
    have at' : ∀ j ≤ R.g.s.f, (R.lot (R.spot 0 j).1 (R.spot 0 j).2).x = if (R.spot 0 j).1 = d then back else 0 := fun j hj => by
      obtain ⟨a1, a2, a3⟩ := L.spot 0 pos j hj
      rw [lot_eq n sh (small _ a1) (by omega), if_neg (show ¬ (R.spot 0 j).2 < 16 by omega)]
    have sp : ∀ j, spin R.O R.planDigest 0 j = 0 := fun j => by
      rw [spin, show R.O = oracles (chosen P d) from rfl, chosen_zero P d (.inl rfl)]; rfl
    have s0 : (R.spot 0 0).1 = d := by rw [Run.spot, place, o, Nat.zero_mul]; rfl
    have s1 : (R.spot 0 1).1 = b := by rw [Run.spot, place, o, Nat.zero_mul]; rfl
    rw [Run.nonce, f, show List.range (1 + 1) = [0, 1] from rfl, List.map_cons, List.map_cons, List.map_nil, at' 0 (by omega),
      at' 1 (by omega), s0, s1, if_pos rfl, if_neg ab, sp, sp]

theorem calm [Lock] {v : View} (h : (runOf (oracles (chosen P d)) g u).Deals) (real : Real (oracles (chosen P d)) g) (a : g.a = P.a)
    (n : g.s = ⟨4⟩) (sh : shapeOf u.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩) (S : u.S = [1, 2, 3, 4]) (shifts : u.shifts.val = 16)
    (M : bytes v.M.val = zeros 8 ++ [1, 1]) (hd : d = (runOf (oracles (chosen P d)) g u).order[0]!) :
    Calm (oracles (chosen P d)) g u v ∧ (runOf (oracles (chosen P d)) g u).pks = (PK.of P.a (image P.a.2 P.s)).encode := by
  obtain ⟨-, -, V, L, -, -, -, -, T, -, -⟩ := facts h
  obtain ⟨key, nonce⟩ := lots_eq n sh S L hd
  generalize hO : oracles (chosen P d) = O at *
  set R := runOf O g u
  have keys : R.sh.keys = 1 := by rw [show R.sh = _ from sh]; rfl
  have pks : R.pks = (PK.of P.a (image P.a.2 P.s)).encode := by
    rw [Run.pks, keys, List.range_one, List.flatMap_singleton, key, show R.g.a = P.a from a]
  refine ⟨⟨real, fun head c ch hc e => ?_⟩, pks⟩
  obtain ⟨hp, ee, ect, ec⟩ := Quiet.challenge_parts e
  have cm := (claim_parts hc).1
  have cs : c.accept.salt = .replicate 48 0 := by
    unfold readClaim at hc
    split_ifs at hc
    obtain ⟨_, -, hc⟩ := Laying.bind_ok hc
    cases hc
    show first (O.g (label "freshet/salt") _) 48 = _
    rw [← hO, chosen_zero P d (.inr rfl)]; exact List.ofFn_const ..
  have p0 : ch.place = 0 := by
    have : ch.place < R.sh.views := View.place_lt hp
    rw [show R.sh = _ from sh] at this
    exact Nat.lt_one_iff.1 this
  have pos := supply_pos h.toFair L
  have spun : R.ended.spun O g 0 = [(0, back), (0, 0)] := (ended_spun V L pos).trans nonce
  have k0 : R.ended.key O g (0 / R.ended.table.terms.span) = P.s := by
    rw [Nat.zero_div]; exact (ended_key V L L.sizes.2.2.1).trans key
  have y0 : R.ended.nonce O g 0 = back := by
    rw [Ended.nonce, spun]; simp [ShortLived.rotP, rot_zero]
  have small : Common.size (centred (R.ended.rounded O g 0 + (column P.a.2 0 + column P.a.2 1))) ≤ 2000 := by
    have r := ShortLived.dec_sum_enc g.s.bits [image P.a.2 back, image P.a.2 0]
    rw [Ended.rounded, spun, a]
    simp only [List.map_cons, List.map_nil, rot_zero] at r ⊢
    generalize ShortLived.dec _ = W at r ⊢
    rw [image_back, image_zero, List.sum_cons, List.sum_singleton, add_zero, sub_neg_eq_add, n,
      show (⟨4⟩ : Setting).bits = 13 from rfl] at r
    have : (Common.q : ℕ) = 8380417 := rfl
    simp only [List.length_cons, List.length_nil, this] at r; omega
  have entry : ch.entry = ⟨0, 0, 0⟩ := by
    rw [ee, p0, ((if_pos pos).mp (T.reads 0 L.sizes.1)).1, ← steer_zero (A := P.a.2) (O := O) (by rw [← hO]; rfl) small 0 15,
      Ended.rounded, spun, ← nonce, ← a, ← show R.shifts = 15 + 1 from shifts]
    rfl
  have hi : w1Encode 0 = .replicate 768 0 := by
    rw [w1Encode_form, show (fun i => ((0 : Vec 6 (ZMod 16)) i).val) = fun _ => 0 from funext fun _ => ZMod.val_zero, bitPack_zero]
  have kf : R.table.terms.keyFor ch.place = (PK.of P.a (image P.a.2 P.s)).encode := by
    rw [p0, Terms.keyFor, Nat.zero_div, keyAt, cut, show R.table.terms.keys = R.pks from rfl, pks, Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (PK.length_encode _).le]
  have mu := challenge_real real.1 hp e
  rw [kf, cs, cm, M] at mu
  have ct : ch.ct.take 48 = plainCt (PK.of P.a (image P.a.2 P.s)).encode := by
    rw [ect, take, List.take_take, show min 48 64 = 48 from rfl, ← take, take_real real.1 _ (by norm_num), entry, hi, mu]; rfl
  rw [Ended.Quiet, Ended.response, ct, p0, k0, y0, entry, ec, a]
  obtain ⟨b1, b2, b3⟩ := bounds P.short small (O.h (take 48 (O.h (ch.mu ++ w1Encode ch.entry.w1))))
  exact ⟨b1, b2, b3, full_ball P⟩
end Signing
open Signing

theorem signsLive : SignsLive := fun hw _ => by
  obtain ⟨P⟩ := Refine.RangeKeys.Honest.published
  let seed : Refine.RangeKeys.A64 := arr 64#usize 0
  let d := (shuffled [1, 2, 3, 4] (fun j => (coins (oracles cshake256) (bytes seed.val) 4)[j]!.val) 4)[0]!
  obtain ⟨A, hA, eA⟩ := P.expands
  obtain ⟨grp, g, M, ρ, l⟩ := made (G := chosen P d) (n := 4#usize) (ρ := P.a.1) hw ⟨by decide, by decide⟩ (by
    show fix 32 (first (chosen P d (label "freshet/rho") (.replicate 32 7)) 32) = _
    rw [chosen, if_pos rfl, Refine.RangeKeys.Code.first_get _ List.length_ofFn, fix_ofFn]) (Option.isSome_iff_exists.2 ⟨A, hA⟩)
  obtain ⟨x, -, -, -, -, -, -, -, U, n, hs, real⟩ := id M
  have n : g.s = ⟨4⟩ := congrArg Setting.mk n
  have a : g.a = P.a := by
    obtain ⟨B, hB, eB⟩ := real.2
    rw [ρ] at hB
    exact Prod.ext ρ (by rw [eB, eA, Option.some.inj (hB.symm.trans hA)])
  obtain ⟨w, v, sg, hf, hv, S, sh, shifts, em⟩ := fair_all U.group.setting.ok (signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  let u : Inputs := { w with seed := fun _ _ => seed }
  have hf : Fair g u := ⟨hf.ok, hf.rising, hf.quorum, hf.fits, hf.shifts, hf.count⟩
  have S : u.S = [1, 2, 3, 4] := by rw [show u.S = w.S from rfl, S, n]; rfl
  have V := vouches hs hf sg l
  obtain ⟨c, pk⟩ := calm (v := v) V.toDeals real a n sh S shifts em (by
    rw [Run.order, show (runOf (oracles (chosen P d)) g u).S = _ from S]; rfl)
  refine ⟨_, _, grp, g, u, v, Honest.hashed (chosen_off P d), M, hf, hv, S, sh, shifts,
    ran hs hf (A := True) (fun _ _ h a => ⟨a trivial, h (a trivial)⟩) (fun _ => V) fun V =>
      ⟨played U V hv (A := True) (fun _ _ h a => ⟨a trivial, h (a trivial)⟩) fun _ => c, ?_⟩⟩
  obtain ⟨sk, e⟩ := P.key
  exact ⟨sk, e.trans (congrArg (fun k => some (k, sk)) pk.symm)⟩

end Refine.Freshet.Prepare.Honest
