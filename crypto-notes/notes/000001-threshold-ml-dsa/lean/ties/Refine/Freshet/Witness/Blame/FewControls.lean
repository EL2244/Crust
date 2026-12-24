import Refine.Freshet.Witness.Blame.Few
import Refine.Freshet.Witness.Blame.FewComplaint
/-! # Two controls (a dealer that is not left out, and a digest that does not bind), and a true parcel -/
noncomputable section
namespace Refine.Freshet.Prepare.Counts
open Common Rust Spec Classical Honest Blame Unnamed
open Refine.RangeKeys.Spec (Vals numbers cut zeros)
open Refine.Nilas (byteList)
open Fips204.Keccak (cshake256)
open Sharing Greet
variable {O : Oracles} {g : Group} {R : Run} {out : Deal}

/-- A party that holds no points of a listed dealer sends nothing in round 6. -/
theorem lacks {x : Dealt} {req replies s i} (hi : i ∈ numbers (req.drop 32)) (none : x.held.low[i - 1]! = []) : ¬ Sends O g x req replies s := by
  rintro ⟨e, a, tags, reply, columns, h, -⟩
  unfold Prepare.Checked.echo Dealt.check at h
  dsimp only at h
  cases hon : x.session.on g with
  | error z => simp [hon, bind, Except.bind] at h
  | ok z =>
    simp only [hon, bind, Except.bind] at h
    split at h
    · cases h
    · rw [if_pos (Or.inr (Or.inr ⟨i, hi, none⟩))] at h; cases h

theorem stalled : Stalled := by
  obtain ⟨ρ, ex⟩ : ∃ ρ : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome := ⟨_, expands⟩
  let g : Group := ⟨⟨7⟩, ⟨[], distinct 7, []⟩, ρ, 0⟩
  have hs : Lawful (Honest.oracles cshake256) g := standard ex
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all (g := g) (by decide : 4 ≤ 7 ∧ 7 ≤ 128) (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg (distinct_facts (by decide)).1).toDeals, rfl, S, fun _ _ _ => rfl⟩
  generalize hR : runOf (Honest.oracles cshake256) g u = R at h
  have eO : R.O = Honest.oracles cshake256 := hR ▸ rfl
  obtain ⟨out, F⟩ := forged h
  obtain ⟨face, names, fr⟩ := heard_facts h F
  have P : (R.g.s.parties.filter fun i => decide ((heard R out).fronts[i - 1]! ≠ [])) = five ++ [6] := filter_eq h.rises.2 fun i hi => by
    rw [decide_eq_true_iff, fr i hi]
    split
    · subst_vars; exact iff_of_false (· rfl) (by decide)
    · have m : i ∈ R.S := by rw [h.all, ← h.parties]; exact hi
      refine iff_of_true (front_ne (front_facts h.toDeals h.invites (values h.toFair) m)) ?_
      rw [h.parties] at hi; fin_cases hi <;> simp_all
  obtain ⟨k, e, dk⟩ : ∃ k, (heard R out).count R.O R.g R.salt = .ok (k, R.salt ++ byteList (five ++ [6])) ∧ k.dealers = five ++ [6] := by
    unfold Checking.count
    dsimp only
    rw [P, if_neg (by rw [h.n]; decide)]
    exact ⟨_, rfl, rfl⟩
  have none : ∀ l ∈ five, (holds R out l).held.low[6 - 1]! = [] := fun l hl => by
    rw [(holds_parts l).2]; exact (on_at (R.low · l) [] (h.mem (l := 6) (by omega) (by omega)).2).trans (if_neg (by decide))
  have six : 6 ∈ numbers ((R.salt ++ byteList (five ++ [6])).drop 32) := by
    rw [List.drop_left' h.salt]; decide
  have no : ∀ l ∈ five, ∀ replies s, ¬ Sends R.O R.g (holds R out l) (R.salt ++ byteList (five ++ [6])) replies s :=
    fun l hl _ _ => lacks six (none l hl)
  refine ⟨R.O, R.g, R.drawn, R.deal, holds R out, R.low, _, k, eO ▸ Honest.hashed fun _ _ => rfl, h.n, h.std.lengths, dk,
    fun l hl => ⟨rfl, none l hl, ?_, no l hl⟩⟩
  · obtain ⟨-, p, -, n⟩ := h.honest hl
    refine .counts R.salt (.starts (face l hl) fun m => n (List.mem_singleton.1 ((names l p).1 m))) h.salt e ⟨rfl, fun i hi => ⟨?_, fun ne => ?_⟩⟩
    · rw [(holds_parts l).1]; exact onCurve_iff.2 ((values h.toFair).curve i)
    · rw [dk] at hi
      rcases List.mem_append.1 hi with hi | hi
      · rw [(holds_parts l).2]; exact on_mem h.rises.1 (R.low · l) [] hi
      · rw [List.mem_singleton.1 hi] at ne; exact absurd (none l hl) ne

/-- Bytes 255 are no values mod q. -/
theorem junk_fails {O g sh sid i l header pc seed rest} (ns : ¬ Group.Streams g i l) (e : pc.drop 1568 = 255 :: 255 :: 255 :: rest) :
    ¬ (receive O g sh sid i l header pc seed).toBool := by
  have bad : readVals (pc.drop 1568) (sh.low g + sh.high g) = .error .Malformed := by
    rw [readVals, Refine.RangeKeys.Spec.unpack, if_neg]
    · rfl
    · rintro ⟨-, c, -⟩
      have := c 0 (by unfold Shape.low; omega)
      rw [e, Refine.Nilas.field, number] at this
      simp only [List.map_cons, Nat.ofDigits_cons] at this
      have v : (255 : Fin 256).val = 255 := rfl
      rw [v] at this
      have hq : q = 8380417 := rfl
      omega
  unfold receive
  cases readVals (header.drop g.scoresAt) g.scores with
  | error z => simp [bind, Except.bind, Except.toBool]
  | ok z => simp [bind, Except.bind, Except.toBool, ns, bad, Functor.map, Except.map]

theorem framed_of (h : Seven R) (sh : R.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩) (eG : R.O.g = echoing (64 + R.sh.parcelLen R.g 1 6)) : Framed := by
  obtain ⟨out, F⟩ := forged h
  have one : 1 ∈ five := by decide
  obtain ⟨m1, p1⟩ := h.mem (l := 1) (by omega) (by omega)
  obtain ⟨m6, p6⟩ := h.mem (l := 6) (by omega) (by omega)
  have r6 : 6 ∈ R.rest 1 := List.mem_filter.2 ⟨m6, by decide⟩
  have f := facing_holds h F one
  have I := inv h.ok h.std.lengths f
  have csh : (kept R out).shape = R.sh := I.seat.shape
  have joined : (kept R out).Joined 6 := by rw [Checking.Joined, kept_keys, all_mem h.toFair _ m6]; exact keys_ne h.toFair 6
  have fr : (kept R out).fronts[1 - 1]! = (R.deal 1).front := kept_fronts h F 1 p1
  let σ := (R.seeds 6)[1 - 1]!
  have dg : keyDig R.O (R.O.kemKey σ) = (R.drawn 1).keys.digests[6 - 1]! :=
    ((on_at (fun l => keyDig R.O (R.ek l 1)) _ p6).trans (if_pos r6)).symm
  have dec : R.O.decaps σ (R.drawn 1).keys.ciphertexts[6 - 1]! = (R.drawn 1).keys.secrets[6 - 1]! := by
    rw [show (R.drawn 1).keys.ciphertexts[6 - 1]! = _ from (on_at (fun l => (R.capsule 1 l).1) _ p6).trans (if_pos r6),
      show (R.drawn 1).keys.secrets[6 - 1]! = _ from parties_at (R.secret 1) p6]
    exact h.decaps 1 m1 6 r6
  obtain ⟨fl, pl, named, got⟩ := Prepare.passes R.O R.g (R.drawn 1) _ _ 6 σ h.std.lengths I.seat.drew
    ((h.invites.seal 1 m1).trans (if_pos (h.sealed 1 m1))) r6 dec
  generalize hpc : (R.deal 1).parcels[6 - 1]! = pc at pl named got
  replace pl : pc.length = R.sh.parcelLen R.g 1 6 := pl
  have ne : (R.deal 1).front ≠ [] := List.ne_nil_of_length_pos (by rw [fl, Shape.frontLen]; omega)
  obtain ⟨l₁, rest, es⟩ : ∃ lab rest, σ = bytesG R.O lab (R.seed 6 2 ++ rest) 64 :=
    ⟨_, _, (parties_at _ p1).trans (by simp only [List.append_assoc]; rfl)⟩
  have sl : σ.length = 64 := es ▸ bytesG_length ..
  have ns : ¬ R.g.Streams 1 6 := by unfold Group.Streams; rw [h.n]; decide
  let junk : Bytes := .replicate (R.sh.parcelLen R.g 1 6) 255
  have jl : junk.length = R.sh.parcelLen R.g 1 6 := List.length_replicate
  have big : 1568 + 3 ≤ R.sh.parcelLen R.g 1 6 := by
    rw [Shape.parcelLen, if_neg ns, Refine.RangeKeys.Spec.packedLen, Shape.low]; omega
  have jd : junk.drop 1568 = 255 :: 255 :: 255 :: .replicate (R.sh.parcelLen R.g 1 6 - 1571) 255 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le big
    simp only [junk, List.drop_replicate, hm]
    rw [show 1568 + 3 + m - 1568 = m + 1 + 1 + 1 by omega, show 1568 + 3 + m - 1571 = m by omega]; rfl
  have kl : (R.drawn 1).keys.digests[6 - 1]!.length = 64 := by rw [← dg]; exact bytesG_length ..
  have same : parcelDig R.O (R.drawn 1).keys.digests[6 - 1]! junk = parcelDig R.O (R.drawn 1).keys.digests[6 - 1]! pc := by
    unfold parcelDig bytesG Refine.Nilas.first
    rw [eG]
    congr 1
    funext i
    simp only [echoing, List.length_append, jl, pl, Refine.RangeKeys.append_get!, kl, if_pos i.isLt]
  have key := (I.seat.present 6 p6 (by decide : 6 ≠ 1) joined).2
  have conv : (kept R out).Convicts R.O R.g 1 6 σ junk := by
    refine ⟨key.trans dg.symm, ⟨p1, p6, by decide, fr ▸ ne, joined, by rw [jl, csh], ?_⟩, junk_fails ns jd⟩
    rw [fr, show cut (kept R out).keys[6 - 1]! (64 * (1 - 1)) 64 = _ from key, Named, same]
    exact named
  have eb : reply R.g [2, 0, 0, 0, 0, 0, 0] (fun _ => σ) (fun _ => junk) = [2, 0, 0, 0, 0, 0, 0] ++ (σ ++ junk) := by
    rw [reply, h.parties, show List.filter _ _ = [1] from rfl, List.flatMap_singleton]
  have ez : ((kept R out).judge R.O R.g 6 ([2, 0, 0, 0, 0, 0, 0] ++ (σ ++ junk))).named = [1] := by
    unfold Checking.judge
    dsimp only
    rw [show List.filter _ R.g.s.parties = [1] by rw [h.parties]; rfl, if_pos ⟨p6, joined, by
      simp only [List.length_append, sl, jl, csh, h.n, List.map_singleton, List.sum_singleton]; rfl⟩,
      List.drop_left' (by rw [h.n]; rfl), hear]
    rw [if_neg (fr ▸ ne), List.take_left' sl, cut, List.drop_left' sl, List.take_of_length_le (by rw [jl, csh]), if_pos conv, hear, kept_named]
    rfl
  refine ⟨R.O, R.g, R.drawn 1, R.deal 1, kept R out, holds R out 1, fun _ => σ, fun _ => junk, h.n, h.std.lengths, rfl, f, kept_named,
    dg, dec, fun c => ?_, ?_, ?_⟩
  · have bad := junk_fails (O := R.O) (sh := (R.drawn 1).joined.session.shape) (sid := (R.drawn 1).joined.session.sid)
      (header := (R.deal 1).front.take R.g.headerLen) (seed := σ) ns jd
    rw [show junk = pc from c.trans hpc] at bad
    exact bad (by have := congrArg Except.toBool got; exact this)
  · show Named R.O (R.deal 1).front 6 (R.drawn 1).keys.digests[6 - 1]! junk
    rw [Named, same]; exact named
  rw [eb]
  have out_of : ∀ d, ¬ Reached R.O R.g (R.drawn 1) (R.deal 1) d
      (.checking ((kept R out).judge R.O R.g 6 ([2, 0, 0, 0, 0, 0, 0] ++ (σ ++ junk))) (holds R out 1)) := fun d r =>
    (stays R.O R.g h.ok h.std.lengths _ _ _).1 _ r (by show 1 ∈ _; rw [Stage.names, ez]; decide)
  exact ⟨fun a => out_of R.low (.hears _ _ (.starts f (by rw [kept_named]; nofun)) a), ez, .hears _ _ f, out_of⟩

theorem framed : Framed := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome := ⟨_, expands⟩
  let g : Group := ⟨⟨7⟩, ⟨[], distinct 7, []⟩, (ρ, 0)⟩
  let sh : Shape := ⟨[1], 0, 1, 1, 48, 15, 0⟩
  let R : Run := ⟨Honest.oracles (echoing (64 + sh.parcelLen g 1 6)), g, [1, 2, 3, 4, 5, 6, 7], sh, fun _ => [], fun _ _ => .replicate 64 9,
    zeros 32, Honest.signs g.m, 0, 3⟩
  have signed : R.Signed R.joinBody := fun i hi =>
    ⟨mark_length .., by fin_cases hi <;> decide, by
      rw [show R.g.m.keys.length = _ from (distinct_facts (n := 7) (by omega)).1]; fin_cases hi <;> decide, verify_iff.2 rfl⟩
  refine framed_of (R := R) ⟨⟨⟨⟨standard hρ, (by decide : 4 ≤ 7 ∧ 7 ≤ 128), ?_, (by decide : Setting.t ⟨7⟩ ≤ 7), shapes_fit.1, Nat.zero_le _,
    (by decide : Setting.f ⟨7⟩ < 3 ∧ 3 ≤ 7), List.length_replicate⟩, fun _ _ => rfl, signed⟩, fun _ _ => rfl, fun i _ j hj => ?_⟩, rfl, rfl,
    fun _ _ _ => rfl⟩ rfl rfl
  · show Setting.Rising ⟨7⟩ [1, 2, 3, 4, 5, 6, 7]
    unfold Setting.Rising Refine.Nilas.Rising; decide
  · rw [Run.secret, if_pos hj]
    exact filled_twice (by norm_num) _

theorem getsLive : GetsLive := by
  obtain ⟨ρ, ex⟩ : ∃ ρ : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome := ⟨_, expands⟩
  let g : Group := ⟨⟨7⟩, ⟨[], distinct 7, []⟩, ρ, 0⟩
  have hs : Lawful (Honest.oracles cshake256) g := standard ex
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all (g := g) (by decide : 4 ≤ 7 ∧ 7 ≤ 128) (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg (distinct_facts (by decide)).1).toDeals, rfl, S, fun _ _ _ => rfl⟩
  generalize hR : runOf (Honest.oracles cshake256) g u = R at h
  have eO : R.O = Honest.oracles cshake256 := hR ▸ rfl
  obtain ⟨out, F⟩ := forged h
  obtain ⟨m1, p1⟩ := h.mem (l := 1) (by omega) (by omega)
  obtain ⟨m2, p2⟩ := h.mem (l := 2) (by omega) (by omega)
  have r1 : 1 ∈ R.rest 2 := List.mem_filter.2 ⟨m1, by decide⟩
  have dec : R.O.decaps (R.seeds 1)[2 - 1]! (R.drawn 2).keys.ciphertexts[1 - 1]! = (R.drawn 2).keys.secrets[1 - 1]! := by
    rw [show (R.drawn 2).keys.ciphertexts[1 - 1]! = _ from (on_at (fun l => (R.capsule 2 l).1) _ p1).trans (if_pos r1),
      show (R.drawn 2).keys.secrets[1 - 1]! = _ from parties_at (R.secret 2) p1]
    exact h.decaps 2 m2 1 r1
  refine ⟨R.O, R.g, kept R out, R.drawn 1, R.deal 1, R.taken [1] 1, R.drawn 2, R.deal 2, R.taken [2] 2, eO ▸ Honest.hashed fun _ _ => rfl, h.n,
    h.std.lengths, facing_kept h (by decide), facing_kept h (by decide), (by decide : 2 ≠ 1), ?_, ?_, dec⟩
  · show (kept R out).fronts[2 - 1]! ≠ []
    rw [kept_fronts h F 2 p2]
    exact front_ne (front_facts h.toDeals h.invites (values h.toFair) m2)
  · exact (on_at (fun _ => 0) 1 p2).trans (if_neg (by decide))

end Refine.Freshet.Prepare.Counts
