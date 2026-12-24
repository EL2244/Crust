import Refine.Freshet.Witness.Blame.Forged
/-! # A dealing whose values at one slot are false, and which passes at each party -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (get_inj lagrange_length range_map_get cut_get cut_length pack_length list_ext!)
open Refine.RangeKeys.Bridge (blend_get blend_length flatMap_cut)
open Refine.RangeKeys.Spec (Vals cut lagrange pack subVals inner)
open Check (set_get)
open Sharing Greet

section
variable {O : Oracles} {g : Group} {y : Drawn} {out : Deal}
/-- A sealed dealing with rows of the right sizes passes at a party, if the points of this party are its stream where it reads one. -/
theorem receive_front (hs : g.s.Ok) (ok : y.dealing.Ok g y.joined.session.shape) (F : Blame.Front O g y out) {l : ℕ} (hl : l ∈ g.s.parties)
    (ne : l ≠ me y) (ct : y.keys.ciphertexts[l - 1]!.length = 1568) {seed : Bytes}
    (dec : O.decaps seed y.keys.ciphertexts[l - 1]! = y.keys.secrets[l - 1]!) : let s := y.joined.session; let k := y.keys.secrets[l - 1]!
    (g.Streams s.me l → y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l = stream O s.sid s.me l k (s.shape.low g + s.shape.high g)) →
    out.parcels[l - 1]!.length = s.shape.parcelLen g s.me l ∧ Named O out.front l y.keys.digests[l - 1]! out.parcels[l - 1]! ∧
      receive O g s.shape s.sid s.me l (out.front.take g.headerLen) out.parcels[l - 1]! seed =
        .ok ⟨y.dealing.lowAt g s.me l, y.dealing.highAt g s.me l, link O s.sid s.me l k, sieve O s.sid s.me l k⟩ := by
  intro s k st
  have nil : y.keys.ciphertexts[l - 1]! ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨a, b⟩ := points_length ok s.me l
  have vl : (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l).length = s.shape.low g + s.shape.high g := by
    rw [List.length_append, a, b]
  have sl : (subVals (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l)
      (stream O s.sid s.me l k (s.shape.low g + s.shape.high g))).length = s.shape.low g + s.shape.high g := by
    rw [subVals, List.length_zipWith, vl, stream_length, min_self]
  have pc : y.parcel O g l = y.keys.ciphertexts[l - 1]! ++ if g.Streams s.me l then [] else
      pack (subVals (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l)
        (stream O s.sid s.me l k (s.shape.low g + s.shape.high g))) := by
    rw [Drawn.parcel, if_neg (not_or.2 ⟨nil, ne⟩), vl]
    split
    · exact (List.append_nil _).symm
    · rfl
  obtain ⟨e1, e2⟩ := F.parcel l hl
  obtain ⟨top, tl, ht⟩ := F.top
  have rng := mem_parties.1 hl
  obtain ⟨l1, l2⟩ := lowBase_facts hs s.me
  obtain ⟨h1, h2⟩ := highBase_facts hs s.me
  refine ⟨?_, e1 ▸ e2 (by rw [pc]; exact fun c => nil (List.append_eq_nil_iff.1 c).1), ?_⟩
  · rw [e1, pc, List.length_append, ct, Shape.parcelLen]
    split
    · rfl
    · rw [pack_length, sl]
  have rt : cut (out.front.take g.headerLen) (g.rootsAt + 48 * (l - 1)) 48 =
      root O (leaves O g s.shape (sieve O s.sid s.me l k) (y.dealing.highAt g s.me l)) := by
    have := F.root l hl
    rw [Drawn.rootFor, if_neg fun c => nil c.1] at this
    rw [← this, cut, cut, List.drop_take, List.take_take, min_eq_left (by unfold Group.headerLen Group.scoresAt; omega)]
  rw [F.header, ht] at rt ⊢
  generalize hw : testWeights O g s.shape s.sid s.me top = w
  have c1 := (flatMap_cut y.dealing.low (maskedScores · 128 16 w.1) fun _ => maskedScores_length ..).1
  have c2 := (flatMap_cut y.dealing.high (maskedScores · g.s.width 10 w.2) fun _ => maskedScores_length ..).1
  rw [ok.1.1] at c1
  refine receive_ok (v := y.dealing.low.flatMap (maskedScores · 128 16 w.1) ++ y.dealing.high.flatMap (maskedScores · g.s.width 10 w.2)) (w := w)
    (by rw [Dealing.close, List.drop_left' tl, hw, readVals_pack (by rw [List.length_append, c1, c2, ok.2.1.1, Group.scores])])
    (by rw [e1, pc, List.take_left' ct, dec]) ?_ a (by rw [Dealing.close, List.take_left' tl, hw]) ⟨?_, ?_⟩ rt
  · rw [e1, pc, List.drop_left' ct]
    split
    · exact congrArg _ (st ‹_›).symm
    · rw [readVals_pack sl]; exact congrArg _ (add_sub_vals (by rw [vl, stream_length]))
  · rw [List.take_left' c1, claimed_eq (len := s.shape.low g - 16) (ok.1.1.trans l2.symm) (by omega)
      fun j hj => by rw [row_at ok.1 (l2 ▸ hj), Shape.low]; omega]
    rfl
  · rw [List.drop_left' c1, claimed_eq (len := s.shape.high g - 10) (ok.2.1.1.trans h2.symm) (by omega)
      fun j hj => by rw [row_at ok.2.1 (h2 ▸ hj), Shape.high]; omega]
    rfl
end

/-- The first weight of Lagrange is zero at the other points, and is not zero off the points. -/
theorem first_zero {P : Vals} {j : ℕ} (h0 : 0 < j) (hj : j < P.length) : (lagrange P P[j]!)[0]! = 0 := by
  rw [lagrange, range_map_get _ (by omega), Finset.prod_eq_zero (i := j) (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hj⟩) (sub_self _),
    zero_mul]
theorem first_ne {P : Vals} {x : Fq} (nd : (P ++ [x]).Nodup) (h0 : 0 < P.length) : (lagrange P x)[0]! ≠ 0 := by
  obtain ⟨n1, -, n3⟩ := List.nodup_append.1 nd
  have mem : ∀ k < P.length, P[k]! ∈ P := fun k hk => by rw [getElem!_pos P k hk]; exact List.getElem_mem hk
  rw [lagrange, range_map_get _ h0]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun e => ?_)
    (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 fun e => ?_))
  · exact n3 _ (mem k (Finset.mem_range.1 (Finset.mem_erase.1 hk).2)) x List.mem_cons_self e.symm
  · exact (Finset.mem_erase.1 hk).1 (get_inj n1 h0 (Finset.mem_range.1 (Finset.mem_erase.1 hk).2) e).symm
/-- Under weights that are all 1, a shift of all values moves the score by the shift times their number. -/
theorem score_shift {v w : Vals} {width m : ℕ} (w0 : 0 < width) (hv : v.length = width * m) (hw : ∀ k < width + m, w[k]! = 1) (t : Fq) :
    score (v.map (· + t)) width w = score v width w + t * (width * m : ℕ) := by
  have n : (width * m + width - 1) / width = m := by
    rw [show width * m + width - 1 = width - 1 + width * m by omega, Nat.add_mul_div_left _ _ w0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have step : ∀ a ∈ Finset.range m, w[width + a]! * inner (cut (v.map (· + t)) (width * a) width) w =
      w[width + a]! * inner (cut v (width * a) width) w + t * width := fun a ha => by
    have ha := Finset.mem_range.1 ha
    have room : width * a + width ≤ width * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
    rw [hw _ (by omega), one_mul, one_mul, Refine.RangeKeys.Spec.inner, Refine.RangeKeys.Spec.inner, cut_length, cut_length, List.length_map, hv,
      min_eq_left (by omega), ← Finset.card_range width, ← nsmul_eq_mul', ← Finset.sum_const, Finset.card_range, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [cut_get _ _ _ _ hk, cut_get _ _ _ _ hk, Refine.RangeKeys.Honest.map_at _ (by omega), hw k (by omega), mul_one, mul_one]
  rw [score, score, List.length_map, hv, n, Finset.sum_congr rfl step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

variable {R : Run} {out : Deal}

/-- The draw of dealer 7, with 1 added to each value at the first slot. -/
def tilted (R : Run) : Drawn := let d := R.dealing 7
  { R.drawn 7 with dealing := { d with high := d.high.set 0 (d.high[0]!.map (· + 1)) } }
/-- What this adds to the high points of l. -/
def tilt (R : Run) (l : ℕ) : Fq := (lagrange (R.g.highBase 7) l)[0]!
theorem tilt_facts (h : Seven R) : tilt R 1 = 0 ∧ tilt R 2 = 0 ∧ tilt R 3 ≠ 0 := by
  have len : (R.g.highBase 7).length = 5 := by rw [(highBase_facts h.ok 7).2, h.n]; rfl
  have fo : R.g.followers 7 = [1, 2] := by rw [Group.followers, h.n]; rfl
  have a : (R.g.highBase 7)[3]! = ((1 : ℕ) : Fq) := by rw [Group.highBase, fo, h.n]; rfl
  have b : (R.g.highBase 7)[4]! = ((2 : ℕ) : Fq) := by rw [Group.highBase, fo, h.n]; rfl
  refine ⟨by rw [tilt, ← a]; exact first_zero (by omega) (by omega), by rw [tilt, ← b]; exact first_zero (by omega) (by omega),
    first_ne ?_ (by omega)⟩
  rw [Group.highBase, fo, List.append_assoc]
  exact slots_nodup h.ok (S := [1, 2, 3]) (by decide) (by decide)
structure Tilted (R : Run) (out : Deal) : Prop where
  (length : out.front.length = R.sh.frontLen R.g) (back : out.back = (R.dealing 7).back ∧ cut out.front 64 64 = backDig R.O out.back)
  (sealed : Sealed R.O R.g R.sid 7 (R.life 7) out.front) (digests : out.front.drop (R.g.headerLen + 7219) = (R.dealing 7).digests)
  passes : ∀ l ∈ [1, 2, 3], out.parcels[l - 1]!.length = R.sh.parcelLen R.g 7 l ∧
    Named R.O out.front l (keyDig R.O (R.ek l 7)) out.parcels[l - 1]! ∧
    receive R.O R.g R.sh R.sid 7 l (out.front.take R.g.headerLen) out.parcels[l - 1]! (R.seeds l)[7 - 1]! =
      .ok ⟨R.low 7 l, (R.high 7 l).map (· + tilt R l), link R.O R.sid 7 l (R.secret 7 l), sieve R.O R.sid 7 l (R.secret 7 l)⟩
theorem tilts (h : Seven R) : ∃ out, Tilted R out := by
  have hs := h.ok
  obtain ⟨m7, p7⟩ := h.mem (l := 7) (by omega) (by omega)
  have ok : (R.dealing 7).Ok R.g R.sh := (lots_of (drew h.toFair h.invites m7)).ok
  have row : (R.dealing 7).high[0]!.length = R.sh.high R.g := row_at ok.2.1 (Nat.succ_pos _)
  have ok' : (tilted R).dealing.Ok R.g R.sh := ⟨ok.1, ⟨by rw [← ok.2.1.1]; exact List.length_set .., fun r hr =>
    (List.mem_or_eq_of_mem_set hr).elim (ok.2.1.2 r) fun e => by rw [e, List.length_map, row]⟩, ok.2.2⟩
  have high (l : ℕ) : (tilted R).dealing.highAt R.g 7 l = (R.high 7 l).map (· + tilt R l) := by
    have len : (lagrange (R.g.highBase 7) l).length = R.g.s.degree + 1 := by rw [lagrange_length, (highBase_facts hs 7).2]
    have at' (j : ℕ) : (tilted R).dealing.high[j]! = if j = 0 then (R.dealing 7).high[0]!.map (· + 1) else (R.dealing 7).high[j]! :=
      set_get _ _ _ (by rw [ok.2.1.1]; omega)
    refine list_ext! (by rw [(points_length ok' 7 l).2, List.length_map]; exact (points_length ok 7 l).2.symm) fun k hk => ?_
    rw [(points_length ok' 7 l).2] at hk
    rw [Refine.RangeKeys.Honest.map_at _ (by rw [Run.high, (points_length ok 7 l).2]; exact hk), Run.high, Dealing.highAt, Dealing.highAt,
      blend_get _ _ _ (by rw [row_at ok'.2.1 (Nat.succ_pos _)]; exact hk), blend_get _ _ _ (row ▸ hk), len, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [at', if_true, Nat.succ_ne_zero, if_false, Nat.zero_add, Refine.RangeKeys.Honest.map_at (· + 1) (row ▸ hk)]
    rw [tilt]
    ring
  have once : oneTime R.O (tilted R).joined.once = .ok (R.once 7) := (once_eq 7).trans (if_pos (h.once 7 m7))
  obtain ⟨x, out, e⟩ : ∃ x out, (tilted R).«seal» R.O R.g = .ok (x, out) := by
    unfold Drawn.«seal»
    dsimp only
    rw [show (tilted R).joined.session.on R.g = .ok () from if_pos rfl, once]
    choose σ hσ using fun m r => Option.isSome_iff_exists.1 (h.signs (R.once 7).2 m r)
    simp only [bind, Except.bind, hσ]
    exact ⟨_, _, rfl⟩
  have F := (front_of h.std.lengths ok' e).2
  refine ⟨out, F.length, F.back, F.sealed h.std _ once, F.digests, fun l hl => ?_⟩
  have rng : 1 ≤ l ∧ l ≤ 3 := by fin_cases hl <;> decide
  obtain ⟨m, p⟩ := h.mem (l := l) (by omega) (by omega)
  have r : l ∈ R.rest 7 := Run.mem_rest.2 ⟨m, by omega⟩
  have ct : (tilted R).keys.ciphertexts[l - 1]! = (R.capsule 7 l).1 := (on_at (fun l => (R.capsule 7 l).1) _ p).trans (if_pos r)
  have sc : (tilted R).keys.secrets[l - 1]! = R.secret 7 l := secrets_at 7 p
  have dg : (tilted R).keys.digests[l - 1]! = keyDig R.O (R.ek l 7) := (on_at (fun l => keyDig R.O (R.ek l 7)) _ p).trans (if_pos r)
  have len : (R.capsule 7 l).1.length = 1568 := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.std.kem (R.seeds l)[7 - 1]! (R.coin 7 l)).2
    rw [Run.capsule, Run.ek, hy]; exact (h.std.lengths.encaps _ _ y hy).1
  have := receive_front hs ok' F p (by show l ≠ 7; omega) (ct ▸ len) (seed := (R.seeds l)[7 - 1]!)
    (by rw [ct, sc]; exact h.decaps 7 m7 l r) fun st => by
      have z : tilt R l = 0 := by
        obtain ⟨a, b, -⟩ := tilt_facts h
        have : ¬ R.g.Streams 7 3 := by rw [Group.Streams, h.n]; decide
        fin_cases hl
        exacts [a, b, absurd st this]
      show _ ++ (tilted R).dealing.highAt R.g 7 l = _
      simp only [high, z, add_zero, List.map_id']
      exact (shared_run hs 7).streamed hs p7 p st
  rw [dg, sc] at this
  exact high l ▸ this

end Refine.Freshet.Prepare.Caught
