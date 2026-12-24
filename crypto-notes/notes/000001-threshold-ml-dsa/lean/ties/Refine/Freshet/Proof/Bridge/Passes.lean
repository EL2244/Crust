import Refine.Freshet.Proof.Bridge.Drawn
/-! # An honest dealing passes -/
noncomputable section
namespace Refine.Freshet.Prepare.Sharing
open Common Rust Classical Spec Polynomial _root_.Freshet Finset
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length unpack_pack)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok)
open Refine.RangeKeys.Spec (Vals cut zeros inner lagrange points blend seedBytes pack packedLen addVals subVals)
open Refine.RangeKeys.Bridge (flatMap_cut cut_append)
variable {O : Oracles} {g : Group} {s : Session} {secrets : List Bytes} {d : Dealing}

theorem maskedScores_length (row : Vals) (width repeats : ℕ) (w : Vals) : (maskedScores row width repeats w).length = repeats := by
  rw [maskedScores, List.length_map, List.length_range]
theorem maskedScores_get {row : Vals} {len repeats : ℕ} (h : row.length = len + repeats) (width : ℕ) (w : Vals) {r : ℕ}
    (hr : r < repeats) : (maskedScores row width repeats w)[r]! = row[len + r]! +
      ∑ a ∈ range ((len + width - 1) / width), ∑ k ∈ range (min width (len - width * a)),
        (w.drop (weightCount len width * r))[width + a]! * (w.drop (weightCount len width * r))[k]! * row[width * a + k]! := by
  have l : (row.take len).length = len := by rw [List.length_take]; omega
  rw [maskedScores, range_map_get _ hr, h, Nat.add_sub_cancel, score, l]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [Refine.RangeKeys.Spec.inner, cut_length, l, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [cut_get _ _ _ _ (by omega), take_get! _ _ _ (by omega)]
  ring
/-- Scores are linear. -/
theorem maskedScores_blend {rows : List Vals} {u : Vals} {len repeats : ℕ} (hl : rows.length = u.length)
    (h : ∀ j < u.length, rows[j]!.length = len + repeats) (width : ℕ) (w : Vals) :
    maskedScores (blend rows u 0 (len + repeats)) width repeats w = blend (rows.map (maskedScores · width repeats w)) u 0 repeats := by
  refine list_ext! (by rw [maskedScores_length, blend_length]) fun r hr => ?_
  rw [maskedScores_length] at hr
  rw [maskedScores_get (blend_length ..) _ _ hr, blend_get _ _ _ hr, blend_get _ _ _ (by omega)]
  rw [sum_congr rfl fun j hj => congrArg (u[j]! * ·) (show ((rows.map (maskedScores · width repeats w))[j]!)[0 + r]! = _ by
    have hj := mem_range.1 hj
    rw [Nat.zero_add, getElem!_pos (rows.map _) j (by simp; omega), List.getElem_map, ← getElem!_pos rows j (by omega),
      maskedScores_get (h j hj) _ _ hr])]
  simp only [Nat.zero_add, mul_add, sum_add_distrib, mul_sum]
  refine congrArg _ (Eq.symm ?_)
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [blend_get _ _ _ (by omega), mul_sum]
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]; ring
/-- The scores at the base carry over to the scores of the points of l. -/
theorem claimed_eq {rows : List Vals} {base : Vals} {len repeats : ℕ} (hl : rows.length = base.length) (h0 : 0 < base.length)
    (h : ∀ j < base.length, rows[j]!.length = len + repeats) (width : ℕ) (w : Vals) (l : ℕ) :
    claimed (rows.flatMap (maskedScores · width repeats w)) base repeats l =
      maskedScores (blend rows (lagrange base l) 0 rows[0]!.length) width repeats w := by
  rw [claimed, ← hl, (flatMap_cut rows _ fun _ => maskedScores_length ..).2, h 0 h0,
    maskedScores_blend (by rw [lagrange_length, hl]) fun j hj => h j (by rwa [lagrange_length] at hj)]

theorem Shared.lowAt_length (h : Shared O g s secrets d) (l : ℕ) : (d.lowAt g s.me l).length = s.shape.low g := by
  rw [Dealing.lowAt, blend_length, h.lowRow 0 (by omega)]
theorem Shared.highAt_length (h : Shared O g s secrets d) (l : ℕ) : (d.highAt g s.me l).length = s.shape.high g := by
  rw [Dealing.highAt, blend_length, h.highRow 0 (by omega)]
/-- The points of a follower are its stream. -/
theorem Shared.streamed (h : Shared O g s secrets d) (hs : g.s.Ok) (hi : s.me ∈ g.s.parties) {l : ℕ} (hl : l ∈ g.s.parties)
    (c : g.Streams s.me l) :
    d.lowAt g s.me l ++ d.highAt g s.me l = stream O s.sid s.me l secrets[l - 1]! (s.shape.low g + s.shape.high g) := by
  obtain ⟨j, hj, e⟩ := (streams_iff hs hi hl).1 c
  obtain ⟨-, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
  have e : (g.followers s.me)[j]! = l := by rw [Group.followers, range_map_get _ hj, e]
  have a := blend_at (lowBase_facts hs s.me).1 d.low (j := j + 1) (by rw [(lowBase_facts hs s.me).2]; omega)
  have b := blend_at (highBase_facts hs s.me).1 d.high (j := g.s.slots + j) (by rw [(highBase_facts hs s.me).2]; omega)
  rw [h.lowRow _ (by omega), ← h.lowRow 0 (by omega), show (g.lowBase s.me)[j + 1]! = (l : Fq) by
    rw [Group.lowBase, List.getElem!_cons_succ, points_get, e]] at a
  rw [h.highRow _ (by omega), ← h.highRow 0 (by omega), show (g.highBase s.me)[g.s.slots + j]! = (l : Fq) by
    rw [Group.highBase, append_get!, slotPoints_length, if_neg (by omega), Nat.add_sub_cancel_left, points_get, e]] at b
  rw [Dealing.lowAt, Dealing.highAt, a, b, h.streams j hj, e]
theorem add_sub_vals {a b : Vals} (h : a.length = b.length) : addVals b (subVals a b) = a :=
  List.ext_getElem (by simp [addVals, subVals, h]) fun k _ _ => by simp [addVals, subVals]
theorem readVals_pack {v : Vals} {n : ℕ} (h : v.length = n) : readVals (pack v) n = .ok v := by rw [readVals, ← h, unpack_pack]; rfl
theorem parties_cut {f : ℕ → Bytes} {m : ℕ} (h : ∀ l, (f l).length = m) {l : ℕ} (hl : l ∈ g.s.parties) :
    (g.s.parties.flatMap f).length = m * g.s.n ∧ cut (g.s.parties.flatMap f) (m * (l - 1)) m = f l := by
  have := mem_parties.1 hl
  have e : g.s.parties.flatMap f = (List.range g.s.n).flatMap fun j => f (1 + j) := by
    rw [Setting.parties, List.range'_eq_map_range, List.flatMap_map]
  rw [e, flat_length fun _ _ => h _, flat_cut (fun _ _ => h _) (by omega), show 1 + (l - 1) = l by omega]
  exact ⟨rfl, rfl⟩
theorem cut_within {α : Type} (a b c : List α) {m k n : ℕ} (hm : a.length = m) (hk : k + n ≤ b.length) :
    cut (a ++ b ++ c) (m + k) n = cut b k n := by
  rw [cut, cut, List.append_assoc, ← List.drop_drop, List.drop_left' hm, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem receive_ok {sh : Shape} {sid header pc seed secret : Bytes} {i l : ℕ} {v low high : Vals} {w : Vals × Vals}
    (hv : readVals (header.drop g.scoresAt) g.scores = .ok v) (dec : O.decaps seed (pc.take 1568) = secret)
    (all : (if g.Streams i l then pure (stream O sid i l secret (sh.low g + sh.high g)) else
      addVals (stream O sid i l secret (sh.low g + sh.high g)) <$> readVals (pc.drop 1568) (sh.low g + sh.high g) :
        Except Abort Vals) = .ok (low ++ high)) (hl : low.length = sh.low g) (hw : testWeights O g sh sid i (header.take g.scoresAt) = w)
    (test : claimed (v.take (16 * (g.s.f + 1))) (g.lowBase i) 16 l = maskedScores low 128 16 w.1 ∧
      claimed (v.drop (16 * (g.s.f + 1))) (g.highBase i) 10 l = maskedScores high g.s.width 10 w.2)
    (rt : cut header (g.rootsAt + 48 * (l - 1)) 48 = root O (leaves O g sh (sieve O sid i l secret) high)) :
    receive O g sh sid i l header pc seed = .ok ⟨low, high, link O sid i l secret, sieve O sid i l secret⟩ := by
  rw [receive, hv, dec, hw, rt]
  by_cases c : g.Streams i l
  · rw [if_pos c] at all
    simp only [bind, Except.bind, if_pos c, pure, Except.pure, Except.ok.inj all, List.take_left' hl, List.drop_left' hl, test,
      and_self, if_true]
  · rw [if_neg c] at all
    simp only [bind, Except.bind, if_neg c, pure, Except.pure, all, List.take_left' hl, List.drop_left' hl, test, and_self, if_true]

theorem passes_all (O : Oracles) : Passes O := fun g y x out l seed hL hd e hl dec => by
  intro s secret
  obtain ⟨h, keys⟩ := drew_facts hd
  obtain ⟨hs, hi, -⟩ := hd
  obtain ⟨hm, ne, k, r, z, hz, ct⟩ := keys l hl
  have ct : y.keys.ciphertexts[l - 1]!.length = 1568 := by rw [ct]; exact (hL.encaps k r z hz).1
  have rng := mem_parties.1 hm
  obtain ⟨-, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
  obtain ⟨once, σ, _, _, ho, hσ, front, e, -⟩ := seal_ok e
  have o1 := hL.once _ _ ho
  have o2 := hL.full _ _ _ o1.2 _ hσ
  have par : out.parcels[l - 1]! = y.parcel O g l := by
    rw [e, getElem!_pos _ _ (by simp [Setting.parties]; omega), List.getElem_map,
      show g.s.parties[l - 1]'(by simp [Setting.parties]; omega) = l by simp [Setting.parties]; omega]
  have nil : y.keys.ciphertexts[l - 1]! ≠ [] := fun c => by rw [c] at ct; cases ct
  have vl : (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l).length = s.shape.low g + s.shape.high g := by
    rw [List.length_append, h.lowAt_length, h.highAt_length]
  have sl : (subVals (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l)
      (stream O s.sid s.me l secret (s.shape.low g + s.shape.high g))).length = s.shape.low g + s.shape.high g := by
    rw [subVals, List.length_zipWith, vl, stream_length, min_self]
  have pc : y.parcel O g l = y.keys.ciphertexts[l - 1]! ++ if g.Streams s.me l then [] else
      pack (subVals (y.dealing.lowAt g s.me l ++ y.dealing.highAt g s.me l)
        (stream O s.sid s.me l secret (s.shape.low g + s.shape.high g))) := by
    rw [Drawn.parcel, if_neg (not_or.2 ⟨nil, ne⟩), vl]
    split
    · exact (List.append_nil _).symm
    · rfl
  obtain ⟨n1, n2⟩ := parties_cut (g := g) (m := 64) (f := fun l => if y.parcel O g l = [] then zeros 64 else
    parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)) (fun l => by split <;> simp [zeros, parcelDig, bytesG]) hm
  obtain ⟨r1, r2⟩ := parties_cut (g := g) (m := 48) (f := y.rootFor O g)
    (fun l => by unfold Drawn.rootFor; dsimp only; split <;> simp [zeros, root, bytesG]) hm
  rw [if_neg (by rw [pc]; exact fun c => nil (List.append_eq_nil_iff.1 c).1)] at n2
  rw [Drawn.rootFor, if_neg fun c => nil c.1] at r2
  have d2 : (digestsDig O y.dealing.digests ++ backDig O y.dealing.back).length = 128 := by simp [digestsDig, backDig, bytesG]
  have hh := rfl (a := y.header O g)
  conv_rhs at hh => rw [Drawn.header, Dealing.close]
  generalize g.s.parties.flatMap (fun l => if y.parcel O g l = [] then zeros 64 else
    parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)) = names at n1 n2 hh
  generalize g.s.parties.flatMap (y.rootFor O g) = roots at r1 r2 hh
  generalize digestsDig O y.dealing.digests ++ backDig O y.dealing.back = top at d2 hh
  have fl : (top ++ names ++ roots).length = g.scoresAt := by
    simp only [List.length_append, d2, n1, r1, Group.scoresAt, Group.rootsAt]
  generalize hw : testWeights O g s.shape s.sid s.me (top ++ names ++ roots) = w at hh
  have c1 := (flatMap_cut y.dealing.low (maskedScores · 128 16 w.1) fun _ => maskedScores_length ..).1
  have c2 := (flatMap_cut y.dealing.high (maskedScores · g.s.width 10 w.2) fun _ => maskedScores_length ..).1
  rw [h.lowLen] at c1
  rw [h.highLen] at c2
  have k1 := claimed_eq (rows := y.dealing.low) (base := g.lowBase s.me) (len := s.shape.low g - 16) (repeats := 16)
    (by rw [h.lowLen, (lowBase_facts hs _).2]) (by rw [(lowBase_facts hs _).2]; omega)
    (fun j hj => by rw [h.lowRow j (by rwa [(lowBase_facts hs _).2] at hj), Shape.low]; omega) 128 w.1 l
  have k2 := claimed_eq (rows := y.dealing.high) (base := g.highBase s.me) (len := s.shape.high g - 10) (repeats := 10)
    (by rw [h.highLen, (highBase_facts hs _).2]) (by rw [(highBase_facts hs _).2]; omega)
    (fun j hj => by rw [h.highRow j (by rwa [(highBase_facts hs _).2] at hj), Shape.high]; omega) g.s.width w.2 l
  generalize y.dealing.low.flatMap (maskedScores · 128 16 w.1) = low at c1 k1 hh
  generalize y.dealing.high.flatMap (maskedScores · g.s.width 10 w.2) = high at c2 k2 hh
  have sc : (low ++ high).length = g.scores := by rw [List.length_append, c1, c2, Group.scores]
  have hl : (y.header O g).length = g.headerLen := by rw [hh, List.length_append, fl, pack_length, sc, Group.headerLen]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [front, List.length_append, hl, o1.1, o2, h.digests, Shape.frontLen, s]; omega
  · rw [par, pc, List.length_append, ct, Shape.parcelLen]
    split
    · rfl
    · rw [pack_length, sl]
  · rw [Named, par, front, hh, List.append_assoc, List.append_assoc (top ++ names),
      cut_within (k := 64 * (l - 1)) (n := 64) _ _ _ d2 (by omega), n2]
  · rw [front, List.take_left' hl, par]
    refine receive_ok (v := low ++ high) (w := w) (by rw [hh, List.drop_left' fl, readVals_pack sc]) (by rw [pc, List.take_left' ct, dec]) ?_
      (h.lowAt_length l) (by rw [hh, List.take_left' fl, hw]) ⟨by rw [List.take_left' c1, k1]; rfl, by rw [List.drop_left' c1, k2]; rfl⟩ ?_
    · rw [pc, List.drop_left' ct]
      split
      · exact congrArg _ (h.streamed hs hi hm ‹_›).symm
      · rw [readVals_pack sl]; exact congrArg _ (add_sub_vals (by rw [vl, stream_length]))
    · rw [hh]
      exact (cut_within _ _ _ (by rw [List.length_append, d2, n1, Group.rootsAt]) (by omega)).trans r2

end Refine.Freshet.Prepare.Sharing
