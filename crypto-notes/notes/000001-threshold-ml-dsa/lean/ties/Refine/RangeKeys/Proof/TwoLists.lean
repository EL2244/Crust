import Refine.RangeKeys.Witness.TwoLists
import Refine.RangeKeys.Proof.Game.Dealing
import Refine.RangeKeys.Proof.Quiet
/-! # Two lists of digests under one header: the proof -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Common Rust Spec Code Bridge Classical

variable {g : Group} {O : Oracles}

theorem pair (O : Oracles) (lab : String) (p : Bytes) : ∃ u u' : Bytes, u.length = 65 ∧ u'.length = 65 ∧ u ≠ u' ∧
    dig O lab (p ++ u) = dig O lab (p ++ u') := by
  obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Fin 65 → Fin 256) (i : Fin 64) => O.g (Refine.Nilas.label lab) (p ++ List.ofFn a) i)
    (by simp only [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_lt_pow_right (by omega) (by omega))
  exact ⟨List.ofFn a, List.ofFn b, List.length_ofFn, List.length_ofFn, fun h => ne (List.ofFn_injective h), congrArg List.ofFn e⟩

theorem receives_on (hg : g.Ok) {sh : Shape} (hs : sh.Fits g) {sid i P parts seed rest} {d : Dealing}
    (hd : dealing O g sh sid i P parts seed rest = .ok d) (hi : i ∈ g.parties) {m} (hm : m ∈ g.parties) (hk : d.keys[m - 1]!.1.length = 1568)
    (F : Bytes) (fl : F.length = 128 + 64 * g.n) :
    receive O g sh sid i m (F ++ pack (d.rows.flatMap fun row => scores row (sh.lots g) (testWeights O g sh sid i F)))
      (d.sent O g sid i m) d.keys[m - 1]!.2 = .ok (pointsAt g i d.rows m) := by
  obtain ⟨len, rows⟩ := rows_facts hg hd
  have pl : (pointsAt g i d.rows m).length = sh.values g := by rw [pointsAt, blend_length, rows 0 (by omega), Shape.values]
  have st := (receives O g sh hg hs sid i P parts seed rest d (by rw [hd]; rfl) hi m hm hk).2
  have sc := flatMap_cut d.rows (scores · (sh.lots g) (testWeights O g sh sid i F)) fun _ => scores_length ..
  rw [len] at sc
  have cl : claimed g i m (F ++ pack (d.rows.flatMap fun row => scores row (sh.lots g) (testWeights O g sh sid i F))) =
      .ok (scores (pointsAt g i d.rows m) (sh.lots g) (testWeights O g sh sid i F)) := by
    have ll : (lagrange (points (g.base i)) (m : Fq)).length = g.f + 1 := by simp [points, base_length]
    rw [claimed, List.drop_left' fl, ← sc.1, unpack_pack, pointsAt, rows 0 (by omega),
      (scores_blend (fun j hj => by rw [rows j (ll ▸ hj)]; omega) _).resolve_right (by omega), ← sc.2]
    rfl
  have ne : d.keys[m - 1]!.1 ≠ [] := fun e => by rw [e] at hk; cases hk
  rw [receive, cl, List.take_left' fl, Dealing.sent, if_neg ne, parcel]
  by_cases c : g.Streams i m
  · simp only [bind, Except.bind, if_pos c, pure, Except.pure, ← st c, if_pos]
  · have sl : (stream O sid i m d.keys[m - 1]!.2 (sh.values g)).length = sh.values g := by simp [stream, vals]
    have l2 : (subVals (pointsAt g i d.rows m) (stream O sid i m d.keys[m - 1]!.2 (sh.values g))).length = sh.values g := by
      rw [subVals, List.length_zipWith, pl, sl, min_self]
    have back : addVals (stream O sid i m d.keys[m - 1]!.2 (sh.values g))
        (subVals (pointsAt g i d.rows m) (stream O sid i m d.keys[m - 1]!.2 (sh.values g))) = pointsAt g i d.rows m :=
      List.ext_getElem (by rw [addVals, List.length_zipWith, l2, sl, pl, min_self]) fun k _ _ => by simp [addVals, subVals]
    rw [if_neg c, List.drop_left' hk, rows 0 (by omega), show 1314 * sh.lots g + 8 = sh.values g from rfl]
    have up := unpack_pack (subVals (pointsAt g i d.rows m) (stream O sid i m d.keys[m - 1]!.2 (sh.values g)))
    rw [l2] at up
    simp only [bind, Except.bind, if_neg c, up, Functor.map, Except.map, back, if_pos]

theorem takes (hg : g.Ok) {sh : Shape} (hs : sh.Fits g) {sid i P parts seed rest} {d : Dealing}
    (hd : dealing O g sh sid i P parts seed rest = .ok d) (hi : i ∈ g.parties) (c sl e : Bytes) (z : Dealt)
    (h2 : e.length = 64 * sh.lots g) (same : dig O "range-keys/digests" c = dig O "range-keys/digests" e)
    (ready : Ready O g sh sid i d (headerOn O g sh sid i d c) sl z) : Takes O g sid i d (headerOn O g sh sid i d c) sl e z := by
  unfold Takes
  intro m
  let k := d.keys[m - 1]!
  obtain ⟨hm, mi, hsid, shape, hk, h4, sea, key, dec⟩ : m ∈ g.parties ∧ m ≠ i ∧ _ ∧ _ ∧ k.1.length = 1568 ∧ _ ∧ _ ∧ _ = d.eks[m - 1]! ∧
    O.decaps _ k.1 = k.2 := ready
  have dl : ∀ s x, (dig O s x).length = 64 := fun _ _ => by simp [dig]
  have fl := front_length (O := O) (g := g) d sid i
  have h1 := header_length hg hd
  have rc := receives_on hg hs hd hi hm hk (dig O "range-keys/digests" c ++ (d.front O g sid i).drop 64)
    (by rw [List.length_append, dl, List.length_drop, fl]; omega)
  have len := (rows_facts hg hd).1
  have hl : (headerOn O g sh sid i d c).length = g.headerLen := by
    rw [Dealing.header, List.length_append, fl] at h1
    have a := fun F => (flatMap_cut d.rows (scores · (sh.lots g) (testWeights O g sh sid i F)) fun _ => scores_length ..).1
    simp only [headerOn, List.length_append, dl, List.length_drop, fl, pack_length, a] at h1 ⊢
    omega
  have ne : k.1 ≠ [] := fun e => by rw [e] at hk; cases hk
  have rng := List.mem_range'_1.1 hm
  have top : (headerOn O g sh sid i d c).take 64 = dig O "range-keys/digests" e := by
    rw [headerOn, List.append_assoc, List.take_left' (dl ..), same]
  have leaf' : cut (headerOn O g sh sid i d c) (128 + 64 * (m - 1)) 64 = leaf O d.eks[m - 1]! (d.sent O g sid i m) := by
    have fm := flatMap_cut (m := 64) g.parties (fun l => if d.keys[l - 1]!.1 = [] then zeros 64 else
      leaf O d.eks[l - 1]! (d.sent O g sid i l)) fun l => by split <;> simp [zeros, leaf, dig]
    have pl : g.parties.length = g.n := by simp [Group.parties]
    have := congrArg (·[m - 1]!) fm.2
    simp only [pl] at this fm
    rw [range_map_get _ (by omega), getElem!_pos _ (m - 1) (by simp [pl]; omega), List.getElem_map,
      show g.parties[m - 1]'(by omega) = m by simp [Group.parties]; omega, if_neg ne] at this
    rw [← this, headerOn, Dealing.front, List.append_assoc (dig O _ d.cms), List.drop_left' (dl ..), ← List.append_assoc (dig O _ c),
      List.append_assoc, cut, ← List.drop_drop, List.drop_left' (by simp [dig]), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rfl
  have ct : cut (headerOn O g sh sid i d c ++ sl ++ e ++ d.sent O g sid i m) (g.headerLen + 7219 + 64 * sh.lots g) 1568 = k.1 := by
    rw [cut, List.drop_left' (by simp only [List.length_append, hl, h2, h4]), Dealing.sent, if_neg ne, parcel]
    split
    · exact List.take_of_length_le hk.le
    · exact List.take_left' hk
  change receive O g sh sid i m (headerOn O g sh sid i d c) _ _ = _ at rc
  generalize headerOn O g sh sid i d c = header at *
  have ri := List.mem_range'_1.1 hi
  have sn : (d.sent O g sid i m).length = parcelLen g sh i m := by
    have rows := (rows_facts hg hd).2 0 (by omega)
    rw [Dealing.sent, if_neg ne, parcel, parcelLen]
    split
    · exact hk
    · rw [List.length_append, hk, pack_length, subVals, List.length_zipWith, pointsAt, blend_length, rows]
      simp [stream, vals, Shape.values]
  have zl : ((zeros g.n).set (i - 1) 1).length = g.n := by rw [List.length_set, zeros_len]
  have flag : ∀ (y : Bytes) j, 1 ≤ j → j ≤ g.n → (((zeros g.n).set (i - 1) 1 ++ y)[j - 1]! = 1 ↔ j = i) := fun y j a b => by
    rw [getElem!_pos _ (j - 1) (by rw [List.length_append, zl]; omega), List.getElem_append_left (by rw [zl]; omega), List.getElem_set]
    split
    · exact ⟨fun _ => by omega, fun _ => rfl⟩
    · simp only [zeros, List.getElem_replicate]; exact ⟨fun h => absurd h (by decide), fun _ => by omega⟩
  have place : ∀ y, z.place g ((zeros g.n).set (i - 1) 1 ++ y) i = g.n := fun y => by
    rw [Dealt.place, Finset.sum_eq_zero fun j hj => if_neg fun h => ?_, Nat.add_zero]
    have := Finset.mem_Ico.1 hj
    have := (flag y j this.1 (by omega)).1 h.2
    omega
  rw [Dealt.verdicts, if_pos ⟨Ne.symm mi, (flag _ i ri.1 (by omega)).2 rfl⟩, place, cut, List.drop_left' zl,
    List.take_of_length_le (by rw [shownLen, shape]; simp only [List.length_append, hl, h4, h2, sn]; rfl)]
  unfold Dealt.verdict
  simp only [hsid, shape, Nat.add_sub_cancel_left, key]
  rw [ct, dec, List.append_assoc (header ++ sl), cut_append _ _ _ hl h4, ← List.append_assoc,
    cut_append (header ++ sl) _ _ (by simp [hl, h4]) h2, List.drop_left' (by simp only [List.length_append, hl, h2, h4]),
    List.append_assoc, List.append_assoc, List.take_left' hl, if_neg (not_not.2 ⟨top, leaf', sea⟩), rc]

theorem took {t : Notes} {e : Bytes} (h : Took t e) : ("range-keys/digests", e) ∈ t.hashed := by
  obtain ⟨t₀, O, g, seed, lasting, st, z, req, y, r, i, v, k, h, hi, a, rfl⟩ := h
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, by rw [a]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)

theorem twoLists : TwoLists := by
  refine ⟨fun g sh hg hs => ?_, fun Y n hn => ?_⟩
  · have := (group_sizes hg).1
    have : 1 ≤ sh.kept g := (Nat.le_div_iff_mul_le (by omega)).2 (by have := Nat.mul_le_mul hs.1 (Nat.le_add_left 1 g.f); omega)
    unfold Shape.lots Shape.keyLots; omega
  obtain ⟨u, u', hu, hu', ne, same⟩ := pair Y.O "range-keys/digests" (zeros (64 * n - 65))
  refine ⟨u, u', hu, hu', ne, same, fun O g sh sid i P parts seed rest hO hg hs hn' hi d hd sl z ready e he => ?_, fun N j j' h h' ap => ?_⟩
  · have hd : dealing O g sh sid i P parts seed rest = .ok d := by
      cases e : dealing O g sh sid i P parts seed rest <;> rw [e] at hd <;> cases hd; rfl
    rcases List.mem_pair.1 he with rfl | rfl
    · exact takes hg hs hd hi _ sl _ z (by simp only [List.length_append, zeros, List.length_replicate, hu]; omega) rfl ready
    · exact takes hg hs hd hi _ sl _ z (by simp only [List.length_append, zeros, List.length_replicate, hu']; omega) (by rw [hO, same]) ready
  · exact ne (List.append_cancel_left (congrArg Prod.snd (ap j j' _ (took h) _ (took h') same)))

theorem readyMet : ReadyMet := fun G g sh sid c i hi => by
  let O : Oracles := { quiet with g := G }
  have se : ∀ coins, sealAll O g g.parties [] coins = .ok (g.parties.map fun l => (sealFor O g g.parties [] coins l).getD ([], [])) :=
    fun coins => if_pos fun l hl => by rw [sealFor, if_pos hl]; rfl
  obtain ⟨d, hd⟩ : ∃ d, dealing O g sh sid i g.parties [] [] [] = .ok d := by
    simp only [dealing, se, bind, Except.bind, pure, Except.pure]; exact ⟨_, rfl⟩
  obtain ⟨h1, -, h2, -⟩ := dealing_ok hd
  refine ⟨O, d, zeros 7219, rfl, hd, fun m hm mi => ?_⟩
  have rng := List.mem_range'_1.1 hm
  have ri := List.mem_range'_1.1 hi
  have get : ∀ {α : Type} [Inhabited α] (f : ℕ → α), (g.parties.map f)[m - 1]! = f m := fun f => by
    rw [getElem!_pos _ (m - 1) (by simp [Group.parties]; omega), List.getElem_map,
      show g.parties[m - 1]'(by simp [Group.parties]; omega) = m by simp [Group.parties]; omega]
  have hk : d.keys[m - 1]! = (zeros 1568, zeros 32) := by
    rw [← Except.ok.inj ((se _).symm.trans h1), get, sealFor, if_pos hm]; rfl
  have he : d.eks[m - 1]!.length = 64 := by rw [h2, get, if_pos hm]; simp [keyDig, dig]
  refine ⟨⟨⟨[], sh, ⟨0, 0, []⟩, sid, ⟨m, [], [], []⟩⟩, [], zeros (64 * (i - 1)) ++ d.eks[m - 1]!,
    .replicate i (keyDig O ((zeros 7219).take 2592)), ⟨[], [], []⟩⟩, rfl, hm, mi, rfl, rfl, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · show d.keys[m - 1]!.1.length = 1568
    rw [hk]; exact List.length_replicate
  · exact List.length_replicate
  · show (List.replicate i _)[i - 1]! = _
    rw [getElem!_pos _ (i - 1) (by rw [List.length_replicate]; omega), List.getElem_replicate]
  · have : ((zeros 7219).drop 2592).length ≤ 4627 := by rw [List.length_drop, zeros_len]
    generalize (zeros 7219).drop 2592 = σ at this
    exact decide_eq_true this
  · show cut (zeros (64 * (i - 1)) ++ d.eks[m - 1]!) (64 * (i - 1)) 64 = d.eks[m - 1]!
    rw [cut, List.drop_left' (by rw [zeros, List.length_replicate]), List.take_of_length_le he.le]
  · show _ = d.keys[m - 1]!.2
    rw [hk]; rfl

end Refine.RangeKeys.Witness
