import Refine.Freshet.Witness.Blame.UnnamedRows
/-! # Parts: the list of an honest dealer, and the replies of an honest party -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (cut_length append_get! take_get! range_map_get)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (Curve cut_flatMap length_flatMap body_length)
open Refine.RangeKeys.Spec (Vals cut pack packedLen seedBytes numbers shuffled)
open Refine.Nilas (byteList bodyBytes)
open Check (set_get)
open Judges (turn settle_eq)
open Sharing
variable {O : Oracles} {g : Group} {y : Drawn} {out : Deal} {c : Checking} {x : Dealt} {req : Bytes} {replies : List Bytes}

theorem vectors_facts (replies : List Bytes) (count : ℕ) : let v := vectors g replies count
    g.s.Rising v.1 ∧ v.2.length = v.1.length ∧ ∀ r ∈ v.2, r.length = count := by
  intro v
  have mem : ∀ z ∈ (g.s.parties.filterMap fun l => if l ≤ replies.length then (readVals replies[l - 1]! count).toOption.map (l, ·) else none),
      z.1 ∈ g.s.parties ∧ z.2.length = count := fun z hz => by
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.1 hz
    split at e
    · obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 e
      rcases h : readVals replies[l - 1]! count with _ | w <;> rw [h] at a <;> cases a
      exact ⟨hl, read_length h⟩
    · cases e
  simp only [v, vectors, List.unzip_eq_map, List.length_map, true_and]
  refine ⟨⟨List.pairwise_map.2 ((parties_rising g.s).1.filterMap _ fun a b lt p hp q hq => ?_), fun p hp => ?_⟩, fun r hr => ?_⟩
  · split at hp <;> split at hq <;> simp only [Option.mem_def, Option.map_eq_some_iff, reduceCtorEq] at hp hq
    obtain ⟨_, -, rfl⟩ := hp
    obtain ⟨_, -, rfl⟩ := hq
    exact lt
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    exact mem_parties.1 (mem z hz).1
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (mem z hz).2

/-! ## What an honest dealer deals -/

theorem low_zero (h : Drew O g y) : y.dealing.lowAt g (me y) 0 = y.dealing.low[0]! := by
  have := blend_at (lowBase_facts h.1 (me y)).1 y.dealing.low (j := 0) (by rw [(lowBase_facts h.1 (me y)).2]; omega)
  rwa [show (g.lowBase (me y))[0]! = ((0 : ℕ) : Fq) from Nat.cast_zero.symm] at this
theorem listed_of (h : Drew O g y) : let s := y.joined.session; let sh := s.shape; ∀ a, sh.keyLots ≤ a → a < sh.lots g →
    cut y.dealing.back (sh.listedAt g a) 48 =
      listed O s.sid (me y) a (seedBytes (cut y.dealing.low[0]! (sh.masterAt g) 17)) (lotOf O g y a).op := by
  obtain ⟨hs, -, -, req, seed, lasting, e⟩ := h
  obtain ⟨P, -, e⟩ := Laying.bind_ok e
  obtain ⟨K, -, e⟩ := Laying.bind_ok e
  have e := congrArg Drawn.dealing (Except.ok.inj e)
  dsimp only at e ⊢
  generalize hv : valsG O _ _ (32 * (g.s.n + 1)) _ = fresh at e
  have hf : fresh.length = y.joined.session.shape.fresh g := hv ▸ valsG_length ..
  clear hv
  obtain ⟨sh, hsh⟩ : ∃ sh, y.joined.session.shape = sh := ⟨_, rfl⟩
  rw [hsh] at e hf ⊢
  rw [foldl_addStream _ _ _ (by exact Nat.one_pos)] at e
  let lot a := form O g sh y.joined.session.sid y.joined.session.me a (seedBytes (cut fresh (17 * a) 17))
  have room : sh.openingsAt g + 17 ≤ fresh.length := by rw [hf, Shape.fresh, Shape.openingsAt]; omega
  have low : y.dealing.low[0]! = fresh.take (sh.openingsAt g) ++ (List.range sh.keyLots).flatMap (fun a => (lot a).vals) ++
      cut fresh (sh.openingsAt g) (sh.low g - sh.masterAt g) := by rw [← e]; rfl
  have tl : (fresh.take (sh.openingsAt g)).length = sh.openingsAt g := by rw [List.length_take]; omega
  have vl : ∀ a < sh.keyLots, (lot a).vals.length = 17 := fun a _ => (lot_lengths ..).1
  have same : ∀ a < sh.lots g, lotOf O g y a = lot a := fun a ha => by
    have o : 17 * a + 17 ≤ sh.openingsAt g := by unfold Shape.openingsAt; omega
    rw [lotOf, hsh, cut_ext (y := fresh) (b := 17 * a) (by rw [low, List.append_assoc, List.length_append, tl]; omega) (by omega) fun k hk => by
      rw [low, List.append_assoc, append_get!, if_pos (by rw [tl]; omega), take_get! _ _ _ (by omega)]]
  have master : cut y.dealing.low[0]! (sh.masterAt g) 17 = cut fresh (sh.openingsAt g) 17 := by
    have t : 17 ≤ sh.low g - sh.masterAt g := by unfold Shape.low Shape.locksAt; omega
    rw [low, cut, List.drop_left' (by rw [List.length_append, tl, flat_length vl, Shape.masterAt]), cut, List.take_take, min_eq_left t, cut]
  obtain ⟨b1, -⟩ := cut_pieces (f := fun a => (lot a).body) (off := sh.bodyAt g) (n := sh.lots g)
    (by simp [Shape.bodyAt]) fun a _ => body_step ..
  let L b := listed O y.joined.session.sid (me y) (sh.keyLots + b) (seedBytes (cut fresh (sh.openingsAt g) 17)) (lot (sh.keyLots + b)).op
  have back : y.dealing.back = (List.range (sh.lots g)).flatMap (fun a => (lot a).body) ++ (List.range (sh.lots g - sh.keyLots)).flatMap L := by
    rw [← e, Dealing.new, List.range'_eq_map_range, List.flatMap_map]
  have l : ∀ b < sh.lots g - sh.keyLots, (L b).length = 48 := fun b _ => by
    simp only [L, lot]
    rw [listed, List.length_zipWith, bytesG_length, op_length, min_self]
  intro a h1 h2
  have := flat_cut l (a := a - sh.keyLots) (by omega)
  rw [master, same a h2, back, Shape.listedAt, cut, ← List.drop_drop, List.drop_left' b1, ← cut, this]
  simp only [L, Nat.add_sub_cancel' h1]

/-! ## The count and the replies of an honest party -/

theorem count_facts {salt : Bytes} {k : Counted} (hs : g.s.Ok) (ok : c.Ok g) (e : c.count O g salt = .ok (k, req)) : k.Ok g ∧ k.dealt = c ∧
    req = salt ++ byteList k.dealers ∧ k.sorted = sortAll O g c.shape k.deal k.dealers ∧ k.deal =
      dealDig O c.sid req (k.dealers.flatMap fun i => headerDig O c.sid i (c.fronts[i - 1]!.take g.headerLen)) := by
  unfold Checking.count at e
  dsimp only at e
  split at e <;> cases e
  have sub : ∀ i ∈ g.s.parties.filter fun i => c.fronts[i - 1]! ≠ [], i ∈ g.s.parties := fun _ => List.mem_of_mem_filter
  refine ⟨⟨ok, ⟨(parties_rising g.s).1.filter _, fun i hi => mem_parties.1 (sub i hi)⟩, Nat.le_of_not_lt ‹_›,
    fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2, by simp [sortAll, parties_length], fun i hi => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (Laying.sortAll_get _ sub hi).symm ▸ sort_ok ok.1 hs ..
/-- The state of the party after round 6, and its reply. -/
theorem spared_of {salt : Bytes} {k : Counted} {s : Spared} (hs : g.s.Ok) (h : Inv O g y out c x) (sl : salt.length = 32)
    (e : c.count O g salt = .ok (k, req)) (a : Sends O g x req replies s) :
    s.earlier = ⟨x.session, x.held, k.dealers, k.deal⟩ ∧ s.sorted = k.sorted ∧ (∀ i ∈ k.dealers, x.held.low[i - 1]! ≠ []) ∧
    ∃ sums : Vals, sums.length = 2 * k.dealers.length ∧ replies[me y - 1]! = pack (spareRow g (fun i _ => x.held.low[i - 1]!) k 0 ++ sums) := by
  obtain ⟨ok, dealt, rfl, sorted, deal⟩ := count_facts hs h.ok e
  obtain ⟨e, a, tags, reply, columns, e₁, e₂, e₃⟩ := a
  obtain ⟨-, -, e₁⟩ := Laying.bind_ok e₁
  rw [List.drop_left' sl, Greet.numbers_list fun i hi => (ok.2.1.2 i hi).2.trans hs.2] at e₁
  dsimp only at e₁
  split_ifs at e₁ with c₁ c₂
  have full : ∀ i ∈ k.dealers, x.held.low[i - 1]! ≠ [] := fun i hi n => c₂ (.inr (.inr ⟨i, hi, n⟩))
  have heads : ∀ i ∈ k.dealers, x.held.headers[i - 1]! = headerDig O c.sid i (c.fronts[i - 1]!.take g.headerLen) := fun i hi => by
    have hp := rising_mem ok.2.1 hi
    have ne : c.fronts[i - 1]! ≠ [] := dealt ▸ ok.2.2.2.1 i hi
    by_cases n : i = me y
    · subst n
      rw [h.own.2.2.2, (h.mine ne).1, h.front.header]
    · exact ((h.holds i hp n (by_contra fun v => full i hi (h.empty i hp v))).2.2 ne).2
  obtain rfl : e = ⟨x.session, x.held, k.dealers, k.deal⟩ := by
    rw [← (Prod.mk.inj (Except.ok.inj e₁)).1, deal, List.flatMap_congr fun i hi => (heads i hi).symm, h.seat.sid, ← h.session]; rfl
  obtain ⟨-, -, e₂⟩ := Laying.bind_ok e₂
  obtain ⟨-, -, e₂⟩ := Laying.bind_ok e₂
  have sh : x.session.shape = c.shape := by rw [h.session, h.seat.shape]
  dsimp only at e₂
  rw [sh, ← sorted] at e₂
  obtain ⟨rfl, e₄⟩ := Prod.mk.inj (Except.ok.inj e₂)
  refine ⟨rfl, rfl, full, k.dealers.flatMap fun i => spotSums O g c.shape k.deal i (gather g x.held.high[i - 1]! k.sorted[i - 1]!.spare),
    length_flatMap fun i _ => spot_len .., ?_⟩
  rw [spareRow, dealt]
  exact (congrArg (replies[·.me - 1]!) h.session).symm.trans (e₃.trans (Prod.mk.inj e₄).1.symm)

/-- The plan that the coordinator makes. -/
theorem plan_facts {j : Judging} {es : List Examined} {seed plan : Bytes} {p : Planned} (ok : j.counted.Ok g)
    (fit : es.map (·.dealer) = j.counted.dealers) (e : j.plan O g es seed = .ok (p, plan)) :
    p.counted = j.counted.noted ((es.filter (·.caught)).map (·.dealer)) ∧ p.plan.Ok g j.counted.dealt.shape j.counted.dealers ∧
    plan = p.plan.sums.flatMap bodyBytes ++ byteList p.plan.makers ++ byteList p.plan.passing ∧
    p.openings = g.s.parties.map fun i => (((es.filter (·.passes)).find? (·.dealer = i)).map (·.openings)).getD [] := by
  unfold Judging.plan at e
  dsimp only at e
  split at e <;> cases e
  have many := Nat.lt_of_not_le ‹_›
  have sub : ((es.filter (·.passes)).map (·.dealer)).Sublist j.counted.dealers := fit ▸ List.filter_sublist.map _
  generalize (es.filter (·.passes)).map (·.dealer) = S at many sub ⊢
  have perm := Refine.RangeKeys.shuffled_perm S (fun m => (coins O seed S.length)[m]!.val) (j := S.length) le_rfl
  generalize shuffled S _ S.length = P at perm ⊢
  have nd : P.Nodup := perm.nodup_iff.2 ((rising_nodup ok.2.1).sublist sub)
  have inP : P ⊆ j.counted.dealers := fun a ha => sub.subset (perm.subset ha)
  refine ⟨rfl, ⟨?_, ⟨(parties_rising g.s).1.filter _, fun a ha => mem_parties.1 (List.mem_of_mem_filter ha)⟩, nd,
    fun a ha => List.mem_of_mem_take (of_decide_eq_true (List.mem_filter.1 ha).2), inP, by simp [Counted.noted]⟩, rfl, rfl⟩
  have : (g.s.parties.filter (· ∈ P.take (g.s.f + 1))).Perm (P.take (g.s.f + 1)) :=
    (List.perm_ext_iff_of_nodup ((rising_nodup (parties_rising g.s)).filter _) (nd.sublist (List.take_sublist ..))).2 fun a => by
      rw [List.mem_filter, decide_eq_true_iff]
      exact and_iff_right_of_imp fun ha => rising_mem ok.2.1 (inP (List.mem_of_mem_take ha))
  rw [this.length_eq, List.length_take, perm.length_eq]
  omega
/-- The reply of the party in round 8. -/
theorem answer_of {salt plan : Bytes} {k : Counted} {p : Planned} (hs : g.s.Ok) (h : Inv O g y out c x) (sl : salt.length = 32)
    (e : c.count O g salt = .ok (k, req)) (sorted : p.counted.sorted = k.sorted) (sh : p.counted.dealt.shape = c.shape)
    (ok : p.plan.Ok g c.shape k.dealers) (pl : plan = p.plan.sums.flatMap bodyBytes ++ byteList p.plan.makers ++ byteList p.plan.passing)
    (a : Answers O g x req plan replies) :
    (∀ i ∈ k.dealers, x.held.low[i - 1]! ≠ []) ∧ replies[me y - 1]! = pack (keyRow g (fun i _ => x.held.low[i - 1]!) p 0) := by
  obtain ⟨r₆, s, z, a, tags, o, e₀, e₁, e₂⟩ := a
  obtain ⟨s1, s2, full, -⟩ := spared_of hs h sl e e₀
  obtain ⟨kok, -⟩ := count_facts hs h.ok e
  obtain ⟨k1, k2, -, k3, k4, ks⟩ := ok
  have small : ∀ i ∈ k.dealers, i ≤ 128 := fun i hi => (kok.2.1.2 i hi).2.trans hs.2
  have shx : x.session.shape = c.shape := by rw [h.session, h.seat.shape]
  obtain ⟨-, -, e₁⟩ := Laying.bind_ok e₁
  obtain ⟨π, hπ, e₁⟩ := Laying.bind_ok e₁
  obtain rfl := (Prod.mk.inj (Except.ok.inj e₁)).1
  have bk : (byteList p.plan.makers).length = g.s.f + 1 := by rw [byteList, List.length_map, k1]
  have bs : (p.plan.sums.flatMap bodyBytes).length = 4416 * c.shape.keys := by rw [length_flatMap fun _ _ => body_length _, ks]
  have K : numbers (cut plan (4416 * c.shape.keys) (g.s.f + 1)) = p.plan.makers := by
    rw [pl, Refine.RangeKeys.Bridge.cut_append _ _ _ bs bk]
    exact Greet.numbers_list fun i hi => small i (k4 (k3 hi))
  have P : numbers (plan.drop (4416 * c.shape.keys + (g.s.f + 1))) = p.plan.passing := by
    rw [pl, List.drop_left' (by rw [List.length_append, bs, bk])]
    exact Greet.numbers_list fun i hi => small i (k4 hi)
  rw [s1] at hπ
  simp only [readPlan, shx, K, P] at hπ
  split_ifs at hπ
  obtain rfl := Except.ok.inj hπ
  obtain ⟨-, -, e₂⟩ := Laying.bind_ok e₂
  obtain ⟨-, -, e₂⟩ := Laying.bind_ok e₂
  refine ⟨full, (congrArg (replies[·.me - 1]!) h.session).symm.trans ((Prod.mk.inj (Except.ok.inj e₂)).2.symm.trans ?_)⟩
  simp only [keyRow, s1, s2, sh, shx, sorted]

end Refine.Freshet.Prepare.Unnamed
