import Refine.RangeKeys.Proof.Honest.Plan
/-! # Rounds 4 and 5 of an honest run -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
open Refine.Nilas (label first byteList bodyBytes padBytes)

/-! ## Pieces of strings -/
namespace Pieces
variable {α : Type}
theorem cut_left (a b : List α) {p n : ℕ} (h : p + n ≤ a.length) : cut (a ++ b) p n = cut a p n := by
  rw [cut, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem cut_right (a b : List α) {m : ℕ} (h : a.length = m) (p n : ℕ) : cut (a ++ b) (m + p) n = cut b p n := by
  rw [cut, cut, ← List.drop_drop, List.drop_left' h]
theorem length_upto (f : ℕ → List α) (l : ℕ) : ((List.range' 1 l).flatMap f).length = ∑ j ∈ Finset.Ico 1 (l + 1), (f j).length := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range'_1_concat, List.flatMap_append, List.length_append, ih, Finset.sum_Ico_succ_top (Nat.le_add_left 1 l),
      List.flatMap_singleton, Nat.add_comm 1 l]
/-- The piece of party l lies after the pieces of the parties before it. -/
theorem cut_piece (f : ℕ → List α) {n l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ n) :
    cut ((List.range' 1 n).flatMap f) (∑ j ∈ Finset.Ico 1 l, (f j).length) (f l).length = f l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
  rw [← List.range'_append_1, List.range'_succ, List.flatMap_append, List.flatMap_cons, ← List.append_assoc, Nat.add_comm 1 k]
  exact cut_append _ _ _ (length_upto f k) rfl
theorem length_range (f : ℕ → List α) (l : ℕ) : ((List.range l).flatMap f).length = ∑ j ∈ Finset.range l, (f j).length := by
  induction l with
  | zero => simp
  | succ l ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ, List.flatMap_singleton]
theorem cut_range (f : ℕ → List α) {n a : ℕ} (h : a < n) :
    cut ((List.range n).flatMap f) (∑ j ∈ Finset.range a, (f j).length) (f a).length = f a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a + 1 + m := ⟨n - a - 1, by omega⟩
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  exact cut_append _ _ _ (length_range f a) rfl
theorem numbers_byteList {S : List ℕ} (h : ∀ i ∈ S, i < 256) : numbers (byteList S) = S := by
  rw [numbers, byteList, List.map_map]
  exact (List.map_congr_left fun i hi => Nat.mod_eq_of_lt (h i hi)).trans (List.map_id S)
end Pieces
open Pieces

variable {R : Run}
theorem body_zero (g : Group) (sh : Shape) : bodyAt g sh 0 = g.headerLen + 7219 + 64 * sh.lots g := by
  simp [bodyAt, cmsAt, Shape.bodyAt, Shape.keyLots]
theorem digest_length (O : Oracles) (s : String) (x : Bytes) : (dig O s x).length = 64 := by simp [dig, first]

/-! ## The parts of a dealing -/
section
variable (h : R.Deals) (G : R.Greets) (I : R.Invites) {i l : ℕ} (hi : i ∈ R.S)
include h hi
theorem seal_parts : (R.once i).pub.length = 2592 ∧ (got (R.sealSign i)).length = 4627 ∧ R.O.verify 87 (R.once i).pub
    (Nilas.formatted (label "range-keys/deal") (headerDig R.O R.sid i (R.header i))) (got (R.sealSign i)) = true := by
  have e := h.toJoins.once_ok hi
  have s := got_ok (h.sealed i hi)
  generalize got (R.sealSign i) = σ at s ⊢
  unfold oneTime at e
  split at e
  swap; · cases e
  next k hk =>
  have e : R.once i = ⟨87, k.1, k.2⟩ := (Except.ok.inj e).symm
  rw [Run.sealSign, e, Identity.sign] at s
  rw [e]
  split at s
  swap; · cases s
  next σ' hs =>
  obtain rfl : σ' = σ := Except.ok.inj s
  obtain ⟨a, b⟩ := h.std.lengths.once _ k hk
  exact ⟨a, h.std.lengths.full _ _ _ b _ hs, h.std.once _ k hk _ _ _ hs⟩
include I
theorem sent_length (hl : l ∈ R.g.parties) : ((R.dealing i).sent R.O R.g R.sid i l).length =
    if l ∈ R.rest i then parcelLen R.g R.sh i l else 0 := by
  have s := I.sealed i hi l hl
  have r0 := (rows_facts h.ok (I.draws i hi)).2 0 (by omega)
  by_cases c : l ∈ R.rest i
  · rw [if_pos c] at s ⊢
    rw [Dealing.sent, if_neg (fun e => by rw [e] at s; cases s.1), parcel, parcelLen]
    split
    · exact s.1
    · simp only [subVals, pointsAt, blend, stream, vals, r0, List.length_append, s.1, pack_length, List.length_zipWith,
        List.length_map, List.length_range, min_self, Shape.values]
  · rw [if_neg c] at s ⊢
    rw [Dealing.sent, if_pos s]; rfl
/-- The dealing as its parts, with their lengths. -/
theorem parts_of : ∃ sl, R.dealMsg i = R.header i ++ sl ++ (R.dealing i).cms ++ (R.dealing i).bodies ++
      R.g.parties.flatMap ((R.dealing i).sent R.O R.g R.sid i) ∧ (R.header i).length = R.g.headerLen ∧ sl.length = 7219 ∧
    (R.dealing i).cms.length = 64 * R.sh.lots R.g ∧ (R.dealing i).bodies.length = R.sh.bodyAt R.g (R.sh.lots R.g) ∧
    Sealed R.O R.sid i (R.life i) (R.header i) sl := by
  obtain ⟨a, b, c⟩ := seal_parts h hi
  obtain ⟨d, e⟩ := lots_lengths h.ok (I.draws i hi)
  refine ⟨(R.once i).pub ++ got (R.sealSign i), by simp only [Run.dealMsg, List.append_assoc], header_length h.ok (I.draws i hi),
    by rw [List.length_append, a, b], d, e, ?_⟩
  rw [Sealed, List.take_left' a, List.drop_left' a]
  exact ⟨rfl, c⟩
theorem take_header : (R.dealMsg i).take R.g.headerLen = R.header i := by
  obtain ⟨sl, e, a, -⟩ := parts_of h I hi
  simp only [e, List.append_assoc]; exact List.take_left' a
theorem sealed_msg : Sealed R.O R.sid i (R.life i) ((R.dealMsg i).take R.g.headerLen) (cut (R.dealMsg i) R.g.headerLen 7219) := by
  rw [take_header h I hi]
  obtain ⟨sl, e, a, b, -, -, s⟩ := parts_of h I hi
  rw [e, List.append_assoc _ (R.dealing i).cms, List.append_assoc (_ ++ sl), cut_append _ _ _ a b]
  exact s
theorem msg_length : (R.dealMsg i).length = bodyAt R.g R.sh (R.sh.lots R.g) +
    (R.g.parties.flatMap ((R.dealing i).sent R.O R.g R.sid i)).length := by
  obtain ⟨sl, e, a, b, c, d, -⟩ := parts_of h I hi
  simp only [e, List.length_append, a, b, c, d, bodyAt, cmsAt]
theorem take_bodies : ∃ p, (R.dealMsg i).take (bodyAt R.g R.sh (R.sh.lots R.g)) = p ++ (R.dealing i).cms ++ (R.dealing i).bodies ∧
    p.length = cmsAt R.g := by
  obtain ⟨sl, e, a, b, c, d, -⟩ := parts_of h I hi
  refine ⟨R.header i ++ sl, ?_, by rw [List.length_append, a, b, cmsAt]⟩
  rw [e]; exact List.take_left' (by simp only [List.length_append, a, b, c, d, bodyAt, cmsAt])
theorem shown_length (hl : l ∈ R.rest i) :
    (shownTo R.O R.g (R.joined i) (R.dealing i) (R.dealMsg i) l).length = shownLen R.g R.sh i l := by
  have m := msg_length h I hi
  have s := sent_length h I hi (rising_mem h.rising (Run.mem_rest.1 hl).1)
  rw [if_pos hl] at s
  have b := body_zero R.g R.sh
  show ((R.dealMsg i).take (bodyAt R.g R.sh 0) ++ (R.dealing i).sent R.O R.g R.sid i l).length = _
  rw [List.length_append, s, List.length_take, min_eq_left (by rw [m, b]; simp only [bodyAt, cmsAt]; omega), b, shownLen]
include G
theorem ends_at {m : ℕ} (hm : m ≤ R.g.n) : (R.opened.ends R.g i)[m]! = bodyAt R.g R.sh (R.sh.lots R.g) +
    ∑ j ∈ Finset.Ico 1 (m + 1), ((R.dealing i).sent R.O R.g R.sid i j).length := by
  rw [Opened.ends, range_map_get _ (by omega), ← Finset.Ico_add_one_right_eq_Icc]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  have hj : j ∈ R.g.parties := mem_parties.2 (by have := Finset.mem_Ico.1 hj; omega)
  have n := (group_sizes h.ok).1
  rw [sent_length h I hi hj]
  refine if_congr ?_ rfl rfl
  rw [show R.opened.keys = R.all R.keys from rfl, fill_at _ hj, Run.mem_rest]
  by_cases c : j ∈ R.S
  · have : R.keys j ≠ [] := fun e => by have := (G.keys j).1; rw [e] at this; simp at this; omega
    simp [c, this]
  · simp [c]
theorem ends_step (hl : l ∈ R.g.parties) : (R.opened.ends R.g i)[l]! =
    (R.opened.ends R.g i)[l - 1]! + ((R.dealing i).sent R.O R.g R.sid i l).length := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  rw [ends_at h G I hi b, ends_at h G I hi (by omega), Finset.sum_Ico_succ_top a, Nat.sub_add_cancel a, Nat.add_assoc]
theorem ends_lt (hl : l ∈ R.g.parties) : (R.opened.ends R.g i)[l - 1]! < (R.opened.ends R.g i)[l]! ↔ l ∈ R.rest i := by
  rw [ends_step h G I hi hl, sent_length h I hi hl]
  by_cases c : l ∈ R.rest i
  · simp only [c, if_true, iff_true, parcelLen]; split <;> omega
  · simp [c]
theorem between_msg (hl : l ∈ R.g.parties) : between (R.dealMsg i) (R.opened.ends R.g i) l = (R.dealing i).sent R.O R.g R.sid i l := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  obtain ⟨sl, e, p1, p2, p3, p4, -⟩ := parts_of h I hi
  rw [between, ends_step h G I hi hl, Nat.add_sub_cancel_left, ends_at h G I hi (by omega), Nat.sub_add_cancel a, e,
    cut_right _ _ (by simp only [List.length_append, p1, p2, p3, p4, bodyAt, cmsAt])]
  exact cut_piece _ a b
theorem cutUp_msg : R.opened.cutUp R.O R.g i (R.dealMsg i) = R.opened.ends R.g i := by
  have hp := rising_mem h.rising hi
  obtain ⟨sl, e, p1, p2, p3, p4, -⟩ := parts_of h I hi
  have n := (group_sizes h.ok).1
  have b0 := body_zero R.g R.sh
  have e0 := ends_at h G I hi (Nat.zero_le _)
  rw [Finset.Ico_self, Finset.sum_empty, Nat.add_zero] at e0
  have hl : 128 + 64 * R.g.n ≤ R.g.headerLen := Nat.le_add_right ..
  have fr : ∃ t, R.dealMsg i = (R.dealing i).front R.O R.g R.sid i ++ t := by
    rw [e, Run.header, Dealing.header]; simp only [List.append_assoc]; exact ⟨_, rfl⟩
  obtain ⟨t, et⟩ := fr
  refine if_pos ⟨?_, ?_, fun l hl lt => ?_, ?_, ?_, ?_⟩
  · rw [show R.opened.keys = R.all R.keys from rfl, fill_at _ hp, if_pos hi]
    exact fun e => by have := (G.keys i).1; rw [e] at this; simp at this; omega
  · rw [ends_at h G I hi le_rfl, msg_length h I hi, Group.parties, length_upto]
  · have c := (ends_lt h G I hi hl).1 lt
    obtain ⟨a, b⟩ := mem_parties.1 hl
    have s := I.sealed i hi l hl
    rw [if_pos c] at s
    rw [between_msg h G I hi hl, show R.opened.keys = R.all R.keys from rfl, fill_at _ hl, if_pos (Run.mem_rest.1 c).1,
      (G.keys l).2 i hp (Run.mem_rest.1 c).2.symm, ← s.2, et, cut_left _ _ (by rw [front_length]; omega), Dealing.front,
      cut_right _ _ (by rw [List.length_append, digest_length, digest_length]),
      cut_flatMap (fun j _ => by split; exacts [List.length_replicate, digest_length ..]) (by rw [parties_length]; omega),
      show R.g.parties[l - 1]! = l by simpa using parties_at id hl, if_neg fun z => by rw [z] at s; cases s.1]
  · show _ = dig R.O _ (cut (R.dealMsg i) (cmsAt R.g) (bodyAt R.g R.sh 0 - cmsAt R.g))
    rw [show cut (R.dealMsg i) (cmsAt R.g) (bodyAt R.g R.sh 0 - cmsAt R.g) = (R.dealing i).cms by
      rw [e, List.append_assoc (_ ++ (R.dealing i).cms)]
      exact cut_append _ _ _ (by rw [List.length_append, p1, p2, cmsAt]) (by rw [p3, b0, cmsAt]; omega), et, Dealing.front,
      List.append_assoc, List.append_assoc]
    exact List.take_left' (digest_length ..)
  · show _ = dig R.O _ (cut (R.dealMsg i) (bodyAt R.g R.sh 0) ((R.opened.ends R.g i)[0]! - bodyAt R.g R.sh 0))
    rw [show cut (R.dealMsg i) (bodyAt R.g R.sh 0) ((R.opened.ends R.g i)[0]! - bodyAt R.g R.sh 0) = (R.dealing i).bodies by
      rw [e]
      exact cut_append _ _ _ (by simp only [List.length_append, p1, p2, p3, b0]) (by
        rw [p4, e0, b0]; simp only [bodyAt, cmsAt]; omega), et, Dealing.front, List.append_assoc (_ ++ _)]
    exact cut_append _ _ _ (digest_length ..) (digest_length ..)
  · show Sealed R.O R.sid i (cut R.lives _ _) _ _
    rw [G.lives.2 i hi]; exact sealed_msg h I hi
end

/-! ## The coordinator's check -/
theorem none_late (i l : ℕ) : ¬ R.checking.apart[R.checking.slot i l]! ≠ [] := by
  rw [not_not, show R.checking.apart = .replicate (R.g.n * R.g.n) [] from rfl]
  by_cases c : R.checking.slot i l < R.g.n * R.g.n
  · rw [getElem!_pos _ _ (by simpa using c)]; simp
  · rw [getElem!_neg _ _ (by simpa using c)]; rfl
section
variable (h : R.Deals) (G : R.Greets) (I : R.Invites) {i l : ℕ}
include h G I
theorem shows_iff (hi : i ∈ R.g.parties) (hl : l ∈ R.S) : R.checking.Shows i l ↔ i ∈ R.rest l := by
  rw [Checking.Shows, or_iff_left (none_late i l), Checking.Holds, show R.checking.places[i - 1]! = _ from parties_at _ hi]
  by_cases c : i ∈ R.S
  · rw [if_pos c, ends_lt h G I c (rising_mem h.rising hl), Run.mem_rest, Run.mem_rest]
    exact ⟨fun x => ⟨c, x.2.2.symm⟩, fun x => ⟨by simp [Opened.ends], hl, x.2.symm⟩⟩
  · rw [if_neg c, Run.mem_rest]
    exact ⟨fun x => absurd rfl x.1, fun x => absurd x.1 c⟩
theorem cuts : (R.opened.check R.O R.g (R.all R.dealMsg)).1 = R.checking ∧
    ∀ l ∈ R.S, (R.opened.check R.O R.g (R.all R.dealMsg)).2[l - 1]! = R.shows l := by
  have e : (R.g.parties.map fun i => R.opened.cutUp R.O R.g i (R.all R.dealMsg)[i - 1]!) =
      R.g.parties.map fun i => if i ∈ R.S then R.opened.ends R.g i else [] := List.map_congr_left fun i hi => by
    rw [fill_at _ hi]
    split
    · exact cutUp_msg h G I ‹_›
    · exact if_neg fun c => c.1 (by rw [show R.opened.keys = R.all R.keys from rfl, fill_at _ hi, if_neg ‹_›])
  unfold Opened.check
  dsimp only
  rw [e]
  refine ⟨rfl, fun l hl => ?_⟩
  rw [parties_at _ (rising_mem h.rising hl), Run.shows]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => if_congr (shows_iff h G I hi hl) rfl rfl)
    (List.flatMap_congr fun i hi => ?_)
  by_cases c : i ∈ R.rest l
  · have s := (Run.mem_rest.1 c).1
    rw [if_pos c]
    refine (if_pos ((shows_iff h G I hi hl).2 c)).trans ?_
    rw [Checking.parcel]
    erw [if_pos (((shows_iff h G I hi hl).2 c).2.resolve_right (none_late i l))]
    dsimp only
    rw [parties_at _ hi, if_pos s, fill_at _ hi, if_pos s, between_msg h G I s (rising_mem h.rising hl)]
    rfl
  · rw [if_neg c]; exact if_neg fun x => c ((shows_iff h G I hi hl).1 x)

/-! ## A party's check -/
omit h G I in
theorem flags_iff (hi : i ∈ R.g.parties) : (R.dealt l).Flags (R.shows l) i ↔ i ∈ R.rest l := by
  obtain ⟨a, b⟩ := mem_parties.1 hi
  rw [Dealt.Flags, Run.shows, append_get!, if_pos (by rw [List.length_map, parties_length]; omega), parties_at _ hi]
  show i ≠ l ∧ _ ↔ _
  by_cases c : i ∈ R.rest l
  · simp [c, (Run.mem_rest.1 c).2]
  · simp [c]
omit G in
theorem place_eq (hl : l ∈ R.S) {m : ℕ} (hm : m ≤ R.g.n + 1) : (R.dealt l).place R.g (R.shows l) m = R.g.n + ∑ j ∈ Finset.Ico 1 m,
    (if j ∈ R.rest l then shownTo R.O R.g (R.joined j) (R.dealing j) (R.dealMsg j) l else []).length := by
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  have hj : j ∈ R.g.parties := mem_parties.2 (by have := Finset.mem_Ico.1 hj; omega)
  by_cases c : j ∈ R.rest l
  · obtain ⟨a, b⟩ := Run.mem_rest.1 c
    rw [if_pos c, if_pos ((flags_iff hj).2 c), shown_length h I a (Run.mem_rest.2 ⟨hl, b.symm⟩)]; rfl
  · rw [if_neg c, if_neg fun x => c ((flags_iff hj).1 x)]; rfl
theorem verdicts_eq (hi : i ∈ R.g.parties) (hl : l ∈ R.S) : (R.dealt l).verdicts R.O R.g (R.shows l) i =
    if i ∈ R.rest l then .good (R.pts i l) (tagKey R.O R.sid i l (R.secret i l)) (R.dealing i).cms (headerDig R.O R.sid i (R.header i))
    else .missing := by
  by_cases c : i ∈ R.rest l
  swap; · rw [if_neg c]; exact if_neg fun x => c ((flags_iff hi).1 x)
  obtain ⟨a, b⟩ := mem_parties.1 hi
  obtain ⟨s, ne⟩ := Run.mem_rest.1 c
  have c' : l ∈ R.rest i := Run.mem_rest.2 ⟨hl, ne.symm⟩
  have hp := rising_mem h.rising hl
  have k := I.sealed i s l hp
  rw [if_pos c'] at k
  have pc := cut_piece (fun j => if j ∈ R.rest l then shownTo R.O R.g (R.joined j) (R.dealing j) (R.dealMsg j) l else []) a b
  simp only [if_pos c, shown_length h I s c'] at pc
  have d := I.deal i s
  rw [if_pos (h.sealed i s)] at d
  have p := passes R.O R.g (R.joined i) _ _ _ _ _ _ h.ok h.fits hi d _ (I.of i s) (R.dealt l) hp rfl rfl k.1 (msg_length h I s)
    (by
      show Sealed R.O R.sid i (R.g.parties.map fun m => if m ∈ R.rest l then cut R.lives (64 * (m - 1)) 64 else zeros 64)[i - 1]! _ _
      rw [parties_at _ hi, if_pos c, G.lives.2 i s]; exact sealed_msg h I s)
    (((G.keys l).2 i hi ne).trans k.2.symm) (h.decaps i s l c')
  rw [take_header h I s] at p
  rw [if_pos c, Dealt.verdicts, if_pos ((flags_iff hi).2 c), place_eq h I hl (by omega)]
  refine Eq.trans (congrArg _ ?_) p
  rw [Run.shows, cut_right _ _ (by rw [List.length_map, parties_length])]
  exact pc
omit h G I in
theorem own_at {α : Type} [Inhabited α] (x : α) (y : ℕ → α) (hl : l ∈ R.g.parties) (hi : i ∈ R.g.parties) (s : l ∈ R.S)
    (c : i ∉ R.rest l) : ((List.replicate R.g.n x).set (l - 1) (y l))[i - 1]! = if i ∈ R.S then y i else x := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  obtain ⟨p, q⟩ := mem_parties.1 hi
  rw [get_set! _ _ _ _ (by rw [List.length_replicate]; omega)]
  by_cases e : i = l
  · rw [e, if_pos rfl, if_pos s]
  · rw [if_neg (by omega), if_neg fun z => c (Run.mem_rest.2 ⟨z, e⟩), getElem!_pos _ _ (by rw [List.length_replicate]; omega),
      List.getElem_replicate]
omit h G I in
theorem settle_eq (hp : l ∈ R.g.parties) (hl : l ∈ R.S) {W : ℕ → Verdict} (V : ∀ i ∈ R.g.parties, W i = if i ∈ R.rest l then
      .good (R.pts i l) (tagKey R.O R.sid i l (R.secret i l)) (R.dealing i).cms (headerDig R.O R.sid i (R.header i)) else .missing) :
    (R.dealt l).settle R.g W = (⟨R.session l, R.held l⟩, R.verdicts) := by
  have good {α : Type} [Inhabited α] {old : List α} {new : Vals → Bytes → Bytes → Bytes → α} {F : ℕ → α}
      (h1 : ∀ i ∈ R.rest l, new (R.pts i l) (tagKey R.O R.sid i l (R.secret i l)) (R.dealing i).cms
        (headerDig R.O R.sid i (R.header i)) = F i) (h2 : ∀ i ∈ R.g.parties, i ∉ R.rest l → old[i - 1]! = F i) :
      withGood R.g W old new = R.g.parties.map F := List.map_congr_left fun i hi => by
    rw [V i hi]
    by_cases c : i ∈ R.rest l
    · rw [if_pos c]; exact h1 i c
    · rw [if_neg c]; exact h2 i hi c
  have e1 : withGood R.g W (R.dealt l).session.links.back (fun _ key _ _ => key) = (R.links l).back :=
    good (fun i c => (if_pos c).symm) fun i hi c => (parties_at _ hi).trans (if_neg c).symm
  have e2 : withGood R.g W (R.dealt l).session.links.heard (fun _ _ _ _ => true) = (R.links l).heard :=
    good (fun i c => (decide_eq_true c).symm) fun i hi c => by
      obtain ⟨p, q⟩ := mem_parties.1 hi
      show (List.replicate R.g.n false)[i - 1]! = _
      rw [getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate, decide_eq_false c]
  have e3 : withGood R.g W (R.dealt l).held.points (fun v _ _ _ => v) = (R.held l).points :=
    good (fun i c => (if_pos (Run.mem_rest.1 c).1).symm) fun i hi c => own_at [] (R.pts · l) hp hi hl c
  have e4 : withGood R.g W (R.dealt l).held.digests (fun _ _ c _ => c) = (R.held l).digests :=
    good (fun i c => (if_pos (Run.mem_rest.1 c).1).symm) fun i hi c => own_at [] (fun i => (R.dealing i).cms) hp hi hl c
  have e5 : withGood R.g W (R.dealt l).held.headers (fun _ _ _ h => h) = (R.held l).headers :=
    good (fun i c => (if_pos (Run.mem_rest.1 c).1).symm) fun i hi c =>
      own_at (zeros 64) (fun i => headerDig R.O R.sid i (R.header i)) hp hi hl c
  unfold Dealt.settle
  dsimp only
  rw [e1, e2, e3, e4, e5, List.flatMap_eq_nil_iff.2 fun i hi => by
    rw [V i hi]; by_cases c : i ∈ R.rest l <;> simp only [c, if_true, if_false], List.append_nil]
  refine Prod.ext rfl (List.map_congr_left fun i hi => ?_)
  show (if i = l then _ else _) = _
  rw [V i hi]
  by_cases e : i = l
  · rw [if_pos e, if_pos (e ▸ hl)]
  · rw [if_neg e]
    by_cases s : i ∈ R.S
    · rw [if_pos (Run.mem_rest.2 ⟨s, e⟩), if_pos s]
    · rw [if_neg fun c => s (Run.mem_rest.1 c).1, if_neg s]
theorem check_eq (hl : l ∈ R.S) : (R.dealt l).check R.O R.g (R.shows l) = .ok (⟨R.session l, R.held l⟩, R.verdicts) := by
  have hp := rising_mem h.rising hl
  have fl : R.g.Flagged (R.shows l) := ⟨by rw [Run.shows, List.length_append, List.length_map, parties_length]; omega, fun j hj => by
    rw [Run.shows, append_get!, if_pos (by rw [List.length_map, parties_length]; omega), show j = j + 1 - 1 from rfl,
      parties_at _ (mem_parties.2 ⟨by omega, hj⟩)]
    split <;> decide⟩
  have pl : (R.dealt l).place R.g (R.shows l) (R.g.n + 1) = (R.shows l).length := by
    rw [place_eq h I hl le_rfl, Run.shows, List.length_append, List.length_map, parties_length, Group.parties, length_upto]
  rw [Dealt.check, show (R.dealt l).session.on R.g = .ok () from if_pos rfl, settle_eq hp hl fun i hi => verdicts_eq h G I hi hl]
  exact if_neg (not_or.2 ⟨not_not.2 fl, not_not.2 pl⟩)

/-! ## The count and its echo -/
omit G in
theorem count_eq : R.checking.count R.O R.g (R.all fun _ => R.verdicts) [] R.salt = .ok (R.counted, R.dealReq) := by
  have zero : ∀ l ∈ R.g.parties, R.g.parties.filter (fun i => ((R.all fun _ => R.verdicts)[l - 1]!)[i - 1]! = 2) = [] := fun l hl =>
    List.filter_eq_nil_iff.2 fun i hi => by
      rw [fill_at _ hl, decide_eq_true_eq]
      split
      · rw [Run.verdicts, parties_at _ hi]; split <;> decide
      · show ¬ (default : Fin 256) = 2; decide
  have none : ∀ l ∈ R.g.parties, complaints R.g (R.all fun _ => R.verdicts)[l - 1]! = [] := fun l hl => by
    simp only [complaints, zero l hl, List.zipIdx_nil, List.map_nil, ite_self]
  have pl : ∀ i ∈ R.g.parties, R.checking.places[i - 1]! = if i ∈ R.S then R.opened.ends R.g i else [] := fun i hi => parties_at _ hi
  have sz := h.toJoins.toFair.sizes
  have heard : (R.g.parties.filter fun l => Whole R.g (R.all fun _ => R.verdicts)[l - 1]!) = R.S := filter_eq h.rising fun l hl => by
    rw [decide_eq_true_eq, Whole, zero l hl, fill_at _ hl]
    split <;> simp [*, Run.verdicts, parties_length]
    omega
  unfold Checking.count
  dsimp only
  rw [heard, if_neg (not_lt.2 h.quorum), filter_eq h.rising (T := R.S) fun i hi => ?_, List.filter_eq_nil_iff.2 fun i hi => ?_, if_neg (by omega)]
  · refine congrArg Except.ok (Prod.ext ?_ rfl)
    show Spec.Counted.mk _ _ _ _ _ = Spec.Counted.mk _ _ _ _ _
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      split
      · next s =>
        rw [pl i hi, if_pos s, show R.checking.replies = R.all R.dealMsg from rfl, fill_at _ hi, if_pos s, Opened.ends,
          range_map_get _ (Nat.succ_pos _)]
        simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, Nat.add_zero]; rfl
      · rfl
    · refine congrArg (fun x => dig R.O _ (_ ++ x)) (List.flatMap_congr fun i s => ?_)
      rw [show R.checking.replies = R.all R.dealMsg from rfl, fill_at _ (rising_mem h.rising s), if_pos s, take_header h I s]
      rfl
  · rw [decide_eq_true_eq]
    rintro (⟨l, hl, e, he, -⟩ | ⟨e, he, -⟩)
    · rw [none l hl] at he; cases he
    · rw [none i hi] at he; cases he
  · obtain ⟨p, q⟩ := mem_parties.1 hi
    rw [decide_eq_true_eq, pl i hi]
    refine ⟨fun x => not_not.1 fun s => x.1 (if_neg s), fun s => ⟨by simp [s, Opened.ends], ?_, ?_, List.not_mem_nil⟩⟩
    · show (List.replicate R.g.n false)[i - 1]! = _
      rw [getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    · rintro ⟨l, hl, e, he, -⟩
      rw [none l hl] at he; cases he
omit G in
theorem parts_eq (hi : i ∈ R.S) {a : ℕ} (ha : a < R.sh.lots R.g) :
    R.counted.cm R.g i a = (R.lot i a).cm ∧ R.counted.body R.g i a = (R.lot i a).body := by
  obtain ⟨p, e, hp⟩ := take_bodies h I hi
  obtain ⟨c, d⟩ := lots_lengths h.ok (I.draws i hi)
  have dl : R.counted.dealings[i - 1]! = p ++ (R.dealing i).cms ++ (R.dealing i).bodies := by
    rw [← e]; exact (fill_at _ (rising_mem h.rising hi)).trans (if_pos hi)
  have len : ∀ m, (R.lot i m).body.length = R.sh.bodyAt R.g (m + 1) - R.sh.bodyAt R.g m ∧
      R.sh.bodyAt R.g m ≤ R.sh.bodyAt R.g (m + 1) := fun m => by
    rw [Run.lot, (form_lengths h.ok ..).2.2.2]
    unfold Shape.bodyAt
    split_ifs with x y y
    · omega
    · rw [show R.sh.keyLots = m + 1 by omega]; simp [Nat.mul_succ]
    · omega
    · rw [show m + 1 - R.sh.keyLots = m - R.sh.keyLots + 1 by omega, Nat.mul_succ]; omega
  have pre : ∀ m, ∑ j ∈ Finset.range m, (R.lot i j).body.length = R.sh.bodyAt R.g m := fun m => by
    induction m with
    | zero => simp [Shape.bodyAt, Shape.keyLots]
    | succ m ih => rw [Finset.sum_range_succ, ih]; have := len m; omega
  refine ⟨?_, ?_⟩
  · rw [Counted.cm, dl, List.append_assoc, cut_right _ _ hp, cut_left _ _ (by rw [c]; omega)]
    exact (I.values i hi a ha).2
  · rw [Counted.body, dl]
    show cut _ (bodyAt R.g R.sh a) (bodyAt R.g R.sh (a + 1) - bodyAt R.g R.sh a) = _
    rw [bodyAt, bodyAt, Nat.add_sub_add_left, cut_right _ _ (by rw [List.length_append, hp, c]), ← (len a).1, ← pre a,
      Dealing.bodies, I.lots i hi, List.flatMap_map]
    exact cut_range (fun j => (R.lot i j).body) ha
omit G in
theorem echo_eq : Checked.echo R.O R.g ⟨R.session l, R.held l⟩ R.dealReq = .ok (R.echoed l, (R.links l).echo R.O R.deal) := by
  have sz := h.toJoins.toFair.sizes
  have S : numbers (R.dealReq.drop 32) = R.S := by
    rw [Run.dealReq, List.drop_left' h.salt]
    exact numbers_byteList fun i hi => by have := (h.rising.2 i hi).2; omega
  have d : dig R.O "range-keys/deal" (R.sid ++ R.dealReq ++ R.S.flatMap fun i => (R.held l).headers[i - 1]!) = R.deal := by
    rw [Run.deal, Run.dealReq, ← List.append_assoc R.sid]
    exact congrArg (fun x => dig R.O _ (_ ++ x)) (List.flatMap_congr fun i s =>
      (parties_at _ (rising_mem h.rising s)).trans (if_pos s))
  unfold Checked.echo
  rw [show (R.session l).on R.g = .ok () from if_pos rfl]
  simp only [S, bind, Except.bind]
  rw [if_neg (by rw [Run.dealReq, List.length_append, h.salt]; omega), if_neg (not_or.2 ⟨by omega, not_or.2 ⟨not_not.2 h.rising, ?_⟩⟩)]
  · exact congrArg (fun x => Except.ok (DealEchoed.mk (R.session l) (R.held l) R.S x, (R.links l).echo R.O x)) d
  · rintro ⟨i, s, e⟩
    have := (I.curve i s).1 l
    rw [Run.held, parties_at _ (rising_mem h.rising s), if_pos s] at e
    rw [e] at this
    simp [Shape.values] at this

theorem checks : R.Checks :=
  ⟨⟨(cuts h G I).1, (cuts h G I).2, if_neg (by
    rw [(cuts h G I).1, Run.checking, List.filter_map, List.length_map, filter_eq h.rising fun i _ => by
      by_cases c : i ∈ R.S <;> simp [c, Opened.ends]]
    exact not_lt.2 h.quorum)⟩, fun _ hl => check_eq h G I hl, count_eq h I, fun _ hi _ ha => parts_eq h I hi ha, fun _ _ => echo_eq h I⟩
end

end Refine.RangeKeys.Honest
