import Refine.Freshet.Witness.Honest.Invites
/-! # Dealings are taken and counted -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open Refine.RangeKeys (range_map_get cut_length append_get!)
open Refine.RangeKeys.Spec (Vals cut zeros pack keyIn numbers)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap)
open Refine.Nilas (label byteList)
variable {R : Run}
open Refine.RangeKeys (pack_length)
open Refine.RangeKeys.Honest (cut_left cut_right cut_within)
open Refine.RangeKeys.Bridge (cut_append flatMap_cut)
namespace Greet

theorem drew (h : R.Fair) (I : R.Invites) {i : ℕ} (hi : i ∈ R.S) : Drew R.O R.g (R.drawn i) :=
  ⟨h.ok, rising_mem h.rising hi, h.fits, _, _, _, I.draw i hi⟩
/-- The header begins with two digests, and has one root for each party. -/
theorem header_parts (h : R.Fair) (I : R.Invites) {i : ℕ} (hi : i ∈ R.S) : ∃ names rest,
    R.header i = digestsDig R.O (R.dealing i).digests ++ backDig R.O (R.dealing i).back ++ names ++
      R.g.s.parties.flatMap ((R.drawn i).rootFor R.O R.g) ++ rest ∧ names.length = 64 * R.g.s.n ∧
    (R.g.s.parties.flatMap ((R.drawn i).rootFor R.O R.g)).length = 48 * R.g.s.n ∧ (R.header i).length = R.g.headerLen := by
  have s := (Sharing.drew_facts (drew h I hi)).1
  have hp := rising_mem h.rising hi
  have n1 := (Sharing.parties_cut (g := R.g) (m := 64) (f := fun l => if (R.drawn i).parcel R.O R.g l = [] then zeros 64 else
    parcelDig R.O (R.drawn i).keys.digests[l - 1]! ((R.drawn i).parcel R.O R.g l)) (fun l => by split; exacts [zeros_len _, g_len ..]) hp).1
  have r1 := (Sharing.parties_cut (g := R.g) (m := 48) (f := (R.drawn i).rootFor R.O R.g)
    (fun l => by unfold Drawn.rootFor; dsimp only; split; exacts [zeros_len _, g_len ..]) hp).1
  refine ⟨_, _, rfl, n1, r1, ?_⟩
  rw [Run.header, Drawn.header, Dealing.close]
  simp only [List.length_append, n1, r1, pack_length, (flatMap_cut _ _ fun _ => Sharing.maskedScores_length ..).1, s.lowLen, s.highLen,
    digestsDig, backDig, g_len, Group.headerLen, Group.scoresAt, Group.rootsAt, Group.scores]
theorem once_mem (h : R.Joins) {i : ℕ} (hi : i ∈ R.S) : R.once i ∈ R.O.keygen 87 (fix 32 (R.onceSeed i)) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (h.once i hi)
  rw [Run.once, e]; exact e
theorem seal_mem (h : R.Deals) {i : ℕ} (hi : i ∈ R.S) : (R.sealSig i).getD [] ∈
    R.O.sign 87 (R.once i).2 (Nilas.formatted (label "freshet/deal") (R.digest i)) (fix 32 (R.drawn i).rnd) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (h.sealed i hi)
  rw [e]; exact e

/-- What a reader finds in the front of a dealing. -/
structure Front (R : Run) (i : ℕ) : Prop where
  length : (R.front i).length = R.sh.frontLen R.g
  header : (R.front i).take R.g.headerLen = R.header i
  digests : (R.front i).drop (R.g.headerLen + 7219) = (R.dealing i).digests
  back : cut (R.front i) 64 64 = backDig R.O (R.dealing i).back
  sealed : Sealed R.O R.g R.sid i (R.life i) (R.front i)
  root : ∀ l ∈ R.g.s.parties, cut (R.front i) (R.g.rootsAt + 48 * (l - 1)) 48 = (R.drawn i).rootFor R.O R.g l
theorem front_facts (h : R.Deals) (I : R.Invites) (V : R.Values) {i : ℕ} (hi : i ∈ R.S) : Front R i := by
  obtain ⟨names, rest, e, n1, r1, hl⟩ := header_parts h.toFair I hi
  have o1 := h.std.lengths.once _ _ (once_mem h.toJoins hi)
  have o2 := h.std.lengths.full _ _ _ o1.2 _ (seal_mem h hi)
  have d1 : (digestsDig R.O (R.dealing i).digests).length = 64 := g_len ..
  have d2 : (backDig R.O (R.dealing i).back).length = 64 := g_len ..
  have top : (R.front i).take R.g.headerLen = R.header i := by
    rw [Run.front, List.append_assoc, List.append_assoc, List.take_left' hl]
  have low : (R.front i).drop (R.g.headerLen + 7219) = (R.dealing i).digests :=
    List.drop_left' (by rw [List.length_append, List.length_append, hl, o1.1, o2])
  have key : cut (R.front i) R.g.headerLen 2592 = (R.once i).1 := by
    rw [Run.front, List.append_assoc (_ ++ _), cut_append _ _ _ hl o1.1]
  have sig : cut (R.front i) (R.g.headerLen + 2592) 4627 = (R.sealSig i).getD [] :=
    cut_append _ _ _ (by rw [List.length_append, hl, o1.1]) o2
  refine ⟨?_, top, low, ?_, ⟨?_, by rw [key]; rfl, ?_⟩, fun l hp => ?_⟩
  · simp only [Run.front, List.length_append, hl, o1.1, o2, (V.digests i).1, Shape.frontLen]
  · rw [Run.front, e]
    simp only [List.append_assoc]
    rw [← List.append_assoc, cut_append _ _ _ d1 d2]
  · rw [low, Run.front, e]
    simp only [List.append_assoc]
    exact List.take_left' d1
  · rw [key, sig, top]
    exact h.std.once _ _ (once_mem h.toJoins hi) _ _ _ (seal_mem h hi)
  · have := mem_parties.1 hp
    rw [Run.front, e, List.append_assoc _ rest, List.append_assoc _ (rest ++ _), List.append_assoc _ (rest ++ _ ++ _),
      Sharing.cut_within _ _ _ (by rw [List.length_append, List.length_append, d1, d2, n1, Group.rootsAt]) (by rw [r1]; omega)]
    exact (Sharing.parties_cut (fun l => by unfold Drawn.rootFor; dsimp only; split; exacts [zeros_len _, g_len ..]) hp).2
/-- What a receiver finds in its parcel. -/
theorem parcel_facts (h : R.Deals) (I : R.Invites) {i l : ℕ} (hi : i ∈ R.S) (hl : l ∈ R.rest i) :
    (R.parcel i l).length = R.sh.parcelLen R.g i l ∧ Named R.O (R.front i) l (keyDig R.O (R.ek l i)) (R.parcel i l) ∧
    receive R.O R.g R.sh R.sid i l ((R.front i).take R.g.headerLen) (R.parcel i l) (R.seeds l)[i - 1]! =
      .ok ⟨R.low i l, R.high i l, link R.O R.sid i l (R.secret i l), sieve R.O R.sid i l (R.secret i l)⟩ := by
  have hp := rising_mem h.rising (Run.mem_rest.1 hl).1
  have ct : (R.drawn i).keys.ciphertexts[l - 1]! = (R.capsule i l).1 := (on_at (fun l => (R.capsule i l).1) _ hp).trans (if_pos hl)
  have sc : (R.drawn i).keys.secrets[l - 1]! = R.secret i l := secrets_at i hp
  have dg : (R.drawn i).keys.digests[l - 1]! = keyDig R.O (R.ek l i) := (on_at (fun l => keyDig R.O (R.ek l i)) _ hp).trans (if_pos hl)
  have pc : (R.deal i).parcels[l - 1]! = R.parcel i l := parties_at _ hp
  obtain ⟨-, a, b, c⟩ := passes R.O R.g (R.drawn i) _ _ l (R.seeds l)[i - 1]! h.std.lengths (drew h.toFair I hi)
    ((I.«seal» i hi).trans (if_pos (h.sealed i hi))) hl (by rw [ct, sc]; exact h.decaps i hi l hl)
  rw [pc] at a b c
  rw [dg] at b
  rw [sc] at c
  exact ⟨a, b, c⟩
theorem front_ne {i : ℕ} (f : Front R i) : R.front i ≠ [] := fun e => by
  have := f.length
  rw [e, List.length_nil, Shape.frontLen] at this
  omega

/-! ## The coordinator takes the dealings -/

theorem none_out (n k : ℕ) : (List.replicate n false)[k]! = false := by
  by_cases c : k < n
  · simp [c]
  · exact getElem!_neg _ k (by simpa using c)
theorem kept_step (h : R.Deals) (I : R.Invites) (V : R.Values) {T : List ℕ} {i : ℕ} (hi : i ∈ R.S) (hn : i ∉ T) :
    ((R.checkingOn T).take R.O R.g i (R.front i) (R.dealing i).back).2 = R.checkingOn (T ++ [i]) := by
  have f := front_facts h I V hi
  have hp := rising_mem h.rising hi
  unfold Checking.take
  rw [if_pos ⟨hp, (all_mem h.toFair _ hi).trans_ne (keys_ne h.toFair i), ⟨(on_at _ _ hp).trans (if_neg hn), none_out ..⟩, f.length, (V.back i).1, f.back,
    ((lives_eq h.toFair).2 i hi).symm ▸ f.sealed⟩]
  simp only [Run.checkingOn, ← on_set _ _ hp]
theorem kept_fold (h : R.Deals) (I : R.Invites) (V : R.Values) (L T : List ℕ) (hL : L ⊆ R.S) (nd : (T ++ L).Nodup) :
    L.foldl (fun c i => (c.take R.O R.g i (R.front i) (R.dealing i).back).2) (R.checkingOn T) = R.checkingOn (T ++ L) := by
  induction L generalizing T with
  | nil => rw [List.append_nil]; rfl
  | cons i L ih =>
    rw [List.foldl_cons, kept_step h I V (hL List.mem_cons_self) fun c => (List.nodup_append.1 nd).2.2 i c i List.mem_cons_self rfl,
      ih _ (fun j hj => hL (List.mem_cons_of_mem _ hj)) (by rwa [List.append_assoc]), List.append_assoc]
    rfl

/-! ## A party takes the dealings -/

theorem on_ext {α : Type} {T T' : List ℕ} (e : ∀ j, j ∈ T ↔ j ∈ T') (x : ℕ → α) (z : α) : R.on T x z = R.on T' x z :=
  List.map_congr_left fun l _ => if_congr (e l) rfl rfl
theorem taken_ext {T T' : List ℕ} (e : ∀ j, j ∈ T ↔ j ∈ T') (l : ℕ) : R.taken T l = R.taken T' l := by
  have e' : ∀ j, j ∈ T.filter (· ≠ l) ↔ j ∈ T'.filter (· ≠ l) := fun j => by rw [List.mem_filter, List.mem_filter, e]
  simp only [Run.taken, Run.heldOn, Run.linksOn, on_ext e, on_ext e']
theorem take_step (h : R.Deals) (I : R.Invites) (V : R.Values) {T : List ℕ} {i l : ℕ} (hi : i ∈ R.S) (hl : l ∈ R.S) (hT : l ∈ T) :
    Prod.snd <$> (R.taken T l).take R.O R.g i (R.front i) (R.parcel i l) = .ok (R.taken (T ++ [i]) l) := by
  have hp := rising_mem h.rising hi
  have v : (R.taken T l).verdicts[i - 1]! = if i ∈ T then 0 else 1 := on_at (fun _ => 0) 1 hp
  unfold Dealt.take
  dsimp only
  rw [show (R.taken T l).session.on R.g = .ok () from if_pos rfl]
  dsimp only [bind, Except.bind]
  rw [if_neg (not_not.2 hp)]
  by_cases c : i ∈ T
  · rw [if_pos fun d => by rw [v, if_pos c] at d; exact absurd d.1 (by decide),
      taken_ext (T := T ++ [i]) (T' := T) fun j => by rw [List.mem_append, List.mem_singleton]; exact ⟨fun d => d.elim id (· ▸ c), .inl⟩]
    rfl
  have ne : l ≠ i := fun e => c (e ▸ hT)
  have f := front_facts h I V hi
  obtain ⟨p1, p2, p3⟩ := parcel_facts h I hi (Run.mem_rest.2 ⟨hl, ne⟩)
  have life : (R.taken T l).lives[i - 1]! = R.life i := ((on_at (fun j => cut R.lives (64 * (j - 1)) 64) _ hp).trans
    (if_pos (Run.mem_rest.2 ⟨hi, ne.symm⟩))).trans ((lives_eq h.toFair).2 i hi)
  rw [if_neg (not_not.2 ⟨v.trans (if_neg c), f.length, p1, ((keys_eq l).2 i hp ne.symm).symm ▸ p2, life ▸ f.sealed⟩),
    show receive R.O R.g (R.taken T l).session.shape (R.taken T l).session.sid i (R.taken T l).session.me _ _ (R.taken T l).seeds[i - 1]! = _
      from p3, f.digests, f.header]
  have fl : (T ++ [i]).filter (· ≠ l) = T.filter (· ≠ l) ++ [i] := by
    rw [List.filter_append, List.filter_cons_of_pos (by simpa using ne.symm)]; rfl
  simp only [Run.taken, Run.heldOn, Run.linksOn, fl, ← on_set _ _ hp]
  rfl
theorem take_fold (h : R.Deals) (I : R.Invites) (V : R.Values) {l : ℕ} (hl : l ∈ R.S) (L T : List ℕ) (hL : L ⊆ R.S) (hT : l ∈ T) :
    L.foldlM (fun x i => Prod.snd <$> x.take R.O R.g i (R.front i) (R.parcel i l)) (R.taken T l) = .ok (R.taken (T ++ L) l) := by
  induction L generalizing T with
  | nil => rw [List.append_nil]; rfl
  | cons i L ih =>
    rw [List.foldlM_cons, take_step h I V (hL List.mem_cons_self) hl hT]
    exact (ih _ (fun j hj => hL (List.mem_cons_of_mem _ hj)) (List.mem_append_left _ hT)).trans (by rw [List.append_assoc]; rfl)

/-! ## Verdicts and the count -/

theorem no_complaint (k : ℕ) : R.verdicts[k]! ≠ (2 : Fin 256) := by
  by_cases c : k < R.g.s.n
  · have := on_at (R := R) (T := R.S) (fun _ => (0 : Fin 256)) 1 (l := k + 1) (mem_parties.2 ⟨by omega, c⟩)
    rw [Nat.add_sub_cancel] at this
    rw [Run.verdicts, this]
    split <;> decide
  · rw [getElem!_neg R.verdicts k (by rwa [Run.verdicts, on_length])]; decide
theorem numbers_list {S : List ℕ} (h : ∀ j ∈ S, j ≤ 128) : numbers (byteList S) = S := by
  rw [numbers, byteList, List.map_map]
  exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (by have := h j hj; omega)).trans (List.map_id _)
theorem xor_twice (a b : Fin 256) : a ^^^ (a ^^^ b) = b := by
  have e (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.isLt y.isLt)
  exact Fin.ext (by rw [e, e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
theorem listed_twice (O : Oracles) (sid : Bytes) (i a : ℕ) (m : Bytes) {op : Bytes} (h : op.length = 48) :
    listed O sid i a m (listed O sid i a m op) = op :=
  List.ext_getElem (by simp [listed, g_len, h]) fun k _ _ => by simp only [listed, List.getElem_zipWith, xor_twice]
end Greet
open Greet

theorem checks (h : R.Deals) (_ : R.Greets) (I : R.Invites) (V : R.Values) : R.Checks := by
  have fr : ∀ i ∈ R.S, R.checking.fronts[i - 1]! = R.front i := fun i hi => on_mem h.rising _ _ hi
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.toFair.sizes
  refine ⟨?_, fun i hi l hl ne => ?_, fun l hl => ?_, fun l => ?_, fun l => ?_, ?_, fun l hl => ?_, fun i hi => ⟨?_, fun a ha => ?_, fun l hl => ?_⟩⟩
  · have := kept_fold h I V R.S [] (fun _ c => c) (rising_nodup h.rising)
    rwa [show R.checkingOn [] = R.opened by simp only [Run.checkingOn, on_nil]; rfl] at this
  · obtain ⟨p1, p2, -⟩ := parcel_facts h I hi (Run.mem_rest.2 ⟨hl, ne⟩)
    have k : R.checking.keys[l - 1]! = R.keys l := all_mem h.toFair _ hl
    refine ⟨rising_mem h.rising hi, rising_mem h.rising hl, ne.symm, (fr i hi).trans_ne (front_ne (front_facts h I V hi)),
      k.trans_ne (keys_ne h.toFair l), p1, ?_⟩
    rw [fr i hi, k, (keys_eq l).2 i (rising_mem h.rising hi) ne.symm]
    exact p2
  · rw [take_fold h I V hl R.S [l] (fun _ c => c) List.mem_cons_self,
      taken_ext (T' := R.S) fun j => by rw [List.mem_append, List.mem_singleton]; exact ⟨fun d => d.elim (· ▸ hl) id, .inr⟩]
  · refine Prod.ext rfl (List.append_right_eq_self.2 (List.flatMap_eq_nil_iff.2 fun k _ => if_neg (no_complaint k)))
  · unfold Checking.judge
    dsimp only
    rw [List.filter_eq_nil_iff.2 fun i _ => by simpa using no_complaint (i - 1)]
    split <;> rfl
  · have P : (R.g.s.parties.filter fun i => decide (R.checking.fronts[i - 1]! ≠ [])) = R.S := filter_eq h.rising fun i hi => by
      rw [decide_eq_true_iff]
      exact ⟨fun c => by_contra fun d => c ((on_at _ _ hi).trans (if_neg d)), fun c => (fr i c).trans_ne (front_ne (front_facts h I V c))⟩
    unfold Checking.count
    dsimp only
    rw [P, if_neg (by omega), List.flatMap_congr (g := R.digest) fun i hi => by rw [fr i hi, (front_facts h I V hi).header]; rfl]
    rfl
  · have S : numbers (R.dealReq.drop 32) = R.S := by
      rw [Run.dealReq, List.drop_left' h.salt]
      exact numbers_list fun j hj => (h.rising.2 j hj).2.trans s5
    have full : ¬ ∃ i ∈ R.S, (R.checked l).held.low[i - 1]! = [] := fun ⟨i, hi, e⟩ => by
      have := (V.curve i).1 l
      rw [← on_mem h.rising (R.low · l) [] hi, show (R.on R.S (R.low · l) [])[i - 1]! = [] from e, List.length_nil, Shape.low] at this
      omega
    unfold Checked.echo
    rw [show (R.checked l).session.on R.g = .ok () from if_pos rfl]
    dsimp only [bind, Except.bind]
    rw [S, if_neg (by rw [Run.dealReq, List.length_append, h.salt]; omega),
      if_neg (not_or.2 ⟨by omega, not_or.2 ⟨not_not.2 h.rising, full⟩⟩),
      List.flatMap_congr (f := fun i => (R.checked l).held.headers[i - 1]!) (g := R.digest)
        fun i hi => on_mem h.rising R.digest (zeros 64) hi]
    rfl
  · rw [Counted.digests, show R.counted.dealt.fronts[i - 1]! = _ from fr i hi, (front_facts h I V hi).digests]
  · have bk : R.counted.dealt.backs[i - 1]! = (R.dealing i).back := on_mem h.rising (fun i => (R.dealing i).back) _ hi
    obtain ⟨b1, b2⟩ := (V.back i).2 a ha
    refine ⟨by rw [Counted.body, bk]; exact b1, fun c => ?_⟩
    rw [Counted.opening, bk, show cut (R.dealing i).back (R.counted.dealt.shape.listedAt R.g a) 48 = _ from (b2 c).1]
    exact listed_twice _ _ _ _ _ (b2 c).2
  · have hp := rising_mem h.rising hl
    rw [(front_facts h I V hi).root l hp, Drawn.rootFor, if_neg fun c => ?_, show (R.drawn i).keys.secrets[l - 1]! = _ from secrets_at i hp]
    · rfl
    · have hr : l ∈ R.rest i := Run.mem_rest.2 ⟨hl, c.2⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.std.kem (R.seeds l)[i - 1]! (R.coin i l)).2
      have := (h.std.lengths.encaps _ _ y hy).1
      have ct : (R.drawn i).keys.ciphertexts[l - 1]! = y.1 := ((on_at (fun l => (R.capsule i l).1) _ hp).trans (if_pos hr)).trans
        (by rw [Run.capsule, Run.ek, hy]; rfl)
      rw [← ct, c.1] at this
      cases this

end Refine.Freshet.Prepare.Honest
