import Refine.ChainLocked.Proof.Chains.Parts
import Refine.Chain.Proof.ListAux
import Refine.Freshet.Proof.Members.Lists
/-! # The tests of this crate are those of freshet -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults)
open Refine.Chain (Listed SignedBy encodeList bitmap chunk)
open Refine.Chain.Coding (bitAt seats listed_chunk listed_shape flat_length listed_of)
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Progress
open Refine.RangeKeys.Spec (cut)
variable {S : Suite} {O : Oracles} {s : Setting} {count : ℕ} {l : Bytes}

theorem be_two (hs : s.Ok) : _root_.Consensus.be 2 s.n = [0] ++ le 1 s.n := by
  have := hs.2
  simp [_root_.Consensus.be, le, Nat.div_eq_of_lt (show s.n < 256 by omega)]
theorem head_eq (hs : s.Ok) (who : List ℕ) : listHead s (who.map (· + 1)) = _root_.Consensus.be 2 s.n ++ bitmap s.n who := by
  rw [be_two hs, listHead]
  congr 1
  refine List.ext_getElem (by simp [bitmap]) fun k _ _ => ?_
  simp [bitmap]
theorem signers_of_listed (hs : s.Ok) {c : _root_.Consensus.Cert} (h : Listed s.n count l c) :
    signers s count l = some (c.map (·.1 + 1)) ∧ ∀ (j : ℕ) x, (c)[j]? = some x → signature s l j = x.2 := by
  refine ⟨?_, fun j x hx => listed_chunk h j x (by rw [List.head?_drop]; exact hx)⟩
  have e : c.map (·.1 + 1) = (c.map (·.1)).map (· + 1) := by simp
  rw [h.2.2.2.2, encodeList, ← head_eq hs, ← e]
  refine signers_head hs ⟨List.pairwise_map.2 (h.2.2.1.imp Nat.succ_lt_succ), fun i hi => ?_⟩ (by rw [List.length_map, h.2.1])
    (listed_shape h).1 (by rw [flat_length fun x hx => (h.2.2.2.1 x hx).2, h.2.1])
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  exact ⟨by omega, (h.2.2.2.1 x hx).1⟩
theorem listed_of_signers (hs : s.Ok) {who : List ℕ} (h : signers s count l = some who) : ∃ c, Listed s.n count l c := by
  rw [signers] at h
  split_ifs at h with c
  obtain ⟨-, len, z, n, many, low⟩ := c
  have bit (i : ℕ) : l[2 + i / 8]!.val.testBit (i % 8) = bitAt l i := by
    rw [bitAt, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  have pad : ∀ i, s.n ≤ i → i < 8 * ((s.n + 7) / 8) → bitAt l i = false := fun i a b => by
    by_contra f
    have := low (i + 1) (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 b, by rw [bit]; simpa using f⟩, rfl⟩)
    omega
  refine listed_of (hs.2.trans (by decide)) len ?_ pad ?_
  · have two : 2 ≤ l.length := by rw [len, Setting.listLen]; omega
    rw [be_two hs, Refine.Chain.take_two l two]
    rw [getElem!_pos l 0 (by omega)] at z
    rw [getElem!_pos l 1 (by omega)] at n
    simp [z, le, ← n]
  · rw [← many, marked, List.length_map, seats]
    refine congrArg _ (List.filter_congr fun i hi => ?_)
    rw [bit]
    by_cases a : i < s.n
    · simp [a]
    · simp [a, pad i (by omega) (List.mem_range.1 hi)]
/-- Both crates read a list alike. -/
theorem listed_iff (hs : s.Ok) (P : ℕ → Bytes → Prop) : (∃ c, Listed s.n count l c ∧ ∀ x ∈ c, P (x.1 + 1) x.2) ↔
    ∃ who, signers s count l = some who ∧ ∀ j < count, P who[j]! (signature s l j) := by
  have place {c : _root_.Consensus.Cert} {j} (hj : j < c.length) : (c.map (·.1 + 1))[j]! = (c)[j].1 + 1 := by
    rw [getElem!_pos (c.map (·.1 + 1)) j (by simpa)]; simp
  refine ⟨fun ⟨c, h, p⟩ => ⟨_, (signers_of_listed hs h).1, fun j hj => ?_⟩, fun ⟨who, h, p⟩ => ?_⟩
  · have hj' : j < c.length := h.2.1 ▸ hj
    rw [place hj', (signers_of_listed hs h).2 j _ (List.getElem?_eq_getElem hj')]
    exact p _ (List.getElem_mem hj')
  · obtain ⟨c, hc⟩ := listed_of_signers hs h
    obtain ⟨e, f⟩ := signers_of_listed hs hc
    obtain rfl := Option.some.inj (h.symm.trans e)
    refine ⟨c, hc, fun x hx => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := p j (hc.2.1 ▸ hj)
    rwa [place hj, f j _ (List.getElem?_eq_getElem hj)] at this

theorem be_wrap (i : ℕ) : be 4 (i + 1 + 2 ^ 32 - 1) = be 4 i := by
  refine congrArg List.reverse (List.map_congr_left fun k hk => Fin.ext ?_)
  have := List.mem_range.1 hk
  simp only [Fin.val_ofNat]
  interval_cases k <;> omega
/-- Both crates test a member's signature alike. -/
theorem signed_iff (same : ∀ pk m σ, S.verify pk (0 :: 0 :: m) σ = O.verify 65 pk (_root_.Nilas.formatted [] m) σ)
    {K : Committee} {d : Digest} {m : Members} (long : ∀ y ∈ K, y.key.length = 1952) (h : members O s K d = some m)
    (b σ : Bytes) (i : ℕ) : SignedBy S K d b i σ ↔ m.Signed O (i + 1) b σ := by
  have h := toOption_ok.1 h
  rw [newMembers] at h
  split_ifs at h
  cases h
  have len : (K.flatMap (·.key)).length / 1952 = K.length := by rw [blocks_length long]; omega
  have key (hi : i < K.length) : keyAt (K.flatMap (·.key)) i = K[i].key := by
    have := cut_blocks (l := K.map (·.key)) (f := id) (m := 1952) (j := i) (by simpa using long) (by simpa)
    rw [List.flatMap_map, getElem!_pos (K.map (·.key)) i (by simpa), List.getElem_map] at this
    exact this
  simp only [SignedBy, Members.Signed, Members.message, len, be_wrap, be_eq, same, Nat.add_sub_cancel]
  exact ⟨fun ⟨y, e, v⟩ => by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨by omega, hi, key hi ▸ v⟩, fun ⟨_, hi, v⟩ => ⟨_, List.getElem?_eq_getElem hi, key hi ▸ v⟩⟩

theorem readCard_iff {x : Bytes} {k a} : readCard s x = .ok (k, a) ↔ readTerms s x 64 = .ok (k.terms, a) ∧ k.terms.Expand ∧ k.tab = x.take 64 := by
  cases e : readTerms s x 64 with
  | error _ => simp [readCard, e, bind, Except.bind]
  | ok y =>
    obtain ⟨τ, b⟩ := y
    simp only [readCard, e, bind, Except.bind, pure, Except.pure]
    split_ifs with ex
    · exact ⟨fun h => by cases h; exact ⟨rfl, ex, rfl⟩, fun ⟨h, _, t⟩ => by cases h; cases k; cases t; rfl⟩
    · exact ⟨nofun, fun ⟨h, f, _⟩ => by cases h; exact absurd f ex⟩
theorem checkCard_iff {m : Members} {x : Bytes} {k} : checkCard O s m count x = .ok k ↔
    ∃ a, readCard s x = .ok (k, a) ∧ m.Check O s (vouchBody m k.tab k.terms) count (x.drop a) := by
  cases e : readCard s x with
  | error _ => simp [checkCard, e, bind, Except.bind]
  | ok y =>
    simp only [checkCard, e, bind, Except.bind, pure, Except.pure]
    split_ifs with c
    · exact ⟨fun h => by cases h; exact ⟨y.2, rfl, c⟩, fun ⟨_, h, _⟩ => by cases h; rfl⟩
    · exact ⟨nofun, fun ⟨_, h, f⟩ => by cases h; exact absurd f c⟩

theorem duties [Lock] (S O) : Duties S O := by
  intro same C m hs hn long hm
  have sign := fun b σ i => signed_iff same long hm b σ i
  refine ⟨fun ht M l poly o hp => ?_, fun e card k => ⟨?_, fun count r hr hk => ?_⟩⟩
  · have len : (C.tab ++ poly).length = C.s.claimLen := by rw [List.length_append, ht, hp]; rfl
    rw [opened_iff, checkClaim, if_neg (by rw [List.length_append, len]; omega), List.take_left' len, List.drop_left' len]
    cases r : readClaim O C.s M (C.tab ++ poly) with
    | error _ => simp [bind, Except.bind]
    | ok c =>
      have both := listed_iff (count := C.s.t) (l := l) hs fun i σ => m.Signed O i (c.body O i) σ
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, exists_eq_left', Prod.mk.injEq, true_and, sign, both]
      cases g : signers C.s C.s.t l with
      | none => simp
      | some who =>
        simp only [Option.some.injEq, exists_eq_left', (signers_some g).2.1]
        split_ifs with a
        · exact ⟨fun h => by rw [h.2], fun h => ⟨a, (Except.ok.inj h).symm⟩⟩
        · exact ⟨fun h => absurd h.1 a, nofun⟩
  · have es : (⟨C.K.length⟩ : Setting) = C.s := by rw [hn]
    have ef : faults C.K.length = C.s.f := by rw [hn]; rfl
    have signs (b x : Bytes) : Signs S C.K C.d b (C.s.f + 1) x ↔ m.Check O C.s b (C.s.f + 1) x := by
      simp only [Signs, hn, sign, listed_iff hs fun i σ => m.Signed O i b σ, Members.Check, Option.mem_def, Nat.lt_succ_self, true_and]
    simp only [keys, Option.bind_eq_bind, Option.bind_eq_some_iff, toOption_ok, vouched_iff, es, ef, hm, signs, checkCard_iff]
    constructor
    · rintro ⟨r, ⟨τ, _, h1, ⟨⟩, -, a, b, -, g, -, i⟩, ⟨y, p⟩, h2, h3⟩
      split_ifs at h3 with w
      cases h3
      obtain ⟨h4, -, t⟩ := readCard_iff.1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (h4.symm.trans h1))
      rw [← t, cut, List.take_of_length_le (by rw [List.length_drop]; omega)] at i
      exact ⟨⟨_, h2, i⟩, a, b⟩
    · rintro ⟨⟨a, h2, i⟩, n, f⟩
      obtain ⟨h4, -, t⟩ := readCard_iff.1 h2
      obtain ⟨who, g, -⟩ := id i
      have len := (signers_some g).2.2.2
      have le := (readTerms_take h4 []).2.1
      rw [List.length_drop] at len
      refine ⟨(a, card.length), ⟨k.terms, m, h4, rfl, hs, n, f, Nat.lt_succ_self _, by dsimp only; omega, le_rfl, ?_⟩,
        (k, a), h2, if_pos rfl⟩
      rwa [← t, cut, List.take_of_length_le (by rw [List.length_drop]; dsimp only; omega)]
  · have es : (⟨C.K.length⟩ : Setting) = C.s := by rw [hn]
    obtain ⟨τ, m', h1, h2, -, -, -, many, g, le, i⟩ := vouched_iff.1 hr
    rw [es] at h1 h2 many g i
    obtain rfl : m' = m := Option.some.inj (h2.symm.trans hm)
    obtain ⟨hk, -⟩ := Option.filter_eq_some_iff.1 hk
    obtain ⟨⟨y, a⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨h4, ex, t⟩ := readCard_iff.1 (toOption_ok.1 hy)
    obtain ⟨low, -, short⟩ := readTerms_take h1 []
    rw [List.append_nil] at short
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (h4.symm.trans short))
    have rest : (card.take r.2).drop r.1 = cut card r.1 (C.s.listLen count) := by rw [cut, List.drop_take, g, Nat.add_sub_cancel_left]
    have whole : card.take r.1 ++ cut card r.1 (C.s.listLen count) = card.take r.2 := by
      rw [← rest, ← List.take_append_drop r.1 (card.take r.2), List.take_take, min_eq_left (by omega), List.drop_append_of_le_length
        (by rw [List.length_take]; omega), List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append]
    have tab : y.tab = card.take 64 := by rw [t, List.take_take, min_eq_left low.le]
    refine checkCard_iff.2 ⟨r.1, readCard_iff.2 ⟨whole ▸ (readTerms_take h1 _).2.2, ex, ?_⟩, ?_⟩
    · rw [tab, List.take_take, min_eq_left (by omega)]
    · rw [rest, tab]
      simp only [Signs, hn, sign] at i
      obtain ⟨who, a, b⟩ := (listed_iff hs fun j σ => m'.Signed O j _ σ).1 i
      exact ⟨who, a, many, b⟩

end Refine.ChainLocked
