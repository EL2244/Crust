import Refine.OwnKeys.Proof.Raw
/-! # At the bytes of cSHAKE256 the parties read the hash functions of the crate -/
noncomputable section
namespace Refine.OwnKeys.Raw
open Aeneas Aeneas.Std Result Rust Classical Common Fips204.Keccak
open OwnKeysHash
variable {N : ℕ}

/-! ## The sampler -/
theorem kept_eq (f : Stream) (i m : ℕ) : kept f i m = ((List.range (2 * m)).map (cand f i)).filter (· < 3329) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [kept_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append,
      List.map_append, List.append_assoc, List.filter_append]
    congr 2
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, cand, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) % 2 = 1 by omega, show 2 * m / 2 = m by omega, show 2 * m % 2 = 0 by omega, if_true, one_ne_zero, if_false]
theorem filter_range (c : ℕ → ℕ) (K : ℕ) : ((List.range K).map c).filter (· < 3329) =
    (List.range (Nat.count (c · < 3329) K)).map fun e => c (Nat.nth (c · < 3329) e) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.filter_append, ih, Nat.count_succ]
    split <;> rename_i h
    · rw [List.range_succ, List.map_append]
      simp [h, Nat.nth_count (p := (c · < 3329)) h]
    · simp [h]
variable {h : Shape} {t : Block} {G : Stream} (e : Ends h t) (same : ∀ j < 2 ^ 16, stream t j = G j)
include e same
theorem draws {i : ℕ} (hi : i < h.n) : OwnKeysHash.Draws G (h.a + 3 * start (keeps (stream t) h.a) i)
    ((h.out (stream t)).2.1 i) (h.a + 3 * start (keeps (stream t) h.a) (i + 1)) := by
  have L := lasts t h.a
  have top : start (keeps (stream t) h.a) (i + 1) ≤ start (keeps (stream t) h.a) h.n := start_mono hi
  unfold Ends Shape.mid at e
  have out (x : Fin 21) : ((h.out (stream t)).2.1 i x).val = cand (stream t) h.a (place (keeps (stream t) h.a) i x) :=
    ZMod.val_cast_of_lt (place_kept L ..)
  simp only [place] at out
  rw [start] at top ⊢
  generalize start (keeps (stream t) h.a) i = s at *
  let c k := cand (stream t) h.a (2 * s + k)
  have inf : {k | c k < 3329}.Infinite := L (2 * s)
  change ∀ x : Fin 21, _ = c (Nat.nth (c · < 3329) x) at out
  change s + Nat.nth (c · < 3329) 20 / 2 + 1 ≤ _ at top
  change OwnKeysHash.Draws _ _ _ (h.a + 3 * (s + Nat.nth (c · < 3329) 20 / 2 + 1))
  have k (m : ℕ) (hm : m ≤ Nat.nth (c · < 3329) 20 / 2 + 1) : kept G (h.a + 3 * s) m =
      (List.range (Nat.count (c · < 3329) (2 * m))).map fun e => c (Nat.nth (c · < 3329) e) := by
    rw [kept_eq, ← filter_range]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have := List.mem_range.1 hj
    simp only [c, cand, show (2 * s + j) / 2 = s + j / 2 by omega, show (2 * s + j) % 2 = j % 2 by omega,
      show h.a + 3 * (s + j / 2) = h.a + 3 * s + 3 * (j / 2) by omega]
    rw [same _ (by omega), same _ (by omega), same _ (by omega)]
  have c20 := Nat.count_nth_of_infinite inf 20
  have c21 := Nat.count_nth_succ_of_infinite inf 20
  refine ⟨Nat.nth (c · < 3329) 20 / 2, ?_, ?_, by omega⟩
  · rw [k _ (by omega), List.length_map, List.length_range]
    exact Nat.lt_succ_of_le ((Nat.count_monotone _ (by omega)).trans c20.le)
  · have : 21 ≤ Nat.count (c · < 3329) (2 * (Nat.nth (c · < 3329) 20 / 2 + 1)) :=
      c21.ge.trans (Nat.count_monotone _ (by omega))
    rw [k _ le_rfl, ← List.map_take, List.take_range, min_eq_left this]
    simp only [out]
    exact List.ext_getElem (by simp) fun _ _ _ => by rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
theorem draws_first (hn : 0 < h.n) : ∃ i, OwnKeysHash.Draws G h.a ((h.out (stream t)).2.1 0) i := ⟨_, draws e same hn⟩
theorem drawsAll : ∀ (d i : ℕ), i + d = h.n → DrawsAll G (h.a + 3 * start (keeps (stream t) h.a) i)
    (List.ofFn fun j : Fin d => (h.out (stream t)).2.1 (i + j)) (h.mid (stream t))
  | 0, i, hi => by rw [show i = h.n from hi]; rfl
  | d + 1, i, hi => by
    rw [List.ofFn_succ]
    refine ⟨_, draws e same (by omega), ?_⟩
    simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using drawsAll d (i + 1) (by omega)
omit e same

/-! ## The strings of an input are a point -/
theorem encode_le {a : Bytes} (h : a.length < 2 ^ 61) : (encodeString a).length ≤ 2 ^ 62 := by
  have : (Nat.digits 256 (8 * a.length)).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by omega)
  rw [encodeString, leftEncode_eq, List.length_append, List.length_cons, List.length_map, tail_length]; omega
theorem flat_le : ∀ l : List Bytes, (∀ a ∈ l, a.length < 2 ^ 61) → (l.flatMap encodeString).length ≤ l.length * 2 ^ 62
  | [], _ => by simp
  | a :: l, h => by
    have := encode_le (h a (by simp)); have := flat_le l fun b hb => h b (by simp [hb])
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem has_point {cx : Long} (y : Ask N) (h : (y.input cx).Short) : ∃ x, At cx y x := by
  generalize hx : y.input cx = x at h
  have a : x.parts.2.length ≤ 7 := by cases x <;> simp [Input.parts]
  have b : (strings x.parts.1 x.parts.2).1.length ≤ 2 ^ 65 := by
    cases x <;> exact le_trans (b := 64) (by simp only [Input.parts, strings]; decide) (by norm_num)
  have := flat_le _ (short_parts h)
  exact ⟨⟨strings x.parts.1 x.parts.2, b, by show (List.flatMap ..).length ≤ _; omega⟩, hx ▸ h, by rw [hx]⟩

theorem real (hN : N ≤ 128) (k : MlKem) (cx : Long) : Real (N := N) k cx := by
  intro K valid g r hk hr
  have see (y : Ask N) (h : (y.input cx).Short) : ∃ t, Ends y.shape t ∧ (∀ j < 2 ^ 16, stream t j = (y.input cx).stream j) ∧
      look (read cx g r) y = y.reply (y.shape.out (stream t)) := by
    obtain ⟨x, hx⟩ := has_point y h
    refine ⟨_, (r x).2 hN y hx, fun j hj => ?_, look_at g r hx⟩
    rw [stream, dif_pos hj, hr, ← hx.2]; rfl
  have num {i : U64} {j : Fin N} (h : i.val = j) : i = number j := UScalar.eq_of_val_eq (h.trans (number_val hN j).symm)
  have word {n : Usize} {w : Array U8 n} {G f : Stream} {i m : ℕ} (hm : n.val = m) (h : bytes w.val = Mldsa.read G i m)
      (s : ∀ j < m, f j = G (i + j)) : w = arr n fun j => f j := by
    subst hm
    exact array_iff.1 (by rw [h, bytes_arr]; exact congrArg List.ofFn (funext fun j : Fin n.val => (s j j.2).symm))
  obtain ⟨-, d2, d3, d4, -, -, d7⟩ := digests_refine
  obtain ⟨v1, v2, v3⟩ := values_refine
  refine ⟨⟨hk.keygen, hk.key, hk.encaps, hk.decaps, fun i j w h => ?_, fun s i j w h => ?_, fun d l a σ hl ha => ?_,
    fun d l w v i j c κ hl h => ?_, fun a σ n ha hn => ?_⟩, fun d l M fresh hl => ?_, fun root c i j h => ?_⟩
  · obtain ⟨t, -, s, e⟩ := see (.announce (j, w)) trivial
    obtain ⟨y, e', hy⟩ := WP.spec_imp_exists (d3 cx (number j) w)
    exact num h ▸ e'.trans (congrArg ok ((word (m := 32) rfl hy fun j hj => by rw [Nat.zero_add]; exact s j (by omega)).trans e.symm))
  · obtain ⟨t, -, s', e⟩ := see (.seed (s, j, w)) trivial
    obtain ⟨y, e', hy⟩ := WP.spec_imp_exists (d4 cx s (number j) w)
    exact num h ▸ e'.trans (congrArg ok ((word (m := 64) rfl hy fun j hj => by rw [Nat.zero_add]; exact s' j (by omega)).trans e.symm))
  · obtain ⟨t, -, s, e⟩ := see (.mask ((d, l), σ)) hl
    obtain ⟨⟨p, v⟩, e', hp, hv⟩ := WP.spec_imp_exists (d7 d l a σ hl ha)
    exact e'.trans (congrArg ok ((Prod.ext (word (m := 32) rfl hp fun j hj => by rw [Nat.zero_add]; exact s j (by omega))
      (word (f := fun j => stream t (32 + j)) (m := 64) rfl hv fun j hj => s _ (by omega))).trans e.symm))
  · obtain ⟨t, en, s, e⟩ := see (.wrap (((d, l), w, v), j, c, κ)) hl
    obtain ⟨p, dr⟩ := draws_first en s Nat.one_pos
    obtain ⟨⟨a, y⟩, e', ha, hy⟩ := WP.spec_imp_exists (v2 d l w v (number j) c κ _ p hl dr)
    have e : (read cx g r).1.wrap _ = _ := e
    refine ⟨a, num h ▸ e'.trans (congrArg (fun z => ok (a, z)) ?_), by rw [e]; exact ha⟩
    exact (word (m := 32) rfl hy fun j hj => by rw [Nat.zero_add]; exact s j (by omega)).trans (congrArg Prod.snd e).symm
  · obtain ⟨t, en, s, e⟩ := see (.expand σ) trivial
    obtain ⟨⟨c, m⟩, e', hc, hm⟩ := WP.spec_imp_exists
      (v3 cx a σ n _ _ (by omega) ha (List.length_ofFn.trans hn.symm) (drawsAll en s N 0 (Nat.zero_add N)))
    have lc : c.val.length = N := hc.length_eq.trans List.length_ofFn
    have lm : m.val.length = N := by simpa [hn] using congrArg List.length hm
    have e : (read cx g r).1.expand σ = _ := e
    refine ⟨c, m, e', lc, List.ext_getElem (by simpa using lm) fun i h1 h2 => ?_, fun j => ?_⟩
    · have : bytes m.val[i].val = Mldsa.read (Input.expand cx σ).stream
          ((Ask.expand σ : Ask N).shape.mid (stream t) + 32 * i) 32 := by
        simpa [List.getElem?_eq_getElem h1, show i < n.val by omega] using congrArg (·[i]?) hm
      rw [List.getElem_ofFn]
      refine .trans ?_ (congrFun (congrArg Prod.snd e) _).symm
      refine word (f := fun j => stream t ((Ask.expand σ : Ask N).shape.mid (stream t) + (32 * i + j))) (m := 32) rfl this fun j hj => ?_
      have : (Ask.expand σ : Ask N).shape.mid (stream t) + 32 * N ≤ 2 ^ 16 := en
      rw [← Nat.add_assoc]; exact s _ (by omega)
    · rw [getElem!_pos c.val j.val (by omega), e]
      simpa [Ask.reply] using (List.forall₂_iff_get.1 hc).2 j (by omega) (by simp)
  · obtain ⟨t, en, s, e⟩ := see (.secret ((d, l), M, fresh)) hl
    obtain ⟨p, dr⟩ := draws_first en s Nat.one_pos
    obtain ⟨a, e', ha⟩ := WP.spec_imp_exists (v1 d l M fresh _ p hl dr)
    have e : (read cx g r).2.secret _ = _ := e
    exact ⟨a, e', by rw [e]; exact ha⟩
  · obtain ⟨t, -, s, e⟩ := see (.release (root, c, j)) trivial
    obtain ⟨y, e', hy⟩ := WP.spec_imp_exists (d2 root c (number j))
    exact num h ▸ e'.trans (congrArg ok ((word (m := 32) rfl hy fun j hj => by rw [Nat.zero_add]; exact s j (by omega)).trans e.symm))
end Refine.OwnKeys.Raw
