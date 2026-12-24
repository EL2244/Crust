import Aggregate.Counted.Statement.MoreLayers
import Aggregate.Counted.Proof.Planted.TwoLayer
import Aggregate.RingForm.Witness
import Aggregate.RingForm.Main
import Aggregate.High.Main
/-! # The ring form and the form near category 3 fit the counted claims -/
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Aggregate.Planted.More
open Classical Common Cost Form Digest.Family Forgers Layers
open Fips204 (real Bound)
open Aggregate.Iop (Word Lv)
open Aggregate.Iop.Compile (Cell)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr SName)
open Aggregate.Iop.Fields (K)
open Cost.Data (code)

/-! ## The forms with another extractor -/
theorem fails_with {T : Iop.Compile.Sorts} {St : Type} (X : Outer.Check T St) (e) {c bad} {clash : (Cell T → Option T.Val) → Prop}
    (F : X.plain.Fails c bad) (he : ∀ R D x π, ¬ clash D → e R D x π = X.extract R D x π) (hb : ∀ R D, clash D → bad R D) :
    ({ X with extract := e } : Outer.Check T St).plain.Fails c bad := ⟨F.1, fun x π R D h1 h2 h3 => by
  by_cases k : clash D
  exacts [hb R D k, F.2 x π R D h1 h2 fun u => h3 (show X.rel x (e R D x π) from he R D x π k ▸ u)]⟩
theorem high_extracts (F : High.Fixed) (e) (he : ∀ R D x π, ¬ (High.gameAt F).system.sys.ST D → e R D x π = (High.core F).extract R D x π) :
    (Outer.Check.keyed { High.core F with extract := e } Flat3.cv).system.Extracts High.error := by
  have h := Outer.Proof.compile Flat3.Srt _ (High.gameAt F) _ _ { High.core F with extract := e } Flat3.cv 2047 (High.rules_at F)
    ⟨by simp [Flat3.numsOf], by simp [Flat3.numsOf],
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide)), le_rfl⟩
    (fails_with (High.core F) e (High.fails F) he fun _ _ k => .inr k)
  exact fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [High.error, Flat3.numsOf, show Flat3.Frame.hw = 6 from rfl]; ring))
theorem ring_indices (o : RingForm.Sub) :
    ((Finset.range (RingForm.kOf o.cls)).biUnion fun c => (o.entry c).indices o.shape).card ≤ 8 * o.bytes.length := by
  have k : RingForm.kOf o.cls ≤ 4 := by generalize o.cls = c; revert c; decide +kernel
  obtain ⟨L, one⟩ : ∃ L, ∀ c, ((o.entry c).indices o.shape).card ≤ 8 * (min L (o.bytes.length - (1 + c * L)) - 1) := ⟨_, fun c =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by
      rw [Finset.card_range, List.length_tail, List.length_take, List.length_drop]))⟩
  refine (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 k))).trans
    (Finset.card_biUnion_le.trans ?_)
  have := one 0; have := one 1; have := one 2; have := one 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; omega
theorem ring_calls (F x) : ((RingForm.Outer.system F).verify x ()).Calls (fun _ => true) 1692 :=
  have h := calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) (RingForm.Outer.calls_check F x) fun _ => trivial
  ⟨by simp, fun u => ⟨h.1, fun _ => Outer.calls_via _ (h.2 u)⟩⟩
theorem high_calls (F x) : ((High.engine F).verify x).Calls (fun _ => true) 2048 :=
  ⟨show 1 ≤ 2048 by decide, fun u => ⟨show 1 ≤ 2047 by decide, fun _ => Outer.calls_via _ (High.verify_calls u)⟩⟩
theorem class_mem {b kd} (h : Iop.CompileOuter.kindOf b = some kd) : ∃ x ∈ Iop.Levels.classes, x.2 = kd := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  exact ⟨(b.val, kd), by rw [e]; simp, rfl⟩

/-! ## The ring form -/
instance : Inj (RP (ring 4096)) := inferInstanceAs (Inj (Fin 4096 → ZMod Digest.P))
instance : Inj (RP (shown 1024)) := inferInstanceAs (Inj (Fin 4096 → ZMod Digest.P))
theorem size_ringed (x : RP (ring 4096)) : (code x).size ≤ 4096 * 48 + 1 := size_fn size_residue x
theorem size_shown (x : RP (shown 1024)) : (code x).size ≤ 4096 * 48 + 1 := size_fn size_residue x
theorem ring_fits (i) : (ringLayer i).Fits (2 ^ 20) 1692 (2 ^ 25) (2 ^ 13) where
  codes := ⟨Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Handed), Inj.out (α := Lst ⊕ SName)⟩
  short := ⟨short_le (α := Fin 110 → Word) size_words (by decide +kernel), short_le (α := Fin 8 → Fin 256) size_string (by decide +kernel),
    short_le (α := Draws 8600) (size_fn size_draw) (by decide +kernel), short_le (α := Fin 56 → Fin 256) size_string (by decide +kernel),
    Inj.out (α := Option (Fin 8 → Word) × Cell Reader.Srt)⟩
  values := ⟨fun v => (size_words (n := 110) v).trans (by decide), fun v => (size_string (n := 56) v).trans (by decide)⟩
  keys := keys_short _
  signed := signed_short _
  calls _ _ _ := calls_map _ (ring_calls _ _)
  cells _ _ _ := calls_none (fun x => decide_eq_false (Nat.not_lt.2 (size_plain x))) _
  pairs := fun ⟨l, σ, sh, cl, by'⟩ => by
    have hl := kept_le (Expands i.v 16320 l) l
    have whole : (code l).size + (code cl).size + (code by').size + 2 ≤ (code (l, σ, sh, cl, by')).size := by
      simp only [size_pair]; omega
    change (List.map _ (RingForm.Sub.pairs _)).length ≤ (code (l, σ, sh, cl, by')).size ∧
      ∀ e ∈ List.map _ (RingForm.Sub.pairs _), (code (e : Bytes × Bytes)).size ≤ 2 * (code (l, σ, sh, cl, by')).size + 1
    have key := key_part (if Expands i.v 16320 l then l else [])
    rcases cl with ls | m
    · have part : (code ls).size ≤ (code (.inl ls : List (List (ℕ × Bytes)) ⊕ Bytes)).size := by change _ ≤ _ + (code ls).size + 1; omega
      refine ⟨(List.length_map _).trans_le ((flat_le ls).trans (by omega)), fun e he => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨l', h1, h2⟩ := List.mem_flatten.1 hx
      have a := part_le h1; have b := part_le h2; have := key x.1
      change (code x.1).size + (code x.2).size + 1 ≤ _ at b
      change (code (((if Expands i.v 16320 l then l else []).map Prod.fst).getD x.1 [])).size + (code x.2).size + 1 ≤ _; omega
    · have part : (code m).size ≤ (code (.inr m : List (List (ℕ × Bytes)) ⊕ Bytes)).size := by change _ ≤ _ + (code m).size + 1; omega
      refine ⟨?_, fun e he => ?_⟩
      · refine (List.length_map _).trans_le ((List.length_map _).trans_le ((Finset.length_sort _).trans_le ((ring_indices _).trans ?_)))
        have := size_bytes by'
        change 8 * (if Expands i.v 16320 l then by' else []).length ≤ _
        split_ifs
        · omega
        · simp
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        have := key j
        change (code (((if Expands i.v 16320 l then l else []).map Prod.fst).getD j [])).size + (code m).size + 1 ≤ _; omega
  named := fun ⟨l, σ, sh, cl, by'⟩ => by
    have : (if Expands i.v 16320 l then l else []).length ≤ 16320 := by split_ifs with h; exacts [h.1, Nat.zero_le _]
    exact Nat.succ_le_succ ((List.length_map _).trans_le ((List.length_map _).trans_le this))
  placed _ _ := rfl
theorem ring_ends (F₀ R D x) : Ends (RingForm.Outer.extract (RingForm.closed F₀ Outer.koetter) R D x) := by
  have small : ∀ x ∈ Iop.Levels.classes, ∀ l ∈ x.2.levels.head?, x.2.mu - l.k + l.k ≤ 22 := by decide +kernel
  exact elim_all (P := Ends) _ ends_zero fun r => ends_getD fun w hw => by
    obtain ⟨kd, h1, h2⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨lv, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨z, hz, rfl⟩ := class_mem h1
    exact ends_ext _ _ _ _ _ (small z hz lv h3)
open Iop.CompileOuter Iop.KeyLists Reader RingForm.Outer in
theorem ring_extracts (i : Ringed) (hi : i.Good) : i.form.proof.Extracts Outer.error := by
  have f := fails_by (RingForm.Outer.fails i.fixed (fid_pinned i.F₀ _) (extOk_pinned i.F₀ (X i.F₀) RingForm.Outer.koetterServes))
    (fun _ _ k => .inr (clash_of rfl rfl k)) hi
  have h := Outer.Proof.compile Srt _ (oracle i.fixed (X i.fixed)) _ _ _ cv 1691 (pinned_rules
    (word_uniform Nw i.fixed.e i.fixed.e4 i.fixed.Ms (X i.fixed).len)
    (word_ok Nw i.fixed.e i.fixed.e4 i.fixed.Ms (X i.fixed).len (RingForm.Outer.fits i.fixed))) (nums_ok 241) f
  exact fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [Outer.error, nums]; ring))
theorem ring_of (hF : Forger) (hT : Tester) (hP : Plays) : RingBound := And.intro
  (fun ⟨F₀, e, _, _⟩ h => by
    obtain rfl : e = (RingForm.Outer.core (RingForm.closed F₀ Outer.koetter)).extract := h
    exact ⟨⟨fun _ _ _ _ _ => rfl, fun R D x _ => ring_ends F₀ R D x⟩, rfl⟩) <|
  three_of hF hT hP (by decide) ring_fits
    (fun i => ⟨⟨short_le (α := Fin 1 → Secret (ring 4096)) (size_fn (size_fn size_coins)) (by decide +kernel),
      short_le (α := (Fin 1 → (Fin 1 → RP (ring 4096)) × (Fin 1 → Coins (ring 4096) 6)) × Draws 8600)
        (size_both (size_fn (size_both (size_fn size_ringed) (size_fn size_coins))) (size_fn size_draw)) (by decide +kernel),
      short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel)⟩, Inj.out (α := Bytes × Bytes),
      fun z T log => forged_le z.2.1 _ fun _ => signatureOf_length _ _ _⟩)
    (fun i r => ⟨⟨short_le (α := Fin 1 → Secret (ring 4096)) (size_fn (size_fn size_coins)) (by decide +kernel),
      short_le (α := (Fin 1 → Fin 1 → Coins (ring 4096) 6 × RP (ring 4096)) × Draws 8600)
        (size_both (size_fn (size_fn (size_both size_coins size_ringed))) (size_fn size_draw)) (by decide +kernel),
      short_le (α := Fin 1 → (Fin 1 → RP (ring 4096)) × RP (ring 4096)) (size_fn (size_both (size_fn size_ringed) size_ringed))
        (by decide +kernel)⟩, Inj.out (α := Prop), fun z T log => (Small.out (α := Prop) _).trans (by omega)⟩)
    (fun _ => size_table) (fun i hi _ _ _ _ => undo (keyed_ends hi.2 _ _))
    fun i hi U n B h =>
      have c := Streams.carries RingForm.source Addr
      have hl : Lazy.Local (F := i.form) RingForm.named :=
        local_of (RingForm.form i.fixed i.b Built.onRequest) i.form.proof id (RingForm.form_local _ _ _)
      ((Lazy.Proof.bounds (F := i.form) (names := RingForm.named) B c.2.2.2.1 (fun test => (c.2.2.2.2 test).1) n Outer.error hl h).1
        Iop.KeyLists.addr fun _ _ => rfl).1 (ring_extracts i hi)
theorem ring_priced (h : RingBound) : RingPriced :=
  priced_of h.2 (fun _ g => g.1) (by decide) (by decide) fun _ => show 16321 ≤ 16385 by decide

/-! ## The form near category 3 -/
theorem size_wide (x : Option (Fin 8 → Word) × Cell Flat3.Srt) : (code x).size ≤ 2 ^ 25 := by
  obtain ⟨o, c⟩ := x
  cases c with
  | leaf t i r => exact size_plain (o, .leaf t i r)
  | keys l => exact size_plain (o, .keys l)
  | round c i v m => exact size_plain (o, .round c i v m)
  | node p l r =>
    have := size_maybe (b := 8 * 66 + 1) o fun f _ => size_words f
    have := size_fin (k := 8) le_rfl p.tree; have := size_fin (k := 8) le_rfl p.height; have := size_fin (k := 32) le_rfl p.index
    have := size_words (n := 6) l; have := size_words (n := 6) r
    have : (code (1 : ℕ)).size ≤ 2 := by decide
    rw [size_pair]
    change _ + (code ((1 : ℕ), p.tree, p.height, p.index, (l : Fin 6 → Word), (r : Fin 6 → Word))).size + 1 ≤ _
    simp only [size_pair]; omega
theorem high_fits (i) : (highLayer i).Fits (2 ^ 20) 2048 (2 ^ 25) (2 ^ 14) where
  codes := ⟨Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Bytes),
    Inj.out (α := Lst × Iop.KeyLists.Salt × Words Reader.Nw × Bytes × Bytes), Inj.out (α := Lst)⟩
  short := ⟨short_le (α := Fin 216 → Word) size_words (by decide +kernel), short_le (α := Fin 8 → Fin 256) size_string (by decide +kernel),
    short_le (α := Draws 8600) (size_fn size_draw) (by decide +kernel), short_le (α := Fin 56 → Fin 256) size_string (by decide +kernel),
    Inj.out (α := Option (Fin 8 → Word) × Cell Flat3.Srt)⟩
  values := ⟨fun v => (size_words (n := 216) v).trans (by decide), fun v => (size_string (n := 56) v).trans (by decide)⟩
  keys := keys_short _
  signed := signed_short _
  calls _ _ _ := calls_map _ (high_calls _ _)
  cells _ _ _ := calls_none (fun x => decide_eq_false (Nat.not_lt.2 (size_wide x))) _
  pairs := fun ⟨l, σ, sh, m, by'⟩ => by
    have hl := kept_le (Expands i.v 1024 l) l
    have whole : (code l).size + (code m).size + (code by').size + 2 ≤ (code (l, σ, sh, m, by')).size := by
      simp only [size_pair]; omega
    change (List.map _ (Finset.sort (High.Claim.signers _) _)).length ≤ (code (l, σ, sh, m, by')).size ∧
      ∀ e ∈ List.map _ (Finset.sort (High.Claim.signers _) _), (code (e : Bytes × Bytes)).size ≤ 2 * (code (l, σ, sh, m, by')).size + 1
    refine ⟨?_, fun e he => ?_⟩
    · refine (List.length_map _).trans_le ((Finset.length_sort _).trans_le ?_)
      have len : (if Expands i.v 1024 l then by' else []).length ≤ by'.length := by split_ifs <;> simp
      refine (Finset.card_le_card (t := Finset.range (8 * by'.length)) fun j hj => Finset.mem_range.2 (by_contra fun e => ?_)).trans ?_
      · have := (Finset.mem_filter.1 hj).2
        change ((if Expands i.v 1024 l then by' else []).getD (1 + j / 8) 0).val.testBit _ = true at this
        rw [List.getD_eq_default _ _ (by omega)] at this
        simp at this
      · have := size_bytes by'
        rw [Finset.card_range]; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      have := key_part (if Expands i.v 1024 l then l else []) j
      change (code (((if Expands i.v 1024 l then l else []).map Prod.fst).getD j [])).size + (code m).size + 1 ≤ _; omega
  named := fun ⟨l, σ, sh, m, by'⟩ => by
    have : (if Expands i.v 1024 l then l else []).length ≤ 1024 := by split_ifs with h; exacts [h.1, Nat.zero_le _]
    exact Nat.succ_le_succ ((List.length_map _).trans_le ((List.length_map _).trans_le this))
  placed _ _ := rfl
theorem high_fit (i : Raised) : i.Fit := ⟨high_fits i,
  ⟨⟨short_le (α := Fin 1 → Secret (shown 1024)) (size_fn (size_fn size_coins)) (by decide +kernel),
    short_le (α := (Fin 1 → (Fin 1 → RP (shown 1024)) × (Fin 1 → Coins (shown 1024) 6)) × Draws 8600)
      (size_both (size_fn (size_both (size_fn size_shown) (size_fn size_coins))) (size_fn size_draw)) (by decide +kernel),
    short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel)⟩, Inj.out (α := Bytes × Bytes),
    fun z T log => forged_le z.2.1 _ fun _ => signatureOf_length _ _ _⟩,
  fun r => ⟨⟨short_le (α := Fin 1 → Secret (shown 1024)) (size_fn (size_fn size_coins)) (by decide +kernel),
    short_le (α := (Fin 1 → Fin 1 → Coins (shown 1024) 6 × RP (shown 1024)) × Draws 8600)
      (size_both (size_fn (size_fn (size_both size_coins size_shown))) (size_fn size_draw)) (by decide +kernel),
    short_le (α := Fin 1 → (Fin 1 → RP (shown 1024)) × RP (shown 1024)) (size_fn (size_both (size_fn size_shown) size_shown))
      (by decide +kernel)⟩, Inj.out (α := Prop), fun z T log => (Small.out (α := Prop) _).trans (by omega)⟩,
  player_fits (high_fits i) _ size_table⟩
theorem high_ends (F R D x) : Ends (High.extract F R D x) :=
  elim_all (P := Ends) _ ends_zero fun s => by
    dsimp only
    unfold Decode.listDecode
    split_ifs with e
    · exact ends_ext _ _ _ _ _ (by have := e.1.1; omega)
    · exact ends_zero
theorem high_bound (i : Raised) (hi : i.Good) (U n) (B : Lazy.Reader (highLayer i).F U) (h : Hashes B.whole n) :
    advantage B.whole.machine ≤ High.error n + ∑ u,
      (∑ r, Lazy.lwe (shown 1024) (Lazy.mix (shown 1024) r (rewritten (X := highLayer i) High.source.write (Lazy.tester (highLayer i).P
        (highLayer i).names B (fun pk => (highLayer i).addr (pk u)) (· = u) (highLayer i).F.proof.rel))) +
      (highLayer i).Γ.euf .closed (Lazy.forger (highLayer i).P (highLayer i).names B (fun pk => (highLayer i).addr (pk u)) (· = u) u) +
      inner (Lazy.player (highLayer i).names B (fun pk => (highLayer i).addr (pk u)) (· = u))) :=
  have c := Streams.carries High.source Addr
  ((Lazy.Proof.bounds (F := i.form) (names := High.named) B c.2.2.2.1 (fun test => (c.2.2.2.2 test).1) n High.error
    (High.form_local _ _ _) h).1 Iop.KeyLists.addr fun _ _ => rfl).1 (high_extracts i.F i.e hi.1)
theorem high_of (hF : Forger) (hT : Tester) (hP : Plays) : HighBound := And.intro
  (fun ⟨F, e, _, _⟩ h => by
    obtain rfl : e = (High.core F).extract := h
    exact ⟨⟨fun _ _ _ _ _ => rfl, fun R D x _ => high_ends F R D x⟩, rfl⟩) fun U => by
  choose M m₁ m₂ using hF U
  choose T t₁ t₂ using fun u => hT U u 1
  choose Z z₁ z₂ using hP U
  refine ⟨M, T, Z, fun u => ⟨by have := m₁ u; omega, by have := t₁ u; rw [Nat.size_one] at this; omega, by have := z₁ u; omega⟩,
    fun i hi => ⟨high_fit i, fun p x B hB => ?_⟩⟩
  obtain ⟨f₁, f₂, f₃, f₄⟩ := high_fit i
  have a (u) := m₂ u (highLayer i) _ _ _ _ _ f₁ f₂ p x B hB
  have b (u r) := t₂ u (highLayer i) (shown 1024) High.source.write _ r _ _ _ _ _ rfl f₁ (f₃ r) p x B hB
  have d (u) := z₂ u (highLayer i) (List Word) wordsOfTable tableOfWords _ _ _ _ _ f₁ f₄ (fun _ _ _ _ => undo
    (elim_all (P := Ends) _ (hi.2 _ _ _ _) fun _ => hi.2 _ _ _ _)) p x B hB
  refine ⟨fun u => ⟨a u, b u, d u⟩, (high_bound i hi U x.n _ (reader_hashes B fun j => (hB j).2.2.1)).trans_eq ?_⟩
  exact congrArg _ (Finset.sum_congr rfl fun u _ => congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun r _ => (b u r).2.symm)
    (a u).2.symm) (d u).2.symm)
theorem high_steps : HighSteps := by
  refine ⟨fun ζ x a U hU m hm ho => ?_, by decide +kernel, by decide +kernel⟩
  have s : U.size ≤ 15 := Nat.size_le.2 (by omega)
  have l : Nat.size 1025 = 11 := by decide
  obtain ⟨q, k, r, n, t, o, g, w⟩ := x
  have a : U * U.size ≤ 16384 * 15 := Nat.mul_le_mul hU s
  have b : q * U.size ≤ q * 15 := Nat.mul_le_mul_left _ s
  have d : o * o ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul ho ho
  simp only [Planted.steps, highRounded, highPrices, layerPrices, Forgers.prices, l] at ho ⊢
  generalize U.size = z at *
  interval_cases m <;> (ring_nf at a b d ⊢; omega)
theorem high_priced (h : HighBound) : HighPriced := fun U hU => by
  obtain ⟨M, T, Z, size, rest⟩ := h.2 U
  have s : U.size ≤ 15 := Nat.size_le.2 (by omega)
  refine ⟨M, T, Z, fun u => by have := size u; omega, fun i ζ x B hi _ _ hB ho => ?_⟩
  have K := (rest i hi).2 (highPrices ζ) x B hB
  have le (m a) (hm : m ≤ 1) := high_steps.1 ζ x a U hU m hm ho
  exact ⟨(rest i hi).1, fun u => ⟨⟨costs_mono (K.1 u).1.1 (le _ _ (by decide)), (K.1 u).1.2⟩,
    fun r => ⟨costs_mono ((K.1 u).2.1 r).1 (le _ _ le_rfl), ((K.1 u).2.1 r).2⟩,
    costs_mono (K.1 u).2.2.1 (le _ _ le_rfl), (K.1 u).2.2.2⟩, K.2⟩
end Aggregate.Planted.More
