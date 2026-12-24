import Refine.GraupelReshare.Proof.HashCalls
import Refine.Graupel.Proof.Hash
/-! # The encodings of resharing keep inputs apart -/
noncomputable section
namespace Refine.GraupelReshare.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Hash (Stream two start below hashBytes standardPrf flat_inj ofFn_inj listed_inj ringBytes_inj two_inj
  ringBytes_length row_entries_le numbers_le flatMap_inj' prf_short prf_separates)
variable {L : Line}

theorem card_first (n : ℕ) : #{i : Party | i.val < n} = min n 128 := by
  rw [← card_range (min n 128)]
  exact card_bij (fun i _ => i.val) (fun i hi => by have := i.2; simp at hi ⊢; omega) (fun a _ b _ => Fin.ext)
    fun b hb => ⟨⟨b, by simp at hb; omega⟩, by simp at hb ⊢; omega, rfl⟩
/-- Lists from the first parties are equal if their entries are. -/
theorem first_inj {α : Type} {x y : ByParty α} (hx : First x) (hy : First y) (e : entries x = entries y) : x = y := by
  obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hy
  have hn' : On (· ∈ ({i | i.val < n} : Finset Party)) x := by simpa [On] using hn
  have hm' : On (· ∈ ({i | i.val < m} : Finset Party)) y := by simpa [On] using hm
  have l := congrArg List.length e
  rw [entries_length hn', entries_length hm', card_first, card_first] at l
  refine entries_inj hn' (fun i => (hm i).trans ?_) e
  have := i.2; simp only [mem_filter, mem_univ, true_and]; omega
theorem listBytes_inj : Function.Injective listBytes := fun u v h => funext fun k => by
  simpa using limbBytes_inj h k.val k.2
theorem counted_inj {a b : Number} (e : counted a = counted b) : a = b :=
  Fin.ext (by have := two_inj (by omega) (by omega) e; omega)
/-- A list of nonces is fixed by its old senders, its entries and the form of its new part. -/
theorem nonces_inj {u v : Number → Option Digest} (hu : First fun i => u (newNo i)) (hv : First fun i => v (newNo i))
    (a : support (fun j => u (oldNo j)) = support fun j => v (oldNo j)) (e : row (entries u) = row (entries v)) : u = v := by
  have split (w : Number → Option Digest) : entries w = entries (fun j => w (oldNo j)) ++ entries fun i => w (newNo i) := by
    have : List.finRange 256 = (List.finRange 128).map oldNo ++ (List.finRange 128).map newNo := by decide +kernel
    simp only [entries, this, List.filterMap_append, List.filterMap_map]; rfl
  have e' := row_inj (by decide) e
  rw [split u, split v] at e'
  have l : (entries fun j => u (oldNo j)).length = (entries fun j => v (oldNo j)).length := by
    rw [entries_length (on_support _), entries_length (on_support _)]; exact congrArg card a
  obtain ⟨e1, e2⟩ := List.append_inj e' l
  have h1 := entries_inj (on_support _) (show On (· ∈ support fun j => u (oldNo j)) (fun j => v (oldNo j)) from
    a ▸ on_support _) e1
  have h2 := first_inj hu hv e2
  funext k
  rcases number_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  exacts [congrFun h1 j, congrFun h2 j]

theorem pk_length (pub : Published) : (keyBytes pub).length = 1952 := by
  rw [keyBytes, PK.encode_form, bitPack, List.length_append, List.length_ofFn, List.length_ofFn]
theorem run_short (τ) (x : RunInput L) : ∀ y ∈ runInput τ x, ∀ a ∈ ascii y.1 :: y.2, a.length < 2 ^ 61 := by
  intro y hy
  rw [Option.mem_def] at hy
  cases x <;> simp only [runInput] at hy <;> (try split at hy) <;> cases hy <;>
    simp only [List.forall_mem_cons, List.length_ofFn, ringBytes_length, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · rename_i h; exact ⟨by decide, by simp [two], by simp [two], by simp, h.2.2.2⟩
  · rename_i S; have := numbers_le S; exact ⟨by decide, by simp only [List.length_append, List.length_ofFn]; omega⟩
  · exact ⟨by decide, by decide, (numbers_le _).trans_lt (by decide), (row_entries_le _).trans_lt (by decide)⟩
  · exact ⟨by decide, by decide, (row_entries_le _).trans_lt (by decide)⟩
  · exact ⟨by decide, by decide, (listsBytes_le _).trans_lt (by decide)⟩
  · exact ⟨by decide, by simp only [List.length_append, List.length_ofFn, pk_length, List.length_cons, List.length_nil]; decide⟩
  · exact ⟨by decide, by decide, (row_entries_le _).trans_lt (by decide)⟩
theorem run_separates (τ) (x x' : RunInput L) :
    ∀ y ∈ runInput τ x, ∀ y' ∈ runInput τ x', hashBytes y = hashBytes y' →
      x = x' ∨ ∃ pub pub' T N h, x = .group pub T N h ∧ x' = .group pub' T N h ∧ τ pub = τ pub' := by
  intro y hy y' hy' e
  obtain ⟨e1, e2⟩ := List.cons.inj (flat_inj (run_short τ x y hy) (run_short τ x' y' hy') e)
  rw [Option.mem_def] at hy hy'
  cases x <;> cases x' <;> simp only [runInput] at hy hy' <;> (try split at hy) <;> (try split at hy') <;> cases hy <;> cases hy' <;>
    dsimp only at e1 e2 <;> first | exact absurd e1 (by decide) | simp only [List.cons.injEq, and_true] at e2
  · rename_i h h'
    obtain ⟨a, b, c, d⟩ := e2
    have c := congrArg number c
    rw [number_le, number_le, Nat.mod_eq_of_lt (b := 256 ^ 8) h.2.2.1, Nat.mod_eq_of_lt (b := 256 ^ 8) h'.2.2.1] at c
    left; rw [two_inj h.1 h'.1 a, two_inj h.2.1 h'.2.1 b, c, d]
  · left
    simp only [List.append_assoc] at e2
    obtain ⟨a, e2⟩ := List.append_inj e2 (by simp)
    obtain ⟨b, e2⟩ := List.append_inj e2 (by simp)
    obtain ⟨c, d⟩ := List.append_inj e2 (by simp)
    rw [ofFn_inj a, ofFn_inj b, ofFn_inj c, numbers_inj d]
  · left; rw [ofFn_inj e2.1, nonces_inj ‹_› ‹_› (numbers_inj e2.2.1) e2.2.2]
  · left; rw [ofFn_inj e2.1, first_inj ‹_› ‹_› (row_inj (by decide) e2.2)]
  · left; rw [ofFn_inj e2.1, first_inj ‹_› ‹_› (flatMap_inj' _ 840 (by decide) (fun _ => limbBytes_length 40 _) listBytes_inj e2.2)]
  · rename_i T N _ _ T' N' _ h h'
    obtain ⟨e3, d⟩ := List.append_inj' e2 (by simp)
    obtain ⟨e4, -⟩ := List.append_inj' e3 (by rw [pk_length, pk_length])
    obtain ⟨a, b⟩ := List.append_inj e4 (by simp)
    simp only [List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at b
    obtain rfl : T = T' := by omega
    obtain rfl : N = N' := by omega
    exact .inr ⟨_, _, _, _, _, rfl, by rw [ofFn_inj a], ofFn_inj d⟩
  · left; rw [ringBytes_inj e2.1, first_inj ‹_› ‹_› (row_inj (by decide) e2.2)]

theorem run_label (τ) (x : RunInput L) : ∀ y ∈ runInput τ x, y.1 ∈ ["graupel/committee", "graupel/key", "graupel/reshare-task",
    "graupel/reshare-id", "graupel/reshare-view", "graupel/reshare-handle", "graupel/record"] := by
  intro y hy
  rw [Option.mem_def] at hy
  cases x <;> simp only [runInput] at hy <;> (try split at hy) <;> cases hy <;> simp
theorem kinds_apart (E) (x : HashInput E) (τ) (x' : RunInput L) : ∀ y ∈ Refine.Graupel.Hash.hashInput x, ∀ y' ∈ runInput τ x',
    hashBytes y ≠ hashBytes y' := by
  intro y hy y' hy'
  obtain ⟨k, s⟩ := Refine.Graupel.Hash.short x y hy
  have apart : ∀ i, ∀ a ∈ ["graupel/committee", "graupel/key", "graupel/reshare-task", "graupel/reshare-id", "graupel/reshare-view",
      "graupel/reshare-handle", "graupel/record"], ascii (Refine.Graupel.Hash.labels i) ≠ ascii a := by decide
  rw [Refine.Graupel.Hash.kind_eq] at k
  exact fun e => apart _ _ (run_label τ x' y' hy') (k ▸ (List.cons.inj (flat_inj s (run_short τ x' y' hy') e)).1)
theorem group_id (τ) (H : RunInput L → Digest) (hH : StandardHash τ H) (g : graupel.key.GroupKey)
    (x : Slice U8) (pub : Published) (h1 : bytes g.public_key.val = keyBytes pub) (h2 : dig g.table = τ pub) (h3 : bytes x.val = groupBytes g) :
    Refine.Graupel.Hash.own.hash_key_id x ⦃ d => dig d = H (.group pub g.threshold.val g.parties.val (dig g.handle)) ⦄ := by
  refine spec_mono (Refine.Graupel.Hash.computes.2.2.2.2.1 x (by rw [Slice.length, ← bytes_length, h3, groupBytes]; simp)) fun d hd => ?_
  have a (z : Str 64#usize) : List.ofFn (dig z) = bytes z.val := ofFn_fixed 64 z.val (by simp)
  have e (u : U8) : Fin.ofNat 256 u.val = byte u := Fin.ext (by simp)
  rw [hH (.group pub _ _ _) _ (if_pos ⟨by scalar_tac, by scalar_tac⟩), dig, Rust.fixed, hd, h3, groupBytes, h1, ← h2, a, a, e, e]

theorem input_short (i : ℕ) (x : PrfIn Capsule) : ∀ a ∈ (prfInput i x).2, a.length < 2 ^ 61 := by
  cases x with
  | base x => exact prf_short x
  | tag x => have : (ascii (tagName x.name)).length ≤ 7 := by cases x.name <;> decide
             simp [prfInput, counted, two]; omega
  | point _ _ _ pad => cases pad <;> simp [prfInput, counted, two] <;> decide
  | draw _ _ d => cases d <;> simp [prfInput, counted, two] <;> decide
  | capsule => simp [prfInput, counted, two]; decide
  | pair => simp only [prfInput, counted, two, List.forall_mem_cons, List.length_ofFn, le_length]; simp
  | _ => simp [prfInput, counted, two]
theorem base_label (x : PrfInput) : (Refine.Graupel.Hash.prfInput x).1 ∉
    ["graupel/pair", "graupel/echo", "graupel/reshare-point", "graupel/reshare-draw", "graupel/coin-key", "graupel/stored"] := by
  cases x with
  | pad _ _ m => cases m <;> simp only [Refine.Graupel.Hash.prfInput] <;> decide
  | _ => simp only [Refine.Graupel.Hash.prfInput]; decide
theorem input_separates (i : ℕ) (hi : i < 6) (i' : ℕ) (hi' : i' < 6) (x x' : PrfIn Capsule) (e1 : (prfInput i x).1 = (prfInput i' x').1)
    (e : Graupel.Hash.parts (prfInput i x).2 = Graupel.Hash.parts (prfInput i' x').2) : x = x' ∧ ∀ rid lo hi pad, x = .point rid lo hi pad → i = i' := by
  have e2 := flat_inj (input_short i x) (input_short i' x') e
  cases x <;> cases x' <;> simp only [prfInput] at e1 e2 <;>
    first
    | exact absurd e1 (by decide)
    | exact (base_label _ (by rw [e1]; decide)).elim
    | exact (base_label _ (by rw [← e1]; decide)).elim
    | simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, List.cons.injEq] at e2 ⊢
  · rw [prf_separates _ _ e1 e]
  · obtain ⟨a, b, c, d, f⟩ := e2
    rw [counted_inj a, counted_inj b, ofFn_inj c, ofFn_inj d, ofFn_inj f]
  · rename_i x y
    obtain ⟨a, b, c, d, f, g⟩ := e2
    have : x.name = y.name := by revert d; cases x.name <;> cases y.name <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)
    cases x; cases y
    simp only [PrfIn.tag.injEq, TagIn.mk.injEq]
    exact ⟨ofFn_inj a, counted_inj b, counted_inj c, this, counted_inj f, ofFn_inj g⟩
  · rename_i p _ _ _ p'
    obtain ⟨a, b, c, d, f⟩ := e2
    have : p = p' := by revert d; cases p <;> cases p' <;> decide
    exact ⟨by rw [ofFn_inj a, counted_inj b, counted_inj c, this], fun _ _ _ _ _ => two_inj (by omega) (by omega) f⟩
  · rename_i d _ _ _ d' _
    obtain ⟨a, b, c, -, f⟩ := e2
    have : d = d' := by revert c; cases d <;> cases d' <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)
    rw [counted_inj a, ofFn_inj b, this, ofFn_inj f]
  · rename_i d _ _ _ _ _; exact absurd e2.2.2.1 (by cases d <;> decide)
  · rename_i d _; exact absurd e2.2.2.1 (by cases d <;> decide)
  · obtain ⟨a, b, -, d, f⟩ := e2
    rw [counted_inj a, ofFn_inj b, counted_inj d, ofFn_inj f]
  · rw [ofFn_inj e2.1, ofFn_inj e2.2]
  · rename_i a b _ a' b'
    have h1 := two_inj (by omega) (by omega) e2.2.1; have h2 := two_inj (by omega) (by omega) e2.2.2
    rw [ofFn_inj e2.1, show a = a' from Fin.ext (by omega), show b = b' from Fin.ext (by omega)]

/-! ## Functions that meet the premises -/
theorem exists_point (r : ℕ → ℕ → ℕ) (h : ∀ i < 6, ∀ n, r i n < prime i) : ∃ p : Point, ∀ i < 6, ∀ n < 15400, (flat p n).val % prime i = r i n := by
  choose x hx using fun n => Keys.exists_residues (r · n) fun i hi => h i hi n
  refine ⟨(ofFirst 15360 x, fun l => x (15360 + l)), fun i hi n hn => ?_⟩
  rw [← hx n i hi, flat]
  split
  · rename_i c; simp only [coefficient, ofFirst, show n < 60 * 256 from c, _root_.dite_true, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply, c, if_true]
  · dsimp only
    rw [show 15360 + (Fin.ofNat 40 (n - 15360)).val = n by rw [Fin.val_ofNat]; omega]
theorem exists_draw (d : Draw) (s : Stream) : ∃ y : d.Ans, drawBytes d y = Refine.Mldsa.read s 0 (drawBytes d y).length := by
  cases d
  case blinds =>
    refine ⟨fun a b c => s (432 * a.val + (16 * b.val + c.val)), ?_⟩
    have : drawBytes .blinds (fun a b c => s (432 * a.val + (16 * b.val + c.val))) = List.ofFn fun k : Fin (40 * 432) => s k := by
      rw [drawBytes, List.flatMap_def, List.map_ofFn, ← Refine.Graupel.Hash.ofFn_flat 40 432 s]
      exact congrArg (fun f => (List.ofFn f).flatten) (funext fun a =>
        (row_stream 27 16 16 432 rfl rfl fun j => s (432 * a.val + j)).symm)
    rw [this, List.length_ofFn, Refine.Mldsa.read]; simp only [Nat.zero_add]
  all_goals exact ⟨start s 64, by rw [drawBytes, List.length_ofFn, Refine.Graupel.Hash.start_read]⟩
theorem exists_prf : ∃ f, StandardPrf f := by
  have : ∀ k (x : PrfIn Capsule), ∃ y : x.Ans, match x, y, stream k x with
      | .base x, y, _ => y = standardPrf k x
      | .pair .., y, s | .tag _, y, s | .capsule .., y, s | .coinKey .., y, s | .stored .., y, s => y = start s 32
      | .draw _ _ d _, y, s => drawBytes d y = Refine.Mldsa.read s 0 (drawBytes d y).length
      | .point rid lo hi pad, y, _ => ∀ i < 6, ∀ n : Fin 15400,
          (flat y n).val % prime i = (below (prime i) 15400 (stream k (.point rid lo hi pad) i) n).val := fun k x => by
    cases x with
    | draw _ _ d => exact exists_draw d _
    | point rid lo hi pad =>
      obtain ⟨p, hp⟩ := exists_point (fun i n => (below (prime i) 15400 (stream k (.point rid lo hi pad) i) (.ofNat _ n)).val)
        fun i hi n => by haveI : NeZero (prime i) := ⟨(prime_pos i).ne'⟩; exact ZMod.val_lt _
      exact ⟨p, fun i hi n => by simpa using hp i hi n n.2⟩
    | _ => exact ⟨_, rfl⟩
  choose f hf using this
  exact ⟨f, hf⟩
theorem tables : Tables := fun X W => by
  let read (c : Bytes) : ByParty Digest := if h : ∃ x, First x ∧ c = row (entries x) then h.choose else fun _ => none
  have : ∀ y : Bytes, y.length ≤ 2 ^ 24 → ∃ v : alloc.vec.Vec U8, bytes v.val = y := fun y hy =>
    ⟨.from (unbytes y) (by have := usize_big; simp; omega), by simp⟩
  choose! vec hvec using this
  refine ⟨fun rid c _ => .ok (vec (row (List.ofFn (W (.inr (dig rid, read (bytes c.val))))))), fun rid c _ x n hx hc _ => ?_⟩
  have ex : ∃ x', First x' ∧ bytes c.val = row (entries x') := ⟨x, ⟨n, hx⟩, hc⟩
  have e : read (bytes c.val) = x := by
    simp only [read, dif_pos ex]
    exact first_inj ex.choose_spec.1 ⟨n, hx⟩ (row_inj (by decide) (ex.choose_spec.2.symm.trans hc))
  exact (spec_ok _).2 (by rw [hvec _ (by rw [row_length, List.length_ofFn]; decide), e])
theorem claim : Claim := ⟨⟨exists_prf, fun K => ⟨fun L τ H h => ⟨hashes K L τ H h, group_id τ H h⟩, prfs K, weighs K⟩⟩,
  ⟨fun _ => run_separates, fun _ => kinds_apart, input_separates⟩, tables⟩
end Refine.GraupelReshare.Hash
