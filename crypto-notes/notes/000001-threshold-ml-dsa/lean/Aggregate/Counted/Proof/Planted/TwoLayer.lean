import Aggregate.Counted.Statement.Tree
import Aggregate.Counted.Proof.Fits
import Aggregate.Built.Main
import Aggregate.Built.Proof.QuantumReads
import Aggregate.Outer.Main
import Aggregate.Trees.Main
import Aggregate.Circuit.Proof.Fidelity.InnerWords
/-! # Two layers and the tree fit the counted claims -/
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 300
namespace Aggregate.Planted.Layers
open Classical Common Cost Form Digest.Family Forgers
open Fips204 (real Bound expandA ml65 pkDecode keyGenInternal signInternal)
open Aggregate.Iop (Word Lv)
open Aggregate.Iop.Compile (Cell)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr SName bitsOfK)
open Aggregate.Iop.Fields (K)
open Cost.Data (code)

/-! ## Sizes -/
theorem short_le {α : Type} [Data α] [Inj α] {a κ : ℕ} (h : ∀ x : α, (code x).size ≤ a) (e : a ≤ κ) : Short κ α :=
  ⟨Inj.out, fun x => (h x).trans e⟩
theorem size_fn {α : Type} [Data α] {n a : ℕ} (h : ∀ x : α, (code x).size ≤ a) (f : Fin n → α) :
    (code f).size ≤ n * (a + 1) + 1 := by
  have := size_list h (List.ofFn f); rwa [List.length_ofFn] at this
theorem size_both {α β : Type} [Data α] [Data β] {a b : ℕ} (h : ∀ x : α, (code x).size ≤ a) (h' : ∀ x : β, (code x).size ≤ b)
    (x : α × β) : (code x).size ≤ a + b + 1 := Nat.succ_le_succ (Nat.add_le_add (h x.1) (h' x.2))
theorem size_bool (x : Bool) : (code x).size ≤ 2 := by cases x <;> decide
theorem size_residue (x : ZMod Digest.P) : (code x).size ≤ 47 :=
  Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt x).trans (by decide +kernel)))
theorem size_draw (x : Fin (2 ^ 48)) : (code x).size ≤ 49 := size_fin le_rfl x
theorem size_coins {n η : ℕ} (x : Fin n → Fin η → Bool × Bool) : (code x).size ≤ n * (η * 6 + 1 + 1) + 1 :=
  size_fn (size_fn (size_both size_bool size_bool)) x
theorem size_string {n : ℕ} (f : Fin n → Fin 256) : (code f).size ≤ 8 * n + 2 :=
  (size_bytes (List.ofFn f)).le.trans (by rw [List.length_ofFn])
instance {n : ℕ} : Inj (Fin n → Fin 256) := ⟨fun _ _ h => List.ofFn_injective (Inj.out (α := Bytes) h)⟩
instance : Inj SName := ⟨fun _ _ h => Subtype.ext (Inj.out (α := Bytes) h)⟩
instance : Inj (RP module) := inferInstanceAs (Inj (Fin 256 → ZMod Digest.P))
instance : Inj (RP treeRing) := inferInstanceAs (Inj (Fin 4096 → ZMod Digest.P))
theorem size_module (x : RP module) : (code x).size ≤ 256 * 48 + 1 := size_fn size_residue x
theorem size_ring (x : RP treeRing) : (code x).size ≤ 4096 * 48 + 1 := size_fn size_residue x
theorem size_plain (x : Option (Fin 8 → Word) × Cell Reader.Srt) : (code x).size ≤ 2 ^ 25 := by
  obtain ⟨o, c⟩ := x
  cases c with
  | leaf t i r => exact size_cell (o, .leaf t i r)
  | node p l r => exact size_cell (o, .node p l r)
  | round c i v m => exact size_cell (o, .round c i v m)
  | keys l =>
    have := size_cell (o, .keys (none, l))
    change _ + (_ + (_ + (code l).size + 1) + 1) + 1 ≤ _ at this
    change _ + (_ + (code l).size + 1) + 1 ≤ _
    exact le_trans (Nat.succ_le_succ (Nat.add_le_add_left (Nat.succ_le_succ (Nat.add_le_add_left (by omega) _)) _)) this
theorem keys_short (b : Bound) : Leaves (fun k => (code k).size ≤ 2 ^ 20) (mldsa65 real b).keygen :=
  fun ξ => ((fits agrees b).keys ξ).trans (by decide +kernel)
theorem signed_short (b : Bound) (sk m) : Leaves (fun o => (code o).size ≤ 2 ^ 20) ((mldsa65 real b).sign sk m) :=
  fun r => ((fits agrees b).signed sk m r).trans (by decide +kernel)
theorem key_part (l : Lst) (j : ℕ) : (code ((l.map Prod.fst).getD j [])).size ≤ (code l).size + 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (l.map Prod.fst)[j]? with
  | none =>
    have : 1 ≤ (code l).size := by cases l <;> exact Nat.succ_le_succ (Nat.zero_le _)
    change (code ([] : Bytes)).size ≤ _; rw [size_bytes]; simpa using this
  | some k =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    have := part_le hx
    change (code x.1).size + (code x.2).size + 1 ≤ _ at this
    change (code x.1).size ≤ _; omega
theorem kept_le (P : Prop) (l : Lst) : (code (if P then l else [])).size ≤ (code l).size ∧ (if P then l else []).length < (code l).size := by
  have := (many_of_code l le_rfl).2
  split_ifs
  · exact ⟨le_rfl, this⟩
  · exact ⟨show 1 ≤ _ by omega, show 0 < _ by omega⟩
theorem flat_le {α : Type} [Data α] : ∀ l : List (List α), l.flatten.length ≤ (code l).size
  | [] => Nat.zero_le _
  | x :: l => by
    have := flat_le l; have := (many_of_code x le_rfl).2
    rw [List.flatten_cons, List.length_append]; change _ ≤ (code x).size + (code l).size + 1; omega

/-! ## Witnesses as words -/
theorem word_bits (k : K) : Iop.Fields.word ((bitsOfK k).toFin : Word).val = k := by
  obtain ⟨w, hw, rfl⟩ := Iop.Fidelity.Shown.End.exists_word k
  rw [← Iop.Fidelity.Shown.End.bits_num, Iop.Fidelity.Shown.End.num_word hw]
  exact congrArg Iop.Fields.word (Nat.mod_eq_of_lt hw)
/-- The table is zero from 2^22 on. -/
def Ends (w : ℕ → K) : Prop := ∀ i, 2 ^ 22 ≤ i → w i = 0
theorem undo {w : ℕ → K} (h : Ends w) : tableOfWords (wordsOfTable w) = w := funext fun i => by
  unfold tableOfWords wordsOfTable
  by_cases e : i < 2 ^ 22
  · rw [List.getD_eq_getElem _ _ (by simpa using e), List.getElem_map, List.getElem_range]; exact word_bits _
  · rw [List.getD_eq_default _ _ (by simpa using e), h i (by omega)]; simp [Iop.Fields.word]
theorem ends_zero : Ends 0 := fun _ _ => rfl
theorem ends_ext (mu : ℕ) (l : Lv) (sol ok f) (h : mu - l.k + l.k ≤ 22) : Ends (Iop.Decoder.extGS Iop.Fields.cm mu l sol ok f) :=
  elim_all (P := Ends) _ ends_zero fun P i hi => dif_neg (by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, not_lt]
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans hi)
theorem ends_getD {o : Option (ℕ → K)} (h : ∀ w ∈ o, Ends w) : Ends (o.getD 0) := by
  cases o; exacts [ends_zero, h _ rfl]
theorem kind_mem {cs b kd} (h : Iop.Mod.Compiled.kindOf cs b = some kd) : ∃ x ∈ cs, x.2 = kd := by
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨x, List.mem_of_find?_eq_some hx, e⟩
theorem size_table (w : ℕ → K) : (code (wordsOfTable w)).size ≤ 2 ^ 22 * 66 + 1 := by
  have := size_list size_word (wordsOfTable w); rwa [wordsOfTable, List.length_map, List.length_range] at this

/-! ## The general part -/
theorem reader_hashes {X : Setting} {U : ℕ} (B : Planted.Player X U) {n : ℕ} (h : ∀ i, (B i).Calls (·.isRight) n) :
    Hashes (reader B).whole n := fun pk T s => by
  have := h (pk, s)
  clear h
  change (Prog.via _ (X.said <$> Prog.via _ (B (pk, s)))).Calls _ n
  generalize B (pk, s) = p at this
  induction p generalizing n with
  | ret _ => trivial
  | draw _ _ ih => exact fun x => ih x (this x)
  | ask x _ ih =>
    rcases x with ((x | x | x) | x) | x
    exacts [⟨this.1, fun r => ih r (this.2 r)⟩, ⟨this.1, fun r => ih r (this.2 r)⟩, ⟨this.1, fun r => ih r (this.2 r)⟩,
      ih _ (this.2 _), ⟨this.1, fun r => ih r (this.2 r)⟩]
theorem player_fits {X : Setting} {c s v : ℕ} (h : X.Fits (2 ^ 20) c s v) (shown : X.F.proof.Wit → List Word)
    (small : ∀ w, (code (shown w)).size ≤ 2 ^ 22 * 66 + 1) : (player shown).Fits (2 ^ 20) (2 ^ 29) := by
  have : Inj X.Y := ⟨h.codes.2.2.2.1⟩
  have : Inj X.Γ.PK := ⟨h.codes.1⟩
  refine ⟨⟨short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel), short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel),
    h.short.2.2.1⟩, Inj.out (α := Option (X.Y × List Word × X.Γ.PK × Bytes)), fun ⟨y, e, s₀, k⟩ T log => ?_⟩
  cases e with
  | none => change 1 ≤ _; omega
  | some e =>
    have := small (witness X y s₀ T log)
    change _ + ((code y).size + ((code (shown (witness X y s₀ T log))).size + (code e).size + 1) + 1) + 1 ≤
      (code y).size + (_ + (code e).size + 1) + _
    omega
theorem three_of (hF : Forger) (hT : Tester) (hP : Plays) {ι : Type*} {X : ι → Setting} {good : ι → Prop} [∀ i, Data (X i).P.Secret]
    [∀ i, Data (X i).P.Coins] {q : Params} [Data (RP q)] {write shown back c ε} (wide : q.width ≤ 2)
    (fit : ∀ i, (X i).Fits (2 ^ 20) c (2 ^ 25) (2 ^ 13)) (forges : ∀ i, (forger (X i)).Fits (2 ^ 20) (2 ^ 29))
    (tests : ∀ i r, (tester (X := X i) (write i) (X i).F.proof.rel r).Fits (2 ^ 20) (2 ^ 29))
    (small : ∀ i w, (code (shown i w)).size ≤ 2 ^ 22 * 66 + 1)
    (undone : ∀ i, good i → ∀ y s T log, back i (shown i (witness (X i) y s T log)) = witness (X i) y s T log)
    (bound : ∀ i, good i → ∀ U n (B : Lazy.Reader (X i).F U), Hashes B.whole n → advantage B.whole.machine ≤ ε n + ∑ u,
      (∑ r, Lazy.lwe q (Lazy.mix q r (rewritten (write i)
        (Lazy.tester (X i).P (X i).names B (fun pk => (X i).addr (pk u)) (· = u) (X i).F.proof.rel))) +
      (X i).Γ.euf .closed (Lazy.forger (X i).P (X i).names B (fun pk => (X i).addr (pk u)) (· = u) u) +
      inner (Lazy.player (X i).names B (fun pk => (X i).addr (pk u)) (· = u)))) : ThreePrograms X good q write shown back c ε := fun U => by
  choose M m₁ m₂ using hF U
  choose T t₁ t₂ using fun u => hT U u q.width
  choose Z z₁ z₂ using hP U
  have w : q.width.size ≤ 2 := Nat.size_le.2 (by omega)
  refine ⟨M, T, Z, fun u => ⟨by have := m₁ u; omega, by have := t₁ u; omega, by have := z₁ u; omega⟩,
    fun i hi => ⟨⟨fit i, forges i, tests i, player_fits (fit i) _ (small i)⟩, fun p x B hB => ?_⟩⟩
  have a (u) := m₂ u (X i) _ _ _ _ _ (fit i) (forges i) p x B hB
  have b (u r) := t₂ u (X i) q (write i) _ r _ _ _ _ _ rfl (fit i) (tests i r) p x B hB
  have d (u) := z₂ u (X i) (List Word) (shown i) (back i) _ _ _ _ _ (fit i) (player_fits (fit i) _ (small i)) (undone i hi) p x B hB
  refine ⟨fun u => ⟨a u, b u, d u⟩, (bound i hi U x.n _ (reader_hashes B fun j => (hB j).2.2.1)).trans_eq ?_⟩
  exact congrArg _ (Finset.sum_congr rfl fun u _ => congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun r _ => (b u r).2.symm)
    (a u).2.symm) (d u).2.symm)
theorem steps_le : LayerSteps := by
  refine ⟨fun ζ x a U hU c hc m hm L hL ho => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  have s : U.size ≤ 15 := Nat.size_le.2 (by omega)
  obtain ⟨q, k, r, n, t, o, g, w⟩ := x
  have a : U * U.size ≤ 16384 * 15 := Nat.mul_le_mul hU s
  have b : q * U.size ≤ q * 15 := Nat.mul_le_mul_left _ s
  have e : L * L.size ≤ 16385 * 15 := Nat.mul_le_mul hL (Nat.size_le.2 (by omega))
  have e' : r * L.size ≤ r * 15 := Nat.mul_le_mul_left _ (Nat.size_le.2 (by omega))
  have d : o * o ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul ho ho
  simp only [Planted.steps, layerRounded, layerPrices, Forgers.prices] at ho ⊢
  generalize U.size = z at *
  generalize L.size = z' at *
  interval_cases m <;> (ring_nf at a b d e e' ⊢; omega)
theorem priced_of {ι : Type*} {X : ι → Setting} {good good' : ι → Prop} [∀ i, Data (X i).P.Secret] [∀ i, Data (X i).P.Coins] {q : Params}
    [Data (RP q)] {write shown back c ε} (h : ThreePrograms X good q write shown back c ε) (sub : ∀ i, good' i → good i)
    (wide : q.width ≤ 2) (hc : c ≤ 2048) (most : ∀ i, (X i).most ≤ 16385) : ThreePriced X good' q write shown back c ε := fun U hU => by
  obtain ⟨M, T, Z, size, rest⟩ := h U
  have s : U.size ≤ 15 := Nat.size_le.2 (by omega)
  refine ⟨M, T, Z, fun u => by have := size u; omega, fun i ζ x B hi hB ho => ?_⟩
  have K := (rest i (sub i hi)).2 (layerPrices ζ) x B hB
  have le (m a) (hm : m ≤ 2) := steps_le.1 ζ x a U hU c hc m hm _ (most i) ho
  exact ⟨(rest i (sub i hi)).1, fun u => ⟨⟨costs_mono (K.1 u).1.1 (le _ _ (by decide)), (K.1 u).1.2⟩,
    fun r => ⟨costs_mono ((K.1 u).2.1 r).1 (le _ _ wide), ((K.1 u).2.1 r).2⟩,
    costs_mono (K.1 u).2.2.1 (le _ _ (by decide)), (K.1 u).2.2.2⟩, K.2⟩
theorem local_of {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (S : ProofSystem F.Stmt)
    (g : S.Wit → F.proof.Wit) {names} (h : Lazy.Local (F := F) names) :
    Lazy.Local (F := { F with proof := S, digest := fun o w => F.digest o (g w) }) names :=
  fun T T' o k => ⟨(h T T' o k).1, (h T T' o k).2.1, fun K w => (h T T' o k).2.2 K (g w)⟩
theorem clash_of {G G' : Iop.Compile.Game Reader.Srt} (hd : G.dig = G'.dig) (hc : G.cv = G'.cv) {D} (h : G.system.sys.ST D) :
    G'.system.sys.ST D := by
  have key : G.key = G'.key := by funext c u; cases c <;> simp only [Iop.Compile.Game.key, hd, hc]
  obtain ⟨c, c', u, u', h1, h2, h3, h4, h5⟩ := h
  exact ⟨c, c', u, u', h1, h2, h3, h4, show G'.key c u = G'.key c' u' from key ▸ h5⟩
/-- An extractor that follows the model's fails only where the model's fails or the database holds a clash. -/
theorem fails_by {Stmt : Type} {rel : Stmt → (ℕ → K) → Prop} {list name rest} {model e : Reading Stmt} {c : ℕ} {bad}
    (h : (Outer.Check.plain ⟨ℕ → K, Unit, rel, list, name, rest, model⟩).Fails c bad)
    (clash : ∀ R D, Flat.plain.game.system.sys.ST D → bad R D) (he : Follows model e) :
    (Outer.Check.plain (T := Reader.Srt) ⟨ℕ → K, Unit, rel, list, name, rest, e⟩).Fails c bad :=
  ⟨h.1, fun x π R D h1 h2 h3 => by
    by_cases k : Flat.plain.game.system.sys.ST D
    exacts [clash R D k, h.2 x π R D h1 h2 fun g => h3 (show rel x (e R D x π) from he.1 R D x π k ▸ g)]⟩
theorem keyed_ends {Stmt : Type} {rel : Stmt → (ℕ → K) → Prop} {list name rest} {e : Reading Stmt} (he : ∀ R D x π, Ends (e R D x π)) (log x) :
    Ends ((Outer.Check.keyed (T := Reader.Srt) ⟨ℕ → K, Unit, rel, list, name, rest, e⟩ Reader.cv).extract log log x ()) :=
  elim_all (P := Ends) _ (he _ _ _ _) fun _ => he _ _ _ _
theorem forged_le {y : ℕ} (e : Option (Bytes × Bytes)) (f : Bytes × Bytes → Bytes) (h : ∀ x, (f x).length ≤ 3309) :
    (code (e.elim (default : Bytes × Bytes) fun x => (x.2, f x))).size ≤ y + (code e).size + 2 ^ 29 := by
  cases e with
  | none => change (code (([], []) : Bytes × Bytes)).size ≤ _; rw [size_pair, size_bytes]; simp only [List.length_nil]; omega
  | some x =>
    have := h x
    change (code x.2).size + (code (f x)).size + 1 ≤ y + (_ + ((code x.1).size + (code x.2).size + 1) + 1) + _
    rw [size_bytes (f x)]; omega

/-! ## Two layers -/
theorem indices_le (o : Built.Sub) : ((Finset.range (Iop.Mod.Scheme.innerCount o.cls)).biUnion o.indices).card ≤ 8 * o.bytes.length := by
  have k : Iop.Mod.Scheme.innerCount o.cls ≤ 4 := by generalize o.cls = c; revert c; decide +kernel
  obtain ⟨L, one⟩ : ∃ L, ∀ c, (o.indices c).card ≤ 8 * (min L (o.bytes.length - (1 + c * L)) - 1) := ⟨_, fun c =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by
      rw [Finset.card_range, List.length_tail, List.length_take, List.length_drop]))⟩
  refine (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 k))).trans
    (Finset.card_biUnion_le.trans ?_)
  have := one 0; have := one 1; have := one 2; have := one 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; omega
theorem layer_fits (i) : (twoLayer i).Fits (2 ^ 20) 1692 (2 ^ 25) (2 ^ 13) where
  codes := ⟨Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Handed), Inj.out (α := Lst ⊕ SName)⟩
  short := ⟨short_le (α := Fin 110 → Word) size_words (by decide +kernel), short_le (α := Fin 8 → Fin 256) size_string (by decide +kernel),
    short_le (α := Digest.Stream) (size_fn size_draw) (by decide +kernel), short_le (α := Fin 56 → Fin 256) size_string (by decide +kernel),
    Inj.out (α := Option (Fin 8 → Word) × Cell Reader.Srt)⟩
  values := ⟨fun v => (size_words (n := 110) v).trans (by decide), fun v => (size_string (n := 56) v).trans (by decide)⟩
  keys := keys_short _
  signed := signed_short _
  calls _ _ _ := calls_map _ (Built.Proof.verify_calls _ _ ())
  cells _ _ _ := calls_none (fun x => decide_eq_false (Nat.not_lt.2 (size_plain x))) _
  pairs := fun ⟨l, σ, sh, cl, by'⟩ => by
    have hl := kept_le (Expands i.v 16128 l) l
    have whole : (code l).size + (code cl).size + (code by').size + 2 ≤ (code (l, σ, sh, cl, by')).size := by
      simp only [size_pair]; omega
    change (List.map _ (Built.Sub.pairs _)).length ≤ (code (l, σ, sh, cl, by')).size ∧
      ∀ e ∈ List.map _ (Built.Sub.pairs _), (code (e : Bytes × Bytes)).size ≤ 2 * (code (l, σ, sh, cl, by')).size + 1
    have key := key_part (if Expands i.v 16128 l then l else [])
    rcases cl with ls | m
    · have part : (code ls).size ≤ (code (.inl ls : List (List (ℕ × Bytes)) ⊕ Bytes)).size := by change _ ≤ _ + (code ls).size + 1; omega
      refine ⟨(List.length_map _).trans_le ((flat_le ls).trans (by omega)), fun e he => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨l', h1, h2⟩ := List.mem_flatten.1 hx
      have a := part_le h1; have b := part_le h2; have := key x.1
      change (code x.1).size + (code x.2).size + 1 ≤ _ at b
      change (code (((if Expands i.v 16128 l then l else []).map Prod.fst).getD x.1 [])).size + (code x.2).size + 1 ≤ _; omega
    · have part : (code m).size ≤ (code (.inr m : List (List (ℕ × Bytes)) ⊕ Bytes)).size := by change _ ≤ _ + (code m).size + 1; omega
      refine ⟨?_, fun e he => ?_⟩
      · refine (List.length_map _).trans_le ((List.length_map _).trans_le ((Finset.length_sort _).trans_le ((indices_le _).trans ?_)))
        have := size_bytes by'
        change 8 * (if Expands i.v 16128 l then by' else []).length ≤ _
        split_ifs
        · omega
        · simp
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        have := key j
        change (code (((if Expands i.v 16128 l then l else []).map Prod.fst).getD j [])).size + (code m).size + 1 ≤ _; omega
  named := fun ⟨l, σ, sh, cl, by'⟩ => by
    have : (if Expands i.v 16128 l then l else []).length ≤ 16128 := by split_ifs with h; exacts [h.1, Nat.zero_le _]
    exact Nat.succ_le_succ ((List.length_map _).trans_le ((List.length_map _).trans_le this))
  placed _ _ := rfl
theorem layer_ends (F₀ R D x) : Ends (Outer.extract (Iop.Mod.Scheme.closedForm F₀ Outer.koetter) R D x) := by
  have small : ∀ x ∈ Iop.Mod.Compiled.own, ∀ l ∈ x.2.levels.head?, x.2.mu - l.k + l.k ≤ 22 := by decide +kernel
  exact elim_all (P := Ends) _ ends_zero fun r => ends_getD fun w hw => by
    obtain ⟨kd, h1, h2⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨lv, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨z, hz, rfl⟩ := kind_mem h1
    exact ends_ext _ _ _ _ _ (small z hz lv h3)
open Iop.Mod.Compiled Iop.Mod.Scheme Iop.CompileOuter Reader.Mod Reader in
theorem outer_extracts (F : Iop.Mod.Scheme.Fixed Nw) (hF : Fidelity F) (hE : ExtOk F) {e : Reading Outer.Claim}
    (he : Follows (Outer.core F).extract e) : (Outer.Check.keyed { Outer.core F with extract := e } cv).system.Extracts Outer.error := by
  have f := fails_by (Outer.fails F hF hE) (fun _ _ k => .inr (clash_of rfl rfl k)) he
  have h := Outer.Proof.compile Srt _ (oracle F) _ _ _ cv 1691 (Iop.Mod.Compiled.pinned_rules own_sub
    (word_uniform Nw F.e F.e4 F.Ms len) (Iop.Mod.Compiled.word_ok Nw F.e F.e4 F.Ms len own_sub Iop.Mod.Scheme.fits)) (nums_ok 241) f
  exact fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [Outer.error, nums]; ring))
theorem layer_extracts (i : Layered) (hi : i.Good) : i.form.proof.Extracts Outer.error :=
  have c := Outer.closed.2 i.F₀ _ Outer.koetterServes
  outer_extracts i.fixed c.1 c.2 hi
theorem twoLayer_of (hF : Forger) (hT : Tester) (hP : Plays) : TwoLayerBound := And.intro
  (fun ⟨F₀, e, _, _⟩ h => by
    obtain rfl : e = (Outer.core (Iop.Mod.Scheme.closedForm F₀ Outer.koetter)).extract := h
    exact ⟨⟨fun _ _ _ _ _ => rfl, fun R D x _ => layer_ends F₀ R D x⟩, rfl⟩) <|
  three_of hF hT hP le_rfl layer_fits
    (fun i => ⟨⟨short_le (α := Fin 2 → Secret module) (size_fn (size_fn size_coins)) (by decide +kernel),
      short_le (α := (Fin 2 → (Fin 16 → RP module) × (Fin 2 → Coins module 6)) × Digest.Stream)
        (size_both (size_fn (size_both (size_fn size_module) (size_fn size_coins))) (size_fn size_draw)) (by decide +kernel),
      short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel)⟩, Inj.out (α := Bytes × Bytes),
      fun z T log => forged_le z.2.1 _ fun _ => signatureOf_length _ _ _⟩)
    (fun i r => ⟨⟨short_le (α := Fin 2 → Secret module) (size_fn (size_fn size_coins)) (by decide +kernel),
      short_le (α := (Fin 2 → Fin 2 → Coins module 6 × RP module) × Digest.Stream)
        (size_both (size_fn (size_fn (size_both size_coins size_module))) (size_fn size_draw)) (by decide +kernel),
      short_le (α := Fin 2 → (Fin 16 → RP module) × RP module) (size_fn (size_both (size_fn size_module) size_module)) (by decide +kernel)⟩,
      Inj.out (α := Prop), fun z T log => (Small.out (α := Prop) _).trans (by omega)⟩)
    (fun _ => size_table) (fun i hi _ _ _ _ => undo (keyed_ends hi.2 _ _))
    fun i hi U n B h => (((Lazy.moduleBounds Addr U real i.b).1 i.form Built.named B n Outer.error
      (Built.onDemand.1 i.fixed i.b Built.onRequest) h).1 Iop.KeyLists.addr fun _ _ => rfl).1 (layer_extracts i hi)
theorem twoLayer_priced (h : TwoLayerBound) : TwoLayerPriced :=
  priced_of h.2 (fun _ g => g.1) le_rfl (by decide) fun _ => show 16129 ≤ 16385 by decide

/-! ## The tree -/
theorem tree_fits (i) : (treeSetting i).Fits (2 ^ 20) 1703 (2 ^ 25) (2 ^ 13) where
  codes := ⟨Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Bytes),
    Inj.out (α := Lst × Iop.KeyLists.Salt × Words Reader.Nw × Bytes × Bytes), by
      let _ : Data Tree.Name := ⟨fun s => code s.1⟩
      have : Inj Tree.Name := ⟨fun _ _ h => Subtype.ext (Inj.out (α := Bytes) h)⟩
      exact Inj.out (α := Lst ⊕ Tree.Name)⟩
  short := ⟨short_le (α := Fin 110 → Word) size_words (by decide +kernel), short_le (α := Fin 8 → Fin 256) size_string (by decide +kernel),
    short_le (α := Draws 8600) (size_fn size_draw) (by decide +kernel), short_le (α := Fin 56 → Fin 256) size_string (by decide +kernel),
    Inj.out (α := Option (Fin 8 → Word) × Cell Reader.Srt)⟩
  values := ⟨fun v => (size_words (n := 110) v).trans (by decide), fun v => (size_string (n := 56) v).trans (by decide)⟩
  keys := keys_short _
  signed := signed_short _
  calls _ _ _ := calls_map _ ⟨show 1 ≤ 1703 by decide, fun u => ⟨show 1 ≤ 1702 by decide, fun _ =>
    calls_via _ ((Tree.fails.1 _ ()).2 u)⟩⟩
  cells _ _ _ := calls_none (fun x => decide_eq_false (Nat.not_lt.2 (size_plain x))) _
  pairs := fun ⟨l, σ, sh, m, by'⟩ => by
    have hl := kept_le (Expands i.v 16384 l) l
    have whole : (code l).size + (code m).size + (code by').size + 2 ≤ (code (l, σ, sh, m, by')).size := by
      simp only [size_pair]; omega
    change (List.map _ (Finset.sort (Tree.Claim.signers _) _)).length ≤ (code (l, σ, sh, m, by')).size ∧
      ∀ e ∈ List.map _ (Finset.sort (Tree.Claim.signers _) _), (code (e : Bytes × Bytes)).size ≤ 2 * (code (l, σ, sh, m, by')).size + 1
    refine ⟨?_, fun e he => ?_⟩
    · refine (List.length_map _).trans_le ((Finset.length_sort _).trans_le ?_)
      have len : (if Expands i.v 16384 l then by' else []).length ≤ by'.length := by split_ifs <;> simp
      refine (Finset.card_le_card (t := Finset.range (8 * by'.length)) fun j hj => Finset.mem_range.2 (by_contra fun e => ?_)).trans ?_
      · have := (Finset.mem_filter.1 hj).2
        change ((if Expands i.v 16384 l then by' else []).getD (2 + j / 8) 0).val.testBit _ = true at this
        rw [List.getD_eq_default _ _ (by omega)] at this
        simp at this
      · have := size_bytes by'
        rw [Finset.card_range]; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      have := key_part (if Expands i.v 16384 l then l else []) j
      change (code (((if Expands i.v 16384 l then l else []).map Prod.fst).getD j [])).size + (code m).size + 1 ≤ _; omega
  named := fun ⟨l, σ, sh, m, by'⟩ => by
    have : (if Expands i.v 16384 l then l else []).length ≤ 16384 := by split_ifs with h; exacts [h.1, Nat.zero_le _]
    exact Nat.succ_le_succ ((List.length_map _).trans_le ((List.length_map _).trans_le this))
  placed _ _ := rfl
theorem tree_ends (F : Tree.Fixed) (R D y π) : Ends (More.extract F.Ms Tree.length R D y π) := by
  have small : ∀ x ∈ More.pinned, x.2.mu ≤ 22 := by decide +kernel
  exact elim_all (P := Ends) _ ends_zero fun r => ends_getD fun w hw => by
    obtain ⟨kd, h1, h2⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨lv, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨z, hz, rfl⟩ := kind_mem h1
    unfold Decode.listDecode
    split_ifs with e
    · exact ends_ext _ _ _ _ _ (by have := e.1.1; have := small z hz; omega)
    · exact ends_zero
open Iop.CompileOuter Iop.Fields More.Proof Reader in
theorem top_extracts (F : Tree.Fixed) (J : ℕ) {e : Reading Tree.Claim} (he : Follows (Tree.check F J).extract e) :
    (Outer.Check.keyed { Tree.check F J with extract := e } cv).system.Extracts Tree.error := by
  have c := compiles.2 Nw e2 e4 F.Ms Tree.length Tree.length_fits
  have f := fails_by (Tree.fails (F := F) (J := J)) (fun _ _ k => .inr (clash_of rfl rfl k)) he
  have h := Outer.Proof.compile Srt _ _ _ _ _ cv 1702 (compiles.1 _ _ _ _ c.1 c.2) (nums_ok 241) f
  exact fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [Tree.error, nums]; ring))
theorem tree_extracts (i : Grown) (hi : i.Good) : i.form.proof.Extracts Tree.error := top_extracts _ _ hi
theorem tree_model (i : Grown) (h : i.e = i.check.extract) : i.Good ∧ i.form = Tree.scheme i.asked i.J i.f i.b := by
  obtain ⟨F, J, f, e, b, v⟩ := i
  obtain rfl : e = (Tree.check (Tree.fixed { F with salting := Tree.onRequest } f) J).extract := h
  exact ⟨⟨fun _ _ _ _ _ => rfl, fun R D x _ => tree_ends _ R D _ _⟩, rfl⟩
theorem tree_bound (i : Grown) (hi : i.Good) (U n) (B : Lazy.Reader (treeSetting i).F U) (h : Hashes B.whole n) :
    advantage B.whole.machine ≤ Tree.error n + ∑ u,
      (∑ r, Lazy.lwe treeRing (Lazy.mix treeRing r (rewritten (X := treeSetting i) Tree.source.write (Lazy.tester (treeSetting i).P
        (treeSetting i).names B (fun pk => (treeSetting i).addr (pk u)) (· = u) (treeSetting i).F.proof.rel))) +
      (treeSetting i).Γ.euf .closed (Lazy.forger (treeSetting i).P (treeSetting i).names B (fun pk => (treeSetting i).addr (pk u)) (· = u) u) +
      inner (Lazy.player (treeSetting i).names B (fun pk => (treeSetting i).addr (pk u)) (· = u))) := by
  have c := Streams.carries Tree.source Addr
  have h₀ : Lazy.Local (F := Tree.scheme i.asked i.J i.f i.b) Tree.named := Tree.form_local _ _ _ _
  have hl : Lazy.Local (F := i.form) Tree.named := local_of (Tree.scheme i.asked i.J i.f i.b) i.form.proof id h₀
  have law : Tree.pointwise.Lawful := Tree.lawful_of (Streams.pointwise Tree.source Addr) c.2.2.2.1 _ _ _
  have hides (test) : Lazy.gap Tree.pointwise.make test ≤
      ∑ r, Lazy.lwe treeRing (Lazy.mix treeRing r (Streams.written Tree.source test)) :=
    Tree.gap_of (Streams.pointwise Tree.source Addr) _ _ _ test (c.2.2.2.2 test).1
  exact ((Lazy.Proof.bounds (F := i.form) (names := Tree.named) B law hides n Tree.error hl h).1 Iop.KeyLists.addr
    fun _ _ => rfl).1 (tree_extracts i hi)
theorem tree_forges (i : Grown) : (forger (treeSetting i)).Fits (2 ^ 20) (2 ^ 29) :=
    ⟨⟨short_le (α := Fin 1 → Secret treeRing) (size_fn (size_fn size_coins)) (by decide +kernel),
      short_le (α := (Fin 1 → (Fin 1 → RP treeRing) × (Fin 1 → Coins treeRing 6)) × Draws 8600)
        (size_both (size_fn (size_both (size_fn size_ring) (size_fn size_coins))) (size_fn size_draw)) (by decide +kernel),
      short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel)⟩, Inj.out (α := Bytes × Bytes),
      fun z T log => forged_le z.2.1 _ fun _ => signatureOf_length _ _ _⟩
theorem tree_tests (i : Grown) (r : Fin treeRing.width) :
    (tester (X := treeSetting i) Tree.source.write (treeSetting i).F.proof.rel r).Fits (2 ^ 20) (2 ^ 29) :=
    ⟨⟨short_le (α := Fin 1 → Secret treeRing) (size_fn (size_fn size_coins)) (by decide +kernel),
      short_le (α := (Fin 1 → Fin 1 → Coins treeRing 6 × RP treeRing) × Draws 8600)
        (size_both (size_fn (size_fn (size_both size_coins size_ring))) (size_fn size_draw)) (by decide +kernel),
      short_le (α := Fin 1 → (Fin 1 → RP treeRing) × RP treeRing) (size_fn (size_both (size_fn size_ring) size_ring)) (by decide +kernel)⟩,
      Inj.out (α := Prop), fun z T log => (Small.out (α := Prop) _).trans (by omega)⟩
theorem tree_of (hF : Forger) (hT : Tester) (hP : Plays) : TreeBound := And.intro tree_model <|
  three_of hF hT hP (by decide +kernel) tree_fits tree_forges tree_tests
    (fun _ => size_table) (fun i hi _ _ _ _ => undo (keyed_ends hi.2 _ _)) tree_bound
theorem tree_priced (h : TreeBound) : TreePriced := priced_of h.2 (fun _ g => g.1) (by decide +kernel) (by decide) fun _ => le_rfl
end Aggregate.Planted.Layers
