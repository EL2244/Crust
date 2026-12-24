import Aggregate.Counted.Statement.Flat
import Aggregate.Flat.Main
import Aggregate.Counted.Proof.Boxes
import Cost.Proof.Bytes
import Fips204.Proof.RoundTrips
/-! # The flat form fits the counted claim -/
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 300
namespace Aggregate.Forgers
open Classical Common Cost Form Fips204 Aggregate.Flat
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell Sorts)
open Aggregate.Iop.CompileOuter (Words)
open Cost.Data (code)

/-! ## Codes -/
theorem size_bytes (y : Bytes) : (code y).size = 8 * y.length + 2 := by
  change (pack y).size + 1 = _; rw [size_pack]
theorem size_pair {α β : Type} [Data α] [Data β] (a : α) (b : β) : (code (a, b)).size = (code a).size + (code b).size + 1 := rfl
theorem size_list {α : Type} [Data α] {b : ℕ} (h : ∀ x : α, (code x).size ≤ b) : ∀ l : List α, (code l).size ≤ l.length * (b + 1) + 1
  | [] => by change 1 ≤ _; simp
  | x :: l => by
    have := size_list h l; have := h x
    change (code x).size + (code l).size + 1 ≤ _; rw [List.length_cons, Nat.succ_mul]; omega
theorem size_fin {n k : ℕ} (h : n ≤ 2 ^ k) (i : Fin n) : (code i).size ≤ k + 1 :=
  Nat.succ_le_succ (Nat.size_le.2 (i.isLt.trans_le h))
theorem size_word (w : Word) : (code w).size ≤ 65 := size_fin le_rfl w
theorem size_words {n : ℕ} (f : Fin n → Word) : (code f).size ≤ n * 66 + 1 := by
  have := size_list size_word (List.ofFn f); rwa [List.length_ofFn] at this
theorem size_cut {N : ℕ} (w : Words N) : (code w).size ≤ N * 66 + 1 :=
  (size_list size_word w.1).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ w.2))
theorem size_maybe {α : Type} [Data α] {b : ℕ} (o : Option α) (h : ∀ x ∈ o, (code x).size ≤ b) : (code o).size ≤ b + 3 := by
  cases o with
  | none => change 1 ≤ _; omega
  | some x => have := h x rfl; change Nat.size 1 + 1 + (code x).size + 1 ≤ _; rw [Nat.size_one]; omega
instance {N : ℕ} : Inj (Words N) := ⟨fun _ _ h => Subtype.ext (Inj.out (α := List Word) h)⟩
instance {T : Sorts} [Data T.Row] [Data T.Dig] [Data T.Keys] [Data T.CV] [Data T.Msg] [Inj T.Row] [Inj T.Dig] [Inj T.Keys]
    [Inj T.CV] [Inj T.Msg] : Inj (Cell T) := ⟨fun x y h => by
  have tag {α β : Type} [Data α] [Data β] {i j : ℕ} {a : α} {b : β} (e : code (i, a) = code (j, b)) : i = j :=
    Val.num.inj (Val.pair.inj e).1
  cases x <;> cases y <;> first
    | exact absurd (tag h) (by decide)
    | skip
  · rename_i t i r t' i' r'
    have := Inj.out (α := ℕ × Fin 256 × Fin (2 ^ 32) × T.Row) (a₁ := (0, t, i, r)) (a₂ := (0, t', i', r')) h; simp_all
  · rename_i p l r p' l' r'
    have := Inj.out (α := ℕ × Fin 256 × Fin 256 × Fin (2 ^ 32) × T.Dig × T.Dig) (a₁ := (1, p.tree, p.height, p.index, l, r))
      (a₂ := (1, p'.tree, p'.height, p'.index, l', r')) h
    cases p; cases p'; simp_all
  · rename_i l l'
    have := Inj.out (α := ℕ × T.Keys) (a₁ := (2, l)) (a₂ := (2, l')) h; simp_all
  · rename_i c i v m c' i' v' m'
    have := Inj.out (α := ℕ × Fin 256 × Fin (2 ^ 16) × T.CV × T.Msg) (a₁ := (3, c, i, v, m)) (a₂ := (3, c', i', v', m')) h
    simp_all⟩
theorem size_cell (x : Option (Fin 8 → Word) × Cell (Outer.Named Reader.Srt (Fin 8 → Word))) : (code x).size ≤ 2 ^ 25 := by
  have key (o : Option (Fin 8 → Word)) : (code o).size ≤ 8 * 66 + 1 + 3 := size_maybe o fun f _ => size_words f
  have byte (i : Fin 256) : (code i).size ≤ 9 := size_fin (k := 8) le_rfl i
  have index (i : Fin (2 ^ 32)) : (code i).size ≤ 33 := size_fin le_rfl i
  have round (i : Fin (2 ^ 16)) : (code i).size ≤ 17 := size_fin le_rfl i
  have words (w : Words Reader.Nw) : (code w).size ≤ 262144 * 66 + 1 := size_cut w
  have tag (i : ℕ) (h : i ≤ 3) : (code i).size ≤ 3 := Nat.succ_le_succ (Nat.size_le.2 (by omega))
  obtain ⟨o, c⟩ := x
  have := key o
  rw [size_pair]
  cases c with
  | leaf t i r =>
    have := byte t; have := index i; have := words r; have := tag 0 (by omega)
    change _ + (code ((0 : ℕ), t, i, (r : Words Reader.Nw))).size + 1 ≤ _; simp only [size_pair]; omega
  | node p l r =>
    have := byte p.tree; have := byte p.height; have := index p.index; have := tag 1 (by omega)
    have := size_words (n := 4) l; have := size_words (n := 4) r
    change _ + (code ((1 : ℕ), p.tree, p.height, p.index, (l : Fin 4 → Word), (r : Fin 4 → Word))).size + 1 ≤ _
    simp only [size_pair]; omega
  | keys l =>
    have := key l.1; have := words l.2; have := tag 2 (by omega)
    change _ + (code ((2 : ℕ), (l.1 : Option (Fin 8 → Word)), (l.2 : Words Reader.Nw))).size + 1 ≤ _; simp only [size_pair]; omega
  | round c i v m =>
    have := byte c; have := round i; have := size_words (n := 8) v; have := words m; have := tag 3 (by omega)
    change _ + (code ((3 : ℕ), c, i, (v : Fin 8 → Word), (m : Words Reader.Nw))).size + 1 ≤ _; simp only [size_pair]; omega

/-! ## Lengths in FIPS 204 -/
variable {X : Xof} {b : Bound}
theorem h_length (x : Bytes) (n : ℕ) : (X.h x n).length = n := List.length_ofFn
theorem sigEncode_length (ct : Bytes) (z h) (e : ct.length = 48) : (sigEncode ml65 ct z h).length = 3309 := by
  have len (w : R) : (Fips204.bitPack w (ml65.gamma1 - 1) ml65.gamma1).length = 640 := by rw [Fips204.bitPack_length]; decide
  rw [sigEncode, List.length_append, List.length_append, length_flatMap_const _ _ _ len, e, hintBitPack_length, Vector.length_toList]; rfl
theorem pkEncode_length (rho : Bytes) (t) (e : rho.length = 32) : (pkEncode ml65 rho t).length = 1952 := by
  have len (w : R) : (simpleBitPack w (2 ^ (bitlen (q - 1) - d) - 1)).length = 320 := by rw [simpleBitPack_length]; decide
  rw [pkEncode, List.length_append, length_flatMap_const _ _ _ len, e, Vector.length_toList]; rfl
theorem keyGen_length {ξ k} (h : keyGenInternal ml65 X b ξ = some k) : k.1.length = 1952 ∧ k.2.length = 4032 := by
  simp only [keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨A, -, s, -, rfl⟩ := h
  have cut (x : Bytes) (i n : ℕ) (e : i + n ≤ 128) : (Fips204.part (X.h x 128) i n).length = n := by
    rw [Fips204.part, List.length_take, List.length_drop, h_length]; omega
  exact ⟨pkEncode_length _ _ (cut _ _ _ (by omega)),
    (skEncode_length _ (cut _ _ _ (by omega)) (cut _ _ _ (by omega)) (h_length _ _)).trans (by decide)⟩
theorem attempts_some {α : Type} {P : α → Prop} {f : ℕ → Option (Option α)} (h : ∀ k a, f k = some (some a) → P a) :
    ∀ n k a, attempts ml65 f n k = some a → P a
  | 0, _, _, e => by cases e
  | n + 1, k, a, e => by
    simp only [attempts, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, e₁, e₂⟩ := e
    cases o with
    | none => exact attempts_some h n _ a e₂
    | some a' => cases e₂; exact h k _ e₁
theorem sign_length {sk M rnd s} (h : signInternal ml65 X b sk M rnd = some s) : s.length = 3309 := by
  simp only [signInternal, signMu, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨A, -, y, e, rfl⟩ := h
  refine sigEncode_length _ _ _ (attempts_some (P := fun y => y.1.length = 48) (fun k a u => ?_) _ _ _ e)
  simp only [attempt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at u
  obtain ⟨c, -, u⟩ := u
  split_ifs at u <;> simp only [Option.some.injEq, reduceCtorEq] at u
  rw [← u]; exact h_length _ _
theorem signatureOf_length (pk M : Bytes) (D) : (signatureOf X pk M D).length ≤ 3309 := by
  unfold signatureOf Digest.unpack
  dsimp only
  split
  · simp
  · split_ifs
    · simp
    · exact (sigEncode_length _ _ _ (h_length _ _)).le

/-! ## The check -/
theorem calls_via {Q Q' V α : Type} (f : Q → Q') : ∀ {p : Prog Q (fun _ => V) α} {n}, p.Calls (fun _ => true) n →
    (p.via fun c => call (R := fun _ => V) (f c)).Calls (fun _ => true) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => calls_via f (h x)
  | .ask _ _, _, h => ⟨h.1, fun r => calls_via f (h.2 r)⟩
theorem calls_map {Q α β : Type} {R : Q → Type} {o : Q → Bool} (f : α → β) : ∀ {p : Prog Q R α} {n}, p.Calls o n → (f <$> p).Calls o n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => calls_map f (h x)
  | .ask _ _, _, h => ⟨h.1, fun r => calls_map f (h.2 r)⟩
theorem verify_calls (x : Claim) (π : List Word) : (system.verify x π).Calls (fun _ => true) 2048 :=
  ⟨show 1 ≤ 2048 by decide, fun _ => ⟨show 1 ≤ 2047 by decide, fun u => ⟨show 1 ≤ 2046 by decide, fun _ =>
    calls_via _ (calls_via _ (((Flat.fails Flat.shaped Flat.frontSound Flat.meaning).1 x π).2 u))⟩⟩⟩
theorem elim_all {α β : Type} {P : β → Prop} (o : Option α) {a : β} {f : α → β} (h : P a) (h' : ∀ x, P (f x)) : P (o.elim a f) := by
  cases o; exacts [h, h' _]
theorem agrees : Agrees extract := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => signatureOf_length _ _ _⟩
theorem extract_length {e : Extractor} (he : Agrees e) (log) (x : Claim) (π : List Word) (i : ℕ) :
    (((formBy e b).proof.extract log x π : ℕ → Bytes) i).length ≤ 3309 :=
  elim_all (P := fun f : ℕ → Bytes => (f i).length ≤ 3309) _ (he.2 ..) fun _ =>
    elim_all (P := fun f : ℕ → Bytes => (f i).length ≤ 3309) _ (he.2 ..) fun _ => he.2 ..
theorem extracts_by {e : Extractor} (he : Agrees e) : (formBy e b).proof.Extracts error := fun n P hP =>
  have F := Flat.fails Flat.shaped Flat.frontSound Flat.meaning
  ((Outer.Proof.compileNamed Reader.Srt _ plain.game _ _ { core with extract := e } Claim.hashes Reader.cv 2046
    (rules plain_numbers (plain_sound Flat.shaped Flat.frontSound)) (Iop.CompileOuter.nums_ok 356) ⟨F.1, fun x π R D h1 h2 h3 => by
      by_cases c : plain.game.system.sys.ST D
      exacts [.inr c, F.2 x π R D h1 h2 fun k => h3 (show Claim.Holds x (e R D x π) from he.1 R D x π c ▸ k)]⟩).1 n P hP).trans
    (le_of_eq (by simp [error, Iop.CompileOuter.nums]; ring))
theorem pairs_fit (y : Said) : ((form b).asserts (claimed y)).length ≤ (code y).size ∧
    ∀ e ∈ (form b).asserts (claimed y), (code e).size ≤ 2 * (code y).size + 1 := by
  obtain ⟨keys, signers, small, proof⟩ := y
  have whole : (code keys).size + (code signers).size + 2 ≤ (code (keys, signers, small, proof)).size := by
    simp only [size_pair]; omega
  have nil : (code ([] : Bytes)).size = 2 := size_bytes _
  by_cases ends : Held keys
  · rw [show claimed (keys, signers, small, proof) = _ from if_pos ends]
    change (List.map _ _).length ≤ _ ∧ ∀ e ∈ List.map _ _, _
    refine ⟨?_, fun e he => ?_⟩
    · rw [List.length_map, Finset.length_sort]
      change (signers.map Prod.fst).toFinset.card ≤ _
      have := List.toFinset_card_le (signers.map Prod.fst)
      have := (many_of_code signers le_rfl).2
      rw [List.length_map] at *; omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      have a : (code (keys.getD i [])).size ≤ (code (keys, signers, small, proof)).size := by
        rw [List.getD_eq_getElem?_getD]
        cases e : keys[i]? with
        | none => change (code ([] : Bytes)).size ≤ _; omega
        | some k => have := part_le (List.mem_of_getElem? e); change (code k).size ≤ _; omega
      have c : (code ((signers.lookup i).getD [])).size ≤ (code (keys, signers, small, proof)).size := by
        cases e : signers.lookup i with
        | none => change (code ([] : Bytes)).size ≤ _; omega
        | some m =>
          obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
          have := part_le (l := signers) (x := (i, m)) (by simp [e'])
          rw [size_pair] at this; change (code m).size ≤ _; omega
      change (code (keys.getD i [])).size + (code ((signers.lookup i).getD [])).size + 1 ≤ _; omega
  · rw [show claimed (keys, signers, small, proof) = _ from if_neg ends]
    change (List.map _ _).length ≤ _ ∧ ∀ e ∈ List.map _ _, _
    simp

theorem fits {e : Extractor} (he : Agrees e) (b : Bound) : Fits (said e b) 2048 (2 ^ 25) (2 ^ 13) where
  codes := ⟨Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Bytes),
    Inj.out (α := Option (Fin 8 → Word) × Cell (Outer.Named Reader.Srt (Fin 8 → Word))), Inj.out (α := Fin 110 → Word),
    Inj.out (α := Said)⟩
  keys ξ := by
    change (code ((keyGenInternal ml65 real b (List.ofFn ξ)).getD ([], []))).size ≤ _
    cases e : keyGenInternal ml65 real b (List.ofFn ξ) with
    | none => change (code (([], []) : Bytes × Bytes)).size ≤ _; rw [size_pair, size_bytes]; decide
    | some k =>
      change (code (k.1, k.2)).size ≤ _
      rw [size_pair, size_bytes, size_bytes, (keyGen_length e).1, (keyGen_length e).2]; decide
  signed sk m rnd := (size_maybe (b := 8 * 3309 + 2) (signInternal ml65 real b sk m (List.ofFn rnd)) fun s e => by
    rw [size_bytes, sign_length e]).trans (by decide)
  read y z log := by
    cases z with
    | none => change (code ([] : Bytes)).size ≤ _; rw [size_bytes]; decide
    | some z =>
      exact (size_bytes _).trans_le ((Nat.add_le_add_right (Nat.mul_le_mul_left 8 (extract_length he ..)) 2).trans (by decide))
  values := ⟨by decide, fun v => (size_words (n := 110) v).trans (by decide)⟩
  calls y := calls_map _ (verify_calls _ _)
  cells _ := calls_none (fun x => decide_eq_false (Nat.not_lt.2 (size_cell x))) _
  pairs := pairs_fit

/-! ## The bound and the steps -/
theorem rival_hashes {Γ : Scheme} {F : Form Γ (noDigest Γ.Sig)} {U : ℕ} {Y : Type} (said : Y → F.Sub × F.proof.Pf)
    (B : Player F U Y) {n : ℕ} (h : ∀ pk, (B pk).Calls hashes n) : Hashes (rival said B) n := fun pk _ _ => calls_map _ (by
  have := h pk
  clear h
  generalize B pk = p at this
  induction p generalizing n with
  | ret _ => trivial
  | draw _ _ ih => exact fun x => ih x (this x)
  | ask x _ ih => rcases x with x | x | x <;> exact ⟨this.1, fun r => ih r (this.2 r)⟩)
theorem flat_of (h : Counted) : FlatBound := ⟨⟨agrees, fun _ => rfl⟩, fun U => by
  choose M size rest using h U
  refine ⟨M, size, fun e b he => ⟨fits he b, fun p x B hB => ?_⟩⟩
  have each (u) := rest u _ (formBy e b) Said (said e b) _ _ _ (fits he b) p x B hB
  refine ⟨each, ?_⟩
  simp only [(each _).2]
  exact (Aggregate.flat _ U _ (rival (said e b) B).machine (faithful b)).trans (add_le_add_left
    (extraction _ _ _ _ U _ _ error (extracts_by he) (rival_hashes _ B fun pk => (hB pk).2.1)) _)⟩
theorem steps_le : Steps := by
  refine ⟨fun ζ x ho => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have s : Nat.size 1024 = 11 := by decide
  have a : x.o * x.o ≤ 2 ^ 32 * x.o := Nat.mul_le_mul_right _ ho
  unfold steps rounded prices
  rw [s]
  dsimp only
  ring_nf at *
  omega
theorem priced_of (h : FlatBound) : Priced := by
  obtain ⟨M, size, rest⟩ := h.2 1024
  refine ⟨M, fun u => (size u).trans (by decide), fun e he => ⟨(rest e priced he).1, fun ζ x B hB ho => ?_⟩⟩
  have := (rest e priced he).2 (prices ζ) x B hB
  exact ⟨fun u => ⟨costs_mono (this.1 u).1 (steps_le.1 ζ x ho), (this.1 u).2⟩, this.2⟩
end Aggregate.Forgers
