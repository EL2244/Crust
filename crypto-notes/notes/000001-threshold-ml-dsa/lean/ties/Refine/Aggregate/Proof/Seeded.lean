import Refine.Aggregate.Proof.Frames
import Refine.Aggregate.Statement.Whole
import Fips204.Proof.Forms
open Aggregate.Circuit.Rounds Aggregate.Iop.KeyLists

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Reader Common Aggregate.Iop Aggregate.Iop.Compile
open Aggregate.Iop.KeyLists (Addr SName Salt Lst)

theorem integerToBytes_length (x n : ℕ) : (Fips204.integerToBytes x n).length = n := by
  (rewrite [Fips204.integerToBytes_fun]; beta_reduce); rw [List.length_map, List.length_range]

theorem matrix_length (a : Bytes) (j : ℕ) : (Refine.Digest.frame a j).length = 136 + a.length := by
  unfold Refine.Digest.frame
  simp only [List.length_append, integerToBytes_length, List.length_replicate, List.length_map]
  have : "aggregate/matrix".toList.length = 16 := by decide
  omega

theorem matrix_take (a : Bytes) (j : ℕ) : (Refine.Digest.frame a j).take 64 = pad "aggregate/matrix" := by
  unfold Refine.Digest.frame
  simp only [List.append_assoc]
  rw [← List.append_assoc, List.take_append_of_le_length (by simp)]
  rfl

theorem saltFrame_take (s : Bytes) : (saltFrame s).take 64 = pad "aggregate/salt" := by
  unfold saltFrame
  rw [begun_eq, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_of_le_length (by simp [pad]),
    List.take_of_length_le (by simp [pad])]

theorem saltFrame_length (s : Bytes) : (saltFrame s).length = 136 + s.length := by
  simp [saltFrame, begun_eq, pad, bytesOf_length, le_length]
  omega

theorem labelOf_cases (c : In) : labelOf c = "aggregate/id" ∨ labelOf c = "aggregate/outer-key" ∨
    labelOf c = "aggregate/outer-tree" ∨ labelOf c = "aggregate/outer-round" := by
  unfold labelOf; split <;> simp

theorem pad_labelOf_ne (c : In) {s : String} (hs : s = "aggregate/matrix" ∨ s = "aggregate/salt") :
    pad (labelOf c) ≠ pad s := by
  rcases hs with rfl | rfl <;> rcases labelOf_cases c with h | h | h | h <;> rw [h] <;> decide

theorem source_none_of {x : Slice U8} (h : ∀ z : In × ℕ, 8 * z.2 < width z.1 → slice (frame z.1 z.2) ≠ x) :
    source x = none := by
  unfold source
  rw [dif_neg]
  rintro ⟨z, h1, h2⟩
  exact h z h1 h2

theorem source_matrix (a : Addr) (j : ℕ) : source (slice (Refine.Digest.frame (List.ofFn a) j)) = none := by
  refine source_none_of fun z hz e => ?_
  have e' := congrArg (List.take 64) (slice_inj (frame_length _ _) (by rw [matrix_length]; simp) e)
  rw [frame_take (by omega), matrix_take] at e'
  exact pad_labelOf_ne z.1 (.inl rfl) e'

theorem source_salt (s : SName) : source (slice (saltFrame s.1)) = none := by
  refine source_none_of fun z hz e => ?_
  have e' := congrArg (List.take 64) (slice_inj (frame_length _ _) (by rw [saltFrame_length]; have := s.2; omega) e)
  rw [frame_take (by omega), saltFrame_take] at e'
  exact pad_labelOf_ne z.1 (.inr rfl) e'

/-- Answers from the table on the frames of matrices, from the salts on theirs, and from r elsewhere. -/
def seeded (T : Addr → Digest.Stream) (salts : SName → KeyLists.Salt) (r : Sha) (x : Slice U8) : Block :=
  .from (List.ofFn fun k : Fin 64 =>
    if h : ∃ z : Addr × Fin 57936, z.2.val % 64 = k ∧ slice (Refine.Digest.frame (List.ofFn z.1) (z.2 / 64)) = x then
      ⟨.ofNat _ ((T h.choose.1 ⟨h.choose.2 / 6, by omega⟩).val / 256 ^ (h.choose.2.val % 6))⟩
    else if h : ∃ z : SName × Fin 56, z.2.val = k ∧ slice (saltFrame z.1.1) = x then ⟨.ofNat _ (salts h.choose.1 h.choose.2)⟩
    else (r x).val[k.val]!) List.length_ofFn

def MatrixAt (x : Slice U8) (k : ℕ) : Prop :=
  ∃ z : Addr × Fin 57936, z.2.val % 64 = k ∧ slice (Refine.Digest.frame (List.ofFn z.1) (z.2 / 64)) = x
def SaltAt (x : Slice U8) (k : ℕ) : Prop := ∃ z : SName × Fin 56, z.2.val = k ∧ slice (saltFrame z.1.1) = x

theorem seeded_byte (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) (x : Slice U8) {k : ℕ} (hk : k < 64) :
    (seeded T salts r x).val[k]!.val = if h : MatrixAt x k then (T h.choose.1 ⟨h.choose.2 / 6, by omega⟩).val /
      256 ^ (h.choose.2.val % 6) % 256 else if h : SaltAt x k then (salts h.choose.1 h.choose.2).val else
      (r x).val[k]!.val := by
  have e : (seeded T salts r x).val = List.ofFn _ := Array.from_val ..
  rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some]
  dsimp only
  unfold MatrixAt SaltAt
  split_ifs with h1 h2
  · exact byte_mk _
  · rw [byte_mk]; exact Nat.mod_eq_of_lt (salts _ _).isLt
  · rfl

theorem not_matrix_of_source {x : Slice U8} {z : In × ℕ} (h : source x = some z) (k : ℕ) : ¬ MatrixAt x k := by
  rintro ⟨y, -, e⟩
  rw [← e, source_matrix] at h
  cases h

theorem not_salt_of_source {x : Slice U8} {z : In × ℕ} (h : source x = some z) (k : ℕ) : ¬ SaltAt x k := by
  rintro ⟨y, -, e⟩
  rw [← e, source_salt] at h
  cases h

theorem seeded_framed {x : Slice U8} {z : In × ℕ} (h : source x = some z) (T : Addr → Digest.Stream)
    (salts : SName → Salt) (r : Sha) : seeded T salts r x = r x :=
  block_ext fun k hk => by
    rw [seeded_byte _ _ _ _ hk, dif_neg (not_matrix_of_source h k), dif_neg (not_salt_of_source h k)]

theorem patch_seeded_some {x : Slice U8} {z : In × ℕ} (h : source x = some z) (G : In → Val)
    (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) :
    patch G (seeded T salts r) x = block z (G z.1) (r x) := by
  rw [patch, h, Option.elim_some, seeded_framed h]

theorem patch_seeded_none {x : Slice U8} (h : source x = none) (G : In → Val) (T : Addr → Digest.Stream)
    (salts : SName → Salt) (r : Sha) : patch G (seeded T salts r) x = seeded T salts r x := by
  rw [patch, h, Option.elim_none]

theorem byte_val' (x : U8) : (byte x).val = x.val := rfl

theorem integerToBytes_eq (x n : ℕ) : Fips204.integerToBytes x n = le n x := Fips204.integerToBytes_form x n

theorem matrix_inj {a a' : Bytes} {j j' : ℕ} (ha : a.length = 8) (ha' : a'.length = 8) (hj : j < 2 ^ 32) (hj' : j' < 2 ^ 32)
    (h : slice (Refine.Digest.frame a j) = slice (Refine.Digest.frame a' j')) : a = a' ∧ j = j' := by
  have e := slice_inj (by rw [matrix_length]; omega) (by rw [matrix_length]; omega) h
  unfold Refine.Digest.frame at e
  simp only [List.append_assoc, List.append_cancel_left_eq, integerToBytes_eq] at e
  obtain ⟨e1, e2⟩ := le_app (by norm_num; omega) (by norm_num; omega) e
  exact ⟨List.append_cancel_left e2, e1⟩

theorem saltFrame_inj {s s' : Bytes} (hs : s.length ≤ 2 ^ 30) (hs' : s'.length ≤ 2 ^ 30)
    (h : slice (saltFrame s) = slice (saltFrame s')) : s = s' := by
  have e := slice_inj (by rw [saltFrame_length]; omega) (by rw [saltFrame_length]; omega) h
  unfold saltFrame at e
  exact (List.append_inj e (by simp [begun_eq, pad, bytesOf_length, le_length])).2

theorem not_matrix_salt (s : SName) (k : ℕ) : ¬ MatrixAt (slice (saltFrame s.1)) k := by
  rintro ⟨z, -, e⟩
  have e' := congrArg (List.take 64) (slice_inj (by rw [matrix_length]; simp) (by rw [saltFrame_length]; have := s.2; omega) e)
  rw [saltFrame_take, matrix_take] at e'
  exact absurd e' (by decide)

theorem matrix_choose {a : Addr} {p : ℕ} (hp : p < 57936)
    (h : MatrixAt (slice (Refine.Digest.frame (List.ofFn a) (p / 64))) (p % 64)) : h.choose = (a, ⟨p, hp⟩) := by
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := matrix_inj (by simp) (by simp) (by omega) (by omega) h2
  refine Prod.ext (List.ofFn_injective e1) (Fin.ext ?_)
  have := h.choose.2.isLt
  dsimp only
  omega

theorem salt_choose {s : SName} {i : Fin 56} (h : SaltAt (slice (saltFrame s.1)) i) : h.choose = (s, i) := by
  obtain ⟨h1, h2⟩ := h.choose_spec
  have := saltFrame_inj (by have := h.choose.1.2; omega) (by have := s.2; omega) h2
  exact Prod.ext (Subtype.ext this) (Fin.ext h1)

theorem sum_digits (n m : ℕ) : ∑ b ∈ Finset.range m, n / 256 ^ b % 256 * 256 ^ b = n % 256 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]; ring

theorem table_of_seeded (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) (h : Sha)
    (hh : ∀ (a : Addr) (j : ℕ), h (slice (Refine.Digest.frame (List.ofFn a) j)) = seeded T salts r (slice (Refine.Digest.frame (List.ofFn a) j))) :
    Registry.table (onBytes h) = T := by
  funext a i
  refine Fin.ext ?_
  have hi := i.isLt
  have key : ∀ b ∈ Finset.range 6, (onBytes h (Refine.Digest.frame (List.ofFn a) ((6 * i + b) / 64)) (.ofNat _ (6 * i + b))).val *
      256 ^ b = (T a i).val / 256 ^ b % 256 * 256 ^ b := fun b hb => by
    have hb := Finset.mem_range.1 hb
    have hp : 6 * i.val + b < 57936 := by omega
    have hm : MatrixAt (slice (Refine.Digest.frame (List.ofFn a) ((6 * i.val + b) / 64))) ((6 * i.val + b) % 64) :=
      ⟨(a, ⟨6 * i.val + b, hp⟩), rfl, rfl⟩
    rw [onBytes, hh, byte_val', Fin.val_ofNat, seeded_byte _ _ _ _ (Nat.mod_lt _ (by norm_num)), dif_pos hm]
    simp only [matrix_choose hp hm]
    have e1 : (⟨(6 * i.val + b) / 6, by omega⟩ : Fin 9656) = i := Fin.ext (by dsimp only; omega)
    rw [e1, show (6 * i.val + b) % 6 = b by omega]
  rw [Registry.table, Fin.val_ofNat, Finset.sum_congr rfl key, sum_digits, Nat.mod_mod_of_dvd _ (by norm_num),
    Nat.mod_eq_of_lt ((T a i).isLt.trans_le (by norm_num))]

theorem table_seeded (G : In → Val) (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) :
    Registry.table (onBytes (patch G (seeded T salts r))) = T :=
  table_of_seeded T salts r _ fun a j => patch_seeded_none (source_matrix a j) G T salts r

theorem sName_val (l : Lst) (hl : l.length ≤ 16320) :
    (sName (_root_.Aggregate.Built.keys l)).1 = l.flatMap (tr ·.1) := by
  have : ∀ pk, (tr pk).length = 64 := fun pk => by
    simp [tr, Shake.shake256, Aggregate.Circuit.bitsToBytes_length, Shake.shake256Bits_length]
  have len : ∀ L : List Bytes, (L.flatMap tr).length = 64 * L.length := fun L => by
    induction L with
    | nil => rfl
    | cons x L ih => rw [List.flatMap_cons, List.length_append, ih, this, List.length_cons]; ring
  show (((l.map Prod.fst).flatMap tr).take (64 * 16320)) = _
  rw [List.take_of_length_le (by rw [len, List.length_map]; omega), List.flatMap_map]

theorem salt_seeded (G : In → Val) (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) (l : Lst)
    (hl : l.length ≤ 16320) : saltOf (patch G (seeded T salts r)) l .Hashed = salts (sName (_root_.Aggregate.Built.keys l)) := by
  funext i
  set s := sName (_root_.Aggregate.Built.keys l)
  have hs : l.flatMap (tr ·.1) = s.1 := (sName_val l hl).symm
  have hk : SaltAt (slice (saltFrame s.1)) i.val := ⟨(s, i), rfl, rfl⟩
  refine Fin.ext ?_
  show (byte ((patch G (seeded T salts r)) (slice (saltFrame (l.flatMap (tr ·.1))))).val[i.val]!).val = _
  rw [hs, patch_seeded_none (source_salt s), byte_val', seeded_byte _ _ _ _ (by omega),
    dif_neg (not_matrix_salt s _), dif_pos hk]
  simp only [salt_choose hk]

def saltsOf (r : Sha) (s : SName) : Salt := fun i => byte (r (slice (saltFrame s.1))).val[i.val]!

theorem six_digits (d : ℕ → ℕ) (hd : ∀ b, d b < 256) {c : ℕ} (hc : c < 6) :
    (∑ b ∈ Finset.range 6, d b * 256 ^ b) / 256 ^ c % 256 = d c := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have := hd 0; have := hd 1; have := hd 2; have := hd 3; have := hd 4; have := hd 5
  interval_cases c <;> norm_num <;> omega

theorem six_lt (d : ℕ → ℕ) (hd : ∀ b, d b < 256) : ∑ b ∈ Finset.range 6, d b * 256 ^ b < 2 ^ 48 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have := hd 0; have := hd 1; have := hd 2; have := hd 3; have := hd 4; have := hd 5
  norm_num; omega

theorem saltsOf_seeded (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) : saltsOf (seeded T salts r) = salts := by
  funext s i
  have hk : SaltAt (slice (saltFrame s.1)) i.val := ⟨(s, i), rfl, rfl⟩
  refine Fin.ext ?_
  rw [saltsOf, byte_val', seeded_byte _ _ _ _ (by omega), dif_neg (not_matrix_salt s _), dif_pos hk]
  simp only [salt_choose hk]

theorem seeded_seeded (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) :
    seeded (Registry.table (onBytes r)) (saltsOf r) (seeded T salts r) = r := by
  funext x
  refine block_ext fun k hk => ?_
  rw [seeded_byte _ _ _ _ hk]
  split_ifs with h1 h2
  · obtain ⟨e1, e2⟩ := h1.choose_spec
    set z := h1.choose
    have hz := z.2.isLt
    rw [Registry.table, Fin.val_ofNat]
    have hd : ∀ b, (onBytes r (Refine.Digest.frame (List.ofFn z.1) ((6 * (z.2.val / 6) + b) / 64))
        (.ofNat _ (6 * (z.2.val / 6) + b))).val < 256 := fun b => Fin.isLt _
    rw [Nat.mod_eq_of_lt (six_lt _ hd), six_digits _ hd (Nat.mod_lt _ (by norm_num)),
      show 6 * (z.2.val / 6) + z.2.val % 6 = z.2.val by omega, onBytes, byte_val', Fin.val_ofNat, e1, e2]
  · obtain ⟨e1, e2⟩ := h2.choose_spec
    rw [saltsOf, byte_val', e2, e1]
  · rw [seeded_byte _ _ _ _ hk, dif_neg h1, dif_neg h2]

def swap3 (p : ((Addr → Digest.Stream) × (SName → Salt)) × Sha) : ((Addr → Digest.Stream) × (SName → Salt)) × Sha :=
  ((Registry.table (onBytes p.2), saltsOf p.2), seeded p.1.1 p.1.2 p.2)

theorem swap3_swap3 : Function.Involutive swap3 := by
  rintro ⟨⟨T, salts⟩, r⟩
  simp only [swap3, table_of_seeded T salts r _ fun _ _ => rfl, saltsOf_seeded, seeded_seeded]

theorem seeded_unif [Fintype (Slice U8)] [Fintype Block] {Q α : Type} {A : Q → Type} (k : Sha → Prog Q A α) :
    (do let T ← sample (unif (Addr → Digest.Stream)); let salts ← sample (unif (SName → Salt))
        let r ← sample (unif Sha); k (seeded T salts r)).Same (do let h ← sample (unif Sha); k h) := by
  have p1 := Prog.Same.sample_pair (unif (Addr → Digest.Stream)) (unif (SName → Salt))
    fun T salts => sample (unif Sha) >>= fun r => k (seeded T salts r)
  have p2 := Prog.Same.sample_pair (unif ((Addr → Digest.Stream) × (SName → Salt))) (unif Sha)
    fun q r => k (seeded q.1 q.2 r)
  have p3 := Prog.Same.sample_pair (unif ((Addr → Digest.Stream) × (SName → Salt))) (unif Sha) fun _ r => k r
  simp only [← unif_prod] at p1 p2 p3
  exact p1.trans <| p2.trans <| (Prog.Same.sample_unif_equiv swap3_swap3.toPerm fun p => k p.2).trans <|
    p3.symm.trans (Prog.Same.sample_const _ _)

theorem patch_seeded_unif [Fintype In] [Fintype (Slice U8)] [Fintype Block] {Q α : Type} {A : Q → Type}
    (k : Sha → Prog Q A α) :
    (do let G ← sample (unif (In → Val)); let T ← sample (unif (Addr → Digest.Stream))
        let salts ← sample (unif (SName → Salt)); let r ← sample (unif Sha); k (patch G (seeded T salts r))).Same
      (do let h ← sample (unif Sha); k h) :=
  (Prog.Same.right _ fun G => seeded_unif fun h => k (patch G h)).trans (patch_unif k)

theorem laid_byte (n : ℕ) (f : ℕ → ℕ) (d : Block) {k : ℕ} (hk : k < 64) :
    (laid n f d).val[k]!.val = if k < n then f k % 256 else d.val[k]!.val := by
  have e : (laid n f d).val = List.ofFn _ := Array.from_val ..
  rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some]
  dsimp only
  split_ifs
  · exact byte_mk _
  · rfl

theorem streamAt_saltFrame (s : SName) : streamAt (slice (saltFrame s.1)) = none := by
  unfold streamAt
  rw [dif_neg]
  rintro ⟨z, e⟩
  have e' := congrArg (List.take 64) (slice_inj (by rw [matrix_length]; simp) (by rw [saltFrame_length]; have := s.2; omega) e)
  rw [saltFrame_take, matrix_take] at e'
  exact absurd e' (by decide)

theorem saltAt_salt (s : SName) : saltAt (slice (saltFrame s.1)) = some s := by
  have h : ∃ z : SName, slice (saltFrame z.1) = slice (saltFrame s.1) := ⟨s, rfl⟩
  unfold saltAt
  rw [dif_pos h]
  exact congrArg some (Subtype.ext (saltFrame_inj (by have := h.choose.2; omega) (by have := s.2; omega) h.choose_spec))

theorem seeded_stream {x : Slice U8} {z : Addr × Fin 906} (h : streamAt x = some z) (T : Addr → Digest.Stream)
    (salts : SName → Salt) (r : Sha) : seeded T salts r x = laid (57936 - 64 * z.2)
      (fun k => (T z.1 (.ofNat _ ((64 * z.2 + k) / 6))).val / 256 ^ ((64 * z.2 + k) % 6)) (r x) := by
  have hx : slice (Refine.Digest.frame (List.ofFn z.1) z.2) = x := by
    unfold streamAt at h
    split at h
    · rename_i c
      exact Option.some.inj h ▸ c.choose_spec
    · cases h
  have hz := z.2.isLt
  refine block_ext fun k hk => ?_
  rw [seeded_byte _ _ _ _ hk, laid_byte _ _ _ hk]
  by_cases hp : 64 * z.2.val + k < 57936
  · have e1 : (64 * z.2.val + k) / 64 = z.2.val := by omega
    have e2 : (64 * z.2.val + k) % 64 = k := by omega
    have hm : MatrixAt x k := ⟨(z.1, ⟨_, hp⟩), e2, by rw [← hx]; exact congrArg (fun j => slice (Refine.Digest.frame _ j)) e1⟩
    have hc : hm.choose = (z.1, ⟨_, hp⟩) := by
      obtain ⟨h1, h2⟩ := hm.choose_spec
      have := hm.choose.2.isLt
      obtain ⟨a1, a2⟩ := matrix_inj (by simp) (by simp) (by omega) (by omega) (h2.trans hx.symm)
      exact Prod.ext (List.ofFn_injective a1) (Fin.ext (by dsimp only; omega))
    rw [dif_pos hm, if_pos (by omega)]
    simp only [hc]
    rw [show (Fin.ofNat 9656 ((64 * z.2.val + k) / 6)) = ⟨(64 * z.2.val + k) / 6, by omega⟩ from
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)])]
  · rw [dif_neg, dif_neg, if_neg (by omega)]
    · rintro ⟨y, -, e⟩
      rw [← e, streamAt_saltFrame] at h
      cases h
    · rintro ⟨y, h1, h2⟩
      have := y.2.isLt
      obtain ⟨-, a2⟩ := matrix_inj (by simp) (by simp) (by omega) (by omega) (h2.trans hx.symm)
      omega

theorem not_matrix_of_stream {x : Slice U8} (h : streamAt x = none) (k : ℕ) : ¬ MatrixAt x k := by
  rintro ⟨y, -, e⟩
  unfold streamAt at h
  rw [dif_pos ⟨(y.1, ⟨y.2 / 64, by have := y.2.isLt; omega⟩), e⟩] at h
  cases h

theorem seeded_salt {x : Slice U8} {z : SName} (h₀ : streamAt x = none) (h : saltAt x = some z) (T : Addr → Digest.Stream)
    (salts : SName → Salt) (r : Sha) : seeded T salts r x = laid 56 (fun k => salts z (.ofNat _ k)) (r x) := by
  have hx : slice (saltFrame z.1) = x := by
    unfold saltAt at h
    split at h
    · rename_i c
      exact Option.some.inj h ▸ c.choose_spec
    · cases h
  subst hx
  refine block_ext fun k hk => ?_
  rw [seeded_byte _ _ _ _ hk, laid_byte _ _ _ hk, dif_neg (not_matrix_of_stream h₀ k)]
  by_cases hp : k < 56
  · have hs : SaltAt (slice (saltFrame z.1)) (⟨k, hp⟩ : Fin 56).val := ⟨(z, ⟨k, hp⟩), rfl, rfl⟩
    rw [dif_pos hs, if_pos hp, Nat.mod_eq_of_lt (salts _ _).isLt]
    simp only [salt_choose hs]
    rw [show Fin.ofNat 56 k = ⟨k, hp⟩ from Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hp])]
  · rw [dif_neg, if_neg hp]
    rintro ⟨y, h1, -⟩
    have := y.2.isLt
    omega

theorem seeded_other {x : Slice U8} (h₀ : streamAt x = none) (h : saltAt x = none) (T : Addr → Digest.Stream)
    (salts : SName → Salt) (r : Sha) : seeded T salts r x = r x :=
  block_ext fun k hk => by
    rw [seeded_byte _ _ _ _ hk, dif_neg (not_matrix_of_stream h₀ k), dif_neg]
    rintro ⟨y, -, e⟩
    rw [← e, saltAt_salt] at h
    cases h

theorem hashed_seeded (G : In → Val) (T : Addr → Digest.Stream) (salts : SName → Salt) (r : Sha) (z : SName) :
    (fun i : Fin 56 => onBytes (patch G (seeded T salts r)) (saltFrame z.1) (i.castLE (by norm_num))) = salts z := by
  funext i
  rw [onBytes, patch_seeded_none (source_salt z)]
  exact congrFun (congrFun (saltsOf_seeded T salts r) z) i

end Refine.Aggregate
