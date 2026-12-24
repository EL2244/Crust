import Refine.Nunatak.Witness.Keygen
import Refine.Nunatak.Statement.KeygenServed
import Refine.Nunatak.Proof.Joins.Keygen
import Refine.Nunatak.Proof.Keygen.ValidBytes
/-! # The outside calls of the game of key generation can be met: each hash reads the table at the call that its bytes name -/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
  Nunatak.Engine.Keygen Game

/-! ## A stream that repeats 64 bytes -/

def again (x : Bytes) : Flow := fun j => x.getD (j % 64) 0
def laneOf (x : Bytes) (l : ℕ) : U64 := ⟨BitVec.ofNat 64 (number ((x.drop (8 * l)).take 8))⟩
def streamOf (x : Bytes) : mldsa.keccak.Stream :=
  ⟨.from ((List.range 25).map (laneOf x)) (by simp), 64#usize, 0#usize, 0#usize⟩
theorem digit_getD (y : Bytes) (m : ℕ) : number y / 256 ^ m % 256 = (y.getD m 0).val := by
  by_cases h : m < y.length
  · rw [number_digit y m h, List.getD_eq_getElem _ _ h]
  · rw [Nat.div_eq_of_lt ((number_lt y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      List.getD_eq_default _ _ (by omega)]; rfl
theorem gives_again (x : Bytes) : Mldsa.Gives (streamOf x) (again x) 0 := by
  have e : Fips204.Keccak.keccakP 0 = id := funext fun _ => Fips204.Keccak.keccakP_form (by decide) _
  refine ⟨show Mldsa.Rate 64 from ⟨by decide, by decide, by decide⟩, show 0 ≤ 24 by decide, show 0 ≤ 64 by decide,
    Mldsa.st (streamOf x).state, 0, fun j => ?_, rfl, rfl⟩
  show x.getD (j % 64) 0 = Fips204.Keccak.readByte ((Fips204.Keccak.keccakP 0)^[j / 64] _) (j % 64)
  rw [e, Function.iterate_id]
  have lt : j % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize j % 64 = m at lt
  have l : Fips204.Keccak.lane (Mldsa.st (streamOf x).state) (m / 8) = (laneOf x (m / 8)).bv := by
    have : m / 8 < 25 := by omega
    simp [Fips204.Keccak.lane, Mldsa.st, streamOf, this]
  have top : number ((x.drop (8 * (m / 8))).take 8) < 2 ^ 64 :=
    (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 8 _))
  refine Fin.ext ?_
  rw [Fips204.Keccak.readByte, id, l, Fin.val_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_mul]
  show _ = (BitVec.ofNat 64 _).toNat / 256 ^ (m % 8) % 256
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt top, digit_getD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.mod_lt m (by decide : 0 < 8), if_true, List.getElem?_drop,
    Nat.div_add_mod]
theorem fix_again {n : ℕ} (h : n ≤ 64) (c : Fin n → Fin 256) : fix n (Mldsa.read (again (.ofFn c)) 0 n) = c := by
  rw [Mldsa.read, fix_ofFn]
  funext i
  have := i.2
  simp [again, Nat.mod_eq_of_lt (show i.val < 64 by omega)]

/-! ## Hashes from tables -/

variable {B : Hashes}
variable (B) in
/-- The valid call that a hash, a key and an input name, if there is one. -/
def named (y : Fin 4 × Bytes × Bytes) : Option (Call field (kem B)) :=
  if h : ∃ x, Valid x ∧ callBytes x = y then some h.choose else none
theorem named_call {x : Call field (kem B)} (h : Valid x) : named B (callBytes x) = some x := by
  have e : ∃ y, Valid y ∧ callBytes y = callBytes x := ⟨x, h, rfl⟩
  rw [named, dif_pos e, callBytes_inj e.choose_spec.1 h e.choose_spec.2]
def replyBytes : (x : Call field (kem B)) → x.Reply → Bytes
  | .sha .., r | .digest .., r => str64 r
  | .salt .., r | .macT .., r => str32 r
  | .macRho .., r => rhoBytes r
  | .chain .., _ => []
variable (T : Tables B) (n : Str32) (cs : Party → (kem B).Coins)
def look (m : ℕ) (y : Fin 4 × Bytes × Bytes) : Fin m → Fin 256 := fix m ((named B y).elim [] fun x => replyBytes x (T x))
def chainOf (s x : Bytes) : Weights field × Str32 × FqE :=
  match named B (3, s, x) with
  | some (.chain s h) => T (.chain s h)
  | _ => (0, 0, fq p11)
/-- The bytes of the streams of a party's own seed, and none for the other labels. -/
def source (l : Bytes) (m : ℕ) : Bytes :=
  if l = label "kem" then .ofFn (cs (.ofNat 3 m)).1 else if l = label "coins" then .ofFn (cs (.ofNat 3 m)).2 else []
/-- The labels of the streams of a party's own seed that the game draws. -/
def Own (l : Bytes) : Prop := l = label "kem" ∨ l = label "coins"
def hashes : Hashes := { B with
  str k s l m := if Own l then again (source cs l m) else B.str k s l m
  sha x := if x.length = 96 then B.sha x else .ofFn (look T 64 (0, [], x))
  digest k x := .ofFn (look T 64 (1, k, x))
  mac k l d := if l = label "open" then look T 32 (2, k, d) else B.mac k l d
  weights s g j := weightSeq (chainOf T s g).1 j
  head s g := str32 (chainOf T s g).2.1
  point s x := (chainOf T s x).2.2
  hedge _ _ _ := str32 n }
/-- The words of an element. -/
def words11 (e : FqE) : Std.Array U32 11#usize :=
  .from (List.ofFn fun i : Fin 11 => ⟨BitVec.ofNat 32 (fqCoeffs e i).val⟩) (by simp)
theorem words11_val (e : FqE) (i : Fin 11) : ((words11 e).val[i.val]!).val = (fqCoeffs e i).val := by
  have : (words11 e).val[i.val]! = ⟨BitVec.ofNat 32 (fqCoeffs e i).val⟩ := by
    unfold words11
    rw [Std.Array.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.2]; rfl
  rw [this]
  exact u32_mk_val _ ((ZMod.val_lt _).trans (by norm_num [q]))
theorem words11_spec (e : FqE) : Canonical (words11 e) ∧ fq (words11 e) = e :=
  ⟨fun i h => (words11_val e ⟨i, h⟩).trans_lt (ZMod.val_lt _), by
    rw [fq, ← fqOf_fqCoeffs e]
    exact congrArg fqOf (funext fun i => by rw [fqOf_fqCoeffs, words11_val, ZMod.natCast_zmod_val])⟩
variable (K : nunatak.Ext)
def calls : nunatak.Ext := { K with
  hash_stream := fun k s l m => if Own (bytes l.val) then ok (streamOf (source cs (bytes l.val) m.val)) else K.hash_stream k s l m
  hash_sid := fun x => if (bytes x.val).length = 96 then K.hash_sid x else ok (arr 64#usize (look T 64 (0, [], bytes x.val)))
  hash_digest := fun k x => ok (arr 64#usize (look T 64 (1, bytes k.val, bytes x.val)))
  hash_mac := fun k l d => ok (arr 32#usize ((hashes T n cs).mac (bytes k.val) (bytes l.val) (bytes d.val)))
  hash_oracle_residues := fun s g m => ok (.from ((List.range m.val).map fun j =>
    words11 ((hashes T n cs).weights (bytes s.val) (bytes g.val) j)) (by simp; scalar_tac))
  hash_coin_head := fun s g => ok (arr 32#usize (fix 32 (str32 (chainOf T (bytes s.val) (bytes g.val)).2.1)))
  hash_point_residues := fun s x => ok (words11 (chainOf T (bytes s.val) (bytes x.val)).2.2)
  hash_hedge := fun _ _ _ => ok (arr 32#usize (fix 32 (str32 n))) }
theorem str_other {l : String} (h : label l ≠ label "kem" ∧ label l ≠ label "coins") (k s m) :
    (hashes T n cs).str k s (label l) m = B.str k s (label l) m := if_neg (not_or.2 h)
theorem chainOf_cases (s x : Bytes) : (∃ s' h, chainOf T s x = T (.chain s' h)) ∨ chainOf T s x = (0, 0, fq p11) := by
  unfold chainOf
  generalize named B (3, s, x) = o
  rcases o with _ | _ | _ | _ | _ | _ | _
  all_goals first | exact .inr rfl | exact .inl ⟨_, _, rfl⟩
theorem calls_run (R : @Runs K B) (P : Points B T) : @Runs (calls T n cs K) (onto B (hashes T n cs)) := by
  refine @Runs.mk (calls T n cs K) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (@Runs.coins K B R) (@Runs.sizes K B R)
    (@Runs.publicKey K B R) (@Runs.encaps K B R) (@Runs.decaps K B R) (@Runs.belowQ K B R)
    (@Runs.below K B R) ?_
  · intro k s l m
    show spec (ite (Own (bytes l.val)) _ _) fun st => Mldsa.Gives st (ite (Own (bytes l.val)) _ _) 0
    split
    exacts [(spec_ok _).2 (gives_again _), @Runs.stream K B R k s l m]
  · intro x
    show spec (ite ((bytes x.val).length = 96) _ _) fun r : Std.Array U8 64#usize =>
      bytes r.val = ite ((bytes x.val).length = 96) _ _
    split
    exacts [@Runs.sha K B R x, (spec_ok _).2 (bytes_arr ..)]
  · intro k x; exact (spec_ok _).2 (bytes_arr ..)
  · intro k l d; exact (spec_ok _).2 (bytes_arr ..)
  · intro s g m _
    refine (spec_ok _).2 ⟨by simp, fun j h => ?_⟩
    simp only [alloc.vec.Vec.from_val, List.getElem_map, List.getElem_range]
    exact words11_spec _
  · intro s g; exact (spec_ok _).2 ((bytes_arr ..).trans (ofFn_fix _ _ (str32_length _)))
  · intro s x
    refine (spec_ok _).2 ⟨(words11_spec _).1, (words11_spec _).2, ?_⟩
    rw [(words11_spec _).2]
    rcases chainOf_cases T (bytes s.val) (bytes x.val) with ⟨s', h, e⟩ | e <;> rw [e]
    exacts [P _ _, ((spec_ok _).1 (@Runs.point (XX K) HH (runs K) s x)).2.2]
  · intro a b c; exact (spec_ok _).2 ((bytes_arr ..).trans (ofFn_fix _ _ (str32_length _)))
  · intro k s m m'
    obtain ⟨a, b⟩ := @Runs.plenty K B R k s m m'
    refine ⟨by rwa [str_other T n cs (l := "digit") (by decide +kernel)], fun l hl => ?_⟩
    have : label l ≠ label "kem" ∧ label l ≠ label "coins" := by revert l; decide +kernel
    rw [str_other T n cs this]
    exact b l hl
theorem bitsOf_fix (a m : ℕ) (x : Bytes) (h : a ≤ 8 * m) : bitsOf a (List.ofFn (fix m x)) = bitsOf a x := by
  funext i
  have := i.2
  have : i.val / 8 < m := by omega
  simp [bitsOf, Rust.fix, this]
theorem look_call (m : ℕ) {x : Call field (kem B)} (h : Valid x) : look T m (callBytes x) = fix m (replyBytes x (T x)) := by
  rw [look, named_call h]; rfl
theorem mac_open (k d : Bytes) : (hashes T n cs).mac k (label "open") d = look T 32 (2, k, d) := by
  simp only [hashes, if_true]
theorem hashes_tables (x : Call field (kem B)) (h : Valid x) : oracle (onto B (hashes T n cs)) x = T x := by
  cases x with
  | sha ρ b₀ b₁ =>
    have long : (requestBytes ρ b₀ b₁).length ≠ 96 := by
      have : (ascii "nunatak/keygen").length = 14 := by decide +kernel
      simp [requestBytes, List.finRange_succ, helloBytes, str32_length, this]
      omega
    refine (congrArg read64 (if_neg long)).trans ?_
    exact ((congrArg (fun f => read64 (.ofFn f)) (look_call T 64 h)).trans (bitsOf_fix 512 64 _ le_rfl)).trans (read64_str64' _)
  | digest k x =>
    exact ((congrArg (fun f => read64 (.ofFn f)) (look_call T 64 h)).trans (bitsOf_fix 512 64 _ le_rfl)).trans (read64_str64' _)
  | salt k δ =>
    exact ((congrArg (fun f => read32 (.ofFn f)) (look_call T 64 h)).trans (bitsOf_fix 256 64 _ (by omega))).trans
      (read32_str32' _)
  | macRho k x => exact (mac_open T n cs _ _).trans ((look_call T 32 h).trans (fix_rhoBytes' _))
  | macT k x =>
    show read32 (.ofFn ((hashes T n cs).mac (str32 k) (label "open") (packQ x))) = _
    rw [mac_open, show look T 32 (2, str32 k, packQ x) = _ from look_call T 32 h]
    exact (bitsOf_fix 256 32 _ le_rfl).trans (read32_str32' _)
  | chain s l =>
    have e : chainOf T (str64 s) (l.flatMap itemBytes) = T (.chain s l) := by
      unfold chainOf
      rw [show named B (3, str64 s, l.flatMap itemBytes) = _ from named_call h]
    show ((fun j : Fin 704 => weightSeq (chainOf T _ _).1 j.val), read32 (str32 (chainOf T _ _).2.1), (chainOf T _ _).2.2) = _
    rw [e, read32_str32']
    exact Prod.ext (funext fun j => dif_pos j.2) rfl
theorem hashes_records : record (onto B (hashes T n cs)) = record B := by
  funext k s
  simp only [record, oneUse, str_other T n cs (l := "pair") (by decide +kernel), str_other T n cs (l := "digit") (by decide +kernel),
    str_other T n cs (l := "dealt") (by decide +kernel), str_other T n cs (l := "piece") (by decide +kernel),
    str_other T n cs (l := "rho") (by decide +kernel), str_other T n cs (l := "proof") (by decide +kernel),
    str_other T n cs (l := "salt") (by decide +kernel), str_other T n cs (l := "held") (by decide +kernel),
    str_other T n cs (l := "open") (by decide +kernel), str_other T n cs (l := "echo") (by decide +kernel),
    str_other T n cs (l := "seal") (by decide +kernel)]
/-- **A value of Outside.** -/
def outside (R : @Runs K B) : Outside B where
  X T n cs := calls T n cs K
  H := hashes
  runs T n cs := calls_run T n cs K R
  tables T n cs x h := hashes_tables T n cs x (proper_iff.1 ((proper_iff (H := onto B (hashes T n cs))).2 h))
  records := hashes_records
  links T n cs := ⟨by
    funext st r i j d
    have : label "link" ≠ label "open" := by decide +kernel
    have o : label "link" ≠ label "kem" ∧ label "link" ≠ label "coins" := by decide +kernel
    have m (k d) : (hashes T n cs).mac k (label "link") d = B.mac k (label "link") d := by
      simp only [hashes, if_neg this]
    simp only [tagOn, oneUse, str_other T n cs o, m], fun st r i j tag x l => by
    have : label "pad" ≠ label "kem" ∧ label "pad" ≠ label "coins" := by decide +kernel
    have e : (hashes T n cs).sha (str64 st.sid ++ tag) = B.sha (str64 st.sid ++ tag) := if_pos (by simp [str64_length, l])
    simp only [padded, str_other T n cs this, e]⟩
  own T n cs := ⟨read32_str32' n, funext fun j => by
    have e : Fin.ofNat 3 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    have a : source cs (label "kem") j = .ofFn (cs j).1 := by rw [source, if_pos rfl, e]
    have b : source cs (label "coins") j = .ofFn (cs j).2 := by rw [source, if_neg (by decide +kernel), if_pos rfl, e]
    refine Prod.ext ((congrArg (fun f => fix 64 (Mldsa.read f 0 64)) (if_pos (.inl rfl))).trans ?_)
      ((congrArg (fun f => fix 32 (Mldsa.read f 0 32)) (if_pos (.inr rfl))).trans ?_)
    exacts [((congrArg (fun x => fix 64 (Mldsa.read (again x) 0 64)) a).trans (fix_again le_rfl _)),
      (congrArg (fun x => fix 32 (Mldsa.read (again x) 0 32)) b).trans (fix_again (by omega) _)]⟩
theorem takes : Takes HH := ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ _ e => by cases e⟩
/-- The premises on the outside calls of the game hold together. -/
def Outer : Prop := nunatak.Ext → ∃ B : Hashes, Nonempty (Outside B) ∧ Takes B
theorem outer : Outer := fun K => ⟨HH, ⟨outside (XX K) (runs K)⟩, takes⟩
theorem keygenServed : KeygenServed := fun A kem pk en de K =>
  (keygenJoins A kem pk en de K).imp fun _ h => ⟨h.2, ⟨outside _ h.1⟩⟩

end Refine.Nunatak.Keygen.Witness
