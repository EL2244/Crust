import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.Lasts
import Cost.Proof.Range.LateTools
import Cost.Proof.Range.Places
import Cost.Proof.Range.Tests
import RangeKeys.Proof.HashedPlain
/-! # Lists, records and strings as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Cost.Nilas (size_fn size_nat code_pair code_some code_of_sized sized_of_code ev_join dig_size)
open Cost.Nilas.Core (code_fst code_snd)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
variable {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n N j b : ℕ}

theorem size_fin {n : ℕ} (h : n ≤ 128) (i : Fin n) : (code i).size ≤ 8 := size_nat (k := 7) (i.isLt.trans_le h)
theorem code_test (p : Prop) [Decidable p] : code (decide p) = code p := by by_cases h : p <;> simp [code, h]
/-- The code of a set, from its table, and back. -/
theorem set_store (n : ℕ) (h : n ≤ 128) : Made 100 fun c => ∀ E (S : Finset (Fin n)) w, asSet S w → Ev E w S (sized 400) c 14000 := by
  have : Sized (.num n) 9 := sized_num' (h.trans_lt (by decide))
  refine ⟨_, fun E S w p => Ev.le (sized_of_code (b := 400) ((ev_store (f := fun i => decide (i ∈ S)) h (ev_id fun i => (p i).trans (code_test _).symm)).as (e' := S) fun _ => id) ((size_fn (b := 2) fun _ => Small.out _).trans
    (by omega))) (by norm_num [size_log]), Sized.out.trans (by decide +kernel)⟩
theorem set_load (n : ℕ) (h : n ≤ 128) : Made 100 fun c => ∀ E (S : Finset (Fin n)), Ev E (code S) S asSet c 10000 := by
  have : Sized (.num n) 9 := sized_num' (h.trans_lt (by decide))
  exact ⟨_, fun E S => ((ev_load (f := fun i => decide (i ∈ S)) h (ev_id rfl)).as fun _ p i => (p i).trans (code_test _)).le (by norm_num [size_log]), Sized.out.trans (by decide +kernel)⟩
/-- On the code of the places of a list: the set of corrupt places, and the test that the list is sound. -/
theorem bad_made (n : ℕ) (h : n ≤ 128) : Made 200 fun c => ∀ E k (f : Fin n → Option (Fin k)), Ev E (code f) ({i | f i = none} : Finset (Fin n)) asSet c 24000 := by
  have : Sized (.num n) 9 := sized_num' (h.trans_lt (by decide))
  refine ⟨_, fun E k f => (((ev_load h (ev_id (E := E) (x := f) rfl)).comp fun w p => ev_table (f := fun i => f i = none) (r := sized 2) h fun i =>
    ev_none (ev_get (ev_fst p) (ev_snd ⟨rfl, size_fin h i⟩))).as fun _ p i => (p i).1.trans (congrArg code (propext (by simp)))).le (by norm_num [size_log]),
    Sized.out.trans (by decide +kernel)⟩
theorem size_seat {k : ℕ} (hk : k ≤ 2 ^ 20) (o : Option (Fin k)) : (code o).size ≤ 24 := by
  cases o with
  | none => exact (by decide : 1 ≤ 24)
  | some x => have := size_nat (k := 20) (x.isLt.trans_le hk); change 2 + (code x.val).size + 1 ≤ _; omega
theorem sound_made (n f : ℕ) (h : n ≤ 128) (hf : f ≤ 42) : Made 500 fun c => ∀ E k, k ≤ 2 ^ 20 → ∀ g : Fin n → Option (Fin k),
    Ev E (code g) (#({i | g i = none} : Finset (Fin n)) ≤ f ∧ ∀ i j x, g i = some x → g j = some x → i = j) (sized 2) c 4000000 := by
  have : Sized (.num n) 9 := sized_num' (h.trans_lt (by decide))
  have : Sized (.num f) 7 := sized_num' (hf.trans_lt (by decide))
  apply Exists.intro
  refine ⟨fun E k hk g => ?_, ?_⟩
  · refine ((ev_load h (ev_id (E := E) (x := g) rfl)).comp fun w p => by
      have cnt := evCount (E := E) (v := w) (g := fun i => g i = none) (d := fun _ => ⟨inferInstance⟩) (hn := up_num h) (h := fun ⟨i, _, ok⟩ => by
        obtain ⟨rfl, -⟩ := ok
        exact ev_none (ev_get (ev_fst p) (ev_snd ⟨rfl, size_fin h i⟩)))
      have cnt' := cnt.as (r' := sized 9) (e' := #({i | g i = none} : Finset (Fin n))) fun _ u => ⟨u.1, u.1 ▸ size_nat (k := 8) (u.2.trans_lt (by decide))⟩
      have at' (i j : Fin n) : Ev E (pair (pair w (code i)) (code j)) (g i) (sized 24) _ _ :=
        sized_of_code (ev_get (Short.ev_ff p) (ev_sf ⟨rfl, size_fin h i⟩)) (size_seat hk _)
      have at'' (i j : Fin n) : Ev E (pair (pair w (code i)) (code j)) (g j) (sized 24) _ _ :=
        sized_of_code (ev_get (Short.ev_ff p) (ev_snd ⟨rfl, size_fin h j⟩)) (size_seat hk _)
      have two := ev_all (up_num h) fun i => ev_all (up_num h) fun j => ev_or (ev_none (code_of_sized (at' i j))) (ev_or (ev_not (ev_same (p := g i = g j) (at' i j) (at'' i j)
        ⟨code_inj, congrArg _⟩)) (ev_same (p := i = j) (ev_sf ⟨rfl, size_fin h i⟩) (ev_snd ⟨rfl, size_fin h j⟩) ⟨code_inj, congrArg _⟩))
      exact (ev_and (ev_le cnt' (ev_num f 6 (by omega))) two).test (p' := #({i | g i = none} : Finset (Fin n)) ≤ f ∧ ∀ i j x, g i = some x → g j = some x → i = j)
        (and_congr_right fun _ => forall₂_congr fun i j => ⟨fun u x a b => by rcases u with u | u | u; exacts [absurd (a.symm.trans u) nofun, absurd (a.trans b.symm) u, u], fun u => by
          cases e : g i with
          | none => exact .inl rfl
          | some x => exact .inr (or_iff_not_imp_left.2 fun w => u x e (not_not.1 w).symm)⟩)).le (by norm_num [wd_eq, size_log])
  · exact Sized.out.trans (by decide +kernel)
abbrev chunkCode (n : ℕ) (c : Code) : Code := upToBy (.num n) (.num 1) (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair .snd (.comp c .fst)))
/-- Short strings, side by side. -/
theorem ev_chunks {f : Fin n → Bytes} (h : n ≤ 128) (l : ∀ i, (f i).length ≤ 2) (hf : ∀ i, Ev E (pair v (code i)) (f i) (sized 18) c m) :
    Ev E v (List.ofFn f).flatten (sized 2050) (chunkCode n c) (128 * (m + 20700) + 30) := by
  have len (i : ℕ) : ((List.ofFn f).take i).flatten.length ≤ 2 * i := by
    rw [List.length_flatten]
    refine (List.sum_le_card_nsmul _ 2 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hy); exact l k
  refine (Ev.upToBy (N := 128) (fun i s => sized 2050 ((List.ofFn f).take i).flatten s) (up_num h).ev (inferInstance : Ev E v ([] : Bytes) (sized 2) _ _)
    (fun _ p => sized_le (by decide) p) (m := m + 20620) (fun i hi s p => ?_) fun s p => by rwa [List.take_of_length_le (by simp)] at p).le
      (by (conv_lhs => norm_num [size_log]); omega)
  have e : ((List.ofFn f).take (i + 1)).flatten = ((List.ofFn f).take i).flatten ++ f ⟨i, hi⟩ := by
    rw [List.take_add_one, List.flatten_append]; simp [hi]
  exact ((ev_join (ev_snd p) (ev_up (hf ⟨i, hi⟩))).as fun _ u => e ▸ sized_pack.2 ⟨u.1, by have := len (i + 1); rw [e] at this; omega⟩).le (by omega)
/-- The code of a record with the corrupt places `S` and the name `d`. -/
def record (S : Finset (Fin n)) (d : Dig) : Bytes := List.ofFn (fun i : Fin n => (if i ∈ S then none else some i).elim (0 : Fin 256) fun j => .ofNat 256 (j + 1)) ++
  (List.ofFn d).flatMap ([1, ·]) ++ [0]
theorem record_length (S : Finset (Fin n)) (d : Dig) : (record S d).length = n + 129 := by simp [record, List.length_flatMap]
theorem pair_ev {n : ℕ} (d : Fin n → Fin 256) (i : Fin n) (hn : n ≤ 64 := by decide) : Ev E (pair (pair v (code d)) (code i)) ([1, d i] : Bytes) (sized 18)
    (ap .add (.num 65537) (ap .shl (byteOf (.comp .snd .fst) .snd) (.num 8))) 1300 := by
  have a : Ev E (pair (pair v (code d)) (code i)) (pack (List.ofFn d)) (sized 514) _ _ := ev_sf ⟨rfl, (Small.out d).trans (by omega)⟩
  have b : Ev E (pair (pair v (code d)) (code i)) i.val (sized 8) _ _ := ev_snd ⟨rfl, size_fin (by omega) i⟩
  have c := (a.byte b).shl (Cost.ev_num 8 5) le_rfl
  have e := Cost.ev_num (E := E) (v := pair (pair v (code d)) (code i)) 65537 18 (by decide +kernel)
  rw [pack_byte (by simp), show ((List.ofFn d).getD i.val 0).val = (d i).val by simp] at c
  exact ((inferInstance : Ev E _ (65537 + (d i).val * 2 ^ 8) _ _ _).as fun _ u => sized_pack.2 ⟨u.1.trans (congrArg num (by simp [pack, Nat.ofDigits]; omega)), le_rfl⟩).le (by decide +kernel)
theorem record_made (n : ℕ) (h : n ≤ 128) : Made 500 fun c => ∀ E (S : Finset (Fin n)) (d : Dig) w, asSet S w → Ev E (pair w (code d)) (record S d) (sized 2100) c 5800000 := by
  have : Sized (.num n) 9 := sized_num' (h.trans_lt (by decide))
  apply Exists.intro
  refine ⟨fun E S d w p => ?_, ?_⟩
  · let g (i : Fin n) : Fin 256 := (if i ∈ S then none else some i).elim (0 : Fin 256) fun j => .ofNat 256 (j + 1)
    have one := ev_chunks (E := E) (v := pair w (code d)) (f := fun i => [g i]) h (fun _ => by simp) fun i => by
      have s := Nat.size_le.2 (show i.val < 2 ^ 7 from i.isLt.trans_le h)
      exact (evMem (h := Short.ev_ff p) (h' := ev_snd ⟨rfl, size_fin h i⟩)).branch (c' := .num 256) (c'' := ap .add .snd (.num 257)) (m' := 10) (m'' := 40) (fun _ => test_zero)
        (fun e => ⟨_, _, rfl, by rw [show g i = 0 by simp [g, e]]; exact sized_pack.2 ⟨rfl, by decide⟩, by decide⟩) fun e => ⟨num (i.val + 257), _, rfl, by
          rw [show g i = ⟨i.val + 1, by omega⟩ from Fin.ext (by simp [g, e]; omega)]; exact sized_pack.2 ⟨congrArg num (by simp [pack, Nat.ofDigits]), by simp⟩, by
            change 1 + (Nat.size 257 + 1) + 1 + (i.val.size + Nat.size 257 + 1) + 1 ≤ _; rw [show Nat.size 257 = 9 by decide +kernel]; omega⟩
    have two := ev_chunks (E := E) (v := pair w (code d)) (f := fun i => [1, d i]) (show 64 ≤ 128 by decide) (fun _ => le_rfl) fun i => pair_ev d i
    refine ((ev_join (ev_join one two) (ev_word (k := 1) [0] le_rfl)).as fun _ u => ?_).le (by norm_num [wd_eq, size_log])
    have e : (List.ofFn fun i => [g i]).flatten ++ (List.ofFn fun i => [1, d i]).flatten ++ [0] = record S d := by
      rw [record, List.flatMap_def, List.map_ofFn, show (List.ofFn fun i => [g i]) = (List.ofFn g).map ([·]) by rw [List.map_ofFn]; rfl, ← List.flatMap_def, List.flatMap_singleton']; rfl
    rw [e] at u; exact sized_pack.2 ⟨u.1, by rw [record_length]; omega⟩
  · exact Sized.out.trans (by decide +kernel)
theorem body_ofFn : ∀ {n : ℕ} (d : Fin n → Fin 256), body (List.ofFn d) = ∑ i, (d i).val * 256 ^ i.val
  | 0, _ => by simp [body]
  | n + 1, d => by
    rw [List.ofFn_succ, body_cons, body_ofFn, Fin.sum_univ_succ, mul_sum]
    exact congrArg₂ (· + ·) (by simp) (sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring)
theorem code_index (d : Dig) : code d = num ((Hashed.Plain.index d).val + 2 ^ 512) :=
  congrArg num ((pack_eq _).trans (by rw [List.length_ofFn, body_ofFn, Hashed.Plain.index_val]; rfl))
/-- The string of a vouch, on the code of (the digest, the key, the terms). -/
theorem vouch_made (pre : Bytes) (h : pre.length ≤ 90) : Made 6500 fun c => ∀ E B (d : Dig) (pk : PK) (terms : Bytes), (code terms).size ≤ B →
    Ev E (code (d, pk, terms)) (Hashed.Plain.vouch pre d pk terms) (sized (B + 17000)) c (6600000 + 2 * B) := by
  have : Sized (word pre) 722 := ⟨Sized.out.trans (by omega)⟩
  refine ⟨_, fun E B d pk terms l => ((ev_join (ev_join (ev_join (ev_word (k := 90) pre h) (rd (x := List.ofFn d) (r := sized 514) .fst 1 ⟨rfl, dig_size d⟩))
    ((evAfter (c' := .comp .fst .snd) (k := 3) (key_load.spec E pk) rfl).comp (pkEncode_made.spec E _))) (rd (x := terms) (r := sized B) (.comp .snd .snd) 3 ⟨rfl, l⟩)).as
      fun _ => sized_le (by omega)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem free_made (pre : Bytes) (h : pre.length ≤ 90) : Made 1500 fun c => ∀ E B (m : Bytes) w, sized B m w →
    Ev E w (¬ (pre <+: m ∧ pre.length + 64 + 1952 ≤ m.length)) (sized 2) c (2 ^ 13 + 2 ^ 5 * B) := by
  have s : pre.length.size ≤ 7 := Nat.size_le.2 (by omega)
  have : Sized (.num pre.length) 8 := ⟨Nat.succ_le_succ s⟩
  have : Sized (word pre) 722 := ⟨Sized.out.trans (by omega)⟩
  apply Exists.intro
  refine ⟨fun E B m w p => ?_, ?_⟩
  · have a : Ev E w m (sized B) .id 1 := ev_id p
    have d : Ev E w pre.length (sized 8) (.num pre.length) 8 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, Nat.succ_le_succ s⟩
    have f : Ev E w pre (sized (8 * 90 + 2)) _ _ := ev_word _ h
    have t : Ev E w (¬ (m.take pre.length = pre ∧ pre.length + 2016 ≤ m.length)) (sized 2) _ _ := inferInstance
    refine Ev.le (t.test (not_congr (and_congr_left' (List.prefix_iff_eq_take.trans eq_comm).symm))) ?_
    have : wd B ≤ B / 8 + 20 := by
      rw [wd_eq]; have : B.size ≤ B / 8 + 8 := Nat.size_le.2 (by have := Nat.lt_two_pow_self (n := B / 8); rw [pow_add]; omega); omega
    generalize wd B = z at *
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range.Lists
