import Challenge
import Witness.ArmCalls
import Witness.Faulty

/-!
# A call for each aarch64 statement

Each claim with other code in place of its routine. `refused fs ws` says that no statement of `fs`
holds of the program `ws`. A statement gives a call at the addresses of `Witness/Start.lean`, from
which the kernel can run the program.
-/

namespace FrodoAsm.Witness.ArmRefused

open FrodoAsm.Arm Spec.Arm Frodo Keccak Isa.Core Caller Start Faulty ArmCalls
open Isa (W stepM runM)

def correct_forms : List (Bytes → Prop) :=
  [sample_correct, (prep_correct · .Dot), (prep_correct · .Mla), (as_tile_correct · .Dot 4),
    (as_tile_correct · .Mla 8), (sa_tile_correct · .Dot), (sa_tile_correct · .Mla),
    (rows_as_correct · .Dot 64), (rows_as_correct · .Mla 0), (rows_sa_correct · .Dot),
    (rows_sa_correct · .Mla), (squeeze_correct · 2 224), (squeeze_correct · 3 224),
    (squeeze_correct · 4 624), (keccak_correct · 128), (keccak_correct · 64)]

def safe_forms : List (Bytes → Prop) :=
  [sample_safe, prep_safe, prep_safe, (as_tile_safe · 4), (as_tile_safe · 8),
    (sa_tile_safe · .Dot), (sa_tile_safe · .Mla), (rows_as_safe · 64), (rows_as_safe · 0),
    rows_sa_safe, rows_sa_safe, (squeeze_safe · 2 224), (squeeze_safe · 3 224),
    (squeeze_safe · 4 624), (keccak_safe · 128), (keccak_safe · 64)]

def routines : List Bytes :=
  [frodo_sample_mc, frodo_prep_dot_mc, frodo_prep_mla_mc, frodo_as_dot_mc, frodo_as_mla_mc,
    frodo_sa_dot_mc, frodo_sa_mla_mc, frodo_rows_as_dot_mc, frodo_rows_as_mla_mc,
    frodo_rows_sa_dot_mc, frodo_rows_sa_mla_mc, frodo_squeeze2_mc, frodo_squeeze3_mc,
    frodo_squeeze4_mc, sha3_keccak_f1600_x1_scalar_mc, sha3_keccak_f1600_x1_sha3_mc].map entry

open Challenge.Arm in
/-- The claims are these statements of the routines. -/
theorem claims_match_routine_forms :
    [FRODO_SAMPLE_SUBROUTINE_CORRECT, FRODO_PREP_DOT_SUBROUTINE_CORRECT,
      FRODO_PREP_MLA_SUBROUTINE_CORRECT, FRODO_AS_DOT_SUBROUTINE_CORRECT,
      FRODO_AS_MLA_SUBROUTINE_CORRECT, FRODO_SA_DOT_SUBROUTINE_CORRECT,
      FRODO_SA_MLA_SUBROUTINE_CORRECT, FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT,
      FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT, FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT,
      FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT, FRODO_SQUEEZE2_SUBROUTINE_CORRECT,
      FRODO_SQUEEZE3_SUBROUTINE_CORRECT, FRODO_SQUEEZE4_SUBROUTINE_CORRECT,
      SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT, SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT] =
      List.zipWith (· ·) correct_forms routines ∧
    [FRODO_SAMPLE_SUBROUTINE_SAFE, FRODO_PREP_DOT_SUBROUTINE_SAFE, FRODO_PREP_MLA_SUBROUTINE_SAFE,
      FRODO_AS_DOT_SUBROUTINE_SAFE, FRODO_AS_MLA_SUBROUTINE_SAFE, FRODO_SA_DOT_SUBROUTINE_SAFE,
      FRODO_SA_MLA_SUBROUTINE_SAFE, FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE,
      FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE, FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE,
      FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE, FRODO_SQUEEZE2_SUBROUTINE_SAFE,
      FRODO_SQUEEZE3_SUBROUTINE_SAFE, FRODO_SQUEEZE4_SUBROUTINE_SAFE,
      SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE, SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE] =
      List.zipWith (· ·) safe_forms routines :=
  ⟨rfl, rfl⟩

/-- The code meets a contract on the regions of the sampler, whose `requires` can hold. -/
def contracted (code : Bytes) : Prop :=
  ∃ (c : Verus.Contract) (m : Memory), c.reads = [(page 2, 24)] ∧ c.writes = [(page 6, 128)] ∧
    c.requires m ∧ Arm.meets code 0 [] c [page 6, 128, page 2]

/-- The bytes of instruction words. -/
def words (l : List Nat) : Bytes := l.flatMap (le_bytes 4)

def refused (fs : List (Bytes → Prop)) (ws : List Nat) : Prop := ∀ f ∈ fs, ¬f (words ws)

/-! ## The calls -/

/-- The arguments, the tables, and the regions for loads and for stores. -/
structure Site where
  args : List W
  T : Bytes
  U : Bytes
  rd : List Region
  ws : List Region

abbrev zeros {w : Nat} (n : Nat) : List (BitVec w) := List.replicate n 0

def tile (layout : Layout) (c : Bool) (ro ws : List Region) : Site :=
  ⟨tile_args 640 0 1, table layout c 640 (extreme 640) (zeros 176),
    bytes_of round_constants ++ zeros 176, ro ++ ws, ws⟩

def prep : Site :=
  ⟨[page 6, page 2, page 7, N 640, 65536#64], extreme 640, [],
    [(page 6, 20736), (page 2, 10240), (page 7, 176)], [(page 6, 20736)]⟩

def as_tile (layout : Layout) (count : Nat) : Site :=
  tile layout true [(page 2, 20736), (keys, 176), (page 3, 192)]
    [(page 6, 16 * count), (page 7, 200), (stack - 464#64, 464)]

def sa_tile (layout : Layout) : Site :=
  tile layout false (sa_tile_reads layout (page 2) keys (page 3) 640)
    (sa_tile_writes layout (page 6) (page 2) (page 7) stack 640 1)

def rows_as (layout : Layout) (k : Nat) : Site :=
  ⟨[page 6, page 7, N 1344, page 2, N 640], table layout true 640 (extreme 640) [], [],
    (page 7, 5376) :: (page 2, 20736) :: (page 6, 64) :: frame stack k, (page 6, 64) :: frame stack k⟩

def rows_sa (layout : Layout) : Site :=
  ⟨[page 6, page 7, N 1344, page 2 + N 0, N 640, N 4], table layout false 640 (extreme 640) [], [],
    [(page 6, 10240), (page 7, 5376), (page 2, 20736)], [(page 6, 10240)]⟩

def squeeze (L k : Nat) : Site :=
  ⟨[page 6, N 1344, page 7, N 8, page 2], bytes_of round_constants, [],
    [(page 7, 200 * L), (page 2, 192), (page 6, L * 1344), (stack - .ofNat 64 k, k)],
    [(page 6, L * 1344), (stack - .ofNat 64 k, k)]⟩

def permute (k : Nat) : Site :=
  ⟨[page 6, page 2], bytes_of round_constants, [],
    [(page 2, 192), (page 6, 200), (stack - .ofNat 64 k, k)], [(page 6, 200), (stack - .ofNat 64 k, k)]⟩

def sample : Site :=
  ⟨[page 6, N 128, page 2], zeros 24, [], [(page 6, 128), (page 2, 24)], [(page 6, 128)]⟩

def sites : List Site :=
  [sample, prep, prep, as_tile .Dot 4, as_tile .Mla 8, sa_tile .Dot, sa_tile .Mla, rows_as .Dot 64,
   rows_as .Mla 0, rows_sa .Dot, rows_sa .Mla, squeeze 2 224, squeeze 3 224, squeeze 4 624,
   permute 128, permute 64]

/-- Ones in the registers, and zeros in memory but for `v` at page 6 and a one at page 7. -/
def base (v : Byte) : State :=
  ⟨fun _ => 1, fun a => if a = page 6 then v else if a = page 7 then 1 else 0, 0⟩

/-- The state at the call, written so that an access outside the tables does not pass them. -/
def Site.state (x : Site) (code : Bytes) (v : Byte) : State :=
  let s := start arm code x.T x.U x.args 256 (base v)
  { s with
    mem := fun a => if a.toNat / 2 ^ 21 = 1 then s.mem a
      else put (page 1) code (store64 stack 256 (base v).mem) a }

theorem write_congr {a b : W} {k n : Nat} {m m' : Memory} (h : m b = m' b) :
    store_nat a k n m b = store_nat a k n m' b := by
  simp only [store_nat, h]

theorem put_outside {i : Nat} {l : Bytes} {b : W} (m : Memory) (hl : fits l) (hi : i = 2 ∨ i = 3)
    (hb : ¬b.toNat / 2 ^ 21 = 1) : put (page i) l m b = m b :=
  store_nat_apply_of_not_mem _ _ _ _ _ fun j hj e => by
    have := congrArg BitVec.toNat e
    unfold fits at hl
    rcases hi with rfl | rfl <;>
      simp only [page, BitVec.toNat_add, BitVec.toNat_ofNat] at this <;> omega

theorem state_eq {x : Site} (h : fits x.T ∧ fits x.U) (code v) :
    x.state code v = start arm code x.T x.U x.args 256 (base v) := by
  refine congrArg (State.mk _ · _) (funext fun a => ?_)
  split
  · rfl
  next ha =>
    exact write_congr ((put_outside _ h.1 (.inl rfl) ha).trans (put_outside _ h.2 (.inr rfl) ha)).symm

variable {code : Bytes} {x : Site} {ws : List Nat}

/-- It is also a call without tables, from a memory that has them. -/
theorem state_bare (hc : fits code) (x : Site) (v) :
    ∃ m, x.state code v = start arm code [] [] x.args 256 { base v with mem := m } := by
  refine ⟨fun a => if a.toNat / 2 ^ 21 = 1 then (x.state code v).mem a else (base v).mem a,
    congrArg (State.mk _ · _) (funext fun a => ?_)⟩
  split
  next ha =>
    refine Eq.symm ((start_data (p := arm) (T := []) (U := []) (args := x.args) a ?_).trans
      ((ite_eq_left ha).trans (ite_eq_left ha)))
    unfold fits at hc
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h), ?_⟩ <;>
      apply outside <;> simp only [page, stack, BitVec.toNat_ofNat] <;> omega
  next ha => exact write_congr (write_congr (ite_eq_right ha).symm)

attribute [local irreducible] extreme table bytes_of

def ends (code : Bytes) (x : Site) : Prop :=
  ∀ v, Returns arm x.ws stack 256 (fun _ _ => True) (x.state code v)

def calm (code : Bytes) (x : Site) : Prop :=
  ∃ evs, inbounds evs ((stack, 0) :: x.rd) x.ws ∧
    ∀ v ∈ [0, 1], Returns arm x.ws stack 256 (fun _ es => es = evs) (x.state code v)

theorem ends_of {post} (h : runs arm code x.T x.U x.args x.ws post) (f : fits x.T ∧ fits x.U) :
    ends code x := fun v => state_eq f code v ▸ (h 256 _).imp within_self fun _ _ _ => trivial

theorem calm_of (hc : fits code) (h : Start.quiet arm code x.args x.rd x.ws) : calm code x :=
  let ⟨evs, a, b⟩ := h 256
  ⟨evs, a, fun v _ => let ⟨_, e⟩ := state_bare hc x v; e ▸ b _⟩

theorem valid : valid_n 640 := .inl rfl
theorem small : operand (extreme 640) 640 := extreme_operand 640
theorem fits_extreme : fits (extreme 640) := Nat.le_trans (Nat.le_of_eq small.1) (by decide)
theorem fits_constants : fits (bytes_of round_constants) := by decide +kernel
theorem none_fits : fits [] := by decide

scoped macro "counts" : term => `(by
  simp only [sample_counts, as_tile_counts, sa_tile_counts, rows_as_counts, rows_sa_counts,
    squeeze_counts, valid_n]
  decide)

local macro "each " d:ident : tactic => `(tactic| (
  simp only [$d:ident, sites, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))

theorem ends_of_correct (hc : fits code) : ∀ y ∈ correct_forms.zip sites, y.1 code → ends code y.2 := by
  have t {layout c K} := fits_table (layout := layout) (c := c) (S := extreme 640) (K := K) valid
  have z : (zeros (w := 8) 176).length = 176 := List.length_replicate
  have k := fits_keys z
  each correct_forms <;> intro h
  · exact ends_of (sample_runs_of h hc 128 _ counts rfl (by decide)) (by decide)
  · exact ends_of (prep_runs_of h hc 640 true _ valid small) ⟨fits_extreme, none_fits⟩
  · exact ends_of (prep_runs_of h hc 640 true _ valid small) ⟨fits_extreme, none_fits⟩
  · exact ends_of (as_tile_runs_of h hc (by decide) 640 0 1 _ _ counts small z) ⟨t, k⟩
  · exact ends_of (as_tile_runs_of h hc (by decide) 640 0 1 _ _ counts small z) ⟨t, k⟩
  · exact ends_of (sa_tile_runs_of h hc 640 0 1 _ _ counts small z) ⟨t, k⟩
  · exact ends_of (sa_tile_runs_of h hc 640 0 1 _ _ counts small z) ⟨t, k⟩
  · exact ends_of (rows_as_runs_of h hc (by decide) 640 1344 _ counts small) ⟨t, none_fits⟩
  · exact ends_of (rows_as_runs_of h hc (by decide) 640 1344 _ counts small) ⟨t, none_fits⟩
  · exact ends_of (rows_sa_runs_of h hc 1344 0 640 4 _ counts small) ⟨t, none_fits⟩
  · exact ends_of (rows_sa_runs_of h hc 1344 0 640 4 _ counts small) ⟨t, none_fits⟩
  · exact ends_of (squeeze_runs_of h hc (by decide) 1344 8 counts) ⟨fits_constants, none_fits⟩
  · exact ends_of (squeeze_runs_of h hc (by decide) 1344 8 counts) ⟨fits_constants, none_fits⟩
  · exact ends_of (squeeze_runs_of h hc (by decide) 1344 8 counts) ⟨fits_constants, none_fits⟩
  · exact ends_of (keccak_runs_of h hc (by decide)) ⟨fits_constants, none_fits⟩
  · exact ends_of (keccak_runs_of h hc (by decide)) ⟨fits_constants, none_fits⟩

theorem calm_of_safe (hc : fits code) : ∀ y ∈ safe_forms.zip sites, y.1 code → calm code y.2 := by
  each safe_forms <;> intro h
  · exact calm_of hc (sample_quiet_of h hc 128 counts)
  · exact calm_of hc (prep_quiet_of h hc 640 _ valid)
  · exact calm_of hc (prep_quiet_of h hc 640 _ valid)
  · exact calm_of hc (as_tile_quiet_of h hc (by decide) 640 0 1 counts)
  · exact calm_of hc (as_tile_quiet_of h hc (by decide) 640 0 1 counts)
  · exact calm_of hc (sa_tile_quiet_of h hc 640 0 1 counts)
  · exact calm_of hc (sa_tile_quiet_of h hc 640 0 1 counts)
  · exact calm_of hc (rows_as_quiet_of h hc (by decide) 640 1344 counts)
  · exact calm_of hc (rows_as_quiet_of h hc (by decide) 640 1344 counts)
  · exact calm_of hc (rows_sa_quiet_of h hc 1344 0 640 4 counts)
  · exact calm_of hc (rows_sa_quiet_of h hc 1344 0 640 4 counts)
  · exact calm_of hc (squeeze_quiet_of h hc (by decide) 1344 8 counts)
  · exact calm_of hc (squeeze_quiet_of h hc (by decide) 1344 8 counts)
  · exact calm_of hc (squeeze_quiet_of h hc (by decide) 1344 8 counts)
  · exact calm_of hc (keccak_quiet_of h hc (by decide))
  · exact calm_of hc (keccak_quiet_of h hc (by decide))

theorem calm_of_contracted (hc : fits code) (h : contracted code) : calm code sample := by
  obtain ⟨⟨_, _, _, _⟩, m, rfl, rfl, hm, h⟩ := h
  have safe (ra) := (h (page 1) stack ra m ⟨hm, nofun, by
    simp only [List.cons_append, List.nil_append, List.map_nil, List.append_nil]
    regions⟩).2
  obtain ⟨evs, a, b⟩ := quiet_of hc (fun ra => (safe ra).choose_spec) (by decide) 256
  refine ⟨evs, fun e he hz => ?_, fun v _ u => ?_⟩
  · obtain ⟨r, hr, hc⟩ := a e he hz
    obtain ⟨j, hj, -⟩ := hc 0 (Nat.pos_of_ne_zero hz)
    refine ⟨r, ?_, hc⟩
    have : r ≠ (stack - .ofNat 64 0, 0) := fun e => by rw [e] at hj; cases hj
    revert hr
    cases e.isStore <;> simp only [sample, arm, Bool.false_eq_true, reduceIte, List.cons_append,
      List.nil_append, List.map_nil, List.mem_cons, this, false_or] <;> exact id
  · obtain ⟨_, e⟩ := state_bare hc sample v
    obtain ⟨n, t, es, r1, r2, r3, r4, r5, r6⟩ := b _ u
    rw [e]
    refine ⟨n, t, es, r1, r2, r3, r4, fun y hy => r5 y ?_, r6⟩
    exact List.forall_mem_cons.2 ⟨hy _ (.head _), List.forall_mem_singleton.2 fun ⟨_, h, _⟩ => nomatch h⟩

theorem site_of {fs : List (Bytes → Prop)} (hl : fs.length = sites.length) {f} (hf : f ∈ fs) :
    ∃ x ∈ sites, (f, x) ∈ fs.zip sites := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  exact ⟨_, List.getElem_mem (hl ▸ hi), List.mem_of_getElem (List.getElem_zip (i := i)
    (h := by rw [List.length_zip]; omega))⟩

abbrev safe := contracted :: safe_forms
abbrev all := correct_forms ++ safe

theorem refused_safe (h : ∀ x ∈ sites, ¬calm (words ws) x) (hl : fits (words ws) := by decide) :
    refused safe ws :=
  List.forall_mem_cons.2 ⟨fun c => h _ (.head _) (calm_of_contracted hl c), fun _ hf c =>
    let ⟨x, a, b⟩ := site_of rfl hf
    h x a (calm_of_safe hl _ b c)⟩

/-- `bad` says of a state that no call from it returns as it should. -/
theorem refused_all (bad : Site → State → Prop)
    (hb : ∀ x ∈ sites, ∀ s Q, bad x s → ¬Returns arm x.ws stack 256 Q s)
    (h : ∀ x ∈ sites, bad x (x.state (words ws) 0))
    (hl : fits (words ws)) : refused all ws :=
  List.forall_mem_append.2 ⟨fun _ hf c =>
    let ⟨x, a, b⟩ := site_of rfl hf
    hb x a _ _ (h x a) (ends_of_correct hl _ b c 0),
    refused_safe (fun x a ⟨_, _, c⟩ => hb x a _ _ (h x a) (c 0 (.head _))) hl⟩

end FrodoAsm.Witness.ArmRefused
