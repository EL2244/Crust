import Spec.Contracts
import Proof.Verus.Keccak
import Witness.Start
import Witness.Verus

/-!
# The hypotheses of the contract claims hold together

For each statement of `Spec/Contracts.lean` and each variant, a machine state from which the claim
gives a run: the code is loaded, the tables and the `requires` hold, and the regions are apart.
From `_contract` follows `_called`, which says so.
-/

namespace FrodoAsm.Witness.Verus

open Keccak FrodoAsm.Verus Caller Isa.Core

/-! ## A memory that holds given lists -/

/-- The address of slot `i`. The code is in slot 0, the return address is slot 14 and the stack
pointer slot 15. -/
def slot (i : Nat) : BitVec 64 := BitVec.ofNat 64 (i * 2 ^ 20)

/-- The memory with list `i` of `L` in slot `i`. -/
def holding (L : List (List u8)) : Memory := fun a =>
  nth (a.toNat % 2 ^ 20) (L.getD (a.toNat / 2 ^ 20) [])

theorem read_holding (L : List (List u8)) (i : Nat) {k : Nat} (hi : i < 16) (hk : k ≤ 2 ^ 20)
    (hl : (L.getD i []).length = k) : load_list (slot i) k (holding L) = L.getD i [] := by
  refine Frodo.ext_nth (by rw [length_load_list, hl]) fun t ht => ?_
  rw [length_load_list] at ht
  have ha : (slot i + BitVec.ofNat 64 t).toNat = i * 2 ^ 20 + t := by
    rw [slot, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : (i * 2 ^ 20 + t) % 2 ^ 20 = t := by omega
  have hd : (i * 2 ^ 20 + t) / 2 ^ 20 = i := by omega
  rw [Frodo.nth_load_list _ _ ht, holding, ha, hm, hd]

/-- The bytes of a list of words. -/
def bytes_of_words (l : List u64) : List u8 := Frodo.state_bytes l (8 * l.length)

theorem words_holding (L : List (List u8)) (i : Nat) {l : List u64} (hi : i < 16)
    (hk : l.length ≤ 2 ^ 17) (hl : L.getD i [] = bytes_of_words l) :
    memory_words (slot i) l.length (holding L) = l := by
  have hr := read_holding L i (k := 8 * l.length) hi (by omega)
    (by rw [hl]; simp [bytes_of_words, Frodo.state_bytes])
  refine Frodo.ext_nth (memory_words_length ..) fun t ht => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  rw [memory_words_length] at ht
  rw [Frodo.nth_memory_words _ _ ht,
    ← Frodo.le64_at_load_list (len := 8 * l.length) _ _ (by omega), hr, hl,
    Frodo.getLsbD_le64_at _ _ hz, bytes_of_words, Frodo.state_bytes,
    Frodo.nth_map_range _ (by omega), Frodo.getLsbD_state_byte _ _ (by omega)]
  congr 2 <;> omega

/-- The code, one list of data, a key schedule, the three tables of constants and the return address. -/
def mem (mc data : List u8) : Memory :=
  holding [mc, data, fill 176, bytes_of_words round_constants, bytes_of_words X86.sponge2_table,
    bytes_of_words X86.keccak_pair_counts, [], [], [], [], [], [], [], [], [],
    bytes_of_words [slot 14]]

def constants : List Table :=
  [(slot 3, round_constants), (slot 4, X86.sponge2_table), (slot 5, X86.keccak_pair_counts)]

theorem constants_hold (mc data) :
    ∀ t ∈ constants, memory_words t.1 t.2.length (mem mc data) = t.2 := by
  simp only [constants, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> exact words_holding _ _ (by decide) (by decide +kernel) (by simp)

theorem view_data (mc) {data : List u8} {k : Nat} (hl : data.length = k) (hk : k ≤ 2 ^ 20) :
    u8.view ⟨slot 1, k⟩ (mem mc data) = data :=
  read_holding _ 1 (by decide) hk hl

theorem view_eq {a k m} : load_list a k m = u8.view ⟨a, k⟩ m := rfl

theorem view_keys (mc data) : u8.view ⟨slot 2, 176⟩ (mem mc data) = fill 176 :=
  view_eq ▸ (read_holding _ 2 (k := 176) (by decide) (by decide) (by simp)).trans (by simp)

/-- The first region ends before the second, which does not wrap, or the reverse. -/
def ordered (r q : BitVec 64 × Nat) : Prop :=
  r.1.toNat + r.2 ≤ q.1.toNat ∧ q.1.toNat + q.2 ≤ 2 ^ 64 ∨
    q.1.toNat + q.2 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64

instance (r q : BitVec 64 × Nat) : Decidable (ordered r q) := by unfold ordered; infer_instance

theorem ordered_sound {r q : BitVec 64 × Nat} (h : ordered r q) : no_overlap r q := by
  exact Start.outside h

/-- The tables are of `constants`, and the regions are in order. -/
abbrev laid (c : Contract) (tables : List Table) (fixed ws : List (BitVec 64 × Nat)) : Prop :=
  (∀ t ∈ tables, t ∈ constants) ∧ ws.Pairwise ordered ∧ ∀ w ∈ ws, ordered (0, 2 ^ 20) w ∧
    ∀ r ∈ fixed ++ c.reads ++ tables.map fun t => (t.1, 8 * t.2.length), ordered r w

theorem ready_of {mc data c tables fixed ws} (hmc : mc.length ≤ 2 ^ 20)
    (hr : c.requires (mem mc data)) (h : laid c tables fixed ws) :
    ready c tables ((0#64, mc.length) :: fixed) ws (mem mc data) :=
  ⟨hr, fun t ht => constants_hold mc data t (h.1 t ht), h.2.1.imp ordered_sound, fun w hw =>
    List.forall_mem_cons.mpr ⟨no_overlap_prefix (ordered_sound (h.2.2 w hw).1) _ hmc,
      fun r hr => ordered_sound ((h.2.2 w hw).2 r hr)⟩⟩

/-! ## A run from such a memory -/

variable {mc data : List u8} {frame : Nat} {tables : List Table} {c : Contract}
  {args : List (BitVec 64)}

/-- From some state at a call, with the `requires`, every run returns with the `ensures` and has
changed only what the claim allows. With any other memory that holds the code and the return address
it has the same events, which load from the regions that it may write, the shared references and the
tables, and store to the first. -/
def called (p : Cpu) (mc : List u8) (frame : Nat) (c : Contract) : Prop :=
  let ws := c.writes ++ [(slot 15 - N frame, frame)]
  ∃ args s, Call p mc args 0 (slot 15) (slot 14) s ∧ c.requires s.mem ∧
    Returns p ws (slot 15) (slot 14) (fun t _ => c.ensures s.mem t.mem) s ∧
    ∃ evs, ∀ m, B m 0 mc.length = mc → load64 (slot 15) m = slot 14 →
      Returns p ws (slot 15) (slot 14) (fun _ es => es = evs ∧ inbounds es ((slot 15, p.pop.toNat) ::
        (ws ++ c.reads ++ constants.map fun t => (t.1, 8 * t.2.length))) ws) { s with mem := m }

abbrev X86.called := Verus.called x86
abbrev Arm.called := Verus.called arm

def start (p : Cpu) (args : List (BitVec 64)) (m : Memory) : State where
  rip := 0
  reg l :=
    if l = p.sp then slot 15 else if p.link = some l then slot 14
    else ((p.args.zip args).lookup l).getD 0
  mem := m

theorem start_called {p m} (hp : p = x86 ∨ p = arm) (ha : args.length ≤ p.args.length)
    (code : B m 0 mc.length = mc) (link : load64 (slot 15) m = slot 14) :
    Call p mc args 0 (slot 15) (slot 14) (start p args m) := by
  refine ⟨code, ?_, rfl, ite_eq_left rfl, ?_, ?_⟩ <;> obtain rfl | rfl := hp
  · decide
  · decide
  · exact link
  · rfl
  all_goals
    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | rfl | exact absurd ha (by simp [x86, arm])

theorem code_loaded (hmc : mc.length ≤ 2 ^ 20) : load_list 0 mc.length (mem mc data) = mc :=
  read_holding _ 0 (by decide) hmc rfl

theorem return_address : load64 (slot 15) (mem mc data) = slot 14 :=
  List.head_eq_of_cons_eq ((memory_words_def (slot 15) 1 _).symm.trans
    (words_holding _ 15 (l := [slot 14]) (by decide) (by decide) rfl))

theorem called_of {v p} (hv : Start.known v p) (h : meets v mc frame tables c args)
    (hmc : mc.length ≤ 2 ^ 20) (data) (hr : c.requires (mem mc data))
    (hl : laid c tables [(slot 15, v.pop)] (c.writes ++ [(slot 15 - N frame, frame)]))
    (ha : args.length ≤ p.args.length) : called p mc frame c := by
  obtain ⟨correct, evs, quiet⟩ := h 0 (slot 15) (slot 14) _ (ready_of hmc hr hl)
  have call {m} := start_called (mc := mc) (m := m) (hv.imp (·.2) (·.2)) ha
  refine ⟨args, _, call (code_loaded hmc) return_address, hr,
    returns_of_correct hv.serves correct (call (code_loaded hmc) return_address) rfl,
    evs, fun m hc hm => (returns_of_safe hv.serves quiet (call hc hm)).imp within_self
      fun _ _ q => ⟨q.1, inbounds_within q.2 (fun r hr => .inr (within_self r ?_)) within_self⟩⟩
  have pop : v.pop = p.pop.toNat := by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hv <;> rfl
  exact List.cons_subset_cons _ (List.append_subset.2 ⟨List.subset_append_left _ _,
    List.subset_append_of_subset_right _ (List.map_subset _ hl.1)⟩) (pop ▸ hr)

theorem X86.called_of (h : X86.meets mc frame tables c args) (hmc : mc.length ≤ 2 ^ 20) (data)
    (hr : c.requires (mem mc data))
    (hl : laid c tables [(slot 15, 8)] (c.writes ++ [(slot 15 - N frame, frame)]))
    (ha : args.length ≤ 6 := by simp) : X86.called mc frame c :=
  Verus.called_of (.inl ⟨rfl, rfl⟩) h hmc data hr hl ha

theorem Arm.called_of (h : Arm.meets mc frame tables c args) (hmc : mc.length ≤ 2 ^ 20) (data)
    (hr : c.requires (mem mc data))
    (hl : laid c tables [(slot 15, 0)] (c.writes ++ [(slot 15 - N frame, frame)]))
    (ha : args.length ≤ 8 := by simp) : Arm.called mc frame c :=
  Verus.called_of (.inr ⟨rfl, rfl⟩) h hmc data hr hl ha

/-! ## Each statement -/

/-- A `requires` of lengths and counts alone. -/
local macro "sizes" n:ident r:ident : tactic =>
  `(tactic| (
    simp only [$n:ident, $r:ident, Seq.len, u8.length_view, u64.length_view]
    decide +kernel))

theorem sample_requires [Unspecified] :
    (sample ⟨slot 6, 65536⟩ (slot 1)).requires (mem mc FrodoTests.table_976) := by
  simp only [sample, sample.requires, Seq.len, u8.length_view,
    view_data mc (data := FrodoTests.table_976) (k := 24) rfl (by decide)]
  exact ⟨by decide, by decide, forall_range (n := 12).mpr (by kernel_decide)⟩

def X86.sample_called (mc : List u8) : Prop :=
  ∀ [Unspecified], X86.called mc 0 (sample ⟨slot 6, 65536⟩ (slot 1))

theorem X86.sample_called_of (h : X86.sample_contract mc)
    (hmc : mc.length ≤ 2 ^ 20) : X86.sample_called mc := @fun _ =>
  X86.called_of (h _ _) hmc _ sample_requires (by kernel_decide)

def X86.aes_as_called (mc : List u8) (form : AesForm) : Prop :=
  ∀ [Unspecified], X86.called mc 144 (aes_as form ⟨slot 6, 15616⟩ ⟨slot 7, 15616⟩ (slot 2)
    ⟨slot 8, 15776⟩ ⟨slot 9, 46592⟩ 976 116 136)

theorem X86.aes_as_called_of {form} (h : X86.aes_as_contract mc form)
    (hmc : mc.length ≤ 2 ^ 20) : X86.aes_as_called mc form := @fun _ =>
  X86.called_of (h _ _ _ _ _ _ _ _) hmc [] (by sizes aes_as aes_as.requires) (by kernel_decide)

def X86.aes_sa_called (mc : List u8) (form : AesForm) : Prop :=
  ∀ [Unspecified], X86.called mc 144 (aes_sa form ⟨slot 6, 21504⟩ ⟨slot 7, 21504⟩ (slot 2)
    ⟨slot 8, 26712⟩ ⟨slot 9, 52480⟩ 1344 159 168)

theorem X86.aes_sa_called_of {form} (h : X86.aes_sa_contract mc form)
    (hmc : mc.length ≤ 2 ^ 20) : X86.aes_sa_called mc form := @fun _ =>
  X86.called_of (h _ _ _ _ _ _ _ _) hmc [] (by sizes aes_sa aes_sa.requires) (by kernel_decide)

def X86.sponge2_called (mc : List u8) : Prop :=
  ∀ [Unspecified], X86.called mc 0 (sponge2 (slot 6) ⟨slot 7, 139264⟩ ⟨slot 8, 172032⟩ 1024 136
    168)

theorem X86.sponge2_called_of (h : X86.sponge2_contract mc)
    (hmc : mc.length ≤ 2 ^ 20) : X86.sponge2_called mc := @fun _ =>
  X86.called_of (h _ _ _ _ _ _ (slot 4)) hmc [] (by sizes sponge2 sponge2.requires)
    (by kernel_decide)

def X86.shake_rows_called (mc : List u8) (form : ShakeRows) (frame : Nat) : Prop :=
  ∀ [Unspecified], X86.called mc frame (shake_rows form ⟨slot 6, shake_lanes form * 2048⟩ (slot 7)
    968 12 2048)

theorem X86.shake_rows_called_of {form} (h : X86.shake_rows_contract mc form frame)
    (hmc : mc.length ≤ 2 ^ 20) (hf : frame ∈ [0, 1696]) :
    X86.shake_rows_called mc form frame := @fun _ =>
  X86.called_of (h _ _ _ _ _ (slot 3)) hmc []
    (by cases form <;> sizes shake_rows shake_rows.requires)
    (by cases form <;> (clear h; revert frame; kernel_decide))

def X86.rows_as_called (mc : List u8) (form : RowsForm) : Prop :=
  ∀ [Unspecified], X86.called mc 0 (rows_as form ⟨slot 6, 128⟩ ⟨slot 7, 15616⟩ ⟨slot 8, 16384⟩ 976
    2048 8)

theorem X86.rows_as_called_of {form} (h : X86.rows_as_contract mc form)
    (hmc : mc.length ≤ 2 ^ 20) : X86.rows_as_called mc form := @fun _ =>
  X86.called_of (h _ _ _ _ _ _) hmc [] (by sizes rows_as rows_as.requires) (by kernel_decide)

def X86.rows_sa_called (mc : List u8) (form : RowsForm) : Prop :=
  ∀ [Unspecified], X86.called mc 0 (rows_sa form ⟨slot 6, 15616⟩ ⟨slot 7, 15616⟩ 968 ⟨slot 8,
    rows_per_call form * 2048⟩ 976 2048)

theorem X86.rows_sa_called_of {form} (h : X86.rows_sa_contract mc form)
    (hmc : mc.length ≤ 2 ^ 20) : X86.rows_sa_called mc form := @fun _ =>
  X86.called_of (h _ _ _ _ _ _) hmc [] (by cases form <;> sizes rows_sa rows_sa.requires)
    (by cases form <;> kernel_decide)

def X86.permute_called (mc : List u8) (frame : Nat) : Prop :=
  ∀ [Unspecified], X86.called mc frame (kernel_permute (slot 6))

theorem X86.permute_called_of (h : X86.permute_contract mc frame)
    (hmc : mc.length ≤ 2 ^ 20) (hf : frame ∈ [0, 256]) : X86.permute_called mc frame := @fun _ =>
  X86.called_of (h _ (slot 3)) hmc [] (u64.length_view ..) (by clear h; revert frame; kernel_decide)

def X86.permute_pair_called (mc : List u8) : Prop :=
  ∀ [Unspecified], X86.called mc 832 (kernel_permute_pair (slot 6))

theorem X86.permute_pair_called_of (h : X86.permute_pair_contract mc)
    (hmc : mc.length ≤ 2 ^ 20) : X86.permute_pair_called mc := @fun _ =>
  X86.called_of (h _ (slot 3) (slot 5)) hmc [] trivial (by kernel_decide)

def Arm.sample_called (mc : List u8) : Prop :=
  ∀ [Unspecified], Arm.called mc 0 (sample ⟨slot 6, 65536⟩ (slot 1))

theorem Arm.sample_called_of (h : Arm.sample_contract mc)
    (hmc : mc.length ≤ 2 ^ 20) : Arm.sample_called mc := @fun _ =>
  Arm.called_of (h _ _) hmc _ sample_requires (by kernel_decide)

def Arm.prepare_called (mc : List u8) (layout : Layout) : Prop :=
  ∀ [Unspecified] by_column, Arm.called mc 0 (prepare layout ⟨slot 6, 31488⟩ ⟨slot 1, 15616⟩
    (slot 2) 976 by_column)

theorem Arm.prepare_called_of {layout} (h : Arm.prepare_contract mc layout)
    (hmc : mc.length ≤ 2 ^ 20) : Arm.prepare_called mc layout := @fun _ by_column => by
  refine Arm.called_of (h _ _ _ _ _) hmc (ones 976) ?_ (by kernel_decide)
  simp only [prepare, prepare.requires, view_data mc (length_ones 976) (by decide), Seq.len,
    u8.length_view]
  exact ⟨by decide, by decide, by decide, small_ones _⟩

/-- A `requires` with the table in slot 1. -/
local macro "tabled" n:ident r:ident : tactic =>
  `(tactic| simp only [$n:ident, $r:ident, view_data _ (length_table ..) (by decide), view_keys,
    Seq.len, u8.length_view, u64.length_view, length_ones, length_table])

def Arm.sa_tile_called (mc : List u8) (layout : Layout) : Prop :=
  ∀ [Unspecified], Arm.called mc 464 (sa_tile layout ⟨slot 6, 128⟩ ⟨slot 1, 31488⟩ (slot 2) 976
    968 ⟨slot 7, 50⟩ (ones 976))

theorem Arm.sa_tile_called_of {layout} (h : Arm.sa_tile_contract mc layout)
    (hmc : mc.length ≤ 2 ^ 20) : Arm.sa_tile_called mc layout := @fun _ => by
  refine Arm.called_of (h _ _ _ _ _ _ _ (slot 3)) hmc (table layout (fill 176) false) ?_
    (by kernel_decide)
  tabled sa_tile sa_tile.requires
  exact ⟨by decide, by decide, by decide, small_ones _, table_operand .., table_terms _ rfl _,
    by decide⟩

def Arm.as_tile_called (mc : List u8) (layout : Layout) : Prop :=
  ∀ [Unspecified], Arm.called mc 464 (as_tile layout ⟨slot 6, 16 * tile_rows layout⟩
    ⟨slot 1, 31488⟩ (slot 2) 976 968 ⟨slot 7, 25 * (tile_rows layout / 4)⟩ (ones 976))

theorem Arm.as_tile_called_of {layout} (h : Arm.as_tile_contract mc layout)
    (hmc : mc.length ≤ 2 ^ 20) : Arm.as_tile_called mc layout := @fun _ => by
  refine Arm.called_of (h _ _ _ _ _ _ _ (slot 3)) hmc (table layout (fill 176) true) ?_
    (by cases layout <;> kernel_decide)
  tabled as_tile as_tile.requires
  exact ⟨by decide, by decide, by decide, small_ones _, table_operand .., table_terms _ rfl _,
    by cases layout <;> decide⟩

def Arm.table_rows_as_called (mc : List u8) (layout : Layout) (frame : Nat) : Prop :=
  ∀ [Unspecified], Arm.called mc frame (table_rows_as layout ⟨slot 6, 64⟩ ⟨slot 7, 8192⟩ 2048
    ⟨slot 1, 31488⟩ 976 (ones 976))

theorem Arm.table_rows_as_called_of {layout} (h : Arm.table_rows_as_contract mc layout frame)
    (hmc : mc.length ≤ 2 ^ 20) (hf : frame ∈ [0, 64]) :
    Arm.table_rows_as_called mc layout frame := @fun _ => by
  refine Arm.called_of (h _ _ _ _ _ _) hmc (table layout [] true) ?_
    (by clear h; revert frame; kernel_decide)
  tabled table_rows_as table_rows_as.requires
  exact ⟨by decide, by decide, by decide, small_ones _, table_operand .., by decide⟩

def Arm.table_rows_sa_called (mc : List u8) (layout : Layout) : Prop :=
  ∀ [Unspecified], Arm.called mc 0 (table_rows_sa layout ⟨slot 6, 15616⟩ ⟨slot 7, 49152⟩ 2048
    ⟨slot 1, 31488⟩ 952 976 24 (ones 976))

theorem Arm.table_rows_sa_called_of {layout} (h : Arm.table_rows_sa_contract mc layout)
    (hmc : mc.length ≤ 2 ^ 20) : Arm.table_rows_sa_called mc layout := @fun _ => by
  refine Arm.called_of (h _ _ _ _ _ _ _ _) hmc (table layout [] false) ?_ (by kernel_decide)
  tabled table_rows_sa table_rows_sa.requires
  exact ⟨by decide, by decide, by decide, small_ones _, table_operand .., by decide⟩

def Arm.squeeze_rows_called (mc : List u8) (form : Squeeze) (frame : Nat) : Prop :=
  ∀ [Unspecified], Arm.called mc frame (squeeze_rows form ⟨slot 6, squeeze_lanes form * 2048⟩ 2048
    ⟨slot 7, 25 * squeeze_lanes form⟩ 12)

theorem Arm.squeeze_rows_called_of {form} (h : Arm.squeeze_rows_contract mc form frame)
    (hmc : mc.length ≤ 2 ^ 20) (hf : frame ∈ [224, 624]) :
    Arm.squeeze_rows_called mc form frame := @fun _ =>
  Arm.called_of (h _ _ _ _ (slot 3)) hmc []
    (by cases form <;> sizes squeeze_rows squeeze_rows.requires)
    (by cases form <;> (clear h; revert frame; kernel_decide))

def Arm.permute_called (mc : List u8) (frame : Nat) : Prop :=
  ∀ [Unspecified], Arm.called mc frame (kernel_permute (slot 6))

theorem Arm.permute_called_of (h : Arm.permute_contract mc frame)
    (hmc : mc.length ≤ 2 ^ 20) (hf : frame ∈ [64, 128]) : Arm.permute_called mc frame := @fun _ =>
  Arm.called_of (h _ (slot 3)) hmc [] (u64.length_view ..) (by clear h; revert frame; kernel_decide)

/-! ## Two states on aarch64 -/

/-- A call on each half of two states, which keeps the other half, permutes the pair. -/
theorem permute_pair_of_halves [Unspecified] (a : BitVec 64) (m₀ m₁ m₂ : Memory)
    (h₁ : (kernel_permute a).ensures m₀ m₁)
    (k₁ : u64.view ⟨a + 200, 25⟩ m₁ = u64.view ⟨a + 200, 25⟩ m₀)
    (h₂ : (kernel_permute (a + 200)).ensures m₁ m₂)
    (k₂ : u64.view ⟨a, 25⟩ m₂ = u64.view ⟨a, 25⟩ m₁) :
    (kernel_permute_pair a).ensures m₀ m₂ := by
  have g (m) (u : Nat) (hu : u < 2) : group (u64.view ⟨a, 50⟩ m) u =
      u64.view ⟨a + BitVec.ofNat 64 (200 * u), 25⟩ m := by
    have hle : 25 * u + 25 ≤ 50 := by omega
    rw [group_eq _ rfl (by rwa [u64.length_view])]
    exact Frodo.group_memory_words a m hle
  have g₀ (m) : group (u64.view ⟨a, 50⟩ m) 0 = u64.view ⟨a, 25⟩ m := by simpa using g m 0 (by omega)
  have g₁ (m) : group (u64.view ⟨a, 50⟩ m) 1 = u64.view ⟨a + 200, 25⟩ m := g m 1 (by omega)
  exact ⟨by rw [g₀, g₀, k₂]; exact h₁, by rw [g₁, g₁, ← k₁]; exact h₂⟩

end FrodoAsm.Witness.Verus
