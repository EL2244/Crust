import NistP.Small.Aeneas.Join.Acts
/-! # Extern can hold: instruction i lies at address i, base b at 2^33 (b + 1) -/
namespace NistP.Small.Aeneas.Join
open Classical _root_.Aeneas _root_.Aeneas.Std fastp Isa Isa.Core Isa.X86 Isa.Abi

variable (p : Program) (A : Abi) (entry stack : ℕ)

def spot (b : ℕ) : W := .ofNat 64 (2 ^ 33 * (b + 1) + if b = p.data.length then (16 - (stack + Call.above A) % 16) % 16 else 0)
def envAt : Env := ⟨fun a => (p.code[a.toNat]?).map (·, a + 1), fun | .code i => .ofNat 64 i | .data j => spot p A stack j⟩
def home : W := .ofNat 64 (2 ^ 32)

/-- The byte at offset o of base b. -/
def content (prog m t : List U64) (a b out : List U8) (k o : ℕ) : Isa.Core.Byte :=
  if k < p.data.length then byteOf (p.data.getD k default).words o else match k - p.data.length with
    | 0 => byteOf [home] (o - stack) | 1 => byteOf (wl prog) o | 2 => byteOf (wl m) o | 3 => byteOf (wl t) o
    | 4 => (a.getD o 0#u8).bv | 5 => (b.getD o 0#u8).bv | _ => (out.getD o 0#u8).bv

def stateAt (prog m t : List U64) (a b out : List U8) : State where
  reg l := if l = A.sp then spot p A stack p.data.length + .ofNat 64 stack else if l ∈ A.args then spot p A stack (p.data.length + 1 + A.args.idxOf l) else (A.fixed.lookup l).getD home
  mem x := content p stack prog m t a b out (x.toNat / 2 ^ 33 - 1) (x.toNat - (spot p A stack (x.toNat / 2 ^ 33 - 1)).toNat)
  rip := .ofNat 64 entry

def moderate : Bool :=
  p.code.length < 2 ^ 32 && p.data.length < 2 ^ 20 && p.data.all (fun d => 2 ^ 33 % d.align == 0 && d.size ≤ 2 ^ 32) && stack < 2 ^ 30 &&
    (A.sp :: A.args ++ A.fixed.map (·.1) ++ A.link.toList).Nodup

variable {p A entry stack}

theorem stuck {env : Env} : ∀ {n k u s s1 s2 e1 e2}, Isa.Core.run env n u s = some (s1, e1) → Isa.Core.run env (n + k) u s = some (s2, e2) → env.code s1.rip = none → s2 = s1
  | 0, 0, _, _, _, _, _, _, h1, h2, _ => by simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at h1 h2; exact h2.1.symm.trans h1.1
  | 0, k + 1, _, _, _, _, _, _, h1, h2, c => by
    simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at h1
    simp [Isa.Core.run, step, h1.1, c] at h2
  | n + 1, k, u, s, _, _, _, _, h1, h2, c => by
    rw [Nat.add_right_comm] at h2
    simp only [Isa.Core.run] at h1 h2
    split at h1
    · cases h1
    rename_i e
    simp only [e] at h2
    split at h1
    · cases h1
    split at h2
    · cases h2
    cases h1; cases h2
    exact stuck ‹_› ‹_› c

theorem reads (μ : Mem) (β b n) : (∃ l : List U64, l.length = n ∧ WordsAt μ β b l) ∧ ∃ l : List U8, l.length = n ∧ BytesAt μ β b l := by
  refine ⟨⟨(List.range n).map fun k => ⟨μ.word (β b) (8 * n) k⟩, by simp, fun o ho => ?_⟩, (List.range n).map fun o => ⟨μ (addr β b o)⟩, by simp, fun o ho => by
    rw [List.getElem_map, List.getElem_range]⟩
  rw [List.length_map, List.length_range] at ho
  have := word_byte μ (β b) (8 * n) (o / 8) (o % 8) (by omega) (by omega)
  rw [byteOf_cell, Nat.div_add_mod] at *
  simpa [wl, addr, show o / 8 < n by omega] using this

theorem spot_toNat (b) (hb : b < 2 ^ 30) : ∃ r < 16, (spot p A stack b).toNat = 2 ^ 33 * (b + 1) + r ∧ r = if b = p.data.length then (16 - (stack + Call.above A) % 16) % 16 else 0 :=
  ⟨_, by split <;> omega, by rw [spot, BitVec.toNat_ofNat]; split <;> omega, rfl⟩

theorem mem_at (prog m t a b out k o) (hk : k < 2 ^ 30) (ho : o < 2 ^ 32) : (stateAt p A entry stack prog m t a b out).mem (addr (spot p A stack) k o) = content p stack prog m t a b out k o := by
  obtain ⟨r, _, e, -⟩ := spot_toNat (p := p) (A := A) (stack := stack) k hk
  have a1 : (addr (spot p A stack) k o).toNat = (spot p A stack k).toNat + o := addr_toNat (by omega)
  have a2 : (addr (spot p A stack) k o).toNat / 2 ^ 33 - 1 = k := by omega
  simp only [stateAt, a2]; rw [a1, Nat.add_sub_cancel_left]

theorem called_at (h : moderate p A stack) {prog m t a b out} (l1 : prog.length ≤ most) (lm : m.length = 7704) (l2 : t.length ≤ most) (l3 : a.length ≤ most) (l4 : b.length ≤ most) (lo : out.length ≤ most) :
    Called (envAt p A stack) p A entry stack (spot p A stack) (stateAt p A entry stack prog m t a b out) prog m t a b out := by
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, hd⟩, hD⟩, hs⟩, nd⟩ := h
  let β := spot p A stack
  have base := @spot_toNat p A stack
  have at' := @mem_at p A entry stack
  have ab : Call.above A ≤ 8 := by unfold Call.above; split <;> omega
  unfold most at *
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nd
  have small {r : Region} (hr : r ∈ Contract.all ⟨entry, Call.regions { prog := nl prog, consts := [], tables := t.length, in0 := a.length, in1 := b.length, out := out.length, entry, stack } A p.data.length,
      Call.aligns { prog := nl prog, consts := [], tables := t.length, in0 := a.length, in1 := b.length, out := out.length, entry, stack } A p.data.length, [], [], .any, []⟩ p) : r.base < 2 ^ 30 ∧ r.hi ≤ 2 ^ 32 := by
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, d, e, rfl⟩ := Sym.dataRegions_mem hr
      exact ⟨by have := (List.getElem?_eq_some_iff.1 e).1; dsimp only; omega, (hD d (List.mem_of_getElem? e)).2⟩
    · simp only [Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, nl, List.length_map, memoryWords] at hr
      rcases hr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  refine ⟨⟨fun j d e => ⟨rfl, ?_⟩, fun r hr => ?_, fun x hx => ?_, fun r hr q hq _ ne => ?_⟩, rfl, fun j d e o ho => ?_, by simp [stateAt, β], fun e he => ?_, fun e he => ?_,
    ⟨fun o ho => ?_, fun o ho => ?_, fun o ho => ?_⟩, fun o ho => ?_, fun o ho => ?_, fun o ho => ?_⟩
  · have := (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨r, -, e1, e2⟩ := base j (by omega)
    rw [e1, e2, if_neg (by omega)]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero (hD d (List.mem_of_getElem? e)).1).mul_right _)
  · obtain ⟨_, _, e, -⟩ := base _ (small hr).1; have := small hr; omega
  · simp only [Call.aligns, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only
    · obtain ⟨_, _, e, e'⟩ := base p.data.length (by omega); rw [if_pos rfl] at e'; omega
    · obtain ⟨_, _, e, e'⟩ := base (p.data.length + 2) (by omega); rw [if_neg (by omega)] at e'; omega
  · obtain ⟨_, _, e, -⟩ := base _ (small hr).1; obtain ⟨_, _, e', -⟩ := base _ (small hq).1; have := small hr; have := small hq; omega
  · have := (List.getElem?_eq_some_iff.1 e).1
    have := (hD d (List.mem_of_getElem? e)).2
    rw [at' _ _ _ _ _ _ j o (by omega) (by omega), content, if_pos ‹_›, List.getD_eq_getElem?_getD (l := p.data), e]; rfl
  · obtain ⟨lt, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
    have m : e.1 ∈ A.args := he ▸ List.getElem_mem _
    simp only [stateAt, if_neg (show e.1 ≠ A.sp from fun q => nd.1.1.1 (q ▸ m)), if_pos m]
    rw [← he, nd.2.1.1.idxOf_getElem]
  · have m := List.mem_map_of_mem (f := (·.1)) he
    simp only [stateAt, if_neg (show e.1 ≠ A.sp from fun q => nd.1.1.2 (q ▸ m)), if_neg (show e.1 ∉ A.args from fun q => nd.2.1.2.2 _ q _ m rfl)]
    have nd := nd.2.1.2.1
    revert he nd; generalize A.fixed = l; intro he nd
    induction l with
    | nil => cases he
    | cons x l ih =>
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 he with rfl | he
      · simp [List.lookup]
      · rw [List.lookup_cons, show (e.1 == x.1) = false from beq_eq_false_iff_ne.2 fun q => nd.1 (q ▸ List.mem_map_of_mem he)]; exact ih he nd.2
  all_goals rw [at' _ _ _ _ _ _ _ o (by omega) (by omega), content, if_neg (by omega), Nat.add_sub_cancel_left]
  all_goals simp [ho]

theorem return_at (h : moderate p A stack) (prog m t a b out) : returnAddress A (stateAt p A entry stack prog m t a b out) = home := by
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, hd⟩, hD⟩, hs⟩, nd⟩ := h
  let β := spot p A stack
  have base := @spot_toNat p A stack
  have at' := @mem_at p A entry stack
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nd
  unfold returnAddress; split <;> rename_i l
  · rename_i r
    have m : r ∈ A.link.toList := by simp [l]
    have : A.fixed.lookup r = none := List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun q => nd.2.2.2 _ (.inr (List.mem_map_of_mem he)) _ m q.symm
    simp only [stateAt, if_neg (show r ≠ A.sp from fun q => nd.1.2 (q ▸ m)), if_neg (show r ∉ A.args from fun q => nd.2.2.2 _ (.inl q) _ m rfl), this]; rfl
  · refine eq_of_bytes _ _ fun j hj => ?_
    have := at' prog m t a b out p.data.length (stack + j) (by omega) (by omega)
    rw [content, if_neg (by omega), Nat.sub_self, Nat.add_sub_cancel_left] at this
    have sp : (stateAt p A entry stack prog m t a b out).reg A.sp = spot p A stack p.data.length + .ofNat 64 stack := if_pos rfl
    rw [← word_byte _ _ 8 0 j hj (by omega), sp, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_zero, Nat.zero_add]
    exact this

theorem _root_.NistP.Small.Aeneas.Extern.mono {env As As' run} (h : Extern env p As entry stack run) (s : As ⊆ As') : Extern env p As' entry stack run :=
  fun prog m t a b out => let ⟨A, q, c⟩ := h prog m t a b out; ⟨A, s q, c⟩

/-- STATUS: `Loaded` and `Extern` can be met for code of moderate size. -/
theorem extern_met (h : moderate p A stack) : ∃ env, Loaded env p ∧ ∀ entry, ∃ run, Extern env p [A] entry stack run := by
  have hc : p.code.length < 2 ^ 32 := by simp only [moderate, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  let β := spot p A stack
  have rd (out : Slice U8) (s : State) : ∃ y : Bool × machine.Memory × Slice U8, y.1 = ((s.reg A.status).toNat % 2 ^ 32 == 0) ∧
      WordsAt s.mem β (p.data.length + 2) y.2.1.val ∧ BytesAt s.mem β (p.data.length + 6) y.2.2.val ∧ y.2.2.length = out.length := by
    obtain ⟨l, a, b⟩ := (reads s.mem β (p.data.length + 2) (7704#usize).val).1
    obtain ⟨l', a', b'⟩ := (reads s.mem β (p.data.length + 6) out.val.length).2
    exact ⟨(_, .from l a, .from l' (a' ▸ out.property)), rfl, by rwa [Std.Array.from_val], by rwa [Slice.from_val], by rwa [Slice.length, Slice.from_val]⟩
  choose read rd using rd
  refine ⟨envAt p A stack, fun i ins hi => ?_, fun entry => ?_⟩
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [envAt, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  let start (prog : Slice U64) (m : machine.Memory) (t : Slice U64) (a b out : Slice U8) := stateAt p A entry stack (prog.val.take most) m.val (t.val.take most) (a.val.take most) (b.val.take most) out.val
  let Ends (s s' : State) := ∃ n e, Isa.Core.run (envAt p A stack) n (fun _ _ => 0) s = some (s', e) ∧ s'.rip = home
  refine ⟨fun prog m t i out => if h : ∃ s', Ends (start prog m t i.1 i.2 out) s' then .ok (read out h.choose) else .div,
    fun prog m t a b out => ⟨A, List.mem_singleton_self _, fun lo => ⟨β, start prog m t a b out, fun _ _ => 0, ?_, fun n s' e hr back => ?_⟩⟩⟩
  · exact called_at h (List.length_take_le ..) m.property (List.length_take_le ..) (List.length_take_le ..) (List.length_take_le ..) lo
  · have ret : returnAddress A (start prog m t a b out) = home := return_at h ..
    have ex : ∃ s', Ends (start prog m t a b out) s' := ⟨s', n, e, hr, back.rip.trans ret⟩
    have dead : (envAt p A stack).code home = none := by simp [envAt, home]; omega
    obtain ⟨n', e', h1, h2⟩ := ex.choose_spec
    have same : ex.choose = s' := by
      rcases Nat.le_total n n' with le | le <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      · exact stuck hr h1 (by rw [back.rip, ret, dead])
      · exact (stuck h1 hr (by rw [h2, dead])).symm
    exact ⟨read out s', by simp only [dif_pos ex, same], rd out s'⟩

end NistP.Small.Aeneas.Join
