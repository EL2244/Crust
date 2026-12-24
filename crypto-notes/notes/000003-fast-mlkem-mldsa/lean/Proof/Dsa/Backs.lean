import Proof.Dsa.Routines
import Proof.Top.Hashing
/-! # The routines that a target calls satisfy their contracts in its assembly -/
namespace PQ.Dsa
open Isa.Core (Program)
open Top

/-- Each routine satisfies its contract, and the contract has results for all inputs. -/
def Listed (asm : List Program) (T : Target) (s : Nat) (l : List (String × Own)) : Prop :=
  ∀ e ∈ l, (∃ p ∈ asm, Callable p e.1 (e.2.meaning T s).sig ∧ PQ.Acts p e.1 (e.2.meaning T s)) ∧ (e.2.meaning T s).Total

variable {asm : List Program} {T : Target} {s : Nat} {p : Program}

theorem Listed.append {a b} (h : Listed asm T s a) (k : Listed asm T s b) : Listed asm T s (a ++ b) :=
  fun e he => (List.mem_append.1 he).elim (h e) (k e)

theorem Listed.of {l : List (String × Own)} (h : ∀ e ∈ l, PQ.Acts p e.1 (e.2.meaning T s))
    (k : l.all (fun e => (e.2.meaning T s).sig.real p) = true) (hp : p ∈ asm) : Listed asm T s l :=
  fun e he => ⟨⟨p, hp, Sig.callable _ (List.all_eq_true.1 k e he), h e he⟩, (h e he).total (List.all_eq_true.1 k e he)⟩

def Build.rows [Perm] (B : Build) : List (String × Meaning) :=
  ("verify_c", readyingC B.T) :: (B.own.map (fun e => (e.1, e.2.meaning B.T B.stack)) ++ B.commons.map fun e => (e.1, e.2.1.meaning e.2.2))

def Build.keys (B : Build) : List (Nat × List Param) :=
  (code B.wipe, []) :: (code "memcmp", []) :: (code "spoil", []) :: B.rows.map fun e => (code e.1, e.2.sig.params)

def Build.sane (B : Build) : Bool :=
  B.rows.tail.all (fun e => e.2.sig.tidy && (e.2.sig.a64 == B.shape.a64 && e.2.sig.wordwise)) && distinct B.keys && B.commons.all fun e => e.2.1.narrow && e.2.1.brief

structure Build.Backed (B : Build) (asm : List Program) : Prop where
  own : Listed asm B.T B.stack B.own
  pool : ∀ e ∈ B.commons, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2)
  wipe : ∀ n, 0 < n → n % 64 = 0 → n ≤ 131072 → ∃ p ∈ asm, Callable p B.wipe ((Common.wipe B.shape.a64 n).meaning 0).sig ∧
    PQ.Acts p B.wipe ((Common.wipe B.shape.a64 n).meaning 0)
  verify : (readyingC B.T).Total
  sane : B.sane = true

variable {B : Build}

theorem carrying_hashed (μ : Meaning) (st : μ.sig.status = false) (c : Small μ.sig []) : Hashed (@carrying · μ) := by
  let t := rounding Spec.Keccak.roundConstants (mixing μ.sig.inSizes.sum 17)
  refine ⟨({ carrying μ with post i o := μ.post (i.take μ.sig.inSizes.length) o }, μ.sig.outSizes.length,
    (List.range 25).map (t, ·) ++ (List.range 21).map (t, ·)), ⟨?_, ?_, fun e he => ?_⟩, fun π => ⟨rfl, rfl, rfl, fun i o li _ => and_congr_right' ?_⟩⟩
  · simpa [carrying, Param.both, Param.input, Param.output] using c.1
  · simpa [carrying, Param.both, Param.input, Param.output] using c.2.1
  · rw [← List.map_append] at he
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 he
    exact (by decide : 27 ≤ 512)
  have so : (@carrying Spec.Keccak.real μ).sig.outSizes = μ.sig.outSizes ++ [200, 168] := by
    simp [carrying, Sig.outSizes, st, Param.both, Param.input, Param.output]
  have si : (carrying μ).sig.inSizes = μ.sig.inSizes ++ [200, 136] := by simp [carrying, Sig.inSizes, Param.both, Param.input, Param.output]
  obtain ⟨u, v, rfl, lu, fu, lv⟩ := sizes_append (li.trans si)
  obtain ⟨x, w, rfl, lx, lw⟩ := List.map_eq_cons_iff.1 lv
  obtain ⟨y, rfl, ly⟩ := List.map_eq_singleton_iff.1 lw
  have e := eval_mixing (u := u.flatten) (k := 17) lx ly
  have b := fun a r => bytesOf_state a 25 r (Nat.le_refl _)
  have c := fun a => bytesOf_state a 21 [] (by decide)
  simp only [List.append_nil, List.take_of_length_le (Nat.le_of_eq (length_stateBytes _))] at b c
  simp only [so, List.drop_left, cut, List.map_map, List.map_append, Function.comp_def, b, t, eval_rounding, ← fu, ← lu, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, e]
  rw [List.drop_left' (by simp), c]
  simp [Spec.Keccak.absorbBlock, Spec.Keccak.permute]

theorem Own.formed (T s) (c : Own) : Fixed (@Own.meaning · T s c) ∨ Hashed (@Own.meaning · T s c) := by
  cases c <;> first | exact .inl fun _ => rfl | exact .inr (carrying_hashed _ rfl ⟨Nat.zero_le _, nofun, nofun⟩)

theorem Build.keys_at [Perm] {f μ} (m : (f, μ) ∈ B.rows) : ∃ i, B.rows[i]? = some (f, μ) ∧ B.keys[i + 3]? = some (code f, μ.sig.params) := by
  have key {α : Type} (l : List (String × α)) (μ ν : α → Meaning) (h : ∀ a, (μ a).sig = (ν a).sig) :
      (l.map fun e => (e.1, μ e.2)).map (fun e => (code e.1, e.2.sig.params)) = (l.map fun e => (e.1, ν e.2)).map fun e => (code e.1, e.2.sig.params) := by
    simp [h]
  have : B.keys.drop 3 = B.rows.map fun e => (code e.1, e.2.sig.params) := by
    unfold Build.keys Build.rows
    rw [List.map_cons, List.map_cons, List.map_append, List.map_append,
      key B.own (·.meaning B.T B.stack) (@Own.meaning Spec.Keccak.real B.T B.stack) fun a => by cases a <;> (conv => congr <;> whnf),
      key B.commons (fun a => a.1.meaning a.2) (fun a => @Common.meaning Spec.Keccak.real a.2 a.1) fun a =>
        (Common.sig_eq ..).trans (@Common.sig_eq Spec.Keccak.real ..).symm]; rfl
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 m
  exact ⟨i, e, by rw [Nat.add_comm, ← List.getElem?_drop, this, List.getElem?_map, e]; rfl⟩

theorem Build.Routines.cases [Perm] {f μ} (r : B.Routines f μ) : (f, μ) ∈ B.rows ∨ (f = B.wipe ∧ ∃ n, μ = (Common.wipe B.shape.a64 n).meaning 0) ∨
    (f = "memcmp" ∧ ∃ n, μ = PQ.memcmp n) ∨ (f = "spoil" ∧ ∃ n, μ = PQ.spoil n) := by
  cases r with
  | own h => exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  | pool h => exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h)))
  | wipe => exact .inr (.inl ⟨rfl, _, rfl⟩)
  | memcmp => exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
  | spoil => exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))
  | verify => exact .inl (List.mem_cons_self ..)

theorem Build.Backed.backs (h : B.Backed asm) (text) {f μ} (r : B.Routines f μ) :
    PQ.Build.Backs ⟨B.shape.a64, asm, text⟩ (fun _ => True) (fun i o => Math.Dsa.Below 2 (small i) → B.T.C o (small i)) f μ := by
  have s := h.sane
  simp only [Build.sane, Bool.and_eq_true, List.all_eq_true] at s
  cases r with
  | own e => have := s.1.1 _ (List.mem_append_left _ (List.mem_map_of_mem e)); exact .inl ⟨eq_of_beq this.2.1, this.2.2, (h.own _ e).1⟩
  | pool e => have := s.1.1 _ (List.mem_append_right _ (List.mem_map_of_mem e)); exact .inl ⟨eq_of_beq this.2.1, this.2.2, h.pool _ e⟩
  | wipe a b c => exact .inl ⟨rfl, by cases B.shape.a64 <;> simp [Common.meaning, Sig.wordwise, Param.output], h.wipe _ a b c⟩
  | memcmp => exact .inr (.inl ⟨rfl, _, rfl⟩)
  | spoil => exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
  | verify => exact .inr (.inr (.inr ⟨rfl, rfl⟩))

theorem Build.Backed.formed (h : B.Backed asm) (text) : PQ.Build.Formed ⟨B.shape.a64, asm, text⟩ (fun _ => True)
    (fun i o => Math.Dsa.Below 2 (small i) → B.T.C o (small i)) (@Build.Routines · B) := by
  have s := h.sane
  simp only [Build.sane, Bool.and_eq_true, List.all_eq_true] at s
  have d := distinct_ok s.1.2
  have apart : ∀ {i j : Nat} {a b : String} {x}, i < j → B.keys[i]? = some (code a, []) → B.keys[j]? = some (code b, x) → a ≠ b :=
    fun l u v c => Bool.noConfusion (d _ _ _ _ l u v (congrArg code c))
  have w : ∀ [Perm] {f μ}, (f, μ) ∈ B.rows → B.wipe ≠ f ∧ "memcmp" ≠ f ∧ "spoil" ≠ f := fun m =>
    let ⟨_, _, e⟩ := Build.keys_at m; ⟨apart (i := 0) (by omega) rfl e, apart (i := 1) (by omega) rfl e, apart (i := 2) (by omega) rfl e⟩
  have wc : B.wipe ≠ "memcmp" := apart (i := 0) (j := 1) (by omega) rfl rfl
  have ws : B.wipe ≠ "spoil" := apart (i := 0) (j := 2) (by omega) rfl rfl
  refine ⟨fun π f μ r => ?_, fun _ _ => h.backs _, fun f μ r => ?_, fun π f μ μ' m m' args r r' a b => ?_⟩
  · cases r with
    | @own x e =>
      have := s.1.1 _ (List.mem_append_left _ (List.mem_map_of_mem e))
      exact ⟨(@Own.meaning · B.T B.stack x.2), rfl, fun _ => .own e, (Own.formed ..).imp_right (⟨·, eq_of_beq this.2.1, this.2.2, (h.own _ e).1⟩)⟩
    | @pool x e =>
      have := s.1.1 _ (List.mem_append_right _ (List.mem_map_of_mem e))
      exact ⟨(@Common.meaning · x.2.2 x.2.1), rfl, fun _ => .pool e, (Common.formed _ (s.2 _ e).2).imp_right (⟨·, eq_of_beq this.2.1, this.2.2, h.pool _ e⟩)⟩
    | wipe a b c => exact ⟨fun _ => _, rfl, fun _ => .wipe a b c, .inl fun _ => rfl⟩
    | memcmp => exact ⟨fun _ => _, rfl, fun _ => .memcmp, .inl fun _ => rfl⟩
    | spoil => exact ⟨fun _ => _, rfl, fun _ => .spoil, .inl fun _ => rfl⟩
    | verify => exact ⟨fun _ => _, rfl, fun _ => .verify, .inl fun _ => rfl⟩
  · cases r with
    | own e => exact ⟨(h.own _ e).2, (s.1.1 _ (List.mem_append_left _ (List.mem_map_of_mem e))).1⟩
    | pool e => exact ⟨Common.total _ (s.2 _ e).1, (s.1.1 _ (List.mem_append_right _ (List.mem_map_of_mem e))).1⟩
    | wipe => exact ⟨Common.total 0 rfl, by simp [Common.meaning, Sig.tidy, Param.output, spansApart]⟩
    | memcmp => exact ⟨memcmp_total _, rfl⟩
    | spoil => exact ⟨spoil_total _, by unfold PQ.spoil; split <;> simp [Sig.tidy, Param.scratch, Param.input, spansApart]⟩
    | verify => exact ⟨h.verify, rfl⟩
  · rcases r.cases with x | ⟨e, n, rfl⟩ | ⟨e, n, rfl⟩ | ⟨e, n, rfl⟩ <;> rcases r'.cases with y | ⟨k, n', rfl⟩ | ⟨k, n', rfl⟩ | ⟨k, n', rfl⟩
    · obtain ⟨i, x, u⟩ := Build.keys_at x
      obtain ⟨j, y, v⟩ := Build.keys_at y
      rcases Nat.lt_trichotomy i j with l | rfl | l
      · exact (clash_ok (d _ _ _ _ (by omega) u v rfl) a b).elim
      · exact (Prod.mk.inj (Option.some.inj (x.symm.trans y))).2
      · exact (clash_ok (d _ _ _ _ (by omega) v u rfl) b a).elim
    · exact ((w x).1 k.symm).elim
    · exact ((w x).2.1 k.symm).elim
    · exact ((w x).2.2 k.symm).elim
    · exact ((w y).1 e.symm).elim
    · cases (a.const (i := 1) rfl).symm.trans (b.const (i := 1) rfl); rfl
    · exact (wc (e.symm.trans k)).elim
    · exact (ws (e.symm.trans k)).elim
    · exact ((w y).2.1 e.symm).elim
    · exact (wc (k.symm.trans e)).elim
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl
    · exact absurd (e.symm.trans k) (by decide)
    · exact ((w y).2.2 e.symm).elim
    · exact (ws (k.symm.trans e)).elim
    · exact absurd (e.symm.trans k) (by decide)
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl

theorem Build.Backed.proved (h : B.Backed asm) {text api}
    (stands : ∀ e ∈ called text, PQ.Build.Stands ⟨B.shape.a64, asm, text⟩ (fun _ => True) (fun i o => Math.Dsa.Below 2 (small i) → B.T.C o (small i)) e.1 e.2)
    (blind : Blind (linked text) (@Build.Routines · B) api) : PQ.Build.Proved ⟨B.shape.a64, asm, text⟩ api := (h.formed text).proved stands blind

end PQ.Dsa
