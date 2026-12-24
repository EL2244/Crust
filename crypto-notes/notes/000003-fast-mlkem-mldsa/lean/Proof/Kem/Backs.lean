import Proof.Twin.Sponge
import Proof.Kem.Calls
import Proof.Top.Hashing
/-! # The calls of a target are those of its assembly -/
namespace PQ.Kem
open Isa.Core (Program)
open Top

def Listed (asm : List Program) (T : Target) (l : List Entry) : Prop :=
  ∀ e ∈ l, (e.2.1.meaning T e.2.2).Total ∧ ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning T e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning T e.2.2)

/-- All routines of the list satisfy their contracts in one file. -/
def Acting (p : Program) (T : Target) (l : List Entry) : Prop := ∀ e ∈ l, PQ.Acts p e.1 (e.2.1.meaning T e.2.2)

variable {asm : List Program} {T : Target} {p : Program}

theorem Listed.append {a b} (h : Listed asm T a) (k : Listed asm T b) : Listed asm T (a ++ b) :=
  fun e he => (List.mem_append.1 he).elim (h e) (k e)
theorem Acting.append {a b} (h : Acting p T a) (k : Acting p T b) : Acting p T (a ++ b) :=
  fun e he => (List.mem_append.1 he).elim (h e) (k e)

theorem Acting.map {α : Type} {l : List α} {f : α → Entry} (h : ∀ x ∈ l, PQ.Acts p (f x).1 ((f x).2.1.meaning T (f x).2.2)) :
    Acting p T (l.map f) := fun e he => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact h x hx

theorem Acting.arithmetic {js ss} (h : ∀ e ∈ js, Means p e.1 (jobs T e.2.2 e.2.1)) (k : ∀ e ∈ ss, Means p e.1 (select T e.2.1 e.2.2)) :
    Acting p T (arithmetic js ss) := (Acting.map fun x hx => (h x hx).acts).append (.map fun x hx => (k x hx).acts)

theorem Acting.listed {l} (h : Acting p T l) (k : l.all (fun e => (e.2.1.meaning T e.2.2).sig.real p) = true) (hp : p ∈ asm) : Listed asm T l :=
  fun e he => have r := List.all_eq_true.1 k e he; ⟨(h e he).total r, p, hp, Sig.callable _ r, h e he⟩

theorem Listed.pool {l} (k : (callsOf l).all (·.2.1.narrow) = true)
    (h : ∀ e ∈ callsOf l, ∃ p ∈ asm, Callable p e.1 (e.2.1.meaning e.2.2).sig ∧ PQ.Acts p e.1 (e.2.1.meaning e.2.2)) :
    Listed asm T (pool l) := fun e he => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact ⟨Common.total _ (List.all_eq_true.1 k x hx), h x hx⟩

def Call.silent (T : Target) : Call → Bool
  | .riding Js .. => !(Kem.jobs T 0 Js).sig.status && constants (Kem.jobs T 0 Js).sig == []
  | .common c => c.brief
  | _ => true

theorem Call.formed {c : Call} (h : c.silent T = true) (s) : Fixed (@Call.meaning · T s c) ∨ Hashed (@Call.meaning · T s c) := by
  cases c with
  | common c => exact Common.formed s h
  | riding Js r r' =>
    simp only [silent, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact .inr (riding_hashed (Kem.jobs T s Js) h.1 ⟨Nat.le_trans (Nat.le_of_eq (congrArg List.length h.2)) (by decide),
      fun v hv => absurd (h.2 ▸ show v ∈ constants (Kem.jobs T 0 Js).sig from hv) List.not_mem_nil, nofun⟩ r r')
  | _ => exact .inl fun _ => rfl

def Build.sane (B : Build) : Bool :=
  B.calls.all (fun e => let g := (e.2.1.meaning B.L.T e.2.2).sig; g.tidy && e.2.1.silent B.L.T && g.wordwise && g.a64 == B.L.T.a64) &&
    distinct ((code B.wipe, []) :: (code "memcmp", []) :: B.calls.map fun e => (code e.1, (e.2.1.meaning B.L.T e.2.2).sig.params))

structure Build.Backed (B : Build) (asm : List Program) : Prop where
  calls : Listed asm B.L.T B.calls
  wipe : ∃ p ∈ asm, ∀ {n}, 0 < n → n % 64 = 0 → n ≤ 131072 →
    Callable p B.wipe ((Common.wipe B.L.T.a64 n).meaning 0).sig ∧ PQ.Acts p B.wipe ((Common.wipe B.L.T.a64 n).meaning 0)
  sane : B.sane = true

theorem Build.Backed.backs {B : Build} (h : B.Backed asm) (text P C) {f μ} (r : B.Routines f μ) :
    PQ.Build.Backs ⟨B.L.T.a64, asm, text⟩ P C f μ := by
  obtain ⟨tag, e, rfl⟩ := r
  unfold Build.named at e
  split at e
  · obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 e
    obtain rfl := of_decide_eq_true e
    simp only [Build.meaning, Build.table, hx, Option.map_some]
    have := h.sane
    simp only [Build.sane, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    have := this.1 x (List.mem_of_getElem? hx)
    exact .inl ⟨this.2, this.1.2, (h.calls x (List.mem_of_getElem? hx)).2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨p, hp, w⟩ := h.wipe
    exact .inl ⟨rfl, by simp [Build.meaning, Build.table, Call.meaning, Common.meaning, Sig.wordwise, Param.output]; split <;> omega,
      p, hp, e.1.1.1 ▸ w e.1.1.2 e.1.2 e.2⟩
  · exact .inr (.inl ⟨of_decide_eq_true e, _, rfl⟩)
  · cases e

theorem Build.Routines.cases [Perm] {B : Build} {f μ} (r : B.Routines f μ) :
    (∃ (i : Nat) (x : Entry), B.calls[i]? = some x ∧ f = x.1 ∧ μ = x.2.1.meaning B.L.T x.2.2) ∨
      (f = B.wipe ∧ ∃ n, μ = (Common.wipe B.L.T.a64 n).meaning 0) ∨ (f = "memcmp" ∧ ∃ n, μ = memcmp n) := by
  obtain ⟨tag, e, rfl⟩ := r
  unfold Build.named at e
  split at e
  · obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 e
    exact .inl ⟨_, x, hx, (of_decide_eq_true e).symm, by simp only [Build.meaning, Build.table, hx, Option.map_some]⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact .inr (.inl ⟨e.1.1.1, _, rfl⟩)
  · exact .inr (.inr ⟨of_decide_eq_true e, _, rfl⟩)
  · cases e

theorem Build.Backed.formed {B : Build} (h : B.Backed asm) (text P C) : PQ.Build.Formed ⟨B.L.T.a64, asm, text⟩ P C (@Build.Routines · B) := by
  have s := h.sane
  simp only [Build.sane, Bool.and_eq_true, List.all_eq_true] at s
  have d := distinct_ok s.2
  have at' : ∀ (i : Nat) (x : Entry), B.calls[i]? = some x → ((code B.wipe, []) :: (code "memcmp", []) ::
      B.calls.map fun e => (code e.1, (e.2.1.meaning B.L.T e.2.2).sig.params))[i + 2]? = some (code x.1, (x.2.1.meaning B.L.T x.2.2).sig.params) :=
    fun i x e => by simp [e]
  have w : ∀ (i : Nat) (x : Entry), B.calls[i]? = some x → x.1 ≠ B.wipe := fun i x e c =>
    Bool.noConfusion (d 0 (i + 2) _ _ (by omega) rfl (at' i x e) (congrArg code c.symm))
  have c : ∀ (i : Nat) (x : Entry), B.calls[i]? = some x → x.1 ≠ "memcmp" := fun i x e c =>
    Bool.noConfusion (d 1 (i + 2) _ _ (by omega) rfl (at' i x e) (congrArg code c.symm))
  have wc : B.wipe ≠ "memcmp" := fun c => Bool.noConfusion (d 0 1 _ _ (by omega) rfl rfl (congrArg code c))
  refine ⟨fun π f μ r => ?_, fun _ _ => h.backs _ _ _, fun f μ r => ?_, fun π f μ μ' m m' args r r' a b => ?_⟩
  · obtain ⟨tag, e, rfl⟩ := r
    refine ⟨(@Build.meaning · B tag), rfl, fun _ => ⟨tag, e, rfl⟩, ?_⟩
    unfold Build.named at e
    split at e
    · obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 e
      obtain rfl := of_decide_eq_true e
      have k := s.1 x (List.mem_of_getElem? hx)
      simp only [Build.meaning, Build.table, hx, Option.map_some]
      exact (Call.formed k.1.1.2 _).imp_right (⟨·, eq_of_beq k.2, k.1.2, (h.calls x (List.mem_of_getElem? hx)).2⟩)
    · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
    · cases e
  · rcases r.cases with ⟨i, x, e, _, rfl⟩ | ⟨_, n, rfl⟩ | ⟨_, n, rfl⟩
    · exact ⟨(h.calls x (List.mem_of_getElem? e)).1, (s.1 x (List.mem_of_getElem? e)).1.1.1⟩
    · exact ⟨Common.total 0 rfl, by simp [Common.meaning, Sig.tidy, Param.output, spansApart]⟩
    · exact ⟨memcmp_total n, rfl⟩
  · rcases r.cases with ⟨i, x, e, rfl, rfl⟩ | ⟨rfl, n, rfl⟩ | ⟨rfl, n, rfl⟩ <;>
      rcases r'.cases with ⟨j, y, e', k, rfl⟩ | ⟨k, n', rfl⟩ | ⟨k, n', rfl⟩
    · rw [Call.sig_eq, ← Twin.real_eq] at a b
      rcases Nat.lt_trichotomy i j with l | rfl | l
      · exact (clash_ok (d _ _ _ _ (by omega) (at' i x e) (at' j y e') (congrArg code k)) a b).elim
      · cases e.symm.trans e'; rfl
      · exact (clash_ok (d _ _ _ _ (by omega) (at' j y e') (at' i x e) (congrArg code k.symm)) b a).elim
    · exact (w i x e k).elim
    · exact (c i x e k).elim
    · exact (w j y e' k.symm).elim
    · cases (a.const (i := 1) rfl).symm.trans (b.const (i := 1) rfl); rfl
    · exact (wc k).elim
    · exact (c j y e' k.symm).elim
    · exact (wc k.symm).elim
    · cases (a.const (i := 2) rfl).symm.trans (b.const (i := 2) rfl); rfl

theorem Build.Backed.proved {B : Build} (h : B.Backed asm) {text P C api}
    (stands : ∀ e ∈ called text, PQ.Build.Stands ⟨B.L.T.a64, asm, text⟩ P C e.1 e.2)
    (blind : Blind (linked text) (@Build.Routines · B) api) : PQ.Build.Proved ⟨B.L.T.a64, asm, text⟩ api := (h.formed text P C).proved stands blind

end PQ.Kem
