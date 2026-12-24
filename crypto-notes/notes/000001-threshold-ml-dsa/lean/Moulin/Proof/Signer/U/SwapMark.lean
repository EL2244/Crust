import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.DitherPoints
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.U.Spec
noncomputable section
namespace Moulin.Proof.Firm.Swap
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.Chain.Dither
open Common.Hop (leaves_map leaves_bind)
open Shared.Gauss.Core (leaves_ite)
attribute [local irreducible] least moved first

def Grown (t t' : Attempts) : Prop := (keys t'.blocks).Nodup ∧
  ∀ no i τ, t.get no i = some τ → τ.stage ≠ .made → ∃ τ', t'.get no i = some τ' ∧ τ'.gn = τ.gn ∧ τ'.stage ≠ .made
theorem get_other (l : Blocks) {no i no' i'} (a : Attempt) (h : ¬ (no' = no ∧ i' = i)) :
    getL (putL l no i a) no' i' = getL l no' i' := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [put_cons, get_cons, get_cons, ih]
    by_cases e : b.1 = no
    · simp only [if_pos e]
      by_cases e' : no = no'
      · rw [if_pos e', if_pos (e.trans e'), update_of_ne fun u => h ⟨e'.symm, u⟩]
      · rw [if_neg e', if_neg (e ▸ e')]
    · simp only [if_neg e]
theorem get_self {t : Attempts} {no i τ} (h : t.get no i = some τ) (a : Attempt) (mus) :
    Attempts.get { t.put no i a with mus := mus } no i = some a :=
  get_put (by_contra fun m => by rw [get_eq, (get_none i).2 m] at h; cases h) ..
theorem grown_self {t : Attempts} (k : (keys t.blocks).Nodup) : Grown t t := ⟨k, fun _ _ τ h m => ⟨τ, h, rfl, m⟩⟩
theorem grown_put {t : Attempts} (k : (keys t.blocks).Nodup) {no i τ} (h : t.get no i = some τ) {a : Attempt}
    (gn : τ.stage ≠ .made → a.gn = τ.gn) (m : a.stage ≠ .made) (mus) : Grown t { t.put no i a with mus := mus } := by
  refine ⟨(keys_put ..).symm ▸ k, fun no' i' τ' h' m' => ?_⟩
  by_cases e : no' = no ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := e
    obtain rfl := Option.some.inj (h.symm.trans h')
    exact ⟨a, get_self h .., gn m', m⟩
  · exact ⟨τ', (get_other _ a e).trans h', rfl, m'⟩
theorem grown_append {t : Attempts} (k : (keys t.blocks).Nodup) {no} (h : t.blocks.lookup no = none) (b) :
    Grown t { t with blocks := t.blocks ++ [(no, b)] } := by
  refine ⟨?_, fun no' i τ h' m => ⟨τ, ?_, rfl, m⟩⟩
  · rw [keys, List.map_append]
    exact List.Nodup.append k (List.nodup_singleton _) (List.disjoint_singleton.2 (lookup_none.1 h))
  · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 h'
    simp only [Attempts.get, List.lookup_append, hx, Option.some_or, Option.map_some, e]
theorem quiet (C : Caps) (x : Ask) (s : State) (k : (keys s.tries.blocks).Nodup)
    (hx : ∀ no i m aw sh, x ≠ .use (.commit no i m aw sh)) : Leaves (fun v => v.2.set = s.set ∧
      v.2.tries.mus = s.tries.mus ∧ Grown s.tries v.2.tries) (reply (early C) x s) := by
  have same : s.set = s.set ∧ s.tries.mus = s.tries.mus ∧ Grown s.tries s.tries := ⟨rfl, rfl, grown_self k⟩
  cases x with
  | f y => exact leaves_map _ fun _ => same
  | opens cls rho => simp only [reply]; split_ifs <;> exact same
  | use u =>
    simp only [reply]; split
    swap; · exact same
    refine leaves_bind (P := fun v : Option (u.Value × Attempts × Cover) => ∀ y ∈ v, y.2.2 = s.set ∧ y.2.1.mus = s.tries.mus ∧ Grown s.tries y.2.1) ?_ fun
      | none, _ => same
      | some y, h => h y rfl
    cases u with
    | block no a =>
      simp only [early, Chain.simulate]
      exact leaves_ite (fun c _ => by rintro _ ⟨⟩; exact ⟨rfl, rfl, grown_append k c.1 _⟩) fun _ => nofun
    | commit no i m aw sh => exact (hx _ _ _ _ _ rfl).elim
    | test no i c =>
      simp only [early]; split
      · rename_i h; rintro _ ⟨⟩; exact ⟨rfl, rfl, grown_put k h (by exact fun _ => rfl) (by nofun) s.tries.mus⟩
      · exact nofun
    | release no i =>
      simp only [early]; split
      · rename_i h; split_ifs <;> rintro _ ⟨⟩ <;> exact ⟨rfl, rfl, grown_put k h (by exact fun _ => rfl) (by nofun) s.tries.mus⟩
      · exact nofun

def Marked (t : Attempts) (set : Cover) (l : Picks) (marks : Marks) : Prop := (keys t.blocks).Nodup ∧
  (∀ e ∈ l, ∃ τ, t.get e.1.1 e.1.2 = some τ ∧ τ.stage ≠ .made) ∧ ∀ y, set y ≠ none → marks y = none → Hidden t l y
theorem Marked.grow {t t' set l marks} (h : Marked t set l marks) (G : Grown t t') : Marked t' set l marks := by
  refine ⟨G.1, fun e he => ?_, fun y a b => ?_⟩
  · obtain ⟨τ, a, b⟩ := h.2.1 e he
    obtain ⟨τ', a', -, b'⟩ := G.2 _ _ τ a b
    exact ⟨τ', a', b'⟩
  · obtain ⟨e, he, τ, hτ, gn⟩ := h.2.2 y a b
    obtain ⟨τ₀, a, b⟩ := h.2.1 e (List.mem_of_find?_eq_some he)
    obtain rfl := Option.some.inj (a.symm.trans hτ)
    obtain ⟨τ', a', c, -⟩ := G.2 _ _ τ₀ a b
    exact ⟨e, he, τ', a', c.trans gn⟩
theorem fold_cases {ι X Y : Type} {i : DecidableEq X} (y : ι → X) (f : ι → Y) (x : X) (L : List ι) (T : X → Y) :
    (∃ j, y j = x ∧ L.foldl (fun T j => update T (y j) (f j)) T x = f j) ∨
      (∀ j ∈ L, y j ≠ x) ∧ L.foldl (fun T j => update T (y j) (f j)) T x = T x := by
  induction L generalizing T with
  | nil => exact .inr ⟨nofun, rfl⟩
  | cons a L ih =>
    refine (ih (update T (y a) (f a))).elim .inl fun ⟨off, e⟩ => ?_
    by_cases u : y a = x
    · exact .inl ⟨a, u, e.trans (u ▸ update_self ..)⟩
    · exact .inr ⟨List.forall_mem_cons.2 ⟨u, off⟩, e.trans (update_of_ne (Ne.symm u) ..)⟩
theorem Marked.write {t set l marks} (h : Marked t set l marks) {no i a} (get : t.get no i = some a) (m : a.stage ≠ .made)
    (y : Fin 16 → Bytes) (o) (p : Option (Fin 16)) (v : Fin 16 → Option Slot) (hv : ∀ j, v j = none → p = some j ∧ a.gn = 1) :
    Marked t (set.put y o) ((p.map fun j => ((no, i), y j)).toList ++ l) (marks.put y v) := by
  refine ⟨h.1, fun e he => ?_, fun x b c => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 he); exact ⟨a, get, m⟩
    · exact h.2.1 e he
  rcases fold_cases y v x (List.finRange 16) marks with ⟨j, rfl, e⟩ | ⟨off, e⟩
  · obtain ⟨rfl, gn⟩ := hv j (e.symm.trans c)
    exact ⟨((no, i), y j), by simp, a, get, gn⟩
  · obtain ⟨e', he, rest⟩ := h.2.2 x (fun u => b ((writes_off o _ off set).trans u)) (e.symm.trans c)
    refine ⟨e', ?_, rest⟩
    cases p with
    | none => exact he
    | some j => exact (List.find?_cons_of_neg (by simpa using off j (List.mem_finRange j))).trans he
end Moulin.Proof.Firm.Swap
