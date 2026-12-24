import MoulinUnaided.Whole.Digest.Chain
open Common
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
variable {G : Moulin.Engine.Setup} {It Pad Share Long : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long]
  [Nonempty Long] {A : Codes G It Pad Share Long} {l : List Hashed}

def Codes.Apart (A : Codes G It Pad Share Long) (l : List Hashed) : Prop := ∀ x ∈ l, ∀ y ∈ l, A.of x = A.of y → x = y
theorem apart_of (hA : A.Ok) (h : ¬ A.Collides (A.found l)) : A.Apart l := fun x hx y hy e => by
  by_contra hne
  cases hf : A.found l with
  | none =>
    exact absurd (List.find?_eq_none.1 hf (A.input x, A.input y) (List.mem_product.2 ⟨List.mem_map_of_mem hx, List.mem_map_of_mem hy⟩))
      (by simpa using ⟨fun h => hne (hA.1 h), e⟩)
  | some p => exact h ⟨p, hf, by simpa using List.find?_some hf⟩
theorem Codes.Apart.mono (h : A.Apart l) {l' : List Hashed} (s : l' ⊆ l) : A.Apart l' := fun x hx y hy => h x (s hx) y (s hy)
theorem written_inj (h : A.Apart l) {t t' : Named Bytes} (ht : t.inputs ⊆ l) (ht' : t'.inputs ⊆ l) (e : A.written t = A.written t') :
    t = t' := by
  obtain ⟨k, K, ro, S, n, new⟩ := t
  obtain ⟨k', K', ro', S', n', new'⟩ := t'
  simp only [Codes.written, Written.mk.injEq] at e
  obtain ⟨rfl, rfl, e1, rfl, rfl, e2⟩ := e
  cases h _ (ht List.mem_cons_self) _ (ht' List.mem_cons_self) e1
  rcases new with _ | ⟨a, b, c⟩ <;> rcases new' with _ | ⟨a', b', c'⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at e2
  · rfl
  · cases h _ (ht (by simp [Named.inputs])) _ (ht' (by simp [Named.inputs])) e2.1
    cases h _ (ht (by simp [Named.inputs])) _ (ht' (by simp [Named.inputs])) e2.2
    rfl
theorem bytes_inj (hA : A.Ok) : Function.Injective A.bytes := fun ⟨_, _, _, _, _, n⟩ ⟨_, _, _, _, _, n'⟩ e => by
  simp only [Codes.bytes, Named.mk.injEq] at e ⊢
  exact ⟨e.1, e.2.1, hA.2.2.2.1 e.2.2.1, e.2.2.2.1, e.2.2.2.2.1,
    Option.map_injective (hA.2.2.2.1.prodMap Function.injective_id) e.2.2.2.2.2⟩
theorem top_mem (r : Sid) (m : List (Link G It)) : A.top r m ∈ A.inputs r m := by cases m <;> exact List.mem_cons_self
theorem top_inj (hA : A.Ok) (h : A.Apart l) {r r' : Sid} {m m' : List (Link G It)} (hm : A.inputs r m ⊆ l) (hm' : A.inputs r' m' ⊆ l)
    (e : A.top r m = A.top r' m') : r = r' ∧ m = m' := by
  induction m generalizing m' with
  | nil =>
    rcases m' with _ | ⟨x', m'⟩
    · injection e with e1 e2
      exact ⟨Prod.ext (bytes_inj hA (written_inj h (List.subset_of_cons_subset hm) (List.subset_of_cons_subset hm') e1)) e2, rfl⟩
    · cases x' <;> cases e
  | cons x m ih =>
    rcases m' with _ | ⟨x', m'⟩
    · cases x <;> cases e
    have s := List.subset_of_cons_subset hm
    have s' := List.subset_of_cons_subset hm'
    have back (e : A.of (A.top r m) = A.of (A.top r' m')) := ih s s' (h _ (s (top_mem ..)) _ (s' (top_mem ..)) e)
    cases x <;> cases x' <;> simp only [Codes.top, Codes.step, reduceCtorEq, Hashed.view.injEq, Hashed.split.injEq,
      Hashed.wave.injEq] at e
    · obtain ⟨rfl, rfl⟩ := back e.1; cases hA.2.1 _ e.2; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := back e.1; cases hA.2.1 _ e.2.1; cases e.2.2; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := back e.1; cases e.2.1; cases e.2.2; exact ⟨rfl, rfl⟩
theorem digest_inj (hA : A.Ok) (h : A.Apart l) {d d' : Chain G It} (hd : A.inputs d.1 d.2 ⊆ l) (hd' : A.inputs d'.1 d'.2 ⊆ l)
    (e : A.digest d = A.digest d') : d = d' :=
  let ⟨e1, e2⟩ := top_inj hA h hd hd' (h _ (hd (top_mem ..)) _ (hd' (top_mem ..)) e); Prod.ext e1 e2
theorem context_inj (h : A.Apart l) {c c' : Context Bytes} (hc : A.contextual c ⊆ l) (hc' : A.contextual c' ⊆ l)
    (e : A.of (A.context c) = A.of (A.context c')) : c = c' := by
  have e := h _ (hc List.mem_cons_self) _ (hc' List.mem_cons_self) e
  rcases c with x | t <;> rcases c' with x' | t' <;> simp only [Codes.context, reduceCtorEq, Hashed.roster.injEq, Hashed.task.injEq] at e
  · rw [e]
  · rw [written_inj h (List.subset_of_cons_subset hc) (List.subset_of_cons_subset hc') e]
theorem pair_inj (h : A.Apart l) {i j i' j' c c' ct ct'} (hc : (A.pair i j c ct).2 ⊆ l) (hc' : (A.pair i' j' c' ct').2 ⊆ l)
    (e : (A.pair i j c ct).1 = (A.pair i' j' c' ct').1) : (i, j, c, ct) = (i', j', c', ct') := by
  injection e with e1 e2 e3 e4
  rw [e1, e2, context_inj h hc hc' e3, e4]
theorem code_inj (hA : A.Ok) (h : A.Apart l) {x y : In A} (hx : (A.hashes x).2 ⊆ l) (hy : (A.hashes y).2 ⊆ l)
    {m : List (In A)} (hm : ¬ A.Reused m) (mx : x ∈ m) (my : y ∈ m) (hl : x.label = y.label) (e : A.code x = A.code y) : x = y := by
  have label (x : In A) : (A.hashes x).1.label = x.label := by cases x <;> rfl
  have parted := hA.2.2.1 _ _ _ _ ((label x).trans (hl.trans (label y).symm)) e
  have rid {r r' : Sid} (hr : A.inputs r [] ⊆ l) (hr' : A.inputs r' [] ⊆ l) (e : A.of (A.sid r) = A.of (A.sid r')) : r = r' :=
    congrArg Prod.fst (digest_inj (d := (r, [])) (d' := (r', [])) hA h hr hr' e)
  replace e : (A.hashes x).1 = (A.hashes y).1 := parted.2 (by
    have m := parted.1
    cases x <;> cases y <;> try cases hl
    iterate 4 exact context_inj h hx hy m
    · exact congrArg (fun d : Chain G It => Sum.inr (A.bytes d.1.1)) (digest_inj hA h hx hy m)
    iterate 3 exact congrArg (fun r : Sid => Sum.inr (A.bytes r.1)) (rid hx hy m)
    exact congrArg (fun d : Chain G It => Sum.inr (A.bytes d.1.1)) (digest_inj hA h hx hy m))
  clear hl parted
  cases x <;> cases y <;> try cases e
  · have := pair_inj h hx hy e
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, e3, rfl⟩ := this
    rw [(hA.2.2.2.1.sumMap (bytes_inj hA)) e3]
  · exact (hm ⟨_, _, _, _, _, mx, my, (pair_inj h hx hy e).symm⟩).elim
  · exact (hm ⟨_, _, _, _, _, my, mx, (pair_inj h hy hx e.symm).symm⟩).elim
  · rw [hA.2.2.2.2 (pair_inj h hx hy e)]
  · next a b =>
    obtain ⟨n, i, j, d, x⟩ := a
    obtain ⟨n', i', j', d', x'⟩ := b
    injection e with e
    injection e with e1 e2 e3 e4 e5
    cases e1; cases e2; cases e3; cases e5; cases digest_inj hA h hx hy e4; rfl
  · injection e with e1 e2 e3; rw [rid hx hy e1, e2, e3]
  · injection e with e1; rw [rid hx hy e1]
  · injection e with e1; rw [rid hx hy e1]
  · injection e with e1 e2; rw [e1, digest_inj hA h hx hy e2]
end MoulinUnaided.Whole.DigestLayer
