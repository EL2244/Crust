import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
/-! The joint induction (one spend a note, one birth a commitment) and supply, on an abstract ledger. -/
namespace LedgerRules.Safe
/-- τ executed bundles, α spends, β made notes; b = birth epoch, us = native one-time words -/
structure Sig (τ α β W : Type) where
  sps : τ → List α
  mks : τ → List β
  us : τ → List W
  scm : α → W
  (sb sv : α → Nat)
  mcm : β → W
  (mb mv : β → Nat)

variable {τ α β W : Type} (g : Sig τ α β W)
def Sig.S (L : List τ) : List α := L.flatMap g.sps
def Sig.M (L : List τ) : List β := L.flatMap g.mks
def Sig.roots (y : τ) : List W := (g.sps y).map g.scm ++ g.us y
/-- every spend opens a note made by an older bundle (lists are newest first) -/
def Sig.Born : List τ → Prop
  | [] => True
  | y :: L => (∀ p ∈ g.sps y, ∃ n ∈ g.M L, g.mcm n = g.scm p ∧ g.mb n = g.sb p ∧ g.mv n = g.sv p) ∧ Born L

/-- made notes with one label f come from bundles with a common root -/
def Sig.Share (f : β → W) (L : List τ) : Prop :=
  ∀ y ∈ L, ∀ z ∈ L, ∀ n ∈ g.mks y, ∀ n' ∈ g.mks z, f n = f n' → ∃ r ∈ g.roots y, r ∈ g.roots z

structure Sig.Laws (L : List τ) : Prop where
  born : g.Born L
  once : (g.S L).Pairwise fun p q => g.scm p = g.scm q → g.sb p ≠ g.sb q
  share : g.Share g.mcm L
  uu : L.Pairwise fun y z => ∀ u ∈ g.us y, u ∉ g.us z
  ua : ∀ y ∈ L, ∀ u ∈ g.us y, ∀ p ∈ g.S L, u ≠ g.scm p
  loc : ∀ y ∈ L, ((g.mks y).map g.mcm).Nodup

variable {g} {L : List τ} {y : τ}
@[simp] theorem Sig.S_cons : g.S (y :: L) = g.sps y ++ g.S L := rfl
@[simp] theorem Sig.M_cons : g.M (y :: L) = g.mks y ++ g.M L := rfl
theorem Sig.mem_S {p} : p ∈ g.S L ↔ ∃ y ∈ L, p ∈ g.sps y := List.mem_flatMap
theorem Sig.mem_M {p} : p ∈ g.M L ↔ ∃ y ∈ L, p ∈ g.mks y := List.mem_flatMap
theorem Sig.Share.tail {f} (h : g.Share f (y :: L)) : g.Share f L := fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)
theorem Sig.Laws.tail (h : g.Laws (y :: L)) : g.Laws L where
  born := h.born.2
  once := (List.pairwise_append.1 h.once).2.1
  share := h.share.tail
  uu := h.uu.tail
  ua z hz u a p b := h.ua z (.tail _ hz) u a p (by simp [b])
  loc z hz := h.loc z (.tail _ hz)

theorem Sig.Born.all (h : g.Born L) : ∀ p ∈ g.S L, ∃ n ∈ g.M L.tail, g.mcm n = g.scm p ∧ g.mb n = g.sb p ∧ g.mv n = g.sv p := by
  induction L with
  | nil => simp [Sig.S]
  | cons y L ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.1 p hp
    · obtain ⟨n, hn, e⟩ := ih h.2 p hp
      refine ⟨n, ?_, e⟩
      cases L with
      | nil => exact hn
      | cons z L => exact List.mem_append_right _ hn
theorem Sig.M_tail {n} (h : n ∈ g.M L.tail) : n ∈ g.M L := by
  cases L with
  | nil => exact h
  | cons z L => exact List.mem_append_right _ h

/-- roots of two bundles differ once their spends differ -/
theorem Sig.Laws.root_ne (h : g.Laws (y :: L)) (s : ((g.S (y :: L)).map g.scm).Nodup) {z} (hz : z ∈ L) {r}
    (a : r ∈ g.roots y) : r ∉ g.roots z := by
  intro b
  have sy : ∀ p ∈ g.sps y, p ∈ g.S (y :: L) := fun p h => by simp [h]
  have sz : ∀ p ∈ g.sps z, p ∈ g.S L := fun p h => Sig.mem_S.2 ⟨z, hz, h⟩
  rcases List.mem_append.1 a with a | a <;> rcases List.mem_append.1 b with b | b
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 a
    obtain ⟨q, hq, e⟩ := List.mem_map.1 b
    rw [Sig.S_cons, List.map_append] at s
    exact (List.nodup_append.1 s).2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem (sz q hq)) e.symm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 a
    exact h.ua z (.tail _ hz) _ b p (sy p hp) rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 b
    exact h.ua y (.head _) _ a q (by simp [sz q hq]) rfl
  · exact (List.pairwise_cons.1 h.uu).1 z hz r a b

/-- One spend a commitment, one birth a commitment, disjoint roots. -/
theorem Sig.Laws.unique (h : g.Laws L) :
    ((g.S L).map g.scm).Nodup ∧ ((g.M L).map g.mcm).Nodup ∧ L.Pairwise fun y z => ∀ r ∈ g.roots y, r ∉ g.roots z := by
  induction L with
  | nil => simp [Sig.S, Sig.M]
  | cons y L ih =>
    obtain ⟨_, m, rr⟩ := ih h.tail
    have s : ((g.S (y :: L)).map g.scm).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine h.once.imp_of_mem fun {p q} hp hq o e => o e ?_
      obtain ⟨n, hn, c, b, _⟩ := h.born.all p hp
      obtain ⟨n', hn', c', b', _⟩ := h.born.all q hq
      have := List.inj_on_of_nodup_map m hn hn' (by rw [c, c', e])
      rw [← b, ← b', this]
    refine ⟨s, ?_, List.pairwise_cons.2 ⟨fun z hz r a => h.root_ne s hz a, rr⟩⟩
    rw [Sig.M_cons, List.map_append]
    refine List.nodup_append.2 ⟨h.loc y (.head _), m, fun c a c' b e => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 a
    obtain ⟨n', hn', rfl⟩ := List.mem_map.1 b
    obtain ⟨z, hz, hz'⟩ := Sig.mem_M.1 hn'
    obtain ⟨r, a, b⟩ := h.share y (.head _) z (.tail _ hz) n hn n' hz' e
    exact h.root_ne s hz a b

/-- any label of made notes that fixes a root and does not repeat inside a bundle never repeats (psi, pad, A) -/
theorem Sig.Laws.label (h : g.Laws L) (f : β → W) (fr : g.Share f L)
    (loc : ∀ y ∈ L, ((g.mks y).map f).Nodup) : ((g.M L).map f).Nodup := by
  induction L with
  | nil => simp [Sig.M]
  | cons y L ih =>
    rw [Sig.M_cons, List.map_append]
    refine List.nodup_append.2 ⟨loc y (.head _), ih h.tail fr.tail
      fun z hz => loc z (.tail _ hz), fun c a c' b e => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 a
    obtain ⟨n', hn', rfl⟩ := List.mem_map.1 b
    obtain ⟨z, hz, hz'⟩ := Sig.mem_M.1 hn'
    obtain ⟨r, a, b⟩ := fr y (.head _) z (.tail _ hz) n hn n' hz' e
    exact h.root_ne h.unique.1 hz a b

/-- The window and the history together: two spends under one key have different birth epochs. -/
theorem once_of_window {nf : W → Nat → W} {mk : W} {b x x' : Nat} (hb : b ≤ x) (hb' : b ≤ x')
    (win : ∀ w, w = x ∨ w = x + 1 → w = x' ∨ w = x' + 1 → nf mk w ≠ nf mk w)
    (h1 : b ≤ x' → x' + 2 ≤ x → False) (h2 : b ≤ x → x + 2 ≤ x' → False) : False := by
  have h1 : ¬ x' + 2 ≤ x := h1 hb'
  have h2 : ¬ x + 2 ≤ x' := h2 hb
  by_cases c : x ≤ x'
  · exact win x' (by omega) (.inl rfl) rfl
  · exact win x (.inl rfl) (by omega) rfl

theorem sum_split [DecidableEq W] (M : List β) (S : List α) (m : (M.map g.mcm).Nodup) (s : (S.map g.scm).Nodup)
    (b : ∀ p ∈ S, ∃ n ∈ M, g.mcm n = g.scm p ∧ g.mv n = g.sv p) :
    (M.map g.mv).sum = (S.map g.sv).sum + ((M.filter fun n => g.mcm n ∉ S.map g.scm).map g.mv).sum := by
  have p1 : ((M.filter fun n => g.mcm n ∈ S.map g.scm).map fun n => (g.mcm n, g.mv n)).Perm
      (S.map fun p => (g.scm p, g.sv p)) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun c => ?_
    · refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_map]; exact m.sublist (List.filter_sublist.map _)
    · refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_map]; exact s
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨n, ⟨hn, p, hp, e⟩, rfl⟩
        obtain ⟨n', hn', c, v⟩ := b p hp
        cases List.inj_on_of_nodup_map m hn hn' (by rw [c, e])
        exact ⟨p, hp, by rw [c, v]⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨n, hn, c, v⟩ := b p hp
        exact ⟨n, ⟨hn, p, hp, c.symm⟩, by rw [c, v]⟩
  have p2 := (p1.map Prod.snd).sum_nat
  have p3 := ((List.filter_append_perm (fun n => decide (g.mcm n ∈ S.map g.scm)) M).map g.mv).sum_nat
  simp only [List.map_map, List.map_append, List.sum_append, Function.comp_def] at p2 p3
  rw [← p3, p2]; simp only [decide_not]

/-- Supply: value made = value spent + value of the unspent notes. -/
theorem Sig.Laws.supply [DecidableEq W] (h : g.Laws L) : ((g.M L).map g.mv).sum =
    ((g.S L).map g.sv).sum + (((g.M L).filter fun n => g.mcm n ∉ (g.S L).map g.scm).map g.mv).sum :=
  sum_split _ _ h.unique.2.1 h.unique.1 fun p hp =>
    let ⟨n, hn, c, _, v⟩ := h.born.all p hp; ⟨n, Sig.M_tail hn, c, v⟩
end LedgerRules.Safe
