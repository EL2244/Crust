import Aggregate.Outer.Statement.Transcript
open Aggregate.Iop.Compile

namespace Aggregate.Reader
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Compressed (DB)

abbrev Log : Type := DB (Cell Srt) Val

noncomputable def Calls.log {O : Type} (g : Cell Srt → Val) : Calls O → Log → Log
  | .ret _, D => D
  | .call c n, D => (n (g c)).log g (D.put c (g c))

def Calls.Ends {O : Type} (D : Log) : Calls O → O → Prop
  | .ret o', o => o' = o
  | .call c n, o => ∃ u, D c = some u ∧ (n u).Ends D o

theorem Calls.ends_bind {O O' : Type} {D : Log} {k : O → Calls O'} {o : O'} :
    ∀ {p : Calls O}, (p.bind k).Ends D o ↔ ∃ x, p.Ends D x ∧ (k x).Ends D o
  | .ret x => ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | .call c n => by
    constructor
    · rintro ⟨u, h1, h2⟩
      obtain ⟨x, h3, h4⟩ := Calls.ends_bind.1 h2
      exact ⟨x, ⟨u, h1, h3⟩, h4⟩
    · rintro ⟨x, ⟨u, h1, h3⟩, h4⟩
      exact ⟨u, h1, Calls.ends_bind.2 ⟨x, h3, h4⟩⟩

theorem Calls.log_keeps {O : Type} (g : Cell Srt → Val) (c : Cell Srt) :
    ∀ (p : Calls O) (D : Log), D c = some (g c) → p.log g D c = some (g c)
  | .ret _, _, h => h
  | .call c' n, D, h => Calls.log_keeps g c (n (g c')) _ (by
      unfold DB.put
      by_cases e : c = c'
      · subst e; simp
      · rw [Function.update_of_ne e, h])

theorem Calls.ends_log {O : Type} (g : Cell Srt → Val) :
    ∀ (p : Calls O) (D : Log), p.Ends (p.log g D) (p.on g)
  | .ret _, _ => rfl
  | .call c n, D => ⟨g c, Calls.log_keeps g c (n (g c)) _ (by simp [DB.put]), Calls.ends_log g (n (g c)) _⟩

def Yields {A : Type} (D : Log) (a : Act A) (t : Tx) (x : A) (t' : Tx) : Prop := (a t).Ends D (some (x, t'))

variable {A B : Type} {D : Log} {t t' : Tx}

theorem yields_bind {a : Act A} {k : A → Act B} {y : B} :
    Yields D (a >>= k) t y t' ↔ ∃ x s, Yields D a t x s ∧ Yields D (k x) s y t' := by
  refine Calls.ends_bind.trans ⟨?_, fun ⟨x, s, h1, h2⟩ => ⟨some (x, s), h1, h2⟩⟩
  rintro ⟨_ | ⟨x, s⟩, h1, h2⟩
  · cases h2
  · exact ⟨x, s, h1, h2⟩

theorem yields_pure {x y : A} : Yields D (pure x) t y t' ↔ y = x ∧ t' = t :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩

theorem yields_refuse {x : A} : ¬ Yields D refuse t x t' := fun h => by cases h

theorem yields_need {p : Prop} {u : Unit} : Yields D (need p) t u t' ↔ p ∧ t' = t := by
  unfold need
  split
  · simp [yields_pure, *]
  · simp [yields_refuse, *]

theorem yields_hint {n : ℕ} {w : List Word} : Yields D (hint n) t w t' ↔
    n ≤ t.rest.length ∧ w = t.rest.take n ∧ t' = { t with rest := t.rest.drop n } := by
  show (if _ then _ else _) = _ ↔ _
  split
  · simp [eq_comm, *]
  · simp [*]

theorem yields_absorb {w : List Word} {u : Unit} :
    Yields D (absorb w) t u t' ↔ t' = { t with link.msg := t.link.msg ++ w } := by
  show some _ = some _ ↔ _
  simp [eq_comm]

theorem yields_recv {M : Type} {d : Decode M} {m : M} (h : Yields D (recv d) t m t') :
    ∃ w : List Word, w.length = d.w ∧ m = d.run (fun i => w.getD i 0) ∧
      t'.link = { t.link with msg := t.link.msg ++ w } ∧ t'.rows = t.rows ∧ t'.nodes = t.nodes := by
  obtain ⟨w, s, h1, h⟩ := yields_bind.1 h
  obtain ⟨_, s', h2, h⟩ := yields_bind.1 h
  obtain ⟨h0, rfl, rfl⟩ := yields_hint.1 h1
  obtain rfl := yields_absorb.1 h2
  obtain ⟨rfl, rfl⟩ := yields_pure.1 h
  exact ⟨_, by simp [h0], rfl, rfl, rfl, rfl⟩

theorem yields_draws {C : Type} {gv : ℕ} {d : Decode C} {c : C} (h : Yields D (draws gv d) t c t') :
    ∃ (w : List Word) (u : Val) (hd : d.w ≤ 102), (gv = 0 → w = []) ∧
      D ({ t.link with msg := t.link.msg ++ w } : Link).next.last = some u ∧
      c = d.pad 102 hd (fun j => u (Fin.natAdd 8 j)) ∧
      t'.link = ({ t.link with msg := t.link.msg ++ w } : Link).closed u (8 + d.w) ∧
      t'.rows = t.rows ∧ t'.nodes = t.nodes := by
  obtain ⟨_, s, h1, h⟩ := yields_bind.1 h
  unfold Yields nonce at h1
  dsimp only at h1
  split at h1
  · cases h1
  obtain rfl := yields_absorb.1 h1
  unfold Yields at h
  by_cases hd : d.w ≤ 102
  · simp only [dif_pos hd] at h
    obtain ⟨u, h2, h3⟩ := h
    cases h3
    exact ⟨_, u, hd, fun e => if_pos e, h2, rfl, rfl, rfl, rfl⟩
  · simp only [dif_neg hd] at h
    cases h

theorem yields_mapM_nil {f : A → Act B} {y : List B} : Yields D (([] : List A).mapM f) t y t' ↔ y = [] ∧ t' = t := by
  rw [List.mapM_nil, yields_pure]

theorem mapM_loop (f : A → Act B) {y : List B} : ∀ (l : List A) (acc : List B) (t : Tx),
    Yields D (List.mapM.loop f l acc) t y t' ↔ ∃ z, Yields D (List.mapM.loop f l []) t z t' ∧ y = acc.reverse ++ z
  | [], acc, t => by simp [List.mapM.loop, yields_pure, and_comm]
  | a :: l, acc, t => by
    simp only [List.mapM.loop, yields_bind, mapM_loop f l (_ :: _)]
    constructor
    · rintro ⟨x, s, h1, z, h2, rfl⟩
      exact ⟨_, ⟨x, s, h1, z, h2, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, s, h1, z, h2, rfl⟩, rfl⟩
      exact ⟨x, s, h1, z, h2, by simp⟩

theorem yields_mapM_cons {f : A → Act B} {a : A} {l : List A} {y : List B} : Yields D ((a :: l).mapM f) t y t' ↔
    ∃ b s z, Yields D (f a) t b s ∧ Yields D (l.mapM f) s z t' ∧ y = b :: z := by
  simp only [List.mapM, List.mapM.loop, yields_bind, mapM_loop f l (_ :: _)]
  constructor
  · rintro ⟨x, s, h1, z, h2, rfl⟩
    exact ⟨x, s, z, h1, h2, by simp⟩
  · rintro ⟨x, s, z, h1, h2, rfl⟩
    exact ⟨x, s, h1, z, h2, by simp⟩

def Placed (nodes : Pos → Option (Dig × Dig)) (tree : Compile.Tree) (depth : ℕ) (root : Dig) (h : ℕ) (j : Index) (d : Dig) :
    Prop :=
  (h = depth ∧ j = 0 ∧ d = root) ∨ ∃ p a b, nodes p = some (a, b) ∧ p.tree = tree ∧ p.height.val = h + 1 ∧
    p.index.val = j.val / 2 ∧ d = if j.val % 2 = 0 then a else b

def Planted (D : Log) (t : Tx) (tree : Compile.Tree) (depth len : ℕ) (root : Dig) : Prop :=
  (∀ j r, t.rows tree j = some r → r.1.length = len ∧
    ∃ u, D (.leaf tree j r) = some u ∧ Placed t.nodes tree depth root 0 j (dig u)) ∧
  ∀ p a b, p.tree = tree → t.nodes p = some (a, b) → p.height ≠ 0 ∧
    ∃ u, D (.node p a b) = some u ∧ Placed t.nodes tree depth root p.height.val p.index (dig u)

def Bare (t : Tx) (tree : Compile.Tree) : Prop := (∀ j, t.rows tree j = none) ∧ ∀ p : Pos, p.tree = tree → t.nodes p = none

def Same (t t' : Tx) (tree : Compile.Tree) : Prop :=
  t'.rows tree = t.rows tree ∧ ∀ p : Pos, p.tree = tree → t'.nodes p = t.nodes p

theorem Planted.same {tree : Compile.Tree} {depth len : ℕ} {root : Dig} (h : Planted D t tree depth len root)
    (e : Same t t' tree) : Planted D t' tree depth len root := by
  have hp : ∀ k j d, Placed t.nodes tree depth root k j d → Placed t'.nodes tree depth root k j d :=
    fun k j d => Or.imp_right fun ⟨p, a, b, h1, h2, h3⟩ => ⟨p, a, b, (e.2 p h2).trans h1, h2, h3⟩
  refine ⟨fun j r hr => ?_, fun p a b h1 h2 => ?_⟩
  · obtain ⟨h1, u, h2, h3⟩ := h.1 j r (by rw [← e.1]; exact hr)
    exact ⟨h1, u, h2, hp _ _ _ h3⟩
  · obtain ⟨h3, u, h4, h5⟩ := h.2 p a b h1 ((e.2 p h1).symm.trans h2)
    exact ⟨h3, u, h4, hp _ _ _ h5⟩

end Aggregate.Reader
