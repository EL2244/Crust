import Proof.Top.Exec
/-! # Signatures without the bytes that only assembly routines touch -/
namespace PQ
open Top NistP.Edge

/-- The bytes after a string, which a routine may read and on which nothing depends. -/
def Param.slack : Param → Option Nat
  | .buffer s 1 [(0, n), (n', s')] [] [] false => bif Nat.beq n n' && Nat.beq s s' && Nat.ble s (n + 64) then some n else none
  | _ => none

def Param.tight (a : Param) : Param :=
  match a.slack, a with
  | some n, _ => .buffer n 1 [(0, n), (n, n)] [] [] false
  | _, .buffer s 4 i o _ pub => bif Nat.beq s 1088 then .buffer 1024 4 i o [(1024, 1024)] pub else a
  | _, .buffer s 64 [] [(0, 1024)] _ pub => bif Nat.beq s 1600 then .buffer 1024 64 [] [(0, 1024)] [] pub else a
  | _, _ => a

def Sig.tight (g : Sig) : Sig := { g with params := g.params.map Param.tight }

/-- For each input, its size if it is dropped. -/
def Sig.dropped (g : Sig) : List (Option Nat) :=
  g.params.flatMap fun a => match a.slack, a with
    | some n, .buffer s .. => [none, some (s - n)]
    | _, .word _ => [none]
    | _, .const _ => []
    | _, .buffer _ _ l .. => l.map fun _ => none
    | _, .pointers _ _ l _ _ n _ => (l.map fun _ => none) ++ List.replicate n none

def pad : List (Option Nat) → List Bytes → List Bytes
  | none :: r, b :: t => b :: pad r t
  | some k :: r, _ :: t => List.replicate k 0 :: pad r t
  | _, t => t

def Meaning.tight (μ : Meaning) : Meaning where
  sig := μ.sig.tight
  pre i := μ.pre (pad μ.sig.dropped i)
  post i := μ.post (pad μ.sig.dropped i)
  shows i := μ.shows (pad μ.sig.dropped i)

/-- Dropped inputs are secret strings in memory, and the others keep their sizes. -/
def fitting : List (Option Nat) → List Nat → List Nat → List Bool → List Bool → Bool
  | [], [], [], [], [] => true
  | none :: r, n :: s, k :: t, _ :: w, _ :: p => Nat.beq n k && fitting r s t w p
  | some j :: r, _ :: s, k :: t, false :: w, false :: p => Nat.beq j k && fitting r s t w p
  | _, _, _, _, _ => false

def Sig.sane (g : Sig) : Bool :=
  fitting g.dropped g.tight.inSizes g.inSizes g.inWord g.inPublic &&
    g.tight.inWord == g.inWord && g.tight.inPublic == g.inPublic && g.tight.outSizes == g.outSizes

theorem pad_sizes : ∀ {d s t w p} {i : List Bytes}, fitting d s t w p = true → i.map (·.length) = s → (pad d i).map (·.length) = t
  | [], [], [], [], [], _, _, e => by simpa [pad] using e
  | none :: _, _ :: _, _ :: _, _ :: _, _ :: _, b :: _, h, e => by
    simp only [fitting, Bool.and_eq_true, Nat.beq_eq, List.map_cons, List.cons.injEq] at h e
    rw [pad, List.map_cons, pad_sizes h.2 e.2, e.1, h.1]
  | some _ :: _, _ :: _, _ :: _, false :: _, false :: _, b :: _, h, e => by
    simp only [fitting, Bool.and_eq_true, Nat.beq_eq, List.map_cons, List.cons.injEq] at h e
    rw [pad, List.map_cons, pad_sizes h.2 e.2, List.length_replicate, h.1]

theorem pad_public : ∀ {d s t w p} (i : List Bytes), fitting d s t w p = true →
    (((pad d i).zip p).filter (·.2)).map (·.1) = ((i.zip p).filter (·.2)).map (·.1)
  | d, _, _, _, _, [], _ => by cases d with | nil => rfl | cons a => cases a <;> rfl
  | [], [], [], [], [], _, _ => rfl
  | none :: _, _ :: _, _ :: _, _ :: _, q :: _, b :: i, h => by
    simp only [fitting, Bool.and_eq_true] at h
    cases q <;> simp only [pad, List.zip_cons_cons, List.filter_cons, ite_true, Bool.false_eq_true, ite_false, List.map_cons, pad_public i h.2]
  | some _ :: _, _ :: _, _ :: _, false :: _, false :: _, b :: i, h => by
    simp only [fitting, Bool.and_eq_true] at h
    simp only [pad, List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ite_false, pad_public i h.2]

theorem pad_get : ∀ {d : List (Option Nat)} {i : List Bytes} {a}, d[a]? = some none → (pad d i).getD a [] = i.getD a []
  | none :: _, [], _, _ | some _ :: _, [], _, _ => rfl
  | none :: _, _ :: _, 0, _ => rfl
  | none :: _, _ :: _, _ + 1, h | some _ :: _, _ :: _, _ + 1, h => by simpa [pad] using pad_get (List.getElem?_cons_succ ▸ h)

theorem pad_length : ∀ (d : List (Option Nat)) (i : List Bytes), (pad d i).length = i.length
  | [], _ => rfl
  | a :: _, [] => by cases a <;> rfl
  | none :: d, _ :: i | some _ :: d, _ :: i => by simp [pad, pad_length d i]

theorem pad_none : ∀ {d : List (Option Nat)} (i : List Bytes), d.all (·.isNone) = true → pad d i = i
  | [], _, _ => rfl
  | none :: _, [], _ => rfl
  | none :: _, _ :: i, h => by rw [pad, pad_none i (by simpa using h)]

theorem tight_seen {μ : Meaning} (h : μ.sig.sane = true) (i) : μ.tight.seen i = μ.seen (pad μ.sig.dropped i) := by
  simp only [Sig.sane, Bool.and_eq_true, beq_iff_eq] at h
  rw [Meaning.seen, Meaning.seen, pad_public i h.1.1.1, ← h.1.2]; rfl

namespace Top

def padIn : List (Option Nat) → List In → List In
  | none :: r, x :: t => x :: padIn r t
  | some k :: r, .part _ ix _ :: t => .part [.junk k] ix k :: padIn r t
  | some k :: r, _ :: t => .part [.junk k] none k :: padIn r t
  | _, t => t

/-- The tree in which the calls also take the dropped inputs, with any contents. -/
def Tree.loosen (d : List Nat → List (Option Nat)) : Tree → Tree
  | .call tag ins r => .call tag (padIn (d tag) ins) (r.loosen d)
  | .bin o t a b r => .bin o t a b (r.loosen d)
  | .cast s t a r => .cast s t a (r.loosen d)
  | .test c a b => .test c (a.loosen d) (b.loosen d)
  | .upTo x n r => .upTo x n (r.loosen d)
  | .sub a b => .sub (a.loosen d) (b.loosen d)
  | .most c a b => .most c (a.loosen d) (b.loosen d)
  | .loop c i r => .loop c i (r.loosen d)
  | t => t

theorem ins_cons {σ x l b i} : Ins σ (x :: l) (b :: i) ↔ x.Is σ b ∧ Ins σ l i :=
  ⟨fun h => ⟨h.2 0 (by simp), by simpa using h.1, fun k c => h.2 (k + 1) (by simpa using c)⟩,
    fun h => ⟨by simp [h.2.1], fun | 0, _ => h.1 | k + 1, c => h.2.2 k (by simpa using c)⟩⟩

theorem junk_is {σ k ix} : (In.part [.junk k] ix k).Is σ (List.replicate k 0) :=
  ⟨by simp, fun _ _ _ e => by simp only [Str.byte, Piece.byte] at e; split at e <;> cases e⟩

theorem pad_ins {σ} : ∀ (d) {l i}, Ins σ l i → Ins σ (padIn d l) (pad d i)
  | [], _, _, h => h
  | a :: _, [], [], h => by cases a <;> exact h
  | none :: d, _ :: _, _ :: _, h => ins_cons.2 ⟨(ins_cons.1 h).1, pad_ins d (ins_cons.1 h).2⟩
  | some _ :: d, .part .. :: _, _ :: _, h | some _ :: d, .whole _ :: _, _ :: _, h => ins_cons.2 ⟨junk_is, pad_ins d (ins_cons.1 h).2⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simpa using h.1

theorem pad_view {σ} : ∀ {d s t w p} (l : List In), fitting d s t w p = true → ((padIn d l).zip w).map (In.view σ) = (l.zip w).map (In.view σ)
  | d, _, _, _, _, [], _ => by cases d with | nil => rfl | cons a => cases a <;> rfl
  | [], [], [], [], [], _, _ => rfl
  | none :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: l, h => by
    simp only [fitting, Bool.and_eq_true] at h
    simp only [padIn, List.zip_cons_cons, List.map_cons, pad_view l h.2]
  | some _ :: _, _ :: _, _ :: _, false :: _, false :: _, x :: l, h => by
    simp only [fitting, Bool.and_eq_true] at h
    cases x <;> simp only [padIn, List.zip_cons_cons, List.map_cons, pad_view l h.2] <;> rfl

/-- The contracts of the calls: those with the tags `own` lose their slack. -/
def tightened (M : List Nat → Meaning) (own : List Nat → Bool) (tag : List Nat) : Meaning :=
  bif own tag && (M tag).sig.sane then (M tag).tight else M tag
def droppedBy (sig : List Nat → Sig) (own : List Nat → Bool) (tag : List Nat) : List (Option Nat) :=
  bif own tag && (sig tag).sane then (sig tag).dropped else []
def tightBy (sig : List Nat → Sig) (own : List Nat → Bool) (tag : List Nat) : Sig :=
  bif own tag && (sig tag).sane then (sig tag).tight else sig tag

theorem tightened_sig (M own tag) : (tightened M own tag).sig = tightBy (fun t => (M t).sig) own tag := by
  unfold tightened tightBy; cases own tag && (M tag).sig.sane <;> rfl

theorem calm_tight {M own ω T} : ∀ {σ p Φ}, Calm M ω (T.loosen (droppedBy (fun t => (M t).sig) own)) σ p Φ → Calm (tightened M own) ω T σ p Φ := by
  induction T with
  | leaf | stuck => exact id
  | call t l _ ih =>
    intro σ p Φ k i hi
    simp only [Tree.loosen, Calm, droppedBy, tightened] at k ⊢
    cases c : own t && (M t).sig.sane <;> simp only [c, Bool.cond_true, Bool.cond_false] at k ⊢
    · exact ⟨(k i hi).1, (k i hi).2.1, fun o x y => ih ((k i hi).2.2 o x y)⟩
    · have s := (Bool.and_eq_true _ _ ▸ c : _ ∧ _).2
      obtain ⟨a, b, d⟩ := k _ (pad_ins _ hi)
      rw [tight_seen s]
      simp only [Sig.sane, Bool.and_eq_true, beq_iff_eq] at s
      rw [pad_view l s.1.1.1, ← s.1.1.2] at b
      exact ⟨a, b, fun o x y => ih (d o x (s.2 ▸ y))⟩
  | bin _ _ _ _ _ ih => exact fun k r x y => ⟨(k r x y).1, ih (k r x y).2⟩
  | cast _ _ _ _ ih => exact fun k => ih k
  | test _ _ _ i1 i2 =>
    intro _ _ _ k; simp only [Tree.loosen, Calm] at k ⊢
    refine ⟨k.1, ?_⟩
    have k := k.2
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at k
    · exact i2 k
    · exact i1 k
  | upTo _ _ _ ih => exact fun k => ⟨k.1, ih k.2⟩
  | sub _ _ i1 i2 => exact fun k => (i1 k).mono fun _ _ _ x => i2 x
  | most _ _ _ i1 i2 =>
    intro _ _ _ k
    refine (i1 k).mono fun c _ _ x => ?_
    split <;> rename_i e <;> simp only [e, ite_true, ite_false] at x
    · exact i2 x
    · exact x
  | loop _ _ _ i1 => exact fun ⟨I, n, h0, k⟩ => ⟨I, n, h0, fun φ j p hj => i1 (k φ j p hj)⟩

end Top
end PQ
