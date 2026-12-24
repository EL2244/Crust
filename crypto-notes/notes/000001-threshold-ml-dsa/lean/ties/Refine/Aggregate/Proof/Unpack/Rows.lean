import Aggregate.Kernel.Proof.BytesStep
import Refine.Aggregate.Proof.Unpack.Reads
/-! # The templates of a packed list -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a

variable (T : Tabs) (A : Aux)

def litI (x : Int) (κ : Int → Bool) : Bool :=
  match x with
  | .ofNat n => lit n fun n => κ (.ofNat n)
  | .negSucc n => lit n fun n => κ (.negSucc n)

theorem litI_eq (x κ) : litI x κ = κ x := by cases x <;> rfl

abbrev Keys := List (List Nat)

def keepL : Keys → Nat → List Nat → Keys → Keys
  | [], _, _, acc => acc
  | x :: xs, i, [], acc => keepL xs (i + 1) [] (x :: acc)
  | x :: xs, i, d :: ds, acc => lit (i + 1) fun j => cond (Nat.beq d i) (keepL xs j ds acc) (keepL xs j (d :: ds) (x :: acc))

def placeRowL (base : Nat) (rest : Ents) : Ents → Ents
  | [] => rest
  | e :: es => lit (base + e.1) fun q => (q, e.2) :: placeRowL base rest es

def placeL : Keys → Ents
  | [] => []
  | r :: rs => lit (r.getD 1 0) fun p => lit (4096 * (r.getD 0 0 % 4) + 64 * (r.getD 0 0 / 4) + r.getD 2 0) fun base =>
      placeRowL base (placeL rs) (cond (Nat.blt p T.nP) (T.pat p) [])

noncomputable section

def progK (pat step : Nat) (sstep : Int) (j : Nat) (w : Keys × Nat × Int) (κ : Keys × Nat × Int → Bool) : Bool :=
  lit (if 0 < j then w.2.1 + step else w.2.1) fun k => litI (if 0 < j then w.2.2 + sstep else w.2.2) fun s =>
    lit s.toNat fun t => κ ([k, pat, t] :: w.1, k, s)

def rowK (rev : Keys) (key : Option Nat) (i : Nat) (κ : Keys → Nat → Nat → Nat → Bool) : Bool :=
  rdK T 11 i fun op i => lit (op / 2) fun h => cond (Nat.beq (op % 2) 0)
    (rdK T 12 i fun pat i => rdK T 13 i fun shift j => lit (following key h) fun k => κ ([k, pat, shift] :: rev) 1 k j)
    (rdK T 11 i fun ch i => rdK T 12 i fun pat i => rdK T 13 i fun shift i => rdK T 14 i fun step i => zK T 15 i fun sstep j =>
      loopK (progK pat step sstep) h 0 (rev, following key ch, .ofNat shift) fun w => κ w.1 h w.2.1 j)

def rowsToK (n : Nat) (κ : Keys → Nat → Bool) (f : Nat) : Keys → Nat → Option Nat → Nat → Bool :=
  @Nat.rec (fun _ => Keys → Nat → Option Nat → Nat → Bool) (fun rev _ _ i => κ rev i) (fun _ ih rev sz key i =>
    bool_as Bool case_on Nat.blt sz n if_yes rowK T rev key i (fun rev d k j => lit (sz + d) fun sz => ih rev sz (some k) j) if_no κ rev i) f

def rowsK' (i : Nat) (κ : Keys → Nat → Bool) : Bool := rdK T 10 i fun n i => rowsToK T n κ n [] 0 none i

def riseK (ch _k : Nat) (w : List Nat × Option Nat × Nat) (κ : List Nat × Option Nat × Nat → Bool) : Bool :=
  rdK T ch w.2.2 fun x j => lit (following w.2.1 x) fun y => κ (y :: w.1, some y, j)

def risingK (c ch i : Nat) (κ : List Nat → Nat → Bool) : Bool :=
  rdK T c i fun n i => loopK (riseK T ch) n 0 ([], none, i) fun w => κ w.1 w.2.2

def templateK (k i : Nat) (κ : Nat → Bool) : Bool :=
  rdK T 9 i fun h i => cond (Nat.beq (h % 2) 0)
    (rowsK' T i fun rev j => Nat.beq (h / 2) (A.rb k) && (eqBy eqL rev.reverse (T.rows k) && κ j))
    (lit (k - h / 2) fun b => Nat.blt b k && risingK T 16 17 i fun drop i => rowsK' T i fun rev j => Nat.beq (A.rb b) (A.rb k) &&
      (eqBy eqL (isort leL (keepL (T.rows b) 0 drop.reverse rev).reverse) (T.rows k) && (chain leL (T.rows k) && κ j)))

def builtK (k : Nat) : Bool :=
  eqEnts (isort (fun a b => Nat.ble a.1 b.1) (placeL T (T.rows k))) ((A.ents k).map fun e => (e.1, A.val e.2)) &&
    chain (fun a b => Nat.blt a.1 b.1) (A.ents k)

end

theorem iter_list {α τ : Type} (g : α → τ → τ) (d : α) : ∀ (l pre : List α) (t : τ),
    iter (fun i t => g ((pre ++ l).toArray.getD i d) t) l.length pre.length t = l.foldl (fun t x => g x t) t
  | [], _, _ => rfl
  | x :: l, pre, t => by
    have := iter_list g d l (pre ++ [x]) (g x t)
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
    rw [List.length_cons, iter, show (pre ++ x :: l).toArray.getD pre.length d = x by simp, this]
    rfl

theorem iter_all {α τ : Type} (g : α → τ → τ) (d : α) (l : List α) (t : τ) :
    iter (fun i t => g (l.toArray.getD i d) t) l.toArray.size 0 t = l.foldl (fun t x => g x t) t := iter_list g d l [] t

theorem keep_run (base : Keys) (drop : List Nat) : ∀ (xs : Keys) (i d : Nat) (acc : Keys), xs = base.drop i →
    (iter (keepStep base.toArray drop.toArray) xs.length i (acc.reverse.toArray, d)).1 = (keepL xs i (drop.drop d) acc).reverse.toArray
  | [], _, _, _, _ => rfl
  | x :: xs, i, d, acc, h => by
    have hi : i < base.length := by by_contra c; rw [List.drop_of_length_le (by omega)] at h; cases h
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
    have get : base.toArray.getD i [] = x := by simp [hi, h.1]
    have push : acc.reverse.toArray.push x = (x :: acc).reverse.toArray := by simp
    rw [List.length_cons, iter, keepStep]
    by_cases c : d < drop.length
    · rw [List.drop_eq_getElem_cons c, keepL, lit_eq]
      by_cases e : drop[d] = i
      · rw [if_pos (by simp [c, e]), e, Nat.beq_refl, cond_true]
        exact keep_run base drop xs (i + 1) (d + 1) acc h.2
      · rw [if_neg (by simp [c, e]), beq_false e, cond_false, get, push, ← List.drop_eq_getElem_cons c]
        exact keep_run base drop xs (i + 1) d _ h.2
    · have nil : drop.drop d = [] := List.drop_of_length_le (by omega)
      rw [if_neg (by simp [c]), get, push, keep_run base drop xs (i + 1) d _ h.2, nil, keepL]

variable {T A} {s : Cd} (g : Good T.num s T.N)
include g

theorem row_sim {rev key i κ} (h : rowK T rev key i κ = true) : ∃ rev' d k j,
    readRow rev.reverse.toArray key (at' T.num s i) = (rev'.reverse.toArray, k, at' T.num s j) ∧ rev'.length = rev.length + d ∧
      κ rev' d k j = true := by
  obtain ⟨op, _, e, h⟩ := rd g h
  rw [lit_eq] at h
  by_cases c : op % 2 = 0
  · rw [c, Nat.beq_refl, cond_true] at h
    obtain ⟨pat, _, e₁, h⟩ := rd g h
    obtain ⟨shift, j, e₂, h⟩ := rd g h
    exact ⟨_, 1, _, j, by simp [readRow, e, e₁, e₂, c], rfl, h⟩
  · rw [beq_false c, cond_false] at h
    obtain ⟨ch, _, e₁, h⟩ := rd g h
    obtain ⟨pat, _, e₂, h⟩ := rd g h
    obtain ⟨shift, _, e₃, h⟩ := rd g h
    obtain ⟨step, _, e₄, h⟩ := rd g h
    obtain ⟨sstep, j, e₅, h⟩ := rz g h
    obtain ⟨w, ⟨r, l⟩, h⟩ := loop_sim (step := progStep pat step sstep)
      (Rel := fun j w t => t = (w.1.reverse.toArray, w.2.1, w.2.2) ∧ w.1.length = rev.length + j) (fun j w t κ ⟨r, l⟩ e => by
        rw [progK, lit_eq, litI_eq, lit_eq] at e
        exact ⟨_, ⟨by simp [r, progStep], by rw [List.length_cons, l]; rfl⟩, e⟩)
      (op / 2) 0 _ (rev.reverse.toArray, following key ch, (shift : Int)) _ ⟨rfl, rfl⟩ h
    exact ⟨w.1, op / 2, w.2.1, j, by simp only [readRow, e, e₁, e₂, e₃, e₄, e₅, if_neg c, r], by rw [l, Nat.zero_add], h⟩

theorem rowsTo_sim {n κ} : ∀ {f rev key i}, rowsToK T n κ f rev rev.length key i = true → ∃ rev' j,
    rowsTo n f rev.reverse.toArray key (at' T.num s i) = (rev'.reverse.toArray, at' T.num s j) ∧ κ rev' j = true
  | 0, rev, _, i, h => ⟨rev, i, rfl, h⟩
  | f + 1, rev, key, i, h => by
    have h : (bool_as Bool case_on Nat.blt rev.length n if_yes
      rowK T rev key i (fun rev' d k j => rowsToK T n κ f rev' (rev.length + d) (some k) j) if_no κ rev i) = true := h
    rw [rowsTo]
    by_cases c : rev.length < n
    · rw [blt_of c] at h
      obtain ⟨rev', d, k, j, e, l, h⟩ := row_sim g h
      rw [if_pos (by simpa using c), e]
      exact rowsTo_sim (l ▸ h)
    · rw [blt_false c] at h
      exact ⟨rev, i, if_neg (by simpa using c), h⟩

theorem rows_sim {i κ} (h : rowsK' T i κ = true) : ∃ rev j,
    readRows (at' T.num s i) = (List.toArray (List.reverse rev), at' T.num s j) ∧ κ rev j = true := by
  obtain ⟨n, _, e, h⟩ := rd g h
  obtain ⟨rev, j, r, h⟩ := rowsTo_sim g (rev := []) h
  exact ⟨rev, j, by simp only [readRows, e]; exact r, h⟩

theorem rising_sim {c ch i κ} (h : risingK T c ch i κ = true) : ∃ rev j,
    readRising c ch (at' T.num s i) = (List.toArray (List.reverse rev), at' T.num s j) ∧ κ rev j = true := by
  obtain ⟨n, i', e, h⟩ := rd g h
  obtain ⟨w, r, h⟩ := loop_sim (step := risingStep ch) (Rel := fun _ w t => t = (w.1.reverse.toArray, w.2.1, at' T.num s w.2.2))
    (fun _ w t κ r e => by
      obtain ⟨x, j, e', e⟩ := rd g e
      exact ⟨_, by simp [r, risingStep, e'], e⟩) n 0 _ (#[], none, at' T.num s i') _ rfl h
  exact ⟨w.1, w.2.2, by simp only [readRising, e, r], h⟩

omit g in
/-- The rows of template k as the decoder holds them. -/
noncomputable def rowsOf (T : Tabs) (A : Aux) (k : Nat) : Rows := (A.rb k, (T.rows k).toArray)

theorem template_follows : Follows (templateK T A) templateStep (Tabbed T s (rowsOf T A)) := by
  rintro k i _ κ rfl h
  obtain ⟨x, _, e, h⟩ := rd g h
  suffices ∃ j, readTemplate (tab (rowsOf T A) k) (at' T.num s i) = (rowsOf T A k, at' T.num s j) ∧ κ j = true by
    obtain ⟨j, r, h⟩ := this
    exact ⟨j, by simp only [Tabbed, templateStep, r, tab_push], h⟩
  by_cases c : x % 2 = 0
  · rw [c, Nat.beq_refl, cond_true] at h
    obtain ⟨rev, j, r, h⟩ := rows_sim g h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨j, by simp only [readTemplate, e, if_pos c, r, rowsOf, h.1, eqBy_eq (fun _ _ => eqL_eq) h.2.1], h.2.2⟩
  · rw [beq_false c, cond_false, lit_eq, Bool.and_eq_true] at h
    obtain ⟨drop, _, r₁, h'⟩ := rising_sim g h.2
    obtain ⟨rev, j, r₂, h'⟩ := rows_sim g h'
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨rb, same, sorted, h'⟩ := h'
    have kept := keep_run (T.rows (k - x / 2)) drop.reverse _ 0 0 rev rfl
    have sort := sortKeys_eq ((isort_perm leL _).symm.trans (.of_eq (eqBy_eq (fun _ _ => eqL_eq) same)))
      (by simpa using chain_pairwise leL (f := id) (fun _ _ => leL_le) _ sorted)
    refine ⟨j, ?_, h'⟩
    simp only [readTemplate, e, if_neg c, r₁, r₂, tab_size, tab_getD, h.1, cond_true, rowsOf, Dec.keep, List.size_toArray, rb]
    rw [List.drop_zero, List.drop_zero] at kept
    rw [kept, sort]

omit g

/-- An entry as the key that the decoder sorts. -/
def wOf (e : Nat × Nat) : List Nat := [e.1, (unp e.2).1, (unp e.2).2.1, (unp e.2).2.2.1, (unp e.2).2.2.2]

theorem placeRow_eq (pos shift : Nat) (rest : Ents) (es : Ents) (out : Keys) :
    (placeRow out.toArray (es.map pe).toArray pos shift).toList ++ rest.map wOf = out ++ (placeRowL (pos + shift) rest es).map wOf := by
  rw [placeRow, iter_all (fun (x : Nat × Tie.Limbs) (t : Array (List Nat)) => t.push [pos + shift + x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2])]
  induction es generalizing out with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.foldl_cons, List.push_toArray, ih, placeRowL, lit_eq]
    simp [wOf, pe]

theorem placeRows_eq (rb : Nat) (rows : Keys) :
    placeRows (rb, rows.toArray) (tab (pattern T) T.nP) = ((placeL T rows).map wOf).toArray := by
  have : ∀ (rows out : Keys), (rows.foldl (fun out r => placeRow out ((tab (pattern T) T.nP).getD (r.getD 1 0) #[])
      (4096 * (r.getD 0 0 % 4) + 64 * (r.getD 0 0 / 4)) (r.getD 2 0)) out.toArray).toList = out ++ (placeL T rows).map wOf := fun rows => by
    induction rows with
    | nil => simp [placeL]
    | cons r rs ih =>
      intro out
      have p : (tab (pattern T) T.nP).getD (r.getD 1 0) #[] = ((cond (Nat.blt (r.getD 1 0) T.nP) (T.pat (r.getD 1 0)) []).map pe).toArray := by
        rw [tab_getD]; cases Nat.blt (r.getD 1 0) T.nP <;> rfl
      rw [List.foldl_cons, p, placeL, lit_eq, lit_eq, ← placeRow_eq, ← ih]
  rw [placeRows, iter_all (fun (r : List Nat) out => placeRow out ((tab (pattern T) T.nP).getD (r.getD 1 0) #[])
    (4096 * (r.getD 0 0 % 4) + 64 * (r.getD 0 0 / 4)) (r.getD 2 0)) [] rows]
  exact Array.ext' (this rows [])

theorem built_eq {k} (h : builtK T A k = true) (lt : ∀ e ∈ A.ents k, e.1 < 2 ^ 14) :
    built (tab (pattern T) T.nP) (rowsOf T A k) =
      (A.rb k, (A.ents k).map fun e => ⟨e.1 / 4096, e.1 / 64 % 64, e.1 % 64, unp (A.val e.2)⟩) := by
  rw [builtK, Bool.and_eq_true] at h
  have perm := ((isort_perm _ _).symm.trans (.of_eq (eqEnts_eq h.1))).map wOf
  have sorted := chain_pairwise _ (f := fun e : Nat × Nat => wOf (e.1, A.val e.2))
    (fun a b c => List.cons_le_cons_iff.2 (.inl (of_blt c))) _ h.2
  rw [List.map_map] at perm
  rw [built, rowsOf, placeRows_eq, sortKeys_eq perm sorted, List.map_map]
  refine congrArg _ (List.map_congr_left fun e he => ?_)
  have := lt e he
  simp only [Function.comp, entryOf, wOf, List.getD_cons_zero, List.getD_cons_succ, show e.1 / 4096 % 256 = e.1 / 4096 by omega]

end Refine.Aggregate.Unpack
