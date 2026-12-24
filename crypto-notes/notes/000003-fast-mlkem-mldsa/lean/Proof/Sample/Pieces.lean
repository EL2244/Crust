import Proof.Lanes.Kernel
import Proof.Sample.Sound
import Proof.Routine.Extract
/-! # The check split into pieces that the kernel evaluates separately -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

/-- The paths from a head, and the statements of the symbolic execution. -/
def view (c : Cfg) (m : SMem) (h : Head) (pl : Plan) : Option (List Run × List (Nat × Stmt)) :=
  match explore c m pl h.run (Bld.init h.lin.length) with
  | some (Rs, B) => if h.tidy && plainBody B.rev && wfBody h.lin.length B.body then some (Rs, B.rev) else none
  | none => none

def several (w : Way) : List Act → Know → Option Know
  | [], K => some K
  | a :: r, K =>
    match act w K a with
    | some K => several w r K
    | none => none

/-! The costly part of checking a store does not depend on the path, so that paths can share it. -/

def wayOn (g : Shape) (x : Text) (tabs : List Load) : Way := ⟨g, x, default, ⟨.nil, .poison, [], tabs, [], []⟩, default, []⟩
def knowOn (src : Trie (Nat × Nat)) (ahead : Nat) : Know := ⟨.nil, .nil, [], src, [], 0, ahead, [], [], [], []⟩

def renumber : Method → Method
  | .cases pre cone counts tables => .cases pre cone counts (List.range tables.length)
  | m => m

def hard (g : Shape) (x : Text) (src : Trie (Nat × Nat)) (ahead : Nat) (s : Store) (items : List Item) (v : Nat) (how : Method)
    (tabs : List Load) : Bool :=
  (gather (wayOn g x tabs) (knowOn src ahead) s items v (renumber how)).isSome

def result (v : Nat) : Method → Form × List (Nat × Form) × List Nat
  | .cases _ _ counts tables => (var v, counts, tables)
  | .press _ _ _ counts => (var v, counts.map (·, var v), [])
  | _ => default

def tablesOf : Method → List Nat
  | .cases _ _ _ tables => tables
  | _ => []

/-- The check of a store without its costly part. -/
def easy (w : Way) (K : Know) (items : List Item) (how : Method) (v j : Nat) : Option Know :=
  match w.R.stores[j]? with
  | none => none
  | some s =>
    let n := items.length
    if how.counted && (Nat.ble (w.g.entry * n) s.size && K.within (fmul 8 w.h.left) (w.g.stride * (K.ahead + n)) (2 ^ 70) &&
        (!how.counted || (Nat.ble 7 v && w.leaf.defs[v - 7]? == some (.pop K.ahead n)))) then
      some { K with forms := setForms K.forms (result v how).2.1, iv := K.iv.set v (0, n),
                    ahead := K.ahead + n, «ready» := K.«ready» ++ [(n, (result v how).1, s)], seen := (result v how).2.2 ++ K.seen,
                    flags := newFlags w K.ahead items ++ K.flags }
    else none

theorem cases_mono {w w' : Way} (e : w'.x = w.x) {f f' : Vals → List (List Slice) → Bool} (h : ∀ v l, f v l = true → f' v l = true) :
    ∀ (l : List Item) v got, cases w f l v got = true → cases w' f' l v got = true
  | [], _, _, k => h _ _ k
  | it :: r, v, got, k => by
    simp only [cases, Bool.and_eq_true, e] at k ⊢
    exact ⟨cases_mono e h r _ _ k.1, cases_mono e h r _ _ k.2⟩

section
variable {w w' : Way} {K K' : Know} (eg : w'.g = w.g) (ex : w'.x = w.x) (es : K'.src = K.src)
include es

theorem follows_eq : ∀ l p n, follows K' p n l = follows K p n l
  | [], _, _ => rfl
  | s :: r, p, n => by simp only [follows, es, follows_eq r]

theorem fixAll_eq (lo len z) : ∀ l, fixAll K' lo len z l = fixAll K lo len z l
  | [] => rfl
  | i :: r => by simp only [fixAll, es, fixAll_eq lo len z r]

include eg ex

theorem itemsOk_eq : ∀ l t, itemsOk w' K' t l = itemsOk w K t l
  | [], _ => rfl
  | it :: r, t => by
    have one : ∀ a b c d, tryOne w' K' t it a b c d = tryOne w K t it a b c d := fun a b c d => by
      funext z; simp only [tryOne, eg, ex, fixAll_eq es]
    simp only [itemsOk, itemsOk_eq r, itemOk, valueOk, isCand, eg, ex, follows_eq es, one]

omit es in
theorem pressLanes_eq (s items mask) : ∀ l j, pressLanes w' s items mask j l = pressLanes w s items mask j l
  | [], _ => rfl
  | (p, x, c) :: r, j => by simp only [pressLanes, eg, ex, pressLanes_eq s items mask r]
end

theorem gather_of_hard {w : Way} {K : Know} {s items v how tabs} (c : Method.counted how = true)
    (t : (tablesOf how).map (w.R.loads[·]?) = tabs.map some) (h : hard w.g w.x K.src K.ahead s items v how tabs = true) :
    gather w K s items v how = some (result v how) := by
  have i1 := itemsOk_eq (w := wayOn w.g w.x tabs) (w' := w) (K := knowOn K.src K.ahead) (K' := K) rfl rfl rfl items K.ahead
  cases how with
  | all | most => cases c
  | press mask cone lanes counts =>
    simp only [hard, renumber, gather, Option.isSome_ite] at h
    simp only [gather, i1, pressLanes_eq (w := wayOn w.g w.x tabs) (w' := w) rfl rfl]
    exact ite_eq_left h
  | cases pre cone counts tables =>
    simp only [hard, renumber, gather, Option.isSome_ite, Bool.and_eq_true] at h
    simp only [gather, i1]
    refine ite_eq_left (Bool.and_eq_true_iff.2 ⟨h.1, cases_mono (w := wayOn w.g w.x tabs) (w' := w) rfl (fun y got k => ?_) _ _ _ h.2⟩)
    simp only [Bool.and_eq_true, List.all_eq_true] at k ⊢
    refine ⟨⟨k.1.1, fun e he => ?_⟩, fun j hj => ?_⟩
    · have := k.1.2 e he
      unfold countOk at this ⊢
      simp only [wayOn] at this ⊢
      generalize ofNorm _ = u at this ⊢
      cases u <;> first | exact this | simp [knowOn] at this
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hj
      have := k.2 i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1)
      have e := congrArg (·[i]?) t
      simp only [tablesOf, List.getElem?_map, hi, Option.map_some] at e
      have e' : w.R.loads[j]? = tabs[i]? := by
        cases k : tabs[i]? with
        | none => simp [k] at e
        | some l => simpa [k] using e
      unfold tableOk at this ⊢
      simp only [e']
      exact this

theorem act_of_hard {w : Way} {K K' : Know} {items how v j s tabs} (e : easy w K items how v j = some K') (hs : w.R.stores[j]? = some s)
    (t : (tablesOf how).map (w.R.loads[·]?) = tabs.map some) (h : hard w.g w.x K.src K.ahead s items v how tabs = true) :
    act w K (.group items how v j) = some K' := by
  simp only [easy, hs] at e
  split at e
  case isFalse => cases e
  rename_i c
  rw [Bool.and_eq_true] at c
  simp only [act, hs]
  rw [ite_eq_left c.2, gather_of_hard c.1 t h]
  simp only [c.1, ite_true]
  exact e

set_option maxRecDepth 100000
kernelize hard
kernelize easy
kernelize view
kernelize several
kernelize acts

def Ways (g : Shape) (x : Text) (heads : List Head) (h : Head) (ids : List Nat) (Rs : List Run) (ls : List Leaf) : Prop :=
  leavesOk (fun R l => acts ⟨g, x, h, R, l, ids⟩ heads l.acts (h.know R)) Rs ls = true

theorem Ways.nil (g x heads h ids) : Ways g x heads h ids [] [] := rfl

theorem Ways.cons (g x heads h ids R l Rs ls) (e : acts ⟨g, x, h, R, l, ids⟩ heads l.acts (Head.know h R) = true)
    (r : Ways g x heads h ids Rs ls) : Ways g x heads h ids (R :: Rs) (l :: ls) := by
  simp only [Ways, leavesOk, e, Bool.true_and]; exact r

theorem acts_last (w heads a K) (e : acts.k w heads a K = true) : acts w heads a K = true := acts.k_eq ▸ e

theorem acts_more (w heads as rest K K') (e : several.k w as K = some K') (r : acts w heads rest K' = true) :
    acts w heads (as.foldr .act rest) K = true := by
  rw [several.k_eq] at e
  induction as generalizing K with
  | nil => cases e; exact r
  | cons a t ih =>
    simp only [several] at e
    simp only [List.foldr, acts]
    split at e
    · rename_i K1 h; simp only [h]; exact ih K1 e
    · cases e

theorem hard_renumber {g x src ahead s items v how tabs} (h : hard g x src ahead s items v (renumber how) tabs = true) :
    hard g x src ahead s items v how tabs = true := by
  cases how <;> simpa [hard, renumber] using h

theorem acts_group (w : Way) (heads rest) (K K' : Know) (items how v j s tabs src ahead) (e : easy.k w K items how v j = some K')
    (hs : (w.R.stores[j]?, (tablesOf how).map (w.R.loads[·]?), K.src, K.ahead) = (some s, List.map some tabs, src, ahead))
    (h : hard.k w.g w.x src ahead s items v (renumber how) tabs = true) (r : acts w heads rest K' = true) :
    acts w heads (.act (.group items how v j) rest) K = true := by
  simp only [Prod.mk.injEq] at hs
  obtain ⟨h1, h2, rfl, rfl⟩ := hs
  simp only [acts, act_of_hard (easy.k_eq ▸ e) h1 h2 (hard_renumber (hard.k_eq ▸ h)), r]

theorem Each.piece (g c m heads h pl ls rest Rs rev defs ids) (e : view.k c m h pl = some (Rs, rev)) (d : defs = defsOf rev)
    (i : ids = rev.reverse.map (·.1)) (o : Ways g ⟨c, m, defs⟩ heads h ids Rs ls) (r : Each g c m heads rest) :
    Each g c m heads (h :: rest) := by
  refine Each.cons (pl := pl) (ls := ls) ?_ r
  rw [view.k_eq] at e
  unfold view at e
  unfold headOk
  split at e
  · rename_i Rs' B x
    split at e
    · rename_i k
      cases e; subst d i
      simp only [x, k, Bool.true_and]; exact o
    · cases e
  · cases e

end PQ.Sample
