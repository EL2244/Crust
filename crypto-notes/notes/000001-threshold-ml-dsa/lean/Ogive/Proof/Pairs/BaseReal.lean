import Ogive.Proof.Pairs.BaseGrows
/-! # Code on names has the values of the real code -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting}
/-- The answers come from the oracle G and the values v. -/
structure Agrees (A : Mat) (s : Pair) (ans : Answers slots Γ) (G : Table slots Γ) (v : Vals slots Γ) : Prop where
  pub : ∀ z, ans (.pub z) = G z
  get : ∀ h, h.own = false → ans (.get h) = v h
  string : ∀ pid S p, ans (.look (.string pid S p)) = (Look.string pid S p).view A s v
  salted : ∀ pid a K i l ct, ans (.look (.salted pid a K i l ct)) = (Look.salted pid a K i l ct : Look slots Γ).view A s v
  keeps : Keeps G v
theorem Solves.agrees {g : Table slots Γ} {v} (h : Solves g v) (A s) : Agrees A s (answers A s g v) g v :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, h.keeps⟩
section
variable (G : Table slots Γ)
/-- The values of G at the points of a chain, with types that do not read the point. -/
def bodyAt (ch : Hash) (i : Γ.Party) (x : Key) : ZMod 2 × Key := G (onH (.body ch i x))
def showsAt (ch : Hash) (k : Key × Key) : Key := G (onH (.shows ch k))
def slotAt (ch : Hash) (shown : Key) (i : Γ.Party) (x : Key) : Slot := G (onH (.slot ch shown i x))
def nextAt (ch : Hash) (flag : Bool) (k : Key × Key) : Hash := G (onH (.chain ch flag k))
def openedAt (d₁ : Hash) (coin : Fin 2 → Key) : Hash := G (onH (.opened d₁ coin))
def beginAt (d : Hash) (J : Finset Γ.Party) (x y : Key × Key) : Hash := G (onH (.begin d J x y))
theorem eval_body (ch i x) : eval (α := no_index (ZMod 2 × Key)) G (H (.body ch i x)) = bodyAt G ch i x := rfl
theorem eval_shows (ch k) : eval (α := no_index Key) G (H (.shows ch k)) = showsAt G ch k := rfl
theorem eval_slot (ch y i x) : eval (α := no_index Slot) G (H (.slot ch y i x)) = slotAt G ch y i x := rfl
theorem eval_next (ch f k) : eval (α := no_index Hash) G (H (.chain ch f k)) = nextAt G ch f k := rfl
theorem eval_opened (d c) : eval (α := no_index Hash) G (H (.opened d c)) = openedAt G d c := rfl
theorem eval_begin (d J x y) : eval (α := no_index Hash) G (H (.begin d J x y)) = beginAt G d J x y := rfl
end
/-- One step of the real bodies, through put. -/
theorem eval_bodies_cons (G : Table slots Γ) (pid) (S : Seats slots Γ) (p x w how y l m used out c) :
    eval G (bodies pid S p x w how (y :: l) m used out c) =
      let sent : Bool := w = 0 ∨ used < w; let flag := (eval G (how y)).1; let full : Bool := 0 < w ∧ sent ∧ flag
      let shown := showsAt G c.ch (eval G (keys pid S (groupOf p) c.d y.1 true))
      eval G (bodies pid S p x w how l (m + 1) (if full then used + 1 else used)
        (put out m used sent full flag (bodyAt G c.ch (S p) x) (eval G ((Under.key c.d y.1 flag).read (eval G (taken pid S p x))))
          (pack20 (partOf p (eval G (how y)).2) + slotAt G c.ch shown (S p) x))
        { c with
          ch := nextAt G c.ch flag (if flag then eval G (keys pid S (groupOf p) c.d y.1 false) else 0)
          kept := update c.kept y.1 (some ⟨shown, flag, sent, y.2.1, y.2.2⟩) }) := by
  rw [bodies, eval_bind]
  rcases eval G (how y) with ⟨_ | _, z⟩ <;> simp only [eval_bind, eval_H, eval_pure, if_true, Bool.false_eq_true, if_false] <;> rfl
/-- A run of bodies over two lists in turn. The number of slots used is given by usedBy. -/
def usedBy (G : Table slots Γ) (w : ℕ) (how : Place → Pairs.Code slots Γ (Bool × Vec 5 ℤ)) : List Place → ℕ → ℕ
  | [], used => used
  | y :: l, used => usedBy G w how l (if decide (0 < w ∧ decide (w = 0 ∨ used < w) ∧ (eval G (how y)).1) then used + 1 else used)
theorem eval_bodies_append (G : Table slots Γ) (pid) (S : Seats slots Γ) (p x w how l l' m used out c) :
    eval G (bodies pid S p x w how (l ++ l') m used out c) = let r := eval G (bodies pid S p x w how l m used out c)
      eval G (bodies pid S p x w how l' (m + l.length) (usedBy G w how l used) r.1 r.2) := by
  induction l generalizing m used out c with
  | nil => rfl
  | cons y l ih => simp only [List.cons_append, eval_bodies_cons, ih, usedBy, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
theorem bodies_congr {G : Table slots Γ} {pid} {S : Seats slots Γ} {p x w} {how how' : Place → Pairs.Code slots Γ (Bool × Vec 5 ℤ)} {l} (h : ∀ y ∈ l, eval G (how y) = eval G (how' y)) (m used out c) :
    eval G (bodies pid S p x w how l m used out c) = eval G (bodies pid S p x w how' l m used out c) := by
  induction l generalizing m used out c with
  | nil => rfl
  | cons y l ih => simp only [eval_bodies_cons, h y List.mem_cons_self, ih fun z m => h z (List.mem_cons_of_mem _ m)]
theorem bodies_fixed (G : Table slots Γ) (pid) (S : Seats slots Γ) (p x w how l m used out c) : let r := eval G (bodies pid S p x w how l m used out c)
    r.2.coin = c.coin ∧ r.2.d = c.d ∧ r.2.done = c.done := by
  induction l generalizing m used out c with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons y l ih => rw [eval_bodies_cons]; exact ih ..

namespace Agrees
variable {A : Mat} {s : Pair} {ans : Answers slots Γ} {G : Table slots Γ} {v : Vals slots Γ} (h : Agrees A s ans G v)
  (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ) (t : Shadow (.pairs slots) Γ)
include h
theorem run {α : Type} (q : Pairs.Code slots Γ α) : (eval ans (run q t)).1 = eval G q := by rw [eval_run t h.pub]
theorem via (u : Under) : (eval ans (via pid S p x u t)).1 = eval G (u.read (eval G (taken pid S p x))) := by
  unfold Sym.via
  by_cases e : groupOf p = hidden Γ
  · rw [if_pos e, h.run, eval_bind]
  have k : (eval ans (Sym.via pid S p x u t)).1 = v (.under pid S p (x + ans (.look (.string pid S (mateOf p)))) u) := by
    simp only [Sym.via, if_neg e, eval_codeBind, eval_op]
    have k (c : Prop) [Decidable c] (δ : Key) (ev : Event slots Γ) : (eval ans ((if c then (do mark ev; op (.get (.under pid S p δ u)))
        else op (.get (.under pid S p δ u)) : Code slots Γ Key) t)).1 = v (.under pid S p δ u) := by split_ifs <;> exact h.get (.under ..) rfl
    exact k _ _ _
  refine ((by rfl : _ = (eval ans (Sym.via pid S p x u t)).1).trans k).trans ?_
  rw [h.keeps.under pid S e, h.string, h.keeps.string pid S (by rw [group_mate, ne_iff_succ.1 e, two_succ]), mate_mate, eval_taken]
  congr 2
  rw [add_left_comm, ← add_assoc (eval G (link pid S p)), key_add_self, zero_add]
theorem pairOf (u : Under) : (eval ans (pairOf pid S u t)).1 = (v (.under pid S (inA Γ 0) 0 u), v (.under pid S (inA Γ 1) 0 u)) := by
  simp only [Sym.pairOf, eval_codeBind, eval_op, eval_codePure, h.get (.under ..) rfl]
theorem pairOf_key (d n b) : (eval ans (Sym.pairOf pid S (.key d n b) t)).1 = eval G (keys pid S (hidden Γ) d n b) := by
  rw [h.pairOf, ← h.keeps.keys]; rfl
theorem pieceOf (d) : (eval ans (pieceOf pid S d t)).1 = piece v pid S d := by
  simp only [Sym.pieceOf, eval_codeBind, eval_op, eval_codePure, h.get (.str _ _ (.half ..)) rfl, h.pairOf]; rfl
theorem pieceOf_real (d) : (eval ans (Sym.pieceOf pid S d t)).1 = eval G (coinOf pid S d (hidden Γ)) := (h.pieceOf ..).trans (h.keeps.piece ..)

/-! ## A party of A -/
theorem bodiesA (s' : Fin 2 → Pair) (e : s' (groupOf p) = rest) (l m used out c) : (eval ans (bodiesA A rest pid S p x w l m used out c t)).1 =
    eval G (bodies pid S p x w (fun y => tested S A s' (groupOf p) y.2.1 y.2.2.c) l m used out c) := by
  induction l generalizing m used out c t with
  | nil => rfl
  | cons y l ih =>
    have k : tested S A s' (groupOf p) y.2.1 y.2.2.c = tested S A (fun _ => rest) (groupOf p) y.2.1 y.2.2.c := by simp only [tested, e]
    rw [eval_bodies_cons, Sym.bodiesA, eval_codeBind, h.run, k]
    rcases eval G (tested S A (fun _ => rest) (groupOf p) y.2.1 y.2.2.c) with ⟨_ | _, z⟩ <;>
      simp only [eval_codeBind, eval_mark, h.run, h.via, ih, eval_bind, eval_body, eval_shows, eval_slot, eval_next, eval_pure, if_true, Bool.false_eq_true, if_false]
theorem enterA (d₁ c coin) : (eval ans ((enterA pid S p x d₁ c coin).run t)).1 = eval G (enter pid S p x d₁ c coin).run := by
  rcases c with _ | c <;> rcases coin with _ | coin <;> try rfl
  simp only [Sym.enterA, enter, eval_stepBind, eval_stepLift, eval_stepTest, h.run, Option.elim_some, eval_optionBind, eval_up, eval_test, Option.bind_some]
  split_ifs
  · simp only [Option.elim_some, Option.bind_some, eval_codeBind, eval_mark, eval_codePure, h.run, h.via, eval_bind, eval_pure]
    rw [h.run]; rfl
  · rfl
/-- Flags at a party of A, on a list with no names. -/
theorem flagsA (tv) (s' : Fin 2 → Pair) (i) (k : Keeper slots Γ) (d₁ start n coin)
    (e : ∀ l P, k.lists d₁ = some l → k.pools l.pid = some P → s' (groupOf P.p) = rest)
    (bare : ∀ l, k.lists d₁ = some l → l.more.node = none ∧ (∀ n, l.more.sym n = none) ∧ ∀ n, l.more.gone n = none) :
    onKeeper (After.read v) (eval ans (flagsA A tv rest i k d₁ start n coin t)).1 = eval G (flags A tv s' (k.map (After.read v)) d₁ start n coin) := by
  rw [Sym.flagsA, flags, eval_stepOrElse, eval_orElse, Keeper.map_lists]
  rcases hl : k.lists d₁ with _ | l
  · exact Prod.ext rfl (Keeper.map_shut ..)
  obtain ⟨b₁, b₂, b₃⟩ := bare l hl
  simp only [Option.map_some, need_some, Keeper.map_pools, After.read_plain v b₁ b₂ b₃]
  rcases hP : k.pools l.pid with _ | P
  · exact Prod.ext rfl (Keeper.map_shut ..)
  simp only [need_some, eval_stepBind, eval_stepTest, eval_optionBind, eval_test]
  split_ifs
  · simp only [Option.elim_some, Option.bind_some, eval_stepLift, h.enterA]
    rcases eval G (enter l.pid P.S P.p (P.more.string.getD 0) d₁ l.more.chain coin).run with _ | ⟨first, c⟩
    · exact Prod.ext rfl (Keeper.map_shut ..)
    simp only [Option.elim_some, Option.bind_some, eval_codeBind, eval_codePure, h.run, h.bodiesA rest l.pid P.S P.p _ _ _ s' (e l P hl hP), eval_up,
      eval_bind, eval_pure, onKeeper, Keeper.map_setList, Option.map_some, Listed.map]
    rw [After.read_plain v (by exact b₁) (by exact b₂) (by exact b₃)]; rfl
  · exact Prod.ext rfl (Keeper.map_shut ..)
end Agrees
end Ogive.Pairs.Sym
