import Twins.FourTwinsUnfolding
import Twins.VerifierCells
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveCountable
/-! A toy for SoundBoth: a history leaf (id 0), a payment (1), a re-mask (2); cm says which ids are committed.
A committed proof holds two tables under its root and picks one by a bit sent after the first coin.
Not succinct: the opened column is the whole table. Hashed ids open a dummy column. -/
open Classical
noncomputable section
namespace LazyTwins.BindingToy
open Sys
inductive Msg (K : Type) | one (i rk : ℕ) (x : K ⊕ K) (lam : K) | com (r : K) | bit (s : Bool) | fld (l : List (ℕ × ℕ × K))
  deriving Countable
abbrev Cell (K : Type) := ℕ × List ℕ × List K × Option (Msg K)
structure Kd (K : Type) where (id : ℕ) (root lam : K) (x : K ⊕ K) (rt g sib : K) (col : ℕ) (s : Bool)
  deriving Countable
/-- root, children, fold messages, listed calls -/
abbrev Tb (K : Type) := K × List (Kd K) × List (Msg K) × List (Cell K × K)
abbrev T (K : Type) : Ty :=
  { C := Cell K, V := K, G := K, Key := Unit, Id := ℕ, PD := Unit, FD := Unit, M := Msg K, Col := ℕ, Root := K,
    Acc := Unit, Rec := ℕ, Y := Unit, Pad := Unit, F := Prop, Pt := List (Msg K × K), H := Unit, Cl := Unit,
    W := ℕ, Tst := K }
variable {K : Type} [Fintype K] [Inhabited K] (cm : ℕ → Prop)
def cd (t : Tb K) : ℕ := 2 * (exists_injective_nat (Tb K)).choose t
def dc (w : ℕ) : Tb K := Function.invFun (exists_injective_nat (Tb K)).choose (w / 2)
def nd (k : Kd K) : Node (T K) := ⟨k.id, 0, k.root, (), k.lam, True, (), [.bit k.s, .com k.rt, .one k.id 0 k.x k.lam],
  fun _ => [k.g, default], fun _ => (k.col, [k.sib])⟩
def stOf : Msg K → Stm (T K) × K | .one i rk x l => (⟨i, rk, x⟩, l) | _ => (⟨0, 0, .inl default⟩, default)
def sOf (t : List (Msg K × K)) : Stm (T K) := (t.getLast?.map fun y => (stOf y.1).1).getD ⟨0, 0, .inl default⟩
def bOf : List (Msg K × K) → Bool | (.bit s, _) :: _ => s | _ => false
def kidsIn : Msg K → List (ℕ × ℕ × K) | .fld l => l.take 1 | _ => []
def fr (w : ℕ) : Frame (T K) := ⟨(), (dc w).1, (), (dc w).2.1.map nd, (dc w).2.2.1, (), ()⟩
def prs (w : ℕ) : L (T K) := (dc w : Tb K).2.2.2.filter fun q => q.1.1 ≠ 6
def ap : ℕ → List K → P (T K) K
  | 0, _ => .call (9, [], [], none) .ret | 1, [r] => .call (9, [], [r], none) .ret | 2, [r] => .ret r | _, _ => .fail
def mk (lk : ℕ → List (Link (T K))) (chk : Stm (T K) → ℕ → Prop) : Sys (T K) where
  dg := id
  zero := default
  col0 := 0
  reg := ()
  kdf _ _ := none
  ks _ := none
  enc _
    | .step (.inl _) n p m => some (0, [n], [p], some m) | .step (.inr _) n p m => some (1, [n], [p], some m)
    | .root _ ps => if ps.length ≤ 2 then some (2, [], ps, none) else none
    | .node _ i l r => some (3, [i], [l, r], none) | .leaf _ c => some (4, [c], [], none)
    | .hdr i rk _ r _ => some (5, [i, rk], [r], none)
    | .rcd i R => if cm i then none else some (6, [i, R], [], none) | _ => none
  dom _ _ := ()
  fdom _ _ := ()
  leaf i := i = 0
  len _ := 2
  st := stOf
  rt _ _ | .com r => some r | _ => none
  ht _ _ := 1
  kn _ _ _ := kidsIn
  pd _ _ _ := none
  mix _ _ := default
  fh _ ms := (ms.flatMap kidsIn).map fun _ => ()
  qs _ t := [(1, 0, [bOf t])]
  dec i t cols v0 _ := if cm i then ∀ c ∈ cols, c.bodd = bOf t ∧ chk (sOf t) c else v0
  xi _ t := t
  ev R t := chk (sOf t) R
  claims _ _ _ := []
  bad _ _ _ _ _ := False
  Ext | [x, y, z] => if cm (stOf z.1).1.id then y.2.1.2 (0, [bOf [(x.1, x.2.2)]]) else z.2.1.1.getD 0 | _ => 0
  accCl _ _ := ()
  tru _ := True
  fdec _ _ _ _ _ := True
  fbad _ _ _ _ _ := False
  valid := chk
  Lam _ W := W
  frame _ := fr
  pairs _ := prs
  ok t v := v = t
  links _ := lk
  allow i l := (i = 0 ∧ l = []) ∨ (i = 1 ∧ l = [0]) ∨ i = 2 ∧ ∃ j ≠ 0, l = [j]
  app i _ := ap i
  trap _ _ := False
  isApp c := c.1 = 9
  cst := []
def S0 : Sys (T K) := mk cm (fun _ => []) fun _ _ => True
def lks (w : ℕ) : List (Link (T K)) :=
  (fr w).kids.map fun c => (S0 cm).link c ((run (get (prs w)) ((S0 cm).ver () c)).getD default).2
inductive Chk : Stm (T K) → ℕ → Prop
  | mk {s w out} : (mk cm (lks cm) fun _ _ => True).Holds (get (prs w)) s w (fr w) out →
      run (get (prs w)) (ap s.id ((fr w : Frame (T K)).kids.map (·.root))) = some (fr w : Frame (T K)).root →
      (∀ k ∈ (dc w : Tb K).2.1, cm k.id → Chk ⟨k.id, 0, k.x⟩ k.col) → Chk s w
def S : Sys (T K) := mk cm (lks cm) (Chk cm)
def b : Com (T K) := ⟨cm, fun i => if cm i then 1 else 0, fun t => ((sOf t).rk, (t.head?.map (·.2)).getD default),
  fun t => ((nth t 1).map (·.1)).getD (.bit false),
  fun _ _ U => ([false, true].filter fun s => (U (0, [s])).bodd = s).map fun s => U (0, [s]),
  fun _ _ W l => ((0, [W.bodd]), W) ∈ l, fun _ t W => W.bodd = bOf t⟩

variable {cm} {l l' : ℕ → List (Link (T K))} {c c' : Stm (T K) → ℕ → Prop} {B B' : Cell K → Option K}
theorem dc_cd (t : Tb K) : dc (cd t) = t := by
  rw [dc, cd, Nat.mul_div_cancel_left _ (by omega)]
  exact Function.leftInverse_invFun (exists_injective_nat (Tb K)).choose_spec t
theorem ver_nd {k o} : run B ((mk cm l c).ver () (nd k)) = some o ↔ run B ((S0 cm).stm () k.id 0 k.root ()) = some k.x ∧
    ∃ v1 v4 v5 v6, B (4, [k.col], [], none) = some v1 ∧
    B (3, [0], [if k.s then k.sib else v1, if k.s then v1 else k.sib], none) = some k.g ∧
    B (2, [], [k.g, default], none) = some k.rt ∧ B (0, [0], [default], some (.one k.id 0 k.x k.lam)) = some v4 ∧
    B (0, [1], [v4], some (.com k.rt)) = some v5 ∧ B (0, [2], [v5], some (.bit k.s)) = some v6 ∧
    (cm k.id → k.col.bodd = k.s ∧ c ⟨k.id, 0, k.x⟩ k.col) ∧
    o = (v6, [(.bit k.s, v6), (.com k.rt, v5), (.one k.id 0 k.x k.lam, v4)]) := by
  have e : (mk cm l c).stm = (S0 cm).stm := rfl
  simp only [ver, e, run_bind_some, run_test, run_each]
  simp [key, chain, opn, ask, mk, nd, stOf, nth, Option.bind_eq_some_iff, -Sum.exists]
  rintro -
  constructor
  · rintro ⟨v6, v4, v5, ⟨⟨a2, a3⟩, a4⟩, ⟨a5, a6⟩, a7, rfl⟩
    simp [bOf, path, ask, Option.bind_eq_some_iff] at a6
    obtain ⟨v1, a6, a8⟩ := a6
    exact ⟨v1, a6, a8, a5, _, a2, _, a3, _, a4, by simpa [sOf, stOf, bOf] using a7, rfl⟩
  · rintro ⟨v1, a6, a8, a5, _, a2, _, a3, _, a4, a7, rfl⟩
    exact ⟨_, _, _, ⟨⟨a2, a3⟩, a4⟩, ⟨a5, by simp [bOf, path, ask, a6]; exact a8⟩, by simpa [sOf, stOf, bOf] using a7, rfl⟩
theorem fold_eq (i rk w ks out) : (mk cm l c).fold i rk w ks out = (mk cm l' c').fold i rk w ks out := by
  have h0 : ∀ k d ms, (mk cm l c).chain k d ms = (mk cm l' c').chain k d ms := fun k d ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [chain, ih]; rfl
  have h1 : ∀ d ms, (mk cm l c).named d ms = (mk cm l' c').named d ms := fun d ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [named, ih]; rfl
  have h2 : ∀ d y π ms, (mk cm l c).pads d y π ms = (mk cm l' c').pads d y π ms := fun d y π ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [pads, ih]; rfl
  simp only [Sys.fold, h0, h1, h2]; rfl
theorem sound : (S cm : Sys (T K)).SoundBoth (b cm) where
  noclaim _ _ _ _ := rfl
  HFold _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  HGates O s W _ v t := by
    have m : ∀ c v, get (prs W) c = some v → on O (prs W) c = some v := fun c v e => by
      have := get_mem e
      rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
    obtain ⟨h, a, k⟩ := v
    refine ⟨⟨_, run_mono m h.head, h.leaf, h.allow, fun x hx => ⟨(h.kid x hx).1, run_mono m ?_⟩, h.links,
      fun n => run_mono m ((congrArg _ (fold_eq ..)).trans (h.fold n))⟩, .inl (run_mono m a)⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a0, v1, v4, v5, v6, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ver_nd.1 (h.kid _ hx).2
    exact ver_nd.2 ⟨a0, v1, v4, v5, v6, a1, a2, a3, a4, a5, a6, fun n => ⟨(a7 n).1, k y hy n⟩, a8⟩
  norec i R q hq e := by
    have := (List.mem_filter.1 hq).2
    change (if _ then _ else _) = _ at e
    split_ifs at e
    rw [← Option.some.inj e] at this; simp at this
  an i := by simp only [b, S, mk]; split_ifs <;> simp [*]
  HHashed s lam R t v0 h n P e v := by
    obtain ⟨p1, p2, p3, -⟩ := P
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 p1
    subst v
    simp [S, mk, b, clear, sOf] at n p2 p3 e ⊢
    simp only [n, p2, e, ite_false] at p3 ⊢
    exact ⟨p3, rfl⟩
  HCommitted s lam t v0 h n P r e := by
    obtain ⟨p1, p2, p3, -⟩ := P
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 p1
    have q : bOf [(x.1, x.2.2), (y.1, y.2.2), (z.1, z.2.2)] = bOf [(x.1, x.2.2)] := by cases x.1 <;> rfl
    simp [S, mk, b, clear, sOf, nth, q] at n p2 p3 e ⊢
    simp only [n, p2, ite_true] at p3 e ⊢
    generalize bOf [(x.1, x.2.2)] = s at *
    cases s <;> simp_all <;> rintro W (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp_all
  code i m W l U a e := by
    have := e _ a
    simp only [b, List.mem_map, List.mem_filter]
    exact ⟨W.bodd, ⟨by cases W.bodd <;> simp, by simp_all⟩, this⟩
  tag i t x a y e := by simp_all [b, S, mk, sOf]
  am i t n x e := by simp_all [b, S, mk]
def un : Cell K → Ent (T K)
  | (0, [n], [p], some m) => .step (.inl ()) n p m | (1, [n], [p], some m) => .step (.inr ()) n p m
  | (2, _, ps, _) => .root () ps | (3, [i], [l, r], _) => .node () i l r | (4, [c], _) => .leaf () c
  | (5, [i, rk], [r], _) => .hdr i rk () r () | (6, [i, R], _) => .rcd i R | _ => .fc ()
theorem un_cell {e x} (a : (S cm : Sys (T K)).cell e = some x) : un x = e := by
  cases e with
  | step d => cases d <;> cases a <;> rfl
  | root => change (if _ then _ else _) = _ at a; split_ifs at a; cases a; rfl
  | rcd => change (if _ then _ else _) = _ at a; split_ifs at a; cases a; rfl
  | _ => cases a <;> rfl
theorem keys {D} : (S cm : Sys (T K)).Keys D where
  inj e e' x a a' := (un_cell a).symm.trans (un_cell a')
  key _ := rfl
  cst := List.nil_subset _
theorem rare : (S cm : Sys (T K)).RareRows id (1 / Fintype.card K) (fun _ => 0) (fun _ => 2) 0 1 := by
  have a : ∀ g : K, dens (fun v : K => v = g) ≤ 1 / Fintype.card K := fun g => by
    unfold dens; gcongr; exact_mod_cast Finset.card_le_one.2 (by simp)
  refine ⟨a, a, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ => False.elim,
    fun _ _ _ _ => (dens_false fun _ => id).le, fun _ _ _ _ => (dens_false fun _ => id).le, fun k d ps c e => ?_,
    fun _ _ _ m => ?_, by simp⟩
  · simp [S, mk] at e; omega
  · cases m <;> simp [S, mk, kidsIn]
theorem two (i m U) : ((b cm : Com (T K)).cand i m U).length ≤ 2 := by
  simp only [b, List.length_map]; exact List.length_filter_le _ _
/-- the list can hold two tables, both encoded by a column; only s′ parts them -/
theorem two_real (i m t) : ∃ U, (b cm : Com (T K)).cand i m U = [0, 1] ∧
    ((b cm : Com (T K)).sp i t 0 ↔ ¬ (b cm : Com (T K)).sp i t 1) :=
  ⟨fun x => if x.2 = [true] then 1 else 0, by simp [b], by simp [b]⟩
theorem adds8 : (S cm : Sys (T K)).Adds 8 := adds fun _ _ => le_of_eq rfl
end LazyTwins.BindingToy
