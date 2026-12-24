import Twins.FourTwinsUnfolding
import Twins.VerifierCells
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveCountable
/-! An instance of SoundBoth for all four twins at once, given fb.
cm: committed ids; ln: light (applications are the fixed function F, no app cell).
V° reads no matrix: 'table w satisfies circuit i at x' is a deferred claim, carried by the fold to one decider.
Here the fold passes anything: with fb all fold coins are bad (HFold holds), without fb none is (HFold dropped, or the event at folds ignored). Rows check one level. Not succinct. -/
open Classical
noncomputable section
namespace LazyTwins.FoldNeeded
open Sys
abbrev C0 (K : Type) := ℕ × ℕ × (K ⊕ K) × ℕ
inductive Msg (K : Type) | one (i rk : ℕ) (x : K ⊕ K) (lam : K) | com (r : K) | bit (s : Bool) | fld (l : List (ℕ × ℕ × K × ℕ)) | acc (a : List (C0 K))
  deriving Countable
abbrev Cell (K : Type) := ℕ × List ℕ × List K × Option (Msg K)
structure Kd (K : Type) where (id : ℕ) (root lam h rt g sib : K) (col hint v0 : ℕ) (s : Bool) (acc : List (C0 K))
  deriving Countable
abbrev Tb (K : Type) := K × K × List (C0 K) × List (Kd K) × List (Msg K) × List (Cell K × K)
abbrev T (K : Type) : Ty :=
  { C := Cell K, V := K, G := K, Key := Unit, Id := ℕ, PD := Unit, FD := Unit, M := Msg K, Col := ℕ, Root := K,
    Acc := List (C0 K), Rec := ℕ, Y := Unit, Pad := Unit, F := ℕ, Pt := List (Msg K × K), H := ℕ, Cl := List (C0 K),
    W := ℕ, Tst := K }
structure Par (K : Type) where (cm : ℕ → Prop) (ln : Prop) (F : K → K) (fb : Prop)
variable {K : Type} [Fintype K] [Inhabited K] (a : Par K)
def cd (t : Tb K) : ℕ := 2 * (exists_injective_nat (Tb K)).choose t
def dc (w : ℕ) : Tb K := Function.invFun (exists_injective_nat (Tb K)).choose (w / 2)
def nd (k : Kd K) : Node (T K) := ⟨k.id, 0, k.root, k.acc, k.lam, k.v0, k.hint, [.bit k.s, .com k.rt, .one k.id 0 (.inl k.h) k.lam],
  fun _ => [k.g, default], fun _ => (k.col, [k.sib])⟩
def stOf : Msg K → Stm (T K) × K | .one i rk x l => (⟨i, rk, x⟩, l) | _ => (⟨0, 0, .inl default⟩, default)
def sOf (t : List (Msg K × K)) : Stm (T K) := (t.getLast?.map fun y => (stOf y.1).1).getD ⟨0, 0, .inl default⟩
def bOf : List (Msg K × K) → Bool | (.bit s, _) :: _ => s | _ => false
def kidsIn : Msg K → List (ℕ × ℕ × K × ℕ) | .fld l => l.take 1 | _ => []
def fr (w : ℕ) : Frame (T K) := ⟨(), (dc w).1, (dc w).2.2.1, (dc w).2.2.2.1.map nd, (dc w).2.2.2.2.1, (), ()⟩
def prs (w : ℕ) : L (T K) := (dc w : Tb K).2.2.2.2.2.filter fun q => q.1.1 ≠ 6
def ap (y : K) : ℕ → List K → P (T K) K
  | 1, [] => if a.ln then .ret (a.F y) else .call (9, [], [y], none) .ret | 2, [r] => .ret r | _, _ => .fail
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
    | .hdr i rk _ r c => some (5, [i, rk], [r], some (.acc c)) | .rcd i R => some (6, [i, R], [], none) | _ => none
  dom _ _ := ()
  fdom _ _ := ()
  leaf _ := false
  len _ := 2
  st := stOf
  rt _ _ | .com r => some r | _ => none
  ht _ _ := 1
  kn _ _ _ m := (kidsIn m).map fun k => (k.1, k.2.1, k.2.2.1)
  pd _ _ _ := none
  mix _ _ := default
  fh _ ms := (ms.flatMap kidsIn).map (·.2.2.2)
  qs _ t := [(1, 0, [bOf t])]
  dec i t cols v0 h := t.head?.map (·.2) = some default ∨ (∀ c ∈ cols, c.bodd = bOf t ∧ c = h) ∧ (¬ a.cm i → v0 = h)
  xi _ t := t
  ev R _ := R
  claims i t h := [[(i, (sOf t).rk, (sOf t).x, h)]]
  bad _ _ _ _ v := v = default
  Ext | [x, y, _] => y.2.1.2 (0, [bOf [(x.1, x.2.2)]]) | _ => 0
  accCl _ c := c
  tru l := ∀ c ∈ l, chk ⟨c.1, c.2.1, c.2.2.1⟩ c.2.2.2
  fdec _ cs _ t c := ∃ m v, t = [(m, v)]
  fbad _ _ _ _ _ := a.fb
  valid := chk
  Lam _ W := W
  frame _ := fr
  pairs _ := prs
  ok t v := v = t
  links _ := lk
  allow i l := (i = 1 ∧ l = []) ∨ i = 2 ∧ ∃ j, l = [j]
  app i w := ap a (dc w : Tb K).2.1 i
  trap _ _ := False
  isApp c := ¬ a.ln ∧ c.1 = 9
  cst := []
def S0 : Sys (T K) := mk a (fun _ => []) fun _ _ => True
def lks (w : ℕ) : List (Link (T K)) :=
  (fr w).kids.map fun c => (S0 a).link c ((run (get (prs w)) ((S0 a).ver () c)).getD default).2
/-- the rows: one level, no recursion -/
def Chk (s : Stm (T K)) (w : ℕ) : Prop := (∃ out, (mk a (lks a) fun _ _ => True).Holds (get (prs w)) s w (fr w) out) ∧
  run (get (prs w)) (ap a (dc w : Tb K).2.1 s.id ((fr w : Frame (T K)).kids.map (·.root))) = some (fr w : Frame (T K)).root
def S : Sys (T K) := mk a (lks a) (Chk a)
def b : Com (T K) := ⟨a.cm, fun i => if a.cm i then 1 else 0, fun t => ((sOf t).rk, (t.head?.map (·.2)).getD default),
  fun t => ((nth t 1).map (·.1)).getD (.bit false),
  fun _ _ U => ([false, true].filter fun s => (U (0, [s])).bodd = s).map fun s => U (0, [s]),
  fun _ _ W l => ((0, [W.bodd]), W) ∈ l, fun _ t W => W.bodd = bOf t⟩

variable {a} {l l' : ℕ → List (Link (T K))} {c c' : Stm (T K) → ℕ → Prop} {B B' : Cell K → Option K}
theorem dc_cd (t : Tb K) : dc (cd t) = t := by
  rw [dc, cd, Nat.mul_div_cancel_left _ (by omega)]
  exact Function.leftInverse_invFun (exists_injective_nat (Tb K)).choose_spec t
theorem chain_eq (k d ms) : (mk a l c).chain k d ms = (mk a l' c').chain k d ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [chain, ih]; rfl
theorem path_eq (k d x bs ss) : (mk a l c).path k d x bs ss = (mk a l' c').path k d x bs ss := by
  induction bs generalizing ss with
  | nil => rfl
  | cons b bs ih => cases ss with
    | nil => rfl
    | cons s ss => simp only [path, ih]; rfl
/-- V° does not depend on the matrix -/
theorem ver_eq (κ u) : (mk a l c).ver κ u = (mk a l' c').ver κ u := by
  have : ∀ k d, (mk a l c).opn k d u = (mk a l' c').opn k d u := fun k d => funext fun q => by
    simp only [opn, path_eq (l := l) (c := c) (l' := l') (c' := c')]; rfl
  simp only [ver, chain_eq (l := l) (c := c) (l' := l') (c' := c'), this]; rfl
theorem fold_eq (i rk w ks out) : (mk a l c).fold i rk w ks out = (mk a l' c').fold i rk w ks out := by
  have h1 : ∀ d ms, (mk a l c).named d ms = (mk a l' c').named d ms := fun d ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [named, ih]; rfl
  have h2 : ∀ d y π ms, (mk a l c).pads d y π ms = (mk a l' c').pads d y π ms := fun d y π ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [pads, ih]; rfl
  simp only [Sys.fold, chain_eq (l := l) (c := c) (l' := l') (c' := c'), h1, h2]; rfl
theorem pass {s lam t v0 h} (P : (S a : Sys (T K)).Pass s lam t v0 h) : ∃ x y z, t = [x, y, z] ∧
    (y.2.1.2 (0, [bOf [(x.1, x.2.2)]]) : ℕ).bodd = bOf [(x.1, x.2.2)] ∧ y.2.1.2 (0, [bOf [(x.1, x.2.2)]]) = h ∧
    (¬ a.cm s.id → v0 = h) ∧ Chk a s h ∧ bOf (clear t) = bOf [(x.1, x.2.2)] := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := P
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 p1
  have q : bOf [(x.1, x.2.2), (y.1, y.2.2), (z.1, z.2.2)] = bOf [(x.1, x.2.2)] := by cases x.1 <;> rfl
  have n : x.2.2 ≠ default := p5.1
  have p4 : Chk a ⟨s.id, (stOf z.1).1.rk, (stOf z.1).1.x⟩ h := p4 _ List.mem_cons_self _ List.mem_cons_self
  simp [S, mk, clear, sOf, nth, q, n] at p2 p3
  rw [p2] at p4
  exact ⟨x, y, z, rfl, p3.1.1, p3.1.2, p3.2, p4, q⟩
/-- only HFold uses fb -/
theorem sound (fb : a.fb) : (S a : Sys (T K)).SoundBoth (b a) where
  noclaim _ _ _ e := nomatch e
  HFold i rk t ks acc _ _ d tr n x hx := by
       obtain ⟨m, v, e⟩ := d
       rcases t with _ | ⟨r, _ | _⟩ <;> simp [clear] at e
       exact (n.1 fb).elim
  HGates O s W _ v t := by
    have m : ∀ c v, get (prs W) c = some v → on O (prs W) c = some v := fun c v e => by
      have := get_mem e
      rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
    obtain ⟨⟨out, h⟩, x⟩ := v
    exact ⟨⟨out, run_mono m h.head, h.leaf, h.allow, fun x hx => ⟨(h.kid x hx).1,
      run_mono m ((congrArg _ (ver_eq ..)).trans (h.kid x hx).2)⟩, h.links,
      fun n => run_mono m ((congrArg _ (fold_eq ..)).trans (h.fold n))⟩, .inl (run_mono m x)⟩
  norec i R q hq e := by
    have := (List.mem_filter.1 hq).2
    rw [← Option.some.inj e] at this; simp at this
  an i := by simp only [b, S, mk]; split_ifs <;> simp [*]
  HHashed s lam R t v0 h n P e v := by
    obtain ⟨x, y, z, rfl, -, p2, p3, p4, -⟩ := pass P
    have e : (S a : Sys (T K)).Ext [x, y, z] = h := p2
    rw [e]; exact ⟨p4, (p3 n).symm.trans v⟩
  HCommitted s lam t v0 h n P r e := by
    obtain ⟨x, y, z, rfl, p1, p2, -, p4, q⟩ := pass P
    have e2 : (S a : Sys (T K)).Ext [x, y, z] = h := p2
    have n' : a.cm s.id := n
    obtain rfl : y = r := by simpa [b, n', nth] using e
    rw [e2]
    refine ⟨p4, ⟨h, ?_, rfl⟩, fun W m sp => ?_⟩
    · simp only [b, List.mem_map, List.mem_filter]
      exact ⟨_, ⟨by cases bOf [(x.1, x.2.2)] <;> simp, by simpa using p1⟩, p2⟩
    · simp only [b, List.mem_map, List.mem_filter] at m
      obtain ⟨s', ⟨-, m⟩, rfl⟩ := m
      have sp : (y.2.1.2 (0, [s']) : ℕ).bodd = bOf (clear [x, y, z]) := sp
      have : s' = bOf [(x.1, x.2.2)] := (of_decide_eq_true m).symm.trans (sp.trans q)
      subst this; exact p2
  code i m W l U x e := by
    have := e _ x
    simp only [b, List.mem_map, List.mem_filter]
    exact ⟨W.bodd, ⟨by cases W.bodd <;> simp, by simp_all⟩, this⟩
  tag i t x a y e := by simp_all [b, S, mk, sOf]
  am i t n x e := by simp_all [b, S, mk]
def un : Cell K → Ent (T K)
  | (0, [n], [p], some m) => .step (.inl ()) n p m | (1, [n], [p], some m) => .step (.inr ()) n p m
  | (2, _, ps, _) => .root () ps | (3, [i], [l, r], _) => .node () i l r | (4, [c], _) => .leaf () c
  | (5, [i, rk], [r], some (.acc c)) => .hdr i rk () r c | (6, [i, R], _) => .rcd i R | _ => .fc ()
theorem un_cell {e x} (y : (S a : Sys (T K)).cell e = some x) : un x = e := by
  cases e with
  | step d => cases d <;> cases y <;> rfl
  | root => change (if _ then _ else _) = _ at y; split_ifs at y; cases y; rfl
  | _ => cases y <;> rfl
theorem keys {D} : (S a : Sys (T K)).Keys D where
  inj e e' x y y' := (un_cell y).symm.trans (un_cell y')
  key _ := rfl
  cst := List.nil_subset _
theorem rare (fb : ¬ a.fb) : (S a : Sys (T K)).RareRows id (1 / Fintype.card K) (fun _ => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 := by
  have x : ∀ g : K, dens (fun v : K => v = g) ≤ 1 / Fintype.card K := fun g => by
    unfold dens; gcongr; exact_mod_cast Finset.card_le_one.2 (by simp)
  refine ⟨x, x, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ => False.elim,
    fun _ _ _ _ => x _, fun _ _ _ _ => (dens_false fun _ => fb).trans_le (by positivity), fun k d ps c e => ?_, fun _ _ _ m => ?_, by simp⟩
  · simp [S, mk] at e; omega
  · cases m <;> simp [S, mk, kidsIn]
theorem two (i m U) : ((b a : Com (T K)).cand i m U).length ≤ 2 := by
  simp only [b, List.length_map]; exact List.length_filter_le _ _
theorem adds8 : (S a : Sys (T K)).Adds 8 := adds fun _ _ => le_of_eq rfl
theorem light_noapp (h : a.ln) (x) : ¬ (S a : Sys (T K)).isApp x := fun y => y.1 h
end LazyTwins.FoldNeeded
namespace LazyTwins
section
variable {T : Ty} {S : Sys T} {b : Com T} {B : T.C → Option T.V} {X : Log (Link T) (Rcd T)} {C V α β : Type}
/-- every stored record passes its visit -/
def Sys.FiledFold (S : Sys T) (b : Com T) (B : T.C → Option T.V) (X : Log (Link T) (Rcd T)) : Prop := ∀ x ∈ X,
  run B (S.fit b x.1 x.2) = some () ∧ S.Opened B x.1.id (S.gw x.1.id x.2) ∧
    ∀ l ∈ S.links x.1.id (S.gw x.1.id x.2), ∃ y, (l, y) ∈ X
theorem Sys.visitFold_ok (h : S.FiledFold b B X) (A ls) (m : ∀ l ∈ ls, ∃ y, (l, y) ∈ X) :
    ∃ A', run B (S.visitBoth b (get X) A ls) = some A' := by
  induction A, ls using S.visitBoth_ind b with
  | nil A => exact ⟨A, by rw [Sys.visitBoth]; rfl⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨⟨y, m1⟩, m2⟩ := List.forall_mem_cons.1 m
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 fun e => get_none e y m1
    obtain ⟨a1, a2, a3⟩ := h _ (get_mem e)
    by_cases q : b.key l ∈ A
    · obtain ⟨A', r⟩ := ih1 _ q fun j n => (List.mem_append.1 n).elim (a3 j) (m2 j)
      exact ⟨A', Sys.visitBoth_cons.2 ⟨x, e, a1, by rw [if_pos q]; exact ⟨a2, r⟩⟩⟩
    · obtain ⟨A', r⟩ := ih2 m2
      exact ⟨A', Sys.visitBoth_cons.2 ⟨x, e, a1, by rwa [if_neg q]⟩⟩
/-- **Completeness of TV**, for any answers -/
theorem Sys.accFold_ok {D u o y} (h : S.FiledFold b (get D) X) (a : S.Semi D u o) (m : (S.link u o.2, y) ∈ X) : S.AccBoth b D u :=
  let ⟨A', r⟩ := Sys.visitFold_ok h _ [S.link u o.2] fun _ e => List.mem_singleton.1 e ▸ ⟨y, m⟩
  ⟨∅, X, _, .nil, run_bind_some.2 ⟨o, a.1, run_bind_some.2 ⟨(), run_test.2 a.2, run_bind_some.2 ⟨A', r, rfl⟩⟩⟩⟩
/-- never refuses, at most n calls -/
inductive TotFold : Prog C V α → ℕ → Prop
  | ret {a n} : TotFold (.ret a) n
  | call {c k n} : (∀ v, TotFold (k v) n) → TotFold (.call c k) (n + 1)
theorem TotFold.bind {P : Prog C V α} {f : α → Prog C V β} {n m} (a : TotFold P n) (c : ∀ x j, TotFold (f x) (j + m)) (j) :
    TotFold (P.bind f) (j + (m + n)) := by
  induction a with
  | @ret x n => exact (by omega : j + n + m = j + (m + n)) ▸ c x _
  | call _ ih => exact .call ih
theorem TotFold.ends {P : Prog C V α} {n D r E} (a : TotFold P n) (x : Ends P D r E) : r.isSome ∧ E.length ≤ D.length + n := by
  induction a generalizing D with
  | ret => cases x; simp
  | call _ ih =>
    cases x with
    | old _ y => exact (ih _ y).imp_right (by omega)
    | new _ y => exact (ih _ y).imp_right (by simp only [List.length_cons]; omega)
theorem get_ofFold {B : C → Option V} {l : Log C V} (h : ∀ p ∈ l, B p.1 = some p.2) {p} (m : p ∈ l) : get l p.1 = some p.2 := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 fun e => get_none e p.2 m
  rw [e, ← h _ m, h _ (get_mem e)]
end

namespace FoldNeeded
open Sys
variable {K : Type} [Fintype K] [Inhabited K] (a : Par K)
structure St (K : Type) where
  (k : Kd K) (o : K × Ct (T K)) (w : ℕ) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K)))
def prove (i : ℕ) (r h : K) (ac : List (C0 K)) (w : ℕ) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  .call (6, [i, w], [], none) fun lam => .call (4, [w], [], none) fun v1 => .call (4, [1], [], none) fun sb =>
  .call (3, [0], [v1, sb], none) fun g => .call (2, [], [g, default], none) fun rt =>
  .call (0, [0], [default], some (.one i 0 (.inl h) lam)) fun v4 => .call (0, [1], [v4], some (.com rt)) fun v5 =>
  .call (0, [2], [v5], some (.bit false)) fun v6 =>
  let t : Ct (T K) := [(.bit false, v6), (.com rt, v5), (.one i 0 (.inl h) lam, v4)]
  .ret ⟨⟨i, r, lam, h, rt, g, sb, w, w, w, false, ac⟩, (v6, t), w, ((4, [w], [], none), v1) :: ((3, [0], [v1, sb], none), g) ::
    ((2, [], [g, default], none), rt) :: ((0, [0], [default], some (.one i 0 (.inl h) lam)), v4) ::
    ((0, [1], [v4], some (.com rt)), v5) :: ((0, [2], [v5], some (.bit false)), v6) :: [((5, [i, 0], [r], some (.acc ac)), h)],
    (⟨i, lam, t, w⟩, if a.cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) :: X⟩
def accOf (ks : List (St K)) : List (C0 K) := []
/-- a node lists its own calls only: the child's verifier, fold, header, application -/
def grow (i : ℕ) (r y : K) (ks : List (St K)) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  let fm : Msg K := .fld (ks.map fun s => (s.k.id, 0, s.o.1, s.k.hint))
  .call (1, [0], [default], some fm) fun f => .call (5, [i, 0], [r], some (.acc (accOf ks))) fun h =>
  let cl := ((5, [i, 0], [r], some (.acc (accOf ks))), h) :: ((1, [0], [default], some fm), f) :: cl
  prove a i r h (accOf ks) (cd (r, y, accOf ks, ks.map (·.k), [fm], cl)) cl X
def hon (y : K) : ℕ → P (T K) (St K)
  | 0 => .call (9, [], [y], none) fun r => grow a 1 (if a.ln then a.F y else r) y [] (if a.ln then [] else [((9, [], [y], none), r)]) []
  | n + 1 => (hon y n).bind fun s => grow a 2 s.k.root y [s] s.cl s.X
def Inv (B : Cell K → Option K) (s : St K) : Prop := (∀ p ∈ s.cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6) ∧
  run (get s.cl) ((S a).ver () (nd s.k)) = some s.o ∧ (S a).FiledFold (b a) B s.X ∧
  (∃ y, ((S a).link (nd s.k) s.o.2, y) ∈ s.X ∧ (S a).gw s.k.id y = s.w) ∧ s.k.acc = []
def Down (D : L (T K)) : ℕ → Node (T K) → Prop
  | 0, _ => True
  | n + 1, u => ∃ c, (S a).Child D u c ∧ Down D n c
variable {a} {B : Cell K → Option K} {D : L (T K)}
theorem ver_nd {k o} : run B ((S a).ver () (nd k)) = some o ↔ B (5, [k.id, 0], [k.root], some (.acc k.acc)) = some k.h ∧
    ∃ v1 v4 v5 v6, B (4, [k.col], [], none) = some v1 ∧
    B (3, [0], [if k.s then k.sib else v1, if k.s then v1 else k.sib], none) = some k.g ∧
    B (2, [], [k.g, default], none) = some k.rt ∧ B (0, [0], [default], some (.one k.id 0 (.inl k.h) k.lam)) = some v4 ∧
    B (0, [1], [v4], some (.com k.rt)) = some v5 ∧ B (0, [2], [v5], some (.bit k.s)) = some v6 ∧
    (v6 = default ∨ (k.col.bodd = k.s ∧ k.col = k.hint) ∧ (¬ a.cm k.id → k.v0 = k.hint)) ∧
    o = (v6, [(.bit k.s, v6), (.com k.rt, v5), (.one k.id 0 (.inl k.h) k.lam, v4)]) := by
  simp only [ver, run_bind_some, run_test, run_each]
  simp [key, stm, chain, opn, ask, S, mk, nd, stOf, nth, Option.bind_eq_some_iff, -Sum.exists]
  rintro -
  constructor
  · rintro ⟨v6, v4, v5, ⟨⟨a2, a3⟩, a4⟩, ⟨a5, a6⟩, a7, rfl⟩
    simp [bOf, path, ask, Option.bind_eq_some_iff] at a6
    obtain ⟨v1, a6, a8⟩ := a6
    exact ⟨v1, a6, a8, a5, _, a2, _, a3, _, a4, by simpa [sOf, stOf, bOf] using a7, rfl⟩
  · rintro ⟨v1, a6, a8, a5, _, a2, _, a3, _, a4, a7, rfl⟩
    exact ⟨_, _, _, ⟨⟨a2, a3⟩, a4⟩, ⟨a5, by simp [bOf, path, ask, a6]; exact a8⟩, by simpa [sOf, stOf, bOf] using a7, rfl⟩
theorem chk_ok {i r y h f ac} {ks : List (St K)} {cl : L (T K)} (c6 : ∀ p ∈ cl, p.1.1 ≠ 6) (ln : ks.length ≤ 1)
    (hk : ∀ s ∈ ks, run (get cl) ((S a).ver () (nd s.k)) = some s.o) (al : (S a : Sys (T K)).allow i (ks.map (·.k.id)))
    (ha : run (get cl) (ap a y i (ks.map (·.k.root))) = some r) (hh : get cl (5, [i, 0], [r], some (.acc ac)) = some h)
    {fm} (e : fm = Msg.fld (ks.map fun s => (s.k.id, 0, s.o.1, s.k.hint))) (hf : get cl (1, [0], [default], some fm) = some f)
    (hac : f = default ∨ ac = accOf ks)
    {w} (ew : w = cd (r, y, ac, ks.map (·.k), [fm], cl)) : Chk a ⟨i, 0, .inl h⟩ w ∧ prs w = cl ∧
      lks a w = ks.map (fun s => (S a).link (nd s.k) s.o.2) ∧ (fr w).kids = ks.map fun s => nd s.k := by
  have p : prs w = cl := by rw [ew, prs, dc_cd]; exact List.filter_eq_self.2 (by simpa using c6)
  have q : fr w = ⟨(), r, ac, ks.map fun s => nd s.k, [fm], (), ()⟩ := by rw [ew, fr, dc_cd, List.map_map]; rfl
  have wk : ∀ s ∈ ks, ∀ l c, run (get cl) ((mk a l c).ver () (nd s.k)) = some s.o := fun s m l c =>
    (congrArg _ (ver_eq ..)).trans (hk s m)
  have o : ∀ s ∈ ks, (run (get cl) ((S0 a).ver () (nd s.k))).getD default = s.o := fun s m => by
    rw [S0, wk s m]; rfl
  refine ⟨⟨⟨fun c => (run (get cl) ((S0 a).ver () c)).getD default, ?_⟩, ?_⟩, p, ?_, by rw [q]⟩
  · refine ⟨?_, nofun, ?_, ?_, p ▸ rfl, ?_⟩ <;> simp only [p, q]
    · simp [stm, mk, ask, hh]
    · rw [List.map_map]; exact al
    · intro c m'
      obtain ⟨s, m, rfl⟩ := List.mem_map.1 m'
      exact ⟨le_rfl, by rw [o s m]; exact wk s m _ _⟩
    · rcases ks with _ | ⟨s, _ | _⟩
      · simp
      · have := o s List.mem_cons_self
        obtain ⟨-, v1, v4, v5, v6, -, -, -, -, -, -, -, so⟩ := ver_nd.1 (hk s List.mem_cons_self)
        rw [List.filter_eq_self.2 (by simp [mk, nd])]
        simp only [Sys.fold, List.map_cons, List.map_nil, this] at e ⊢
        simp [key, chain, pads, ask, named, mk, hf]
        simp [e, kidsIn, nd]
      · simp at ln
  · rw [p, q, List.map_map]
    have : (dc w : Tb K).2.1 = y := by rw [ew, dc_cd]
    rw [this]; exact ha
  · rw [lks, p, q, List.map_map]
    exact List.map_congr_left fun s m => by simp only [Function.comp, o s m]; rfl
theorem grow_ok {i r y ks cl X s'} (x : run B (grow a i r y ks cl X) = some s') (c6 : ∀ p ∈ cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6)
    (ln : ks.length ≤ 1) (hk : ∀ s ∈ ks, Inv a B s ∧ s.cl ⊆ cl ∧ s.X = X) (F : (S a).FiledFold (b a) B X)
    (al : (S a : Sys (T K)).allow i (ks.map (·.k.id))) (ha : run (get cl) (ap a y i (ks.map (·.k.root))) = some r) :
    Inv a B s' ∧ s'.k.root = r ∧ Chk a ⟨s'.k.id, 0, .inl s'.k.h⟩ s'.k.hint := by
  simp only [grow, run_call, Option.bind_eq_some_iff] at x
  obtain ⟨f, hf, h, hh, x⟩ := x
  generalize e : Msg.fld _ = fm at x hf
  generalize ec : _ :: _ :: cl = cl1 at x
  generalize ew : cd (K := K) _ = w at x
  obtain ⟨lam, h0, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v1, h1, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨sb, h2, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨g, h3, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨rt, h4, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v4, h5, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v5, h6, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v6, h7, x⟩ := Option.bind_eq_some_iff.1 x
  cases x
  have c1 : ∀ p ∈ cl1, B p.1 = some p.2 ∧ p.1.1 ≠ 6 := by simpa [← ec, hf, hh] using c6
  have up : ∀ {l : L (T K)}, l ⊆ cl → ∀ c v, get l c = some v → get cl1 c = some v := fun s c v e =>
    get_ofFold (fun p m => (c1 p m).1) (p := (c, v)) (ec ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s (get_mem e))))
  obtain ⟨k1, k2, k3, k4⟩ := chk_ok (h := h) (f := f) (fun p m => (c1 p m).2) ln
    (fun s m => run_mono (up (hk s m).2.1) (hk s m).1.2.1) al (run_mono (up fun _ => id) ha)
    (by simp [← ec, LazyTwins.get]) e.symm (by simp [← ec, LazyTwins.get]) (.inr rfl) ew.symm
  have wb : w.bodd = false := by simp [← ew, cd]
  have gw : (S a : Sys (T K)).gw i (if a.cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) = w := by
    split_ifs <;> rfl
  refine ⟨⟨by simp [h1, h3, h4, h5, h6, h7, hh], ver_nd.2 ⟨?_, v1, v4, v5, v6, ?_⟩, ?_, ⟨_, List.mem_cons_self, gw⟩, rfl⟩, rfl, k1⟩
  · simp [LazyTwins.get]
  · simp +contextual [LazyTwins.get, wb]
  · refine List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_⟩, fun x m => ⟨(F x m).1, (F x m).2.1, fun l n =>
      ((F x m).2.2 l n).imp fun _ => List.mem_cons_of_mem _⟩⟩ <;> simp only [gw]
    · by_cases z : a.cm i
      · rw [if_pos z]
        simp [fit, each, col, down, ask, b, S, mk, z, wb, bOf, nth, h1, h3, h4, test]
      · rw [if_neg z]
        simp [fit, ask, b, S, mk, z, h0, test]
    · exact fun q m => ⟨q.2, (c1 q (k2 ▸ m)).1, rfl⟩
    · intro l m'
      obtain ⟨s, m, rfl⟩ := List.mem_map.1 (k3 ▸ show l ∈ lks a w from m')
      obtain ⟨⟨-, -, -, ⟨y, j, -⟩, -⟩, -, rfl⟩ := hk s m
      exact ⟨y, List.mem_cons_of_mem _ j⟩
/-- the cheat: a payment on the root r with an empty table, then one re-mask that drops its claim -/
def cheat (a : Par K) (r : K) : P (T K) (St K) := .call (5, [1, 0], [r], some (.acc [])) fun h =>
  (prove a 1 r h [] (cd (r, r, [], [], [], [])) [] []).bind fun s => grow a 2 r r [s] s.cl s.X
theorem cheat_ok {r s} (x : run (get D) (cheat a r) = some s) : s.k.root = r ∧ (S a).AccBoth (b a) D (nd s.k) := by
  obtain ⟨h, hh, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨s0, x, x'⟩ := run_bind_some.1 x
  have i0 : Inv a (get D) s0 ∧ s0.k.root = r := by
    generalize ew : cd (K := K) _ = w at x
    obtain ⟨lam, h0, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨v1, h1, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨sb, h2, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨g, h3, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨rt, h4, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨v4, h5, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨v5, h6, x⟩ := Option.bind_eq_some_iff.1 x
    obtain ⟨v6, h7, x⟩ := Option.bind_eq_some_iff.1 x
    cases x
    have wb : w.bodd = false := by simp [← ew, cd]
    have gw : (S a : Sys (T K)).gw 1 (if a.cm 1 then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) = w := by
      split_ifs <;> rfl
    have k2 : (prs w : L (T K)) = [] := by rw [← ew, prs, dc_cd]; rfl
    have k3 : lks a w = [] := by rw [← ew, lks, fr, dc_cd]; rfl
    refine ⟨⟨by simp [h1, h3, h4, h5, h6, h7, hh], ver_nd.2 ⟨?_, v1, v4, v5, v6, ?_⟩, ?_, ⟨_, List.mem_cons_self, gw⟩, rfl⟩, rfl⟩
    · simp [LazyTwins.get]
    · simp +contextual [LazyTwins.get, wb]
    · refine List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_⟩, nofun⟩ <;> simp only [gw]
      · by_cases z : a.cm 1
        · rw [if_pos z]
          simp [fit, each, col, down, ask, b, S, mk, z, wb, bOf, nth, h1, h3, h4, test]
        · rw [if_neg z]
          simp [fit, ask, b, S, mk, z, h0, test]
      · exact fun q m => nomatch (k2 ▸ m : q ∈ [])
      · exact fun l m => nomatch (k3 ▸ (show l ∈ lks a w from m) : l ∈ [])
  obtain ⟨i0, r0⟩ := i0
  obtain ⟨i, z, q⟩ := grow_ok x' i0.1 (by simp) (by simp [i0]) i0.2.2.1 (.inr ⟨rfl, _, rfl⟩) (by simp [ap, r0])
  obtain ⟨y, m, -⟩ := i.2.2.2.1
  obtain ⟨-, v1, v4, v5, v6, -, -, -, -, -, -, -, so⟩ := ver_nd.1 i.2.1
  refine ⟨z, accFold_ok i.2.2.1 ⟨run_mono (fun c v e => (i.1 _ (get_mem e)).1) i.2.1, fun c m y n => ?_, fun _ y n => ?_⟩ m⟩
  · obtain rfl := List.mem_singleton.1 m
    obtain rfl := List.mem_singleton.1 n
    simpa [so, sOf, stOf, nd] using q
  · exact nomatch (i.2.2.2.2 ▸ n : y ∈ [])
theorem cheat_tot (r) : TotFold (cheat a r : P (T K) _) 19 := by
  have g : ∀ i r y ks cl X j, TotFold (grow a i r y ks cl X : P (T K) _) (j + 10) := fun _ _ _ _ _ _ _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  have p : ∀ i r h c w cl X, TotFold (prove a i r h c w cl X : P (T K) _) 8 := fun _ _ _ _ _ _ _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  exact .call fun _ => (p _ _ _ _ _ _ _).bind (m := 10) (fun _ j => g _ _ _ _ _ _ j) 0
/-- the end has content: light twins, an unfolded root is a value of the code F -/
theorem unf_light (h : a.ln) {u} (x : (S a).UnfBoth (b a) D u) : ∃ y, a.F y = u.root := by
  induction x with
  | @mk u W z f _ ih =>
    have x : run _ (ap a _ u.id _) = _ := f.app
    unfold ap at x
    split at x
    · rw [if_pos h] at x; exact ⟨_, Option.some.inj x⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      exact Option.some.inj x ▸ ih c m
    · cases x
/-- **HFold (or the event at folds) cannot be dropped**: 19 calls end, with chance at least 1 - (κ(19) + 2·19/|K|), on a log with no event where TVBoth accepts an object that does not unfold. Either binding. -/
theorem needs_HFold (ln : a.ln) (fb : ¬ a.fb) {r} (n : ∀ y, a.F y ≠ r) :
    1 - (kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 19 + (2 : ℕ) * (19 : ℕ) * (1 / Fintype.card K)) ≤
    pr (cheat a r : P (T K) _) [] fun E => Free ((S a).EvBoth (b a)) E ∧ ∃ u, (S a).AccBoth (b a) E u ∧ ¬ (S a).UnfBoth (b a) E u := by
  refine le_trans ?_ (pr_mono (E := Free ((S a).EvBoth (b a))) fun o E e f => ⟨f, ?_⟩)
  · have := eventBoth_le (P := cheat a r) (D0 := []) (Q := 19) (rare (K := K) (a := a) fb) (two (a := a)) trivial fun r E x D s _ =>
      (List.countP_le_length.trans s.length_le).trans (by simpa using ((cheat_tot _).ends x).2)
    rw [pr_not] at this
    linarith
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 ((cheat_tot r).ends e).1
    obtain ⟨z, c⟩ := cheat_ok e.ran
    exact ⟨_, c, fun u => let ⟨y, h⟩ := unf_light ln u; n y (h.trans z)⟩
end FoldNeeded
end LazyTwins
#print axioms LazyTwins.FoldNeeded.needs_HFold
#print axioms LazyTwins.FoldNeeded.sound
