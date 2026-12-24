import Twins.HistoryLastStep
import Twins.VerifierCells
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveCountable
/-! An instance of SoundBoth for all four twins at once.
cm: committed ids; ln: light (applications are the fixed function F, no app cell).
V° reads no matrix: 'table w satisfies circuit i at x' is a deferred claim, carried by the fold to one decider.
Proof and fold each have a lucky coin that passes anything. Rows check one level. A payment holds a history proof in a format: three steps, λ in the second, a record with one gate, visited by TV (full twins). Not succinct. -/
open Classical
noncomputable section
namespace LazyTwins.JointSetup
open Sys
abbrev C0 (K : Type) := ℕ × ℕ × (K ⊕ K) × ℕ
inductive Msg (K : Type) | one (i rk : ℕ) (x : K ⊕ K) (lam : K) | com (r : K) | bit (s : Bool) | fld (l : List (ℕ × ℕ × K × ℕ)) | acc (a : List (C0 K))
  deriving Countable
abbrev Cell (K : Type) := ℕ × List ℕ × List K × Option (Msg K)
structure Kd (K : Type) where (id : ℕ) (root lam h rt g sib : K) (col hint v0 : ℕ) (s : Bool) (acc : List (C0 K))
  deriving Countable
structure Y (K : Type) where (x c g0 g1 s0 lam s1 : K) (R : ℕ)
  deriving Countable
instance {K} [Inhabited K] : Inhabited (Y K) := ⟨⟨default, default, default, default, default, default, default, 0⟩⟩
abbrev Tb (K : Type) := K × Y K × List (C0 K) × List (Kd K) × List (Msg K) × List (Cell K × K)
abbrev T (K : Type) : Ty :=
  { C := Cell K, V := K, G := K, Key := Unit, Id := ℕ, PD := Unit, FD := Unit, M := Msg K, Col := ℕ, Root := K,
    Acc := List (C0 K), Rec := ℕ, Y := Unit, Pad := Unit, F := ℕ, Pt := List (Msg K × K), H := ℕ, Cl := List (C0 K),
    W := ℕ, Tst := K }
structure Par (K : Type) where (cm : ℕ → Prop) (ln : Prop) (F Hh : K → K)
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
def ap (y : Y K) : ℕ → List K → P (T K) K
  | 1, [] => if a.ln then .ret (a.F y.1) else .call (9, [], [y.1], none) .ret | 2, [r] => .ret r | _, _ => .fail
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
  dec i t cols v0 h := i ≠ 0 ∧ (t.head?.map (·.2) = some default ∨ (∀ c ∈ cols, c.bodd = bOf t ∧ c = h) ∧ (¬ a.cm i → v0 = h))
  xi _ t := t
  ev R _ := R
  claims i t h := [[(i, (sOf t).rk, (sOf t).x, h)]]
  bad _ _ _ _ v := v = default
  Ext | [x, y, _] => y.2.1.2 (0, [bOf [(x.1, x.2.2)]]) | _ => 0
  accCl _ c := c
  tru l := ∀ c ∈ l, chk ⟨c.1, c.2.1, c.2.2.1⟩ c.2.2.2
  fdec _ cs _ t c := ∃ m v, t = [(m, v)] ∧ (v = default ∨ c = cs.flatten)
  fbad _ _ _ _ v := v = default
  valid := chk
  Lam _ W := W
  frame _ := fr
  pairs _ := prs
  ok t v := v = t
  links i R := if i = 0 then [] else lk R
  allow i l := (i = 1 ∧ l = []) ∨ i = 2 ∧ ∃ j, l = [j]
  app i w := ap a (dc w : Tb K).2.1 i
  trap _ _ := False
  isApp c := ¬ a.ln ∧ c.1 = 9
  cst := []
def S0 : Sys (T K) := mk a (fun _ => []) fun _ _ => True
def lks (w : ℕ) : List (Link (T K)) :=
  (fr w).kids.map fun c => (S0 a).link c ((run (get (prs w)) ((S0 a).ver () c)).getD default).2
def HOK (B : Cell K → Option K) (y : Y K) (v : K) : Prop := B (7, [0], [y.c, y.c], none) = some y.g0 ∧
  B (7, [1], [y.g0, default], none) = some y.g1 ∧ B (7, [2], [default, y.x], none) = some y.s0 ∧
  B (7, [3], [y.s0, y.lam], none) = some y.s1 ∧ B (7, [4], [y.s1, y.g1], none) = some v ∧
  (v = default ∨ prs y.R = [((9, [1], [y.c], none), y.x)])
/-- the rows: one level, no recursion -/
def Chk (s : Stm (T K)) (w : ℕ) : Prop := (∃ out, (mk a (lks a) fun _ _ => True).Holds (get (prs w)) s w (fr w) out) ∧
  run (get (prs w)) (ap a (dc w : Tb K).2.1 s.id ((fr w : Frame (T K)).kids.map (·.root))) = some (fr w : Frame (T K)).root ∧
  (s.id = 1 → ∃ v, HOK (get (prs w)) (dc w : Tb K).2.1 v)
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
  exact ⟨x, y, z, rfl, p3.2.1.1, p3.2.1.2, p3.2.2, p4, q⟩
theorem sound : (S a : Sys (T K)).SoundBoth (b a) where
  noclaim _ _ _ e := nomatch e
  HFold i rk t ks acc _ _ d tr n x hx := by
       obtain ⟨m, v, e, d⟩ := d
       rcases t with _ | ⟨r, _ | _⟩ <;> simp [clear] at e
       obtain rfl := d.resolve_left (e.2 ▸ n.1)
       exact fun y hy => tr y (List.mem_flatten.2 ⟨x, hx, hy⟩)
  HGates O s W _ v t := by
    have m : ∀ c v, get (prs W) c = some v → on O (prs W) c = some v := fun c v e => by
      have := get_mem e
      rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
    obtain ⟨⟨out, h⟩, x⟩ := v
    exact ⟨⟨out, run_mono m h.head, h.leaf, h.allow, fun x hx => ⟨(h.kid x hx).1,
      run_mono m ((congrArg _ (ver_eq ..)).trans (h.kid x hx).2)⟩, h.links,
      fun n => run_mono m ((congrArg _ (fold_eq ..)).trans (h.fold n))⟩, .inl (run_mono m x.1)⟩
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
theorem rare : (S a : Sys (T K)).RareRows id (1 / Fintype.card K) (fun _ => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 := by
  have x : ∀ g : K, dens (fun v : K => v = g) ≤ 1 / Fintype.card K := fun g => by
    unfold dens; gcongr; exact_mod_cast Finset.card_le_one.2 (by simp)
  refine ⟨x, x, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ => False.elim,
    fun _ _ _ _ => x _, fun _ _ _ _ => x _, fun k d ps c e => ?_, fun _ _ _ m => ?_, by simp⟩
  · simp [S, mk] at e; omega
  · cases m <;> simp [S, mk, kidsIn]
theorem two (i m U) : ((b a : Com (T K)).cand i m U).length ≤ 2 := by
  simp only [b, List.length_map]; exact List.length_filter_le _ _
theorem adds8 : (S a : Sys (T K)).Adds 8 := adds fun _ _ => le_of_eq rfl
theorem light_noapp (h : a.ln) (x) : ¬ (S a : Sys (T K)).isApp x := fun y => y.1 h
abbrev U (K : Type) : HTy := ⟨ℕ, K × K, K, K, ℕ × K⟩
def hn (y : Y K) : HNode (T K) (U K) := ⟨y.x, [(y.s1, y.g1), (y.s0, y.lam), (default, y.x)], fun _ => [(y.g0, default), (y.c, y.c)], y.R⟩
def hl (y : Y K) (v : K) : Link (T K) := ⟨0, y.lam, [(.bit false, v)], y.R⟩
def H (K : Type) [Fintype K] [Inhabited K] : HSys (T K) (U K) where
  enc k b := some (7, [k], [b.1, b.2], none)
  rank := id
  wn k b j := if k = j + 1 ∧ k ≠ 2 then some b.1 else if k = 4 ∧ j = 1 then some b.2 else none
  stp n := n + 2
  len := 2
  ls := some 1
  lam b := b.2
  hid := 0
  qs _ := [(2, [1, 0])]
  colOf _ bs := (bs.getLast?.map (·.1)).getD default
  col0 := default
  dec x t cols v0 := ∃ b v b' u w c, t = [(b, v), (b', u), ((default, x), w)] ∧ cols = [c] ∧
    (v = default ∨ prs v0 = [((9, [1], [c], none), x)])
  xi t := [(.bit false, (t.head?.map (·.2)).getD default)]
  bad _ _ _ v := v = default
  Ext | [p, q, _] => (q.2.1.1.getD 0, p.2.1.2 [1, 0]) | _ => default
  valid x w := prs w.1 = [((9, [1], [w.2], none), x)]
  Lam w := w.1
  hist i w := if i = 1 then [hn (dc w : Tb K).2.1] else []
  links i w := if i = 1 then [hl (dc w : Tb K).2.1 ((get (prs w) (7, [4], [(dc w : Tb K).2.1.s1, (dc w : Tb K).2.1.g1], none)).getD default)] else []
theorem HOK.mono {y v} (m : ∀ c v, B c = some v → B' c = some v) (h : HOK B y v) : HOK B' y v :=
  ⟨m _ _ h.1, m _ _ h.2.1, m _ _ h.2.2.1, m _ _ h.2.2.2.1, m _ _ h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem ver_hn {y v} (h : HOK B y v) : run B ((H K).ver (S a) (hn y)) =
    some [((y.s1, y.g1), v), ((y.s0, y.lam), y.s1), ((default, y.x), y.s0)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp [HSys.ver, HSys.chain, HSys.down, HSys.ask, H, hn, S, mk, nth, each, test, h1, h2, h3, h4, h5, h6]
theorem soundH0 : (H K).Sound (S a) where
  inj k b k' b' c x y := by cases x; simp only [H, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at y; ext <;> simp_all
  low k b j g x := by simp only [H] at x ⊢; split_ifs at x <;> simp <;> omega
  stp _ _ e := by simpa [H] using e
  apart k b c x e := by
    cases x
    cases p : (S a : Sys (T K)).parse (7, [k], [b.1, b.2], none) with
    | none => simp only [cls, p, Option.map_none, Option.getD_none] at e; split_ifs at e
    | some y => have := un_cell (cell_parse p); subst this; simp [cls, p, un, Ent.cls] at e
  ls n e := by cases e; exact Nat.le_succ 1
  HProof x t v0 := by
    intro ct R l d r n
    obtain ⟨p, q, o, rfl⟩ := List.length_eq_three.1 l
    obtain ⟨b, v, b', u, w, c, e1, e2, e3⟩ := d
    simp [ct, H, nth] at e1 e2
    have r : q.2.1.1 = some v0 := by simpa [R, H, nth, S, mk] using r
    have := e3.resolve_left (e1.1.2 ▸ n.1)
    exact ⟨by simpa [H, r, e2] using this, fun _ => by simp [R, H, nth, r]⟩
  HGates O s W _ v t := by
    have m : ∀ c v, get (prs W) c = some v → on O (prs W) c = some v := fun c v e => by
      have := get_mem e
      rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
    by_cases i : s.id = 1
    · obtain ⟨z, h⟩ := v.2.2 i
      refine ⟨fun _ => let y := (dc W : Tb K).2.1; [((y.s1, y.g1), z), ((y.s0, y.lam), y.s1), ((default, y.x), y.s0)], fun c hc => ?_, ?_⟩
      · obtain rfl : c = hn (dc W : Tb K).2.1 := by simpa [H, i] using hc
        exact ver_hn (h.mono m)
      · simp [H, i, S, mk, HSys.link, hn, hl, nth, h.2.2.2.2.1]
    · exact ⟨fun _ => [], by simp [H, i], by simp [H, i]⟩
theorem soundH (c0 : ¬ a.cm 0) : (S a : Sys (T K)).SoundH (b a) [H K] := fun X m => by
  obtain rfl := List.mem_singleton.1 m
  refine ⟨soundH0, fun _ => ⟨fun _ m _ _ => List.mem_singleton.1 m, c0, fun R => by simp [plus, S, mk, H], fun u e B => ?_,
    fun t x e => by simp_all [b, H, S, mk]⟩⟩
  cases r : run B ((S a).ver (S a).reg u) with
  | none => rfl
  | some o =>
    simp only [ver, run_bind_some, run_test] at r
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, d, -⟩ := r
    exact (d.1 e).elim
end LazyTwins.JointSetup
namespace LazyTwins
section
variable {T : Ty} {S : Sys T} {b : Com T} {B : T.C → Option T.V} {X : Log (Link T) (Rcd T)} {C V α β : Type}
/-- every stored record passes its visit -/
def Sys.FiledSetup (S : Sys T) (b : Com T) (B : T.C → Option T.V) (X : Log (Link T) (Rcd T)) : Prop := ∀ x ∈ X,
  run B (S.fit b x.1 x.2) = some () ∧ S.Opened B x.1.id (S.gw x.1.id x.2) ∧
    ∀ l ∈ S.links x.1.id (S.gw x.1.id x.2), ∃ y, (l, y) ∈ X
theorem Sys.visitSetup_ok (h : S.FiledSetup b B X) (A ls) (m : ∀ l ∈ ls, ∃ y, (l, y) ∈ X) :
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
theorem Sys.accSetup_ok {D u o y} (h : S.FiledSetup b (get D) X) (a : S.Semi D u o) (m : (S.link u o.2, y) ∈ X) : S.AccBoth b D u :=
  let ⟨A', r⟩ := Sys.visitSetup_ok h _ [S.link u o.2] fun _ e => List.mem_singleton.1 e ▸ ⟨y, m⟩
  ⟨∅, X, _, .nil, run_bind_some.2 ⟨o, a.1, run_bind_some.2 ⟨(), run_test.2 a.2, run_bind_some.2 ⟨A', r, rfl⟩⟩⟩⟩
/-- never refuses, at most n calls -/
inductive TotSetup : Prog C V α → ℕ → Prop
  | ret {a n} : TotSetup (.ret a) n
  | call {c k n} : (∀ v, TotSetup (k v) n) → TotSetup (.call c k) (n + 1)
theorem TotSetup.bind {P : Prog C V α} {f : α → Prog C V β} {n m} (a : TotSetup P n) (c : ∀ x j, TotSetup (f x) (j + m)) (j) :
    TotSetup (P.bind f) (j + (m + n)) := by
  induction a with
  | @ret x n => exact (by omega : j + n + m = j + (m + n)) ▸ c x _
  | call _ ih => exact .call ih
theorem TotSetup.ends {P : Prog C V α} {n D r E} (a : TotSetup P n) (x : Ends P D r E) : r.isSome ∧ E.length ≤ D.length + n := by
  induction a generalizing D with
  | ret => cases x; simp
  | call _ ih =>
    cases x with
    | old _ y => exact (ih _ y).imp_right (by omega)
    | new _ y => exact (ih _ y).imp_right (by simp only [List.length_cons]; omega)
theorem get_ofSetup {B : C → Option V} {l : Log C V} (h : ∀ p ∈ l, B p.1 = some p.2) {p} (m : p ∈ l) : get l p.1 = some p.2 := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 fun e => get_none e p.2 m
  rw [e, ← h _ m, h _ (get_mem e)]
end

namespace JointSetup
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
def accOf (ks : List (St K)) : List (C0 K) := ks.flatMap fun s => s.k.acc ++ [(s.k.id, 0, .inl s.k.h, s.k.hint)]
/-- a node lists its own calls only: the child's verifier, fold, header, application -/
def grow (i : ℕ) (r : K) (y : Y K) (ks : List (St K)) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  let fm : Msg K := .fld (ks.map fun s => (s.k.id, 0, s.o.1, s.k.hint))
  .call (1, [0], [default], some fm) fun f => .call (5, [i, 0], [r], some (.acc (accOf ks))) fun h =>
  let cl := ((5, [i, 0], [r], some (.acc (accOf ks))), h) :: ((1, [0], [default], some fm), f) :: cl
  prove a i r h (accOf ks) (cd (r, y, accOf ks, ks.map (·.k), [fm], cl)) cl X
def hon (c : K) : ℕ → P (T K) (St K)
  | 0 => .call (9, [1], [c], none) fun x => let R := cd (x, default, [], [], [], [((9, [1], [c], none), x)])
      .call (6, [0, R], [], none) fun lam => .call (7, [0], [c, c], none) fun g0 => .call (7, [1], [g0, default], none) fun g1 =>
      .call (7, [2], [default, x], none) fun s0 => .call (7, [3], [s0, lam], none) fun s1 => .call (7, [4], [s1, g1], none) fun v =>
      .call (9, [], [x], none) fun r =>
      grow a 1 r ⟨x, c, g0, g1, s0, lam, s1, R⟩ [] [((7, [0], [c, c], none), g0), ((7, [1], [g0, default], none), g1),
        ((7, [2], [default, x], none), s0), ((7, [3], [s0, lam], none), s1), ((7, [4], [s1, g1], none), v), ((9, [], [x], none), r)]
        [(hl ⟨x, c, g0, g1, s0, lam, s1, R⟩ v, .inl R)]
  | n + 1 => (hon c n).bind fun s => grow a 2 s.k.root default [s] s.cl s.X
def Fd (B : Cell K → Option K) (X : Log (Link (T K)) (Rcd (T K))) : Prop := ∀ x ∈ X,
  run B ((S a).fit (b a) x.1 x.2) = some () ∧ (S a).Opened B x.1.id ((S a).gw x.1.id x.2) ∧
    ∀ l ∈ ((S a).plus [H K]).links x.1.id ((S a).gw x.1.id x.2), ∃ y, (l, y) ∈ X
def Inv (B : Cell K → Option K) (s : St K) : Prop := (∀ p ∈ s.cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6) ∧
  run (get s.cl) ((S a).ver () (nd s.k)) = some s.o ∧ Fd a B s.X ∧
  (∃ y, ((S a).link (nd s.k) s.o.2, y) ∈ s.X ∧ (S a).gw s.k.id y = s.w) ∧ (S a).tru (accOf [s])
def Down (D : L (T K)) : ℕ → Node (T K) → Prop
  | 0, _ => True
  | n + 1, u => ∃ c, (S a).Child D u c ∧ Down D n c
variable {a} {B : Cell K → Option K} {D : L (T K)}
theorem ver_nd {k o} : run B ((S a).ver () (nd k)) = some o ↔ B (5, [k.id, 0], [k.root], some (.acc k.acc)) = some k.h ∧
    ∃ v1 v4 v5 v6, B (4, [k.col], [], none) = some v1 ∧
    B (3, [0], [if k.s then k.sib else v1, if k.s then v1 else k.sib], none) = some k.g ∧
    B (2, [], [k.g, default], none) = some k.rt ∧ B (0, [0], [default], some (.one k.id 0 (.inl k.h) k.lam)) = some v4 ∧
    B (0, [1], [v4], some (.com k.rt)) = some v5 ∧ B (0, [2], [v5], some (.bit k.s)) = some v6 ∧
    (k.id ≠ 0 ∧ (v6 = default ∨ (k.col.bodd = k.s ∧ k.col = k.hint) ∧ (¬ a.cm k.id → k.v0 = k.hint))) ∧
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
    (hac : f = default ∨ ac = accOf ks) (hi : i = 1 → ∃ v, HOK (get cl) y v) (i0 : i ≠ 0)
    {w} (ew : w = cd (r, y, ac, ks.map (·.k), [fm], cl)) : Chk a ⟨i, 0, .inl h⟩ w ∧ prs w = cl ∧
      lks a w = ks.map (fun s => (S a).link (nd s.k) s.o.2) ∧ (fr w).kids = ks.map fun s => nd s.k := by
  have p : prs w = cl := by rw [ew, prs, dc_cd]; exact List.filter_eq_self.2 (by simpa using c6)
  have q : fr w = ⟨(), r, ac, ks.map fun s => nd s.k, [fm], (), ()⟩ := by rw [ew, fr, dc_cd, List.map_map]; rfl
  have wk : ∀ s ∈ ks, ∀ l c, run (get cl) ((mk a l c).ver () (nd s.k)) = some s.o := fun s m l c =>
    (congrArg _ (ver_eq ..)).trans (hk s m)
  have o : ∀ s ∈ ks, (run (get cl) ((S0 a).ver () (nd s.k))).getD default = s.o := fun s m => by
    rw [S0, wk s m]; rfl
  refine ⟨⟨⟨fun c => (run (get cl) ((S0 a).ver () c)).getD default, ?_⟩, ?_⟩, p, ?_, by rw [q]⟩
  · refine ⟨?_, nofun, ?_, ?_, (if_neg i0).trans (p ▸ rfl), ?_⟩ <;> simp only [p, q]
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
        simpa [e, kidsIn, nd, fcl, so, sOf, stOf, accOf] using hac
      · simp at ln
  · rw [p, q, List.map_map]
    have : (dc w : Tb K).2.1 = y := by rw [ew, dc_cd]
    rw [this]; exact ⟨ha, hi⟩
  · rw [lks, p, q, List.map_map]
    exact List.map_congr_left fun s m => by simp only [Function.comp, o s m]; rfl
theorem grow_ok {i r y ks cl X s'} (x : run B (grow a i r y ks cl X) = some s') (c6 : ∀ p ∈ cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6)
    (ln : ks.length ≤ 1) (hk : ∀ s ∈ ks, Inv a B s ∧ s.cl ⊆ cl ∧ s.X = X) (F : Fd a B X)
    (al : (S a : Sys (T K)).allow i (ks.map (·.k.id))) (ha : run (get cl) (ap a y i (ks.map (·.k.root))) = some r) (hi : i = 1 → ∃ v, HOK (get cl) y v ∧ ∃ z, (hl y v, z) ∈ X) (i0 : i ≠ 0) :
    Inv a B s' ∧ s'.k.id = i ∧ (fr s'.w).kids = ks.map fun s => nd s.k := by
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
    get_ofSetup (fun p m => (c1 p m).1) (p := (c, v)) (ec ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s (get_mem e))))
  obtain ⟨k1, k2, k3, k4⟩ := chk_ok (h := h) (f := f) (fun p m => (c1 p m).2) ln
    (fun s m => run_mono (up (hk s m).2.1) (hk s m).1.2.1) al (run_mono (up fun _ => id) ha)
    (by simp [← ec, LazyTwins.get]) e.symm (by simp [← ec, LazyTwins.get]) (.inr rfl) (fun e => (hi e).imp fun _ x => x.1.mono (up fun _ => id)) i0 ew.symm
  have wb : w.bodd = false := by simp [← ew, cd]
  have gw : (S a : Sys (T K)).gw i (if a.cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) = w := by
    split_ifs <;> rfl
  refine ⟨⟨by simp [h1, h3, h4, h5, h6, h7, hh], ver_nd.2 ⟨?_, v1, v4, v5, v6, ?_⟩, ?_, ⟨_, List.mem_cons_self, gw⟩, ?_⟩, rfl, k4⟩
  · simp [LazyTwins.get]
  · simp +contextual [LazyTwins.get, wb, i0]
  · refine List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_⟩, fun x m => ⟨(F x m).1, (F x m).2.1, fun l n =>
      ((F x m).2.2 l n).imp fun _ => List.mem_cons_of_mem _⟩⟩ <;> simp only [gw]
    · by_cases z : a.cm i
      · rw [if_pos z]
        simp [fit, each, col, down, ask, b, S, mk, z, wb, bOf, nth, h1, h3, h4, test]
      · rw [if_neg z]
        simp [fit, ask, b, S, mk, z, h0, test]
    · exact fun q m => ⟨q.2, (c1 q (k2 ▸ m)).1, rfl⟩
    · intro l m'
      rcases List.mem_append.1 m' with m' | m'
      · have m' : l ∈ lks a w := by simpa [S, mk, i0] using m'
        obtain ⟨s, m, rfl⟩ := List.mem_map.1 (k3 ▸ m')
        obtain ⟨⟨-, -, -, ⟨y, j, -⟩, -⟩, -, rfl⟩ := hk s m
        exact ⟨y, List.mem_cons_of_mem _ j⟩
      · have dy : (dc w : Tb K).2.1 = y := by rw [← ew, dc_cd]
        simp only [H, List.flatMap_cons, List.flatMap_nil, List.append_nil, dy, k2] at m'
        split_ifs at m' with e1
        · obtain ⟨v, hv, z, j⟩ := hi e1
          rw [(hv.mono (up fun _ => id)).2.2.2.2.1] at m'
          obtain rfl := List.mem_singleton.1 m'
          exact ⟨z, List.mem_cons_of_mem _ j⟩
        · cases m'
  · intro c m
    simp only [accOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
    rcases m with ⟨s, m, n⟩ | rfl
    · exact (hk s m).1.2.2.2.2 c (by simpa [accOf] using n)
    · exact k1
theorem Inv.semi {s} (i : Inv a (get D) s) : (S a).Semi D (nd s.k) s.o := by
  obtain ⟨-, v1, v4, v5, v6, -, -, -, -, -, -, -, so⟩ := ver_nd.1 i.2.1
  refine ⟨run_mono (fun c v e => (i.1 _ (get_mem e)).1) i.2.1, fun c m y n => i.2.2.2.2 y ?_, fun _ y n => i.2.2.2.2 y ?_⟩
  · obtain rfl := List.mem_singleton.1 m
    obtain rfl := List.mem_singleton.1 n
    simp [accOf, so, sOf, stOf, nd]
  · simpa [accOf] using .inl n
theorem Inv.tab {s} (i : Inv a (get D) s) (f : Free (S a).EvLast D) : (S a).tab D (nd s.k) = some s.w := by
  obtain ⟨y, m, e⟩ := i.2.2.2.1
  obtain ⟨W, t, -, l⟩ := (fit_tied sound keys (freeLast f) i.semi (i.2.2.1 _ m).1).sat sound keys (freeLast f) i.semi
  exact t.trans (congrArg _ (l.trans e))
theorem hon_ok (ln : ¬ a.ln) (c0 : ¬ a.cm 0) {y n s} (x : run (get D) (hon a y n) = some s) :
    Inv a (get D) s ∧ (Free (S a).EvLast D → Down a D n (nd s.k)) := by
  induction n generalizing s with
  | zero =>
    simp only [hon, run_call, Option.bind_eq_some_iff] at x
    obtain ⟨z, ez, lam, el, g0, e0, g1, e1, s0, e2, s1, e3, v, e4, r, e5, x⟩ := x
    generalize eR : cd (K := K) _ = R at x el
    have pR : prs R = [((9, [1], [y], none), z)] := by rw [← eR, prs, dc_cd]; rfl
    refine ⟨(grow_ok x (by simp [e0, e1, e2, e3, e4, e5]) (by simp) (by simp) ?_ (.inl ⟨rfl, rfl⟩) (by simp [ap, ln, LazyTwins.get])
      (fun _ => ⟨v, by simp [HOK, LazyTwins.get, pR], _, List.mem_cons_self⟩) nofun).1, fun _ => trivial⟩
    refine List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_⟩, nofun⟩
    · simp [fit, ask, b, S, mk, hl, c0, el, test]
    · intro q m
      obtain rfl := List.mem_singleton.1 (pR ▸ (show q ∈ prs R from m))
      exact ⟨z, ez, rfl⟩
    · simp [plus, S, mk, H, hl]
  | succ n ih =>
    obtain ⟨s0, x, x'⟩ := run_bind_some.1 x
    obtain ⟨i0, d⟩ := ih x
    obtain ⟨i1, z', q⟩ := grow_ok x' i0.1 (by simp) (by simp [i0]) i0.2.2.1 (.inr ⟨rfl, _, rfl⟩) rfl nofun nofun
    exact ⟨i1, fun f => ⟨nd s0.k, ⟨_, i1.tab f, q ▸ List.mem_cons_self⟩, d f⟩⟩
theorem hon_tot (y n) : TotSetup (hon a y n : P (T K) _) (18 + 10 * n) := by
  have g : ∀ i r y ks cl X j, TotSetup (grow a i r y ks cl X : P (T K) _) (j + 10) := fun _ _ _ _ _ _ _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  induction n with
  | zero => exact .call fun _ => .call fun _ => .call fun _ => .call fun _ => .call fun _ => .call fun _ => .call fun _ => .call fun _ => g _ _ _ _ _ _ 0
  | succ n ih => exact (by omega : 0 + (10 + (18 + 10 * n)) = 18 + 10 * (n + 1)) ▸ ih.bind (fun _ => g _ _ _ _ _ _) 0
/-- **Full twins with a history record, recursion and fold together, either binding for nodes.** -/
theorem honest (ln : ¬ a.ln) (c0 : ¬ a.cm 0) (y n) {Q : ℕ} (hQ : Q = 18 + 10 * n) :
    1 - (kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 Q + Q * (1 / Fintype.card K) +
      (1 : ℕ) * (Q * (1 / Fintype.card K) + Q ^ 2 * (1 / Fintype.card K) / 2)) ≤
    pr (hon a y n : P (T K) _) [] fun E => Free ((S a).EvHLast [H K]) E ∧ (S a).HistsLast [H K] (((S a).plus [H K]).AccBoth (b a)) [] E ∧
      ∃ u, ((S a).plus [H K]).AccBoth (b a) E u ∧ Down a E n u := by
  refine le_trans ?_ (pr_mono (E := Free ((S a).EvHLast [H K])) fun r E e f => ⟨f, (alwaysLastH sound (soundH c0) keys f).2, ?_⟩)
  · have := eventHLast_le (P := hon a y n) (D0 := []) (Q := Q) (Hs := [H K]) (εh := 1 / Fintype.card K) (rare (K := K) (a := a)) (by positivity)
      (fun X m t b x => by obtain rfl := List.mem_singleton.1 m; exact (rare (a := a)).dg default)
      (fun X m => (soundH c0 X m).1.toForm) trivial fun r E x D s _ =>
      (List.countP_le_length.trans s.length_le).trans (by simpa [hQ] using ((hon_tot y n).ends x).2)
    rw [pr_not] at this
    simp only [List.length_singleton] at this
    linarith
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 ((hon_tot y n).ends e).1
    obtain ⟨i, d⟩ := hon_ok ln c0 e.ran
    obtain ⟨y, m, -⟩ := i.2.2.2.1
    refine ⟨_, accSetup_ok (S := (S a).plus [H K]) (fun x hx => ?_) ⟨(congrArg _ (plus_ver ..)).trans i.semi.1, i.semi.2⟩ m, d (EvHLast.ev f)⟩
    rw [plus_fit, plus_gw]; exact i.2.2.1 x hx
end JointSetup
end LazyTwins
#print axioms LazyTwins.JointSetup.honest
