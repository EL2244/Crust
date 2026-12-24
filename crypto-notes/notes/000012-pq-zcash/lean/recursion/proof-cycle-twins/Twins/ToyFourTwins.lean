import Twins.LightTwins
import Twins.VerifierCells
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveCountable
/-! An instance of SoundBoth for all four twins at once, where the branch is empty or app includes it, and of Light for the light twins where app does not include it.
cm: committed ids; ln: light (applications are the fixed function F, no app cell).
V° reads no matrix: 'table w satisfies circuit i at x' is a deferred claim, carried by the fold to one decider.
Proof and fold each have a lucky coin that passes anything. Rows check one level. Not succinct.
A branch br on the table's word y frees the root; fd: app includes the branch; id 1 has no links. -/
open Classical
noncomputable section
namespace LazyTwins.Joint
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
structure Par (K : Type) where (cm : ℕ → Prop) (ln : Prop) (F : K → K) (br : K → Prop) (fd : Prop)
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
  fdec _ cs _ t c := ∃ m v, t = [(m, v)] ∧ (v = default ∨ c = cs.flatten)
  fbad _ _ _ _ v := v = default
  valid := chk
  Lam _ W := W
  frame _ := fr
  pairs _ := prs
  ok t v := v = t
  links i w := if i = 1 then [] else lk w
  allow i l := (i = 1 ∧ l = []) ∨ i = 2 ∧ ∃ j, l = [j]
  app i w l := if a.fd ∧ a.br (dc w : Tb K).2.1 then .ret (dc w : Tb K).1 else ap a (dc w : Tb K).2.1 i l
  trap _ _ := False
  isApp c := ¬ a.ln ∧ c.1 = 9
  cst := []
def S0 : Sys (T K) := mk a (fun _ => []) fun _ _ => True
def lks (w : ℕ) : List (Link (T K)) :=
  (fr w).kids.map fun c => (S0 a).link c ((run (get (prs w)) ((S0 a).ver () c)).getD default).2
/-- the rows: one level, no recursion -/
def Chk (s : Stm (T K)) (w : ℕ) : Prop := (∃ out, (mk a (lks a) fun _ _ => True).Holds (get (prs w)) s w (fr w) out) ∧
  (run (get (prs w)) (ap a (dc w : Tb K).2.1 s.id ((fr w : Frame (T K)).kids.map (·.root))) = some (fr w : Frame (T K)).root ∨
    a.br (dc w : Tb K).2.1)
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
theorem sound (nb : ∀ y, a.br y → a.fd) : (S a : Sys (T K)).SoundBoth (b a) where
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
      fun n => run_mono m ((congrArg _ (fold_eq ..)).trans (h.fold n))⟩, .inl (by
      change run _ (if _ then _ else _) = _
      split_ifs with q
      exacts [rfl, run_mono m (x.resolve_right fun y => q ⟨nb _ y, y⟩)])⟩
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
theorem light {U} (ln : a.ln) (nf : ¬ a.fd) :
    (S a : Sys (T K)).Light (U := U) (b a) [] fun _ w => a.br (dc w : Tb K).2.1 where
  noapp _ y := y.1 ln
  hist := nofun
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
      fun n => run_mono m ((congrArg _ (fold_eq ..)).trans (h.fold n))⟩, x.imp_left fun x => by
      change run _ (if _ then _ else _) = _
      rw [if_neg fun q => nf q.1]; exact run_mono m x⟩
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
end LazyTwins.Joint
