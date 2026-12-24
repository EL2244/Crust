import Twins.RunsLogs
import Mathlib.Algebra.Polynomial.Roots
/-! # A toy twin over any finite field K. It meets Sound, RareRows and, for distinct derived keys, Keys. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
/-- a history leaf (leaf format), a payment over it, a re-mask, a merge -/
inductive I | hist | base | mask | merge deriving DecidableEq
instance : Fintype I := ⟨{.hist, .base, .mask, .merge}, fun x => by cases x <;> simp⟩
inductive Msg (K : Type)
  | one (id : I) (rk : ℕ) (x : K ⊕ K) (lam : K) | com (r : K) | fld (ks : List (I × ℕ × K × K)) (g k : K)
abbrev Cl (K : Type) := (I → K) × K
/-- cells other than records; the domain shows only through the derived key -/
inductive C0 (K : Type)
  | step (k : Option (K × K)) (n : ℕ) (p : K) (m : Msg K) | root (k : Option (K × K)) (ps : List K)
  | node (k : Option (K × K)) (i : ℕ) (l r : K) | leaf (k : Option (K × K)) (c : K)
  | hdr (id : I) (rk : ℕ) (key root : K) (acc : Cl K) | fc (y : K) | fp (π : K)
  | kdf (κ : K) (b : Bool) | app (a b : K) | trap (s : K)
abbrev ty (K C Rec : Type) : Ty :=
  { C := C, V := K × K, G := K, Key := K, Id := I, PD := Bool, FD := Unit, M := Msg K, Col := K, Root := K,
    Acc := Cl K, Rec := Rec, Y := K, Pad := K, F := K, Pt := (I × ℕ × (K ⊕ K)) × K, H := K, Cl := Cl K,
    W := Rec × K, Tst := K × K }
/-- a record: frame words, listed calls, the word of the matrix row, a ledger word -/
structure Rec (K : Type) where (fr : Frame (ty K Unit Unit)) (tbl : List (C0 K × K × K)) (word a : K)
abbrev T (K : Type) : Ty := ty K (C0 K ⊕ I × Rec K) (Rec K)
variable {K : Type} [Field K]
def cv {C R C' R'} (u : Node (ty K C R)) : Node (ty K C' R') := ⟨u.id, u.rk, u.root, u.acc, u.lam, u.v0, u.h, u.ms, u.caps, u.ops⟩
def cvF {C R C' R'} (w : Frame (ty K C R)) : Frame (ty K C' R') := ⟨w.key, w.root, w.acc, w.kids.map cv, w.ms, w.y, w.π⟩
def lift (l : List (C0 K × K × K)) : L (T K) := l.map fun q => (.inl q.1, q.2)
def comb (ρ : K) : List (Cl K) → Cl K
  | [] => 0
  | c :: l => c + ρ • comb ρ l
def stOf : Msg K → Stm (T K) × K
  | .one i rk x lam => (⟨i, rk, x⟩, lam) | _ => (⟨.hist, 0, .inr 0⟩, 0)
def kidsIn : Msg K → List (I × ℕ × K × K) | .fld ks _ _ => ks.take 2 | _ => []
def r0 : Rec K := ⟨⟨0, 0, 0, [], [], 0, 0⟩, [], 0, 0⟩
/-- registry table, registry key, trapdoor constant, the two derived keys -/
structure Par (K : Type) where (mu : I → K) (reg : K) (tau k1 k2 : K × K)
/-- the fields that are defined from the verifiers -/
structure Late (K : Type) where
  (links : I → Rec K → List (Link (T K))) (chk : Stm (T K) → Rec K → Prop)
  (fbad : Tr (T K) (AF (T K)) → Msg K → AF (T K) → K × K → Prop)
def mk (a : Par K) (X : Late K) : Sys (T K) where
  dg := Prod.fst
  zero := 0
  col0 := 0
  reg := a.reg
  kdf κ | .inl true => none | .inl false => some (.inl (.kdf κ false)) | .inr _ => some (.inl (.kdf κ true))
  ks | .inl true => none | .inl false => some a.k1 | .inr _ => some a.k2
  enc k
    | .step _ n p m => some (.inl (.step k n p m))
    | .root _ ps => if ps.length ≤ 2 then some (.inl (.root k ps)) else none
    | .node _ i l r => some (.inl (.node k i l r)) | .leaf _ c => some (.inl (.leaf k c))
    | .hdr i rk κ r acc => some (.inl (.hdr i rk κ r acc)) | .rcd i R => some (.inr (i, R))
    | .fc y => some (.inl (.fc y)) | .fp π => some (.inl (.fp π))
  dom i _ := i = .hist
  fdom _ _ := ()
  leaf i := i = .hist
  len _ := 1
  st := stOf
  rt _ n | .com r => if n = 1 then some r else none | _ => none
  ht _ _ := 1
  kn _ n _ m := if n = 0 then (kidsIn m).map fun k => (k.1, k.2.1, k.2.2.1) else []
  pd _ n | .fld _ g _ => if n = 0 then some g else none | _ => none
  mix | .fld _ _ k, y => y + k | _, y => y
  fh _ ms := (ms.getLast?.map fun m => (kidsIn m).map (·.2.2.2)).getD []
  qs _ _ := [(1, 0, [false])]
  dec i _ cols v0 h := ∃ c, cols = [c] ∧ (if i = .hist then a.mu i else h) * c = v0
  xi _ | [(_, v), (m, _)] => (((stOf m).1.id, (stOf m).1.rk, (stOf m).1.x), v.2) | _ => ((.hist, 0, .inr 0), 0)
  ev R x := R.word + if X.chk ⟨x.1.1, x.1.2.1, x.1.2.2⟩ R then 0 else x.2
  claims i _ h := if i = .hist then [] else [(Pi.single i 1, h)]
  bad _ t _ s v := ∃ m R U w, t = [(m, (some R, U), w)] ∧ ¬ X.chk (stOf m).1 R ∧
    v.2 = a.mu (stOf m).1.id * s.2 (0, [false]) - R.word
  Ext | [(_, (_, U), _), (_, (some R, _), _)] => (R, U (0, [false])) | _ => (r0, 0)
  accCl _ c := c
  tru c := ∑ i, c.1 i * a.mu i = c.2
  fdec _ cs π t acc := ∃ m v p, t = [(m, v)] ∧ π = some p ∧ cs.length ≤ 4 ∧ acc = comb (v.2 + p) cs
  fbad _ := X.fbad
  valid s W := X.chk s W.1 ∧ a.mu s.id * W.2 = W.1.word
  Lam _ W := W.1
  frame _ W := cvF W.1.fr
  pairs _ R := lift R.tbl
  ok t v := v = t
  links := X.links
  allow | .hist, l => l = [] | .base, l => l = [.hist] | .mask, l => ∃ i ≠ I.hist, l = [i]
        | .merge, l => ∃ i ≠ I.hist, ∃ j ≠ I.hist, l = [i, j]
  app | .hist, W, _ => .call (.inl (.app W.1.a 0)) fun v => .ret v.1
      | .base, W, [r] => .call (.inl (.app W.1.a r)) fun v => .ret v.1
      | .mask, _, [r] => .ret r
      | .merge, _, [r, s] => .call (.inl (.app r s)) fun v => .ret v.1
      | _, _, _ => .fail
  trap c v := (∃ s, c = .inl (.trap s)) ∧ v = a.tau
  isApp c := (∃ x y, c = .inl (.app x y)) ∨ ∃ s, c = .inl (.trap s)
  cst := []
variable (a : Par K)
def S0 : Sys (T K) := mk a ⟨fun _ _ => [], fun _ _ => True, fun _ _ _ _ => False⟩
/-- what the child's verifier returns on the listed calls -/
def outOf (B : (T K).C → Option (K × K)) (κ : K) (c : Node (T K)) : K × Ct (T K) := (run B ((S0 a).ver κ c)).getD (0, [])
def linksOf (_ : I) (R : Rec K) : List (Link (T K)) :=
  (cvF R.fr : Frame (T K)).kids.map fun c => (S0 a).link c (outOf a (get (lift R.tbl)) R.fr.key c).2
def S1 : Sys (T K) := mk a ⟨linksOf a, fun _ _ => True, fun _ _ _ _ => False⟩
/-- the rows of the frame, on at most 22 listed calls -/
def chk (s : Stm (T K)) (R : Rec K) : Prop :=
  (∃ out, (S1 a).Holds (get (lift R.tbl)) s R (cvF R.fr) out) ∧ R.tbl.length ≤ 22 ∧
  ∃ r ∈ run (get (lift R.tbl)) ((S0 a).app s.id (R, 0) ((cvF R.fr : Frame (T K)).kids.map (·.root))),
    R.fr.root = r ∨ ∃ q ∈ lift R.tbl, (S0 a).trap q.1 q.2
def fbad (t : Tr (T K) (AF (T K))) (m : Msg K) (s : AF (T K)) (v : K × K) : Prop :=
  t = [] ∧ ∃ (ks : List (Kid (T K))) (p : K), s = (ks.map some, some p) ∧
    let cs := (S0 a).fcl ks ((S0 a).fh () [m])
    cs.length ≤ 4 ∧ (∃ c ∈ cs, ¬ (S0 a).tru c) ∧ (S0 a).tru (comb (v.2 + p) cs)
/-- **the toy** -/
def S : Sys (T K) := mk a ⟨linksOf a, chk a, fbad a⟩
/-- the set-up log: two key derivations -/
def D0 : L (T K) := [(.inl (.kdf a.reg true), a.k2), (.inl (.kdf a.reg false), a.k1)]

variable {a} {X Y : Late K}
theorem chain_eq (k d ms) : (mk a X).chain k d ms = (mk a Y).chain k d ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [chain, ih]; rfl
theorem path_eq (k d c bs ss) : (mk a X).path k d c bs ss = (mk a Y).path k d c bs ss := by
  induction bs generalizing ss with
  | nil => rfl
  | cons b bs ih => cases ss with
    | nil => rfl
    | cons s ss => simp only [path, ih]; rfl
theorem ver_eq (κ u) : (mk a X).ver κ u = (mk a Y).ver κ u := by
  have : ∀ k d, (mk a X).opn k d u = (mk a Y).opn k d u := fun k d => funext fun q => by
    simp only [opn, path_eq (X := X) (Y := Y)]; rfl
  simp only [ver, chain_eq (X := X) (Y := Y), this]; rfl
theorem fold_eq (i rk w ks out) : (mk a X).fold i rk w ks out = (mk a Y).fold i rk w ks out := by
  have h1 : ∀ d ms, (mk a X).named d ms = (mk a Y).named d ms := fun d ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [named, ih]; rfl
  have h2 : ∀ d y π ms, (mk a X).pads d y π ms = (mk a Y).pads d y π ms := fun d y π ms => by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [pads, ih]; rfl
  simp only [Sys.fold, chain_eq (X := X) (Y := Y), h1, h2]; rfl
theorem holds_of (e : X.links = Y.links) {B B' s R w out} (m : ∀ c v, B c = some v → B' c = some v)
    (h : (mk a X).Holds B s R w out) : (mk a Y).Holds B' s R w out :=
  ⟨run_mono m h.head, h.leaf, h.allow, fun c hc => ⟨(h.kid c hc).1, ver_eq (X := X) _ _ ▸ run_mono m (h.kid c hc).2⟩,
    (congrFun (congrFun e _) _).symm.trans h.links, fun n => fold_eq (X := X) .. ▸ run_mono m (h.fold n)⟩
theorem app_eq (i R w l) : (mk a X).app i (R, w) l = (S0 a).app i (R, 0) l := by
  cases i <;> rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

theorem app_a (i) {R R' : Rec K} (e : R.a = R'.a) (l) : (S0 a).app i (R, 0) l = (S0 a).app i (R', 0) l := by
  cases R; cases R'; cases e
  cases i <;> rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
end LazyTwins.Toy
