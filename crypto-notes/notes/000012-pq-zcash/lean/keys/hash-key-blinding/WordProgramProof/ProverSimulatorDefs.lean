import WordProgramProof.CommitmentFront
import TowerZeroKnowledge.ProverTrees
/-! The prover (commitment, openings, both stops) and a simulator that holds no witness. Definitions only. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
variable {K Msg Cell Qq S : Type} [Field K]
def gd (m : List K) (i : ℕ) : K := m.getD i 0
def ex {n} (d : Fin n → K) (i : ℕ) : K := if h : i < n then d ⟨i, h⟩ else 0
/-- n rounds; M = the message after the coins so far, st = the verifier's running value -/
def rP (π : Cell → Option K) (st : List K → K → List K → K → K) (M : List K → List K) : ℕ → List K → K → PT K Cell (List K × K)
  | 0, rs, s => .ret (rs, s)
  | n + 1, rs, s => .send (M rs) (chal π fun r => rP π st M n (rs ++ [r]) (st rs s (M rs) r))
/-- unmasked messages of eq rounds, plain rounds, switch rounds -/
def eqM (N : ℕ) (x : ℕ → K) (A B D : ℕ → ℕ → K) (ta rs : List K) (i : ℕ) : K := ip (ta.length - rs.length - 1) (eqT (ta.drop (rs.length + 1))) fun c => ∑ l ∈ range N, x l *
  let a := folds rs (A l); let b := folds rs (B l); let d := folds rs (D l); let u := a (2 * c) + a (2 * c + 1); let v := b (2 * c) + b (2 * c + 1)
  if i = 0 then a (2 * c) * v + u * b (2 * c) + (d (2 * c) + d (2 * c + 1)) else u * v
def plM (J : ℕ) (A B : ℕ → ℕ → K) (n : ℕ) (rs : List K) (i : ℕ) : K := ∑ j ∈ range J, ∑ c ∈ range (2 ^ (n - rs.length - 1)), let a := folds rs (A j); let b := folds rs (B j)
  if i = 0 then a (2 * c) * b (2 * c) else (a (2 * c) + a (2 * c + 1)) * (b (2 * c) + b (2 * c + 1))
def swM (a : ℕ → K) (rs : List K) : K := ∑ k ∈ range 128, if k.testBit rs.length then cs rs k (a k) else 0
/-- the coins known in phase k after its rounds rs -/
def Co.cut (c : Co K) : ℕ → List K → Co K
  | 1, rs => ⟨c.ta, rs, [], [], [], [], 0, 0, 0, 0⟩
  | 2, rs => ⟨c.ta, c.rho, rs, [], [], [], 0, 0, 0, 0⟩
  | 4, rs => ⟨c.ta, c.rho, c.s, rs, [], [], c.ab, c.bb, c.th, 0⟩
  | 5, rs => ⟨c.ta, c.rho, c.s, c.r, rs, [], c.ab, c.bb, c.th, 0⟩
  | _, rs => ⟨c.ta, c.rho, c.s, c.r, c.sg, rs, c.ab, c.bb, c.th, 0⟩
/-- number (from the first pad of the phases) of the pad of word i in phase k -/
def Co.ix (c : Co K) (k i : ℕ) : ℕ := i + if k = 1 then 2 * c.rho.length else if k = 2 then 18 + 2 * c.s.length else if k = 3 then 44 else if k = 4 then 30 + 2 * c.r.length else 47 + c.sg.length
variable (F : Fr K Msg Cell) (C : PC K Qq Msg Cell S)
abbrev Sds := Fin (C.r + 1) → K × K
/-- message maps: pin; phases 1 eq, 2 bits, 3 (a, b), 4 symbol bits, 5 switch, 6 rows, 7 (n0, n1, n3); Y; column j at the point x -/
structure Ms where
  g : Sds C → ℕ → K
  m : ℕ → Co K → ℕ → K
  Y : Co K → K → ℕ → K
  col : Sds C → Co K → K → K → Fin C.t → ℕ → K
namespace Fr
def L : ℕ := 1 + 2 * F.LR
/-- the column of the extra symbol NW / 2 -/
def xs : ℕ := F.P.NW / 2 % F.m
/-- the prover's two stops -/
def T1 (c : Co K) : Prop := F.a c (F.m - 1) ≠ 0 ∧ eqT c.u (F.P.NW / 2 / F.m) ≠ 0
def T2 (c : Co K) : Prop := c.be ≠ 0 ∧ c.be * F.a c F.xs + F.e c F.xs ≠ 0
variable {C} in
/-- THE TREE: after the commitment; the result is the last coin -/
noncomputable def gp (M : Ms C) : PT K Cell Qq := .coin fun y => .send (vec (C.k + C.r) (M.g (C.seed y))) <| chal F.cta fun t => let c : Co K := ⟨F.ta t, [], [], [], [], [], 0, 0, 0, 0⟩
  (rP (F.ch 1) (stE gd c.ta) (fun rs => vec 2 (M.m 1 (c.cut 1 rs))) 9 [] 0).bind fun a => let c := c.cut 1 a.1
  (rP (F.ch 1) (stP gd) (fun rs => vec 2 (M.m 2 (c.cut 2 rs))) 6 [] a.2).bind fun a => let c := c.cut 2 a.1
  .send (vec 2 (M.m 3 c)) <| chal (F.ch 1) fun th => let c := { c with ab := M.m 3 c 0, bb := M.m 3 c 1, th }
  (rP (F.ch 1) (stP gd) (fun rs => vec 2 (M.m 4 (c.cut 4 rs))) 7 [] (a.2 + c.ab * (c.bb + th) + th ^ 2 * c.bb + F.P.pubK (eqT c.rho) (F.gW c.s th) F.u)).bind fun a => let c := c.cut 4 a.1
  (rP (F.ch 0) (stS gd) (fun rs => vec 1 (M.m 5 (c.cut 5 rs))) 7 [] a.2).bind fun a => let c := c.cut 5 a.1
  (rP (F.ch 1) (stP gd) (fun rs => vec 2 (M.m 6 (c.cut 6 rs))) F.LR [] a.2).bind fun a => let c := c.cut 6 a.1
  check (F.T1 c) <| .send (vec 3 (M.m 7 c)) <| chal (F.ch 2) fun be => let c := { c with be }
  check (F.T2 c) <| .send (vec C.k (M.Y c a.2)) <| chal C.qch fun q => .send (List.ofFn fun j => vec (C.w + 1) (M.col (C.seed y) c a.2 (C.pt (C.ps q j)) j)).flatten (.ret q)
/-- W = symbols of the witness; D = all symbols but the pads below the phases' own, which are r; lo = the coefficients below H; rows G and V -/
structure Hd (K : Type) where
  (W D r G V : ℕ → K)
  lo : ℕ → ℕ → K
variable (d : Hd K)
def rowP (D r : ℕ → K) (x : ℕ) : K := if F.m - 1 - x < F.L then r (F.m - 1 - x) else D (F.w * F.m + x)
/-- the rows U_0 .. U_w -/
def tU (D r : ℕ → K) (lo : ℕ → ℕ → K) (i x : ℕ) : K := if x < F.H then lo i x else if i < F.w then D (i * F.m + (x - F.H)) else F.rowP D r (x - F.H)
def tb (i x : ℕ) : K := if i ≤ F.w then F.tU d.D d.r d.lo i x else d.G x
noncomputable def O (W : ℕ → K) (a l c : ℕ) : K := F.P.opK a (fun j => bitT F.τ (W j)) F.u c l
noncomputable def tM (W : ℕ → K) (k : ℕ) (c : Co K) (i : ℕ) : K := let a := fun l => F.xp l * mle c.rho (F.O W 0 l); let b := fun l => mle c.rho (F.O W 1 l)
  if k = 1 then eqM 64 F.xp (F.O W 0) (F.O W 1) (F.O W 2) c.ta c.rho i else if k = 2 then plM 1 (fun _ => a) (fun _ => b) 6 c.s i else if k = 3 then mle c.s (if i = 0 then a else b)
  else if k = 4 then plM (F.P.NW / 2) (F.P.lamK (eqT c.rho) (F.gW c.s c.th)) (fun j => bitT F.τ (W j)) 7 c.r i else swM (fun k => ck F.τ c.r k * ∑ j ∈ range (F.P.NW / 2), F.mu c j * fi k (W j)) c.sg
def rM (D : ℕ → K) (c : Co K) (i : ℕ) : K := plM F.m (fun x i => if i < F.w then F.A c (i * F.m + x) else 0) (fun x i => if i < F.w then D (i * F.m + x) else 0) F.LR c.u i
def ws (D : ℕ → K) (c : Co K) (x : ℕ) : K := ∑ i ∈ range F.w, eqT c.u i * D (i * F.m + x)
noncomputable def gam (s : Sds C) (f : ℕ → ℕ → K) : ℕ → K := epsilon fun g => ∀ x, (cmb C.B (C.k + C.r) g).eval x = ∑ i ∈ range C.w, zv C.B id s i x * (cmb C.B C.k (f i)).eval x
/-- THE PROVER's messages -/
noncomputable def hon : Ms C where
  g s x := d.V x + gam C s (F.tb d) x
  m k c i := if k ≤ 5 then F.tM d.W k c i + d.D (F.NS - 1 - (F.L + c.ix k i)) else if k = 6 then F.rM d.D c i + d.r (1 + (i + 2 * c.u.length)) else
    ∑ x ∈ range F.m, if i = 0 then F.e c x * d.G (F.H + x) else if i = 1 then F.a c x * d.G (F.H + x) + F.e c x * F.ws d.D c x else F.a c x * F.rowP d.D d.r x
  Y c _ x := ∑ i ∈ range C.w, F.co c i * F.tb d i x
  col _ _ _ x _ i := (if i < C.w then cmb C.B C.k (F.tb d i) else cmb C.B (C.k + C.r) d.V).eval x
/-- the masks: other extra symbols, the phases' pads (number 46 is not read), the extra symbol, pads 1.., pad 0, low coefficients, G, V -/
abbrev Om := (((((((Fin F.NS → K) × (Fin 54 → K)) × K) × (Fin (2 * F.LR) → K)) × K) × (Fin (F.w + 1) → Fin F.H → K)) × (Fin C.k → K)) × (Fin (C.k + C.r) → K)
/-- pc = pa pb, p' = p^q -/
def padv (p : Fin 54 → K) (n : ℕ) : K := if n = 46 then ex p 44 * ex p 45 else if n < 54 then ex p n else ex p (n - 7) ^ 2 ^ 2 ^ (n - 54)
def dat (W : ℕ → K) (ω : ((Fin F.NS → K) × (Fin 54 → K)) × K) (j : ℕ) : K := if j < F.P.NW / 2 then W j else if j = F.P.NW / 2 then ω.2 else if F.NS - 1 - F.L - j < 61 then padv ω.1.2 (F.NS - 1 - F.L - j) else ex ω.1.1 j
def rv (a : Fin (2 * F.LR) → K) (b : K) (n : ℕ) : K := if n = 0 then b else ex a (n - 1)
def lov (a : Fin (F.w + 1) → Fin F.H → K) (i x : ℕ) : K := ex (fun i => ex (a i) x) i
variable {C} in
def mask (W : ℕ → K) (ω : F.Om C) : Hd K := ⟨W, F.dat W ω.1.1.1.1.1, F.rv ω.1.1.1.1.2 ω.1.1.1.2, ex ω.1.2, ex ω.2, F.lov ω.1.1.2⟩
/-- the simulator's tape: words of phases 1 to 5, n0, words of phase 6, n3, opened symbols of U_0 .. U_w, Y (n1 in the place that is solved), g -/
abbrev Tp := (Fin 54 → K) × K × (Fin (2 * F.LR) → K) × K × (Fin C.t → Fin (F.w + 1) → K) × (Fin C.k → K) × (Fin (C.k + C.r) → K)
variable {C} (τ : F.Tp C)
def nS (i : ℕ) : K := if i = 0 then τ.2.1 else if i = 1 then ex τ.2.2.2.2.2.1 (F.H + F.xs) else τ.2.2.2.1
noncomputable def yS (c : Co K) (v : K) (x : ℕ) : K := let a := F.out c v (F.nS τ); let y := ex τ.2.2.2.2.2.1
  if x = F.H + F.xs then (a.2.2 - ∑ i ∈ (range C.k).erase x, a.2.1 i * y i) / a.2.1 x else y x
noncomputable def cS (c : Co K) (v x : K) (j : Fin C.t) (i : ℕ) : K := if i ≤ F.w then ex (τ.2.2.2.2.1 j) i else (cmb C.B C.k (F.yS τ c v)).eval x - ∑ i ∈ range (F.w + 1), F.co c i * ex (τ.2.2.2.2.1 j) i
/-- THE SIMULATOR's messages: words from the tape; one place of Y, the symbols of G and of V solved from the verifier's equations -/
noncomputable def sim : Ms C where
  g _ := ex τ.2.2.2.2.2.2
  m k c i := if k ≤ 5 then ex τ.1 (c.ix k i) else if k = 6 then ex τ.2.2.1 (i + 2 * c.u.length) else F.nS τ i
  Y := F.yS τ
  col s c v x j i := if i < C.w then F.cS τ c v x j i else (cmb C.B (C.k + C.r) (ex τ.2.2.2.2.2.2)).eval x - ∑ i ∈ range C.w, zv C.B id s i x * F.cS τ c v x j i
variable (C) in
/-- sizes and the facts that completeness and hiding read -/
structure HO : Prop where
  fr : ∀ x : K, x ^ 2 ^ 128 = x
  P : F.P.ok = true
  num : F.τ.length = 7 ∧ F.w ≤ 2 ^ F.LR ∧ F.L ≤ F.m ∧ F.P.NW / 2 < F.w * F.m ∧ F.P.NW / 2 + F.L + 62 ≤ F.NS
  fit : C.w = F.w + 2 ∧ C.k = F.H + F.m ∧ F.H = C.t + 1
  pt : Function.Injective C.pt
  ps : ∀ q, Function.Injective (C.ps q)
  mon : Mon C.B
end Fr
/-- the verifier, fed the prover's messages, the same coins and the table u, accepts unless the prover stops -/
inductive Acc {α β} (enc : List K → Msg) (u : Tab S) : PT K Cell β → IOP Msg Cell S α → Prop
  | abort {V} : Acc enc u .abort V
  | ret {p a} : Acc enc u p (.ret a)
  | send {m k n k'} : Acc enc u k (k' (enc m)) → Acc enc u (.send m k) (.send n k')
  | coin {k n k'} : (∀ y, Acc enc u (k y) (k' y)) → Acc enc u (.coin k) (.coin n k')
  | read {p i s k} : u i = some s → Acc enc u p (k s) → Acc enc u p (.read 0 i k)
end TowerProofs.SlotPrograms
