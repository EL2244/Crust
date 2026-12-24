import Frm.LssBase
namespace Frm.Lss
open Skel Comp Classical Lean.Grind

/-- Committees with their matrices. κ c gives the sharing of 1 that the dealing uses. -/
structure Par (Pt R K : Type) where
  com : Pt → Nat
  rows : Pt → List R
  one : Nat → R → K
  mat : Nat → R → Nat → K
  dim : Nat → Nat
  κ : Nat → Nat → K
variable {Pt R K Pb L X O M A C : Type} [CommRing K]
def Par.ell (S : Par Pt R K) (c : Nat) (k : R) : K := S.one c k + ksum (List.range (S.dim c)) fun j => S.mat c k j * S.κ c j
/-- Privacy: the sharing of 1 vanishes on all rows of corrupt parties. -/
def Par.Hides (S : Par Pt R K) (cor : Pt → Bool) : Prop := ∀ j, cor j = true → ∀ k ∈ S.rows j, S.ell (S.com j) k = 0
/-- The rows B determine the secret by the linear combination a. -/
def Par.Recovers (S : Par Pt R K) (c : Nat) (B : List (Pt × R)) (a : Pt × R → K) : Prop :=
  ksum B (fun b => a b * S.one c b.2) = 1 ∧ ∀ j, j < S.dim c → ksum B (fun b => a b * S.mat c b.2 j) = 0
/-- Each set lies in one committee, and rows of its honest parties determine the secret. -/
def Par.Quorum (S : Par Pt R K) (cor : Pt → Bool) (Q : List Pt → Prop) : Prop :=
  ∀ W, Q W → ∃ c, (∀ j ∈ W, S.com j = c) ∧ ∃ B a, (∀ b ∈ B, b.1 ∈ W ∧ cor b.1 = false ∧ b.2 ∈ S.rows b.1) ∧ S.Recovers c B a
/-- Row k of the sharing of x with the coins ρ. -/
def Par.row [Mod K M] (S : Par Pt R K) (c : Nat) (x : M) (ρ : Nat → M) (k : R) : M :=
  Mod.smul (S.one c k) x + msum K (List.range (S.dim c)) fun j => Mod.smul (S.mat c k j) (ρ j)

variable [Mod K X] [Mod K O]
/-- The visible part: coins of a sharing of 0, for each record and committee. -/
abbrev Vis (X : Type) := Nat × Nat → Option (Nat → X)
def Vis.at (K : Type) [CommRing K] [Mod K X] (v : Vis X) (k : Nat × Nat) : Nat → X := (v k).getD fun _ => 0
noncomputable def Vis.fix (K : Type) [CommRing K] [Mod K X] (v : Vis X) (k : Nat × Nat) : Vis X := put v k (some (v.at K k))
/-- The rows of i in the sharing (0; ρ) + ℓ x. -/
noncomputable def Par.share (S : Par Pt R K) (ρ : Nat → X) (x : X) (i : Pt) : R → X := fun k =>
  if k ∈ S.rows i then S.row (S.com i) 0 ρ k + Mod.smul (S.ell (S.com i) k) x else 0
inductive DN (Pt X : Type) | set (g c : Nat) (ρ : Nat → X) | peek (g : Nat) (j : Pt)
/-- **Dealing.** The adversary fixes the visible part for a record and a committee before any share of them leaves (else it is
0, and a later choice stops the system), and reads the shares of corrupt parties. -/
noncomputable def deal (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) :
    Proto (Pt × Nat) (Option (Pb × (R → X))) (DN Pt X) (Option (R → X)) (Pt × Nat) (Option (Pb × X)) where
  τ := Cache Pb X × Vis X
  t0 := (fun _ => none, fun _ => none)
  hon s q := (read1 s.1 q.1 q.2).map fun x => match x.1 with
    | none => (none, (x.2, s.2))
    | some p => (some (p, S.share (s.2.at K (q.2, S.com q.1)) (x.2.val x0 q.2) q.1), (x.2, s.2.fix K (q.2, S.com q.1)))
  net s q := match q with
    | .set g c ρ => if s.2 (g, c) = none then .ret (none, (s.1, put s.2 (g, c) (some ρ))) else Prog.fail
    | .peek g j => if cor j then
        .ret (some (S.share (s.2.at K (g, S.com j)) (s.1.val x0 g) j), (s.1, s.2.fix K (g, S.com j))) else .ret (none, s)

abbrev Msg (Pt R L X O : Type) := Req Pt L X O × (R → O)
structure St (Pt R Pb L X O : Type) where
  sh : Cache Pb (R → X) := fun _ => none
  own : List (Msg Pt R L X O) := []
  got : List (Req Pt L X O × O) := []
/-- The opening share of i: the map on each of its rows. -/
noncomputable def Par.ent (S : Par Pt R K) (i : Pt) (r : Req Pt L X O) (y : Nat → R → X) : R → O :=
  fun k => if k ∈ S.rows i then r.fn fun g => y g k else 0
/-- The listed rows of W belong to one sharing of v in O. -/
def Par.Code (S : Par Pt R K) (c : Nat) (W : List Pt) (e : Pt → R → O) (v : O) : Prop :=
  ∃ ρ, ∀ j ∈ W, ∀ k ∈ S.rows j, e j k = S.row c v ρ k
noncomputable def Par.value (S : Par Pt R K) (c : Nat) (W : List Pt) (e : Pt → R → O) : O :=
  if h : ∃ v, S.Code c W e v then choose h else 0
abbrev Dlv (Pt R L X O : Type) := Pt × Req Pt L X O × (Pt → R → O)
abbrev LH (Pt R L X O : Type) := (Pt × Nat) ⊕ TgH Pt (Msg Pt R L X O)
abbrev LB (Pb R X : Type) := Option (Pb × (R → X)) ⊕ Bool

noncomputable def onCall (S : Par Pt R K) (B : BoxPar Pt X O) (s : St Pt R Pb L X O) :
    BH Pt L X O → Prog (LH Pt R L X O) (LB Pb R X) (BB Pb O × St Pt R Pb L X O)
  | .info i g => (inL (read1 s.sh i g)).map fun x => (.pub x.1, { s with sh := x.2 })
  | .opn i r =>
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (inL (readAll i r.G s.sh)).bind fun x =>
      if x.1 then (inR (call (.send i (r, S.ent i r (x.2.val fun _ => 0))))).map fun _ =>
        (.bit true, { s with sh := x.2, own := (r, S.ent i r (x.2.val fun _ => 0)) :: s.own })
      else .ret (.bit false, { s with sh := x.2 })
    else .ret (.bit false, s)
  | .get _ r => .ret (.val (lookup s.got r), s)
/-- The party i tests a delivered list: its own opening share, the code, and the tags of all other senders. -/
noncomputable def onList (S : Par Pt R K) (i : Pt) (s : St Pt R Pb L X O) (r : Req Pt L X O) (e : Pt → R → O) :
    Prog (LH Pt R L X O) (LB Pb R X) (Bool × St Pt R Pb L X O) :=
  if (r, e i) ∈ s.own ∧ ∃ v, S.Code (S.com i) r.W e v then
    (inR (checkEach (fun j => (r, e j)) (r.W.filter (· ≠ i)))).map fun b =>
      (b, if b then { s with got := (r, S.value (S.com i) r.W e) :: s.got } else s)
  else .ret (false, s)
noncomputable def parties (S : Par Pt R K) (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB Pb O) (Dlv Pt R L X O) Bool (LH Pt R L X O) (LB Pb R X) where
  τ := Pt → St Pt R Pb L X O
  t0 := fun _ => {}
  hon s q := (onCall S B (s (who q)) q).map fun x => (x.1, put s (who q) x.2)
  net s q := if B.cor q.1 then .ret (false, s) else (onList S q.1 (s q.1) q.2.1 q.2.2).map fun x => (x.1, put s q.1 x.2)

abbrev EA (Pt R L X O A : Type) := Dlv Pt R L X O ⊕ (A ⊕ Unit)
abbrev EC (Pt R L X O C : Type) := Bool ⊕ (C ⊕ List (Pt × Msg Pt R L X O))
/-- **The MPC layer** on a source of shares Y: tags and the parties. -/
noncomputable def engine (S : Par Pt R K) (B : BoxPar Pt X O) (Y : Src Pt Pb (R → X) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) := (parties S B).on (Y.par (tags B.cor (Msg Pt R L X O)))

noncomputable def Par.entry (S : Par Pt R K) (v : Vis X) (x : Pt × Req Pt L X O × O) : Pt × Msg Pt R L X O :=
  (x.1, x.2.1, fun k => if k ∈ S.rows x.1 then
    x.2.1.fn (fun g => S.row (S.com x.1) 0 (v.at K (g, S.com x.1)) k) + Mod.smul (S.ell (S.com x.1) k) x.2.2 else 0)
noncomputable def step (S : Par Pt R K) (cor : Pt → Bool) (A C : Type) (v : Vis X) : EA Pt R L X O (DN Pt X ⊕ A) →
    Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (EC Pt R L X O (Option (R → X) ⊕ C) × Vis X)
  | .inl (i, r, e) => if cor i then .ret (.inl false, v) else getLog.bind fun T =>
      if ((i, r, e i) ∈ T.map (S.entry v) ∧ ∃ x, S.Code (S.com i) r.W e x) ∧
          ∀ j ∈ r.W.filter (· ≠ i), cor j = true ∨ (j, r, e j) ∈ T.map (S.entry v) then
        .ask (.inl (.allow i r)) fun _ => .ret (.inl true, v)
      else .ret (.inl false, v)
  | .inr (.inl (.inl (.set g c ρ))) =>
      if v (g, c) = none then .ret (.inr (.inl (.inl none)), put v (g, c) (some ρ)) else Prog.fail
  | .inr (.inl (.inl (.peek g j))) => if cor j then
      .ret (.inr (.inl (.inl (some fun k => if k ∈ S.rows j then S.row (S.com j) 0 (v.at K (g, S.com j)) k else 0))),
        v.fix K (g, S.com j))
      else .ret (.inr (.inl (.inl none)), v)
  | .inr (.inl (.inr a)) => (inR (call a)).map fun c => (.inr (.inl (.inr c)), v)
  | .inr (.inr _) => getLog.map fun T => (.inr (.inr (T.map (S.entry v))), v)
noncomputable def sim (S : Par Pt R K) (cor : Pt → Bool) (A C : Type) :
    Simu (EA Pt R L X O (DN Pt X ⊕ A)) (EC Pt R L X O (Option (R → X) ⊕ C)) (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Vis X, fun _ => none, step S cor A C⟩
/-- All maps that may open are linear. -/
def Linear (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) : Prop := ∀ G φ, B.adm G φ → Lin K G φ

end Frm.Lss
