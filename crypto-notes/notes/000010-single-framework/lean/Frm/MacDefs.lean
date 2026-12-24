import Frm.LssDefs
namespace Frm.Mac
open Skel Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- Verifier, prover, coordinate. -/
abbrev Keys (Pt K : Type) := Pt → Pt → Nat → K
/-- By other party, row and coordinate. -/
abbrev Tri (Pt R M : Type) := Pt → R → Nat → M
/-- For a record and a committee: the visible coins, and for each prover the MAC values (or β, toward corrupt verifiers). -/
abbrev Deal (Pt R X : Type) := (Nat → X) × (Pt → Tri Pt R X)
/-- What the adversary has fixed: deals, and the keys of corrupt verifiers. -/
abbrev Fix (Pt R K X : Type) := (Nat × Nat → Option (Deal Pt R X)) × Option (Keys Pt K)
def Fix.at (v : Fix Pt R K X) (k : Nat × Nat) : Deal Pt R X := (v.1 k).getD (fun _ => 0, fun _ _ _ _ => 0)
def Fix.keys (v : Fix Pt R K X) : Keys Pt K := v.2.getD fun _ _ _ => 0
noncomputable def Fix.fix (v : Fix Pt R K X) (k : Nat × Nat) : Fix Pt R K X := (put v.1 k (some (v.at k)), some v.keys)
/-- Rows, MAC values toward each verifier, and values β toward each prover. -/
abbrev Hold (Pt R X : Type) := (R → X) × Tri Pt R X × Tri Pt R X
def full (S : Par Pt R K) (c : Nat) (ρ : Nat → X) (x : X) (k : R) : X := S.row c 0 ρ k + Mod.smul (S.ell c k) x
noncomputable def hold (S : Par Pt R K) (cor : Pt → Bool) (d : Deal Pt R X) (a ω : Keys Pt K) (x : X) (i : Pt) : Hold Pt R X :=
  (S.share d.1 x i,
   fun j k t => if k ∈ S.rows i then (if cor j then d.2 i j k t + Mod.smul (a j i t) (full S (S.com i) d.1 x k) else d.2 i j k t) else 0,
   fun j k t => d.2 j i k t + Mod.smul (-ω i j t) (full S (S.com i) d.1 x k))
inductive DN (Pt R K X : Type) | set (g c : Nat) (d : Deal Pt R X) | keys (a : Keys Pt K) | look
/-- All visible parts, which hold what the corrupt parties hold. -/
abbrev View (Pt R K X : Type) := Option ((Nat × Nat → Deal Pt R X) × Keys Pt K)
/-- **Dealing with MACs** on the source Z, from the choices v0. The call inr j gives the keys of the verifier j. A choice for a
record or of keys after the first read stops the system. The adversary sees all choices. -/
noncomputable def dealM (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Ω : Dist (Keys Pt K)) (v0 : Fix Pt R K X)
    (Z : Src Pt Pb X A C) :
    Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) (DN Pt R K X ⊕ A) (View Pt R K X ⊕ C) where
  σ := (Keys Pt K × Cache Pb X × Fix Pt R K X) × Z.σ
  init := Z.init.bind fun z => Ω.map fun ω => ((ω, fun _ => none, v0), z)
  hon s q := match q with
    | .inl q => ((read1 s.1.2.1 q.1 q.2).run Z.hon s.2).map fun x => match x.1.1 with
      | none => (.inl none, ((s.1.1, x.1.2, s.1.2.2), x.2))
      | some p => (.inl (some (p, hold S cor (s.1.2.2.at (q.2, S.com q.1)) s.1.2.2.keys s.1.1 (x.1.2.val x0 q.2) q.1)),
          ((s.1.1, x.1.2, s.1.2.2.fix (q.2, S.com q.1)), x.2))
    | .inr j => .pure (.inr (s.1.1 j), s)
  adv s q := match q with
    | .inl (.set g c d) => if s.1.2.2.1 (g, c) = none then
        .pure (.inl none, ((s.1.1, s.1.2.1, (put s.1.2.2.1 (g, c) (some d), s.1.2.2.2)), s.2)) else .zero
    | .inl (.keys a) => if s.1.2.2.2 = none then .pure (.inl none, ((s.1.1, s.1.2.1, (s.1.2.2.1, some a)), s.2)) else .zero
    | .inl .look => .pure (.inl (some (s.1.2.2.at, s.1.2.2.keys)), s)
    | .inr a => (Z.adv s.2 a).map fun r => (.inr r.1, (s.1, r.2))

/-- Request and opening share, alone (tagged) or with the MAC values. -/
abbrev Msg (Pt R L X O : Type) := Req Pt L X O × (R → O) × Option (Tri Pt R O)
structure St (Pt R Pb L X O : Type) where
  sh : Cache Pb (Hold Pt R X) := fun _ => none
  /-- request, own opening share, and the map on the values β -/
  own : List (Req Pt L X O × (R → O) × Tri Pt R O) := []
  got : List (Req Pt L X O × O) := []
/-- Receiver, request, opening shares and MAC values by sender. -/
abbrev Dlv (Pt R L X O : Type) := Pt × Req Pt L X O × (Pt → R → O) × Tri Pt R O
abbrev MH (Pt R L X O : Type) := ((Pt × Nat) ⊕ Pt) ⊕ TgH Pt (Msg Pt R L X O)
abbrev MB (Pt R K Pb X : Type) := (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) ⊕ Bool
def hold0 (K : Type) [CommRing K] [Mod K X] : Hold Pt R X := (fun _ => 0, fun _ _ _ => 0, fun _ _ _ => 0)
def onM (r : Req Pt L X O) (h : Nat → Hold Pt R X) : Tri Pt R O := fun j k t => r.fn fun g => (h g).2.1 j k t
def onB (r : Req Pt L X O) (h : Nat → Hold Pt R X) : Tri Pt R O := fun j k t => r.fn fun g => (h g).2.2 j k t
noncomputable def onCall (S : Par Pt R K) (B : BoxPar Pt X O) (s : St Pt R Pb L X O) :
    BH Pt L X O → Prog (MH Pt R L X O) (MB Pt R K Pb X) (BB Pb O × St Pt R Pb L X O)
  | .info i g => (inL (inL (read1 s.sh i g))).map fun x => (.pub x.1, { s with sh := x.2 })
  | .opn i r =>
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (inL (inL (readAll i r.G s.sh))).bind fun x =>
      let h := x.2.val (hold0 K); let e := S.ent i r fun g => (h g).1
      if x.1 then (inR ((call (.send i (r, e, none))).bind fun _ => call (.send i (r, e, some (onM r h))))).map fun _ =>
        (.bit true, { s with sh := x.2, own := (r, e, onB r h) :: s.own })
      else .ret (.bit false, { s with sh := x.2 })
    else .ret (.bit false, s)
  | .get _ r => .ret (.val (lookup s.got r), s)
/-- t = β + α • e on all rows of all other senders, in λ coordinates. -/
def MacOk (S : Par Pt R K) (lam : Nat) (q : Dlv Pt R L X O) (β : Tri Pt R O) (α : Pt → Nat → K) : Prop :=
  ∀ j ∈ q.2.1.W, j ≠ q.1 → ∀ k ∈ S.rows j, ∀ t, t < lam → q.2.2.2 j k t = β j k t + Mod.smul (α j t) (q.2.2.1 j k)
/-- The party tests a delivered list: own opening share, code, MACs and tags. It goes on after a failed test. -/
noncomputable def onList (S : Par Pt R K) (lam : Nat) (s : St Pt R Pb L X O) (q : Dlv Pt R L X O) :
    Prog (MH Pt R L X O) (MB Pt R K Pb X) (Bool × St Pt R Pb L X O) :=
  (inL (inR (call q.1))).bind fun α =>
    if (∃ β, (q.2.1, q.2.2.1 q.1, β) ∈ s.own ∧ MacOk S lam q β α) ∧ ∃ v, S.Code (S.com q.1) q.2.1.W q.2.2.1 v then
      (inR (checkEach (fun j => (q.2.1, q.2.2.1 j, none)) (q.2.1.W.filter (· ≠ q.1)))).map fun b =>
        (b, if b then { s with got := (q.2.1, S.value (S.com q.1) q.2.1.W q.2.2.1) :: s.got } else s)
    else .ret (false, s)
/-- The honest parties, with a cap of n deliveries in all. -/
noncomputable def parties (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat) :
    Proto (BH Pt L X O) (BB Pb O) (Dlv Pt R L X O) Bool (MH Pt R L X O) (MB Pt R K Pb X) where
  τ := Nat × (Pt → St Pt R Pb L X O)
  t0 := (n, fun _ => {})
  hon s q := (onCall S B (s.2 (who q)) q).map fun x => (x.1, (s.1, put s.2 (who q) x.2))
  net s q := if s.1 = 0 then Prog.fail else if B.cor q.1 then .ret (false, (s.1 - 1, s.2)) else
    (onList S lam (s.2 q.1) q).map fun x => (x.1, (s.1 - 1, put s.2 q.1 x.2))
abbrev EA (Pt R L X O A : Type) := Dlv Pt R L X O ⊕ (A ⊕ Unit)
abbrev EC (Pt R L X O C : Type) := Bool ⊕ (C ⊕ List (Pt × Msg Pt R L X O))
/-- **The MPC layer** on a source Y of shares with MACs. -/
noncomputable def engine (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) :=
  (parties S B lam n).on (Y.par (tags B.cor (Msg Pt R L X O)))

/-- The map on the visible part of row k, in committee c. -/
def visE (S : Par Pt R K) (v : Fix Pt R K X) (c : Nat) (r : Req Pt L X O) (k : R) : O := r.fn fun g => S.row c 0 (v.at (g, c)).1 k
def visM (v : Fix Pt R K X) (c : Nat) (r : Req Pt L X O) (i j : Pt) (k : R) (t : Nat) : O := r.fn fun g => (v.at (g, c)).2 i j k t
/-- The two messages of party x.1 for the request x.2.1 whose value is x.2.2. -/
noncomputable def sent (S : Par Pt R K) (cor : Pt → Bool) (v : Fix Pt R K X) (x : Pt × Req Pt L X O × O) :
    List (Pt × Msg Pt R L X O) :=
  let c := S.com x.1
  let e := fun k => if k ∈ S.rows x.1 then visE S v c x.2.1 k + Mod.smul (S.ell c k) x.2.2 else 0
  [(x.1, x.2.1, e, some fun j k t => if k ∈ S.rows x.1 then
      (if cor j then visM v c x.2.1 x.1 j k t + Mod.smul (v.keys j x.1 t) (e k) else visM v c x.2.1 x.1 j k t) else 0),
   (x.1, x.2.1, e, none)]
/-- All opening shares are the true ones, with the MAC values that were fixed. -/
def SimOk (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (v : Fix Pt R K X) (T : List (Pt × Msg Pt R L X O))
    (q : Dlv Pt R L X O) : Prop :=
  (q.1, q.2.1, q.2.2.1 q.1, none) ∈ T ∧ (∃ x, S.Code (S.com q.1) q.2.1.W q.2.2.1 x) ∧
    (∀ j ∈ q.2.1.W.filter (· ≠ q.1), cor j = true ∨ (j, q.2.1, q.2.2.1 j, none) ∈ T) ∧
    ∀ j ∈ q.2.1.W, j ≠ q.1 → ∀ k ∈ S.rows j, (cor j = true → q.2.2.1 j k = visE S v (S.com q.1) q.2.1 k) ∧
      ∀ t, t < lam → q.2.2.2 j k t = visM v (S.com q.1) q.2.1 j q.1 k t
noncomputable def step (S : Par Pt R K) (cor : Pt → Bool) (lam : Nat) (A C : Type) (s : Nat × Fix Pt R K X) :
    EA Pt R L X O (DN Pt R K X ⊕ A) →
      Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (EC Pt R L X O (View Pt R K X ⊕ C) × (Nat × Fix Pt R K X))
  | .inl q => if s.1 = 0 then Prog.fail else if cor q.1 then .ret (.inl false, (s.1 - 1, s.2)) else getLog.bind fun T =>
      if SimOk S cor lam s.2 (T.flatMap (sent S cor s.2)) q then
        .ask (.inl (.allow q.1 q.2.1)) fun _ => .ret (.inl true, (s.1 - 1, s.2))
      else .ret (.inl false, (s.1 - 1, s.2))
  | .inr (.inl (.inl (.set g c d))) => if s.2.1 (g, c) = none then
      .ret (.inr (.inl (.inl none)), (s.1, (put s.2.1 (g, c) (some d), s.2.2))) else Prog.fail
  | .inr (.inl (.inl (.keys a))) => if s.2.2 = none then .ret (.inr (.inl (.inl none)), (s.1, (s.2.1, some a))) else Prog.fail
  | .inr (.inl (.inl .look)) => .ret (.inr (.inl (.inl (some (s.2.at, s.2.keys)))), s)
  | .inr (.inl (.inr a)) => (inR (call a)).map fun c => (.inr (.inl (.inr c)), s)
  | .inr (.inr _) => getLog.map fun T => (.inr (.inr (T.flatMap (sent S cor s.2))), s)
noncomputable def sim (S : Par Pt R K) (cor : Pt → Bool) (lam n : Nat) (v0 : Fix Pt R K X) (A C : Type) :
    Simu (EA Pt R L X O (DN Pt R K X ⊕ A)) (EC Pt R L X O (View Pt R K X ⊕ C)) (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) :=
  ⟨Nat × Fix Pt R K X, (n, v0), step S cor lam A C⟩

/-- Each set lies in one committee, and rows of its parties, corrupt or not, determine the secret. -/
def Sets (S : Par Pt R K) (Q : List Pt → Prop) : Prop := S.Quorum (fun _ => false) Q
/-- No nonzero scalar kills a nonzero element, as in a vector space. -/
def Free (K O : Type) [CommRing K] [Mod K O] : Prop := ∀ (a : K) (d : O), Mod.smul a d = 0 → a = 0 ∨ d = 0
/-- A guess of one key succeeds with probability at most ε. -/
def Guess (Ω : Dist (Keys Pt K)) (lam : Nat) (ε : Rat) : Prop :=
  ∀ j i (a : Nat → K), Ω.Pr (fun ω => decide (∀ t, t < lam → ω j i t = a t)) ≤ ε

end Frm.Mac
