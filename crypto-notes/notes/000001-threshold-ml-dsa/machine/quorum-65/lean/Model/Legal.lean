import Model.Ideal
import Model.Game
namespace E2E
open Lean.Grind MM Fields Classical Skel
open MM.Share (LongOpens)

/-- Calls with their answers, the newest first. -/
abbrev VH := List (VQ × VA)
namespace VH
variable (h : VH)
def pars : List Par := h.reverse.filterMap fun x => match x.1 with | .new R => some R | _ => none
/-- Place i of run n has passed on the common parts cs. -/
def Passed (n : Nat) (i : Id) (cs : List Common) : Prop := ∃ x o first, (.reply n i x, .out (.pass o cs first)) ∈ h
def Joined (n : Nat) (i : Id) (src : Option Party) : Prop := ∃ l k a, (.join n i l k src, a) ∈ h
def Stored (n : Nat) (i : Id) (p : Party) (k : Key) (d : Vec) : Prop := ∃ a, (.store n i p k d, a) ∈ h
def Formed (n : Nat) (i : Id) (w : What) (v : Vec) : Prop := (.form n i w, .vec v) ∈ h
/-- All honest parties of S have formed w, with the entries e. -/
def All (R : Par) (n : Nat) (w : What) (e : Id → Vec) : Prop := ∀ j ∈ R.hon R.S, h.Formed n j w (e j)
def Parent (n m : Nat) (k : Key) (d : Vec) : Prop := ∃ i p j, h.Joined n i (some p) ∧ h.Stored m j p k d
inductive Root : Nat → Nat → Prop
  | self {n R} : h.pars[n]? = some R → R.kind = .keygen → Root n n
  | step {n m r k d} : h.Parent n m k d → Root m r → Root n r
def tbl : Table Bytes Y := h.filterMap fun x => match x with | (.hash b, .y y) => some (b, y) | _ => none
noncomputable def firsts (k : Kind) : List Nat :=
  (h.reverse.filterMap fun x => match x with
    | (.reply n _ _, .out (.pass ..)) => if (h.pars[n]?).map (·.kind) = some k then some n else none
    | _ => none).eraseDups
noncomputable def blocks : Nat := ((h.firsts .batch).map fun n => ((h.pars[n]?).map (·.K / 4)).getD 0).sum
end VH

def ShortP (R : Par) (e : Id → Vec) (lo len : Nat) (out : List FP) : Prop :=
  out.length = len ∧ ∀ t, t < len → Opens ptP R.f R.S (R.hon R.S) (fun j => (e j).p.getD (lo + t) 0) (out.getD t 0)
def LongP (R : Par) (e : Id → Vec) (len : Nat) (out : List FP) : Prop := out.length = len ∧
  LongOpens ptP R.f len R.S (R.hon R.S) (fun _ => R.hon R.S) (fun t j => (e j).p.getD t 0) (out.getD · 0)
def LongQ (R : Par) (e : Id → Vec) (len : Nat) (out : List Fq) : Prop := out.length = len ∧
  LongOpens ptQ R.f len R.S (R.hon R.S) (fun _ => R.hon R.S) (fun t j => (e j).q.getD t 0) (out.getD · 0)
def down (R' : Par) (j : Id) : Id := if R'.kind = .reshare then j - 128 else j
def Follows (R R' : Par) : Prop :=
  let G := if R'.kind = .reshare then R'.N else R'.S
  R'.kind ≠ .batch ∧ R.f = (if R'.kind = .reshare then R'.f' else R'.f) ∧ (∀ i ∈ R.S, ∃ j ∈ G, down R' j = i) ∧
    ∀ i : Id, i.val < 128 → R.C i = R'.C (if R'.kind = .reshare then i + 128 else i)

section
variable (E : Env) (h : VH)
/-- The table holds late shifts and all points for all positions, with the pairs o. -/
def seedTab (A : Mat) (μ : Y) (ψ : List FP) (ws : List (Nat → Fq)) (o : List (Sig.NP Int × Sig.NP Int)) : Prop := o.length = ws.length ∧
  ∀ j w c, ws[j]? = some w → o[j]? = some c → ∃ d ys, look h.tbl (gPt ψ j) = some d ∧
    (pickPts A μ (wShift A w d)).map (look h.tbl) = ys.map some ∧ selOf E (pickPts A μ (wShift A w d)) ys = some c
/-- The values out are read from a list that fits and holds more than f entries of honest holders, formed for forms with ok. -/
def Some (R : Par) (n : Nat) (ok : What → Prop) (out : List FP) : Prop :=
  ∃ (e : Id → Vec) (H : List Id), H.Nodup ∧ H ⊆ R.hon R.S ∧ R.f < H.length ∧ (∀ j ∈ H, ∃ w, ok w ∧ h.Formed n j w (e j)) ∧
    ∀ t, t < out.length → Fit ptP R.f H (fun j => (e j).p.getD t 0) (out.getD t 0)
def Picks (R : Par) (n : Nat) (cs : List Common) (I : List Nat) (L : Rows) : Prop :=
  ∃ m k d M e₀ wh tr μ o ψ, h.Parent n m k d ∧ h.All R n (.load k.ρ R.K) e₀ ∧ LongQ R e₀ (1536 * R.K) wh ∧
    (ψ.length = 10 ∧ Some h R n (· = .psi I M) ψ) ∧ look h.tbl k.pk = some tr ∧ look h.tbl (bytesOf tr ++ M) = some μ ∧
    seedTab E h (E.xa k.ρ) μ ψ ((nonces I).map (wFull (E.xa k.ρ) R cs wh)) o ∧ L = withKits I (R.kits cs I) (flatP o)
/-- All honest holders have formed load, and st was read from it. -/
def Loaded (R : Par) (n : Nat) (st : List FP) : Prop := ∃ ρ e, h.All R n (.load ρ R.K) e ∧ LongP R e 2816 st
def LegalForm (R : Par) (n : Nat) (i : Id) (cs : List Common) : What → Prop
  | .seed => R.kind = .keygen
  | .tz ρ d => R.kind = .keygen ∧ (∃ e sd, h.All R n .seed e ∧ ShortP R e 0 12 sd ∧ ρ = rhoOf sd) ∧
      ∀ j ρ' d' v, h.Formed n j (.tz ρ' d') v → d' = d
  | .tee V => R.kind = .keygen ∧ TieOk (.tie V) ∧ ∀ j V' v, h.Formed n j (.tee V') v → V' = V
  | .load ρ K => R.kind = .batch ∧ K = R.K ∧ ∃ m k d, h.Parent n m k d ∧ k.ρ = ρ
  | .psi I M => (R.kind = .batch ∧ ∃ st, Loaded h R n st) ∧ Shape I ∧ phNo I < R.nph cs ∧ Fresh (h.Formed n) I M
  | .v st I L => R.kind = .batch ∧ Loaded h R n st ∧ Picks E h R n cs I L
  | .row G I L => R.kind = .batch ∧ G = R.partySlot i ∧ ∃ vs, vs.length = 2 * (nonces I).length ∧ Some h R n (What.isV I) vs ∧
      L = (sides (R.kits cs I)).zip vs
  | .chk G I j _ => R.kind = .batch ∧ G = R.partySlot i ∧ j < (nonces I).length ∧ Tested (h.Formed n) I
  | .key I g _ => R.kind = .batch ∧ g < 2 * (nonces I).length ∧ Tested (h.Formed n) I
def LegalStore (R : Par) (n : Nat) (cs : List Common) (k : Key) (d : Vec) : Prop :=
  if R.kind = .keygen then ∃ e e' tt V, h.All R n (.tz k.ρ d) e ∧ LongQ R e 1536 tt ∧ h.All R n (.tee V) e' ∧
    ShortP R e' 0 2 [1, 1] ∧ k.t = moveT (E.xa k.ρ) tt (dOf d)
  else R.kind = .reshare ∧ d = (cs.getD 2 .nil).sum ∧ ∃ m d', h.Parent n m k d'
def VQ.final : VQ → Prop | .forge .. => True | .guess .. => True | _ => False
def Legal (cap : Caps) (q : VQ) : Prop :=
  (∀ x ∈ h, ¬ x.1.final) ∧ h.blocks ≤ cap.blk ∧ (h.firsts .keygen).length ≤ cap.kg ∧
  match q with
  | .hash _ => True
  | .new R => R.Ok
  | .join n i _ _ src => ∃ R, h.pars[n]? = some R ∧ i ∈ R.places ∧ R.C i = false ∧ (∀ s, ¬ h.Joined n i s) ∧
      if R.kind = .keygen ∨ i ∉ R.S then src = none else ∃ p m j k d R', src = some p ∧ h.Stored m j p k d ∧
        h.pars[m]? = some R' ∧ Follows R R' ∧ down R' j = i ∧ ∀ m' k' d', h.Parent n m' k' d' → m' = m ∧ k' = k ∧ d' = d
  | .reply n _ _ => n < h.pars.length
  | .fin n _ => n < h.pars.length
  | .peek n .. => n < h.pars.length
  | .form n i w => ∃ R cs, h.pars[n]? = some R ∧ h.Passed n i cs ∧ LegalForm E h R n i cs w
  | .encResp n i I x => ShutOk (h.Formed n) i I x
  | .store n i p k d => ∃ R cs, h.pars[n]? = some R ∧ h.Passed n i cs ∧ (∀ m j k' d', ¬ h.Stored m j p k' d') ∧
      LegalStore E h R n cs k d
  | .forge n k M _ => (∃ i p d, h.Stored n i p k d) ∧ h.Root n n ∧
      ∀ m j I M' v, h.Root m n → h.Formed m j (.psi I M') v → M' ≠ M
  | .guess n p G => ∃ m j k d, h.Stored m j p k d ∧ h.Root m n ∧ (G.L ≠ [] → G.k = k ∧ ∃ R, h.pars[m]? = some R ∧
      G.f = (if R.kind = .reshare then R.f' else R.f) ∧ G.f < G.L.length ∧ G.L.Nodup ∧
      ∀ i ∈ G.L, i.val < 128 ∧ ∃ j', j'.val % 128 = i.val ∧ h.Stored m j' (p.1, Fin.ofNat 128 i.val) k d)
end

noncomputable def guard (E : Env) (cap : Caps) (S : Sys VQ VA) : Sys VQ VA where
  σ := VH × S.σ
  init := S.init.map fun s => ([], s)
  step s q := if Legal E s.1 cap q then (S.step s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero
def Won (j : Nat) : VH → Prop
  | (.forge n .., .bit true) :: h => (VH.firsts h .keygen)[j]? = some n
  | (.guess n .., .bit true) :: h => (VH.firsts h .keygen)[j]? = some n
  | _ => False
noncomputable def wonAt (E : Env) (cap : Caps) (S : Sys VQ VA) (j : Nat) {α : Type} (T : Prog VQ VA α) : Rat :=
  (guard E cap S).init.E fun s => (T.run (guard E cap S).step s).Pr fun r => decide (Won j r.2.1)

end E2E
