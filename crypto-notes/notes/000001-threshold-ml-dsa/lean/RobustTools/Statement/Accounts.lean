import RobustTools.Statement.Forms
import SeedEngine.Statement.Spare
/-! # Tools for robust signers on seeds: veils, the view of an account, and the verdict

In step 4 of an account each holder `l` sends `Δ(l) + ω(l)`. The *veil* `ω` sums pieces of the sets that hold the prover `j`, under a label
that reads `j` and the digest of the summary. This file holds part (b) of Lemma A in two games, and the verdict of the coordinator.
`Veils` covers answers on any points of degree `f`. `Accounts` adds the masks and the messages of honest provers. There a summary of a
corrupt prover may read the values of the hidden masks of all accounts in any way that keeps degree `f`. For summaries that read the
same streams at other offsets or moduli, take `Veils` first and then `Accounts` with no answer. A second message on one statement is a
foul, so a caller whose parties may be asked again keeps the first message. The degree and the values on `C` are promises of the
caller, which `DescribedWires`, `LiesClosed` and `TrueAnswers` serve.

Signatures stand outside these games. A holder answers only on a valid signature of the prover, and an honest prover signs only a
summary of its own message. So off a forgery the caller keeps the promise on honest provers. `Statement.Certificates` has the step to
unforgeability. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Sets lagrange)
open scoped Polynomial ENNReal

/-- The point of `l` on the veil of the prover `j`, from the pieces of the sets that hold `j`. -/
def veil {H K : Type} [Fintype H] [CommRing K] (π : Points H K) {f : ℕ} (a : K) (j : H) (p : Sets H f → K) (l : H) : K :=
  π.point a (only (holding f {j}) p) l
/-- The hidden family holds `C` and spans beside each holder, as the family of all sets that hold `C` does. -/
def HidesAll {H : Type} {f : ℕ} (C : Finset H) (F : Finset (Sets H f)) : Prop := Hides C F ∧ ∀ j, Spans (insert j C) F

/-- **A veil has degree `f` and is zero at `p_j`. Its hidden part takes each polynomial that is zero on `C` and at `j`,** and is uniform among
them. -/
def VeilLaw : Prop := ∀ (H K : Type) [Fintype H] [CommRing K] [Fintype K] (π : Points H K) (f : ℕ) (a : K) (C : Finset H)
    (F : Finset (Sets H f)) (j : H), π.Slot a →
  (∀ p p' : Sets H f → K, π.Shares (π.x j) Set.univ f (veil π a j p) 0 ∧ veil π a j (p + p') = veil π a j p + veil π a j p') ∧
  (HidesAll C F → (∀ y, (Lies π Set.univ f y ∧ ∀ l ∈ insert j C, y l = 0) ↔ ∃ p, veil π a j (only F p) = y) ∧
    (unif (Sets H f → K)).map (fun p => veil π a j (only F p)) =
      given (unif (H → K)) fun y => Lies π Set.univ f y ∧ ∀ l ∈ insert j C, y l = 0)

/-- Labels, which stand for digests of summaries, and rings with their points and a slot. -/
structure Veiling (H : Type) (f : ℕ) where
  (Label Rg : Type)
  K : Rg → Type
  [labels : Fintype Label] [rings : Fintype Rg] [ring : ∀ c, CommRing (K c)] [fin : ∀ c, Fintype (K c)]
  pts : ∀ c, Points H (K c)
  slot : ∀ c, K c
  corrupt : Finset H
  hidden : Finset (Sets H f)

attribute [instance] Veiling.labels Veiling.rings Veiling.ring Veiling.fin

namespace Veiling
variable {H : Type} [Fintype H] {f : ℕ} (G : Veiling H f)
def Ok : Prop := HidesAll G.corrupt G.hidden ∧ ∀ c, (G.pts c).Slot (G.slot c)
/-- One value for each ring. -/
abbrev Vals := (c : G.Rg) → G.K c
/-- The streams of veils, by prover and label. -/
abbrev Table := H → G.Label → (c : G.Rg) → Sets H f → G.K c
/-- The answers so far, by prover, label and holder. -/
abbrev Said := H → G.Label → H → Option G.Vals
variable {G}
/-- The true answer of `l`, where `y` holds the points of `Δ` plus the known part of the veil. -/
def answer (w : G.Table) (j : H) (g : G.Label) (l : H) (y : G.Vals) : G.Vals := fun c =>
  y c + veil (G.pts c) (G.slot c) j (only G.hidden (w j g c)) l
/-- The simulated answer, from the true values `y` on `C` and uniform values `u`. A holder repeats its answer, and an honest prover gives
zero. The first `f + 1 - |C ∪ j|` other answers are uniform, and later ones lie on the polynomial through these values. -/
def Said.next (s : G.Said) (j : H) (g : G.Label) (l : H) (y : G.corrupt → G.Vals) (u : G.Vals) : G.Vals :=
  let E : Finset H := {l' ∉ insert j G.corrupt | s j g l' ≠ none}
  (s j g l).getD <| if l = j then 0 else if #E + #(insert j G.corrupt) ≤ f then u else fun c =>
    lagrange (G.pts c).x (insert j G.corrupt ∪ E)
      (fun l' => if h : l' ∈ G.corrupt then y ⟨l', h⟩ c else if l' = j then 0 else (s j g l').getD 0 c) ((G.pts c).x l)
def Said.note (s : G.Said) (j : H) (g : G.Label) (l : H) (m : G.Vals) : G.Said := update s j (update (s j) g (update (s j g) l (some m)))
variable (G) in
/-- Holder `l` answers on a summary of `j` with the label `g`, for the points `y` of all holders. -/
structure Call where (j : H) (g : G.Label) (l : H) (y : H → G.Vals)
variable (G) in
structure Log where (said : G.Said) (first : H → G.Label → Option (H → G.Vals)) (foul : Prop)
/-- The promises: an honest holder, one set of points for each prover and label, degree `f`, and a zero at an honest prover. -/
def Log.Fouls (L : G.Log) (x : G.Call) : Prop := x.l ∈ G.corrupt ∨ (∃ y, L.first x.j x.g = some y ∧ y ≠ x.y) ∨
  (∃ c, ¬ Lies (G.pts c) Set.univ f (x.y · c)) ∨ (x.j ∉ G.corrupt ∧ x.y x.j ≠ 0)
def ideal (x : G.Call) (L : G.Log) : PMF (G.Vals × G.Log) := (unif G.Vals).map fun u =>
  let m := L.said.next x.j x.g x.l (fun l => x.y l) u
  (m, ⟨L.said.note x.j x.g x.l m, update L.first x.j (update (L.first x.j) x.g (some x.y)), L.foul ∨ L.Fouls x⟩)
end Veiling

/-- **Veiled answers** (Lemma A (b), step 4). Off a foul, the true answers and the simulation from the values on `C` give each caller one
distribution. -/
def Veils : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Veiling H f), G.Ok → ∀ (α : Type) (A : Prog G.Call (fun _ => G.Vals) α),
  Within ((unif G.Table).bind fun w => fixed (fun x => Veiling.answer w x.j x.g x.l (x.y x.l)) A)
    (lawWith Veiling.ideal A ⟨fun _ _ _ => none, fun _ _ => none, False⟩) (·.foul) 0

/-! ## Messages and answers -/

/-- The rings of the checks with their points, the rings `P` in which the points of inner forms lie, digests of statements and of
summaries, and caps on inputs and levels. -/
structure Accounting (H : Type) (f : ℕ) extends Checks where
  (Dg Sm : Type)
  P : Rg → Type
  [dg : Fintype Dg] [sm : Fintype Sm] [small : ∀ c, CommRing (P c)] [small' : ∀ c, Fintype (P c)]
  emb : ∀ c, P c →+* K c
  (ptsP : ∀ c, Points H (P c)) (pts : ∀ c, Points H (K c)) (slot : ∀ c, P c)
  (wide deep : ℕ)
  corrupt : Finset H
  hidden : Finset (Sets H f)

attribute [instance] Accounting.dg Accounting.sm Accounting.small Accounting.small'

namespace Accounting
open Checks
variable {H : Type} [Fintype H] {f : ℕ} (G : Accounting H f)
abbrev veils : Veiling H f :=
  { Label := G.Sm, Rg := G.Rg, K := G.K, pts := G.pts, slot := fun c => G.emb c (G.slot c), corrupt := G.corrupt, hidden := G.hidden }
def Fine : Prop := G.toChecks.Ok ∧ HidesAll G.corrupt G.hidden ∧ ∀ c, (G.ptsP c).Slot (G.slot c) ∧ ∀ l, G.emb c ((G.ptsP c).x l) = (G.pts c).x l
/-- The streams of masks, by prover and digest of the statement: for inputs in `P`, and whole ones for other inputs, levels and `x₀`. -/
abbrev Masks := H → G.Dg → (c : G.Rg) →
  (Fin G.wide → Sets H f → G.P c) × (Fin G.wide ⊕ Option (Fin G.deep × Fin 15) → Sets H f → G.K c)
set_option synthInstance.maxSize 1024 in
instance : Fintype G.Masks := inferInstance
instance : Fintype G.veils.Table := inferInstance
instance : Nonempty (G.Masks × G.veils.Table) := ⟨0, 0⟩
variable {G}
/-- The hand `h` of `l`, with the hidden parts of the masks of `j` under `st` added. -/
def masked (w : G.Masks) (j : H) (st : G.Dg) (S : G.Statement) (l : H) (h : G.Hand) : G.Hand := fun c =>
  let whole (a) := (G.pts c).point (G.emb c (G.slot c)) (only G.hidden ((w j st c).2 a)) l
  ((h c).1, fun a => (h c).2 a + match a with
    | .input i => if k : i < G.wide then
        if i < (S c).small then G.emb c ((G.ptsP c).point (G.slot c) (only G.hidden ((w j st c).1 ⟨i, k⟩)) l) else whole (.inl ⟨i, k⟩)
      else 0
    | .level n m => if k : n < G.deep ∧ m < 15 then whole (.inr (some (⟨n, k.1⟩, ⟨m, k.2⟩))) else 0
    | .last => whole (.inr none))
/-- A simulated part: uniform values at the places in use, from `P` for the first inputs. -/
def drawn (S : G.Statement) (t : G.Talk) : PMF G.Part :=
  (unif ((c : G.Rg) → (Fin G.wide → G.P c × G.K c) × (Fin 15 → G.K c))).map fun u c m =>
    if Used S c t.length m then
      if t.length = 0 then
        if k : m < G.wide then (if m < (S c).small then G.emb c ((u c).1 ⟨m, k⟩).1 else ((u c).1 ⟨m, k⟩).2) else 0
      else if k : m < 15 then (u c).2 ⟨m, k⟩ else 0
    else 0
variable (G) in
/-- An honest `j` proves the statement `S` with the digest `st`, where `h` holds the hands of all holders with the known parts of the masks.
Or holder `l` answers on a summary of `j` with the digest `sm`, where `y` gives the points of `Δ` plus the known part of the veil, from the
streams of masks. -/
inductive Act
  | prove (j : H) (st : G.Dg) (S : G.Statement) (h : H → G.Hand)
  | answer (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals)
@[reducible] def Act.Ans : G.Act → Type | .prove .. => Option G.Talk | .answer .. => G.veils.Vals
variable (G) in
/-- The answers, the points under each label, the accounts of honest provers, and whether the caller has fouled. -/
structure Log where
  (said : G.veils.Said) (first : H → G.Sm → Option (G.Masks → H → G.veils.Vals))
  (proved : H → G.Dg → Option (G.Statement × (H → G.Hand) × Option G.Talk)) (foul : Prop)
def Log.start : G.Log := ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none, False⟩
/-- The promises. An honest prover sends one message for each `st`, on a valid statement within the caps, with hands that fit degree `f`,
rows that are zero on its points, and its first inputs in `P`. A label serves one set of points. For a corrupt prover these have degree `f`, and
those on `C` read no hidden stream. For an honest prover they are those of a message that it has sent. -/
def Log.Fouls (L : G.Log) : G.Act → Prop
  | .prove j st S h => j ∈ G.corrupt ∨ L.proved j st ≠ none ∨ ¬ (Valid S ∧ Straight S ∧ depth S ≤ G.deep ∧ Sound S (h j) (part S [] (h j)) ∧
      ∀ c, (S c).inner.length ≤ G.wide ∧ Fit (G.pts c) (G.forms c) Set.univ f (h · c) ∧
        ∀ i < (S c).small, part S [] (h j) c i ∈ (G.emb c).range)
  | .answer j sm l y => l ∈ G.corrupt ∨ (∃ y', L.first j sm = some y' ∧ y' ≠ y) ∨
      if j ∈ G.corrupt then ∃ w, (∃ c, ¬ Lies (G.pts c) Set.univ f (y w · c)) ∨ ∃ l' ∈ G.corrupt, y w l' ≠ y 0 l'
      else ¬ ∃ st S h t, L.proved j st = some (S, h, some t) ∧ ∃ k : H → G.veils.Vals,
        (∀ c, (G.pts c).Shares ((G.pts c).x j) Set.univ f (k · c) 0) ∧ ∀ w l c, y w l c = delta S t c (masked w j st S l (h l) c) + k l c

variable {Q : Type} {R : Q → Type} (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))
/-- The honest steps on the streams `w` and `ω`. Calls of the type `Q` pass on. -/
def real (w : G.Masks) (ω : G.veils.Table) : (x : Q ⊕ G.Act) → Prog Q R (Two R Act.Ans x)
  | .inl z => call z
  | .inr (.prove j st S h) => Checks.prove S hash (masked w j st S j (h j)) st
  | .inr (.answer j sm l y) => pure (Veiling.answer ω j sm l (y w l))
/-- The simulation. A message reads the shape of the statement alone, and an answer reads the values on `C` alone. -/
def ideal : (x : Q ⊕ G.Act) → G.Log → Prog Q R (Two R Act.Ans x × G.Log)
  | .inl z, L => (·, L) <$> call z
  | .inr (.prove j st S h), L => do
    let t ← talk S hash (fun t => sample (drawn S t)) (depth S + 2) st []
    pure (t, { L with proved := update L.proved j (update (L.proved j) st (some (S, h, t))), foul := L.foul ∨ L.Fouls (.prove j st S h) })
  | .inr (.answer j sm l y), L => do
    let u ← sample (unif G.veils.Vals)
    let m := L.said.next j sm l (fun l' => y 0 l') u
    pure (m, { L with
      said := L.said.note j sm l m, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) })
end Accounting

/-- **The view of accounts** (Lemma A (b)). Whatever answers the hash, the honest steps on uniform streams and the simulation give each
caller one distribution off a foul. -/
def Accounts : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ G.Act) (Two R Accounting.Act.Ans) α),
  Within ((unif (G.Masks × G.veils.Table)).bind fun w => E.law (A.via (Accounting.real hash w.1 w.2)))
    (E.law (A.serve (Accounting.ideal hash) .start)) (·.foul) 0

/-- **Honest holders send points of one polynomial** (Lemma A (c), first half). If the hands fit degree `f` on a set of holders, then so
do the values `Δ(l) + ω(l)`, and they share `Δ(j)` at `p_j` if the set holds the prover. -/
def TrueAnswers : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Checks) (c : G.Rg) (π : Points H (G.K c)) (a : G.K c) (M : Set H)
    (Δ : G.Held c → G.K c) (h : H → G.Held c) (j : H) (p : Sets H f → G.K c), Affine (G.forms c) Δ → Fit π (G.forms c) M f h →
  Lies π M f (fun l => Δ (h l) + veil π a j p l) ∧ (j ∈ M → π.Shares (π.x j) M f (fun l => Δ (h l) + veil π a j p l) (Δ (h j)))

/-- **The verdict.** Let the true points `y` of all holders share `v` at the point `a`, and let honest holders send their true points.
The zero of an honest prover is such a point. If the values `z` of `2f + 1` holders fit a polynomial `g` of degree `f`, then `g(a) = v`, and each holder whose
value is off is corrupt. Among `3f + 1` holders the honest ones give such a set. -/
def Verdict : Prop := ∀ (H K : Type) [Fintype H] [CommRing K] (π : Points H K) (f : ℕ) (C : Finset H) (a v : K) (y z : H → K), #C ≤ f →
  π.Shares a Set.univ f y v → (∀ l ∉ C, z l = y l) →
    (∀ (T : Finset H) (g : K[X]), 2 * f + 1 ≤ #T → g.natDegree ≤ f → (∀ l ∈ T, g.eval (π.x l) = z l) →
      g.eval a = v ∧ ∀ l, g.eval (π.x l) ≠ z l → l ∈ C) ∧
    (Fintype.card H = 3 * f + 1 → 2 * f + 1 ≤ #Cᶜ ∧ Lies π ↑Cᶜ f z)

/-- **The own value of an honest prover is zero,** on a whole message of honest code on true rows. -/
def OwnValue : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Checks) (S : G.Statement) (t : G.Talk) (c : G.Rg) (π : Points H (G.K c))
    (a : G.K c) (h : G.Hand) (j : H) (p : Sets H f → G.K c), G.Ok → Checks.Valid S → t.length = Checks.depth S + 2 →
  (∀ n (hn : n < t.length), t[n].1 = Checks.part S (t.take n) h) → Checks.Sound S h (Checks.part S [] h) →
    Checks.delta S t c (h c) + veil π a j p j = 0

/-- **An account ends with the right name** (Lemma A (a) and (c), on values). Let the hands fit degree `f`, let honest holders send
`Δ(l) + ω(l)` on a whole message, and let `2f + 1` values fit `g` in the ring `c`. If the message is that of honest code on true rows, `g` is zero
at `p_j`. If a row of this ring is false and the message is not fooled, `g` is not zero there. -/
def AccountVerdict : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Checks) (S : G.Statement) (t : G.Talk) (c : G.Rg) (π : Points H (G.K c))
    (a : G.K c) (C T : Finset H) (h : H → G.Hand) (j : H) (p : Sets H f → G.K c) (z : H → G.K c) (g : (G.K c)[X]),
  G.Ok → Checks.Valid S → Checks.Straight S → t.length = Checks.depth S + 2 → Fit π (G.forms c) Set.univ f (h · c) → #C ≤ f →
  (∀ l ∉ C, z l = Checks.delta S t c (h l c) + veil π a j p l) → 2 * f + 1 ≤ #T → g.natDegree ≤ f → (∀ l ∈ T, g.eval (π.x l) = z l) →
    ((∀ n (hn : n < t.length), t[n].1 = Checks.part S (t.take n) (h j)) → Checks.Sound S (h j) (Checks.part S [] (h j)) →
      g.eval (π.x j) = 0) ∧
    (¬ (S c).Holds ((S c).wires (h j c) (Checks.said t c 0)) → ¬ Checks.Fooled S t (h j) → g.eval (π.x j) ≠ 0)

end RobustTools
