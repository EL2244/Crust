import Freshet.Proof.Views.HideLin
/-! # Two locks: the game with every lock value as a call

The step of the game with the early reads (`step1`), written again so that each value of the locks that the step needs
is a call: the scalar behind an honest party's row (`rowVal`), the key of a full digest (`keyVal`), an element that only
goes into a point of `G` (`elem`), an honest call of `G` at a lock point (`named`), the adversary's calls of `G` and the
checks of a notarization (`adv`), and a mark before the vote that makes a digest full (`preFull`). A view's polynomials
are kept in the step's state by their known part alone; the free part belongs to the host.

Under `hostA`, which keeps the free parts and answers each call as the game would, this step is the game's
(`stepL_via`). Under the host of the named game, the free parts are read only through functionals, so that the
chance of a guess of an undetermined value is bounded by `Lin.hits_le`. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The free part of a view's polynomials. -/
abbrev Free (St : Setting) := Fin 4 → Fin (St.N - 2 * St.f) → Fin 1 → St.F
/-- The known part of a view's polynomials, as the adversary gives it. -/
abbrev Known (St : Setting) := Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F
/-- The known part as functions. -/
def knownP (ψ : Known St) : Fin 4 → St.F → St.F → St.F := fun k a b => poly2 (ψ k) a b
/-- The polynomials of a dealt view. -/
def fullP (ψ : Known St) (φ : Free St) : Fin 4 → St.F → St.F → St.F :=
  fun k a b => poly2 (ψ k) a b + Locks.shift St.x St.C (φ k) a b
/-- `Z` of the corrupt parties. -/
abbrev Zc (a : St.F) : St.F := Locks.Z St.x St.C a
/-- The scalar of the first lock's free part at the point `a`, for multipliers `α`. -/
def fstFun (α : Fin 2 → St.F) (a : St.F) : Module.Dual St.F (Free St) where
  toFun φ := ∑ l, (φ 0 l 0 + α 0 * φ 1 l 0 + α 1 * φ 2 l 0) * a ^ (l : ℕ)
  map_add' φ ψ := by simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c φ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
/-- The scalar of the second lock's free part at the point `a`. -/
def sndFun (a : St.F) : Module.Dual St.F (Free St) where
  toFun φ := ∑ l, φ 3 l 0 * a ^ (l : ℕ)
  map_add' φ ψ := by simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c φ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
/-- The functional behind a value of a lock at `(a, ·)`. -/
def lockFun (second : Bool) (α : Fin 2 → St.F) (a : St.F) : Module.Dual St.F (Free St) :=
  if second then sndFun a else fstFun α a
/-- The point of a party, or zero. -/
def ptOf : Option (Fin St.N) → St.F | some j => St.x j | none => 0

theorem shift_one {m : ℕ} (φ : Fin m → Fin 1 → St.F) (a b : St.F) :
    Locks.shift St.x St.C φ a b = Zc a * Zc b * ∑ l, φ l 0 * a ^ (l : ℕ) := by
  simp [Locks.shift, Zc]
theorem firstLock_full (ψ : Known St) (φ : Free St) (α : Fin 2 → St.F) (a b : St.F) :
    firstLock (fullP ψ φ) α a b = firstLock (knownP ψ) α a b + Zc a * Zc b * fstFun α a φ := by
  simp only [firstLock, fullP, knownP, shift_one, fstFun, LinearMap.coe_mk, AddHom.coe_mk]
  have e : ∑ l : Fin (St.N - 2 * St.f), (φ 0 l 0 + α 0 * φ 1 l 0 + α 1 * φ 2 l 0) * a ^ (l : ℕ) =
      ∑ l : Fin (St.N - 2 * St.f), φ 0 l 0 * a ^ (l : ℕ) + α 0 * ∑ l : Fin (St.N - 2 * St.f), φ 1 l 0 * a ^ (l : ℕ) +
        α 1 * ∑ l : Fin (St.N - 2 * St.f), φ 2 l 0 * a ^ (l : ℕ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [e]; ring
theorem second_full (ψ : Known St) (φ : Free St) (a b : St.F) :
    fullP ψ φ 3 a b = knownP ψ 3 a b + Zc a * Zc b * sndFun a φ := by
  simp [fullP, knownP, shift_one, sndFun]
end Freshet.Views

namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {St : Setting}

/-- The kinds of honest calls of `G` at a lock point: a tag toward party `j` (of the first or the second lock), the check of
a notarize vote, and the key check and the pad of a finalize vote. -/
inductive LLab (St : Setting) | tag (second : Bool) (j : Fin St.N) | check | key | pad
abbrev LLab.Ans : LLab St → Type
  | .tag .. => St.Tag | .check => Fin 32 → Fin 256 | .key => Fin 24 → Fin 256 | .pad => Share St
/-- The lock that a kind reads: the second for the finalize vote's calls. -/
def LLab.second : LLab St → Bool | .tag b _ => b | .check => false | .key => true | .pad => true
/-- The party whose point is the first argument of the element, or none for zero. -/
def LLab.at : LLab St → Option (Fin St.N) | .tag _ j => some j | _ => none
/-- The point of `G` of a kind, with its element. -/
def LLab.point : LLab St → Dig → Fin St.N → St.F → GIn St
  | .tag b j, dig, i, e => .tag dig b i j e | .check, dig, i, e => .check dig i e
  | .key, dig, i, e => .key dig i e | .pad, dig, i, e => .pad dig i e

/-- The calls of the step with every lock value as a call. -/
inductive LC (St : Setting)
  | pt (z : Point St) | deal (v : ℕ) (ψ : Known St)
  | rowVal (v : ℕ) (second : Bool) (α : Fin 2 → St.F) (i : Fin St.N) | keyVal (v : ℕ) (α : Fin 2 → St.F)
  | named (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N)
  | preFull (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) | adv (z : GIn St)
abbrev LC.Reply : LC St → Type
  | .pt z => z.Ans | .deal .. => Unit | .rowVal .. => St.F | .keyVal .. => St.F
  | .named _ _ lab _ _ => lab.Ans | .preFull .. => Unit | .adv z => z.Ans
/-- The programs of that step. -/
abbrev OL (St : Setting) := Prog (LC St) LC.Reply
def lH (x : Bytes) : OL St Out := call (LC.pt (.h x))
def lG (z : GIn St) : OL St z.Ans := call (LC.pt (.g z))

/-- The key of a full digest as the coefficients of a polynomial, from the known part and the key's scalar. -/
def keyFrom (P : Fin 4 → St.F → St.F → St.F) (α : Fin 2 → St.F) (L0 : St.F) : Fin (St.f + 1) → St.F :=
  keyPoly fun a b => firstLock P α a b + Zc a * Zc b * L0

/-- The reads when a digest becomes full, with the key as a call. -/
def touchL (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) : OL St Unit :=
  match s.locks v, s.keys (v / St.L), (s.tabs i (v / St.L)).bind fun t => entAt t.2 v with
  | some P, some k, some (_, w1) => do
    let α : Fin 2 → St.F ← lG (.mult dig)
    let L0 ← call (LC.keyVal v α)
    let salt ← lG (.salt dig (keyFrom P α L0))
    let mu ← digest lH (PK.of a k.t) (Core.formatted salt (St.body M))
    let _ ← challengeOf lH mu w1
    pure ()
  | _, _, _ => pure ()

/-- The checks of a notarization, as calls of the adversary's kind. -/
def passesL (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F) (listed : Finset (Fin St.N))
    (chks : Fin St.N → Fin 32 → Fin 256) : OL St Prop := do
  let ok ← each St.N fun j => do
    let h ← call (LC.adv (.check dig j (Locks.evalRow φ (St.x j))))
    pure (chks j = h)
  pure (listed.card = St.T ∧ (∀ j ∈ listed, ok j) ∧ ∀ j ∈ listed, j ∉ St.C → s.v1 j v = some (M, dig, chks j))

variable (St)
/-- **The step with every lock value as a call.** The state keeps the known part of each view's polynomials. -/
def stepL (a : Rho × Mat) : (m : Move St) → State St → OL St (m.Reply × State St)
  | .hash x, s => (·, s) <$> lH x
  | .oracle z, s => (·, s) <$> call (LC.adv z)
  | .key κ r o, s => if κ < St.U ∧ s.keys κ = none then do
      let sh ← sample St.S.share
      let coins ← sample (unif (St.C → Share St))
      let t := image a.2 (rotP r sh) + o
      pure (some (t, coins), { s with keys := update s.keys κ (some ⟨sh, r, t, coins⟩) })
    else pure (none, s)
  | .table κ g, s => if (s.keys κ).isSome ∧ ∀ n, s.nonces κ n = none then do
      let ys ← sample (each St.L fun _ => St.S.nonce)
      let coins ← sample (unif (Fin St.L → St.C → Share St))
      let xs := fun n => St.S.form (image a.2 (rotP (g n) (ys n)))
      let ns : ℕ → Option (Nonce St) := fun n =>
        if h : n < St.L then some ⟨ys ⟨n, h⟩, g ⟨n, h⟩, coins ⟨n, h⟩⟩ else none
      pure (some fun n => (xs n, coins n), { s with nonces := update s.nonces κ ns })
    else pure (none, s)
  | .entry i κ extra ents, s => if i ∉ St.C ∧ (s.nonces κ 0).isSome ∧ s.tabs i κ = none ∧ Rising (ents κ) then do
      let tab ← lG (.table extra ents)
      pure (true, { s with tabs := update s.tabs i (update (s.tabs i) κ (some (tab, ents κ))) })
    else pure (false, s)
  | .deal v ψ, s => if s.locks v = none then do
      call (LC.deal v ψ)
      pure (true, { s with locks := update s.locks v (some (knownP ψ)) })
    else pure (false, s)
  | .notarize i v M, s => match s.locks v, s.tabs i (v / St.L) with
    | some P, some (tab, ent) => if i ∉ St.C ∧ St.view M = v ∧ s.v1 i v = none ∧ (entAt ent v).isSome then do
        let dig ← lG (.digest (List.ofFn tab ++ M))
        let α : Fin 2 → St.F ← lG (.mult dig)
        if (notarizers s v dig).card + 1 = St.D then call (LC.preFull v dig α) else pure ()
        let tags ← each St.N fun j => call (LC.named v α (.tag false j) dig i)
        let chk ← call (LC.named v α .check dig i)
        let L ← call (LC.rowVal v false α i)
        let s' := { s with v1 := update s.v1 i (update (s.v1 i) v (some (M, dig, chk))) }
        if (notarizers s' v dig).card = St.D then touchL a s' i v M dig else pure ()
        pure (some ⟨fun b => firstLock P α (St.x i) b + Zc (St.x i) * Zc b * L, tags, chk⟩, s')
      else pure (none, s)
    | _, _ => pure (none, s)
  | .finalize i v M φ listed chks, s =>
    match s.locks v, s.keys (v / St.L), s.tabs i (v / St.L) with
    | some P, some k, some (tab, ent) =>
      match entAt ent v with
      | some (n, w1) =>
        match s.nonces (v / St.L) n with
        | some ⟨ny, ng, ncoins⟩ =>
          if i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none then do
            let dig ← lG (.digest (List.ofFn tab ++ M))
            let ok ← passesL s v M dig φ listed chks
            if ok then do
              let salt ← lG (.salt dig φ)
              let mu ← digest lH (PK.of a k.t) (Core.formatted salt (St.body M))
              let (_, c) ← challengeOf lH mu w1
              let tags ← each St.N fun j => call (LC.named v 0 (.tag true j) dig i)
              let check ← call (LC.named v 0 .key dig i)
              let pad ← call (LC.named v 0 .pad dig i)
              let L ← call (LC.rowVal v true 0 i)
              let share := rot ng (shareOf (modq ny.1) ncoins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i))
              pure (some ⟨fun b => P 3 (St.x i) b + Zc (St.x i) * Zc b * L, tags, check, share + pad⟩,
                { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })
            else pure (none, s)
          else pure (none, s)
        | none => pure (none, s)
      | none => pure (none, s)
    | _, _, _ => pure (none, s)
variable {St}

/-! ## The host that answers as the game does -/
/-- Its state: the table of both oracles, and the known and free parts of each dealt view. -/
abbrev SA (St : Setting) := PTab St × (ℕ → Option (Known St)) × (ℕ → Option (Free St))
/-- A lock's value at `(a, x_i)`, from the known and free parts. -/
def elemOf (ψ : Known St) (φ : Free St) (second : Bool) (α : Fin 2 → St.F) (a : St.F) (i : Fin St.N) : St.F :=
  if second then fullP ψ φ 3 a (St.x i) else firstLock (fullP ψ φ) α a (St.x i)
/-- A lock's value at `(a, x_i)` for the parts of view `v`, or zero before the deal. -/
def elemAt (ψs : ℕ → Option (Known St)) (φs : ℕ → Option (Free St)) (v : ℕ) (second : Bool) (α : Fin 2 → St.F)
    (a : St.F) (i : Fin St.N) : St.F :=
  match ψs v, φs v with
  | some ψ, some φ => elemOf ψ φ second α a i
  | _, _ => 0
theorem elemAt_some {ψs : ℕ → Option (Known St)} {φs : ℕ → Option (Free St)} {v : ℕ} {ψ : Known St} {φ : Free St}
    (h2 : ψs v = some ψ) (h3 : φs v = some φ) (second : Bool) (α : Fin 2 → St.F) (a : St.F) (i : Fin St.N) :
    elemAt ψs φs v second α a i = elemOf ψ φ second α a i := by simp [elemAt, h2, h3]
variable (St)
/-- **The host that answers as the game does.** -/
def hostA : (c : LC St) → SA St → PMF (c.Reply × SA St)
  | .pt z, (T, ψs, φs) => (ro Point.law z T).map fun r => (r.1, r.2, ψs, φs)
  | .deal v ψ, (T, ψs, φs) => match φs v with
    | some _ => .pure ((), T, ψs, φs)
    | none => (PMF.uniformOfFintype (Free St)).map fun φ => ((), T, update ψs v (some ψ), update φs v (some φ))
  | .rowVal v second α i, (T, ψs, φs) => .pure ((match φs v with | some φ => lockFun second α (St.x i) φ | none => 0), T, ψs, φs)
  | .keyVal v α, (T, ψs, φs) => .pure ((match φs v with | some φ => fstFun α 0 φ | none => 0), T, ψs, φs)
  | .named v α (.tag b j) dig i, (T, ψs, φs) =>
    (ro Point.law (.g (.tag dig b i j (elemAt ψs φs v b α (St.x j) i))) T).map fun r => (r.1, r.2, ψs, φs)
  | .named v α .check dig i, (T, ψs, φs) =>
    (ro Point.law (.g (.check dig i (elemAt ψs φs v false α 0 i))) T).map fun r => (r.1, r.2, ψs, φs)
  | .named v α .key dig i, (T, ψs, φs) =>
    (ro Point.law (.g (.key dig i (elemAt ψs φs v true α 0 i))) T).map fun r => (r.1, r.2, ψs, φs)
  | .named v α .pad dig i, (T, ψs, φs) =>
    (ro Point.law (.g (.pad dig i (elemAt ψs φs v true α 0 i))) T).map fun r => (r.1, r.2, ψs, φs)
  | .preFull .., σ => .pure ((), σ)
  | .adv z, (T, ψs, φs) => (ro Point.law (.g z) T).map fun r => (r.1, r.2, ψs, φs)
end Freshet.Views
