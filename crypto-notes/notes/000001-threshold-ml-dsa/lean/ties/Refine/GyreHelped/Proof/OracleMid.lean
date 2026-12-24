import Refine.GyreHelped.Proof.OracleTools
import Refine.GyreHelped.Proof.GameEnd
/-! # The game between the code and the model -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {N : ℕ}

/-- The two parts of a stream. -/
abbrev Blk (N : ℕ) := Head × Tail N
/-- The pairs of honest holders. -/
abbrev Hon (C : Finset (Fin N)) := {x : Fin N × Fin N // x.1 < x.2 ∧ x.1 ∉ C ∧ x.2 ∉ C}
/-- A point of `g`, the streams of all honest pairs under a digest, or the seed of an honest holder under a digest. -/
inductive Spot (C : Finset (Fin N)) | pub (z : Point) | grp (d : Bytes) | seed (d : Bytes) (j : {j // j ∉ C})
abbrev Spot.V {C : Finset (Fin N)} : Spot C → Type
  | .pub z => z.V N
  | .grp _ => Hon C → Blk N
  | .seed .. => Head
def Spot.law {C : Finset (Fin N)} : (z : Spot C) → PMF z.V
  | .pub z => z.law N
  | .grp _ => unif (Hon C → Blk N)
  | .seed .. => unif Head
abbrev Split (C : Finset (Fin N)) := Prog (Spot C) Spot.V
/-- A program on `g` alone. -/
def pub {α : Type} {C : Finset (Fin N)} (p : Reading N α) : Split C α := p.via fun z => call (R := Spot.V) (.pub z)
/-- A table of `g`, with nothing hidden drawn yet. -/
def emb (C : Finset (Fin N)) (T : Table N) : Tab (Spot.V (C := C))
  | .pub z => T z
  | .grp _ => none
  | .seed .. => none

/-- The stream of the pair `(a, b)`, and zero if it is no honest pair. -/
def streamOf {C : Finset (Fin N)} (u : Hon C → Blk N) (a b : Fin N) : ℕ → Fq :=
  if h : a < b ∧ a ∉ C ∧ b ∉ C then joinParts (u ⟨(a, b), h⟩).1 (u ⟨(a, b), h⟩).2 else 0
def conv1 {C : Finset (Fin N)} (u : Hon C → Blk N) : Pairs N (Fin 308 → Fq) := fun a b c => streamOf u a b c
def conv2 {C : Finset (Fin N)} (u : Hon C → Blk N) : Pairs N (Vec 5 Fq × Vec 6 Fq) := fun a b =>
  (fun c => streamOf u a b c, fun c => streamOf u a b (1280 + c))
def conv3 {C : Finset (Fin N)} (S : List (Fin N)) (u : Hon C → Blk N) : Pairs N (Third N) := fun a b => .of S (streamOf u a b)
/-- The seed that the first eleven values give. -/
def seedOf (h : Head) : F11 := elem fun b => h ⟨b, by omega⟩
def drawInp (k : Bytes) (d : Bytes) (j : Fin N) : Inp := (label "draw", [k, d, le 4 j])

/-- The values of `f` along a list. -/
def gather {Q ι A : Type} {R : Q → Type} [Zero A] (f : ι → Prog Q R A) : List ι → Prog Q R (ι → A)
  | [] => pure 0
  | i :: l => do let a ← f i; let r ← gather f l; pure (update r i a)
/-- The hidden spots as points of `g`, under the pair keys `key`. -/
def ren {C : Finset (Fin N)} (key : Fin N → Fin N → Bytes) : (z : Spot C) → Reading N z.V
  | .pub z => call z
  | .grp d => gather (fun x : Hon C => do
      let h ← call (R := Point.V N) (.head (padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d))
      let t ← call (R := Point.V N) (.tail (padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d))
      pure (h, t)) univ.toList
  | .seed d j => call (R := Point.V N) (.head (drawInp (key j j) d j.1))
/-- The point `z` holds a hidden spot under the pair keys `key`. -/
def Hid (C : Finset (Fin N)) (key : Fin N → Fin N → Bytes) (z : Point) : Prop :=
  (∃ (x : Hon C) (d : Bytes), z = .head (padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d) ∨ z = .tail (padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d)) ∨
    ∃ j ∉ C, ∃ d, z = .head (drawInp (key j j) d j)

section Host
variable (P : Setting) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11) (share : Fin P.N → Layer.KeyShare lock P.N)
  (key : Fin P.N → Fin P.N → Bytes)
abbrev Recs (P : Setting) := List (Layer.NonceRec lock P.N)
/-- The model's signers, with pads, seeds and `G` read under the digest `d`. -/
def back1 (ns : Recs P) (n : ℕ) (j : Fin P.N) (msg d : Bytes) : Split C (Option (Fin 308 → Fq) × Recs P) :=
  match ns[n]? with
  | some r => if j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none then do
      let u ← call (R := Spot.V) (.grp d)
      pure (some (send1 (r.share j) (padsOf (r.S \ C) (conv1 u) j)), ns.set n { r with msg1 := update r.msg1 j (some msg) })
    else pure (none, ns)
  | none => pure (none, ns)
def back2 (ns : Recs P) (n : ℕ) (j : Fin P.N) (e : Fin 308 → Fq) (d : Bytes) : Split C (Option (Vec 5 Fq × Vec 6 Fq) × Recs P) :=
  match ns[n]? with
  | some r =>
    match r.msg1 j with
    | some msg => if r.e2 j = none then do
        let u ← call (R := Spot.V) (.grp d)
        pure (some (send2 r.S j (r.share j) (share j) P.a.2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e))
          (padsOf (r.S \ C) (conv2 u) j)), ns.set n { r with e2 := update r.e2 j (some e) })
      else pure (none, ns)
    | none => pure (none, ns)
  | none => pure (none, ns)
def back3 (S : List (Fin P.N)) (ns : Recs P) (n : ℕ) (j : {j // j ∉ C}) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (d : Bytes) :
    Split C (Option (Third P.N) × Recs P) :=
  match ns[n]? with
  | some r =>
    match r.msg1 j, r.e2 j with
    | some msg, some e => if r.v3 j = none then
        let c := Wrapped.chal H (P.mu msg) (Layer.highOfPacked r.d e)
        let ns' := ns.set n { r with v3 := update r.v3 j (some (psi, psi')) }
        if Passes r.d P.t c (Layer.highOfPacked r.d e, psi, psi') then do
          let h ← call (R := Spot.V) (.seed d j)
          let G ← call (R := Spot.V) (.pub (.head (lockInp d j.1 (seedOf h))))
          let u ← call (R := Spot.V) (.grp d)
          pure (some (send3 r.S j (r.share j) (share j) (K j) (seedOf h) G c P.t (pack (e, psi, psi')) (padsOf (r.S \ C) (conv3 S u) j)), ns')
        else pure (none, ns')
      else pure (none, ns)
    | _, _ => pure (none, ns)
  | none => pure (none, ns)
/-- An answer, in the order of `forward`. -/
def answer {ρ : Type} (ids : List Name) (j : Fin P.N) (a : Attempt P) (msg : Bytes) (replies : List (List Fq))
    (back : Bytes → Split C (ρ × Recs P)) (out : ρ → (ℕ → Fq) → Bytes) : Split C (Bytes × List Name × Recs P) := do
  let d ← pub (chain a.id msg replies)
  let v ← back d
  let pad ← pub (padFrom (key j) j d (a.S.filter (· ∈ C)))
  pure (out v.1 pad, ids, v.2)
/-- The public part of the signers, the names, and the model's records. -/
abbrev Mid (P : Setting) := (Fin P.N → Signer P) × List Name × Recs P
/-- The host between the code and the model. It knows no hidden key. -/
def mid : (x : Query P.N) → Mid P → Split C (x.Reply × Mid P)
  | .handoff id d S named coord, st =>
    if ¬ (S.Nodup ∧ S.length = P.T ∧ id ∉ st.2.1 ∧ Small st.2.1) then pure (false, st) else do
      let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16))); let e ← sample maskKey
      let x := scaled P.a.2 xi (image P.a.2 e) u
      let E := Layer.packE (digits d (rounded d x u))
      let total : Share P.N := (xi, x, E, packMask (modq e.1), fun i => Layer.dot lock (K i) (pack (E, xi, x)))
      let sh ← sample (Layer.fill (S.toFinset \ C) (total - (∑ c ∈ S.toFinset ∩ C, named c) - coord))
      pure (true, fun j => if j ∈ S.toFinset \ C then
        { st.1 j with held := (st.1 j).held ++ [(⟨id, S, fun k => ((d k).val % 1024 : ℕ), 0⟩, .held)] } else st.1 j, st.2.1 ++ [id],
        st.2.2 ++ [⟨d, S.toFinset, sh, fun _ => none, fun _ => none, fun _ => none⟩])
  | .round1 j msg b, st => relayWith C st j (Small msg ∧ Small b) ((st.1 j).round1 blank msg b) ((st.1 j).at1 b) fun a =>
      answer P C key st.2.1 j a msg [] (back1 P C st.2.2 (st.2.1.idxOf a.id) j msg) fun v pad =>
        wire (ofFn (v.getD 0 + fun c : Fin 308 => pad c))
  | .round2 j b, st => relayWith C st j (Small b) ((st.1 j).round2 blank b) ((st.1 j).at2 b) fun (a, msg, e) =>
      answer P C key st.2.1 j a msg [ofFn e] (back2 P C share st.2.2 (st.2.1.idxOf a.id) j e) fun v pad =>
        let out : Vec 5 Fq × Vec 6 Fq := v.getD 0 + (fun i : Fin (5 * 256) => pad i, fun i : Fin (6 * 256) => pad (1280 + i))
        wire (ofFn out.1 ++ ofFn out.2)
  | .round3 j b, st => if hj : j ∈ C then pure (.error .Step, st) else
      relayWith C st j (Small b) ((st.1 j).round3 blank b) ((st.1 j).at3 b) fun (a, msg, e, psi, psi') =>
        answer P C key st.2.1 j a msg [ofFn psi ++ ofFn psi', ofFn e] (back3 P C K share a.S st.2.2 (st.2.1.idxOf a.id) ⟨j, hj⟩ psi psi')
          fun v pad => wire (Third.flat a.S (v.getD 0 + .of a.S pad))
  | .hash z, st => (·, st) <$> call (R := Spot.V) (.pub z)
/-- The start of a run. -/
def Mid.start (P : Setting) : Mid P := (fun j => ⟨⟨j, 0, 0, 0, fun _ => [], fun _ => []⟩, [], [], 0⟩, [], [])
/-- The test `φ` at the end of a run. -/
def Wins (φ : Verdict) (r : (Bytes × Bytes) × Mid P) : Prop := φ r.1 fun m => ∃ n ∈ r.2.2.2, ∀ j ∈ n.S \ C, n.msg1 j = some m
end Host
end Refine.GyreHelped
