import Sylvanite.Spec.Uc.Functionality
/-!
What an environment can note from its calls and their answers alone, in either world, and the two
events that the functionality excludes.
-/
namespace Sylvanite.Final.Uc
open Model

structure Notes where
  /-- The functionality's books. Here tickets are only granted, never spent. -/
  f : Fn := {}
  /-- Points of honest keys whose values were handed out. -/
  given : List Triple := []
  /-- Points outside `given` with a passed check of an output that is not in `shown`. -/
  won : List Triple := []
  /-- Outputs of sessions whose prefix the honest server answered but whose response was not its answer to
  that very request. These may be the key's values. -/
  shown : List (Triple × Bytes) := []
  /-- For each honest key and tag, how many outputs verifying clients accepted in sessions whose prefix the key
  did not answer. -/
  debt : ℕ → Bytes → ℕ := fun _ _ => 0
  /-- Reference, tag, input and output of each value that must be the key's own. -/
  values : List ((Bytes × Bytes × Bytes) × Bytes) := []
  /-- More values of an uncorrupt key than its counted answers allow. -/
  excess : Bool := false
  /-- Two outputs for one reference, tag and input, or an honest response refused. -/
  wrong : Bool := false

namespace Notes
variable (b : Notes)

/-- Raises `excess` if key `i` is uncorrupt and its account under `t` is overdrawn. -/
def audit (i : ℕ) (t : Bytes) : Notes :=
  { b with excess := b.excess || (i ∉ b.f.corrupt ∧
    b.f.tickets i t < (b.won.countP fun p => (p.1, p.2.1) = (i, t)) + b.debt i t) }

/-- Records values, and raises `wrong` if two of them disagree. -/
def record (vs : List ((Bytes × Bytes × Bytes) × Bytes)) : Notes :=
  let all := vs ++ b.values
  { b with values := all, wrong := b.wrong || all.any fun a => all.any fun c => a.1 = c.1 ∧ a.2 ≠ c.2 }
end Notes

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {free : Q → Prop} {α : Type}

/-- The notes after the finish of session `s`, number `j`. Without verifiability, a response that
the server did not give frees no input: a later check at it counts, unless the server answered the
prefix and the string checked is the session's output. -/
def noteFinish (v : Bool) (b : Notes) (j : ℕ) (s : Session) (resp : Bytes) (out : Option (List Bytes)) :
    Notes :=
  let o := b.f.owner s.ref
  let honest := s.isOpen && o.any fun i => ((i, s.tag, s.req), resp) ∈ b.f.answers
  let b := { b with f.sessions := b.f.sessions.set j (some { s with isOpen := false }) }
  match out with
  | none => { b with f.rejected := b.f.rejected + 1, wrong := b.wrong || honest }
  | some ys =>
    let b := if v || honest then b.record ((s.inputs.map (s.ref, s.tag, ·)).zip ys) else b
    match o with
    | none => b
    | some i =>
      let ps := s.inputs.map (i, s.tag, ·)
      if b.f.served S.reqId i s.tag (S.reqId s.req) then
        if v || honest then { b with given := ps ++ b.given } else { b with shown := ps.zip ys ++ b.shown }
      else if v then
        let d := fun k t => b.debt k t + if (k, t) = (i, s.tag) then s.inputs.length else 0
        Notes.audit { b with given := ps ++ b.given, debt := d } i s.tag
      else b

def note (v : Bool) (lim : ℕ∞) (b : Notes) : ∀ q : Call free, q.Ans R Leak → Notes
  | .key _, r => { b with f.keys := b.f.keys ++ [r.2.map Prod.snd], f.named := r.2.toList ++ b.f.named }
  | .corrupt i, _ => if b.f.keys[i]?.join = none then b else { b with f.corrupt := i :: b.f.corrupt }
  | .eval i t req, r => r.2.elim b fun resp =>
    let f := b.f.grant S.reqId S.nOut i t req
    { b with f := { f with answers := ((i, t, req), resp) :: f.answers } }
  | .value i t x, r => match b.f.keys[i]?.join, r.2 with
    | some ref, some y => Notes.record { b with given := (i, t, x) :: b.given } [((ref, t, x), y)]
    | _, _ => b
  | .check i t x y, r => if r.2 ∧ (i, t, x) ∉ b.given ∧ ((i, t, x), y) ∉ b.shown then
      Notes.audit { b with won := b.won.insert (i, t, x) } i t else b
  | .cli (.load ld), r => { b with f.held := b.f.held ++ [r.2], f.named := naming ld r.2 ++ b.f.named }
  | .cli (.start k t xs), r => { b with f.sessions := b.f.sessions ++
      [b.f.held[k]?.join.bind fun ref => r.2.map (⟨ref, t, ·, xs, true⟩)] }
  | .cli (.finish j resp), r => match b.f.sessions[j]?.join with
    | some s => if lim ≤ b.f.rejected then b else noteFinish S v b j s resp r.2
    | none => b
  | _, _ => b

/-- The environment's final notes. -/
def notes (v : Bool) (lim : ℕ∞) (Z : Env M free Leak α) : Env M free Leak Notes :=
  Prod.snd <$> wrap (fun q b => (fun r => (r, note S v lim b q r)) <$> call (RG := Call.Ans R Leak) q) Z {}

/-- Calls of `check`. -/
def Call.wCheck : Call free → ℕ | .check .. => 1 | _ => 0

end Sylvanite.Final.Uc
