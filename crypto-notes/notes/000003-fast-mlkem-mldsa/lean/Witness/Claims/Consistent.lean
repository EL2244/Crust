import Witness.Claims.Calls
/-! # Sets of contracts that are consistent, and sets that are not -/
namespace PQ.Choice
open NistP.Edge Top
open Spec.Keccak (little)

variable {R : String → Meaning → Prop} {f : String} {μ μ' : Meaning}

theorem wide {g : Sig} {m args} (h : g.Fits m args) : g.Fits m args true := by
  obtain ⟨len, l, e, ok, ap⟩ := h
  have w : ∀ {p n al}, m.ok p n al = true → m.ok (widen true m p) n al = true := fun h => by
    rw [Mem.ok_iff] at h ⊢
    exact ⟨h.1, Nat.zero_le _, Nat.le_trans h.2.2.1 h.2.2.2.1, Nat.le_refl _, h.2.2.2.2⟩
  exact ⟨len, l, e, fun a ha => ⟨w (ok a ha).1, fun q => (Mem.room_iff ..).2 ⟨w (ok a ha).1, ((Mem.room_iff ..).1 ((ok a ha).2 q)).2⟩⟩, ap⟩

theorem one_each (a : R f μ) (b : R f μ') (ne : μ ≠ μ') {c} (ok : Ready μ.sig.params c) (same : μ'.sig = μ.sig) : ¬Consistent R := fun h =>
  let ⟨m, args, _, fits, _⟩ := ok.call ⟨[], []⟩
  ne (h.1 f μ μ' m m args a b (wide fits) (same ▸ wide fits))

theorem unmet (a : R f μ) {c ins} (ok : Ready μ.sig.params c) (hi : given μ.sig.params c = List.map cells ins) (pre : ∀ i, μ.pre i)
    (no : ∀ (m : Mem) args v i o, μ.post i o → μ.sig.outCells m args v ≠ o.map cells) : ¬Consistent R := fun ⟨_, X, _, h⟩ => by
  obtain ⟨m, args, -, fits, -, t, e⟩ := ok.call ⟨[], []⟩
  have : μ.sig.inCells m args = ins.map cells := (t.sees (g := μ.sig)).1.trans (e.symm ▸ hi)
  obtain ⟨_, _, _, _, -, -, post, o, -⟩ := (h f μ a).1 m args (wide fits) ⟨ins, by simp [this], fun i hi => by
    simp [this, hi, Fill, cells]⟩ fun i _ => pre i
  exact no _ _ _ _ _ post o

/-! ## A choice by a secret -/

/-- A contract for one value of a secret byte. A routine that branches on the byte has a fixed trace under each of them. -/
def onValue (b : Spec.Byte) : Meaning where
  sig := { a64 := false, params := [.input 1] }
  pre i := i = [[b]]
  post _ _ := True

theorem by_secret (a : R f (onValue 0)) (b : R f (onValue 1)) : ¬Consistent R :=
  one_each a b (fun e => by simpa [onValue] using congrArg (·.pre [[0]]) e) (c := [cells [0]]) ⟨⟨by decide, rfl, plain_cells _⟩, trivial⟩ rfl

/-- One contract, which declares the byte as leakage. -/
def showing : Meaning where
  sig := { a64 := false, params := [.input 1] }
  pre _ := True
  post _ _ := True
  shows i := i

theorem declared : Consistent fun _ μ => μ = showing :=
  obeyed (fun _ _ e => e ▸ ⟨fun _ _ _ => ⟨[], rfl, trivial⟩, rfl⟩) fun _ _ _ _ _ _ a b _ _ => a.trans b.symm

/-! ## A choice by the size of a buffer -/

def reading (n : Nat) (more : List Param) : Meaning where
  sig := { a64 := false, params := .input n :: more }
  pre _ := True
  post _ _ := True

theorem by_room (a : R f (reading 8 [])) (b : R f (reading 16 [])) : ¬Consistent R := fun h => by
  let m : Mem := #[⟨.replicate 16 .unset, false, 1, none, 0⟩]
  have fits : ∀ n ≤ 16, (reading n []).sig.Fits m [.ptr ⟨0, 0, 16, 0⟩] true := fun n hn =>
    ⟨rfl, [[⟨⟨0, 0, 16, 0⟩, n, 1, false⟩]], rfl, by simp [m, Mem.ok, widen, Block.aligned, hn], by simp⟩
  cases congrArg (·.sig.inSizes) (h.1 f _ _ m m _ a b (fits 8 (by decide)) (fits 16 (by decide)))

/-- The size is an argument of the call. -/
theorem by_argument : Consistent fun _ μ => ∃ n, μ = reading n [.const n] :=
  obeyed (fun _ _ ⟨_, e⟩ => e ▸ ⟨fun _ _ _ => ⟨[], rfl, trivial⟩, rfl⟩) fun _ _ _ _ _ _ ⟨n, a⟩ ⟨k, b⟩ x y => by
    subst a b
    cases (x.const (i := 1) rfl).symm.trans (y.const (i := 1) rfl); rfl

/-! ## Results that cannot be given -/

def never : Meaning where
  sig := { a64 := false, params := [] }
  pre _ := True
  post _ _ := False

theorem no_result (a : R f never) : ¬Consistent R := unmet a (c := []) (ins := []) trivial rfl (fun _ => trivial) fun _ _ _ _ _ => nofun

/-- Two results, the first 0 and the second 1, at the given offsets. -/
def pair (a b : Nat) : Meaning where
  sig := { a64 := false, params := [.buffer 2 1 [] [(a, a + 1), (b, b + 1)] [] false] }
  pre _ := True
  post _ o := o = [[0], [1]]

theorem same_place (a : R f (pair 0 0)) : ¬Consistent R :=
  unmet a (c := [blank 2]) (ins := []) ⟨⟨by decide, rfl, plain_blank _⟩, trivial⟩ rfl (fun _ => trivial) fun m args v _ _ e o => by
    subst e
    match args with
    | [] | .int _ :: _ | .fn _ :: _ | .unset :: _ => cases o
    | .ptr p :: _ => cases (List.cons.inj o).1.symm.trans (List.cons.inj (List.cons.inj o).2).1

theorem two_places : Consistent fun _ μ => μ = pair 0 1 :=
  obeyed (fun _ _ e => e ▸ ⟨fun _ _ _ => ⟨_, rfl, rfl⟩, rfl⟩) fun _ _ _ _ _ _ a b _ _ => a.trans b.symm

end PQ.Choice
