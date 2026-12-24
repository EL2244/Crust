import Gyre.Async.Witness.Control.EndsDef

namespace Gyre.Async

namespace Wit

variable {σ : St}

def holdsB (σ : St) (q : Out ℕ Z → Bool) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .holds o => q o
    | _ => false

theorem holdsB_sound {q : Out ℕ Z → Bool} (h : holdsB σ q = true) : ∃ o, σ.Had (.holds o) ∧ q o = true := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  exact ⟨_, ⟨x, hx, hy⟩, h⟩

def chunkBy (c : Ctx Z Z ℕ) (o : Out ℕ Z) (js : List ℕ) (k : ℕ := 0) : Z :=
  c.I.interp js (fun j => ((((o.body.committee.party j).bind fun p => c.readShare p o j).getD []).getD k 0).1) 0

def encryptedAt (o : Out ℕ Z) (j : ℕ) : Bool :=
  (o.body.slots[j - 1]?).any fun y => match y with
    | .encrypted .. => true
    | .shown _ => false

def reshareEncrypted (r : Committee ℕ) (as bad : List ℕ) : List (St → List Ac) :=
  let S := fun σ => reshareE (blankE σ) r
  [fun σ => (each fun a => [.approve a (.committee r), .approve a (.task .reshare 6 (some (blankE σ)) committee2 r)]) ++
      reading (.opn (S σ)) ++ each fun a => [.loc a (.join (S σ))]] ++
  dealing S ++
  [fun σ => each fun a => (List.range' 1 r.n).map fun j => .loc a (.out (.give (S σ) j)),
    fun σ => as.flatMap fun a => [.loc a (.out (.decode (S σ) [1, 2, 3])), .loc a (.out (.ack (S σ)))]] ++
  deciding S .fix (fun σ => .fix (S σ) (acksOf σ (S σ) ++ bad.map fun j => (j, 0, [(0, 0)]))) ++
  opening S .coms ++ opening S .rho ++ opening S .pub ++ showing S committee2

end Wit

end Gyre.Async
