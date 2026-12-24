import Gyre.Keyed.Quantum.Proof.StaysCount
/-! # The calls of the signer and of decapsulation, apart -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
variable {p : Setup} {π : Primitives} {α β : Type}

/-- Calls of the signer if `s`, and of decapsulation if `d`. -/
def kc (s d : Bool) : Service p.N π ⊕ In p π → Bool | .inl (.sign ..) => s | .inl (.decaps ..) => d | _ => false
abbrev Keys (s d : Bool) (c : Code p π α) (n : ℕ) : Prop := c.Calls (kc s d) n
namespace Keys
variable {kS kD : Bool}
theorem ask (x : In p π) : Keys kS kD (ask x) 0 := .call_zero rfl _
theorem hash (x : Node p π) : Keys kS kD (hash x) 0 := .call_zero rfl _
theorem sign (i m) : Keys kS kD (use (p := p) (π := π) (.sign i m)) kS.toNat := .call _
theorem decaps (l c) : Keys kS kD (use (p := p) (π := π) (.decaps l c)) kD.toNat := .call _
theorem free (x : Service p.N π) (h : ∀ a b, kc a b (.inl x) = false := by intro a b; rfl) : Keys kS kD (Typed.use x) 0 := .call_zero (h kS kD) _
theorem each {n} {f : Fin n → Code p π α} (h : ∀ i, Keys kS kD (f i) 0) : Keys kS kD (each n f) 0 := Calls.each (a := 0) h
theorem next {c : Code p π α} {f : α → Code p π β} {n} (h : Keys kS kD c 0) (hf : ∀ a, Keys kS kD (f a) n) : Keys kS kD (c >>= f) n := h.bind_le hf (by omega)
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Keys kS kD (signOn enc i u x) kS.toNat := (hash x).next fun _ => by exact sign _ _
theorem checked (i u d s) : Keys kS kD (checked (p := p) (π := π) enc i u d s) 0 := Busy.elim _ fun _ => free _
theorem signedBy (i u s) (x : Node p π) : Keys kS kD (signedBy enc i u x s) 0 := (hash x).next fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Keys kS kD (tagsOn x sid y) 0 := each fun _ => Busy.elim _ fun _ => (ask _).next fun _ => (ask _).map
theorem valid (x : Proc p π) (b y τ) : Keys kS kD (valid enc x b y τ) 0 := Calls.map <| each fun i => by
  split; exacts [(ask _).next fun _ => (ask _).map, checked .., trivial]
theorem part (x : Proc p π) (sid d G b a) : Keys kS kD (part x sid d G b a) 0 :=
  Busy.foldlM (n := 0) (fun _ _ => (ask _).next fun _ => (ask _).next fun _ => (ask _).next fun _ => .pure _ 0) _ _
theorem gamma (sid i d) : Keys kS kD (gamma (p := p) (π := π) sid i d) 0 := (hash _).next fun _ => by exact ask _
theorem deal (c : Record p π) (x M a o) : Keys kS kD (deal enc c x M a o) kS.toNat := by
  refine next ((each fun _ => Busy.elim _ fun _ => signedBy ..).next fun _ =>
    (each fun _ => each fun _ => Busy.elim _ fun _ => (signedBy ..).map).next fun _ => .pure _ 0) fun _ => .ite trivial ((hash _).next fun _ _ => ?_)
  refine (Calls.each (a := 0) fun l => ?_).bind_le (b := kS.toNat) (fun _ => .ite trivial ?_) (by omega)
  · split; exacts [trivial, free _]
  refine next (each fun _ => ask _) fun _ => next (each fun _ => (ask _).map) fun _ => next (each fun _ => Busy.elim _ fun _ => Calls.map ?_) fun _ => ?_
  · exact (ask _).map
  exact next (Busy.mapM (n := 0) (fun _ => hash _) _) fun _ => (gamma ..).next fun _ => (signOn ..).bind fun _ => .pure _ 0
theorem unmask (x : Proc p π) (b i w a) : Keys kS kD (unmask x b i w a) kD.toNat := by
  unfold Typed.unmask; dsimp only
  split <;> first | exact (ask _).next fun _ => (ask _).next fun _ => .pure _ _ | exact (decaps _ _).bind_le (fun _ => (ask _).next fun _ => (ask _).next fun _ => .pure _ 0) (by omega)
theorem test (c : Record p π) (x b D h w s a) : Keys kS kD (test enc mat c x b D h w s a) (p.N * (kS.toNat + kD.toNat)) := by
  refine next (Calls.map (each fun _ => Busy.elim _ fun _ => signedBy ..)) fun _ => .ite trivial
    (next ((each fun _ => hash _).next fun _ => (each fun _ => Busy.elim _ fun _ => gamma ..).next fun _ => .pure _ 0) fun _ => .ite trivial
      ((Calls.each (a := kD.toNat) fun _ => Busy.elim _ fun _ => unmask ..).bind_le (b := p.N * kS.toNat) (fun _ => .ite ?_ ?_) (by rw [Nat.mul_add]; omega)))
  · exact (Calls.each (a := kS.toNat) fun _ => .ite (signOn ..) (.pure _ _)).bind_le (fun _ => .pure _ 0) (by omega)
  · refine next (each fun _ => by split; exacts [(ask _).map, trivial]) fun _ => .ite ?_ trivial
    split; exacts [(hash _).map.mono (by omega), next (hash _).map fun _ => (hash _).map.mono (by omega)]
theorem step (c n x) (b : Batch p π) (mv s) : Keys kS kD (step enc mat Γ H E c n x b mv s) (p.N * (kS.toNat + kD.toNat) + kS.toNat) := by
  have sh (l k sid V v) : Keys kS kD (sharing (p := p) (π := π) l k sid V v) 0 := (hash _).next fun _ => hash _
  unfold Typed.step; dsimp only
  split
  · split; exacts [(signedBy ..).next fun _ => .ite trivial (next (ask _).map fun _ => .pure _ _), trivial]
  · exact .ite ((sign _ _).map.mono (by omega)) trivial
  · exact (hash _).next fun _ => .ite trivial ((tagsOn ..).map.mono (by omega))
  · exact (hash _).next fun _ => (valid ..).next fun _ => .pure _ _
  · exact .ite trivial ((test ..).map.mono (by omega))
  · refine Calls.mono (a := 0) ?_ (by omega)
    split
    swap; · trivial
    split
    · refine next (Busy.mapM (n := 0) (fun _ => Busy.elim _ fun _ => hash _) _) fun _ => ?_
      split
      swap; · trivial
      refine .ite trivial (next (Busy.mapM (n := 0) (fun _ => ?_) _) fun _ => .pure _ 0)
      split; exacts [.ite (part ..) trivial, trivial]
    · split; exacts [.ite (hash _).map.map trivial, trivial]
    · split; exacts [(ask _).next fun _ => (hash _).map.map, trivial]
    · refine (hash _).next fun _ => ?_
      split; exacts [(tagsOn ..).map, trivial]
    · refine (hash _).next fun _ => ?_
      split; exacts [(valid ..).next fun _ => .ite (hash _).map.map trivial, trivial]
    · refine next (show Keys kS kD (allowed enc _ _ _ _) 0 by
        unfold allowed; split; exacts [(hash _).map, (hash _).next fun _ => (each fun _ => checked ..).map]) fun _ => ?_
      split; exacts [.ite (hash _).map.map trivial, trivial]
    · refine (sh ..).next fun _ => ?_
      split; exacts [(tagsOn ..).next fun _ => .pure _ 0, next (hash _).map fun _ => .pure _ 0, trivial]
    · refine (each fun _ => sh ..).next fun _ => ?_
      split
      swap; · trivial
      refine (valid ..).next fun _ => .ite trivial (next (hash _).map fun _ => ?_)
      split; exacts [(hash _).next fun _ => (hash _).next fun _ => .pure _ 0, trivial]
    · trivial
theorem drive (keys : Public p.N π) (mv s) : Keys kS kD (drive enc mat Γ H E keys mv s) (p.N * (kS.toNat + kD.toNat) + kS.toNat) := by
  unfold Typed.drive
  split
  · exact .ite ((signOn ..).map.mono (by omega)) trivial
  · refine .ite (Calls.mono (a := 0) (.map (each fun _ => ?_)) (by omega)) trivial; exact free _
  · exact (sign _ _).map.mono (by omega)
  · exact Busy.elim _ fun _ => (hash _).next fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega)
  · refine (each fun _ => signedBy ..).next fun _ => ?_
    dsimp only
    split
    swap; · trivial
    refine .ite trivial (next ?_ fun _ => next (Busy.closed' _ 0) fun _ => (ask _).next fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega))
    unfold naming; split; exacts [(hash _).map, (hash _).next fun _ => (hash _).map]
  · trivial
  · split; exacts [(hash _).map.mono (by omega), trivial]
  · exact (deal ..).map.mono (by omega)
  · exact Busy.elim _ fun _ => step ..
  · trivial
end Keys
end Gyre.Keyed.Typed.Lifted
