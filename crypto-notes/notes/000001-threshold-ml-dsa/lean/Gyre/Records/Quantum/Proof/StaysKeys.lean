import Gyre.Records.Quantum.Proof.StaysFormed
import Gyre.Keyed.Quantum.Proof.Count
/-! # The calls of the signer and of decapsulation, apart -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted.Busy (closed' elim mapM foldlM)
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
theorem many {γ : Type} {f : γ → Code p π α} (h : ∀ i, Keys kS kD (f i) 0) (l : List γ) : Keys kS kD (l.mapM f) 0 := mapM (n := 0) h l
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem signOn (i u) (x : Node p π) : Keys kS kD (signOn enc i u x) kS.toNat := (hash x).next fun _ => by exact sign _ _
theorem checked (c : Record p π) (i u d s) : Keys kS kD (checked enc c i u d s) 0 := elim _ fun _ => .ite trivial (free _)
theorem signedBy (c : Record p π) (i u s) (x : Node p π) : Keys kS kD (signedBy enc c i u x s) 0 := (hash x).next fun _ => checked ..
theorem tagsOn (x : Proc p π) (sid y) : Keys kS kD (tagsOn x sid y) 0 := each fun _ => elim _ fun _ => (ask _).next fun _ => (ask _).map
theorem valid (x : Proc p π) (b y τ) : Keys kS kD (valid enc x b y τ) 0 := Calls.map <| each fun i => .ite trivial <| by
  split; exacts [(ask _).next fun _ => (ask _).map, checked .., trivial]
theorem part (x : Proc p π) (sid d G b a) : Keys kS kD (part x sid d G b a) 0 :=
  foldlM (n := 0) (fun _ _ => (ask _).next fun _ => (ask _).next fun _ => (ask _).next fun _ => .pure _ 0) _ _
theorem gamma (sid i d) : Keys kS kD (gamma (p := p) (π := π) sid i d) 0 := (hash _).next fun _ => by exact ask _
theorem linkTo (σ : Drawn p π) (a i u c ek) : Keys kS kD (linkTo σ a i u c ek) 0 := by
  unfold Typed.linkTo
  split; exacts [elim _ fun _ => free _, elim _ fun _ => free _, free _]
theorem named (c : Record p π) : Keys kS kD (named c) 0 := (hash _).next fun _ => (hash _).map
theorem sound (u) (c : Record p π) (links) : Keys kS kD (sound enc u c links) 0 := Calls.map <| each fun _ => .ite (signedBy ..) trivial
theorem deal (σ : Drawn p π) (x M a o) : Keys kS kD (deal enc σ x M a o) kS.toNat := by
  refine next ((each fun _ => elim _ fun _ => signedBy ..).next fun _ =>
    (each fun _ => each fun _ => elim _ fun _ => (signedBy ..).map).next fun _ => .pure _ 0) fun _ => .ite trivial ((hash _).next fun _ _ => ?_)
  refine (Calls.each (a := 0) fun l => ?_).bind_le (b := kS.toNat) (fun _ => .ite trivial ?_) (by omega)
  · split; exacts [trivial, linkTo .., trivial]
  refine next (each fun _ => .ite (ask _) trivial) fun _ => next (each fun _ => .ite (ask _).map trivial) fun _ =>
    next (each fun _ => elim _ fun _ => Calls.map ?_) fun _ => ?_
  · exact (ask _).map
  exact next (many (fun _ => hash _) _) fun _ => (gamma ..).next fun _ => (signOn ..).bind fun _ => .pure _ 0
theorem unmask (x : Proc p π) (b i w a) : Keys kS kD (unmask x b i w a) kD.toNat := by
  unfold Typed.unmask; dsimp only
  split <;> first | exact (ask _).next fun _ => (ask _).next fun _ => .pure _ _ | exact (decaps _ _).bind_le (fun _ => (ask _).next fun _ => (ask _).next fun _ => .pure _ 0) (by omega)
theorem test (x : Proc p π) (b) (hx : x.duty.who.com.Ok) (hb : ∀ i, (b.M i).isSome → i ∈ x.duty.who.com.members) (D h w s a) :
    Keys kS kD (test enc mat x b D h w s a) (p.T * (kS.toNat + kD.toNat)) := by
  refine next (Calls.map (each fun _ => elim _ fun _ => signedBy ..)) fun _ => .ite trivial
    (Tidy.calls (P := fun r => r.1 → ∀ i, (w i).isSome → i ∈ x.duty.who.com.members)
      ((each fun _ => hash _).next fun _ => (each fun _ => .ite (elim _ fun _ => gamma ..) (.pure _ _)).next fun _ => .pure _ 0)
      (Tidy.next fun _ => Tidy.next fun _ ok i hi => hb i ?_) fun r hr => ?_)
  · have := ok.2.2.2 i
    cases e : h i <;> simp only [e, Option.elim] at this
    · simp [this.2] at hi
    · simpa [listed] using this.2.1
  dsimp only
  split
  · trivial
  rename_i hn
  have hw := hr (not_not.1 hn).1
  have hT := hx.1
  refine (Tidy.among x.duty.who.com.members (a := kD.toNat) (fun _ => elim _ fun _ => unmask ..) fun i hi => ?_).bind_le (b := p.T * kS.toNat)
    (fun _ => .ite ?_ ?_) (by rw [Nat.mul_add]; have := Nat.mul_le_mul_right kD.toNat hT; omega)
  · rw [Option.not_isSome_iff_eq_none.1 (mt (hw i) hi)]; trivial
  · refine (Tidy.among x.duty.who.com.members (a := kS.toNat) (fun _ => .ite (signOn ..) (.pure _ _)) fun i hi => ?_).bind_le (fun _ => .pure _ 0)
      (Nat.mul_le_mul_right _ hT)
    rw [if_neg fun u => hi (hw i (mem_filter.1 u).2.2.1)]; trivial
  · refine next (each fun _ => by split; exacts [(ask _).map, trivial]) fun _ => .ite ?_ trivial
    split; exacts [(hash _).map.mono (by omega), next (hash _).map fun _ => (hash _).map.mono (by omega)]
theorem reach (σ : Drawn p π) (x) : Keys kS kD (reach σ x) 0 := Calls.map <| each fun _ => .ite (linkTo ..) trivial
theorem signGifts (i) (d : Duty p π) (sid V w) : Keys kS kD (signGifts enc i d sid V w) kS.toNat :=
  next (many (fun _ => elim _ fun _ => hash _) _) fun _ => (signOn ..).bind fun _ => .pure _ 0
theorem step (n x) (b : Batch p π) (hx : x.duty.who.com.Ok) (hb : ∀ i, (b.M i).isSome → i ∈ x.duty.who.com.members) (mv s) :
    Keys kS kD (step enc mat Γ H E n x b mv s) (p.T * (kS.toNat + kD.toNat) + kS.toNat) := by
  have sh (l k sid V v) : Keys kS kD (sharing (p := p) (π := π) l k sid V v) 0 := (hash _).next fun _ => hash _
  unfold Typed.step; dsimp only
  split
  · split; exacts [(signedBy ..).next fun _ => .ite trivial (next (ask _).map fun _ => .pure _ _), trivial]
  · exact .ite ((sign _ _).map.mono (by omega)) trivial
  · exact (hash _).next fun _ => .ite trivial ((tagsOn ..).map.mono (by omega))
  · exact (hash _).next fun _ => (valid ..).next fun _ => .pure _ _
  · exact .ite trivial ((test enc mat x b hx hb ..).map.mono (by omega))
  · refine Calls.mono (a := kS.toNat) ?_ (by omega)
    have z {γ : Type} {c : Code p π γ} (h : Keys kS kD c 0) : Keys kS kD c kS.toNat := h.mono (Nat.zero_le _)
    split
    swap; · trivial
    split
    · refine next (many (fun _ => elim _ fun _ => hash _) _) fun _ => ?_
      split
      swap; · trivial
      refine .ite trivial (next (many (fun _ => ?_) _) fun _ => .pure _ _)
      split; exacts [.ite (part ..) trivial, trivial]
    · split; exacts [.ite (z (hash _).map.map) trivial, trivial]
    · split; exacts [(ask _).next fun _ => z (hash _).map.map, trivial]
    · refine (hash _).next fun _ => ?_
      split; exacts [z (tagsOn ..).map, trivial]
    · refine (hash _).next fun _ => ?_
      split; exacts [(valid ..).next fun _ => .ite (z (hash _).map.map) trivial, trivial]
    · refine next (show Keys kS kD (allowed enc _ _ _ _ _) 0 by
        unfold allowed; split; exacts [(hash _).map, (hash _).next fun _ => (each fun _ => checked ..).map]) fun _ => ?_
      split; exacts [.ite (z (hash _).map.map) trivial, trivial]
    · refine (sh ..).next fun _ => ?_
      split
      · exact (tagsOn ..).next fun _ => .pure _ _
      · refine (reach ..).next fun _ => ?_
        split
        swap; · trivial
        exact next (each fun _ => elim _ fun _ => (ask _).map) fun _ => next (hash _).map fun _ => (signGifts ..).bind fun _ => .pure _ 0
      · exact next (hash _).map fun _ => .pure _ _
      · trivial
    · refine (each fun _ => sh ..).next fun _ => ?_
      split
      swap; · trivial
      refine (valid ..).next fun _ => .ite trivial (next (hash _).map fun _ => ?_)
      split; exacts [(hash _).next fun _ => (hash _).next fun _ => .pure _ _, trivial]
    · trivial
theorem enlist (σ : Drawn p π) (disk i job c links) : Keys kS kD (enlist enc σ disk i job c links) 0 := by
  have held (k : Option (Held p π)) (next : Option Digest) : Keys kS kD (p := p) (π := π) (k.elim (Pure.pure none) fun k => do
      let d ← Typed.hash (.key k.rho k.t)
      let task ← Typed.hash (.task job k.committee (some d) next)
      Pure.pure (some (⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩ : Duty p π))) 0 :=
    elim _ fun _ => (hash _).next fun _ => (hash _).next fun _ => .pure _ 0
  unfold Typed.enlist
  cases job <;> dsimp only
  · exact (named c).next fun _ => (sound ..).next fun _ => by
      split; exacts [next (hash _).map fun _ => .pure _ 0, trivial]
  · exact (held ..).next fun _ => .pure _ 0
  · exact (named c).next fun _ => (sound ..).next fun _ => by
      split; exacts [(held ..).next fun _ => .pure _ 0, trivial]
theorem welcome (σ : Drawn p π) (disk j who key c links sid V gifts n) : Keys kS kD (welcome enc σ disk j who key c links sid V gifts n) 0 := by
  unfold Typed.welcome
  refine (named _).next fun _ => (named _).next fun _ => ?_
  dsimp only
  split
  swap; · trivial
  exact (sound ..).next fun _ => .ite trivial <| (hash _).next fun _ => (hash _).next fun _ =>
    (each fun _ => elim _ fun _ => (hash _).next fun _ => (signedBy ..).next fun _ => .pure _ 0).next fun _ => (hash _).next fun _ => .pure _ 0
variable [Inhabited π.kem.EK]
theorem drive (keys : Public p.N π) (mv s) (hs : ∀ x ∈ s.procs, Tidy x) :
    Keys kS kD (drive enc mat Γ H E keys mv s) (p.T * (kS.toNat + kD.toNat) + kS.toNat) := by
  unfold Typed.drive
  split
  · refine next (next (elim _ fun _ => hash _) fun _ => hash _) fun _ => ?_
    split; exacts [next (free _) fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega), trivial]
  · exact (sign _ _).map.mono (by omega)
  · exact .ite trivial ((hash _).next fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega))
  · refine (enlist ..).next fun _ => ?_
    split
    swap; · trivial
    exact .ite trivial (next (closed' _ 0) fun _ => (ask _).next fun _ => (signOn ..).bind_le (fun _ => .pure _ 0) (by omega))
  · refine Tidy.calls (welcome ..) (Tidy.welcome enc _ _ _ _ _ _ _ _ _ _ _) fun r hr => ?_
    split
    swap; · trivial
    obtain ⟨ok, hw⟩ := hr _ rfl
    refine (Tidy.among _ (a := kD.toNat) (fun _ => elim _ fun _ => (decaps _ _).bind fun _ => (ask _).next fun _ => .pure _ 0) fun i hi => by
      rw [Option.not_isSome_iff_eq_none.1 (mt (hw i) hi)]; trivial).bind_le (b := kS.toNat) (fun _ => ?_)
      (by rw [Nat.mul_add]; have := Nat.mul_le_mul_right kD.toNat ok.1; omega)
    split; exacts [(signOn ..).map.map, trivial]
  · trivial
  · split; exacts [(hash _).map.mono (by omega), trivial]
  · exact (deal ..).map.mono (by omega)
  · rename_i x _ _ _ _ _ _ _ _ hx
    have hx := hs _ (List.mem_of_getElem? hx)
    cases e : x.batch; exacts [trivial, step enc mat Γ H E _ _ _ hx.1 (hx.2 _ e) ..]
  · trivial
end Keys
end Gyre.Records.Typed.Lifted
