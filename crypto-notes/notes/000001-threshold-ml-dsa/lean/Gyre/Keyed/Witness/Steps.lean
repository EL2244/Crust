import Gyre.Keyed.Witness.Passes
/-! # The steps of an honest member after its test, with signatures for proofs -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {z : Seeds p.N π} {g : (x : In p π) → x.Out}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α : Type}

variable (enc Γ H E) in
/-- A list of moves, in turn. -/
def run (moves : List (Move p π)) (s : State p π) : Code p π (State p π) :=
  moves.foldlM (fun s mv => Prod.snd <$> drive enc Γ H E mv s) s
theorem run_nil (s : State p π) : run enc Γ H E [] s = pure s := rfl
theorem run_cons (mv : Move p π) (l) (s : State p π) :
    run enc Γ H E (mv :: l) s = (drive enc Γ H E mv s) >>= fun r => run enc Γ H E l r.2 := by
  rw [run, List.foldlM_cons, bind_map_left]; rfl
theorem run_append (l l' : List (Move p π)) (s : State p π) :
    run enc Γ H E (l ++ l') s = run enc Γ H E l s >>= run enc Γ H E l' := by
  rw [run, List.foldlM_append]; rfl
theorem ends_run_cons {P : State p π → Prop} {mv : Move p π} {l s} {Q : State p π → Prop}
    (h : Ends z g (fun r => Q r.2) (drive enc Γ H E mv s)) (h' : ∀ s', Q s' → Ends z g P (run enc Γ H E l s')) :
    Ends z g P (run enc Γ H E (mv :: l) s) := by
  rw [run_cons]; exact Path.bind h fun r hr => h' r.2 hr
theorem ends_run_eq {P : State p π → Prop} {mv : Move p π} {l s s'} (h : Ends z g (fun r => r.2 = s') (drive enc Γ H E mv s))
    (h' : Ends z g P (run enc Γ H E l s')) : Ends z g P (run enc Γ H E (mv :: l) s) :=
  ends_run_cons (Q := fun x => x = s') h fun _ e => e ▸ h'
theorem ends_run_append {P Q : State p π → Prop} {l l' s} (h : Ends z g Q (run enc Γ H E l s))
    (h' : ∀ s', Q s' → Ends z g P (run enc Γ H E l' s')) : Ends z g P (run enc Γ H E (l ++ l') s) := by
  rw [run_append]; exact Path.bind h h'

/-- A member that has tested, with list `M` and transcript `V`. -/
structure Ready (s : State p π) (n : ℕ) (x : Proc p π) (M : Members p × (Party p → π.kem.EK)) (V : Script p π) : Prop where
  at_ : s.procs[n]? = some x
  mem : x.members = some M
  scr : x.script = some V
  live : x.halted = false
theorem drive_ready {mv : Move p π} {s n x M V} (r : Ready s n x M V) (hn : mv.proc = n)
    (hm : match mv with | .enrol .. | .start .. | .deal .. | .status .. => False | _ => True) :
    drive enc Γ H E mv s = step enc Γ H E n x (x.job, M.1) M.2 mv s := by
  subst hn
  cases mv <;> first | exact hm.elim | (unfold drive; rw [r.at_]; simp only [r.mem, Option.elim])
variable {s : State p π} {n : ℕ} {x : Proc p π} {M : Members p × (Party p → π.kem.EK)} {V : Script p π}
theorem path_true (c : Code p π α) : Ends z g (fun _ => True) c := by
  induction c with
  | ret => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : Ends z g P (pure a : Code p π α) := h
theorem step_sums (r : Ready s n x M V) {v k b} (hp : place Γ H E s x = (.sum v k, b)) (o : List Fq) (ho : o.length = v.length) :
    Ends z g (fun y => y.2 = { s with procs := s.procs.set n { x with script := some (V.push (.sums o)) } })
      (drive enc Γ H E (.sums n o) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr, if_pos ho]; rfl
theorem step_coin (r : Ready s n x M V) {k b} (hp : place Γ H E s x = (.coin k, b)) :
    Ends z g (fun y => y.2 = { s with procs := s.procs.set n { x with script := some (V.push (.coin (g (.coin (x.job, M.1) V)))) } })
      (drive enc Γ H E (.coin n) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr]
  exact (ends_ask _).map fun _ e => by rw [e]
theorem step_vouch (r : Ready s n x M V) {k b} (hp : place Γ H E s x = (.echo k, b)) :
    Ends z g (fun y => y.2 = { s with procs := s.procs.set n { x with said := .vouch V :: x.said } })
      (drive enc Γ H E (.vouch n) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr]
  exact Path.map (path_true _) fun _ _ => rfl
/-- Signatures from all listed members. -/
def sigs (M : Members p) (σ : π.sig.Sig) : Proofs p π := fun i => (M i).map fun _ => .inr σ
theorem valid_all (sid : Batch p π) (hC : ∀ i, (sid.2 i).isSome → i ∉ p.C) (y : Party p → Claim p π) (σ : π.sig.Sig) :
    Ends z g (fun A => A = univ.filter fun i => (sid.2 i).isSome) (valid enc x sid y (sigs sid.2 σ)) := by
  unfold valid
  refine Path.map (Path.each (P := fun i r => r ↔ (sid.2 i).isSome) fun i => ?_) fun v hv => ?_
  · simp only [sigs]
    cases e : sid.2 i with
    | none => show (False ↔ _); simp
    | some m => exact ⟨trivial, fun b hb => by show (b ↔ _); simp only [Option.isSome_some, iff_true]; exact hb (hC i (by simp [e]))⟩
  · ext i; simp [hv i]
theorem step_pass (r : Ready s n x M V) {k b} (hp : place Γ H E s x = (.echo k, b)) (hC : ∀ i, (M.1 i).isSome → i ∉ p.C) (σ : π.sig.Sig)
    (hv : .vouch V ∈ x.said) (hT : p.T ≤ #(univ.filter fun i => (M.1 i).isSome)) :
    Ends z g (fun y => y.2 = { s with procs := s.procs.set n { x with script := some (V.push .echoed) } })
      (drive enc Γ H E (.pass n (sigs M.1 σ)) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr]
  refine Path.map (valid_all (x := x) (enc := enc) (x.job, M.1) hC _ σ) fun A e => ?_
  subst e
  rw [if_pos ⟨hv, hT.trans (card_le_card (subset_insert _ _))⟩]
theorem step_release (r : Ready s n x M V) {v note k b} (hp : place Γ H E s x = (.show v note k, b)) :
    Ends z g (fun y => y.2.procs = s.procs.set n { x with said := .shares V v :: x.said } ∧ y.2.disk = s.disk)
      (drive enc Γ H E (.release n) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr, if_true]
  refine Path.bind (path_true _) fun _ _ => ?_
  show _ ∧ _
  split <;> exact ⟨rfl, rfl⟩
theorem step_tell (r : Ready s n x M V) {v k} (hp : place Γ H E s x = (.tell v k, true)) :
    Ends z g (fun y => y.2.procs = s.procs.set n { x with script := some (V.push .told), said := .shares V v :: x.said } ∧ y.2.disk = s.disk)
      (drive enc Γ H E (.release n) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr, Bool.false_eq_true, if_false]
  show _ ∧ _
  split <;> exact ⟨rfl, rfl⟩
theorem step_message (r : Ready s n x M V) {k b} (hp : place Γ H E s x = (.ask k, b)) (m : Bytes) :
    Ends z g (fun y => y.2 = { s with procs := s.procs.set n { x with script := some (V.push (.message m)) } })
      (drive enc Γ H E (.message n m) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr]; rfl
theorem step_take (r : Ready s n x M V) {v note k b} (hp : place Γ H E s x = (.show v note k, b)) (hC : ∀ i, (M.1 i).isSome → i ∉ p.C) (σ : π.sig.Sig)
    (P : List (Engine.Poly p)) (hl : P.length = v.length) (hs : .shares V (P.map (·.at x.party)) ∈ x.said)
    (hT : 2 * p.f + 1 ≤ #(univ.filter fun i => (M.1 i).isSome)) :
    Ends z g (fun y => y.2.procs = s.procs.set n { x with script := some (V.push (.shown (P.map (· 0)))) } ∧
        y.2.disk = s.disk ++ match k (P.map (· 0)) with
          | .store rho t s1 => [(x.party, ⟨(x.job, M.1).2, V.push (.shown (P.map (· 0))), rho, t⟩, s1)] | _ => [])
      (drive enc Γ H E (.take n P (sigs M.1 σ)) s) := by
  rw [drive_ready r rfl trivial]; unfold step
  simp only [hp, r.live, r.scr]
  refine Path.bind (valid_all (x := x) (enc := enc) (x.job, M.1) hC _ σ) fun A e => ?_
  subst e
  rw [if_pos ⟨hl, hs, hT.trans (card_le_card (subset_insert _ _))⟩]
  show _ ∧ _
  split
  · rename_i e; rw [e]; exact ⟨rfl, by simp⟩
  · rename_i e
    refine ⟨rfl, ?_⟩
    split
    · rename_i e'; exact (e _ _ _ e').elim
    · simp
end Gyre.Keyed.Witness
