import Ml87.Glaze.Centred.Proof.Runs.Frame
-- A copy of `Glaze.Centred.Proof.Runs.Ends` at the constants of ML-DSA-87.
/-! # Honest key generation ends in a key -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
namespace Runs
variable {R₀ Qa Qs Qr : ℕ} {K : Crew Γ π} {z : Conf π D test own binds} {g : Fn Γ π} {y : Drawn Γ.ρ} {r : Hist π D test own binds}
variable [Inhabited π.kem.CT] [Inhabited π.sig.Sig]

abbrev Relayed (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) :=
  (Record × Dig × Mat) × (Party Γ.ρ → π.sig.Sig) × Held₅ π D test own binds
/-- The record and Load. -/
def closing (r : Hist π D test own binds) : Net π D test own binds (Relayed π D test own binds) :=
  (recorded (firsts (r.1 0)) (firsts (r.1 1)) (firsts (r.1 2)) fun l => match r.1 3 l with | .four op => op | _ => 0) >>= fun x =>
    everyone (fun _ => .inr (.load x.2.1 (certificate (r.1 4)))) r.2 >>= fun a => pure (x, certificate (r.1 4), a.2)
/-- Rounds 4 and 5, the record and Load. -/
def finish (r : Hist π D test own binds) : Net π D test own binds (Relayed π D test own binds) := next 2 r >>= fun r => next 3 r >>= closing
theorem relay_eq : relay (π := π) (D := D) (test := test) (own := own) (binds := binds) = fun x => relayed x.2 2 >>= finish := funext fun x => by
  rw [relay, relayed_succ, relayed_succ, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; rfl
omit [Inhabited π.kem.CT] in
theorem idle_closing {H : Host Γ π u} {t l} (h : Tied r.2 z ∧ Idle (full r.2 z l)) :
    Sat (net H (model₅ π D test own binds R₀ Qa Qs Qr)) (closing r) (z, t) fun a w => Idle (full a.2.2 w.1 l) := by
  have o {x w} : Sat (net H (model₅ π D test own binds R₀ Qa Qs Qr)) (call (.oracle x)) w fun _ w' => w'.1 = w.1 := sat_under.2 (sat_map.2 (sat_true.mono fun _ _ _ => rfl))
  refine Sat.bind (P := fun _ w => w.1 = z) (o.bind fun _ _ a => o.bind fun _ _ b => o.bind fun _ _ c => o.bind fun _ _ d => o.bind fun _ _ e =>
    sat_pure.2 (e.trans (d.trans (c.trans (b.trans a))))) ?_
  rintro x ⟨_, t⟩ rfl
  exact (idle_round (v := 0) (x := fun _ => .load _ _) (fun _ => trivial) h).bind fun _ _ c => sat_pure.2 c.2
theorem idle_finish {H : Host Γ π u} {t l} (h : Tied r.2 z ∧ Idle (full r.2 z l)) :
    Sat (net H (model₅ π D test own binds R₀ Qa Qs Qr)) (finish r) (z, t) fun a w => Idle (full a.2.2 w.1 l) :=
  (idle_next h).bind fun _ _ h => (idle_next h).bind fun _ _ => idle_closing
/-- All rests pass and `u₀` is short. -/
def Good (test : ℕ → Pair → Prop) (y : Drawn Γ.ρ) : Prop := (∀ i, Clear Γ.Δ test y.2.1 i) ∧ Small (y.2.1.estimate ∅)
/-- The set-up that the draws `y` give. -/
abbrev begins (D : Draws Γ.Δ Γ.R) (y : Drawn Γ.ρ) := (signing D).begun y (centredPair (modPair (y.2.1.estimate ∅)) - y.2.1.estimate ∅)
/-- All parties loaded their parts of the key of `y`. -/
def Ended (y : Drawn Γ.ρ) (a : Relayed π D test own binds) (z : Conf π D test own binds) : Prop :=
  ∀ i, a.1.2.1 ∈ (folder a.2.2 z i).loaded ∧ store a.2.2 z i a.1.2.1 = some ((begins D y).2.1 i)
omit [Inhabited π.kem.CT] [Inhabited π.sig.Sig] in
theorem clear_widen (un : Unweighted Γ.Δ) {d : Deal Γ.ρ} {ψ i} : Clear Γ.Δ test (widen d ψ) i ↔ Clear Γ.Δ test d i := clear_congr un (mine_widen d)
theorem sat_finish (s : Sizes Γ.ρ) (un : Unweighted Γ.Δ) (sure : K.Sure) (h : Ready g K y r z) :
    Sat (net (fix g) (model₅ π D test own binds R₀ Qa Qs Qr)) (finish r) (z, ()) fun a w =>
      (Good test y → Ended y a w.1) ∧ (¬ Good test y → ∃ l, Idle (full a.2.2 w.1 l)) := by
  obtain ⟨a, d, P⟩ := y
  obtain ⟨b, ψ, h, rfl, rfl, pair⟩ := h
  by_cases clear : ∀ i, Clear Γ.Δ test (b.made g).d i
  swap
  · obtain ⟨l, c⟩ := not_forall.1 clear
    exact (idle_finish ⟨h.calm.tied, (h.third l).2.1 c, (h.third l).1⟩).mono fun _ _ e => ⟨fun o => (c ((clear_widen un).1 (o.1 l))).elim, fun _ => ⟨l, e⟩⟩
  obtain ⟨y, ag, wait, said, agree⟩ := h.waits clear
  have out := outcome_ops (g := g) (b := b) (ψ := ψ) s y
  generalize (fun i => b.op g i (ψ i) (y i)) = ops at wait said out
  have coms : firsts (r.1 2) = b.com g ops := by rw [said]; rfl
  rw [coms, show (fun l => (runOf r.2 z l).2.op) = ops from funext fun l => by rw [wait.run]] at pair
  rw [finish, next_eq (x := fun i => .four (b.com g ops) (ag · i)) said fun _ => rfl]
  refine sat_bind.2 (sat_map.2 ((fourth_round wait agree fun _ => rfl).mono ?_))
  rintro ⟨_, st⟩ ⟨z, _⟩ ⟨wait, rfl⟩
  rw [next_eq (s := 3) (x := fun _ => .five ops) (y := fun i => .four (ops i)) rfl fun _ => rfl]
  by_cases small : Small ((widen (b.made g).d ψ).estimate ∅)
  swap
  · exact sat_bind.2 (sat_map.2 ((fifth_fails wait (out.trans (if_neg small))).mono fun _ _ c => have l := ⟨0, s.pos.trans_le s.le⟩
      (idle_closing ⟨c.1.tied, c.2 l⟩).mono fun _ _ e => ⟨fun o => (small o.2).elim, fun _ => ⟨l, e⟩⟩))
  replace out := out.trans (if_pos small)
  refine sat_bind.2 (sat_map.2 ((fifth_round sure wait (fun _ => rfl) out).mono fun a w ⟨calm, p⟩ => ?_))
  have e : (noted g (firsts (r.1 0)) (firsts (r.1 1)) (firsts (r.1 2)) ops) = noted g b.cms b.coins (b.com g ops) ops := by rw [h.first, h.second, coms]
  refine sat_bind.2 (gives_recorded.sat ?_)
  change Sat _ (everyone (fun _ => .inr (.load (noted g (firsts (r.1 0)) (firsts (r.1 1)) (firsts (r.1 2)) ops).2.1 (certificate a.1))) a.2 >>=
    fun c => pure (noted g (firsts (r.1 0)) (firsts (r.1 1)) (firsts (r.1 2)) ops, certificate a.1, c.2)) _ _
  rw [e]
  refine (load_round calm (fun l => by obtain ⟨σ, e, c⟩ := (p l).1; rwa [certificate, e]) fun i => ⟨(p i).2.1, (p i).2.2.1⟩).bind fun c v ⟨_, q⟩ =>
    sat_pure.2 ⟨fun _ i => ⟨(q i).1, ?_⟩, fun n => (n ⟨fun i => (clear_widen un).2 (clear i), small⟩).elim⟩
  rw [(q i).2, (p i).2.2.2, ← mine_widen (ψ := ψ), shift_mine]
  refine congrArg some (congr (congrArg₂ (kept D) ?_ rfl) (funext fun j => ?_))
  · simp [shift, Deal.secret, widen, image_sub]
  · rw [pair _ _ min_le_max, show ({min i j, max i j} : Finset _) = {i, j} by rcases le_total i j with c | c <;> simp [c, pair_comm]]
end Runs
open Runs

theorem completes : Completes := fun Γ π _ _ D test C R₀ Qa Qs Qr row _ un pos sure => pmf_eq fun a => by
  rw [← mean_ind_eq, ← mean_ind_eq, mean_bind, relay_eq, map_eq_pure_bind]
  simp only [mean_map]
  refine whole (sizes row) un pos sure finish _ _ _ (fun K y r z T sure ready => mean_le _ fun c hc => ?_) fun y r z T l idle => mean_le _ fun c hc => ?_
  · obtain ⟨g, -, e⟩ := (sat_ever (S := fun _ o => o = if Good test y then some (begins D y).2.1 else none) ready (fun g h => sat_bind.2 (sat_serve.2
      ((sat_finish (sizes row) un sure h).mono fun x w c => sat_pure.2 (by
        split
        · next good => exact anyOf_eq (c.1 good) fun s e => funext fun i => Option.some.inj ((e i).2.symm.trans (c.1 good i).2)
        · next bad => obtain ⟨l, c⟩ := c.2 bad; exact anyOf_none.2 fun s e => c.2.2.subset (e l).1)))) c hc).2.some laws₅
    refine ind_mono fun o => Eq.trans ?_ (e.symm.trans o)
    by_cases good : Good test y
    · rw [if_pos good, if_pos ⟨trivial, good⟩]
    · rw [if_neg good, if_neg fun c => good c.2]
  · refine ind_mono fun o => (if_neg fun c => c.1).trans (Eq.trans (Eq.symm ?_) o)
    exact sat_bind.2 (sat_serve.2 ((idle_finish idle).mono fun x w c => (sat_pure (P := fun o _ => o = none)).2 (by
      exact anyOf_none.2 fun s e => c.2.2.subset (e l).1))) c hc

end Glaze.Game.Generated
