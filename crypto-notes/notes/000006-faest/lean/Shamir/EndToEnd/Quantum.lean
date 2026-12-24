import Shamir.EndToEnd.QuantumStop
import Shamir.EndToEnd.Count
import Shamir.EndToEnd.Compose
import Rep3.EndToEnd.QuantumBound
/-! The theorems of Spec/QuantumComposition.lean, from the classical steps. -/
namespace Faest.Shamir.E2E.QLift
open Prog hiding pure bind
open Faest.Quantum
open Faest.Quantum.Lift (count_sim count_union qProbWith_eq ev_ex)
open Rep3.E2E (quantumProb quantumAdvCtr advCtr)
open Rep3.E2E.QLift (acts_prob acts_run acts_lift acts_ofProg staticGame_eq shadow shadow_bind shadow_ofProg shadow_simulate shadow_atMost
  ctr_le probWith_closed)
open QStop

section game
variable (D : Scenario) (M : Simulation D.G) {A : QuantumAdversary D.G} {B : Adversary D.G}
  (hB : ∀ start, Lift.Acts D.H (·.2 = []) (qinit A.d) (A.run start) (B start))
include hB

theorem acts_experiment (strong) : Lift.Acts D.H (· = false) (qinit A.d) (D.quantumExperiment strong A) (D.experiment strong B) :=
  Lift.Acts.after D.drawOwner fun o => (((hB _).simulate (D.parties o) {}).simulate (keys D.G) []).map
    (fun r => D.wins o strong r.1.1 r.1.2) fun r (h : r.1.1.2 = []) => by simp [Scenario.wins, h]

theorem advantage_eq (strong) : D.quantumAdvantage strong A = qnorm (qinit A.d) * D.advantage strong B :=
  acts_prob (acts_run (acts_experiment D hB strong) _ _)

theorem distinguisher_eq (strong g) : quantumProb D.H ((D.quantumDistinguisher strong A).lift (S := Rep3.E2E.Streams) g) =
    qnorm (qinit A.d) * ((D.distinguisher strong B).lift (S := Rep3.E2E.Streams) g).prob :=
  acts_prob (acts_lift (acts_run (acts_experiment D hB strong) _ _) g)

theorem forger_eq (strong) : qProbWith D.H (Static.quantumGame D.setup D.prf strong (D.quantumForger M A)) =
    qnorm (qinit A.d) * probWith D.H (Static.game D.setup D.prf strong (D.forger M B)) :=
  staticGame_eq D.setup (A := D.quantumForger M A) (B := D.forger M B) (fun _ _ => Lift.Acts.after _ fun _ => acts_run (hB _) _ _) _ _

end game

variable (D : Scenario) (M : Simulation D.G) {A : QuantumAdversary D.G} {qh qr qs : Nat}

abbrev Log := Scenario.Boxed D.G × List (Job D.G)

def logged : Handler (Boxes D.G) Sig.empty (Log D) := fun (m : Move D.G) s =>
  (D.idealBoxes M D.runProgram m s.1).bind fun x => .pure (x.1, x.2, m.job :: s.2)
def loggedRO : Handler (Boxes D.G) (RO D.C.P.M) (Log D) := fun m s => (logged D M m s).lift fun q => Empty.elim q
def found (s : Log D) : Option (Msg × Msg) := (s.2.filterMap (D.pairOf M s.1)).find? (D.frame .keyGen).collides

/-- B finds no more than the search in A that stops. -/
def Finds (A : QuantumAdversary D.G) (B : Adversary D.G) : Prop := ∀ start (g : Handler (Api D.G) (Boxes D.G) (Memory D.G × Static.Keyring D.G)) t,
  Le D.H (loggedRO D M) (found D M) (qinit A.d) ((A.run start).against g t) ((B start).simulate g t)

theorem until_collides {S : Sig} {m d α σ} {h : Handler S (RO m) σ} {f : σ → Option (Msg × Msg)} {c : Msg × Msg → Bool}
    (hf : ∀ s x, f s = some x → c x = true) (H) (p : QProg S m d α) (s ψ) :
    (untilFound h f p s).runK H ψ (fun o χ => ind (o.isSome = true) * qnorm χ) =
      (untilFound h f p s).runK H ψ fun o χ => b2r (o.any c) * qnorm χ := by
  induction p generalizing s ψ with
  | pure => show ind (false = true) * _ = (0 : Rat) * _; rw [ind_false nofun]
  | unif n k ih => exact avg_congr fun i => ih i s ψ
  | gate U _ k ih => exact ih _ _
  | measure b k ih => simp only [untilFound, QProg.runK_measure, ih]
  | qquery x put _ k ih => exact ih _ _
  | query q k ih =>
    simp only [untilFound, runK_ofProg_bind]
    congr 1; funext r; split
    next e =>
      obtain ⟨x, e'⟩ := Option.isSome_iff_exists.1 e
      show ind ((f r.2).isSome = true) * _ = b2r ((f r.2).any c) * _
      rw [ind_true e, e', Option.any_some, hf _ _ e']; rfl
    next => exact ih _ _ _

theorem hash_le {B : Adversary D.G} (hB : Finds D M A B) (strong) : qnorm (qinit A.d) * D.advHash M strong B ≤ D.quantumAdvHash M strong A := by
  have le : Le D.H (loggedRO D M) (found D M) (qinit A.d) (D.quantumExperiment strong A) (D.experiment strong B) :=
    le_after D.drawOwner fun o => by
      rw [QProg.against, QProg.against, qsim_sim, QProg.bind_assoc]
      simp only [bind_eq, pure_eq]
      rw [simulate_simulate (S := Api D.G) (S' := Needs D.G) (D.parties o), bind_assoc']
      exact (hB _ _ _).map _ _
  have := le (fun _ => ({}, none), []) rfl
  rw [until_collides (f := found D M) (c := (D.frame .keyGen).collides) (fun _ _ e => List.find?_some e)] at this
  rw [Scenario.quantumAdvHash, quantumProb, qProbWith_eq, lift_bind', run_bind, Scenario.quantumFinder, until_lift]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ (qnorm_nonneg _)) this
  rw [Scenario.advHash, ← probWith_closed (H := D.H) _ (fun q => Empty.elim q), Thr.probWith_eq, ← ev_ex]
  simp only [Scenario.finder, bind_eq, pure_eq]
  rw [lift_bind, lift_bind, lift_simulate]
  simp only [lift_pure, Prog.ev_bind, Prog.ev_pure]
  refine Prog.ev_mono _ _ fun r => ind_mono fun c => ?_
  show (found D M r.2).isSome = true
  cases e : found D M r.2
  · rw [show List.find? _ _ = none from e] at c; simp [Frame.collides] at c
  · rfl

theorem shadow_distinguisher (strong) : shadow (D.quantumDistinguisher strong A) = D.distinguisher strong fun s => shadow (A.run s) := by
  simp only [Scenario.quantumDistinguisher, Scenario.quantumExperiment, Scenario.distinguisher, Scenario.experiment, shadow_bind,
    shadow_ofProg, shadow_simulate, shadow, bind_eq, pure_eq]

theorem shadow_forger (pk l) : shadow ((D.quantumForger M A).run pk l) = D.forger M (fun s => shadow (A.run s)) pk l := by
  simp only [Scenario.quantumForger, Scenario.forger, shadow_bind, shadow_ofProg, shadow_simulate, shadow, bind_eq, pure_eq]

theorem shadow_bounded (h : A.Bounded qh qr qs) : Adversary.Bounded (fun s => shadow (A.run s)) qr qs :=
  fun s => ⟨shadow_atMost.2 (h s).2.1, shadow_atMost.2 (h s).2.2⟩

theorem bounded (hD : D.Standard) (h : A.Bounded qh qr qs) :
    Static.QuantumBounded (D.quantumForger M A) { D.budget qr qs with hash := fun _ => qh } := by
  intro pk l
  have c := forger_bounded D M hD (shadow_bounded D h) pk l
  simp only [← shadow_forger, shadow_atMost] at c
  refine ⟨fun t => count_union (c₁ := fun _ => false) (n₁ := qh) (n₂ := 0) ?_ (c.1 t) fun _ => .inr, c.2⟩
  exact QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_false _ _)) fun _ => (count_sim (fun _ _ => atMost_false _ _) ((h _).1 t) _).map _

theorem apply_static {P} (all : Static.ForAllQuantumSetups P) (h : D.Standard) {B q} (hB : Static.QuantumBounded B q) : P D.G D.setup B q := by
  obtain ⟨⟨C, n, t, f, r⟩⟩ := D
  obtain ⟨⟨s, T, b, e, lam⟩, -, hn, few, -⟩ := h
  obtain rfl : C = _ := e
  refine all s T b n t f r (by rw [lam]; exact hn) _ few (fun sid => ?_) B q hB
  simp only [Scenario.setup]; split
  · exact (Static.codesAreSafe s T b n t f r).2
  · exact (Static.codesAreSafe s T b n t f r).1

theorem scale {w u g a a' r : Rat} {p q : Nat} (w0 : 0 ≤ w) (w1 : w ≤ 1) (h1 : u ≤ g + a + ((p + 1 : Nat) : Rat) * (200 / 2 ^ 128))
    (h2 : w * g ≤ r + ((3 * p + q : Nat) : Rat) / 2 ^ 128) (h3 : w * a ≤ a') :
    w * u ≤ r + a' + ((203 * (p + 1) + q : Nat) : Rat) / 2 ^ 128 := by
  have a := Rat.mul_le_mul_of_nonneg_left h1 w0
  have b := Rat.mul_le_mul_of_nonneg_right w1 (Rat.natCast_nonneg (a := p + 1))
  simp only [Rat.natCast_add, Rat.natCast_mul] at a b h2 ⊢
  clear h1; grind

end QLift
open QLift QStop Prog Faest.Quantum
open Rep3.E2E.QLift (ctr_le acts_ofProg shadow_atMost)

theorem quantumComposes_of (S : Steps) : QuantumComposes := by
  intro D M h hr A qh qr qs hA strong η hη
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => dequantise' (Memory D.G × Static.Keyring D.G) D.H (loggedRO D M) (found D M)
    (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
  have acts := fun s => (hB s).1
  rw [advantage_eq D acts, S.ctr D h (fun job pk p => (hr job pk p).reads), ← distinguisher_eq D acts]
  refine ctr_le hη ?_
  rw [distinguisher_eq D acts]
  refine scale (qnorm_nonneg _) (qnorm_init_le _) (Rat.le_trans (S.hybrid D M h _ (by decide +kernel) hr strong B)
    (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (S.static D M h strong B)))) ?_ (hash_le D M (fun s => (hB s).2) strong)
  have l : (2 : Rat) ^ D.G.C.P.lam = 2 ^ 128 := by obtain ⟨⟨s, T, x, e, l⟩, -⟩ := h; rw [e, ← l]; rfl
  rw [← forger_eq D M acts, ← l]
  exact apply_static D Static.qToPre h (bounded D M h hA) D.H D.prf strong

theorem quantumResources : QuantumResources := by
  intro D M hD A qh qr qs hA
  refine ⟨fun strong => shadow_atMost.1 ?_, fun pk =>
    (Static.QLift.bounded D.setup (bounded D M hD hA) (Q := qh + 2 * qr + D.qp) (fun t => ?_) pk).2⟩
  · rw [shadow_distinguisher]; exact distinguisher_atMost D hD strong _
  · simp only [Static.qReduction, Scenario.budget]; split <;> split <;> omega

theorem quantumExtends : QuantumExtends := fun D A => by
  intro Q
  have acts (s) : Lift.Acts D.H (·.2 = []) (qinit Q.d) (Q.run s) (A s) := acts_ofProg _
  have one : qnorm (qinit Q.d) = 1 := ext_qnorm_init
  refine ⟨fun _ _ h s => ⟨fun _ => QProg.atMost_ofProg (atMost_false _ _), QProg.atMost_ofProg (h s).1, QProg.atMost_ofProg (h s).2⟩,
    fun strong => ?_, fun strong η => ?_, fun M strong => ?_, fun M pk l => ?_⟩
  · rw [advantage_eq D acts, one, Rat.one_mul]
  · rw [Rep3.E2E.quantumAdvCtr, distinguisher_eq D acts, distinguisher_eq D acts, one, Rat.one_mul, Rat.one_mul, Rep3.E2E.advCtr]
  · have := hash_le D M (A := Q) (B := A) (fun s g t => ?_) strong
    · rwa [one, Rat.one_mul] at this
    have := le_after (H := D.H) (h := loggedRO D M) (found := found D M) (ψ := qinit Q.d) ((A s).simulate g t)
      (k := .pure) (K := .pure) fun _ => le_pure _ _
    rw [QProg.bind_pure, bind_pure'] at this
    simpa only [Q, QProg.against, QProg.simulate_ofProg] using this
  · simp only [Scenario.quantumForger, Scenario.forger, Q, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]

theorem realised_of (s : Secure) {D : Scenario} {L} (hL : D.ValidMenu L) : (D.running L).Realised (D.simulation L) (200 / 2 ^ 128) :=
  fun job pk h => by
    by_cases a : L.allows job = true
    · have := s _ (D.committee L job) _ _ (D.length job) hL.1 fun ident => hL.2 job pk ident h a
      simp only [Scenario.simulation, ite_eq_left a]
      cases job <;> exact this
    · simp only [Scenario.simulation, ite_eq_right a]
      exact Refuse.realises ((D.running L).frame job) _ (by decide +kernel)

theorem quantumUnforgeable_of (c : QuantumComposes) (s : Secure) : QuantumUnforgeable := fun D L hD hL =>
  c (D.running L) (D.simulation L) hD (realised_of s hL)

end Faest.Shamir.E2E
