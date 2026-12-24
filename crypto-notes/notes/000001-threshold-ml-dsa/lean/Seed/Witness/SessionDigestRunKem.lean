import Seed.Witness.SessionDigestRunFour
import Seed.Witness.SessionKem
/-! # The session with a real KEM and real digests can be played -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Frame
section General
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct Dg Y : Type} {k : ℕ}
  [Fintype L] [Fintype EK] [Fintype Ct] (w : Frame p Pr (Real.kinds L Sd Cn EK Ct) K G Col k) [Fintype Pr] [Fintype F]
  [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y]
  [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {N B : ℕ} {ε η : ℝ} (proc : F → Pr) (s : S) (M : Finset F) (j : F) (u : U) (d : Ct)
variable (Y Dg) in
/-- The probe as an adversary in the game with a real KEM. It reads the join list from the joins. -/
def kemPlayer : Prog (Real.KCall w Dg) (Real.KCall.Reply Y) Bool :=
  let ask (x : Real.Call w Dg) := Prog.ask (R := Real.KCall.Reply Y) (α := Bool) (.game x)
  Dig.probe w proc s M j (fun π x => ask (.round π x)) (fun r => ask (.hash (.run r))) (fun t => ask (.fix t))
    (fun r => ask (.vote r (p.row u) j 0 d)) (fun r => ask (.testSeed r u)) .ret
variable {w proc s M}
/-- If the KEM never fails, an honest session ends with a final table, a vote and an answered test. -/
theorem kemPlayer_play (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) (hT : 1 < p.T s) (c : Real.Code w Dg)
    (kem : Kem Sd Cn EK DK Ct K)
    (hk : ∀ sd m, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 = (kem.encaps (kem.keygen sd).1 m).2)
    (real : Bool) : Real.kPlay real kem (kemPlayer Dg Y w proc s M j u d)
      (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun y => ?_).trans share_true
  set w' := Real.withSecrets w y.1 (Real.onSeeds kem)
  have hw' : w'.Ok N B ε η := ⟨hw.setup, hw.quorum, hw.point, fun r i j => ⟨fun ρ _ _ e c hc => by
    rw [dealt, e] at hc
    cases hc
    exact hk _ _, hk _ _⟩, hw.check, hw.streamed, hw.low, hw.sound, hw.slots, hw.flat⟩
  have sv : ∀ x : Real.Call w Dg, ¬ (x matches .hashKey .. | .hashStream ..) → Dig.Serves (α := Bool)
      (fun x xs => (Real.answerOf w' real y.2 xs x, x :: xs)) (Real.stateOf w' y.2) Safe real (y.2.to w') (x.to w')
      fun k => .ask (.game x) fun a => k (by cases x <;> exact a) := fun x hx xs =>
    ⟨.game x :: xs, rfl, fun _ _ e => Runs.ask (by cases x <;> first | exact e | exact absurd rfl hx)⟩
  obtain ⟨t, e1, e2⟩ := Dig.probe_runs (w := w') (j := j) (u := u) (d := d) (t0 := []) hw' hf ⟨h.proc, h.sub, h.many⟩ hT
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩
    (fun π x => sv (.round π x) (by simp)) (fun r => sv (.hash (.run r)) (by simp)) (fun t => sv (.fix t) (by simp))
    (fun r => sv (.vote r (p.row u) j 0 d) (by simp)) (fun r => sv (.testSeed r u) (by simp)) rfl
  exact ⟨_, e1, iff_true_intro ⟨rfl, e2⟩⟩
end General

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop) (u : U)
/-- Four parties, or three with one missing, run the session in the game with a real KEM to a final table, a vote and
an answered test, on every draw. -/
theorem kem_runs {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) (real : Bool) : Real.kPlay real (plainKem Key)
    (kemPlayer (L := Unit) (Sd := Unit) (Cn := Key) (EK := Unit) (Ct := Key) Digest Key (four row keyed) procOf ()
      (pts n) 1 u 0) (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  obtain ⟨c⟩ := four_code row keyed
  exact kemPlayer_play _ _ _ (small_ok 1 row keyed) (finds_all row keyed) (team row keyed h3 h4)
    (by change 1 < 3; norm_num) c _ (fun _ _ => rfl) real
end Seed.Witness.Session
