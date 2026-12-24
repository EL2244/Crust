import Freshet.Dealing.Proof.UnnumberedStep
/-! # Tables whose entries name no session: the proofs

The identity keys are made alike in both games, the adversary's run is coupled move by move, and the tests at the end read
`H` alone. The reduction passes each move on, and adds at most `D` calls after a request. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Unnumbered
open Common ShortLived Classical Finset Function _root_.Freshet.Dealing.Count
open Showing (Code up)
open scoped ENNReal

variable {G : Setting}
/-! ## The two games -/
/-- The reduction's first notes. -/
def Notes.start (G : Setting) : Notes G := ⟨fun _ => 0, fun _ _ => none, fun _ _ _ => none⟩
theorem tabs_start (n : ℕ) (names : Bytes → ℕ) : Tabs n n names (fun _ => none : TT G) fun _ => none := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => absurd rfl e, fun _ _ _ _ e => ?_, ?_⟩
  · cases e
  · have : Used (fun _ => none : TT G) = ∅ := by ext d; simp [Used]
    simp [this]
/-- The identity keys. -/
def keys (G : Setting) : O G (Party G → G.Γ.PK × G.Γ.SK) := each G.N fun _ => G.Γ.keygen.via fun x => read (.h x)
/-- The test at the end of either game. -/
def ends (E : Ending G → Prop) (a : Rho × Mat) (pub : Keys G) (F : Forgery G) (w : State G × TT G) : ℝ≥0∞ :=
  mean (lawWith orc (up (passes a pub F)) w.2) fun o => ind (E ⟨a, pub, F, o.1, w.1⟩)
theorem chance_eq (𝒜 : Showing.Adversary G) (E : Ending G → Prop) : chance 𝒜 E = (mean (unif (Rho × Mat)) fun a =>
    mean (lawWith orc (up (keys G)) fun _ => none) fun k =>
      mean (lawWith (under orc (host a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) (.empty, k.2))
        fun r => ends E a (fun i => (k.1 i).1) r.1 r.2).toReal := by
  unfold chance game
  rw [Showing.lazy_true, Showing.val, mean_lawWith_map, mean_lawWith_sample_seq]
  congr 2; funext a
  rw [mean_lawWith_seq]
  congr 1; funext k
  rw [mean_lawWith_seq, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure, ends]
theorem numbered_eq (𝒜 : Showing.Adversary G) (E : Ending G → Prop) : Showing.chance (toNumbered 𝒜) E =
    (mean (unif (Rho × Mat)) fun a => mean (lawWith orc (up (keys G)) fun _ => none) fun k =>
      mean (lawWith (under (hS a fun i => (k.1 i).2) plays) (𝒜 (a, fun i => (k.1 i).1)) (Notes.start G, .empty, k.2))
        fun r => ends E a (fun i => (k.1 i).1) r.1 r.2.2).toReal := by
  unfold Showing.chance Showing.game
  rw [Showing.lazy_true, Showing.val, mean_lawWith_map, mean_lawWith_sample_seq]
  congr 2; funext a
  rw [mean_lawWith_seq]
  congr 1; funext k
  rw [mean_lawWith_seq, mean_lawWith_serve]
  unfold toNumbered
  rw [mean_lawWith_map, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure, ends]
/-- **Any event on the ending**, for an adversary with at most `n` moves. -/
theorem chance_le (𝒜 : Showing.Adversary G) (E : Ending G → Prop) {n : ℕ} (hn : ∀ i, (𝒜 i).Calls (fun _ => true) n) :
    chance 𝒜 E ≤ Showing.chance (toNumbered 𝒜) E + (n : ℝ) ^ 2 / 2 ^ 512 := by
  have le1 : ∀ a pub F (w : State G × TT G), ends E a pub F w ≤ 1 := fun _ _ _ _ => mean_le_one _ fun _ => ind_le_one _
  have e : ((n : ℝ≥0∞) * (n * (1 / 2 ^ 512))).toReal = (n : ℝ) ^ 2 / 2 ^ 512 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  rw [chance_eq, numbered_eq, ← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => le1 ..)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  have start := run_quiet (tabs_start (G := G) n fun _ => 0) (up_quiet (p := keys G) (calls0_each fun _ => onH_quiet _))
    (fun k => mean (lawWith (under orc (host a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) (.empty, k.2))
      fun r => ends E a (fun i => (k.1 i).1) r.1 r.2)
    (fun k => mean (lawWith (under (hS a fun i => (k.1 i).2) plays) (𝒜 (a, fun i => (k.1 i).1)) (Notes.start G, .empty, k.2))
      (fun r => ends E a (fun i => (k.1 i).1) r.1 r.2.2) + n * (n * (1 / 2 ^ 512)))
    (fun _ => mean_le_one _ fun _ => le1 ..) fun k k' ⟨e1, e2⟩ => by
      rw [← e1]
      have c := Coupled.run (Inv := Inv n) (c := fun _ => 1) (κ := 1) (δ := n * (1 / 2 ^ 512)) le_rfl
        (fun x u u' m hx h => by
          rw [one_pow, Nat.cast_one, one_mul]; exact move_step (a := a) (sk := fun i => (k.1 i).2) x u u' hx h)
        (Prog.Spent.of_calls (hn (a, fun i => (k.1 i).1))) (s := (.empty, k.2)) (t := (Notes.start G, .empty, k'.2))
        ⟨rfl, e2, fun _ _ => ⟨rfl, rfl⟩⟩
      rw [one_pow] at c
      have := c (fun r => ends E a (fun i => (k.1 i).1) r.1 r.2) (fun r => ends E a (fun i => (k.1 i).1) r.1 r.2.2)
        (fun _ => le1 ..) fun r r' ⟨e1, m, i⟩ => by
          have q := run_quiet i.tabs (up_quiet (passes_quiet a (fun i => (k.1 i).1) r.1))
            (fun o => ind (E ⟨a, fun i => (k.1 i).1, r.1, o.1, r.2.1⟩)) (fun o => ind (E ⟨a, fun i => (k.1 i).1, r.1, o.1, r.2.1⟩))
            (fun _ => ind_le_one _) fun o o' e => by rw [e.1]
          rw [one_mul, add_zero] at q
          unfold ends
          rw [← e1, ← i.same]
          exact q
      rwa [one_mul] at this
  rwa [one_mul, add_zero, mean_add_const] at start

/-! ## Counts -/
variable {o : Showing.Move G → Bool}
theorem after_calls (κ : Fin G.U) (l : Party G) (y : Ask G) (nt : Notes G) {k : ℕ} (ho : ∀ z, (oracle z).Calls o k) :
    (after κ l y nt).Calls o (G.D * k) := by
  cases y with
  | key =>
    simp only [after]
    split
    · exact (Prog.Calls.each fun i => by exact ho _).bind fun _ => Prog.Calls.pure _ 0
    · exact Prog.Calls.pure _ _
  | table =>
    simp only [after]
    split
    · exact ((ho _).map.map).mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact Prog.Calls.pure _ _
  | _ => exact Prog.Calls.pure _ _
theorem plays_hash (x : Showing.Move G) (nt : Notes G) :
    (plays x nt).Calls Showing.Move.isHash (if x.isHash then 1 else G.D) := by
  have one : ∀ z : Point G, (oracle z).Calls Showing.Move.isHash 1 := fun _ => Prog.Calls.call_one _
  have pass : ∀ x : Showing.Move G, ((·, nt) <$> (call x : Lower G _)).Calls Showing.Move.isHash (if x.isHash then 1 else G.D) :=
    fun x => (Prog.Calls.call x).map.mono (by cases x.isHash <;> simp)
  rcases x with (z | _ | ⟨κ, l, y⟩ | _) | _ | _ | _ | _ <;> try exact pass _
  · rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact pass _
    cases z <;> exact pass _
  · refine Prog.Calls.bind_le (a := 0) (b := G.D * 1) (Prog.Calls.call_zero rfl 0) (fun r => ?_) (by simp [Showing.Move.isHash, Move.isHash])
    exact Prog.Calls.ite (after_calls κ l y nt one).map (Prog.Calls.pure _ _)
theorem plays_other (x : Showing.Move G) (nt : Notes G) :
    (plays x nt).Calls (fun x => !x.isHash) (1 * (!x.isHash).toNat) := by
  have pass : ∀ x : Showing.Move G, ((·, nt) <$> (call x : Lower G _)).Calls (fun x => !x.isHash) (1 * (!x.isHash).toNat) :=
    fun x => (Prog.Calls.call x).map.mono (by simp)
  rcases x with (z | _ | ⟨κ, l, y⟩ | _) | _ | _ | _ | _ <;> try exact pass _
  · rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact pass _
    cases z <;> exact pass _
  · refine Prog.Calls.bind_le (a := 1) (b := 0) (Prog.Calls.call_one _) (fun r => ?_) (by simp [Showing.Move.isHash, Move.isHash])
    refine Prog.Calls.ite (Prog.Calls.map ?_) (Prog.Calls.pure _ _)
    cases y with
    | key =>
      simp only [after]
      split
      · exact calls0_bind (calls0_each fun i => Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ 0
      · exact Prog.Calls.pure _ _
    | table =>
      simp only [after]
      split
      · exact (Prog.Calls.call_zero rfl 0).map.map
      · exact Prog.Calls.pure _ _
    | _ => exact Prog.Calls.pure _ _

/-! ## The claims -/
theorem reduces : Reduces := by
  intro G 𝒜 qh qm hh hm
  refine ⟨fun E => chance_le 𝒜 E fun i => Prog.Calls.of_le (fun x _ => by cases x.isHash <;> rfl) ((hh i).or (hm i)),
    fun i => ?_, fun i => ?_⟩
  · have := Prog.Calls.serve_two plays_hash (hh i) (hm i) (Notes.start G)
    rw [one_mul] at this
    exact this.map
  · have := Prog.Calls.serve plays_other (hm i) (Notes.start G)
    rw [one_mul] at this
    exact this.map
theorem unforgeable_of (h : Showing.Unforgeable) : Unforgeable := fun G w hG hw W eS μ e δ hW he hI hδ o₀ 𝒜 qh qm hh hm => by
  obtain ⟨h1, h2, h3⟩ := reduces G 𝒜 qh qm hh hm
  have := h G w hG hw W eS μ e δ hW he hI hδ o₀ (toNumbered 𝒜) _ qm h2 h3
  have := h1 Ending.Forged
  unfold added
  linarith
theorem unforgeableLate_of (h : Showing.UnforgeableLate) : UnforgeableLate :=
  fun G w hG hw W eS μ e δ hW he hI hδ 𝒜 qh qm hh hm => by
    obtain ⟨h1, h2, h3⟩ := reduces G 𝒜 qh qm hh hm
    have := h G w hG hw W eS μ e δ hW he hI hδ (toNumbered 𝒜) _ qm h2 h3
    have := h1 Ending.Forged
    unfold added
    linarith
end Freshet.Dealing.Unnumbered
