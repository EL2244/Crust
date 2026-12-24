import Aggregate.Statement.LazyShown
import Aggregate.Proof.OnStreams
import Aggregate.Proof.LazyLattice
/-! Entries on demand, with the premise at each table. -/
noncomputable section
namespace Aggregate.Lazy.Proof
open Classical Common Function Form Digest.Family
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
  {U : ℕ} {P : Pointwise D} {names : F.Sub → List Place} (B : Reader F U)

theorem look_free {I E : Type} [Nonempty E] {o : Q → Bool} {read : I → Prog Q R E} (h : ∀ i, (read i).Calls o 0)
    (l : List I) : (look read l).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => exact calls_bind (a := 0) (b := 0 + 0) (h i) fun _ => calls_bind ih fun _ => trivial

/-- A run makes no more marked calls than the adversary makes calls to the honest parties that cost one. -/
theorem run_parties {o : Q → Bool} {mark : (F.Call U ⊕ Place) ⊕ F.proof.In → Bool} {n : ℕ}
    (hB : ∀ pk s, (B pk s).Calls mark n) (keys s₀) {read : Place → Prog Q R D.Entry} {sign salt}
    (h0 : ∀ β, (read β).Calls o 0) (h1 : ∀ u m, (sign u m).Calls o (mark (.inl (.inl (.sign u m)))).toNat)
    (h2 : ∀ l, (salt l).Calls o (mark (.inl (.inl (.register l)))).toNat) :
    (run names B keys s₀ read sign salt).Calls o n := by
  refine calls_bind (b := 0 + (0 + 0)) (calls_serve (o := fun c => mark (.inl c)) (fun x v => ?_)
    (calls_serve (fun x T => ?_) (hB _ s₀) _) _) fun y => calls_bind (look_free h0 _)
      fun T => calls_bind (calls_serve (o := fun _ => false) (fun c log => ?_) (n := 0) ?_ _) fun _ => trivial
  · cases x with
    | inl c => exact host_calls (o := fun c => mark (.inl (.inl c))) h1 h2 c v
    | inr β => exact calls_mono (calls_bind (b := 0) (h0 β) fun _ => trivial) (Nat.zero_le _)
  · rcases x with c | x
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [keeps]; split <;> first | trivial | exact fun _ => trivial
  · simp only [ProofSystem.oracle, keeps]; split <;> first | trivial | exact fun _ => trivial
  · generalize F.proof.verify _ _ = q
    induction q with
    | ret a => trivial
    | draw μ k ih => exact ih
    | ask x k ih => exact ⟨le_rfl, ih⟩

theorem salts {c : ℕ} (h : B.Registers c) : B.Salts names c :=
  fun _ _ _ keys s _ _ _ h0 h1 h2 => run_parties B h keys s h0 h1 h2
theorem playing_salts {c : ℕ} (h : B.Registers c) (aim users keys s) :
    (playing names B aim users keys s).Calls (·.isLeft) c :=
  calls_bind (b := 0) (salts B h _ _ _ keys s _ _ _ (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => calls_inside _ _)
    fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial

variable [Inhabited Γ.Sig]
theorem counts : Counts P names B := by
  refine fun aim users n => ⟨fun h u pk k => calls_aside _ ?_, fun h => ⟨salts B h, playing_salts B h aim users⟩⟩
  unfold forging
  simp only [bind_eq, sample_bind]
  refine calls_mono (calls_bind (b := n + 0) (calls_inside _ _) fun made s => calls_bind (run_parties B h _ _
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun i m => ?_) fun _ _ => trivial) fun _ => trivial) (by omega)
  split_ifs
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact calls_mono (calls_inside _ _) (Nat.zero_le _)

theorem atTables (hP : P.Lawful) {hides} (hh : ∀ test, gap P.make test ≤ hides test) : AtTables P names B hides := by
  intro n ε hL hn hE euf
  have s := fun aim users good u => (same B hP hL aim users good u).1
  have t := tabled B.whole n ε hE hn
  refine ⟨fun addr hp => ⟨?_, fun narrow hb hf => ⟨?_, fun hd => ?_⟩⟩, ?_⟩
  · refine (Aggregate.Proof.twoLayer _ addr hp).trans (add_le_add t.1 (Finset.sum_le_sum fun u _ => ?_))
    rw [(s _ _ _ u).1, (s _ _ ⊤ u).2.1, (s _ _ ⊤ u).2.2]
    exact add_le_add_left (add_le_add_left (hh _) _) _
  · refine (Aggregate.Proof.paidOnce _ addr hp narrow hb hf).trans (add_le_add t.1 (Finset.sum_le_sum fun u _ => ?_))
    rw [(s _ _ _ u).1, (s _ _ ⊤ u).2.1]
    exact add_le_add_left (add_le_add_left (hh _) _) _
  · refine (Aggregate.Proof.flatDigest _ addr hp hd narrow hb hf).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [(s _ _ _ u).1, (s _ _ ⊤ u).2.1]
    exact add_le_add (add_le_add_left (hh _) _) (add_le_add_left (t.2 _) _)
  · refine (Aggregate.Proof.byPosition _).trans (add_le_add t.1 (Finset.sum_le_sum fun a _ => ?_))
    rw [← tester_on B _ _ hP hL, gap_on hP, ← player_eq B _ _ hL, Finset.sum_congr rfl fun u _ => (s _ _ ⊤ u).2.1]
    exact add_le_add_left (add_le_add_left (hh _) _) _

omit [Inhabited Γ.Sig] in
theorem extracts_at {ε} (h : F.proof.Extracts ε) (T s) : (F.at T s).Extracts ε := fun n p hp => by
  refine le_trans ?_ (h n p hp)
  simp only [ProofSystem.cheats, chance_eq, bind_eq, pure_eq, wp_bind, wp_ret]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => wp_le_one _ fun _ =>
    ind_le_one _)) (wp_mono _ fun _ => wp_mono _ fun _ => ind_mono fun a => ⟨a.1, fun b => a.2 fun _ => b⟩)
theorem paidOnce : PaidOnce P names B := ⟨fun hP => atTables B hP fun _ => le_rfl, fun _ => extracts_at⟩

theorem familyPaidOnce (p : Params) : FamilyPaidOnce Γ Place U p := by
  refine ⟨fun _ _ B => atTables B family_lawful (family_hides (Digest.Main.familyHides p)), fun S =>
    ⟨fun _ _ B => atTables B (Streams.Proof.carries S).2.2.2.1 fun test => ((Streams.Proof.carries S).2.2.2.2 test).1,
      fun F names hL T T' o h => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hL (Streams.matrices S T) (Streams.matrices S T') o fun β hβ =>
    congrArg (fun x => (S.read x).getD 0) (h β hβ)
  exact ⟨h1, fun l => and_congr (h2 l) (forall₂_congr fun β hβ => by rw [h β (List.mem_toFinset.1 hβ)]), h3⟩

theorem module_hides (test : Prog Place (fun _ => Digest.Stream) Prop) :
    gap (streams Place).make test ≤ ∑ r, lwe module (mix module r (overStreams test)) :=
  (streams_gap test).trans_le (family_hides (Digest.Main.familyHides _) _)
theorem modulePaidOnce : ModulePaidOnce Γ Place U :=
  fun _ _ B => atTables B (streams_lawful Digest.Main.moduleAgrees) module_hides

theorem shownAtTables (X b) : ShownAtTables Place U X b := by
  intro addr S B n ε hrel hE hn names aim test uf
  have hL := shown_local X b addr S
  have h := ((modulePaidOnce _ names B n ε hL hn hE).1 addr fun _ _ => rfl).2 ⊤ moduleBinds_proof
    (shownForm_faithful X b addr S hrel)
  simp only [wide_top, add_zero] at h
  refine ⟨(h.2 fun _ _ _ _ => rfl).trans_eq ?_, h.1, fun t hR u => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]; rfl
  · have c := fun good => (same B (streams_lawful Digest.Main.moduleAgrees) hL (aim u) (· = u) good u).2 t 4096 hR
    exact ⟨fun good r => (moduleBounds (Digest.Main.familyHides _) Digest.Main.moduleAgrees U X b).2.1 r _ _ (c good).1,
      (c ⊤).2.1⟩
end Aggregate.Lazy.Proof
