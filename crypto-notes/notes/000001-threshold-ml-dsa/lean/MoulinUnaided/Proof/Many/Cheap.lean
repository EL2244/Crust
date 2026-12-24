import MoulinUnaided.Proof.Many.Top
import MoulinUnaided.Proof.Composed
import MoulinUnaided.Proof.Quantum.Lift
/-! # The counts of the reduction to one key, and the joined bound -/
noncomputable section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function Finset Prog.Calls
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}

theorem calls_prep {σ : Type} {D : Kind σ} {c : Oracle → Bool} (bad caller y z) : (Prep.answer Q bad (D.draw bad) caller y z).Calls c 0 := by
  obtain ⟨b, k⟩ := z
  cases y with
  | name => cases caller <;> trivial
  | fetch sid t new =>
    cases caller with
    | none => trivial
    | some i =>
      simp only [Prep.answer]
      cases b.may bad i sid t new; · trivial
      cases b.drawn sid; exacts [fun _ _ => trivial, trivial]
theorem calls_ideal {c : Oracle → Bool} (bad caller y z) : ((many G Q).ideal bad caller y z).Calls c 0 := by
  rcases y with (_ | _) | y | y
  exacts [trivial, (calls_prep (D := all G Q bad) ..).map, trivial, trivial]
theorem calls_answer (x : Move (many G Q)) (u) : ((capped _ Q).answer x u).Calls (fun _ => true) 39 := by
  cases x <;> simp only [Model.answer]
  · exact (call_one _).map.mono (by omega)
  · rename_i i n x
    let c : Oracle ⊕ (many G Q).Ask → Bool := Sum.isLeft
    have h₀ := Machine.calls_step (c := fun y => y matches .inl (.inl _)) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      i n (u.state i) x
    have h₁ : ((many G Q).step i n x () (u.state i)).Calls c (1 * (39 * 1 + 2 * 0)) :=
      Prog.Calls.via (fun y => by rcases y with (y | y) | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h₀
    refine Prog.Calls.ite (sample_bind fun _ => bind_le (Prog.Calls.serve (k := 1) (fun y s => ?_) h₁ _) (fun _ => pure _ 0) le_rfl) trivial
    cases y; exacts [(call_one _).map, calls_ideal ..]
  · trivial
  · exact Prog.Calls.ite ((calls_ideal ..).map.mono (by omega)) trivial
theorem calls_keyHost {c : Move (scheme Q) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
    (g x) (u : Cfg G Q) : (keyHost g x u).Calls c (39 * a + 2 * b) := by
  have h (y) : (here y u).Calls c (a * 39) := Prog.Calls.via (g := fun z => pass (.oracle z))
    (fun z => (Prog.Calls.call _).mono (by simpa using ha z)) (calls_answer y u)
  have p (y) (e : y.isOracle = false) : (pass y).Calls c b := ⟨hb y e, fun _ => trivial⟩
  unfold keyHost
  split
  · refine Prog.Calls.ite (bind_le (h _) (fun _ => ?_) (b := b) (by omega)) (Prog.Calls.ite
      (bind_le (p _ rfl) (fun _ => bind (p _ rfl) fun _ => pure _ 0) (by omega)) ((h _).mono (by omega)))
    exact Prog.Calls.ite (bind (p _ rfl) fun _ => pure _ 0) trivial
  · exact bind_le (h _) (fun _ => Prog.Calls.ite (bind (p _ rfl) fun _ => pure _ 0) trivial) (b := b + 0) (by omega)
  · exact Prog.Calls.ite ((p _ rfl).map.mono (by omega)) ((h _).mono (by omega))
  · exact Prog.Calls.ite ((p _ rfl).map.mono (by omega)) ((h _).mono (by omega))
  · exact bind_le (p _ rfl) (fun _ => h _) (by omega)
  · exact (h _).mono (by omega)
theorem cheapKeys : CheapKeys := fun G Q g =>
  ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => rfl⟩ | cases h),
    fun x s => calls_keyHost (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) g x s,
    fun x s => calls_keyHost (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) g x s⟩
theorem atKey_counts (g) {A : Adversary (many G Q) (Forgery τ)} {n M} (hn : ∀ i, Law.Calls Move.isOracle (A i) n) (hM : Sends Move.isOracle A M) :
    (∀ i, Law.Calls Move.isOracle (atKey g C A i) (n + 39 * M)) ∧ Sends Move.isOracle (atKey g C A) (2 * M) := by
  refine ⟨fun i k _ => law_map Prod.fst (law_mono (law_serve (k := 1) (k' := 39) (fun x s => ?_) (hn _) (hM _) _) (by omega)),
    fun i k _ => law_map Prod.fst ((cheapKeys G Q g).sends (hM _) _)⟩
  split_ifs with e
  · obtain ⟨y, f, -, hy⟩ := (cheapKeys G Q g).forward x e; rw [hy]; exact (call_one y).map
  · exact (cheapKeys G Q g).oracles x s
theorem manySecure_of (s : Secure) : ManySecure := fun G Q C A α n M h1 range hn hM cap => by
  have each (g) := s Q C (atKey g C A) α _ _ ⟨h1, range, (atKey_counts g hn hM).1, (atKey_counts g hn hM).2, by omega⟩
  have sum {f : ℕ → ℝ} {x : ℝ} (h : ∀ g, forgery Q C (atKey g C A) ≤ f g + x) : forgeryMany G Q C A ≤ ∑ g ∈ Finset.range G, f g + G * x :=
    (manyKeys G Q C A).trans ((sum_le_sum fun g _ => h g).trans_eq (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]))
  exact ⟨sum fun g => (each g).1, sum fun g => (each g).2⟩
theorem manySmall : ManySmall := fun G Q n M h1 a b c d => by
  rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (small Q _ _ h1 a b c (by omega)) G.cast_nonneg
end MoulinUnaided.Many
