import MoulinUnaided.ReadsOn.Quantum.Statement
import MoulinUnaided.Proof.CheapParty
import MoulinUnaided.Proof.Joined.Counts
import Fips204.ReadsOn.Parts.Proof
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire.ReadsOn
open Classical Common Common.Hop Common.Threshold Common.Channels Moulin _root_.ReadsOn _root_.ReadsOn.Parts
open Common.Channels.Quantum (quantumMove realLayer resource gameHost up)
open IdealSigner (Oracle)

section
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ} {c : O → Bool} {w : ℕ}
theorem calls_up {p : Prog O RO β} (h : Law.Calls c p w) : Law.Calls (Sum.elim c fun _ => false) (up (Γ := Γ) p) w :=
  via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
theorem calls_self {p : Prog O RO β} (h : Law.Calls c p w) : Law.Calls c (p.via fun x => call x) w := via_calls (fun _ => calls_call _ le_rfl) h
theorem calls_resource (ideal : ∀ bad i x z, Law.Calls c (P.ideal bad i x z) 0) (bad i x z) :
    Law.Calls (Sum.elim c fun _ => false) (resource (P := P) (Γ := Γ) (fun x => call x) Γ.keyed bad i x z) 0 := by
  rcases x with y | y | _ | _
  · exact calls_up (zero_map (calls_self (ideal ..)))
  · refine calls_up (zero_map ?_)
    simp only [Suite.serve, Suite.keyed, Suite.lookup]
    repeat' first | exact trivial | exact calls_sample _ | apply zero_map | apply calls_ite | split
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
/-- The calls of the real game, from those of the protocol. -/
theorem steps_real (M : Model P.onBoard) (C) (win : LogGoal P α) (setup : Law.Calls c P.setup w)
    (step : ∀ i n x r s, Law.Calls (Sum.elim (Sum.elim c fun _ => false) fun _ => false) (P.step i n x r s) w)
    (ideal : ∀ bad i x z, Law.Calls c (P.ideal bad i x z) 0) (last : ∀ a l, Law.Calls c (win a l) w) :
    (realLayer (Γ := Γ) M C win).Steps quantumMove (Sum.elim c fun _ => false) (fun _ => True) w := by
  refine ⟨fun _ => spends_of (zero_map (calls_up (zero_map (calls_self setup)))) (Hop.leaves_true _), fun x g hx _ => spends_of ?_ (Hop.leaves_true _),
    fun a g _ => calls_up (calls_self (last ..))⟩
  have code {γ : Type} (p : Γ.Code γ) : Law.Calls (Sum.elim c fun _ => false) (P.code Γ (RO' := RO) p) 0 :=
    via_calls (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0).law
  rcases x with z | ⟨i, n, x⟩ | i | ⟨i, x⟩
  · exact absurd rfl hx
  · refine calls_ite (fun r _ => calls_add (m := 0) (p := Prog.serve _ _ _) (serve_calls (c := Sum.elim c fun _ => false) (fun y z => ?_)
      (zero_bind (code _) fun _ => calls_add (m := 0) (serve_calls (fun y t => ?_) (step ..) _) fun _ => zero_bind (code _) fun _ => by exact trivial) _) fun _ => trivial) trivial
    · cases y
      exacts [⟨le_rfl, fun _ => trivial⟩, calls_resource ideal ..]
    · rcases y with (y | y) | y
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
  · exact calls_ite (zero_map (Law.calls_mono (calls_resource ideal ..) (Nat.zero_le _))) trivial
end

attribute [local irreducible] layout handed Engine.crs taskOf
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {c : Oracle → Bool}
theorem calls_ideal (bad i x z) : Law.Calls c ((joined Q Z C R n).ideal bad i x z) 0 := by
  rcases x with ⟨sid, t, new⟩ | _ | _ | y
  · refine zero_map ?_
    rcases i with _ | i
    · trivial
    · simp only [Prep.answer]
      repeat' first | exact trivial | exact calls_sample _ | apply zero_map | apply zero_elim | apply zero_bind | apply calls_ite | split | intro _
  · trivial
  · trivial
  · show Law.Calls _ (ite _ _ _) _
    split_ifs with h; · trivial
    refine zero_map (serve_calls (c := (· matches .base (.inl _))) (fun x u => ?_) (cnt_mode (fun _ _ => rfl) (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _
      (fun w i a v => cnt_real (fun _ _ => rfl) _ _ w i a v) y (fun x e => absurd (e ▸ rfl) h) _) _)
    rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
    any_goals trivial
    exacts [zero_map (calls_one _), calls_ite (zero_map (calls_sample _)) trivial, zero_map (calls_sample _), calls_ite (zero_map (calls_sample _)) trivial]
theorem calls_step (i k x r s) : Law.Calls (Sum.elim (Sum.elim c fun _ => false) fun _ => false) ((joined Q Z C R n).step i k x r s) 39 := by
  refine calls_ite trivial (zero_bind (zero_elim trivial fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => calls_ite (zero_map ?_) trivial)
  refine via_calls (c := Sum.elim (Sum.elim c fun _ => false) fun _ => false) (fun y => ?_)
    (Machine.calls_step (a := 1) (b := 0) (fun _ => Bool.toNat_le _) (fun _ => le_rfl) (fun _ => le_rfl) i k _ x).law
  rcases y with (y | _ | _) | y <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
theorem step_of (p : Common.Channels.Quantum.Played) (p' : Refused.Played) : Step := fun f Q Z C R n A v M b s => by
  obtain ⟨e₁, e₂, e₃⟩ := closedStep _ _ _ _ _ _ _ IdealSigner.ReadsOn.hash (code f Q Z C R n) A
  obtain ⟨run, ⟨one, -⟩, -⟩ := p τ _ _ _ rounds (joined Q Z C R n) (suite f) (board Q Z C R n) C _
  have e : (Env.random Oracle.law).Pr ((code f Q Z C R n).run A ()) = Refused.wireForgery f A := by
    rw [(p' f Q Z C R n A).1, Model.adv, run]; rfl
  refine ⟨e₁.trans e, e ▸ e₃ _ v _ (pointwise_all one)
    ((owns _ _ _ _ _ _ _ _ _ _ _ A M s).1 _ 39 (steps_real _ _ _ (zero_bind ?_ fun _ => trivial) calls_step calls_ideal fun a l => calls_any ?_)) b⟩
  · exact via_calls (c := fun _ => false) (fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law
  · refine Law.calls_mono (Prog.Calls.law ?_) (by omega : 5 ≤ 39)
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
/-- A bound in root form, solved for the chance. -/
theorem near_le {p s r x e : ℝ} (h : Near (p - s) r x e) : p ≤ s + (√(r + e) + x) ^ 2 :=
  sub_le_iff_le_add'.1 ((le_max_left _ 0 |>.trans_eq Real.sq_sqrt'.symm).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2))
theorem secure_of (t : Step) (u : Deep.Secure) : Secure := fun f Q Z C R n 𝒜 α s q d h M i =>
  have w := (t f Q Z C R n 𝒜.shadow _ M ((meets _ _ _ _ _).2 𝒜 q d h i.2.2.2.1.1) i.2.2.2.1.2.1).2
  have y := u f Q Z C R n 𝒜 α s q d h M i
  ⟨quantum_of w (near_le y.1), quantum_of w (near_le y.2)⟩
end MoulinUnaided.Joined.QuantumWire.ReadsOn
