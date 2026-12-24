import Block.Proof.Quantum.Lift
import MoulinUnaided.Proof.Quantum.Solvers
import MoulinTracked.Signer.Main
/-! # The solvers around the circuit -/
noncomputable section
namespace Block.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum _root_.Quantum.Lifting
open IdealSigner (Oracle Instance Output Table)
open MoulinUnaided (law_mono)
open MoulinUnaided.Quantum (carry carry_pointwise carry_run live_passed)
open MoulinTracked.Signer (Kit)
variable [kit : Kit]

variable {β : Type} {last : Output → Instance → MoulinTracked.Signer.State × Table → IdealSigner.Code β}
theorem solves (l : ∀ C, MoulinTracked.Signer.Light C last) : Solves last := fun Q C 𝒜 q d h M u => by
  have r := (l Q.signer).2.2.2.2.2.2 _ q d (h + 462 * M) _ (circuit_sends C u)
  have a := (r.1 (circuit_caps C u)).1
  have e : calls h M = 64 * (48 * M + 2) + 1 * (h + 462 * M) := by unfold calls; omega
  refine ⟨(l Q.signer).2.1, fun i => (a i).1, ⟨⟨u.1.1, fun i => (a i).2.1.2 ()⟩, fun i => e ▸ (a i).2.2.2⟩, fun i => (a i).2.2.1, fun enc c v => ?_⟩
  obtain ⟨G, _, _, enc', side, -, z⟩ := r.2 enc (fun y hy => by cases y <;> first | exact c (.oracle _) rfl | cases hy)
    (((lifted Q C).2.2 𝒜 q d h M u).2.2.2 enc v)
  rw [one_mul q, one_mul d, ← e] at z
  exact ⟨G, _, _, enc', side, z⟩

variable {pre S N} {F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig)}
theorem carries {w} (l : ∀ C, MoulinTracked.Signer.Light C last) (hF : ∀ D k, F D k = D k >>= fun b => F (fun _ => pure b) k)
    (hw : ∀ b k, (F (fun _ => pure b) k).Calls (fun _ => true) w) : Carries last pre S N F w := fun Q C 𝒜 q d h M u => by
  obtain ⟨-, a, ⟨m, live⟩, -⟩ := solves l Q C 𝒜 q d h M u
  refine ⟨fun k => ?_, ⟨m.1, fun k => caps_after_none fun y => caps_serve _ (m.2 y.1)
    (fun f s v => plain_served carry_pointwise v s) _⟩, fun k => ?_⟩
  · have b : Alike ((carry pre S N F).run (solver Q C 𝒜 last h M).shadow k) (((solver Q C 𝒜 last h M).inside (carry pre S N F)).shadow k) := by
      refine (congrArg (Alike _) (shadow_after _ _ _)).mpr ?_
      exact Alike.bind_right _ fun y => shadow_serve _ (m.2 y.1) (fun f v => stays_plain carry_pointwise v) _ _
    refine Prog.Same.trans ?_ (.of_alike (Alike.fmap (Alike.serve_left b _ _) _))
    refine Prog.Same.trans ?_ (.of_eq (carry_run hF _ k).symm)
    refine Prog.Same.right _ fun rows => Prog.Same.via ?_ _
    exact (Prog.Same.of_eq (hF _ _)).trans ((Prog.Same.left (a _) _).trans (.of_eq (hF (fun i => aside Oracle.law
      ((solver Q C 𝒜 last h M).shadow i)) _).symm))
  · rw [add_assoc]
    refine live_after (Law.spends_map.2 ((Law.calls_iff.1 (MoulinUnaided.Quantum.calls_up ?_)).imp fun _ _ _ => (live_passed (by rintro (_ | _) <;> rfl)
      carry_pointwise (fun b k => ?_) (m.2 _) (live _)).mono (Nat.le_add_left ..)))
    · refine (Prog.Calls.each (a := 1) fun _ => ?_).mono (by omega)
      refine fun m => ⟨Nat.zero_le _, ?_⟩
      rintro (_ | s)
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · refine law_mono (Prog.Calls.via (k := 1) (fun y => ?_) (hw b k)).law (by omega)
      exact ⟨le_rfl, fun _ => trivial⟩
omit kit in
theorem solvers : Programs := by
  intro _
  have c := fun C => MoulinTracked.Signer.Main.cheap C
  exact
  ⟨⟨solves fun C => (c C).1, solves fun C => (c C).2.1, solves fun C => (c C).2.2.1, solves fun C => (c C).2.2.2⟩, fun pre S N L =>
    ⟨carries (fun C => (c C).1) (fun D k => (bind_pure _).symm) fun _ _ => trivial,
      carries (fun C => (c C).2.1) (fun _ _ => rfl) fun b k => Prog.Calls.sample_bind fun m => Prog.Calls.bind_le
        (Prog.Calls.sign (k := 1) (fun _ => Prog.Calls.call_one _) 55 L k.1 b m) (fun _ => Prog.Calls.pure _ 0) (by omega)⟩⟩
end Block.Quantum
