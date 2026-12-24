import Sylvanite.Solution.Qrom
import Sylvanite.Solution.Live
import Sylvanite.Witness.Quantum.Sanity
import Sylvanite.Proof.Math.Quantum.ChainOnline
/-! Adversaries with a superposition query on strings that meet premises of the quantum claims. One makes a key, the query, a
call of BlindEvaluate and a measurement: it meets those on forgery, POPRF and failing calls. The other asks to load a key, makes
the query, asks to start and finish a session and measures: it meets the counts of PRIV, SIM, KEY and VER. Its key is fixed
before any query and does not validate. The adversary for passwords
is `QPrfW.thief` in Prf.lean. -/
open ENNReal Sylvanite Sylvanite.Final Sylvanite.Final.Model Sylvanite.Quantum Sylvanite.Claim
namespace Sylvanite.Witness.QPremises
variable (ψ : Ket ((upTo 64 × Unit) × Block)) (I : Instr (stdReg 64 Unit ψ).W)
noncomputable abbrev M := stdReg 64 Unit ψ
noncomputable def A {α} (f : Fin I.n → α) : (Qrom (M ψ)).Adv Srv (Srv.Ans (Option Bool)) α :=
  .query (.inr (.key none)) fun _ => .query (.inl (.inl (.query (xorQuery 64 Unit ψ)))) fun _ =>
  .query (.inr (.eval 0 [] [])) fun _ => .query (.inl (.inl (.act I))) fun i => .pure (f i)
def n : Count := ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
theorem cost {α} (f : Fin I.n → α) (w : _ → ℕ) (m : ℕ)
    (h : w (.inr (.key none)) + (w (.inl (.inl (.query (xorQuery 64 Unit ψ)))) + (w (.inr (.eval 0 [] [])) + (w (.inl (.inl (.act I))) + 0))) = m) :
    (A ψ I f).Cost w m := h ▸ .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .pure _ _
theorem within {α} (f : Fin I.n → α) : AtServers (A ψ I f) n := by
  constructor <;> exact cost ψ I f _ _ rfl
theorem aims {α} (f : Fin I.n → α) : Aims (A ψ I f) 1 := cost ψ I f _ _ rfl

theorem client_picks (s : SuiteId) : Nonempty s.row.cl.Picks := ⟨(Nizk.Pick.choice _, Nizk.Pick.choice _)⟩
theorem picks (s : SuiteId) : Nonempty (∀ u, Nizk.Pick (Suite.QPrf.Tri s.row.Z u)) := ⟨fun _ => Nizk.Pick.choice _⟩
theorem emb {X : Type} (D : Finset X) : Nonempty (D ↪ ℕ) := ⟨(Fintype.equivFin D).toEmbedding.trans Fin.valEmbedding⟩

/-- Forgery at this adversary, by both bounds. -/
noncomputable def forgery (s : SuiteId) (f) (pk π) :=
  (qomu (K₁ := ℕ) (K₂ := ℕ) s false Hashing.oracle (M ψ) pk π (emb _).some (emb _).some).1 (A ψ I f) n (2 ^ 44)
    (within ψ I f) (by decide) rfl rfl rfl (by norm_num [n])
noncomputable def forgeryAll (s : SuiteId) (f) (pk π) :=
  (qomu (K₁ := ℕ) (K₂ := ℕ) s false Hashing.oracle (M ψ) pk π (emb _).some (emb _).some).2 (A ψ I f) n 0 (2 ^ 44)
    (within ψ I f) rfl (by norm_num [n, Count.work])
/-- POPRF at this adversary. -/
noncomputable def poprf (s : SuiteId) (f) (pk π pick) :=
  (((qprf (K₁ := ℕ) (K₂ := ℕ) (K₃ := ℕ) s).choose_spec false Hashing.oracle (M ψ) pk π).1 pick
    (fun _ => (emb _).some) (fun _ => (emb _).some) (fun _ => (emb _).some)).1.2 (A ψ I f) n 1 0 1 2 (2 ^ 44)
    (within ψ I f) (aims ψ I f) rfl (by decide) (by decide) (by norm_num [n, Count.work])
/-- Failures at this adversary, with the servers and with the simulator of `qprf`. -/
noncomputable def failures (s : SuiteId) :=
  (((live s).2.2.2.2.2 (M ψ)).1 false Hashing.oracle).2.2.real (A ψ I fun _ => ()) n (2 ^ 44) (within ψ I _)
    (by norm_num [n, Count.work])
noncomputable def refusals (s : SuiteId) (pk π pick) :=
  (((live s).2.2.2.2.2 (M ψ)).2.2.choose_spec pk pick π (fun _ => (emb _).some) (fun _ => (emb _).some) fun _ => (emb _).some).1
    (A ψ I fun _ => ()) n 1 0 1 2 (2 ^ 44) (within ψ I _) (aims ψ I _) rfl (by decide) (by decide)
    (show n.work + 2 ^ 11 * n.session ≤ _ by norm_num [n, Count.work])

/-! ### Clients -/

variable {J α : Type} {RG : Cli J → Type} (l : Load) (x : J) (r : Bytes) (f : Fin I.n → α)
noncomputable def B : (Qrom (M ψ)).Adv (Cli J) RG α :=
  .query (.inr (.load l)) fun _ => .query (.inl (.inl (.query (xorQuery 64 Unit ψ)))) fun _ =>
  .query (.inr (.start 0 [] x)) fun _ => .query (.inr (.finish 0 r)) fun _ => .query (.inl (.inl (.act I))) fun i => .pure (f i)
def m : Count := ⟨1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1⟩
theorem clients : AtClients (B (RG := RG) ψ I l x r f) m := by
  have c : ∀ w k, w (.inr (.load l)) + (w (.inl (.inl (.query (xorQuery 64 Unit ψ)))) + (w (.inr (.start 0 [] x)) +
      (w (.inr (.finish 0 r)) + (w (.inl (.inl (.act I))) + 0)))) = k → (B (RG := RG) ψ I l x r f).Cost w k := fun w k e =>
    e ▸ .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .pure _ _
  constructor <;> exact c _ _ rfl

/-- PRIV, SIM, KEY and, in the verifiable suites, VER at this adversary. -/
noncomputable def privacy (s : SuiteId) (x x' x'' f f' f'' lim) :=
  let c := qpriv s false Hashing.oracle (M ψ)
  have w : m.work + 2 ^ 14 * m.finish + 1 ≤ 2 ^ 41 := by norm_num [m, Count.work]
  And.intro (c.2.2.1 _ m (2 ^ 41) (clients ψ I l x r f) (by omega)) <|
  And.intro (c.2.2.2.1 lim _ m (2 ^ 41) (clients ψ I l x' r f) (by omega)) <|
  And.intro (c.2.2.2.2.1 _ m (2 ^ 41) (clients ψ I l x'' r f') (by omega))
    fun v => (c.2.2.2.2.2.1 v).1.verif 1 _ m (2 ^ 41) (clients ψ I l x' r f'') w
end Sylvanite.Witness.QPremises
