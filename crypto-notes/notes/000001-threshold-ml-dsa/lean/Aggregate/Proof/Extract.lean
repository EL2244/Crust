import Aggregate.Proof.Games
/-! A classical adversary with the honest parties is one prover against the proof system. Counts of calls. -/
noncomputable section
namespace Aggregate
open Classical Common Function Form
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

/-- The honest parties, for a prover that passes calls of the hash on. -/
def relay (keys : Fin U → Γ.PK × Γ.SK) : (c : F.Call U ⊕ F.proof.In) → F.View U →
    Prog F.proof.In (fun _ => F.proof.Out) (Two Call.Answer (fun _ => F.proof.Out) c × F.View U)
  | .inl c, v => host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m))
      (fun _ => sample (unif F.Salt)) c v
  | .inr c, v => (·, v) <$> call c
/-- The prover that makes all keys and plays the honest parties. -/
def prover (A : F.Adversary U) (table : (Fin U → Γ.PK) → PMF D.Table) :
    Prog F.proof.In (fun _ => F.proof.Out) (F.Stmt × F.proof.Pf) := do
  let keys ← inside (each U fun _ => Γ.keygen)
  let T ← sample (table (pub keys))
  let s₀ ← sample (unif F.Salt)
  let r ← (A (pub keys) T s₀).serve (relay keys) ⟨[], [], []⟩
  pure (F.stmt T s₀ r.1.1, r.1.2)

theorem host_calls {Q : Type} {R : Q → Type} {o : F.Call U → Bool} {o' : Q → Bool} {sk}
    {sign : Fin U → Bytes → Prog Q R (Option Γ.Sig)} {salt : F.List' → Prog Q R F.Salt}
    (h1 : ∀ u m, (sign u m).Calls o' (o (.sign u m)).toNat) (h2 : ∀ l, (salt l).Calls o' (o (.register l)).toNat)
    (c : F.Call U) (v : F.View U) : (host sk sign salt c v).Calls o' (o c).toNat := by
  cases c with
  | sign u m => exact calls_bind (b := 0) (h1 u m) fun _ => trivial
  | corrupt u => trivial
  | register l =>
    simp only [host]
    split
    · trivial
    · exact calls_bind (b := 0) (h2 l) fun _ => trivial

theorem prover_calls {A : F.Adversary U} {n : ℕ} (h : Hashes A n) (table) : (prover A table).Calls (fun _ => true) n := by
  unfold prover
  simp only [bind_eq, sample_bind]
  refine calls_mono (calls_bind (b := n + 0) (calls_inside _ _) fun keys T s => calls_bind (b := 0)
    (calls_serve (o := Sum.isRight) (fun x v => ?_) (h _ T s) _) fun _ => trivial) (by omega)
  cases x with
  | inl c =>
    refine host_calls (o := fun _ => false) (fun _ _ => calls_inside _ _) (fun _ => ?_) c v
    exact fun _ => trivial
  | inr c => exact ⟨le_rfl, fun _ => trivial⟩

/-- A program that calls the hash alone leaves the state of a host behind it as it is. -/
theorem oracle_behind {St Q σ β : Type} {R : Q → Type} (S : ProofSystem St) (h : (x : Q) → σ → Closed (R x × σ))
    (q : Prog S.In (fun _ => S.Out) β) (log) (v : σ) (f : (β × (S.In → Option S.Out)) × σ → ℝ≥0∞) :
    wp ((q.serve S.oracle log).serve h v) f = wp (q.serve S.oracle log) fun r => f (r, v) := by
  induction q generalizing log with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih =>
    simp only [serve_ask, serve_bind, wp_bind, ProofSystem.oracle, keeps]
    cases log x <;> simp [ih]

/-- The prover for given keys, table and salt. -/
def proverAt (A : F.Adversary U) (keys : Fin U → Γ.PK × Γ.SK) (T : D.Table) (s₀ : F.Salt) :
    Prog F.proof.In (fun _ => F.proof.Out) (F.Stmt × F.proof.Pf) :=
  ((A (pub keys) T s₀).serve (relay keys) ⟨[], [], []⟩).bind fun r => .ret (F.stmt T s₀ r.1.1, r.1.2)

theorem run_le (A : F.Adversary U) (keys T s) (bad : F.Stmt → F.proof.Wit → Prop) :
    (wp (play A.machine keys T s : Closed _) fun r => ind (r.accepted ∧ bad (F.stmt T s r.sub) r.wit)) ≤
      wp ((proverAt A keys T s).serve (F.proof.oracle : _ → _ → Closed _) fun _ => none) fun a =>
        wp ((F.proof.verify a.1.1 a.1.2).serve (F.proof.oracle : _ → _ → Closed _) a.2) fun b =>
          ind (b.1 ∧ bad a.1.1 (F.proof.extract b.2 a.1.1 a.1.2)) := by
  simp only [proverAt, serve_bind, wp_bind, serve_ret, wp_ret]
  simp only [play, Adversary.machine, bind_eq, pure_eq, wp_bind, wp_ret, serve_bind, serve_ret, oracle_behind]
  rw [serve_serve, serve_serve, wp_bind, wp_bind]
  refine serve_le (Rel := fun (a : (F.proof.In → Option F.proof.Out) × F.View U)
      (b : F.View U × (F.proof.In → Option F.proof.Out)) => a.1 = b.2 ∧ a.2 = b.1)
    (Bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ (fun _ _ h => h.elim) ?_ _ _ ⟨rfl, rfl⟩
  · rintro x ⟨log, v⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ g g' - hg
    rcases x with c | c
    · cases c with
      | sign i m =>
        simp only [behind, keeps, relay, host, bind_eq, pure_eq, map_eq, serve_bind, serve_call, serve_ret,
          serve_inside, inside_closed, wp_bind, wp_ret]
        exact wp_mono _ fun a => hg _ _ _ ⟨rfl, rfl⟩
      | corrupt i => exact hg _ _ _ ⟨rfl, rfl⟩
      | register l =>
        simp only [behind, keeps, relay, map_eq, serve_bind, serve_call, serve_ret, host]
        split
        · exact hg _ _ _ ⟨rfl, rfl⟩
        · simp only [bind_eq, pure_eq, sample_bind, serve_draw, serve_ret, draw_bind, ret_bind, wp_draw, wp_ret]
          exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (hg _ _ _ ⟨rfl, rfl⟩) _
    · simp only [behind, keeps, relay, map_eq, serve_bind, serve_call, serve_ret, ProofSystem.oracle]
      cases log c with
      | some y => exact hg _ _ _ ⟨rfl, rfl⟩
      | none =>
        simp only [sample_bind, serve_draw, serve_ret, draw_bind, ret_bind, wp_draw, wp_ret]
        exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (hg _ _ _ ⟨rfl, rfl⟩) _
  · rintro a ⟨log, v⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
    exact wp_mono _ fun r => ind_mono fun h => ⟨h.1.1, h.2⟩

theorem failure_le (A : F.Adversary U) (table) (bad) :
    Form.failure A.machine table bad ≤ F.proof.cheats bad (prover A table) := by
  rw [failure_eq, ProofSystem.cheats, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [onTables, prover, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_bind, serve_ret,
    serve_inside, inside_closed, serve_draw]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  simpa only [proverAt, serve_bind, wp_bind, serve_ret, wp_ret, inside_closed] using run_le A keys T s bad

theorem play_calls {Q : Type} {R : Q → Type} {o : F.Call U → Bool} {o' : Q → Bool} {M : F.Machine U} {n : ℕ}
    (h : ∀ pk T s, (M pk T s).Calls o n) {keys T s}
    {sign : Fin U → Bytes → Prog Q R (Option Γ.Sig)} {salt : F.List' → Prog Q R F.Salt}
    (h1 : ∀ u m, (sign u m).Calls o' (o (.sign u m)).toNat) (h2 : ∀ l, (salt l).Calls o' (o (.register l)).toNat) :
    (play M keys T s sign salt).Calls o' n :=
  calls_bind (b := 0) (calls_serve (host_calls h1 h2) (h _ _ _) _) fun _ => trivial
end Aggregate
