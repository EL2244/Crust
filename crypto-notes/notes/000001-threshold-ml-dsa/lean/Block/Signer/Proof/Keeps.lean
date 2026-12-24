import Block.Signer.Proof.Exit
/-! # What the simulator's answers keep, and how many calls they make -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
variable [S : Setting]
set_option linter.unusedSectionVars false
open Common.Hop (leaves_map leaves_bind calls_one calls_add calls_each)
open Shared.Gauss.Core (leaves_ite leaves_any' leaves_weaken)
attribute [local irreducible] ranked moved firstPassing
variable (i : Instance) (sd : LateSeed)

/-- A call other than a commitment keeps the log and the table, and sets the key once. -/
def Quiet (u u' : State × Table) : Prop := u'.1.log = u.1.log ∧ u'.2 = u.2 ∧ (u'.1.key = u.1.key ∨ u'.1.key = some (.of i.1 i.2, i.2))
theorem quiet (x : Call) (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u) : Leaves (Quiet i u ·.2) (simulate S.D S.R S.C i sd x u) := by
  obtain ⟨σ, T⟩ := u
  have same : Quiet i (σ, T) (σ, T) := ⟨rfl, rfl, .inl rfl⟩
  rcases x with (y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [simulate]
  · exact leaves_map _ fun _ => same
  · exact leaves_ite (fun _ => same) fun _ _ => same
  · exact fun _ => same
  · exact leaves_ite (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) fun _ => same
  · split
    · split_ifs; exacts [⟨rfl, rfl, .inl rfl⟩, fun _ => ⟨rfl, rfl, .inl rfl⟩]
    · exact same
  · split; exacts [fun _ => ⟨rfl, rfl, .inl rfl⟩, same]
  · split; exacts [fun _ => ⟨rfl, rfl, .inr rfl⟩, same]
  · exact leaves_ite (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) fun _ => same
  · split; exacts [leaves_ite (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) fun _ => same, same]
  · exact (hx _ _ _ _ _ rfl).elim
  · split; exacts [fun _ => ⟨rfl, rfl, .inl rfl⟩, same]
  · split; exacts [leaves_ite (fun _ _ => ⟨rfl, rfl, .inl rfl⟩) fun _ => same, same]
/-- The part of a commitment after μ. -/
def afterMu (no : Name) (j : Slot) (msg : Bytes) (rest : Fin 768 → Fp) (pub : Digits) (σ : State) (T : Table) (pk : PK)
    (t : Vec 6 Fq) (τ : Attempt) (mu : Bytes) : Code (Option (Vec 6 Fq) × State × Table) := do
  let o ← sample (unif (Fin 16 → Out))
  let c ← each 16 fun l => sampleInBall <$> T.read (take 48 (o l))
  let z ← sample (around no.2 τ)
  let w ← (firstPassing c).elim (sample (unif _)) fun l => pure (image pk.A z - scale (c l) t)
  let p := moved S.D S.R (σ.files no) pk.A (rounded w rest pub)
  let chosen := if Repeats S.D p then none else (firstPassing c).map fun l => ⟨ranked p l, take 48 (o l), c l⟩
  pure (some w, { σ.setAttempt no j { τ with y := (modq z.1, modq z.2), stage := .opened chosen } with
    log := (msg, mu) :: σ.log }, if Repeats S.D p then T else T.write (point p mu) o)
theorem commit_cases (no j m r p σ T) : simulate S.D S.R S.C i sd (.commit no j m r p) (σ, T) = pure (none, σ, T) ∨
    σ.log.length < S.C.attempts ∧ ∃ pk t τ, σ.key = some (pk, t) ∧
      simulate S.D S.R S.C i sd (.commit no j m r p) (σ, T) = digest T.read pk m >>= afterMu no j m r p σ T pk t τ := by
  simp only [simulate]
  split
  · split_ifs with h
    exacts [.inr ⟨h, _, _, _, ‹_›, rfl⟩, .inl rfl]
  · exact .inl rfl
theorem after_leaves (no j m r p σ T pk t τ mu) : Leaves (fun y => y.2.1.log = (m, mu) :: σ.log ∧ y.2.1.key = σ.key ∧
    (y.2.2 = T ∨ ∃ w o, y.2.2 = T.write (point w mu) o)) (afterMu no j m r p σ T pk t τ mu) :=
  leaves_any' _ fun _ => leaves_any' _ fun _ => leaves_any' _ fun _ => leaves_any' _ fun _ => ⟨rfl, rfl, by
    dsimp only; split_ifs; exacts [.inl rfl, .inr ⟨_, _, rfl⟩]⟩
/-- The simulator's invariant. -/
structure Sound (u : State × Table) : Prop where
  key : ∀ k ∈ u.1.key, k = (.of i.1 i.2, i.2)
  written : Written u.1.log u.2
  few : {x | u.2 x ≠ none}.encard ≤ (16 * u.1.log.length : ℕ)
  cap : u.1.log.length ≤ S.C.attempts
theorem sound (x : Call) (u) (h : Sound i u) : Leaves (Sound i ·.2) (simulate S.D S.R S.C i sd x u) := by
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · refine leaves_weaken (quiet i sd x hx u) fun y ⟨a, b, c⟩ => ⟨fun k hk => ?_, a ▸ b ▸ h.written, a ▸ b ▸ h.few, a ▸ h.cap⟩
    rcases c with c | c
    exacts [h.key k (c ▸ hk), (Option.some.inj (c.symm.trans hk)).symm]
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  obtain ⟨σ, T⟩ := u
  rcases commit_cases i sd no j m r p σ T with e | ⟨room, pk, t, τ, -, e⟩ <;> rw [e]
  · exact h
  refine leaves_bind (digest_length _ pk m) fun mu len => leaves_weaken (after_leaves no j m r p σ T pk t τ mu) fun y ⟨a, b, c⟩ =>
    ⟨fun k hk => h.key k (b ▸ hk), fun x hx => ?_, ?_, by rw [a]; exact room⟩
  · rw [a]
    rcases c with c | ⟨w, o, c⟩ <;> rw [c] at hx
    · obtain ⟨n, hn, e⟩ := h.written x hx; exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
    rcases write_ne hx with e | ⟨l, rfl⟩
    · obtain ⟨n, hn, e⟩ := h.written x e; exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
    · exact ⟨mu, List.mem_cons_self, len, _, rfl⟩
  · rcases c with c | ⟨w, o, c⟩ <;> rw [a, c]
    · exact h.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 (Nat.le_succ _))
    refine (Set.encard_le_encard (t := {x | T x ≠ none} ∪ Set.range (point w mu)) fun x hx =>
      write_ne hx).trans ((Set.encard_union_le ..).trans ?_)
    have : (Set.range (point w mu)).encard ≤ 16 := by
      rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
    refine (add_le_add h.few this).trans (le_of_eq ?_)
    rw [List.length_cons]; push_cast; ring
theorem sound_empty : Sound i (State.empty, fun _ => none) :=
  ⟨nofun, fun _ h => (h rfl).elim, by simp, Nat.zero_le _⟩

/-! ## Calls -/
theorem calls_simulate (c) (x : Call) (u) : Law.Calls c (simulate S.D S.R S.C i sd x u) 18 := by
  obtain ⟨σ, T⟩ := u
  rcases x with (y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | ⟨no, j, m, r, p⟩ | _ | _
  case commit =>
    rcases commit_cases i sd no j m r p σ T with e | ⟨-, pk, t, τ, -, e⟩ <;> rw [e]
    · trivial
    refine calls_add (n := 2) (m := 16) (Moulin.Proof.Chain.calls_digest (calls_read c T) ..) fun mu => ?_
    refine calls_add (n := 0) (m := 16) (fun _ _ => trivial) fun o => calls_add (n := 16 * 1) (m := 0)
      (calls_each fun _ => Shared.Gauss.Core.calls_map _ (calls_read c T _)) fun d _ _ => ?_
    cases firstPassing d; exacts [fun _ _ => trivial, trivial]
  all_goals simp only [simulate]
  · exact Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_read ..) (by omega))
  · split_ifs; exacts [trivial, Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega))]
  · exact Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega))
  · split_ifs; exacts [fun _ _ => trivial, trivial]
  · split
    · split_ifs; exacts [trivial, fun _ _ => trivial]
    · trivial
  · split; exacts [fun _ _ => trivial, trivial]
  · split; exacts [fun _ _ => trivial, trivial]
  · split_ifs; exacts [fun _ _ => trivial, trivial]
  · split
    · split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
  · split; exacts [fun _ _ => trivial, trivial]
  · split
    · split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
end BlockSigner
