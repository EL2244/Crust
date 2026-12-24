import Common.Laws
import NunatakCores.Wire.All.Statement
/-! # What the game on messages with all entries shows and takes, and what wins it -/
noncomputable section
namespace NunatakCores.Wire.Witness.Moves
open Classical Finset Function Common Common.KeyOnly NunatakCores.Wire.All
variable {p : Profile} {Γ : Parties} {R : Rings Γ} (e : Entries.Extra Γ) (C' : Finset Γ.Party) (Q : ℕ) (key : Key) (k : Γ.Party → R.Keys)

/-- **The last test** reads the messages signed under the named key alone, and of these the forged one alone. -/
theorem last_test (K : ℕ) : ∃ last : (Fin K → Key × (Γ.Party → R.Keys)) → Fin K × Bytes × Sig → (Fin K → Held p R) → P Prop,
    (∀ A : AnyPlayer p R K, gameMany e C' Q A = do
      let d ← sample (each K fun _ => dealt R)
      let r ← A.serve (σ := Fin K → Held p R) (fun
        | .inl x, st => (·, st) <$> call x
        | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> All.step e C' Q (d x.1).1 (d x.1).2 x.2 (st x.1)) fun _ => start
      last d r.1 r.2) ∧
    ∀ d y st, y.2.1 ∉ (st y.1).1.1.2.1.signed → last d y st = accepts call 55 (d y.1).1.pub.pk y.2.1 y.2.2 := by
  refine ⟨fun d y st => do pure ((← accepts call 55 (d y.1).1.pub.pk y.2.1 y.2.2) ∧ y.2.1 ∉ (st y.1).1.1.2.1.signed), fun _ => ?_, fun _ _ _ h => by simp [h]⟩
  unfold gameMany
  congr! 10
/-- Each step shows the book after it. The adversary names the tag keys of corrupt holders with its first call for the key, and these keys are used. -/
theorem shows (x) (s : Held p R) (h N j) : Leaves (fun o => o.1.2 = o.2.1.1.2.1) (All.step e C' Q key k x s) ∧
    (s.1.1.2.1.key = none → after s.1.1.2.1 s.2 (.old .key h, N) = N.bad) ∧ (j ∈ Γ.C → keys s.2 k j = s.2 j) := by
  refine ⟨?_, fun h => if_pos h, fun h => if_pos h⟩
  unfold All.step
  induction All.move e C' Q key (keys s.2 k) x s.1 with
  | ret _ => rfl
  | draw _ _ ih | ask _ _ ih => exact ih
/-- What a party posts on the links shows in the reply, at the first message of an attempt and at its release. -/
theorem sends (n i j msg ψ h N M B s W v) :
    (∃ (μ : _ → _) (f : _ → _ → _), All.move e C' Q key k (.old (.act n (.top i j msg)) h, N) ((M, B, s), W) =
      (Entries.move e Q key (.old (.act n (.top i j msg)) h) (M, B, s) >>= fun o => f o <$> sample (μ o)) ∧
      ∀ o (m : Option (Message p R) × Links p R), (f o m).1.2 = m.1 ∧ (f o m).2.2 = m.2) ∧
    (waits B (n, i) j = some v → N.reply + W.kept (n, i) v j = R.tag (k j) (told B (n, i) v.top v.low ψ) → Passes p ψ →
      ∃ (μ : _) (f : _ → _), All.move e C' Q key k (.old (.act n (.finish i j ψ)) h, N) ((M, B, s), W) = f <$> sample μ ∧
        ∀ m : Option (Message p R) × Links p R, (f m).1.2 = m.1 ∧ (f m).2.2 = m.2) := by
  refine ⟨⟨_, _, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun a b c => ?_⟩
  simp only [All.move, a, if_pos b, if_pos c]
  exact ⟨_, _, rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- **A message is signed only when all honest signers have named it for one attempt.** Each request is kept, a party joins a request whose carried items are free,
and a batch that all honest signers have joined and none has passed can be spoiled. -/
theorem book (B : Book p Γ) (pk n) (r : Request p Γ) (i j msg) :
    Leaves (fun y => y.2.signed = B.signed ∨ ∀ l ∈ Γ.honest r.crew, y.2.tops (n, i) l = some msg) (B.act Q pk n r (.top i j msg)) ∧
    Book.step Q (.propose r) B = pure ((), { B with requests := B.requests ++ [r] }) ∧
    (j ∈ Γ.honest r.crew → B.status j n = .idle → (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') → (∀ y, r.Carries y → B.Free j r.crew y) →
      Leaves (·.1.isSome) (B.act Q pk n r (.join j))) ∧
    ((∀ j ∈ Γ.honest r.crew, B.status j n ≠ .idle) → (∀ j, B.status j n ≠ .passed) → Leaves (n ∈ ·.2.spoiled) (B.act Q pk n r .spoil)) := by
  refine ⟨?_, rfl, fun a b c d => ?_, fun a b => ?_⟩ <;> simp only [Book.act]
  · split
    · split_ifs with h
      · rintro (_ | o)
        · exact .inl rfl
        · exact .inr fun l hl => by simpa using h l hl
      · exact .inl rfl
    · exact .inl rfl
  · rw [if_pos ⟨a, b, c, d⟩]
    rfl
  · rw [if_pos ⟨a, b⟩]
    exact Set.mem_insert ..
end NunatakCores.Wire.Witness.Moves
