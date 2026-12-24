import SeedEngine.Setup.Proof.Calls
import SeedEngine.Setup.Statement.Stored
/-! The calls that set-ups make at the level of pair keys. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting
open Common.Prog (Calls)
open GyreHelped.Links (eachOf)
namespace Counting
variable {P G : Setting} (T : Stack P G) {B α : Type} {RB : B → Type}

/-- The code between the levels hands each call on once, beside looks at results. -/
theorem calls_floor {L : Type} [Nonempty L] (link : P.Id → P.Head → G.H → L) (o : (B ⊕ P.Look) ⊕ G.Call L → Bool)
    (o' : (B ⊕ P.Look) ⊕ G.Call P.Id → Bool) (res : ∀ m, o (.inl (.inr (.result m))) = false)
    (low : ∀ c, o (.inl c) → o' (.inl c)) (step : ∀ c c', o (.inr (.inl c)) → o' (.inr (.inl c')))
    (look : ∀ c, o (.inr (.inr c)) → o' (.inr (.inr c))) (c t) :
    (floor T (R := Two (Two RB Look.Ans) Call.Ans) (fun c => .ask (.inl c) .ret) (fun c => .ask (.inr c) .ret)
      (fun m h l => pure (link m h l)) c t).Calls o (1 * (o' c).toNat) := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ 1 * b.toNat := by cases a <;> cases b <;> simp_all
  have all {β : Type} {f : G.H → Prog ((B ⊕ P.Look) ⊕ G.Call L) (Two (Two RB Look.Ans) Call.Ans) β} (e : ∀ i, (f i).Calls o 0) :
      (eachOf f).Calls o 0 := (calls_eachOf e).mono (by simp)
  rcases c with (c | m | ⟨m, l, y⟩) | (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, runs⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
  · exact calls_ask _ (le (low _))
  · exact calls_ask _ (le (low _))
  · simp only [floor]; split_ifs; exacts [trivial, calls_ask _ (le (low _))]
  · exact calls_ask _ (le (step _ _))
  · exact calls_ask _ (le (step _ _))
  · simp only [floor]
    split
    · trivial
    refine Calls.bind_le (a := 0) (all fun l => .ite (calls_ask (k := id) _ (by simp [res])) trivial)
      (fun kept => Calls.ite ?_ trivial) (Nat.zero_add _).le
    exact Calls.bind_le (a := 0) (all fun l => by cases kept l <;> trivial) (fun _ => calls_ask _ (le (step _ _))) (Nat.zero_add _).le
  · exact calls_ask _ (le (step _ _))
  · exact calls_ask _ (le (step _ _))
  · exact calls_ask _ (le (look _))

/-- Each call of `F` costs one read at most. -/
theorem calls_reads (o : B ⊕ P.Look → Bool) {k m : ℕ} (hk : ∀ n l y, (o (.inr (.read n l y))).toNat ≤ k) (c s)
    (h : (honest c s).Calls (fun _ => true) m) : (onReads (RB := RB) T (.inr c) s).Calls o (k * m) := by
  refine Calls.via (fun y => ?_) h
  obtain ⟨_ | x, z⟩ := y
  exacts [trivial, calls_ask _ (by simpa using hk ..)]
end Counting
open Counting

theorem storedCalls : StoredCalls := fun P G T B α RB A o n t q σ hσ hn ht hq => by
  let c := σ + Fintype.card G.H * σ + Fintype.card G.H
  have cost (d : G.Call (Option (P.Id × G.H))) (s) : (honest d s).Calls (fun _ => true) (c * d.isStep.toNat + d.isRead.toNat) := by
    rcases d with d | d
    · exact (calls_steps _ hσ d s).mono (by simp [Call.isStep, c])
    · exact ((calls_looks _ d s).mono (by simp)).map
  constructor
  · refine Calls.map (Nat.one_mul n ▸ Calls.serve (o := fun | .inl (.inl c) => o c | _ => false) (fun d s => ?_) ?_ _)
    · rcases d with d | d
      · exact calls_ask _ (by rcases d with d | d <;> simp)
      · exact (calls_reads T _ (k := 0) (fun _ _ _ => le_rfl) d s (cost d s)).mono (by simp)
    · exact Nat.one_mul n ▸ Calls.serve (calls_floor T (fun m _ l => some (m, l)) _ _ (fun _ => rfl)
        (fun d => by rcases d with d | d <;> exact id) (fun _ _ => id) fun _ => id) hn _
  · have a := Calls.serve (calls_floor (RB := RB) T (fun m _ l => some (m, l)) (Sum.elim (fun _ => false) Call.isStep) _ (fun _ => rfl)
      (fun _ => id) (fun _ _ => id) fun _ => id) ht fun _ => none
    have b := Calls.serve (calls_floor (RB := RB) T (fun m _ l => some (m, l))
      (fun | .inl (.inr (.read ..)) | .inr (.inr (.read ..)) => true | _ => false) _ (fun _ => rfl)
      (fun d => by rcases d with d | _ | _ <;> exact id) (fun _ _ => id) fun d => by cases d <;> exact id) hq fun _ => none
    have e := Calls.serve_sum (o' := fun | .inr (.read ..) => true | _ => false) (univ : Finset Bool)
      (fun i => if i then Sum.elim (fun _ => false) Call.isStep
        else fun | .inl (.inr (.read ..)) | .inr (.inr (.read ..)) => true | _ => false)
      (fun i => if i then c else 1) (h := onReads (RB := RB) T) (fun d s => ?_) (m := fun i => if i then 1 * t else 1 * q)
      (fun i _ => by cases i; exacts [b, a]) fun _ => .unused
    · exact (e.mono (by simp [mul_comm, c])).map
    · rcases d with d | d
      · exact calls_ask _ (by rcases d with d | _ | _ <;> simp)
      · refine (calls_reads T _ (k := 1) (fun _ _ _ => le_rfl) d s (cost d s)).mono ?_
        rcases d with d | _ | _ <;> simp [Call.isStep, Call.isRead]

end SeedEngine.Setup.Proof
