import ExactSeeds.Proof.RunsBase
/-! # One reply to all honest online parties -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes
open LowerBounds.Exact (law fixedHash)

namespace Scene
variable (E : Scene) (r : RunReq E.Γ.N)
/-- The digest of a message. -/
def mu (msg : Bytes) : Bytes := take 64 (E.H (take 64 (E.H (PK.of E.a (image E.a.2 E.s)).encode) ++ msg))
/-- `c~` and `c` from the digest and the high bits. -/
def chalOf (mu : Bytes) (w1 : Tops) : Bytes × Chal :=
  (take 48 (E.H (mu ++ w1Encode w1)), sampleInBall (E.H (take 48 (E.H (mu ++ w1Encode w1)))))
/-- The challenges of a view. -/
def chal : List Reply → ℕ → Bytes × Chal
  | .tops w1 :: _ => fun a => if a < r.attempts.length then E.chalOf (E.mu r.msg) (w1 a) else ([], 0)
  | _ => fun _ => ([], 0)
/-- `c t₀` for the challenges of a view. -/
def eps (v : List Reply) (a : ℕ) : Vec 6 ℤ := scale (E.chal r v a).2 (low E.pk.2)
/-- The step at a view. -/
def stepAt (v : List Reply) : Step := step E.Γ r (E.eps r v) v
def name (a : ℕ) : Name := r.attempts.getD a default
variable (h : Held E.ρ)
/-- The values of Low, Band and Release, and the signature. -/
def lowAt (v : List Reply) (a g : ℕ) : Vec 6 Fq := fun k =>
  ((both (E.a.2.app (modq (h.nonce (E.name r a))) k) : Fq) - (topsIn v a k).val) * (16 : Fq)⁻¹ +
    (scale (E.chal r v a).2 E.s.2 k : ℤ) + (h.gate (r.gates.getD g default) k : ℤ)
def bandAt (g : ℕ) (D : Finset (Fin (6 * 256))) : Vec 6 Fq := fun k =>
  if k ∈ D then (h.gate (r.gates.getD g default) k : ℤ) else 0
def zAt (v : List Reply) (a : ℕ) : Vec 5 Fq := modq (h.nonce (E.name r a)) + scale (E.chal r v a).2 (modq E.s.1)
def sigAt (v : List Reply) (a : ℕ) : Sig :=
  assemble E.pk.1.2 E.pk.2 (topsIn v a) (E.chal r v a).1 (E.chal r v a).2 (E.zAt r h v a)
/-- The answer to the last reply that leads to the view `v`, where the step is `s`. -/
def answerOf (v : List Reply) : Step → Answer E.ρ
  | .low a g => .value (.residues (E.lowAt r h v a g))
  | .band _ g D => .value (.residues (E.bandAt r h g D))
  | .release a => .response (E.zAt r h v a)
  | _ => .done
/-- What is then shown. -/
def seenOf (v : List Reply) : Step → List (RunReq E.Γ.N × List Reply × ℕ × Val)
  | .low a g => [(r, v, a, .residues (E.lowAt r h v a g))]
  | .band a g D => [(r, v, a, .residues (E.bandAt r h g D))]
  | _ => []
/-- The pair that is then given. -/
def givenOf (v : List Reply) : Step → List (Bytes × Sig)
  | .release a => [(r.msg, E.sigAt r h v a)]
  | _ => []
end Scene
/-- The run goes on after this step. -/
def liveOf : Step → Bool | .release _ => false | .stop => false | _ => true

variable {E : Scene} {r : RunReq E.Γ.N} {n : ℕ} {v : List Reply} {st : E.St}
theorem challenges_fixed {Q : Type} {R : Q → Type} (r : RunReq E.Γ.N) (v : List Reply) :
    challenges E.Γ (fun x => (pure (E.H x) : Prog Q R Out)) E.pk r v = pure (E.chal r v) := by
  unfold challenges Scene.chal
  split
  · simp only [digest, challengeOf, pure_bind, each_pure, map_pure]
    congr 1
  · split
    · simp_all
    · rfl
theorem chal_append (hv : v ≠ []) (u : List Reply) : E.chal r (v ++ u) = E.chal r v := by
  obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil hv
  cases x <;> rfl
theorem topsIn_append (hv : v ≠ []) (u : List Reply) : topsIn (v ++ u) = topsIn v := by
  obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil hv
  cases x <;> rfl
theorem step_before (x : Reply) : step E.Γ r (E.eps r (v ++ [x])) v = E.stepAt r v := by
  rcases eq_or_ne v [] with rfl | hv
  · simp only [Scene.stepAt, step]
  · unfold Scene.stepAt Scene.eps; rw [chal_append hv]
theorem step_one (x : Reply) : E.stepAt r [x] = .shift false ∨ E.stepAt r [x] = .stop := by
  cases x <;> simp [Scene.stepAt, step]

/-- The check at the view `v` lets the reply `x` through. -/
def Allowed (r : RunReq E.Γ.N) (v : List Reply) (x : Reply) (st : E.St) : Prop := ∀ k a g, E.stepAt r v = .verdict k a g →
  x = .pass → MayPass E.Γ E.C st r v k a (tops (E.a.2.app (modq (st.values.nonce (E.name r a)))))
/-- The memory of a party after it has taken the view `v`. -/
def took (r : RunReq E.Γ.N) (n : ℕ) (v : List Reply) (p : Local E.Γ.N) : Local E.Γ.N :=
  p.act E.Γ n ⟨r, true, v, true⟩ (E.stepAt r v)

theorem reply_eq {j : Fin E.Γ.N} {x : Reply} (hr : (st.party j).runs[n]? = some ⟨r, true, v, true⟩) (hj : j ∉ E.C)
    (ok : Allowed r v x st) : ∃ o more,
    E.host (.inr (.reply j n x)) st = pure (o, { st with
      party := update st.party j (took r n (v ++ [x]) (st.party j)), seen := more ++ st.seen
      given := E.givenOf r st.values (v ++ [x]) (E.stepAt r (v ++ [x])) ++ st.given }) ∧
    ((∀ k, Shows E.Γ E.C { st with party := update st.party j (took r n (v ++ [x]) (st.party j)) } r (v ++ [x]) k) →
      o = E.answerOf r st.values (v ++ [x]) (E.stepAt r (v ++ [x])) ∧
      more = E.seenOf r st.values (v ++ [x]) (E.stepAt r (v ++ [x]))) := by
  have ok' : match step E.Γ r (E.eps r (v ++ [x])) v with
      | .verdict k a _ => x = .pass → MayPass E.Γ E.C st r v k a (E.vals.top (r.attempts.getD a default) st.values)
      | _ => True := by
    rw [step_before]
    split
    · exact ok _ _ _ ‹_›
    · trivial
  have top : ∀ a g, E.stepAt r (v ++ [x]) = .low a g ∨ E.stepAt r (v ++ [x]) = .release a → topsIn v = topsIn (v ++ [x]) := by
    intro a g e
    rcases eq_or_ne v [] with rfl | hv
    · rcases step_one (r := r) x with e' | e' <;> simp [e'] at e
    · exact (topsIn_append hv _).symm
  simp only [Scene.host, Protocol.host, hr, if_neg hj]
  rw [show challenges E.Γ (fixedHash E.H) E.pk r (v ++ [x]) = pure (E.chal r (v ++ [x])) from challenges_fixed r _, pure_bind]
  erw [if_pos ok']
  unfold took
  rw [show step E.Γ r (fun a => scale (E.chal r (v ++ [x]) a).2 (low (image E.a.2 E.s))) (v ++ [x]) =
    E.stepAt r (v ++ [x]) from rfl]
  generalize E.stepAt r (v ++ [x]) = s at top ⊢
  cases s with
  | low a g =>
    rw [top a g (.inl rfl)]
    exact ⟨_, _, rfl, fun sh => ⟨by simp only [sh, if_true]; rfl, by rw [if_pos sh]; rfl⟩⟩
  | release a => rw [top a 0 (.inr rfl)]; exact ⟨_, [], rfl, fun _ => ⟨rfl, rfl⟩⟩
  | band a g D => exact ⟨_, [_], rfl, fun _ => ⟨rfl, rfl⟩⟩
  | _ => exact ⟨_, [], rfl, fun _ => ⟨rfl, rfl⟩⟩
end ExactSeeds.Proof.Runs
