import Nunatak.Engine.Keygen.Proof.Completes.Rounds
/-! # Rounds 0 to 2 of an honest run

The parties broadcast their keys and ciphertexts. If decapsulation gives the encapsulated secret on each link, the two
parties of a pair take one pair key, and all three take one name of the run. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}
namespace Setup
variable (w : Setup G κ Yb) {st : PState G κ} {i j : Party} {b : Role}

/-- The messages of round 0 from party `i`. -/
def first (i : Party) : Outbox G κ := fun j => if j = i then none else some (.hello (w.hello i))
/-- The messages of round 1 from party `i`. -/
def second (i : Party) : Outbox G κ := fun j => if j = i then none else some (.cts (w.cts i))

theorem ekFor_hello (h : j < i) : PState.ekFor (w.hello j) i j = some (w.ek j i) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
theorem cts_get (h : i < j) : (w.cts j)[(i : ℕ)]? = some (w.enc i j).1 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
theorem length_hello (j : Party) : (w.hello j).2.length = 2 - (j : ℕ) := by fin_cases j <;> rfl
theorem length_cts (j : Party) : (w.cts j).length = (j : ℕ) := by fin_cases j <;> rfl
theorem secret_comm (h : i ≠ j) : w.secret i j = w.secret j i := by
  rcases lt_or_gt_of_ne h with e | e <;> simp [secret, e, e.not_gt]

theorem round₀ (i : Party) : ∃ st, ev (w.ans i) (PState.init i w.roles (w.fresh i)).round₀ = some (w.first i, st) ∧
    st.me = i ∧ st.roles = w.roles ∧ st.stage = 1 ∧ st.heard₀ i = some (w.hello i) := by
  rw [PState.round₀, ev_bind, ev_mapM _ _ (w.ek i) _ fun _ _ => rfl]
  exact ⟨_, rfl, rfl, rfl, rfl, update_self ..⟩

theorem expect_all (hme : st.me = i) (inbox : Outbox G κ) (h : ∀ j, j ≠ i → (inbox j).isSome) :
    ev (w.ans i) (st.expect inbox st.others) = some () :=
  ev_need _ fun j hj => by simp [PState.others, hj, h j (hme ▸ hj)]

theorem round₁ (hme : st.me = i) (hr : st.roles = w.roles) (h₀ : st.heard₀ i = some (w.hello i)) :
    ∃ st', ev (w.ans i) (st.round₁ fun j => w.first j i) = some (w.second i, st') ∧ st'.me = i ∧ st'.roles = w.roles ∧
      st'.stage = 2 ∧ (st'.heard₀ = fun j => some (w.hello j)) ∧ st'.heard₁ i = some (w.cts i) := by
  rw [PState.round₁, ev_bind, w.expect_all hme _ fun j hj => by simp [first, hj.symm], Option.bind_some]
  extract_lets hs
  have e : hs = fun j => some (w.hello j) := funext fun j => by
    by_cases hj : j = i
    · simp only [hs, hme, hj, if_true, h₀]
    · simp only [hs, hme, hj, if_false, first, Ne.symm hj]
  clear_value hs
  subst e hme
  rw [ev_bind, ev_need _ fun j => ⟨_, rfl, w.length_hello j⟩, Option.bind_some, ev_bind,
    ev_mapM _ _ (fun j => (w.enc j st.me).1) _ fun j hj => ?_]
  · exact ⟨_, rfl, rfl, hr, rfl, rfl, update_self ..⟩
  · have hj : j < st.me := by simpa using hj
    simp only [Option.bind_some, w.ekFor_hello hj]
    rfl

theorem shared (hg : w.Good) (hme : st.me = i) (h₀ : st.heard₀ = fun j => some (w.hello j)) (hj : j ≠ i) :
    ev (w.ans i) (st.shared (fun j => some (w.cts j)) j) = some (w.secret i j) := by
  rw [PState.shared, hme, h₀, secret]
  split_ifs with h
  · simp only [Option.bind_some, w.cts_get h]
    exact congrArg some (hg i j h)
  · simp only [Option.bind_some, w.ekFor_hello (lt_of_le_of_ne (not_lt.1 h) hj)]
    rfl

theorem round₂ (hg : w.Good) (hme : st.me = w.roles b) (hr : st.roles = w.roles) (h₀ : st.heard₀ = fun j => some (w.hello j))
    (h₁ : st.heard₁ (w.roles b) = some (w.cts (w.roles b))) :
    Answers w (w.roles b) (st.round₂ fun j => w.second j (w.roles b)) b 2 := by
  obtain ⟨h1, h2, h3⟩ := near (w.roles b)
  rw [Answers, PState.round₂, ev_bind, w.expect_all hme _ fun j hj => by simp [second, hj.symm], Option.bind_some]
  extract_lets cs
  have e : cs = fun j => some (w.cts j) := funext fun j => by
    by_cases hj : j = w.roles b
    · simp only [cs, hme, hj, if_true, h₁]
    · simp only [cs, hme, hj, if_false, second, Ne.symm hj]
  clear_value cs
  subst e
  rw [ev_bind, ev_need _ fun j => ⟨_, rfl, w.length_cts j⟩, Option.bind_some, hme, ev_bind, w.shared hg hme h₀ h1,
    Option.bind_some, ev_bind, w.shared hg hme h₀ h2, Option.bind_some, ev_bind, hr, h₀, ev_ask,
    Option.bind_some, ev_bind, ev_kem, Option.bind_some, ev_bind, ev_kem, Option.bind_some]
  extract_lets keys st₁
  have k : Knows w st₁ b 2 [] := by
    refine ⟨rfl, rfl, rfl, fun p hp => ?_, fun r a x hu hx => ?_⟩
    · show keys p = _
      simp only [keys, key, ans]
      rw [w.secret_comm h2.symm]
      revert hp
      generalize w.roles b = j
      intro hp
      fin_cases j <;> fin_cases p <;> first | rfl | exact absurd rfl hp
    · have := (body_round hx).1
      rcases hu with hu | ⟨-, hu⟩
      · omega
      · simp at hu
  have hst : st₁.stage = 3 := rfl
  clear_value st₁
  refine ⟨st₁, ?_, k, hst⟩
  obtain rfl | rfl | rfl := three_cases b
  · have hs := k.sendWith (i := w.roles 0) [(w.roles 1, .digests (w.pf 0).2), (w.roles 2, .dealt w.o₂ (w.pf 0).1)]
      (by simp [forall_three, body, eq_comm])
    simp only [k.role, k.roles, if_true, ev_bind, Option.bind_some, k.digits (K := 0) (by decide),
      k.digits (K := 1) (by decide), k.dealtOne (by decide)]
    refine (congrArg (Option.bind · _) k.prove).trans ?_
    refine (congrArg (Option.bind · _) hs).trans ?_
    rfl
  · have hs := k.sendWith (i := w.roles 1) [(w.roles 0, .digests (w.pf 1).2), (w.roles 2, .signer (w.δ 1) w.d₁ (w.pf 1).1)]
      (by simp [forall_three, body, eq_comm])
    simp only [k.role, k.roles, show (1 : Role) ≠ 0 by decide, if_true, if_false, ev_bind, Option.bind_some,
      k.digits (K := 2) (by decide), k.seedPiece (K := 0) (by decide), k.dealtOne (by decide), k.held (K := 0) (by decide)]
    refine (congrArg (Option.bind · _) k.prove).trans ?_
    refine (congrArg (Option.bind · _) hs).trans ?_
    rfl
  · have ho : w.out 2 2 = fun _ => none := Knows.out_none (by simp [body])
    simp only [k.role, show (2 : Role) ≠ 0 by decide, show (2 : Role) ≠ 1 by decide, if_false, ev_pure, ho]

end Setup
end Nunatak.Engine.Keygen.Honest
