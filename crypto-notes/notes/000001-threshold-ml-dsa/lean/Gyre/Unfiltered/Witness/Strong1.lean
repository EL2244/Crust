import Gyre.Unfiltered.Proof.StrongPlan
import Gyre.Unfiltered.Witness.Play3
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Witness

variable {α β σ Q : Type} {h : Bytes → Out} {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {tr : Bytes}

theorem under_of_law {p : Coin.P α} {a : α} : ∀ {T : Table}, a ∈ (Coin.law p T).support →
    ∃ h, (∀ x o, T x = some o → o = h x) ∧ Under h p a := by
  induction p with
  | ret b =>
    intro T ha
    obtain rfl : a = b := by simpa [Coin.law] using ha
    exact ⟨fun x => (T x).getD 0, fun x o e => by simp only [e, Option.getD_some], .ret _⟩
  | coin n k ih =>
    intro T ha
    rw [Coin.law, PMF.mem_support_bind_iff] at ha
    obtain ⟨i, _, hi⟩ := ha
    obtain ⟨h, e, u⟩ := ih i hi
    exact ⟨h, e, .coin i u⟩
  | ask x k ih =>
    intro T ha
    rw [Coin.law] at ha
    cases hx : T x with
    | some o =>
      rw [hx] at ha
      obtain ⟨h, e, u⟩ := ih o ha
      exact ⟨h, e, .ask (e x o hx ▸ u)⟩
    | none =>
      rw [hx] at ha
      obtain ⟨o, _, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      obtain ⟨h, e, u⟩ := ih o ho
      refine ⟨h, fun y o' hy => e y o' ?_, .ask (e x o (Function.update_self ..) ▸ u)⟩
      rw [Function.update_of_ne (by rintro rfl; rw [hx] at hy; cases hy), hy]

theorem Pr_zero_under {p : Coin.P Bool} (hp : ∀ h, ¬ Under h p true) : Coin.Pr p = 0 := by
  have : Coin.law p (fun _ => none) true = 0 := by
    by_contra e
    obtain ⟨h, _, u⟩ := under_of_law (p := p) e
    exact hp h u
  rw [Coin.Pr, this]; rfl

theorem under_pure {a b : α} (u : Under h (pure a) b) : b = a := leaf_pure.1 u.leaf
theorem under_bind {p : Coin.P α} {f : α → Coin.P β} {b : β} (u : Under h (p >>= f) b) : ∃ a, Under h p a ∧ Under h (f a) b := by
  induction p with
  | ret a => exact ⟨a, .ret a, u⟩
  | coin n k ih => cases u with | coin i u => obtain ⟨a, v, w⟩ := ih i u; exact ⟨a, .coin i v, w⟩
  | ask x k ih => cases u with | ask u => obtain ⟨a, v, w⟩ := ih _ u; exact ⟨a, .ask v, w⟩
theorem under_call {x : Bytes} {f : Out → Coin.P α} {a : α} (u : Under h (Coin.call x >>= f) a) : Under h (f (h x)) a := by
  cases u with | ask u => exact u

theorem listing_eq (𝒜 : Attacker) (A : Mat) (fin : Vec 5 Fq → Vec 6 Fq → Finisher) (void : α)
    (last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P α) :
    gameListing 𝒜 A fin void last = Coin.unif (Fin 32 → Fin 256) >>= fun rho => setup A >>= fun r =>
      r.2.elim (pure void) fun key => playListing (𝒜 rho A key.2 r.1) A rho key.2 (fin key.1 key.2) (last rho key.2) := by
  unfold gameListing setup
  generalize keygen (S := Fq) A = c
  simp only [bind_assoc]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun ⟨squares, c1⟩ => congrArg _ (funext fun ⟨cubes, c2⟩ =>
    congrArg _ (funext fun ⟨_, c3⟩ => ?_))))
  rcases c3 with (_ | ⟨s1, t₀⟩) | _ | _ <;> rfl

theorem under_listing {𝒜 : Attacker} {fin : Vec 5 Fq → Vec 6 Fq → Finisher} {void a : α}
    {last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P α}
    (u : Under h (gameListing 𝒜 A fin void last) a) : a = void ∨ ∃ rho s1 t v f s,
      Under h ((𝒜 rho A t v).serve (respondListing A t (take 64 (h (pkEncode rho t))) (fin s1 t)) (St.init A, []))
        (f, s) ∧ Under h (last rho t f s) a := by
  rw [listing_eq] at u
  obtain ⟨rho, _, u⟩ := under_bind u
  obtain ⟨⟨v, key⟩, _, u⟩ := under_bind u
  cases key with
  | none => exact .inl (under_pure u)
  | some key =>
    obtain ⟨⟨f, s⟩, u₁, u⟩ := under_bind (under_call u)
    exact .inr ⟨rho, key.1, key.2, v, f, s, u₁, u⟩

theorem listing_under {𝒜 : Attacker} {fin : Vec 5 Fq → Vec 6 Fq → Finisher} {void a : α}
    {last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P α}
    (H : ∀ rho v, ∃ f s, Under h ((𝒜 rho 0 0 v).serve (respondListing 0 0 (take 64 (h (pkEncode rho 0))) (fin 0 0))
      (St.init 0, [])) (f, s) ∧ Under h (last rho 0 f s) a) : Under h (gameListing 𝒜 0 fin void last) a := by
  obtain ⟨v, u⟩ := setup_under (h := h) 0
  obtain ⟨f, s, u1, u2⟩ := H 0 v
  rw [listing_eq]
  exact (Under.unif 0).bind (u.bind ((Under.call _).bind (u1.bind u2)))

theorem listing_ready (fin : Finisher) {s : St} {i : ℕ} {r : Ready Fq} (hr : s.attempts i = .ret (some r)) (m : Bytes)
    (made : List Forgery) : respondListing A t tr fin (.message i m) (s, made) =
      s.hash (tr ++ m) >>= fun o => fin s r (take 64 o) >>= fun c => gives c.2.hash A t r.d m (take 64 o) c.1 >>= fun l =>
        St.step { c.2 with attempts := Function.update c.2.attempts i c.1, msgs := m :: c.2.msgs } i >>= fun w =>
          pure (w.1, w.2, l ++ made) := by
  rw [respondListing, hr]

theorem listing_unready (fin : Finisher) {s : St} {i : ℕ} (hr : ¬ ∃ r, s.attempts i = .ret (some r)) (m : Bytes)
    (made : List Forgery) : respondListing A t tr fin (.message i m) (s, made) = pure ([], s, made) := by
  rw [respondListing]
  split
  · exact absurd ⟨_, ‹_›⟩ hr
  · rfl

end Gyre.Unfiltered.StrongWitness
