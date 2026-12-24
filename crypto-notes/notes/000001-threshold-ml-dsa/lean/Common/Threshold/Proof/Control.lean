import Common.Threshold.Statement.Lists
import Common.Threshold.Proof.Fixed
import Common.Threshold.Proof.Excuse
/-! # Proof that the careless list loses -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R}

/-- Serving a step that calls only the oracles passes the calls on and leaves the ideal resources as they were. -/
theorem serve_onOracles {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {α β : Type} (f : α → β)
    (p : Prog O RO α) (bad : τ.Id → Prop) (i : τ.Id) (z : S.Shared) :
    (f <$> onOracles (Ask := S.Ask) (Ans := S.Ans) p).serve (S.link bad i) z = (fun a => (f a, z)) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    show (Prog.ask (Sum.inl x) fun r => f <$> onOracles (k r)).serve (S.link bad i) z = _
    simp only [Prog.serve, Scheme.link, Pg.map_eq, call_bind]
    exact congrArg (Prog.ask x) (funext fun r => ih r)
theorem mem_support_each {n : ℕ} {β : Type} (g : (x : Q) → R x) (f : Fin n → Prog Q R β) (v : Fin n → β)
    (h : v ∈ (fixed g (each n f)).support) : ∀ i, v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [each, mem_support_fixed_bind] at h
    obtain ⟨a, ha, w, hw, hv⟩ := h
    simp at hv; subst hv
    intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simpa using ha
    · simpa using ih _ w hw i

/-- The careless game at fixed oracles: the keys come from the set-up, and party 0 signs the adversary's statement once. -/
theorem careless_play (hN : 0 < N) (code : Statement N → Bytes) (g : (x : Q) → R x) (m : Bytes)
    (f : Forgery (ListTypes N Γ)) (c : Config (careless (Γ := Γ) code))
    (hp : (f, c) ∈ (fixed g ((Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).play ∅ (grab code hN m))).support) :
    ∃ ks ∈ (fixed g (each N fun _ => Γ.keygen)).support, ∃ y ∈ (fixed g (Γ.sign (ks ⟨0, hN⟩).2 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)))).support,
      f = ⟨⟨(1, {⟨0, hN⟩}), committeeOf (1, {⟨0, hN⟩})⟩, m, ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m, fun _ => y)⟩ ∧
      c.log = ⟨fun i => (ks i).1, [Event.step ⟨0, hN⟩ 0 (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y []]⟩ := by
  simp only [Model.play] at hp
  rw [mem_support_fixed_bind] at hp
  obtain ⟨⟨pub, st, sh⟩, h1, h2⟩ := hp
  rw [Pg.map_eq, Pg.bind_assoc, fixed_bind, PMF.mem_support_bind_iff] at h1
  obtain ⟨ks, hks, hk⟩ := h1
  rw [Pg.pure_eq, Pg.ret_bind, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hk
  cases hk
  simp only [grab, call_bind, Prog.serve, Model.answer] at h2
  have hc : ¬ Log.Corrupt (S := careless (Γ := Γ) code) ⟨fun i => (ks i).1, List.map Event.corrupt (∅ : Finset (Fin N)).toList⟩ ⟨0, hN⟩ ∧
      (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).allows ⟨fun i => (ks i).1, List.map Event.corrupt (∅ : Finset (Fin N)).toList⟩ ⟨0, hN⟩ 0
        (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) ∧
      ((Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m) : Command (ListTypes N Γ) ⊕ Statement N).isLeft = true →
        ∀ t, ¬ Log.Started (S := careless (Γ := Γ) code) ⟨fun i => (ks i).1, List.map Event.corrupt (∅ : Finset (Fin N)).toList⟩ ⟨0, hN⟩ 0 t) := by
    refine ⟨?_, trivial, by simp⟩
    simp [Log.Corrupt]
  rw [if_pos hc] at h2
  rw [fixed_bind', sample_bind, fixed_draw, PMF.pure_bind, serve_onOracles, Option.elim, Pg.map_eq, Pg.bind_assoc, fixed_bind,
    PMF.bind_bind, PMF.mem_support_bind_iff] at h2
  obtain ⟨y, hy, h3⟩ := h2
  rw [Pg.ret_bind] at h3
  rw [Pg.pure_eq, fixed_ret, PMF.pure_bind, Pg.pure_eq] at h3
  change (f, c) ∈ (PMF.pure _).support at h3
  rw [PMF.support_pure, Set.mem_singleton_iff] at h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  refine ⟨ks, hks, y, hy, ?_, ?_⟩
  · simp [Option.bind]
  · simp [Log.add]

/-- Where `Γ` signs, the signer gives a signature that verifies under each generated key. -/
theorem signs_some (g : (x : Q) → R x) (hs : Signs Γ g) (m : Bytes) (k : Γ.PK × Γ.SK) (hk : k ∈ (fixed g Γ.keygen).support)
    (y : Option Γ.Sig) (hy : y ∈ (fixed g (Γ.sign k.2 m)).support) :
    ∃ s, y = some s ∧ ∀ b ∈ (fixed g (Γ.verify k.1 m s)).support, b := by
  have h1 := hs m
  rw [PMF.apply_eq_one_iff] at h1
  have all : ∀ b ∈ (fixed g (verifyOpt Γ k m y)).support, b := by
    intro b hb
    have : b ∈ (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 m >>= verifyOpt Γ k m)).support := by
      rw [mem_support_fixed_bind]; exact ⟨k, hk, by rw [mem_support_fixed_bind]; exact ⟨y, hy, hb⟩⟩
    rw [h1, Set.mem_singleton_iff] at this; rw [this]; trivial
  cases y with
  | none => exact (all False (by simp [verifyOpt])).elim
  | some s => exact ⟨s, rfl, all⟩

theorem careless_verify (code : Statement N → Bytes) (pub : Fin N → Γ.PK) (k : ℕ × Finset (Fin N)) (m : Bytes)
    (sig : (ListTypes N Γ).Sig) : (careless (Γ := Γ) code).verify pub k m sig = (do
      let ok ← each N fun c => if c ∈ sig.2.1 then (sig.2.2.2 c).elim (pure False) (Γ.verify (pub c) (code (k, sig.2.1, m)))
        else pure True
      pure (sig.1 = k ∧ sig.2.2.1 = m ∧ sig.2.1 ⊆ k.2 ∧ k.1 ≤ #sig.2.1 ∧ ∀ c, ok c)) := rfl

end Common.Threshold.Witness
