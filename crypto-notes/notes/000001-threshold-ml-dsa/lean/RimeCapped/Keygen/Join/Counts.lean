import RimeCapped.Keygen.Join.Fit
import Common.Hops.Proof.PassOwn
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.LawComp
/-! # The calls of the adversary that the layers make for the game with an ideal key -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Common.Hop
section General
variable {I Q α I' Q' α' Z β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem weigh_calls {k m j : ℕ} {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k f m) (l : m < k * (j + 1)) : Law.Calls (onBelow o') f j := by
  induction f generalizing m j with
  | ret a => trivial
  | draw p c ih => exact h.elim
  | ask y c ih =>
    rcases y with x | z
    · obtain ⟨h1, h2, h3⟩ := h
      obtain _ | j := j
      · omega
      · refine ⟨by simp [h1], fun r => ?_⟩
        have := ih r (j := j) (h3 r) (by rw [Nat.mul_add k (j + 1)] at l; omega)
        simpa [h1] using this
    · exact ⟨Nat.zero_le _, fun r => ih r (j := j) (h.2 r) (by omega)⟩
/-- A layer that answers an oracle call by at most one call below adds its own calls to those of the adversary. -/
theorem calls_layer {L : Layer I R α I' R' α'} {A : I → Prog Q R α} {c : ℕ → ℕ} {k q n₀ : ℕ} (h : L.Profile o o' c) (hk : c k < k * 2)
    (u : L.Own o (onBelow o') A n₀) (hq : ∀ i, Law.Calls o (A i) q) (i : I') : Law.Calls o' (L.run A i) (q + n₀) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n q, L.Mine o (onBelow o') p s n → Law.Calls o p q →
      Law.Calls (onBelow o') ((p.serve L.host s).bind fun r => L.last r.1 r.2) (q + n) := by
    induction p with
    | ret b => exact fun _ _ _ u _ => Law.calls_mono u (Nat.le_add_left ..)
    | draw p f ih => exact fun s n q u v b hb => ih b s n q (u b hb) (v b hb)
    | ask x f ih =>
      intro s n q u v
      unfold Layer.Mine at u
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      obtain ⟨v1, v2⟩ := v
      split_ifs at u with hx
      · obtain ⟨g, e, w⟩ := h x s hx
        rw [e, Law.spends_map]
        simp only [hx, Bool.toNat_true] at v1 v2
        exact Law.spends_of_calls (weigh_calls (j := 1) (w k) hk) (by omega) fun r m l => Law.calls_mono (ih r s n _ (u r) (v2 r)) (by omega)
      · simp only [hx, Bool.toNat_false] at v2
        exact Pass.spends_up u (Nat.le_add_left ..) fun r m m' e e' => Law.calls_mono (ih _ _ _ _ e (v2 _)) (by omega)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2
    (Pass.spends_up (u i) (Nat.le_add_left ..) fun y m m' e e' => Law.calls_mono (all _ _ _ _ e (hq _)) (by omega)))) _
end General
theorem dealt_calls {G : Setting} {T : Signer G} {w : ℕ} (one : 1 ≤ w) (h : ∀ g a x l, Law.Calls (fun _ => true) (T.step g a x l) w) (C')
    (x : Dealt.Call T) (s) : Law.Calls (fun _ => true) (Dealt.answer C' x s) w := by
  cases x with
  | s x => exact Law.calls_map.2 (Law.calls_mono (calls_one _) one)
  | f y => exact Law.calls_map.2 (Law.calls_mono (calls_one _) one)
  | tries => simp only [Dealt.answer]; exact calls_ite (Law.calls_map.2 (calls_sample _)) trivial
  | request j x =>
    simp only [Dealt.answer]
    split
    · refine Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (h ..) fun z => ?_) (by omega))
      cases z with
      | pair => exact calls_ite (calls_one _) trivial
      | _ => exact calls_one _
    · trivial
  | _ => trivial
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T}
theorem inside_calls {c k} (hc : ∀ z, Law.Calls c (Ideal.route S W D z) k) (x s) :
    Law.Calls c (Ideal.inside S W D i x s) (k * stepCalls ρ) :=
  Law.calls_map.2 (calls_via (dealt_calls (by unfold stepCalls; omega) step_calls _ x _) fun z => by simpa using hc z)
theorem host_calls {c k n} (hc : ∀ z, Law.Calls c (Ideal.route S W D z) k) (l : k * stepCalls ρ + 1 ≤ n) (x s) :
    Law.Calls c (Ideal.host S W D i x s) n := by
  have ins (x) := Law.calls_mono (inside_calls (i := i) hc x s) (Nat.le_of_succ_le l)
  have one (m) : Law.Calls c (Ideal.down S W D m) n := Law.calls_mono (calls_one _) (by omega)
  cases x with
  | s x => exact ins _
  | f y => exact ins _
  | tries => trivial
  | deal img => exact calls_ite (Law.calls_map.2 (one _)) trivial
  | load j E k => exact calls_ite trivial (ins _)
  | name gid vs =>
    exact calls_le (inside_calls hc _ s) (fun _ => calls_ite (calls_add (m := 0) (calls_one _) fun _ => trivial) trivial) l
  | request j m => exact calls_ite (calls_ite (Law.calls_map.2 (one _)) trivial) (ins _)
theorem ideal_steps {c k n} (hc : ∀ z, Law.Calls c (Ideal.route S W D z) k) (l : k * stepCalls ρ + 1 ≤ n) :
    (toIdeal S W D i).Steps Dealt.Call.isOra c (fun _ => True) n :=
  ⟨fun _ => spends_of (Law.calls_map.2 (calls_sample _)) (leaves_true _), fun x s _ _ => spends_of (host_calls hc l x s) (leaves_true _),
    fun _ _ _ => trivial⟩
theorem ideal_profile : (toIdeal S W D i).Profile Dealt.Call.isOra Move.isOracle id := by
  intro x s hx
  cases x with
  | s c => exact ⟨Ideal.down S W D (.ask c), rfl, fun _ => weigh_below rfl le_rfl⟩
  | f y => exact ⟨Ideal.down S W D (.hash y), rfl, fun _ => weigh_below rfl le_rfl⟩
  | _ => cases hx
theorem stage_counted (h : Premises S W D) (hi : i ∉ W.C) (pro : Hops.Profiled) {A : Attacker (signer S W D)} {q N : ℕ} (b : Bounded A q N)
    (r : ℕ) : Counted D (stage i r A) (stageCalls ρ q N) (N + 4) := by
  obtain ⟨reads, Inv, -, -, s1, s2⟩ := pro _ _ _ _ _ r (fit h hi)
  have p : (Hops.toDealt (signer S W D) (rest S W i) i r).Profile Call.isOra Dealt.Call.isOra (max · (Hops.width (setting S W))) :=
    fun x s hx => ⟨_, reads.host s x hx, fun k => reads.weigh _ x k hx⟩
  have own {c w} (u : (Hops.toDealt (signer S W D) (rest S W i) i r).Steps Call.isOra c Inv w) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ c A N b.2).1 Inv w u
  have c1 := calls_layer (k := Hops.width (setting S W) + 1) p (by simp) (own s1) b.1
  have c2 := Pass.sends_layer p (own s2)
  have own' {c k n} (hc : ∀ z, Law.Calls c (Ideal.route S W D z) k) (l : k * stepCalls ρ + 1 ≤ n) :=
    (Pass.owns _ _ _ _ _ _ _ _ (toIdeal S W D i) _ c _ _ c2).1 _ n (ideal_steps hc l)
  have d1 := calls_layer (k := 1) ideal_profile (by simp) (own' (k := 1) (fun z => by cases z <;> exact calls_one _) le_rfl) c1
  have d2 := Pass.sends_layer ideal_profile (own' (k := 0) (n := 1) (fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega))
  rw [composes] at d1 d2
  exact fun x => ⟨Law.calls_mono (d1 x) (by unfold stageCalls; nlinarith), Law.calls_mono (d2 x) (by omega)⟩
end RimeCapped.Keygen
