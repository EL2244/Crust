import Quantum.Lift.Proof.Layers
/-! # Reductions with no private oracle -/
noncomputable section
namespace Quantum.Lifting
open Classical Common
variable {I J Q G α β γ σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {o : Q → Bool} {a : G → Bool}
  {host : (x : Q) → σ → Prog G RG (R x × σ)} {last : α → σ → Prog G RG β}

theorem own_leaves {p : Prog Q R γ} {f : γ → Prog Q R α} {s n} (hp : Live.Marked o p) (h : Law.Own o a host (p.bind f) s n) :
    Leaves (fun v => Law.Own o a host (f v) s n) p := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) ((if_pos hp.1).mp h r)
theorem live_serve {j k m : ℕ} (pw : Law.Pointwise o a k host) (hl : ∀ r s, Law.Calls a (last r s) m) {t : Tree S Q R α}
    {q d h ψ s n} (ht : t.Caps o (Law.Plain o · j) q d h) (u : Law.Own o a host (t.shadow ψ) s n) :
    (t.serve host last s).Live a ψ (n + (m + k * h)) := by
  induction t generalizing q d h ψ s n with
  | ret b =>
    have : (after (last b s) (.ret : β → Tree S G RG β)).Live a ψ (m + 0) :=
      live_after ((Law.calls_iff.1 (hl b s)).imp fun _ _ _ => trivial)
    exact this.mono (by omega)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have e : n + (m + k * h) = k + (n + (m + k * (h - (o x).toNat))) := by
        obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [hx, Nat.mul_succ]; omega
      obtain ⟨g, hg, eq⟩ := pw x s hx
      rw [e]
      refine live_after ?_
      rw [eq]
      refine Law.spends_map.2 ((Law.calls_iff.1 hg.calls).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) ((if_pos hx).mp u r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Live.serve (Live.imp (own_leaves (Live.marked_every fun x => Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) host s
    rw [serve_every fun x => stays_plain pw (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem served_plain (A : Attacker I Q R α) (c : Code I R α J RG β) {ok ok' k q d h n₁ n₂ n₃}
    (pw : Law.Pointwise o a k c.host) (u : A.Meets o ok q d h) (plain : ∀ f, ok f → Law.Plain o f 1)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve c.host s))
    (hf : ∀ j, Law.Spends a (c.first j) n₁ fun y _ => Law.Own o a c.host (A.shadow y.1) y.2 n₂)
    (hl : ∀ r s, Law.Calls a (c.last r s) n₃) : (A.inside c).Within a ok' q d (n₁ + n₂ + n₃ + k * h) ∧
      ∀ j, Same (c.run A.shadow j) ((A.inside c).shadow j) := by
  refine ⟨⟨⟨u.1, fun j => caps_after_none fun y => caps_serve _ (u.2 y.1) hok _⟩, fun j => ?_⟩, fun j => same_of_alike ?_⟩
  · have : (after (c.first j) fun y => (A.tree y.1).serve c.host c.last y.2).Live a A.start (n₁ + (n₂ + (n₃ + k * h))) :=
      live_after ((hf j).imp fun y _ v =>
        (live_serve pw hl ((u.2 y.1).mono plain le_rfl le_rfl le_rfl) v).mono (Nat.le_add_left ..))
    exact this.mono (by omega)
  · refine (congrArg (Alike _) (shadow_after (c.first j) _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve c.last (u.2 y.1) (fun f v => stays_plain pw (plain f v)) _ _
theorem serve : Serve := by
  intro I J Q G α β R RG A c o a q d h n₁ n₂ n₃ hf hl same
  refine ⟨fun k u pw => served_plain A c pw u (fun _ v => v) (fun f s v => (plain_served pw v s).mono (one_mul k).le) hf hl,
    fun enc code u one => ?_⟩
  have := served_plain A c (pointwise_one one) u (fun _ v => v.plain) (known_one one) hf hl
  rwa [one_mul] at this
/-- A reduction that passes all calls on lifts with any routines. -/
theorem lifts_around {F : (I → Prog Q R α) → J → Prog Q R β} {A : Attacker I Q R α} {ok q d h n₁ n}
    (u : A.Meets o ok q d h) (pre : J → Prog Q R (I × σ)) (post : α → σ → Prog Q R β)
    (h₀ : ∀ j, Law.Calls o (pre j) n₁) (hp : ∀ a s, Law.Calls o (post a s) n)
    (e : ∀ p j, F p j = pre j >>= fun y => p y.1 >>= (post · y.2)) : Lifts F A o ok q d (n₁ + h + n) := by
  obtain ⟨c, same⟩ := around_meets A pre post u h₀ hp
  refine ⟨⟨σ, pre, fun x s => (·, s) <$> call x, post⟩, fun p j => (e p j).trans ?_,
    ⟨⟨c.1, fun j => (c.2 j).unmark⟩, fun j => live_of_caps (c.2 j) _⟩, fun j => e _ j ▸ same j⟩
  refine congrArg (pre j).bind (funext fun y => ?_)
  rw [serve_pass]
  exact (Law.map_bind (·, y.2) (p y.1) fun r => post r.1 r.2).symm
/-- A parameter of the host may be carried in its state. -/
theorem carried {K : Type} (host : K → (x : Q) → σ → Prog G RG (R x × σ)) (k : K) (p : Prog Q R α) (s : σ)
    (last : α → K × σ → Prog G RG β) : (p.serve (host k) s >>= fun r => last r.1 (k, r.2)) =
      p.serve (fun x (u : K × σ) => (fun r => (r.1, u.1, r.2)) <$> host u.1 x u.2) (k, s) >>= fun r => last r.1 r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih =>
    simp only [Prog.serve, Law.map_eq, bind_eq, Law.bind_assoc] at ih ⊢
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- A reduction whose host reads a parameter from its first step and forwards the oracle calls. -/
theorem lifts_served {K : Type} {F : (I → Prog Q R α) → J → Prog G RG β} {A : Attacker I Q R α} {enc code q d h n₂ n₃}
    (u : A.Meets o (Known o enc) q d h) (first : J → Prog G RG K) (key : K → I)
    (host : K → (x : Q) → σ → Prog G RG (R x × σ)) (s₀ : σ) (last : α → K × σ → Prog G RG β)
    (hf : ∀ j, Law.Calls a (first j) 0) (one : ∀ k, Forwards o a enc code (host k))
    (own : ∀ k, Law.Own o a (fun x (v : K × σ) => (fun r => (r.1, v.1, r.2)) <$> host v.1 x v.2) (A.shadow (key k)) (k, s₀) n₂)
    (hl : ∀ r s, Law.Calls a (last r s) n₃)
    (e : ∀ p j, F p j = first j >>= fun k => (p (key k)).serve (host k) s₀ >>= fun r => last r.1 (k, r.2)) :
    Lifts F A a (Known a code) q d (n₂ + h + n₃) := by
  let c : Code I R α J RG β := ⟨K × σ, fun j => (fun k => (key k, k, s₀)) <$> first j,
    fun x v => (fun r => (r.1, v.1, r.2)) <$> host v.1 x v.2, last⟩
  have w (p j) : F p j = c.run p j := by
    refine (e p j).trans (.trans ?_ (Law.map_bind (fun k => (key k, k, s₀)) (first j) _).symm)
    exact congrArg (first j).bind (funext fun k => carried host k (p (key k)) s₀ last)
  obtain ⟨within, same⟩ := (serve _ _ _ _ _ _ _ _ A c o a q d h 0 n₂ n₃
    (fun j => Law.spends_map.2 (Law.spends_of_calls (hf j) le_rfl fun k _ _ => own k)) hl).2 enc code u fun x v hx => by
      rcases one v.1 x v.2 hx with ⟨r, e⟩ | ⟨y, m, hy, e, u⟩
      · exact .inl ⟨r, by simp only [c, e]; rfl⟩
      · exact .inr ⟨y, m, hy, by simp only [c, e]; rfl, u⟩
  exact ⟨c, w, ⟨within.1, fun j => (within.2 j).mono (by omega)⟩, fun j => w _ j ▸ same j⟩
end Quantum.Lifting
