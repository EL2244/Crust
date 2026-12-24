import Graupel.Keygen.Program.Statement.Quantum
import Quantum.Lift.Proof.Serve
import Common.OracleGames.Proof.AlikeLaw
import MoulinUnaided.Proof.EngineWire.JoinCalls
/-! # Classical code around a tree: general tools -/
noncomputable section
namespace Graupel.Keygen.Program.Quantum
open Classical Common _root_.Quantum _root_.Quantum.Lifting
open MoulinUnaided.Joined (serve_calls via_calls)
variable {I J Q G Z α β ι σ V : Type} {R : Q → Type} {RG : G → Type} {W : Z → Type} {S : Regs} {o m : Q → Bool} {a : G → Bool}
  {g : (x : Q) → σ → Prog G RG (R x × σ)} {q d h w M : ℕ}

/-! ## Code that passes marked calls on -/
/-- The code passes a marked call on as one marked call with the same code, and makes no marked call for another move. -/
structure Relays (o : Q → Bool) (a : G → Bool) (enc : (x : Q) → R x → V) (code : (y : G) → RG y → V)
    (g : (x : Q) → σ → Prog G RG (R x × σ)) : Prop where
  pass : ∀ x s, o x → ∃ (y : G) (e : RG y → R x), a y ∧ g x s = .ask y (fun v => .ret (e v, s)) ∧ ∀ v, enc x (e v) = code y v
  quiet : ∀ x s, ¬ o x → Law.Calls a (g x s) 0
variable {enc : (x : Q) → R x → V} {code : (y : G) → RG y → V}
theorem Relays.pointwise (r : Relays o a enc code g) : Law.Pointwise o a 1 g := fun x s hx =>
  let ⟨y, e, hy, eq, _⟩ := r.pass x s hx; ⟨.ask y fun v => .ret (e v), ⟨hy, one_pos, fun _ => trivial⟩, eq⟩
theorem Relays.calls (r : Relays o a enc code g) (x s) : Law.Calls a (g x s) (o x).toNat := by
  by_cases hx : o x
  · obtain ⟨y, e, -, eq, -⟩ := r.pass x s hx
    rw [eq, hx]; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact Law.calls_mono (r.quiet x s hx) (Nat.zero_le _)
/-- A routine of at most one marked call, which adds a fixed code of the answer if b holds. -/
def Fit (b : Prop) (o : Q → Bool) (enc : (x : Q) → R x → V) (f : Prog Q R V) : Prop := Law.Plain o f 1 ∧ (b → Once o enc f)
variable {b : Prop}
theorem Relays.fit (r : Relays o a enc code g) (f) (s) (u : Fit b o enc f) : Fit b a code (Prod.fst <$> f.serve g s) := by
  refine ⟨plain_served r.pointwise u.1 s, fun hb => ?_⟩
  obtain ⟨x, hx, rfl⟩ := u.2 hb
  obtain ⟨y, e, hy, eq, same⟩ := r.pass x s hx
  refine ⟨y, hy, ?_⟩
  rw [Prog.serve, eq]
  exact congrArg (Prog.ask y) (funext fun v => congrArg Prog.ret (same v))
theorem relays_keeps (ν : (z : Z) → PMF (W z)) {enc : (x : G ⊕ Z) → Two RG W x → V} (e : ∀ y v, enc (.inl y) v = code y v) :
    Relays (onBelow a) a enc code (keeps ν) := by
  refine ⟨?_, ?_⟩ <;> rintro (y | z) T hx
  · exact ⟨y, id, hx, rfl, e y⟩
  · cases hx
  · exact ⟨by simpa using hx, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ _ => trivial]

/-! ## A tree that plays a program -/
variable {enc : (x : Q) → R x → S.V} {code : (y : G) → RG y → S.V} {ψ : S.Basis → ℂ} {ok : Prog Q R S.V → Prop}
  {ok' : Prog G RG S.V → Prop} {p : Prog Q R α} {t : Tree S Q R α}
/-- The shadow of the tree is alike the program, and the tree keeps the counts. -/
structure Plays (o : Q → Bool) (ok : Prog Q R S.V → Prop) (ψ : S.Basis → ℂ) (q d h : ℕ) (p : Prog Q R α) (t : Tree S Q R α) : Prop where
  alike : Alike p (t.shadow ψ)
  caps : t.Caps o ok q d h
theorem Plays.after {pre : Prog Q R β} {f : β → Prog Q R α} {k : β → Tree S Q R α} (c : Law.Calls o pre 0)
    (u : ∀ y, Plays o ok ψ q d h (f y) (k y)) : Plays o ok ψ q d h (pre >>= f) (after pre k) :=
  ⟨(congrArg (Alike _) (shadow_after pre k ψ)).mpr (Alike.bind_right _ fun y => (u y).alike),
    caps_after.2 (Law.spends_of_calls c (Nat.zero_le _) fun y _ l => (u y).caps.mono (fun _ e => e) le_rfl le_rfl (by omega))⟩
theorem Plays.alike_serve {j k} (u : Plays o ok ψ q d h p t) (plain : ∀ f, ok f → Law.Plain o f j) (pw : Law.Pointwise o a k g)
    (last : α → σ → Prog G RG β) (s) : Alike (p.serve g s >>= fun r => last r.1 r.2) ((t.serve g last s).shadow ψ) :=
  ((u.alike.serve_left g s).bind_left _).trans (shadow_serve last u.caps (fun f v => stays_plain pw (plain f v)) ψ s)
theorem Plays.serve (u : Plays o (Fit b o enc) ψ q d h p t) (r : Relays o a enc code g) {last : α → σ → Prog G RG β}
    (hl : ∀ y s, Law.Calls a (last y s) 0) (s) :
    Plays a (Fit b a code) ψ q d h (p.serve g s >>= fun r => last r.1 r.2) (t.serve g last s) :=
  ⟨u.alike_serve (fun _ v => v.1) r.pointwise last s, caps_of_skel (caps_serve last u.caps r.fit s) (by
    rw [skel_served]; exact Hop.calls_le (serve_calls r.calls u.caps.skel s) (fun y => hl y.1 y.2) le_rfl)⟩
theorem Plays.under (u : Plays o (Fit b o enc) ψ q d h p t) (r : Relays o a enc code g) (s) :
    Plays a (Fit b a code) ψ q d h (Prod.fst <$> p.serve g s) (under t g s) :=
  u.serve r (last := fun a _ => .ret a) (fun _ _ => trivial) s
/-- The same where the code is pointwise, with no count of classical calls. -/
theorem Plays.loose (u : Plays o (Law.Plain m · 1) ψ q d h p t) (pw : Law.Pointwise m a 1 g) (last : α → σ → Prog G RG β) (s) :
    Plays (fun _ => false) (Law.Plain a · 1) ψ q d 0 (p.serve g s >>= fun r => last r.1 r.2) (t.serve g last s) :=
  ⟨((u.alike.serve_left g s).bind_left _).trans (shadow_serve last u.caps (fun _ v => stays_plain pw v) ψ s),
    caps_serve last u.caps (fun _ s v => plain_served pw v s) s⟩
theorem Plays.plain (u : Plays o (Fit b o enc) ψ q d h p t) : Plays o (Law.Plain o · 1) ψ q d h p t :=
  ⟨u.alike, u.caps.mono (fun _ v => v.1) le_rfl le_rfl le_rfl⟩
variable {𝒜 : _root_.Quantum.Attacker I Q R α}
theorem Plays.layer {code : (y : G) → RG y → 𝒜.S.V} (L : Layer I R α J RG β) {A enc mid}
    (u : ∀ i, Plays o (Fit b o enc) 𝒜.start q d h (A i) (𝒜.tree i)) (r : Relays o (onBelow a) enc mid L.host)
    (e : ∀ y v, mid (.inl y) v = code y v) (first : ∀ j, Law.Calls (onBelow a) (L.first j) 0)
    (last : ∀ y s, Law.Calls (onBelow a) (L.last y s) 0) (j) : Plays a (Fit b a code) 𝒜.start q d h (L.run A j)
      (Quantum.under ((𝒜.through L).tree j) (keeps L.ν) fun _ => none) :=
  (Plays.after (first j) fun y => (u y.1).serve r last y.2).under (relays_keeps _ e) _
theorem plays_caps (u : 𝒜.Caps o 1 q d h) (enc) (i) : Plays o (Fit False o enc) 𝒜.start q d h (𝒜.shadow i) (𝒜.tree i) :=
  ⟨.refl _, (u.2 i).mono (fun _ v => ⟨v, nofun⟩) le_rfl le_rfl le_rfl⟩
theorem plays_usual {enc} (u : 𝒜.Usual o enc q d h) (i) : Plays o (Fit True o enc) 𝒜.start q d h (𝒜.shadow i) (𝒜.tree i) :=
  ⟨.refl _, (u.2 i).mono (fun _ v => ⟨v.plain, fun _ => v⟩) le_rfl le_rfl le_rfl⟩
theorem covered (A : I → Prog Q R α) (c : ∀ i, Law.Calls o (A i) h) :
    ∃ 𝒜 : _root_.Quantum.Attacker I Q R α, 𝒜.shadow = A ∧ 𝒜.Caps o 1 0 0 h := by
  let 𝒜 : _root_.Quantum.Attacker I Q R α := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  exact ⟨𝒜, funext fun i => (shadow_after ..).trans (bind_ret _), by simp [𝒜, mass],
    fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩

/-! ## Born's rule -/
theorem byBorn (ν : (z : Z) → PMF (W z)) {t : Tree S Z W Prop} {p : Prog Z W Prop} (one : mass ψ = 1)
    (u : Plays (fun _ => false) (Law.Plain (fun _ => true) · 1) ψ q d 0 p t) : ByBorn ν t ψ ((Env.random ν).Pr p) := by
  refine ⟨tabled_random _ _, fun T => ?_⟩
  have e := born _ _ _ _ _ _ T ⟨S, ψ, fun _ : Unit => t⟩ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) ⟨one, fun _ => u.caps⟩
  rw [Env.Pr, (Prog.Same.of_alike u.alike).env_law]
  refine congrArg ENNReal.toReal (.trans ?_ e)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
  rfl
theorem chance_eq (Γ : Game I R α) (A) : Γ.chance A = (Env.random Γ.ν).Pr ((· = true) <$> Γ.play A) := by
  rw [Hop.plays.2, Env.Pr, Env.law_map, ← law_random, PMF.map_apply, tsum_eq_single true fun b hb => by simpa using fun e => absurd e hb]
  simp

/-! ## Classical calls on live branches -/
theorem own_of {B : σ → Prop} (l : ∀ x s, ¬ o x → B s → Law.Spends a (g x s) (w * (m x).toNat) fun r _ => B r.2)
    {p : Prog Q R α} {N : ℕ} (hp : Law.Calls m p N) (s : σ) (hs : B s) : Law.Own o a g p s (w * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s hs
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (Law.calls_mono (hp.2 r) (Nat.sub_le ..)) s hs
    · refine (if_neg hx).mpr ?_
      rw [show w * N = w * (m x).toNat + w * (N - (m x).toNat) by rw [← mul_add, Nat.add_sub_cancel' hp.1]]
      exact ((l x s hx hs).add _).imp fun r m hm => by
        obtain ⟨m', hb, rfl⟩ := hm
        exact (ih r.1 (hp.2 r.1) r.2 hb).mono (Nat.le_add_left ..)
/-- Code whose first step, last step and answers to the moves that m marks make at most w calls each. -/
theorem within (c : _root_.Quantum.Code I R α J RG β) {B : c.σ → Prop} (u : 𝒜.Caps o 1 q d h) (hm : ∀ i, Law.Calls m (𝒜.shadow i) M)
    (pw : Law.Pointwise o a 1 c.host) (first : ∀ j, Law.Spends a (c.first j) w fun y _ => B y.2)
    (host : ∀ x s, ¬ o x → B s → Law.Spends a (c.host x s) (w * (m x).toNat) fun r _ => B r.2)
    (last : ∀ y s, Law.Calls a (c.last y s) w) : (𝒜.inside c).Within a (Law.Plain a · 1) q d (h + w * (M + 2)) ∧
      ∀ j, Same (c.run 𝒜.shadow j) ((𝒜.inside c).shadow j) := by
  have := served_plain 𝒜 c (ok' := (Law.Plain a · (1 * 1))) (n₁ := w) (n₂ := w * M) pw u (fun _ v => v)
    (fun _ s v => plain_served pw v s) (fun j => (first j).imp fun y _ hy => own_of host (hm _) _ hy) last
  rwa [show w + w * M + w + 1 * h = h + w * (M + 2) by ring] at this
theorem runs_of (L : Layer I R α ι Nothing Bool) {B : L.σ → Prop} (u : 𝒜.Caps o 1 q d h) (hm : ∀ i, Law.Calls m (𝒜.shadow i) M)
    (pw : Law.Pointwise o (fun _ => true) 1 L.host) (first : ∀ j, Law.Spends (fun _ => true) (L.first j) w fun y _ => B y.2)
    (host : ∀ x s, ¬ o x → B s → Law.Spends (fun _ => true) (L.host x s) (w * (m x).toNat) fun r _ => B r.2)
    (last : ∀ y s, Law.Calls (fun _ => true) (L.last y s) w) : Runs 𝒜 L q d (h + w * (M + 2)) :=
  have := within ⟨L.σ, L.first, L.host, L.last⟩ u hm pw first host last
  ⟨fun i => ((show Prog.Same _ _ from this.2 i).serve (keeps L.ν) fun _ => none).map Prod.fst, this.1⟩
/-- A host that costs w for each call that m marks, on a program that makes no call that o marks. -/
theorem serve_apart {p : Prog Q R α} {n : ℕ} (hg : ∀ x s, ¬ o x → Law.Calls a (g x s) (w * (m x).toNat)) (none : Law.Calls o p 0)
    (hp : Law.Calls m p n) (s) : Law.Calls a (p.serve g s) (w * n) := by
  induction p generalizing n s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (none b hb) (hp b hb) s
  | ask x f ih =>
    have hx : ¬ o x := fun e => by simpa [e] using none.1
    exact Hop.calls_le (hg x s hx) (fun r => ih r.1 (Law.calls_mono (none.2 r.1) (Nat.sub_le ..)) (hp.2 r.1) r.2)
      (by rw [← mul_add, Nat.add_sub_cancel' hp.1])
theorem calls_up {p : Prog Q R α} {n : ℕ} {e : (x : Q) → Prog G RG (R x)} (he : ∀ x, Law.Calls a (e x) 1)
    (hp : Law.Calls (fun _ => true) p n) : Law.Calls a (p.via e) n := via_calls (c := fun _ => true) he hp
end Graupel.Keygen.Program.Quantum
