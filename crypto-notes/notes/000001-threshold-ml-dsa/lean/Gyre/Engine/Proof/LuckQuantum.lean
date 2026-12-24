import Gyre.Engine.Statement.Quantum
import Gyre.Engine.Proof.Luck
import Gyre.Engine.Proof.LuckCount
import Gyre.Engine.Proof.Join
import Gyre.Engine.Proof.Sum
import Gyre.Engine.Proof.Invariant
import Gyre.Engine.Proof.GyreGood
import Quantum.Proof.SearchTop
import Quantum.Lift.Main
import Common.Hops.Proof.LawComp
/-! # The bounds from the rule Search, and for quantum adversaries -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Quantum

theorem byRule_of (G : gyre.Good) (hG : Opens G) (hA : ToMiddleAll) (few : CoinFew) : ByRule :=
  fun p H E 𝒜 NG N a e ok he ha rule => by
  have h1 : BelowOnline H E 𝒜 NG N e := (hA p gyre G H E 𝒜 NG N ok).trans (by
    simp only [middle_online H E _ N G hG]
    exact add_le_add_right (luckRule gyre H E few ok 𝒜 he ha rule) _)
  refine ⟨h1, fun L hL => h1.trans (add_le_add_left ?_ _)⟩
  refine (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (starts H E g N 𝒜) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
theorem roots_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (√x + 2 * √y) ^ 2 ≤ 8 * y + 2 * x := by
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x - 2 * √y)]
theorem againstQuantum_of (h : ByRule) : AgainstQuantum := fun p H E A NG N a q d k ok caps ha => by
  have l := luck_nonneg p
  refine h p H E _ NG N a _ ok (by positivity) ha fun W X Z Y V Γ ε' R o m f => ?_
  refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.N * a) (luck p) W X Z Y V Γ ε' R o m f).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (roots_le (by positivity) (by positivity)).trans_eq ?_
  push_cast; ring
/-- Both claims, once the simulation for each record is proved. -/
theorem quantum_of (hC : Carries) : ByRule ∧ AgainstQuantum :=
  have h := byRule_of gyreGood (opens_of gyreGood (.refl _) fun _ _ _ => rfl) (toMiddleAll hC invariant) coinFew
  ⟨h, againstQuantum_of h⟩
theorem tables : Tables := fun p Γ H E ω => by
  have one (Q σ : Type) (R : Q → Type) (hook : Hook p Q R σ) : Law.Pointwise hashes Sum.isRight 1 (answer Γ H E hook ω) :=
    fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  exact ⟨one, fun s => (Lift.lift.1.2.2 _ _ _ _ _ _ _ s _ _ 1).2 ((Lift.lift.1.1 _ _ _).2 _) (one _ _ _ _)⟩
theorem smallAt25 : SmallAt25 := fun p hN hT hf => by
  have key (r e : ℕ) (hr : p.rows ≤ r) (h : ((3268760 : ℝ) * r + 16 ^ 6) * (2 ^ 200 * 2 ^ e) ≤ 1 * (q : ℝ) ^ 16) :
      luck p ≤ 1 / 2 ^ (200 + e) := by
    have h1 : (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows + 16 ^ 6 ≤ 3268760 * r + 16 ^ 6 := by
      have e : (min (17 + 8) 25).choose (8 + 2) = 3268760 := by decide +kernel
      rw [hN, hT, hf, e]; omega
    have h2 : (((min (p.T + p.f) p.N).choose (p.f + 2) : ℝ) * p.rows + 16 ^ 6) ≤ 3268760 * r + 16 ^ 6 := by exact_mod_cast h1
    rw [luck, div_le_div_iff₀ (by norm_num [q]) (by positivity), pow_add]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h
  exact ⟨fun hr => key _ 128 hr (by norm_num [q]), fun hr => key _ 127 hr (by norm_num [q])⟩
theorem serve_beside {Q Q' α σ κ : Type} {R : Q → Type} {R' : Q' → Type} (h : κ → (x : Q) → σ → Prog Q' R' (R x × σ))
    (c : Prog Q R α) (k : κ) (s : σ) :
    c.serve (fun x (s : κ × σ) => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (k, s) =
      (fun r => (r.1, k, r.2)) <$> c.serve (h k) s := by
  induction c using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
/-- A layer with no private oracle. -/
def plainLayer {I Q α J G β σ : Type} {R : Q → Type} {RG : G → Type} (first : J → Prog G RG (I × σ))
    (host : (x : Q) → σ → Prog G RG (R x × σ)) (last : α → σ → Prog G RG β) : Layer I R α J RG β :=
  let up {γ : Type} (c : Prog G RG γ) := c.via fun a => call (R := Two RG fun _ : Empty => Unit) (.inl a)
  ⟨σ, Empty, fun _ => Unit, fun _ => .pure (), fun j => up (first j), fun x s => up (host x s), fun a s => up (last a s)⟩
theorem run_plainLayer {I Q α J G β σ : Type} {R : Q → Type} {RG : G → Type} (first : J → Prog G RG (I × σ))
    (host : (x : Q) → σ → Prog G RG (R x × σ)) (last : α → σ → Prog G RG β) (A : I → Prog Q R α) (j : J) :
    (plainLayer first host last).run A j = first j >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2 := by
  unfold plainLayer Layer.run
  simp only [← via_serve, ← via_bind]
  rw [aside, up_keeps, Functor.map_map]
  exact id_map _
theorem aside_beside {Q Q' Z α β σ κ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (h : κ → (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (c : Prog Q R α) (k : κ) (s : σ) (f : α → β) :
    aside ν (c.serve (fun x (s : κ × σ) => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (k, s) >>= fun r => pure (f r.1)) =
      (fun y => f y.1) <$> aside ν (c.serve (h k) s) := by
  rw [serve_beside, bind_map_left, ← aside_map]; rfl
theorem online_run (H E) (g N : ℕ) {p : Setup} (𝒜 : Adversary p) (pk) :
    (onlineLayer H E g N).run (fun _ => 𝒜) pk = toOnline H E g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Coins p))) (funext fun ω => aside_beside Ask.law
    (fun k : Online.Key × Coins p => answer gyre H E (planted gyre H E g N k.1.1.1 k.1.2 askOnline k.2) k.2) 𝒜 (pk, ω) _ (·.2))
/-- A first step, a host and a last step that read the first step's result make a layer. -/
theorem layer_of {I Q α J G β σ κ : Type} {R : Q → Type} {RG : G → Type} (pre : J → Prog G RG κ) (key : κ → I) (s₀ : σ)
    (host : κ → (x : Q) → σ → Prog G RG (R x × σ)) (last : κ → α × σ → Prog G RG β) : ∃ L : Layer I R α J RG β, IsEmpty L.Z ∧ ∀ A,
    L.run A = fun j => pre j >>= fun k => (A (key k)).serve (host k) s₀ >>= last k :=
  ⟨plainLayer (fun j => (fun k => (key k, k, s₀)) <$> pre j) (fun x s => (fun r => (r.1, s.1, r.2)) <$> host s.1 x s.2)
    fun a s => last s.1 (a, s.2), inferInstanceAs (IsEmpty Empty), fun A => funext fun j => by simp only [run_plainLayer, bind_map_left, serve_beside]⟩
theorem staysQuantum : StaysQuantum := fun p H E g N => by
  refine ⟨online_run H E g N, ?_, fun L => ⟨?_, fun τ => ?_⟩⟩
  · intro J G β RG _ L' hz A q d h M caps sends
    let L := (onlineLayer (p := p) H E g N).comp L'
    have one : Law.Pointwise hashes (Sum.elim (fun _ => false) fun _ => true) 1 L.host := fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl (.inl x))) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    obtain ⟨w, s'⟩ := (Lift.lift.2.2.2.2.2.1 _ _ _ _ _ _ _ _ A L hashes (fun _ => false) q d h _
      (Luck.own_comp H E g N L' hz A.shadow sends)).1 1 caps one
    rw [Nat.one_mul] at w
    obtain ⟨b, s''⟩ := Lift.lift.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ (Classical.arbitrary β) w
    have s (j) := (s' j).trans ((s'' j).aside L.ν)
    refine ⟨b, fun j => ?_⟩
    rw [← Hop.run_comp]; exact s j
  · have e (pk) : ∃ f, ∀ B, Online.toStock (.plain H E) L B pk = (B pk).via f := ⟨_, fun _ => rfl⟩
    choose f e using e
    obtain ⟨L', z, h⟩ := layer_of (α := Bytes × Sig) pure id () (fun pk x u => (·, u) <$> f pk x) fun _ r => pure r.1
    refine ⟨L', z, fun B => (h B).trans (funext fun pk => ?_)⟩
    rw [pure_bind, serve_still, bind_map_left, e]; exact bind_pure _
  · have e (a s ans) : ∃ f l, ∀ B, Online.play (.plain H E) false B a s ans =
        (B (a, image a.2 s)).serve (σ := Online.Log) f [] >>= l := ⟨_, _, fun _ => rfl⟩
    choose f l e using e
    have e' (a b) : ∃ ans : Pair → Pair → _, ∀ B, Online.toMlwe (.plain H E) false L B τ a b = sample Stock.key >>= fun s =>
        sample Online.widening >>= fun w => Online.play (.plain H E) false B a s (ans s w) := ⟨_, fun _ => rfl⟩
    choose ans e' using e'
    obtain ⟨L', z, h⟩ := layer_of (fun j : (Rho × Mat) × Vec 6 Fq => sample Stock.key >>= fun s => (j, s, ·) <$> sample Online.widening)
      (fun k => (k.1.1, image k.1.1.2 k.2.1)) [] (fun k => f k.1.1 k.2.1 (ans k.1.1 k.1.2 k.2.1 k.2.2))
      fun k => l k.1.1 k.2.1 (ans k.1.1 k.1.2 k.2.1 k.2.2)
    refine ⟨L', z, fun B => (h B).trans (funext fun j => ?_)⟩
    simp only [Function.uncurry, e', e, LawfulMonad.bind_assoc, bind_map_left]
end Gyre.Engine
