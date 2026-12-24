import Gyre.Engine.Statement.StrongQuantum
import Gyre.Engine.Proof.StrongTop
import Gyre.Engine.Proof.LuckQuantum
/-! # The strong form from the rule Search, and for quantum adversaries -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Gyre.Circuit Classical Finset Quantum

theorem byRule : ByRule := fun p H E 𝒜 NG N a e ok he ha rule => by
  have h1 : BelowReleased H E 𝒜 NG N e := (toLate thetaExists step_parts_twin stepRelease stepOther 𝒜 NG N ok).trans
    (add_le_add (le_of_eq (by simp only [late_released])) (luckRule gyre H E coinFew ok 𝒜 he ha rule))
  refine ⟨h1, fun L hL => h1.trans (add_le_add_left ?_ _)⟩
  refine (sum_le_sum fun g _ => Online.Released.unforgeable H E N L _ (starts H E g N 𝒜) hL).trans_eq ?_
  exact sum_shift _ _ _ _ _ _
theorem againstQuantum : AgainstQuantum := fun p H E A NG N a q d k ok caps ha => by
  have l := luck_nonneg p
  refine byRule p H E _ NG N a _ ok (by positivity) ha fun W X Z Y V Γ ε' R o m f => ?_
  refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.N * a) (luck p) W X Z Y V Γ ε' R o m f).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (roots_le (by positivity) (by positivity)).trans_eq ?_
  push_cast; ring
/-- Under a layer with no private oracle, both layers together make few calls of oracles. -/
theorem own_comp {p : Setup} (H : Bytes → Out) (E : Rho → Mat) {J G β : Type} {RG : G → Type} (g N : ℕ) (L' : Outer H E J RG β) (e : IsEmpty L'.Z)
    (A : Unit → Adversary p) {M : ℕ} (hM : Sends hashes A M) : ((releasedLayer (p := p) H E g N).comp L').Own hashes
      (Sum.elim (fun _ => false) fun _ => true) A (perMove p * (M + 2)) := by
  have right0 {γ : Type} (c : Prog (G ⊕ L'.Z) (Two RG L'.V) γ) : (right (V₀ := Ask.Reply (p := p)) c).Calls
      (Sum.elim (fun _ => false) fun _ => true) 0 := by
    induction c with
    | ret a => trivial
    | draw q k ih => exact ih
    | ask y k ih => rcases y with y | z; exacts [⟨le_rfl, ih⟩, (e.false z).elim]
  have inner {γ : Type} {c} {m : ℕ} (h : Prog.Calls Sum.isRight c m) (s) : (Prog.serve (α := γ) (L'.inner (Ask.Reply (p := p))) c s).Calls
      (Sum.elim (fun _ => false) fun _ => true) (1 * m) :=
    Prog.Calls.serve (by rintro (y | z) s; exacts [right0 _, ⟨le_rfl, fun _ => trivial⟩]) h s
  refine (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) _ ⟨fun i => ?_, fun x s hx _ => ?_, fun a s _ => ?_⟩
  · exact Law.calls_iff.1 ((right0 _).bind_le (fun _ => .map (inner (m := 0) (.map (.sample _ _)) _)) (Nat.zero_le _)).law
  · exact Law.calls_iff.1 (Prog.Calls.map ((inner (.map (Luck.answer_asks H E _ _ x _ hx)) _).mono (by simp))).law
  · exact ((inner (m := 0) (.pure _ _) _).bind_le (fun _ => right0 _) (Nat.zero_le _)).law
theorem released_run (H E) (g N : ℕ) {p : Setup} (𝒜 : Adversary p) (pk) :
    (releasedLayer H E g N).run (fun _ => 𝒜) pk = toReleased H E g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Coins p))) (funext fun ω => aside_beside Ask.law
    (fun k : Online.Key × Coins p => answer gyre H E (late H E g N k.1 k.2) k.2) 𝒜 (pk, ω) _ (·.2))
theorem staysQuantum : StaysQuantum := fun p H E g N => by
  refine ⟨released_run H E g N, ?_, fun L => ?_⟩
  · intro J G β RG _ L' hz A q d h M caps sends
    let L := (releasedLayer (p := p) H E g N).comp L'
    have one : Law.Pointwise hashes (Sum.elim (fun _ => false) fun _ => true) 1 L.host := fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl (.inl x))) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    obtain ⟨w, s'⟩ := (Lift.lift.2.2.2.2.2.1 _ _ _ _ _ _ _ _ A L hashes (fun _ => false) q d h _
      (own_comp H E g N L' hz A.shadow sends)).1 1 caps one
    rw [Nat.one_mul] at w
    obtain ⟨b, s''⟩ := Lift.lift.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ (Classical.arbitrary β) w
    have s (j) := (s' j).trans ((s'' j).aside L.ν)
    refine ⟨b, fun j => ?_⟩
    rw [← Hop.run_comp]; exact s j
  · intro W
    have e₀ : ∃ k, ∀ B pk, Online.Released.toOnline W B pk = Prod.fst <$> (B pk).serve (σ := List Online.Shown) k [] :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨k, e₀⟩ := e₀
    refine ⟨?_, fun τ => ⟨?_, ?_⟩⟩
    · have e (pk) : ∃ f, ∀ B, Online.toStock W L B pk = (B pk).via f := ⟨_, fun _ => rfl⟩
      choose f e using e
      obtain ⟨L', z, h⟩ := layer_of (α := Bytes × Sig) pure id [] (fun pk x u => (k x u).via (f pk)) fun _ r => pure r.1
      refine ⟨L', z, fun B => (h B).trans (funext fun pk => ?_)⟩
      rw [pure_bind, e]
      refine Eq.trans ?_ (congrArg (Prog.via (f pk)) (e₀ B pk)).symm
      rw [via_map, via_serve]; rfl
    · have e (a s ans) : ∃ f l, ∀ B, Online.play W true B a s ans =
          (B (a, image a.2 s)).serve (σ := Online.Log) f [] >>= l := ⟨_, _, fun _ => rfl⟩
      choose f l e using e
      have e' (a b) : ∃ ans : Pair → Pair → _, ∀ B, Online.toMlwe W true L B τ a b = sample Stock.key >>= fun s =>
          sample Online.widening >>= fun w => Online.play W true B a s (ans s w) := ⟨_, fun _ => rfl⟩
      choose ans e' using e'
      obtain ⟨L', z, h⟩ := layer_of (α := Bytes × Sig)
        (fun j : (Rho × Mat) × Vec 6 Fq => sample Stock.key >>= fun s => (j, s, ·) <$> sample Online.widening)
        (fun c => (c.1.1, image c.1.1.2 c.2.1)) (([], []) : List Online.Shown × Online.Log)
        (fun c x u => (fun y => (y.1.1, y.1.2, y.2)) <$> (k x u.1).serve (f c.1.1 c.2.1 (ans c.1.1 c.1.2 c.2.1 c.2.2)) u.2)
        fun c r => l c.1.1 c.2.1 (ans c.1.1 c.1.2 c.2.1 c.2.2) (r.1, r.2.2)
      refine ⟨L', z, fun B => (h B).trans (funext fun j => ?_)⟩
      simp only [Function.uncurry, e', e, e₀, LawfulMonad.bind_assoc, bind_map_left, Common.serve_map, serve_serve_pair]
    · have e (a b) : ∃ (f : Pair → Pair → _) (l : Pair → Pair → _), ∀ B, Online.Released.toSearch W B τ a b =
          sample Stock.key >>= fun s => sample Online.widening >>= fun w =>
            (B (a, image a.2 s)).serve (σ := List Online.Released.Entry) (f s w) [] >>= l s w := ⟨_, _, fun _ => rfl⟩
      choose f l e using e
      obtain ⟨L', z, h⟩ := layer_of (α := Bytes × Sig)
        (fun j : (Rho × Mat) × Vec 6 Fq => sample Stock.key >>= fun s => (j, s, ·) <$> sample Online.widening)
        (fun c => (c.1.1, image c.1.1.2 c.2.1)) [] (fun c => f c.1.1 c.1.2 c.2.1 c.2.2) fun c => l c.1.1 c.1.2 c.2.1 c.2.2
      refine ⟨L', z, fun B => (h B).trans (funext fun j => ?_)⟩
      simp only [Function.uncurry, e, LawfulMonad.bind_assoc, bind_map_left]
end Gyre.Engine.Strong
