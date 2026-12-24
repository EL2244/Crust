import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Lifted
/-! # The adversary under the code above ML-KEM: its law and its counts -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Lifting
open Classical Common Function Common.Hop Shared.Games Moulin.Proof
open Common (Game)
open MoulinHelped.Adaptive.OnBytes.Linking (Rg.reads)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β Z τ : Type} {V : Z → Type} {U : Upper G α} (h : (x : RingCall G) → τ → Prog Z V (x.Reply × τ))

/-- The game's host, and the answers of the environment. -/
def joint (U : Upper G α) : (y : RingCall G ⊕ Side U) → τ → Prog (U.Z ⊕ Z) (Two U.V V) (Two RingCall.Reply (Side.Reply U) y × τ)
  | .inl x, t => second (h x t) | .inr y, t => (·, t) <$> first' (routine U y)
theorem spread_serve (p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β) (t : τ) :
    (p.via (spread U)).serve (joint h U) t = p.serve (Hop.under U.V h) t := by
  rw [via_then]
  refine congrArg (p.serve · t) (funext fun y => funext fun t => ?_)
  rcases y with x | z
  · exact bind_pure (second (h x t))
  · rfl
theorem plain_serve {f : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {n : ℕ} (u : Law.Plain Sum.isRight f n) (t : τ) :
    f.serve (Hop.under U.V h) t = (·, t) <$> first' (f.via (alone U)) := by
  induction f generalizing n with
  | ret b => rfl
  | draw q k ih => exact u.elim
  | ask y k ih =>
    rcases y with y | z
    · exact absurd u.1 (by simp)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext fun r => ih r (u.2.2 r))
theorem host_serve (sh : Shape U) (x : ByteMove G) (s : U.σ) (t : τ) :
    ((toRing U).host x s).serve (joint h U) t = (U.host x s).serve (Hop.under U.V h) t := by
  by_cases o : x.isOra
  swap
  · exact (congrArg (·.serve (joint h U) t) (host_msg x s o)).trans (spread_serve h _ t)
  by_cases e : ∃ key y, x = .fn (.prf key (label "pair") y)
  · obtain ⟨key, y, rfl⟩ := e
    rw [host_pair, sh.pair]; rfl
  · have ne : ∀ key y, x ≠ .fn (.prf key (label "pair") y) := fun key y q => e ⟨key, y, q⟩
    obtain ⟨f, pl, q⟩ := sh.other x s o ne
    refine (congrArg (·.serve (joint h U) t) (host_other x s o ne)).trans (Eq.trans ?_ (congrArg (·.serve (Hop.under U.V h) t) q).symm)
    refine Eq.trans ?_ (Law.serve_bind (h := Hop.under U.V h) f (fun a => .ret (a, s)) t).symm
    rw [plain_serve h pl, ← routine_other o q]
    rfl
theorem play_nest {I J Q Q₁ Q₂ Y γ δ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {W : Y → Type} (F : Prog Y W (J × τ))
    (K₁ : (x : Q₁) → τ → Prog Y W (R₁ x × τ)) (K₂ : (x : Q₂) → τ → Prog Y W (R₂ x × τ)) (l : γ → τ → Prog Y W δ) (c : Quantum.Code I R α J R₁ γ)
    (f : J → Prog Q₂ R₂ (I × c.σ)) (g : (x : Q) → c.σ → Prog Q₂ R₂ (R x × c.σ)) (e : α → c.σ → Prog Q₂ R₂ γ)
    (hf : ∀ j t, (c.first j).serve K₁ t = (f j).serve K₂ t) (hg : ∀ x s t, (c.host x s).serve K₁ t = (g x s).serve K₂ t)
    (he : ∀ a s t, (c.last a s).serve K₁ t = (e a s).serve K₂ t) (A : I → Prog Q R α) :
    play F K₁ l (c.run A) = play (F >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (f y.1).serve K₂ y.2) (Law.nest g K₂)
      (fun a s => (e a s.1).serve K₂ s.2 >>= fun r => l r.1 r.2) A := by
  have n : Law.nest g K₂ = Law.nest c.host K₁ := by funext x s; unfold Law.nest; rw [hg]
  unfold play Quantum.Code.run
  rw [LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [n, bind_map_left, ← hf]
  refine (congrArg (· >>= _) (Law.serve_bind ..)).trans ((Law.bind_assoc ..).trans (congrArg _ (funext fun u => ?_)))
  rw [Law.serve_serve, bind_map_left]
  refine (congrArg (Prog.bind · _) (Law.serve_bind ..)).trans ((Law.bind_assoc ..).trans (congrArg _ (funext fun w => ?_)))
  rw [he]; rfl
theorem play_eq (sh : Shape U) (f : Prog Z V ((Party G → Bytes) × τ)) (l : Bool → τ → Prog Z V Bool) (A : ByteAdversary G α) :
    play (second f) (joint h U) (fun a t => second (l a t)) ((toRing U).run A) =
      play (second f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (U.first y.1).serve (Hop.under U.V h) y.2) (Law.nest U.host (Hop.under U.V h))
        (fun a s => (U.last a s.1).serve (Hop.under U.V h) s.2 >>= fun r => second (l r.1 r.2)) A := by
  exact play_nest (second f) (joint h U) (Hop.under U.V h) _ (toRing U) U.first U.host U.last (fun _ => spread_serve h _) (host_serve h sh)
    (fun _ _ => spread_serve h _) A
theorem side_law (Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool)
    (p : (Party G → Bytes) → Prog (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool) :
    (side U).law ((plus Γ _).run p ()) = lazy (laws U.ν Γ.ν) (play (second (raise (Γ.first ()))) (joint (fun x s => raise (Γ.host x s)) U)
      (fun a t => second (raise (Γ.last a t))) p) fun _ => none := by
  rw [side, (Quantum.Lift.lift.1.2.2 _ _ _ _ _ (Env.random U.ν) (Side.answer U) () Sum.isRight (fun _ => true) 2).1, law_random, answer_eq,
    serve_unit, ← beside_none]
  refine (lazy_aside U.ν Γ.ν (routine U) _ _ _).trans (congrArg (lazy _ · _) ?_)
  refine (via_play (both (routine U)) ((plus Γ _).first ()) (plus Γ _).host (plus Γ _).last p).trans ?_
  congr 1
  · exact via_via ..
  · funext y s
    rcases y with x | y
    · exact via_via ..
    · rfl
  · funext a s; exact via_via ..
theorem chance_under (sh : Shape U) (Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool) (A : ByteAdversary G α)
    {p : (Party G → Bytes) → Prog (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool} (same : ∀ i, Quantum.Same ((toRing U).run A i) (p i)) :
    Quantum.Textbook.pr ((side U).law ((plus Γ _).run p ())) (· = true) = Γ.chance (U.run A) := by
  have e : Γ.chance (U.run A) = (Game.on Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s)).chance (U.run A) := by
    rw [chance_eq, chance_on]; rfl
  rw [pr_true, side_law, ← lazy_same _ same, play_eq _ sh, e, comp_on, chance_on]
end MoulinHelped.Adaptive.OnBytes.Superposed.Lifting
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Lifting
theorem lifted_of (shape : UpperShape) : Lifted := by
  intro G k α last A q d h M ok c U A₁
  obtain ⟨s₁, s₂, s₃⟩ := shape G k α last ok
  have sh : Shape U := ⟨s₁, s₂⟩
  have own := s₃ A.shadow M c.2
  have serve (a : RingCall G ⊕ Side U → Bool) (h₀ : ∀ y, queried y → a y) (h₁ : ∀ y, a (.inl y) → Linking.Rg.reads y) (h₂ : ∀ z, a (.inr (.inl z)) = false) :=
    (Quantum.Lift.lift.2.2.2.2.1 _ _ _ _ _ _ _ _ A (toRing U) ByteMove.isOra a q d h 0 (calls M) 0 (fun j => by
      obtain ⟨s₀, e⟩ := first_pure k last j
      have u := own j
      show Law.Spends a ((U.first j).via (spread U)) 0 _
      rw [show U.first j = _ from e] at u ⊢
      exact own_of_mine h₁ h₂ u le_rfl) fun r s => calls_spread h₂ (last_inside k last r s)).1 1 c.1 (pointwise h₀)
  have w₁ := serve queried (fun _ => id) (fun y => by cases y <;> simp [queried, Linking.Rg.reads]) fun _ => rfl
  have w₂ := serve counted (by rintro ((_ | _ | _ | _ | _) | _ | _) <;> simp [queried, counted]) (fun y => by cases y <;> simp [counted, Linking.Rg.reads]) fun _ => rfl
  have e : 0 + calls M + 0 + 1 * h = h + calls M := by omega
  have t := Quantum.Lift.lift.2.2.2.2.2.2.1 _ _ _ _ (A.inside (toRing U)) counted (Law.Plain queried · 1) q d (h + calls M) false
    ⟨w₁.1.1, e ▸ w₂.1.2⟩
  exact ⟨t.1, tabled sh, theirs_calls sh own, fun Γ => chance_under sh Γ _ fun i σ g s => (w₁.2 i σ g s).trans (t.2 i σ g s)⟩
end MoulinHelped.Adaptive.OnBytes.Superposed
