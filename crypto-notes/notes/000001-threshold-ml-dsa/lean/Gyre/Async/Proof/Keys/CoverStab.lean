import Gyre.Async.Proof.Fallback.CoverSettle
import Gyre.Async.Statement.Game.Simulator
open Gyre.Async.Circuit Gyre.Async.Fallback Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Base.Cover Gyre.Async.Base.CoverRun Classical Filter
variable {ι α β γ : Type} {l : Filter ι}
variable {H : Bytes → Common.Out}

theorem serve_serve {Q Q' Q'' σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (h₁ : (x : Q) → σ₁ → Coin.Prog Q' R' (R x × σ₁)) (h₂ : (x : Q') → σ₂ → Coin.Prog Q'' R'' (R' x × σ₂)) :
    ∀ (p : Coin.Prog Q R α) (s₁ : σ₁) (s₂ : σ₂), (p.serve h₁ s₁).serve h₂ s₂ =
      (p.serve (fun x s => (h₁ x s.1).serve h₂ s.2 >>= fun r => pure (r.1.1, (r.1.2, r.2))) (s₁, s₂)) >>=
        fun r => pure ((r.1, r.2.1), r.2.2)
  | .ret a, s₁, s₂ => rfl
  | .coin n k, s₁, s₂ => congrArg (Prog.coin n) (funext fun i => serve_serve h₁ h₂ (k i) s₁ s₂)
  | .ask x k, s₁, s₂ => by
    show ((h₁ x s₁ >>= fun r => (k r.1).serve h₁ r.2).serve h₂ s₂) =
      ((((h₁ x s₁).serve h₂ s₂ >>= fun r => pure (r.1.1, (r.1.2, r.2))) >>= fun r => (k r.1).serve _ r.2) >>= _)
    rw [serve_bind, bind_assoc, bind_assoc]
    refine congrArg _ (funext fun r => ?_)
    exact serve_serve h₁ h₂ (k r.1.1) r.1.2 r.2

def ServesK (l : Filter ι) (𝒮 : ι → User) : Prop :=
  ∀ (σ : Type) u (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) s, Stab l fun S => (𝒮 S u).serve h s

theorem world_stab {𝒮 : ι → User} (h : ServesK l 𝒮) (mix : Mix) (Ex : Game.Rho → Arith.Mat) (test : Test) (B : Com) :
    Stab l fun S => world mix Ex (𝒮 S) test B := by
  unfold world
  exact (Stab.const _).bind fun x => (h _ _ _ _).bind fun _ => .const _

def ServesS (l : Filter ι) (𝒮 : ι → Attacker) : Prop := ∀ rho A t ws (σ : Type)
  (h : (x : Arith.Call) → σ → Coin.P (x.Reply × σ)) s, Stab l fun S => (𝒮 S rho A t ws).serve h s

theorem routed_serves {𝒮 : ι → User} (h : ServesK l 𝒮) (Ex : Game.Rho → Arith.Mat) (i : ℕ) : ServesS l fun S => routed Ex (𝒮 S) i := by
  intro rho A t ws σ hh s
  unfold routed
  simp only [serve_unif, serve_fst]
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => (Stab.const _).bind fun ω => ?_
  refine Stab.bind ?_ fun _ => .const _
  simp only [serve_serve]
  exact (h _ _ _ _).bind fun _ => .const _

theorem Stab.prH (H : Bytes → Common.Out) {f : ι → Coin.P Bool} (hf : Stab l f) : Settled l fun S => PrH H (f S) := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨PrH H g, hg.mono fun S e => ?_⟩
  have := e pure fun x => some (H x)
  simp only [bind_pure] at this
  simp only [PrH, this]

theorem toHide_settled {𝒮 : ι → User} (h : ServesK l 𝒮) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (test : Test) (j : ℕ) :
    Settled l fun S => hides H (toHide Ex (𝒮 S) test j) :=
  .op (fun a b => a - b) (Stab.prH H ((Stab.const _).bind fun B => (Stab.const _).bind fun _ => world_stab h _ Ex test B))
    (Stab.prH H ((Stab.const _).bind fun B => (Stab.const _).bind fun _ => world_stab h _ Ex test B))

theorem keyed_settled {ℬ : ι → Attacker} (h : ServesS l ℬ) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) :
    Settled l fun S => PrH H (keyed wins Ex (ℬ S)) := by
  refine Stab.prH H ?_
  unfold keyed play
  exact (Stab.const _).bind fun _ => (Stab.const _).bind fun _ => (Stab.const _).bind fun _ =>
    Stab.bind ((Stab.const _).bind fun _ => h _ _ _ _ _ _ _) fun _ => .const _

variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (𝒜 : Adv L) (Ex : Game.Rho → Arith.Mat)
theorem cost_settled {s : ι → Game.Inputs L} (h : ServesK l fun S => p.sim H (s S) 𝒜) (test : Test) (q a : ℕ) :
    Settled l fun S => p.cost H Ex (s S) 𝒜 test q a := by
  unfold Setup.cost
  exact (Settled.const _).add (.sum _ fun j => toHide_settled h H Ex test j)
theorem bound_settled {s : ι → Game.Inputs L} (h : ServesK l fun S => p.sim H (s S) 𝒜) :
    Settled l fun S => p.bound H Ex (s S) 𝒜 := by
  unfold Setup.bound
  exact .sum _ fun i => keyed_settled (routed_serves h Ex i) H Ex

theorem Stab.congr {f g : ι → Coin.P α} (h : ∀ᶠ S in l, Eqv (f S) (g S)) (hg : Stab l g) : Stab l f := by
  obtain ⟨z, hz⟩ := hg
  exact ⟨z, by filter_upwards [h, hz] with S e1 e2; exact e1.trans e2⟩
section Five
variable {X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ Y₅ : Type}
abbrev Five (X₁ X₂ X₃ X₄ X₅ : Type) := X₁ ⊕ X₂ ⊕ X₃ ⊕ X₄ ⊕ X₅
abbrev Five.Ans (Y₁ Y₂ Y₃ Y₄ Y₅ : Type) : Five X₁ X₂ X₃ X₄ X₅ → Type
  | .inl _ => Y₁ | .inr (.inl _) => Y₂ | .inr (.inr (.inl _)) => Y₃ | .inr (.inr (.inr (.inl _))) => Y₄
  | .inr (.inr (.inr (.inr _))) => Y₅
def Five.pack (a : X₁ → Y₁) (b : X₂ → Y₂) (c : X₃ → Y₃) (d : X₄ → Y₄) (e : X₅ → Y₅) :
    (i : Five X₁ X₂ X₃ X₄ X₅) → Five.Ans Y₁ Y₂ Y₃ Y₄ Y₅ i
  | .inl x => a x | .inr (.inl x) => b x | .inr (.inr (.inl x)) => c x | .inr (.inr (.inr (.inl x))) => d x
  | .inr (.inr (.inr (.inr x))) => e x
def Reads₅ (Q : (X₁ → Y₁) → (X₂ → Y₂) → (X₃ → Y₃) → (X₄ → Y₄) → (X₅ → Y₅) → β) : Prop :=
  ∀ (T : Type) (m : Filter T) (t₀ : T) (a : T → X₁ → Y₁) (b : T → X₂ → Y₂) (c : T → X₃ → Y₃) (d : T → X₄ → Y₄)
    (e : T → X₅ → Y₅), (∀ x, Loc m t₀ fun t => a t x) → (∀ x, Loc m t₀ fun t => b t x) → (∀ x, Loc m t₀ fun t => c t x) →
    (∀ x, Loc m t₀ fun t => d t x) → (∀ x, Loc m t₀ fun t => e t x) → Loc m t₀ fun t => Q (a t) (b t) (c t) (d t) (e t)
variable [Finite Y₁] [Finite Y₂] [Finite Y₃] [Finite Y₄] [Finite Y₅]
theorem uniform₅ {Q : (X₁ → Y₁) → (X₂ → Y₂) → (X₃ → Y₃) → (X₄ → Y₄) → (X₅ → Y₅) → β} (h : Reads₅ Q) :
    ∃ (S₁ : Finset X₁) (S₂ : Finset X₂) (S₃ : Finset X₃) (S₄ : Finset X₄) (S₅ : Finset X₅),
      ∀ a a' b b' c c' d d' e e', (∀ x ∈ S₁, a' x = a x) → (∀ x ∈ S₂, b' x = b x) → (∀ x ∈ S₃, c' x = c x) →
        (∀ x ∈ S₄, d' x = d x) → (∀ x ∈ S₅, e' x = e x) → Q a' b' c' d' e' = Q a b c d e := by
  have _ (i : Five X₁ X₂ X₃ X₄ X₅) : Finite (Five.Ans Y₁ Y₂ Y₃ Y₄ Y₅ i) := by
    rcases i with _ | _ | _ | _ | _ <;> assumption
  obtain ⟨S, hS⟩ := uniform (X := Five.Ans (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄) (X₅ := X₅) Y₁ Y₂ Y₃ Y₄ Y₅)
    (f := fun z => Q (fun x => z (.inl x)) (fun x => z (.inr (.inl x))) (fun x => z (.inr (.inr (.inl x))))
      (fun x => z (.inr (.inr (.inr (.inl x))))) fun x => z (.inr (.inr (.inr (.inr x)))))
    fun z₀ => h _ _ z₀ _ _ _ _ _ (fun _ => read_near z₀ _) (fun _ => read_near z₀ _) (fun _ => read_near z₀ _)
      (fun _ => read_near z₀ _) fun _ => read_near z₀ _
  have part {X : Type} (e : X → Five X₁ X₂ X₃ X₄ X₅) (he : Function.Injective e) : ∃ S' : Finset X, ∀ x, e x ∈ S → x ∈ S' :=
    ⟨S.preimage e he.injOn, fun x hx => Finset.mem_preimage.2 hx⟩
  obtain ⟨S₁, m₁⟩ := part .inl fun _ _ e => by cases e; rfl
  obtain ⟨S₂, m₂⟩ := part (fun x => .inr (.inl x)) fun _ _ e => by cases e; rfl
  obtain ⟨S₃, m₃⟩ := part (fun x => .inr (.inr (.inl x))) fun _ _ e => by cases e; rfl
  obtain ⟨S₄, m₄⟩ := part (fun x => .inr (.inr (.inr (.inl x)))) fun _ _ e => by cases e; rfl
  obtain ⟨S₅, m₅⟩ := part (fun x => .inr (.inr (.inr (.inr x)))) fun _ _ e => by cases e; rfl
  refine ⟨S₁, S₂, S₃, S₄, S₅, fun a a' b b' c c' d d' e e' e₁ e₂ e₃ e₄ e₅ =>
    hS (Five.pack a' b' c' d' e') (Five.pack a b c d e) fun i hi => ?_⟩
  rcases i with x | x | x | x | x
  exacts [e₁ x (m₁ x hi), e₂ x (m₂ x hi), e₃ x (m₃ x hi), e₄ x (m₄ x hi), e₅ x (m₅ x hi)]
theorem drawn₅ [Zero Y₁] [Zero Y₂] [Zero Y₃] [Zero Y₄] [Zero Y₅]
    {s₁ : ι → Finset X₁} {s₂ : ι → Finset X₂} {s₃ : ι → Finset X₃} {s₄ : ι → Finset X₄} {s₅ : ι → Finset X₅}
    (h₁ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₁ S) (h₂ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₂ S) (h₃ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₃ S)
    (h₄ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₄ S) (h₅ : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ s₅ S)
    {Q : (X₁ → Y₁) → (X₂ → Y₂) → (X₃ → Y₃) → (X₄ → Y₄) → (X₅ → Y₅) → Coin.P α} (h : Reads₅ Q) :
    Stab l fun S => U (s₁ S → Y₁) >>= fun a => U (s₂ S → Y₂) >>= fun b => U (s₃ S → Y₃) >>= fun c =>
      U (s₄ S → Y₄) >>= fun d => U (s₅ S → Y₅) >>= fun e =>
        Q (table (s₁ S) a) (table (s₂ S) b) (table (s₃ S) c) (table (s₄ S) d) (table (s₅ S) e) := by
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ h
  have r {X Y : Type} (S : Finset X) (a : X → Y) : ∀ x ∈ S, a x = a x := fun _ _ => rfl
  refine Stab.congr ?_ (Cover.drawn₄ h₁ h₂ h₃ h₄
    (Q := fun a b c d => U (S₅ → Y₅) >>= fun e => Q a b c d (table S₅ e)) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => congrArg _ (funext fun _ => hQ _ _ _ _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ (r _ _)))
  filter_upwards [h₅ S₅] with S e₅
  exact Eqv.bind_right fun a _ => Eqv.bind_right fun b _ => Eqv.bind_right fun c _ => Eqv.bind_right fun d _ =>
    drawn_eqv (Q := fun e => Q _ _ _ _ e) e₅ fun e e' x => hQ _ _ _ _ _ _ _ _ _ _ (r _ _) (r _ _) (r _ _) (r _ _) x
end Five

structure Calls (p : Game.Setup L) (H : Bytes → Common.Out) : Prop where
  reply : ∀ u x σ, Reads₅ fun τ υ (ς : SaltName (V L) → ℕ) π (_ : Unit → Unit) => p.reply H τ υ ς ((p.game u H τ υ π).step .none) x σ
  keys : ∀ u σ, Reads₅ fun τ υ (_ : SaltName (V L) → ℕ) π (_ : Unit → Unit) => p.keysIn u (p.game u H τ υ π) σ
  answer : ∀ u (σ : Type) (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) x m s,
    Reads₅ fun τ τ' υ (ς : SaltName (V L) → ℕ) π => (p.answer u H τ τ' υ ς π x m).serve h s
variable {p}
section Runs
variable {T σ : Type} {m : Filter T} {t₀ : T}
theorem twice_loc {Q Q' ρ : Type} {R : Q → Type} {R' : Q' → Type} {g : T → (x : Q) → ρ → Coin.Prog Q' R' (R x × ρ)}
    (h : (x : Q') → σ → Coin.P (R' x × σ)) (hg : ∀ x r s, Loc m t₀ fun t => (g t x r).serve h s) :
    ∀ (a : Coin.Prog Q R α) (r : ρ) (s : σ), Loc m t₀ fun t => (a.serve (g t) r).serve h s
  | .ret _, _, _ => .const _
  | .coin n f, r, s => (Loc.pi fun i => twice_loc h hg (f i) r s).comp (Prog.coin n)
  | .ask x f, r, s => by
    simp only [serve_ask, serve_bind]
    exact bind_loc' (hg x r s) fun z => twice_loc h hg (f z.1.1) z.1.2 z.2
end Runs
theorem sim_reads (hc : Calls p H) (u) (σ : Type) (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply α)
    (r : Rec L) (s : σ) : Reads₅ fun τ τ' υ (ς : SaltName (V L) → Fin (2 ^ 256)) π =>
      (a.serve (p.answer u H τ τ' υ (fun x => (ς x).val) π) r).serve h s :=
  fun T m t₀ a' b c d e h₁ h₂ h₃ h₄ h₅ => twice_loc h (fun x r s =>
    hc.answer u σ h x r s T m t₀ a' b c (fun t x => (d t x).val) e h₁ h₂ h₃ (fun x => (h₄ x).comp Fin.val) h₅) a r s
structure Grows (l : Filter ι) (s : ι → Game.Inputs L) : Prop where
  (h : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ (s S).1.1) (m : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ (s S).1.2.1) (r : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ (s S).1.2.2)
  (p : ∀ S₀, ∀ᶠ S in l, S₀ ⊆ (s S).2)
theorem grows : Grows (atTop : Filter (Game.Inputs L)) id :=
  ⟨fun S₀ => (eventually_ge_atTop ((S₀, ∅, ∅), ∅)).mono fun _ h => h.1.1,
    fun S₀ => (eventually_ge_atTop ((∅, S₀, ∅), ∅)).mono fun _ h => h.1.2.1,
    fun S₀ => (eventually_ge_atTop ((∅, ∅, S₀), ∅)).mono fun _ h => h.1.2.2,
    fun S₀ => (eventually_ge_atTop ((∅, ∅, ∅), S₀)).mono fun _ h => h.2⟩
theorem sim_serves (hc : Calls p H) {s : ι → Game.Inputs L} (hs : Grows l s) : ServesK l fun S => p.sim H (s S) 𝒜 := by
  intro σ u h st
  unfold Setup.sim
  simp only [serve_unif, serve_fst]
  exact drawn₅ hs.h hs.h hs.m hs.r hs.p (Q := fun τ τ' υ (ς : SaltName (V L) → Fin (2 ^ 256)) π =>
    ((𝒜 u).serve (p.answer u H (inField sidOf τ) (inField sidOf τ') (inField (·.s) υ) (fun x => (ς x).val) π) _).serve h st >>=
      fun r => (pure (r.1.1, r.2) : Coin.P _))
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (sim_reads hc u σ h _ _ st T m t₀ (fun t => inField sidOf (a t))
      (fun t => inField sidOf (b t)) (fun t => inField (·.s) (c t)) d e
      (fun x => (h₁ x).comp (fun v c' => (onto L (degree (sidOf x).committee) (v c') : L)))
      (fun x => (h₂ x).comp (fun v c' => (onto L (degree (sidOf x).committee) (v c') : L)))
      (fun x => (h₃ x).comp (fun v c' => (onto L (degree x.s.committee) (v c') : L))) h₄ h₅) fun _ => .const _
theorem real_stab (hc : Calls p H) {s : ι → Game.Inputs L} (hs : Grows l s) : Stab l fun S => p.real H Ex (s S) 𝒜 forged := by
  unfold Setup.real Setup.run
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (p.reply H (inField sidOf τ) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (inField sidOf τ) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => forged (fun x => pure (H x)) (p.keysIn u (p.game u H (inField sidOf τ) (inField (·.s) υ) π) r.2) r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => hc.reply u x σ T m t₀
      (fun t => inField sidOf (a t)) (fun t => inField (·.s) (b t))
      (fun t x => (c t x).val) d e (fun x => (h₁ x).comp (fun v c' => (onto L (degree (sidOf x).committee) (v c') : L)))
          (fun x => (h₂ x).comp (fun v c' => (onto L (degree x.s.committee) (v c') : L))) (fun x => (h₃ x).comp Fin.val) h₄ h₅) _ _) fun r =>
      (hc.keys u r.2 T m t₀ (fun t => inField sidOf (a t)) (fun t => inField (·.s) (b t)) (fun t x => (c t x).val) d e
          (fun x => (h₁ x).comp (fun v c' => (onto L (degree (sidOf x).committee) (v c') : L)))
          (fun x => (h₂ x).comp (fun v c' => (onto L (degree x.s.committee) (v c') : L))) (fun x => (h₃ x).comp Fin.val) h₄ h₅).comp
        fun ks => forged (fun x => pure (H x)) ks r.1
  exact Cover.drawn₄ hs.h hs.m hs.r hs.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl

theorem settles_of (hc : ∀ (p : Game.Setup L) H, Calls p H) : Settles L := fun p H Ex 𝒜 q a => by
  obtain ⟨x, hx⟩ := (real_stab 𝒜 Ex (hc p H) grows).pr
  obtain ⟨y, hy⟩ := cost_settled p 𝒜 Ex (sim_serves 𝒜 (hc p H) grows) forged q a
  obtain ⟨z, hz⟩ := bound_settled p 𝒜 Ex (sim_serves 𝒜 (hc p H) grows)
  exact ⟨x, y, z, hx.and (hy.and hz)⟩
end Gyre.Async.Coupling.Cover
