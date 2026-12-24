import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.WalkLaws
import Aggregate.Inner.Statement.GameBase
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields Aggregate.Iop.Inner

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {α β S S' : Type}
  {pre : Mach K → Prop} {ss ts : List (Step K)}

namespace Plays

theorem mono {p : T R α} {t : Prot S} {pre' out out'} (h : Plays X σ p t ss pre out)
    (h1 : σ (stmt 0) = 1 → ∀ m, pre' m → pre m)
    (h2 : σ (stmt 0) = 1 → ∀ m a s m', pre' m → out a s m' → out' a s m') :
    Plays X σ p t ss pre' out' :=
  monoT h fun e _ _ _ h hp => (h (h1 e _ hp)).imp fun _ x => ⟨x.1, h2 e _ _ _ _ hp x.2⟩

theorem congr {p : T R α} {t t' : Prot S} {ss' out} (h : Plays X σ p t ss pre out) (ht : t = t')
    (hs : ss = ss') : Plays X σ p t' ss' pre out := ht ▸ hs ▸ h

theorem ret {a : α} {s : S} {out : α → S → Mach K → Prop}
    (h : σ (stmt 0) = 1 → ∀ m, pre m → out a s m) : Plays X σ (pure a) (Prot.ret s) [] pre out :=
  monoT (pureT a) fun e _ _ _ x hp => by
    obtain ⟨rfl, rfl⟩ := x; exact ⟨s, .ret _ _, h e _ hp⟩

theorem step {ι : Type} [Nonempty ι] {p : T R α} {f : α → T R β} {Φ} {t : Prot S} {out}
    {t' : α → ι → Prot S} {mid : α → ι → Mach K → Prop} (hp : SpecT X σ p Φ)
    (hf : ∀ a x, Plays X σ (f a) (t' a x) ts (mid a x) out)
    (run : σ (stmt 0) = 1 → ∀ m a m₁, pre m → Φ m a m₁ → ∃ x, mid a x m₁ ∧
      ∀ s m', Runs X (t' a x) ts m₁ s m' → Runs X t ss m s m') :
    Plays X σ (p >>= f) t ss pre out := by
  have all : ∀ a, SpecT X σ (f a) fun m b m' =>
      ∀ x, mid a x m → ∃ s, Runs X (t' a x) ts m s m' ∧ out b s m' := fun a u s g =>
    ⟨(hf a (Classical.arbitrary ι) u s g).1, fun x => (hf a x u s g).2⟩
  refine monoT (bindT hp all) ?_
  rintro e m b m' ⟨a, m₁, h1, h2⟩ hpre
  obtain ⟨x, hx, hr⟩ := run e m a m₁ hpre h1
  exact (h2 x hx).imp fun s y => ⟨hr _ _ y.1, y.2⟩

theorem lift {p : M R α} {f : α → T R β} {Φ} {t : Prot S} {out} (hp : Spec X σ p Φ)
    (hf : ∀ a, Plays X σ (f a) t ss (fun m => pre m ∧ Φ a) out) :
    Plays X σ (Transcript.lift p >>= f) t ss pre out :=
  step (ι := Unit) (liftT hp) (fun a _ => hf a) fun _ _ _ _ h x =>
    ⟨(), by rw [x.2]; exact ⟨h, x.1⟩, fun _ _ r => x.2 ▸ r⟩

theorem bind [Nonempty S] {p : T R α} {f : α → T R β} {t : Prot S} {g : S → Prot S'} {mid out}
    (hp : Plays X σ p t ss pre mid) (hf : ∀ a s, Plays X σ (f a) (g s) ts (mid a s) out) :
    Plays X σ (p >>= f) (t.bind g) (ss ++ ts) pre out :=
  step hp hf fun _ _ _ _ h x => (x h).imp fun _ y => ⟨y.2, fun _ _ r => y.1.bind r⟩

theorem check_late {p : T R α} {t : Prot S} {out : α → S → Mach K → Prop} {b : Prop} [Decidable b]
    (h : Plays X σ p t ss pre fun a s m => out a s m ∧ b) : Plays X σ p (Prot.check b t) ss pre out :=
  monoT h fun _ _ _ _ x hp => (x hp).imp fun _ y => ⟨y.1.check y.2.2, y.2.1⟩

theorem read (H : Steps X σ) {P : Prop} {M : Type} {n} {parse : (ℕ → E) → M} {k : M → Prot S}
    {f : List (Lc R) → T R β} {out}
    (hf : ∀ l, Plays X σ (f l) (k (parse (pv φ σ (ofList l)))) ss (fun _ => P ∧ l.length = n) out) :
    Plays X σ (readEs X.O n >>= f) (.send M k) (msgE X φ n false parse :: ss) (fun _ => P) out :=
  step (ι := Unit) (t_readEs H n) (fun l _ => hf l) fun _ _ _ _ h x =>
    ⟨(), ⟨h, x.1⟩, fun _ _ r => x.2.runs x.1 r⟩

theorem draw (H : Steps X σ) {P : Prop} {C : Type} {μ n} {parse : (ℕ → E) → C} {k : C → Prot S}
    {f : List (Lc R) → T R β} {out}
    (hf : ∀ l, Plays X σ (f l) (k (parse (pv φ σ (ofList l)))) ss (fun _ => P ∧ l.length = n) out) :
    Plays X σ (chals X.O n >>= f) (.chal C μ k) (drawE X φ n parse :: ss) (fun _ => P) out :=
  step (ι := Unit) (t_chals H n) (fun l _ => hf l) fun _ _ _ _ h x =>
    ⟨(), ⟨h, x.1⟩, fun _ _ r => x.2.runs x.1 r⟩

theorem draw1 (H : Steps X σ) {P : Prop} {μ} {k : E → Prot S} {f : Lc R → T R β} {out}
    (hf : ∀ a, Plays X σ (f a) (k (val φ σ a)) ss (fun _ => P) out) :
    Plays X σ (Transcript.chal X.O >>= f) (.chal E μ k) (drawE X φ 1 first :: ss) (fun _ => P) out :=
  step (ι := Unit) (t_chal H) (fun a _ => hf a) fun _ _ _ _ h x =>
    ⟨(), h, fun _ _ r => x.runs rfl r⟩

theorem more (H : Steps X σ) {t : Prot S} {f : Lc R → T R β} {out}
    (hf : ∀ a, Plays X σ (f a) t ss
      (fun _ => ∃ m, pre m ∧ val φ σ a = first (elems X φ (ahead X [4] m))) out) :
    Plays X σ (Transcript.chal X.O >>= f) t (.more 4 :: ss) pre out :=
  step (ι := Unit) (t_chal H) (fun a _ => hf a) fun _ m a _ h x => by
    cases x with
    | cons e he hs ha hd =>
      cases hd
      exact ⟨(), ⟨m, h, by rw [ahead_one hs]; simp [first, elems, val, ha, ← he]⟩, fun _ _ r => .more hs r⟩

end Plays

noncomputable def groundE (X : Model K R) (φ : R →ₐ[K] E) {C : Type} (g n : ℕ)
    (parse : (ℕ → E) → C) : List (Step K) :=
  groundSteps X g (List.replicate n 4) fun ws => parse (elems X φ ws)

theorem Draws.ground (N : Named X φ) {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    {parse : (ℕ → E) → C} {g n l m m₁ m₂ s m'} (hg : if g = 0 then m₁ = m else Mach.Grinds X g m m₁)
    (h : Draws X σ m₁ l m₂) (hn : l.length = n)
    (hk : Runs X (k (parse (pv φ σ (ofList l)))) ss m₂ s m') :
    Runs X (Iop.ground g C k) (groundE X φ g n parse ++ ss) m s m' := by
  obtain ⟨ws, hl, h1, hv⟩ := h.words (φ := φ)
  subst hn
  exact Runs.ground N hg h1 (by simp [hl, mul_comm]) (by rwa [hv])

section
variable {R : Type} [Field R] [Algebra Fields.K R] {X : Model Fields.K R} {φ : R →ₐ[Fields.K] E4}
  {σ : ℕ → Fields.K}

variable (X φ) in
noncomputable def sampleSteps (n : ℕ) : List (Step Fields.K) :=
  [drawE X φ n (vec n), msgE X φ 1 false first]

theorem runs_sampled (g : Inner.Group) (o : E4) {m m₁ m' l v} (hd : Draws X σ m l m₁)
    (hl : l.length = g.logMsg + 6 + (g.kappa - 1)) (hr : Reads X σ m₁ [v] m') :
    Runs X (InnerGame.sampled g o) (sampleSteps X φ (g.logMsg + 6 + (g.kappa - 1))) m
      (sample g o (pv φ σ (ofList l)) (val φ σ v)) m' :=
  hd.runs hl (hr.runs rfl (runs_ret (by rw [point_vec hl]; rfl)))

end

end Aggregate.Iop.Fidelity.Walk
