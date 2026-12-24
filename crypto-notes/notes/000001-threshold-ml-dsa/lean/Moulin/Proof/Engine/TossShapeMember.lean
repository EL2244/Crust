import Moulin.Proof.Engine.TossPlan
open Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {β γ : Type} {old : Prop} {n : ℕ} {left : Set Echo}

inductive Shp (old : Prop) (post : β → ℕ → Set Echo → Prop) : ℕ → Set Echo → PartyProg G β → Prop
  | ret {a : β} {n left} : post a n left → Shp old post n left (.ret a)
  | coin {m : ℕ} {k : Fin (m + 1) → PartyProg G β} {n left} : (∀ i, Shp old post n left (k i)) → Shp old post n left (.coin m k)
  | draw {l : Dist} {k : ℤ → PartyProg G β} {n left} : (∀ z, Shp old post n left (k z)) → Shp old post n left (.ask (.draw l) k)
  | calm {m : Sent G} {k : Got G → PartyProg G β} {n left} : m.coin = none → Ignores k →
      (m.echo = none ∧ n ≠ 1 ∨ m.echo = some .one ∧ n = 1 ∧ ¬ old ∨ m.echo = some .four ∧ 2 ≤ n) →
      (∀ got, Shp old post (n + 1) left (k got)) → Shp old post n left (.ask (.send m) k)
  | toss {m : Sent G} {k : Got G → PartyProg G β} {n left e} : old → m.echo = some e →
      (e = .one ∧ n = 1 ∨ (e = .two ∨ e = .three) ∧ e ∈ left ∧ 2 ≤ n) →
      (∀ got, Shp old post (n + 1) (left \ {e}) (k got)) →
      Shp old post n left (unif (Coins G) >>= fun v => .ask (.send { m with coin := some v }) k)

section
variable {post : β → ℕ → Set Echo → Prop} {post' : γ → ℕ → Set Echo → Prop}
theorem Shp.shape {p : PartyProg G β} (h : Shp old post n left p) : Shape old n left p := by
  induction h with
  | ret _ => exact .ret _ _ _
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | calm hm hk he _ ih => exact .calm hm hk he ih
  | toss ho he hc _ ih => exact .toss ho he hc ih
theorem Shp.bind {p : PartyProg G β} {f : β → PartyProg G γ} (h : Shp old post n left p)
    (hf : ∀ a n' l', post a n' l' → Shp old post' n' l' (f a)) : Shp old post' n left (p >>= f) := by
  induction h with
  | ret hp => exact hf _ _ _ hp
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | @calm m k n left hm hk he _ ih => exact .calm hm (fun got v => congrArg (· >>= f) (hk got v)) he ih
  | @toss m k n left e ho he hc _ ih =>
    rw [bind_assoc]
    exact .toss ho he hc ih
theorem Shp.quiet {q : PartyProg G γ} (hq : Quiet q) {p : γ → PartyProg G β} (hp : ∀ a, Shp old post n left (p a)) :
    Shp old post n left (q >>= p) := by
  induction q with
  | ret a => exact hp a
  | coin m k ih => exact .coin fun i => ih i (hq i)
  | ask x k ih =>
    cases x with
    | draw l => exact .draw fun z => ih z (hq.2 z)
    | send m => exact absurd hq.1 (by simp)
end

section
variable {post : Option β → ℕ → Set Echo → Prop}
theorem Shp.run_bind {post₀ : Option γ → ℕ → Set Echo → Prop} {p : Steps G γ} {f : γ → Steps G β}
    (h : Shp old post₀ n left p.run) (hf : ∀ a n' l', post₀ (some a) n' l' → Shp old post n' l' (f a).run)
    (h0 : ∀ n' l', post₀ none n' l' → post none n' l') : Shp old post n left (p >>= f).run := by
  rw [OptionT.run_bind]
  refine h.bind fun o n' l' hp => ?_
  cases o with
  | none => exact .ret (h0 _ _ hp)
  | some a => exact hf a _ _ hp
theorem Shp.lift_bind {q : PartyProg G γ} (hq : Quiet q) {f : γ → Steps G β} (hf : ∀ a, Shp old post n left (f a).run) :
    Shp old post n left (OptionT.lift q >>= f).run := by
  rw [run_lift_bind]; exact Shp.quiet hq hf
theorem Shp.guard_bind (c : Prop) [Decidable c] {f : Unit → Steps G β} (h0 : post none n left)
    (hf : c → Shp old post n left (f ()).run) : Shp old post n left (guard c >>= f).run := by
  by_cases hc : c
  · simp only [guard, hc, if_true]; exact hf hc
  · simp only [guard, hc, if_false]; exact .ret h0
theorem Shp.fly {D : Scene G} {j : Party G} {k : ℕ} {m : Sent G} {f : Got G × Scene G → Steps G β}
    (hm : m.coin = none) (he : m.echo = none ∧ n ≠ 1 ∨ m.echo = some .one ∧ n = 1 ∧ ¬ old ∨ m.echo = some .four ∧ 2 ≤ n)
    (hi : ∀ r v, f ({ r with coin := v }, D.took k r) = f (r, D.took k r)) (h0 : post none (n + 1) left)
    (hf : ∀ r, Replied j k m r → Shp old post (n + 1) left (f (r, D.took k r)).run) :
    Shp old post n left (D.exchange j k m >>= f).run := by
  rw [fly_bind_run]
  refine .calm hm (fun r v => ?_) he fun r => ?_
  · show ((guard (Replied j k m r) >>= fun _ => pure ({ r with coin := v }, D.took k r)) >>= f).run =
      ((guard (Replied j k m r) >>= fun _ => pure (r, D.took k r)) >>= f).run
    simp only [bind_assoc, pure_bind, hi]
  · rw [bind_assoc]
    refine Shp.guard_bind _ h0 fun hR => ?_
    simpa only [pure_bind] using hf r hR
theorem Shp.fly_toss {D : Scene G} {j : Party G} {k : ℕ} {m : Sent G} {e : Echo} {f : Got G × Scene G → Steps G β}
    (ho : old) (he : m.echo = some e) (hc : e = .one ∧ n = 1 ∨ (e = .two ∨ e = .three) ∧ e ∈ left ∧ 2 ≤ n)
    (h0 : post none (n + 1) (left \ {e}))
    (hf : ∀ r, Replied j k m r → Shp old post (n + 1) (left \ {e}) (f (r, D.took k r)).run) :
    Shp old post n left (OptionT.lift (unif (Coins G)) >>= fun v => D.exchange j k { m with coin := some v } >>= f).run := by
  rw [run_lift_bind]
  have : (fun v => (D.exchange j k { m with coin := some v } >>= f).run) = fun v => Prog.ask (Port.send { m with coin := some v })
      fun r => ((guard (Replied j k m r) >>= fun _ => pure (r, D.took k r)) >>= f).run :=
    funext fun v => fly_bind_run D j k _ f
  rw [this]
  refine Shp.toss (post := post) (k := fun r => ((guard (Replied j k m r) >>= fun _ => pure (r, D.took k r)) >>= f).run)
    ho he hc fun r => ?_
  rw [bind_assoc]
  refine Shp.guard_bind _ h0 fun hR => ?_
  simpa only [pure_bind] using hf r hR
theorem Shp.opening {e : Echo} {f : Coins G → Steps G β} (ho : old) (hc : (e = .two ∨ e = .three) ∧ e ∈ left ∧ 2 ≤ n)
    (hf : ∀ r : Got G, Shp old post (n + 1) (left \ {e}) (f r.coin).run) :
    Shp old post n left (Engine.toss >>= fun v => Engine.opening e v >>= f).run := by
  unfold Engine.toss Engine.opening
  rw [run_lift_bind]
  have : (fun v : Coins G => (OptionT.lift ((·.coin) <$> call (Port.send { echo := e, coin := v })) >>= f).run) =
      fun v => Prog.ask (Port.send { ({ echo := e } : Sent G) with coin := some v }) fun r => (f r.coin).run :=
    funext fun v => by rw [run_lift_bind]; rfl
  rw [this]
  exact Shp.toss (post := post) ho rfl (.inr hc) hf
theorem Shp.call_fly {m : Sent G} {f : Got G → Steps G β} (hm : m.coin = none)
    (he : m.echo = none ∧ n ≠ 1 ∨ m.echo = some .one ∧ n = 1 ∧ ¬ old ∨ m.echo = some .four ∧ 2 ≤ n)
    (hi : Ignores fun r => (f r).run) (hf : ∀ r, Shp old post (n + 1) left (f r).run) :
    Shp old post n left (liftM (call (Port.send m) : PartyProg G (Got G)) >>= f).run := by
  rw [liftM_eq, run_lift_bind]; exact .calm hm hi he hf
end

theorem Shp.shows {post : Option (γ × Heard G × List (Form × Fq)) → ℕ → Set Echo → Prop} (D : Scene G) (j : Party G)
    (σ : Var → Fq) (given : Dealt) (fl : Rounds G γ) :
    ∀ h seen n, 2 ≤ n → (∀ n', n ≤ n' → ∀ a, post a n' left) → Shp old post n left (D.shows j σ given fl h seen).run := by
  induction fl with
  | done b => intro h seen n _ hp; exact .ret (hp n le_rfl _)
  | step toss say v k ih =>
    intro h seen n hn hp
    rw [Scene.shows, liftM_eq, run_lift_bind]
    refine .calm rfl (fun _ _ => rfl) ?_ fun r => ?_
    · cases toss
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr (.inr ⟨rfl, hn⟩)
    · exact Shp.guard_bind _ (hp _ (by omega) _) fun _ => ih _ _ _ _ (by omega) fun n' h => hp n' (by omega)
end Moulin.Engine
