import Gyre.Async.Proof.Arith.Base2
import Gyre.Async.Proof.Signing.EagerDist
import Gyre.Async.Proof.Signing.Run
import Common.OracleGames.Proof.CoinCountPure
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
open Common (mean ind mean_congr mean_map mean_pure)
open scoped ENNReal
variable {α β σ σ' Qu Qu' : Type} {Re : Qu → Type} {Re' : Qu' → Type}

def toF : Coin.Prog Qu Re α → Common.Prog Qu Re α
  | .ret a => .ret a
  | .coin n k => .draw (Common.unif (Fin (n + 1))) fun i => toF (k i)
  | .ask x k => .ask x fun r => toF (k r)

theorem resolves_of {p : Coin.Prog Qu Re α} : ∀ {p'}, Join.Resolves (toF p) p' → ∃ a, Resolves p a ∧ toF a = p' := by
  induction p with
  | ret a => exact fun h => ⟨.ret a, rfl, (show _ = _ from h).symm⟩
  | coin n k ih => exact fun ⟨i, _, h⟩ => (ih i h).imp fun _ h => ⟨⟨i, h.1⟩, h.2⟩
  | ask x k ih =>
    rintro _ ⟨k', rfl, h⟩
    choose a ha e using fun r => ih r (h r)
    exact ⟨.ask x a, ⟨a, rfl, ha⟩, congrArg _ (funext e)⟩

theorem Resolves.plain {p : Coin.Prog Qu Re α} : ∀ {p'}, Resolves p p' → Plain p' := by
  induction p with
  | ret a => rintro _ rfl; trivial
  | coin n k ih => exact fun ⟨i, h⟩ => ih i h
  | ask x k ih => rintro _ ⟨k', rfl, h⟩; exact fun r => ih r (h r)

theorem Resolves.calls {p : Coin.Prog Qu Re α} {c : Qu → Bool} : ∀ {p' m}, Resolves p p' → p.Calls c m → p'.Calls c m := by
  induction p with
  | ret a => rintro _ _ rfl _; trivial
  | coin n k ih => exact fun ⟨i, h⟩ hc => ih i h (hc i)
  | ask x k ih => rintro _ _ ⟨k', rfl, h⟩ hc; exact ⟨hc.1, fun r => ih r (h r) (hc.2 r)⟩

theorem worth_le_of_pure {W : Type} (ν : PMF W) (h : W → (x : Qu) → σ → Re x × σ) (g : W → α → σ → ℝ≥0∞)
    (h' : W → (x : Qu) → σ' → Re x × σ') (g' : W → α → σ' → ℝ≥0∞) (hg : ∀ ω a s, g ω a s ≤ 1)
    (hg' : ∀ ω a s, g' ω a s ≤ 1) (s : σ) (s' : σ') (p : Coin.Prog Qu Re α) (c : ℝ≥0∞)
    (hp : ∀ p', Resolves p p' →
      mean ν (fun ω => worth (h ω) (g ω) p' s) ≤ mean ν (fun ω => worth (h' ω) (g' ω) p' s') + c) :
    mean ν (fun ω => worth (h ω) (g ω) p s) ≤ mean ν (fun ω => worth (h' ω) (g' ω) p s') + c := by
  have key {σ : Type} (h : W → (x : Qu) → σ → Re x × σ) (g : W → α → σ → ℝ≥0∞) (ω : W) (p : Coin.Prog Qu Re α) :
      ∀ s, Join.value (fun x (z : W × σ) => PMF.pure ((h z.1 x z.2).1, z.1, (h z.1 x z.2).2))
        (fun a z => g z.1 a z.2) (toF p) (ω, s) = worth (h ω) (g ω) p s := by
    induction p with
    | ret a => exact fun _ => rfl
    | coin n k ih => exact fun s => mean_congr _ fun b _ => ih b s
    | ask x k ih => exact fun s => (mean_pure _ _).trans (ih _ _)
  have := Join.le_of_pure (h := fun x (z : W × σ) => PMF.pure ((h z.1 x z.2).1, z.1, (h z.1 x z.2).2))
    (h' := fun x (z : W × σ') => PMF.pure ((h' z.1 x z.2).1, z.1, (h' z.1 x z.2).2))
    (g := fun a z => g z.1 a z.2) (g' := fun a z => g' z.1 a z.2) (fun _ _ => hg _ _ _) (fun _ _ => hg' _ _ _)
    (ν.map fun ω => ((), ω, s)) (ν.map fun ω => ((), ω, s')) (fun _ => toF p) c fun p' hp' => by
      obtain ⟨a, ha, e⟩ := resolves_of (hp' ())
      have e' : p' = fun _ => toF a := funext fun _ => e.symm
      subst e'
      simpa only [mean_map, key] using hp a ha
  simpa only [mean_map, key] using this

theorem worth_stage (h : (x : Qu) → σ → Re x × σ) (g : α → σ → ℝ≥0∞) {c c' : Qu → Bool} (hc : ∀ x, c x = !c' x) :
    ∀ (p : Coin.Prog Qu Re α) (s : σ) (a b n : ℕ), Plain p → p.Calls c a → p.Calls c' b → a + b ≤ n →
      ∃ out, (stage h p s n).prog = .ret out ∧ worth h g p s = g out (stage h p s n).st
  | .ret out, s, _, _, n, _, _, _, _ => by
    rw [stage, Function.iterate_fixed (f := Cfg.next h) (x := ⟨.ret out, s⟩) rfl]
    exact ⟨out, rfl, rfl⟩
  | .coin .., _, _, _, _, hp, _, _, _ => hp.elim
  | .ask x k, s, a, b, n, hp, ha, hb, hn => by
    have h1 := ha.1
    have h2 := hb.1
    have h3 : (c x).toNat + (c' x).toNat = 1 := by rw [hc]; cases c' x <;> rfl
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [stage, Function.iterate_succ_apply]
    exact worth_stage h g hc (k _) _ _ _ n (hp _) (ha.2 _) (hb.2 _) (by omega)

theorem serve_bind (h : (x : Qu) → σ → Coin.Prog Qu' Re' (Re x × σ)) (p : Coin.Prog Qu Re α) (f : α → Coin.Prog Qu Re β) :
    ∀ s, (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun s => congrArg _ (funext fun i => ih i s)
  | ask x k ih =>
    intro s
    show (h x s >>= fun r => (k r.1 >>= f).serve h r.2) = (h x s >>= fun r => (k r.1).serve h r.2) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem prob_serve (h : (x : Qu) → σ → Re x × σ) (f : α × σ → Coin.P Bool) (T : Table) (p : Coin.Prog Qu Re α) :
    ∀ s, prob (p.serve (fun x s => pure (h x s)) s >>= f) T = worth h (fun a s => prob (f (a, s)) T) p s := by
  induction p with
  | ret a => exact fun _ => rfl
  | coin n k ih =>
    intro s
    show prob (.coin n fun i => (k i).serve (fun x s => pure (h x s)) s >>= f) T = mean _ _
    unfold prob at ih ⊢
    simp only [Base.dist_coin, PMF.bind_apply, ih, mean]
  | ask x k ih => exact fun s => ih _ _

theorem worth_bind (h : (x : Qu) → σ → Re x × σ) (g : β → σ → ℝ≥0∞) (f : α → Coin.Prog Qu Re β) (d : α) :
    ∀ (p : Coin.Prog Qu Re α) (s : σ), Plain p → worth h g (p >>= f) s = worth h g (f (evalQ h d p s).1) (evalQ h d p s).2
  | .ret _, _, _ => rfl
  | .coin .., _, hp => hp.elim
  | .ask _ k, _, hp => worth_bind h g f d (k _) _ (hp _)

theorem worth_serve (h : (x : Qu') → σ' → Re' x × σ') (g : α → σ' → ℝ≥0∞) (an : (x : Qu) → σ → Coin.Prog Qu' Re' (Re x × σ))
    (hp : ∀ x m, Plain (an x m)) (d : (x : Qu) → Re x) (p : Coin.Prog Qu Re α) : ∀ m s,
    worth h g (Prod.fst <$> p.serve an m) s =
      worth (fun x (z : σ × σ') => let r := evalQ h (d x, z.1) (an x z.1) z.2; (r.1.1, r.1.2, r.2))
        (fun a z => g a z.2) p (m, s) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | coin n k ih => exact fun m s => mean_congr _ fun i _ => ih i m s
  | ask x k ih =>
    intro m s
    show worth h g (Prod.fst <$> (an x m >>= fun r => (k r.1).serve an r.2)) s = _
    rw [map_bind, worth_bind h g _ (d x, m) _ _ (hp x m)]
    exact ih _ _ _

theorem plain_pure (a : α) : Plain (pure a : Coin.Prog Qu Re α) := trivial
theorem Plain.bind {p : Coin.Prog Qu Re α} {f : α → Coin.Prog Qu Re β} (hp : Plain p) (hf : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | coin => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp r)
theorem Plain.map {p : Coin.Prog Qu Re α} (f : α → β) (hp : Plain p) : Plain (f <$> p) := hp.bind fun _ => plain_pure _
theorem Plain.serve {h : (x : Qu) → σ → Coin.Prog Qu' Re' (Re x × σ)} (hh : ∀ x s, Plain (h x s)) {p : Coin.Prog Qu Re α} :
    ∀ s, Plain p → Plain (p.serve h s) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | coin => exact fun _ hp => hp.elim
  | ask x k ih => exact fun s hp => (hh x s).bind fun r => ih r.1 r.2 (hp r.1)
theorem plain_call (x : Qu) : Plain (Coin.call x : Coin.Prog Qu Re (Re x)) := fun _ => trivial
theorem plain_foldlM {f : β → α → Coin.Prog Qu Re β} (hf : ∀ b a, Plain (f b a)) : ∀ (l : List α) (b : β), Plain (l.foldlM f b)
  | [], _ => trivial
  | a :: l, b => (hf b a).bind fun b => plain_foldlM hf l b

end Gyre.Async.Base
