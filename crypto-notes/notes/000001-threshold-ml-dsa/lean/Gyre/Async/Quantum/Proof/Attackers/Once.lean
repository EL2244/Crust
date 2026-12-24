import Gyre.Async.Quantum.Proof.Attackers.Below
open Common.Coin
noncomputable section
namespace Quantum
open Classical Function Common
variable {I U Q A G α α' β γ σ : Type} {R : Q → Type} {RA : A → Type} {RG : G → Type}

def Costs (p : Coin.Prog G RG α) (n : ℕ) (P : α → Prop) : Prop := Bills (ofCoins p) n P
namespace Costs
theorem mono {p : Coin.Prog G RG α} {n n' P P'} (u : Costs p n P) (h : n ≤ n') (i : ∀ a, P a → P' a) : Costs p n' P' :=
  Bills.mono u h i
theorem le {p : Coin.Prog G RG α} {n n' P} (u : Costs p n P) (h : n ≤ n') : Costs p n' P := u.mono h fun _ x => x
theorem pure {a : α} {n : ℕ} {P : α → Prop} (h : P a) : Costs (Pure.pure a : Coin.Prog G RG α) n P := h
theorem bind {p : Coin.Prog G RG α} {f : α → Coin.Prog G RG β} {n m P P'} (u : Costs p n P)
    (v : ∀ a, P a → Costs (f a) m P') : Costs (p >>= f) (n + m) P' := by
  unfold Costs; rw [show p >>= f = p.bind f from rfl, ofCoins_bind]; exact Bills.bind u v
theorem step {p : Coin.Prog G RG α} {f : α → Coin.Prog G RG β} {n m P'} (u : Costs p n fun _ => True) (h : n ≤ m)
    (v : ∀ a, Costs (f a) (m - n) P') : Costs (p >>= f) m P' := (u.bind fun a _ => v a).le (by omega)
theorem map {p : Coin.Prog G RG α} {g : α → β} {n P} : Costs (g <$> p) n P ↔ Costs p n fun a => P (g a) := by
  unfold Costs; rw [ofCoins_map]; exact Bills.map
theorem call (x : G) : Costs (Coin.call x : Coin.Prog G RG (RG x)) 1 fun _ => True := ⟨le_rfl, fun _ => trivial⟩
theorem unif (β : Type) [Fintype β] [Nonempty β] : Costs (Coin.unif β : Coin.Prog G RG β) 0 fun _ => True :=
  fun _ _ => trivial
theorem coin {n : ℕ} {k : Fin (n + 1) → Coin.Prog G RG α} {m P} (h : ∀ i, Costs (k i) m P) : Costs (.coin n k) m P :=
  fun i _ => h i
theorem of_coin {n : ℕ} {k : Fin (n + 1) → Coin.Prog G RG α} {m P} (h : Costs (.coin n k) m P) (i) : Costs (k i) m P :=
  h i (by simp)
theorem through {p : Coin.Prog A RA α} {n P} (u : Costs p n P) {g : (x : A) → Coin.Prog G RG (RA x)}
    (hg : ∀ x, Costs (g x) 1 fun _ => True) : Costs (Prod.fst <$> p.serve (fun x (_ : Unit) => (·, ()) <$> g x) ()) n P := by
  rw [map]
  induction p generalizing n with
  | ret a => exact u
  | coin m k ih => exact coin fun i => ih i (u.of_coin i)
  | ask x k ih =>
    have h1 : 1 ≤ n := u.1
    have a : Costs ((·, ()) <$> g x) 1 fun _ => True := map.2 (hg x)
    exact (a.bind fun r _ => ih r.1 (n := n - 1) (u.2 r.1)).le (by omega)
end Costs

variable {o : Q → Bool} {pass : Bool → (x : Q) → Common.Prog G RG (R x)} {f c l l' : ℕ}
namespace RunsOnce
theorem mono {F : (I → Coin.Prog Q R α) → Coin.Prog G RG β} (u : RunsOnce o pass f c l l' F) {f₂ c₂ l₂ l₂' : ℕ}
    (hf : f ≤ f₂) (hc : c ≤ c₂) (hl : l ≤ l₂) (hl' : l' ≤ l₂') : RunsOnce o pass f₂ c₂ l₂ l₂' F := by
  obtain ⟨w, ok, e⟩ := u
  exact ⟨w, ⟨ok.call, ok.first.mono hf fun _ x => x, fun x s j hx h => (ok.host x s j hx h).mono hc fun _ x => x, ok.mono,
    fun a s j h => (ok.last a s j h).mono (Nat.add_le_add hl (Nat.mul_le_mul_right j hl')) fun _ x => x⟩, e⟩
theorem serve (h : (x : Q) → σ → Coin.Prog G RG (R x × σ)) (g : α × σ → Coin.Prog G RG β) (i : I) (s₀ : σ)
    (Inv : σ → ℕ → Prop) (hc : ∀ x s, o x → ofCoins (h x s) = (·, s) <$> pass false x) (h0 : Inv s₀ 0)
    (hh : ∀ x s j, ¬ o x → Inv s j → Costs (h x s) c fun r => Inv r.2 (j + 1)) (hm : ∀ s j, Inv s j → Inv s (j + 1))
    (hg : ∀ a s j, Inv s j → Costs (g (a, s)) (l + l' * j) fun _ => True) :
    RunsOnce o pass 0 c l l' fun p : I → Coin.Prog Q R α => (p i).serve h s₀ >>= g :=
  ⟨⟨σ, .ret (i, s₀), fun x s => ofCoins (h x s), fun a s => ofCoins (g (a, s)), fun _ => false, Inv⟩, ⟨hc, h0, hh, hm, hg⟩,
    fun p => .of_eq ((ofCoins_bind _ _).trans (by rw [ofCoins_serve]; rfl))⟩
theorem first {F : γ → (I → Coin.Prog Q R α) → Coin.Prog G RG β} {pre : Coin.Prog G RG γ} {n : ℕ}
    (hp : Costs pre n fun _ => True) (u : ∀ y, RunsOnce o pass f c l l' (F y)) :
    RunsOnce o pass (n + f) c l l' fun p => pre >>= fun y => F y p := by
  choose w ok e using u
  refine ⟨⟨(y : γ) × (w y).σ, ofCoins pre >>= fun y => (fun r => (r.1, ⟨y, r.2⟩)) <$> (w y).first,
    fun x s => (fun r => (r.1, ⟨s.1, r.2⟩)) <$> (w s.1).host x s.2, fun a s => (w s.1).last a s.2, fun s => (w s.1).stop s.2,
    fun s => (w s.1).Inv s.2⟩, ⟨fun x s hx => ?_, Bills.bind hp fun y _ => Bills.map.2 (ok y).first,
      fun x s j hx h => Bills.map.2 ((ok s.1).host x s.2 j hx h), fun s => (ok s.1).mono s.2, fun a s => (ok s.1).last a s.2⟩,
    fun p => ?_⟩
  · dsimp only; rw [(ok s.1).call x s.2 hx, Functor.map_map]
  · have key (y) (q : Common.Prog Q R α) (s : (w y).σ) : q.serve (fun x (s : (y : γ) × (w y).σ) =>
        (fun r => (r.1, (⟨s.1, r.2⟩ : (y : γ) × (w y).σ))) <$> (w s.1).host x s.2) ⟨y, s⟩ =
        (fun r => (r.1, ⟨y, r.2⟩)) <$> q.serve (w y).host s := by
      induction q generalizing s with
      | ret a => rfl
      | draw m k ih => exact congrArg (Prog.draw m) (funext fun b => ih b s)
      | ask x k ih =>
        change (_ <$> _ : Common.Prog _ _ _) >>= _ = _ <$> (_ >>= _)
        rw [bind_map_left, _root_.map_bind]
        exact bind_congr fun r => ih _ _
    refine (Same.of_eq (ofCoins_bind _ _)).trans ?_
    unfold Code'.run
    dsimp only
    rw [LawfulMonad.bind_assoc]
    refine (Same.refl _).bind fun y => (e y p).trans (.of_eq ?_)
    rw [bind_map_left]
    refine bind_congr fun r => ?_
    rw [key, bind_map_left]
end RunsOnce

theorem pays_serve {w : Code' U A RA α' G RG β} {a : A → Bool} {pass : Bool → (x : A) → Common.Prog G RG (RA x)}
    (ok : w.Ok a pass f c l 0) (hp : ∀ b x, a x → Bills (pass b x) 1 fun _ => True) (hc : 1 ≤ c) {q : Common.Prog A RA γ} {n : ℕ}
    {P : γ → Prop} (u : Bills q n P) {t : w.σ} (ht : ∃ j, w.Inv t j) :
    Bills (q.serve w.host t) (c * n) fun r => P r.1 ∧ ∃ j, w.Inv r.2 j := by
  induction q generalizing n t with
  | ret y => exact ⟨u, ht⟩
  | draw p k ih => exact fun b hb => ih b (u b hb) ht
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel u.1).symm⟩
    obtain ⟨j, ht⟩ := ht
    exact ((ok.step hp hc x ht).bind fun r h => ih r.1 (n := m) (u.2 r.1) ⟨_, h⟩).mono (by rw [Nat.mul_succ]; omega) fun _ x => x
theorem serve_route {a : A → Bool} {pass : (x : A) → Common.Prog G RG (RA x)} {h : (x : A) → σ → Common.Prog G RG (RA x × σ)} {t : σ}
    (hh : ∀ x, a x → h x t = (·, t) <$> pass x) {p : Common.Prog A RA α} {k : ℕ} (u : Law.Plain a p k) :
    p.serve h t = (·, t) <$> route pass p := by
  induction p generalizing k with
  | ret y => rfl
  | draw q f ih => exact u.elim
  | ask x f ih =>
    change (h x t).bind _ = _ <$> _ <$> ((·, ()) <$> pass x).bind _
    rw [hh x u.1]
    simp only [← bind_eq, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r (u.2.2 r)
end Quantum
