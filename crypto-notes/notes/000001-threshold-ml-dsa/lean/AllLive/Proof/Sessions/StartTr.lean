import AllLive.Proof.Sessions.StartRun
import AllLive.Proof.Tools.Fix
/-! # Code of the session game and code of the protocol with one distribution at fixed tables -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {G : Setting} {α β γ δ : Type} (seeds : G.Party → Dig) (v : Vals G) (M : Mat) (g : (z : Low G) → z.Ans)

/-- The tables that the protocol's code reads: `g`, with the matrix at the seed. -/
def gL : (z : Ora G.r G.κ) → z.Ans
  | .inl y => g (.f y)
  | .inr (.expandA rho) => if rho = v.rho then M else g (.s (.expandA rho))
  | .inr x => g (.s x)
def fixB : Fixed G := ⟨startOf v M, eks seeds, v.table⟩
abbrev mK : Sim G (Low.Ans (G := G)) := tokened byKey true
theorem fix_route (z : Ora G.r G.κ) : fixed g ((plant (.inr (.expandA v.rho)) M z).via toLow) = PMF.pure (gL v M g z) := by
  unfold plant
  split_ifs with h
  · subst h; exact congrArg PMF.pure (if_pos rfl).symm
  · rw [Common.via_call, toLow, fix_map, fix_call, PMF.pure_map]
    rcases z with y | x
    · rfl
    · cases x with
      | expandA rho => exact congrArg PMF.pure (if_neg fun e => h (by rw [e])).symm
      | _ => rfl
theorem fix_planted (x : Point G.r G.κ) : fixed g (planted (fixB seeds v M) x) = PMF.pure (gL v M g (.inr x)) := by
  cases x with
  | expandA rho =>
    show fixed g (if rho = v.rho then pure M else call (Low.s (.expandA rho))) = PMF.pure (if rho = v.rho then M else _)
    split_ifs <;> rfl
  | _ => rfl
theorem fix_H (x : Point G.r G.κ) : fixed (gL v M g) (H x) = PMF.pure (gL v M g (.inr x)) := rfl

abbrev OnLow (G : Setting) := KS G (Low.Ans (G := G))
/-- Under `φ`, the result of `p` has the distribution of `q`, whatever the records hold. -/
def Tr (φ : α → β) (p : OnLow G α) (q : G.Code β) : Prop :=
  ∀ K, (fixed g (p K)).map (fun r => φ r.1) = fixed (gL v M g) q
variable {v M g} {φ : α → β} {ψ : γ → δ}
namespace Tr
theorem pure' {a : α} {b : β} (h : φ a = b) : Tr v M g φ (pure a) (pure b) := fun _ => (PMF.pure_map ..).trans (congrArg _ h)
theorem bind {p : OnLow G γ} {q : G.Code δ} {f : γ → OnLow G α} {k : δ → G.Code β} (h : Tr v M g ψ p q)
    (h' : ∀ a, Tr v M g φ (f a) (k (ψ a))) : Tr v M g φ (p >>= f) (q >>= k) := fun K => by
  show (fixed g (p K >>= fun r => f r.1 r.2)).map _ = _
  rw [fix_bind, fix_bind, PMF.map_bind, ← h K, PMF.bind_map]
  exact congrArg _ (funext fun r => h' r.1 r.2)
theorem congr {p : OnLow G α} {q q' : G.Code β} (h : Tr v M g φ p q) (e : fixed (gL v M g) q = fixed (gL v M g) q') :
    Tr v M g φ p q' := fun K => (h K).trans e
theorem rmap {p : OnLow G γ} {q : G.Code β} {f : γ → α} (h : Tr v M g (fun a => φ (f a)) p q) : Tr v M g φ (f <$> p) q :=
  fun K => by
    show (fixed g ((fun r => (f r.1, r.2)) <$> p K)).map _ = _
    rw [fix_map, PMF.map_comp]; exact h K
theorem lmap {ψ : α → δ} {p : OnLow G α} {q : G.Code δ} {χ : δ → β} (h : Tr v M g ψ p q) (e : ∀ a, φ a = χ (ψ a)) :
    Tr v M g φ p (χ <$> q) := fun K => by
  rw [fix_map, ← h K, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun r => e r.1)
theorem ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p p' : OnLow G α} {q q' : G.Code β} (e : c ↔ c')
    (h : c → Tr v M g φ p q) (h' : ¬ c → Tr v M g φ p' q') : Tr v M g φ (if c then p else p') (if c' then q else q') := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.1 x)]; exact h x
  · rw [if_neg x, if_neg (mt e.2 x)]; exact h' x
theorem each {n : ℕ} {f : Fin n → OnLow G α} {k : Fin n → G.Code α} (h : ∀ i, Tr v M g id (f i) (k i)) :
    Tr v M g id (Common.each n f) (Common.each n k) := by
  induction n with
  | zero => exact pure' rfl
  | succ n ih => exact bind (h 0) fun _ => bind (ih fun i => h i.succ) fun _ => pure' rfl
theorem up {p : L G α} {q : G.Code α} (h : fixed g p = fixed (gL v M g) q) : Tr v M g id (up p) q := fun K => by
  show (fixed g ((·, K) <$> p)).map _ = _
  rw [fix_map, PMF.map_comp, ← h]; exact PMF.map_id _
theorem modify' {u : Kept G → Kept G} {f : Unit → OnLow G α} {q : G.Code β} (h : Tr v M g φ (f ()) q) :
    Tr v M g φ (modify u >>= f) q := fun K => h (u K)
/-- A part of the protocol's code with a known value. -/
theorem left {p : OnLow G α} {q : G.Code δ} {k : δ → G.Code β} {b : δ} (e : fixed (gL v M g) q = PMF.pure b)
    (h : Tr v M g φ p (k b)) : Tr v M g φ p (q >>= k) := h.congr (by rw [fix_bind, e, PMF.pure_bind])
/-- A part of the session code with a known value. -/
theorem right {p : OnLow G γ} {f : γ → OnLow G α} {q : G.Code β} {a : γ} (e : Tr v M g id p (pure a))
    (h : Tr v M g φ (f a) q) : Tr v M g φ (p >>= f) q := fun K => by
  show (fixed g (p K >>= fun r => f r.1 r.2)).map _ = _
  rw [fix_bind, PMF.map_bind, ← PMF.bind_const (fixed g (p K)) (fixed (gL v M g) q)]
  refine bind_congr_support _ fun r hr => ?_
  have : r.1 ∈ (PMF.pure a).support := by
    rw [← show _ = PMF.pure a from e K, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
  rw [PMF.mem_support_pure_iff] at this
  rw [this]; exact h r.2
theorem draw {p : L G γ} {μ : PMF δ} {t : δ → γ} {f : γ → OnLow G α} {k : δ → G.Code β} (e : fixed g p = μ.map t)
    (h : ∀ s, Tr v M g φ (f (t s)) (k s)) : Tr v M g φ (Proof.up p >>= f) (sample μ >>= k) := fun K => by
  show (fixed g (((·, K) <$> p) >>= fun r => f r.1 r.2)).map _ = _
  rw [fix_bind, fix_bind, fix_map, e, fix_sample, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun s => h s K)
variable {seeds}
theorem ask (x : Point G.r G.κ) : Tr v M g id (ask mK (fixB seeds v M) x) (H x) := up (fix_planted seeds v M g x)
theorem noted (x : Point G.r G.κ) (d : x.Ans → Dig) : Tr v M g id (noted mK (fixB seeds v M) x d) (d <$> H x) := fun K => by
  show (fixed g ((fun u => (d u, K.note (.s x) (d u))) <$> planted (fixB seeds v M) x)).map _ = _
  rw [fix_map, fix_map, fix_planted, fix_H, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
theorem opens (gid j sd) : Tr v M g id (opens mK (fixB seeds v M) gid j sd) (H (.commit gid j sd)) := fun _ => by
  show (fixed g (_ <$> call (Low.s (.commit gid j sd)))).map _ = _
  rw [fix_map, fix_call, PMF.pure_map, PMF.pure_map]; rfl
theorem onF (p : P α) : Tr v M g id (onF (G := G) mK p) (p.via fips) := fun K => by
  rw [fix_via (gL v M g) fips (fun y => g (.f y)) fun _ => rfl]
  induction p generalizing K with
  | ret a => exact PMF.pure_map _ _
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b K))
  | ask y k ih => exact ih _ _
end Tr
theorem fix_steer (A t mu w) : fixed g (G.r.steer (mK (G := G)).f A t mu w) = fixed (gL v M g) (G.r.steer fips A t mu w) := by
  have e {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) : G.r.steer h A t mu w = (G.r.steer call A t mu w).via h := by
    simp only [Row.steer, Common.via_bind, Common.via_each, Common.via_map, Common.via_pure, Common.via_call]
  rw [e, e fips, fix_via g _ (fun y => g (.f y)) fun _ => rfl, fix_via (gL v M g) fips (fun y => g (.f y)) fun _ => rfl]
end AllLive.Proof
