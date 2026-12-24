import Refine.AllLive.Proof.Game.Sim
import Common.OracleGames.Proof.ReprogramWhole
/-! # A dealer that draws from a uniform function of the keys draws from uniform bytes -/
noncomputable section
namespace AllLive.Tie
open Classical Function
open Common hiding fixed
open AllLive (State Req Ora answer merged)
variable {Y : Setup} {α β : Type}

theorem unif_at {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] (i : I) (f : V → PMF β) :
    ((unif (I → V)).bind fun e => f (e i)) = (unif V).bind f := by
  rw [← Reprogram.unif_update i]
  simp only [update_self, PMF.bind_const]
variable (g : Y.Tables) (seeds : Y.r.Party → Dig) (F : α → State Y.G → PMF β)
/-- The law of the end of a program of the front under the model's host. -/
def ending (p : Below Y α) (c : Coins Y) (m : State Y.G) : PMF β := (below g p (seeds, c, m)).bind fun z => F z.1 z.2.2.2
theorem ending_ret (a c m) : ending g seeds F (.ret a) c m = F a m := PMF.pure_bind _ _
theorem ending_draw {γ : Type} (l : PMF γ) (k c m) : ending g seeds F (.draw l k) c m = l.bind fun b => ending g seeds F (k b) c m :=
  PMF.bind_bind _ _ _
theorem ending_look (z k c m) : ending g seeds F (.ask (.inl z) k) c m = ending g seeds F (k (g z)) c m := rfl
theorem ending_ask (x k c m) : ending g seeds F (.ask (.inr x) k) c m =
    (Common.fixed g (ans seeds c x m)).bind fun y => ending g seeds F (k y.1) c y.2 :=
  (congrArg (PMF.bind · _) (below_then g x k seeds c m)).trans (PMF.bind_bind _ _ _)
theorem ans_asked (c x) {m : State Y.G} (h : m.asked = true) : ∀ y ∈ (Common.fixed g (ans seeds c x m)).support, y.2.asked = true := by
  have one {γ : Type} {a : γ} {s : State Y.G} (e : s.asked = true) :
      ∀ y ∈ (Common.fixed g (pure (a, s) : Y.G.Code _)).support, y.2.asked = true :=
    fun y hy => (PMF.mem_support_pure_iff _ _).1 hy ▸ e
  have map {γ δ : Type} {p : Y.G.Code γ} {f : γ → δ × State Y.G} (e : ∀ a, (f a).2.asked = true) :
      ∀ y ∈ (Common.fixed g (f <$> p)).support, y.2.asked = true := fun y hy => by
    rw [Hop.fixed_map] at hy
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact e a
  have bind {γ δ : Type} {p : Y.G.Code γ} {f : γ → Y.G.Code (δ × State Y.G)} (e : ∀ a, ∀ y ∈ (Common.fixed g (f a)).support, y.2.asked = true) :
      ∀ y ∈ (Common.fixed g (p >>= f)).support, y.2.asked = true := fun y hy => by
    obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 (fixed_bind' g p f ▸ hy)
    exact e a y hy
  unfold ans
  cases x <;> unfold answer <;> dsimp only
  · rw [if_pos h]; exact one h
  all_goals repeat' split
  all_goals first | exact one h | exact map fun _ => h | exact bind fun _ => bind fun _ => one h | exact map fun a => by cases a <;> exact h
theorem late (c c') (p : Below Y α) : ∀ m, m.asked = true → ending g seeds F p c m = ending g seeds F p c' m := by
  induction p with
  | ret a => exact fun m _ => (ending_ret ..).trans (ending_ret ..).symm
  | draw l k ih => exact fun m h => by rw [ending_draw, ending_draw]; exact congrArg _ (funext fun b => ih b m h)
  | ask x k ih =>
    intro m h
    rcases x with z | x
    · exact ih _ m h
    · rw [ending_ask, ending_ask, show ans seeds c' x m = ans seeds c x m by cases x <;> first | rfl | simp only [ans, answer, h, if_true]]
      exact bind_congr_support _ fun y hy => ih _ _ (ans_asked g seeds c x h y hy)
theorem once (p : Below Y α) : ∀ m, ((unif (Coins Y)).bind fun e => ending g seeds F p e m) =
    (unif Dig).bind fun s => ending g seeds F p (fun _ => s) m := by
  induction p with
  | ret a => exact fun m => by simp only [ending_ret, PMF.bind_const]
  | draw l k ih => exact fun m => by simp only [ending_draw]; rw [PMF.bind_comm, PMF.bind_comm (unif Dig)]; exact congrArg _ (funext fun b => ih b m)
  | ask x k ih =>
    intro m
    rcases x with z | x
    · exact ih _ m
    simp only [ending_ask]
    by_cases free : ∀ c, ans seeds c x m = ans seeds 0 x m
    · simp only [free]
      rw [PMF.bind_comm, PMF.bind_comm (unif Dig)]
      exact congrArg _ (funext fun y => ih _ _)
    cases x with
    | deal ek =>
      have h : ¬ m.asked = true := fun h => free fun c => by simp only [ans, answer, h, if_true]
      have e (c : Coins Y) : ((Common.fixed g (ans seeds c (.deal ek) m)).bind fun y => ending g seeds F (k y.1) c y.2) =
          (Common.fixed g (ans seeds (fun _ => c (merged (G := Y.G) (ekOf seeds) ek)) (.deal ek) m)).bind fun y =>
            ending g seeds F (k y.1) 0 y.2 := bind_congr_support _ fun y hy => late g seeds F _ _ _ _ (by
        simp only [ans, answer, if_neg h, Hop.fixed_map] at hy
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        rfl)
      simp only [e]
      exact unif_at _ fun s => (Common.fixed g (ans seeds (fun _ => s) (.deal ek) m)).bind fun y => ending g seeds F (k y.1) 0 y.2
    | _ => exact absurd (fun _ => rfl) free
end AllLive.Tie
