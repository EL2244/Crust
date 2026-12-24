import Gyre.Async.Proof.Circuit.All
import Gyre.Async.Proof.Online.Pure
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Circuit.Same
open Classical Finset Gyre.Online
open Common (mean mean_bind mean_pure mean_map ind modq)
open scoped ENNReal
variable {α : Type} (H : Bytes → Out)

theorem probH_mean (p : Coin.P α) (f : α → Coin.P Bool) : probH H (p >>= f) = mean (distH H p) fun a => probH H (f a) := probH_bind p f
theorem val_drawn (ans : Answers) (last) (p : Coin.P α)
    (f : α → Common.Prog (Empty ⊕ Gyre.Online.Ask) (Common.Two (fun _ => Unit) fun _ => Shown) (Bytes × Common.Sig)) (log : Log) :
    Gyre.Online.val ans last (drawn H p >>= f : Common.Prog _ _ _) log =
      mean (distH H p) fun a => Gyre.Online.val ans last (f a) log := by
  induction p with
  | ret a => rw [distH_ret, mean_pure]; rfl
  | coin n k ih =>
    rw [distH_coin, mean_bind]
    exact congrArg _ (funext ih)
  | ask x k ih => exact ih _
theorem dist_box (n : ℕ) (lo : ℤ) (w : ℕ) : distH H (Arith.box n lo w) = (Common.boxInt n lo w).map modq := by
  rw [Arith.box, distH_map, distH_unif, Common.boxInt]
  exact (PMF.map_comp (fun (v : Vec n (Fin (w + 1))) i => lo + (v i).val) _ modq).symm
theorem mean_box (n : ℕ) (lo : ℤ) (w : ℕ) (f : Vec n Fq → Coin.P Bool) :
    probH H (Arith.box n lo w >>= f) = mean (Common.boxInt n lo w) fun v => probH H (f (modq v)) := by
  rw [probH_mean, dist_box, mean_map]
theorem mean_unif (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P Bool) :
    probH H (Coin.unif β >>= f) = mean (Common.unif β) fun v => probH H (f v) := by rw [probH_mean, distH_unif]

variable (rho : Seed) (A : Arith.Mat) (s : Common.Pair)
def kept (d : Vec 6 Fq) (m : Bytes) (r : Shown × Option Common.Sig) : Attempt × List Forgery × Bool :=
  (shown d r.1.1 (r.1.2.map modq), (r.2.map fun σ => (⟨m, σ.ct, σ.z, σ.h⟩ : Forgery)).toList, false)
theorem kept_ite {d : Vec 6 Fq} {m : Bytes} {p p' : Prop} {i : Decidable p} {i' : Decidable p'} (h : p ↔ p') {v : Arith.View}
    {l : Vec 5 ℤ} {σ : Common.Sig} : @ite _ p i (shown d v (some (modq l)), [(⟨m, σ.ct, σ.z, σ.h⟩ : Forgery)], false)
      (shown d v none, [], false) = kept d m (@ite _ p' i' ((v, some l), some σ) ((v, none), none)) := by
  by_cases e : p
  · rw [if_pos e, if_pos (h.1 e)]; rfl
  · rw [if_neg e, if_neg (mt h.2 e)]; rfl
theorem late_eq (j : ℕ) (r : Ready Fq) (m mu : Bytes) (f : Attempt × List Forgery × Bool → Coin.P Bool) :
    probH H (late A (Common.image A s) (modq s.1) j r m mu >>= f) =
      mean (LowerBounds.Exact.law (attempt (LowerBounds.Exact.fixedHash H) A s r.d mu)) fun x => probH H (f (kept r.d m x)) := by
  simp only [law_attempt, Gyre.Online.masks, late, draws, bind_assoc, pure_bind, mean_box, mean_unif, mean_bind, mean_pure,
    Common.mean_bind', Common.mean_pure']
  refine congrArg _ (funext fun l => congrArg _ (funext fun l' => congrArg _ (funext fun xi => congrArg _ (funext fun u => ?_))))
  rw [probH, distH_challenge_bind, ← probH]
  refine congrArg (fun z => probH H (f z)) ?_
  have ev (o : Out) : viewOf A (Common.image A s) (modq s.1) r.d (A.app (modq l) - modq l') xi u (Arith.sampleInBall o) =
      Gyre.Online.viewOf A s (Gyre.Online.maskSample A (l, l')) r.d xi u (Common.sampleInBall o) := by
    have e : Common.image A s - A.app (modq s.1) = modq s.2 := add_sub_cancel_left _ _
    rw [viewOf, Gyre.Online.viewOf, e, ball_eq, scale_eq, scale_eq, x_eq, w1_eq, ← hidden_eq A (l, l')]
  have ew : w1Of r.d (xOf A xi (A.app (modq l) - modq l') u) u =
      Gyre.Online.rounded r.d (scaled A xi (Gyre.Online.maskSample A (l, l')) u) u := by rw [x_eq, w1_eq, ← hidden_eq A (l, l')]
  dsimp only
  rw [ew, ev, ct_eq, sig_back, tryOut]
  dsimp only
  rw [cOf]
  exact kept_ite (accepts_iff ..)

def Logged (st : State) (log : Log) : Prop :=
  st.msgs = log.map Prod.fst ∧ ∀ f, f ∈ st.made ↔ ((pair f).1, some (pair f).2) ∈ log

theorem logged_cons {st : State} {log : Log} (h : Logged st log) (ts : ℕ → Attempt) (m : Bytes) (o : Option Common.Sig) (b : Bool) :
    Logged ⟨ts, m :: st.msgs, (o.map fun σ => (⟨m, σ.ct, σ.z, σ.h⟩ : Forgery)).toList ++ st.made, b⟩ ((m, o) :: log) := by
  refine ⟨congrArg (m :: ·) h.1, fun f => ?_⟩
  rw [List.mem_append, List.mem_cons, h.2 f]
  refine or_congr_left ?_
  obtain ⟨m', ct, z, g⟩ := f
  rcases o with _ | ⟨ct', z', g'⟩ <;> simp [pair]

attribute [local irreducible] next late shown
theorem run_eq (K : Forgery → List Bytes → List Forgery → Coin.P Bool) (last : Bytes × Common.Sig → Log → ℝ≥0∞)
    (hK : ∀ f st log, Logged st log → probH H (K f st.msgs st.made) = last (pair f) log)
    (z : Coin.Prog Call Call.Reply Forgery) : ∀ st log, Logged st log →
    probH H (z.serve (respond id (take 64 (H (pkEncode rho (Common.image A s)))) (late A (Common.image A s) (modq s.1))) st >>=
      fun r => K r.1 r.2.msgs r.2.made) =
    Online.val (fun _ d m => LowerBounds.Exact.law (attempt (LowerBounds.Exact.fixedHash H) A s d
      (Gyre.Online.muOf H (.of (rho, A) (Common.image A s)) m))) last (online H z st.attempts) log := by
  induction z with
  | ret f => exact fun st log h => hK f st log h
  | coin n k ih =>
    intro st log h
    rw [serve_coin, coin_bind, probH, distH_coin, PMF.bind_apply]
    exact tsum_congr fun i => congrArg _ (ih i st log h)
  | ask x k ih =>
    intro st log h
    rw [serve_ask, bind_assoc]
    cases x with
    | hash x =>
      simp only [respond, id, bind_map_left]
      exact ih (H x) st log h
    | step i =>
      simp only [respond, id, State.step, bind_map_left, online, val_drawn]
      rw [probH_mean]
      exact congrArg _ (funext fun r => ih r.1 ⟨_, st.msgs, st.made, st.dry⟩ log h)
    | message i m =>
      simp only [respond, online]
      rcases hc : st.attempts i with (_ | r) | _ | _
      case ret.some =>
        simp only [id, bind_assoc, Gyre.Online.val]
        rw [probH, distH_call_bind, ← probH, late_eq, ← mu_eq]
        refine congrArg _ (funext fun x => ?_)
        simp only [kept, State.step, bind_map_left, val_drawn, Function.update_self, Function.update_idem]
        rw [probH_mean]
        exact congrArg _ (funext fun r' => ih r'.1 _ _ (logged_cons h _ m x.2 _))
      all_goals exact ih [] st log h

attribute [local irreducible] prepare attempt online respond in
theorem keyed_eq (strong : Bool) (win : Win) (K : Seed → Arith.Mat → Vec 6 Fq → Last)
    (hw : ∀ rho A t r, win rho A t r = K rho A t r.1 r.2.msgs r.2.made) (E : Seed → Arith.Mat) (𝒜 : Attacker)
    (hK : ∀ rho t f st log, Logged st log → probH H (K rho (E rho) t f st.msgs st.made) =
      Gyre.Online.wins H (.of (rho, E rho) t) strong (pair f) log) :
    PrH H (keyed win E 𝒜) = (Common.World.plain H E).Pr (Gyre.Online.game (.plain H E) strong (toOnline H E 𝒜)) := by
  refine congrArg ENNReal.toReal (?_ : probH H _ = LowerBounds.Exact.law (Gyre.Online.game (.plain H E) strong (toOnline H E 𝒜)) True)
  have e : LowerBounds.Exact.law (Gyre.Online.game (.plain H E) strong (toOnline H E 𝒜)) True = mean (Common.unif Seed) fun rho =>
      mean Common.Stock.key fun s => LowerBounds.Exact.law (Gyre.Online.play (.plain H E) strong (toOnline H E 𝒜) (rho, E rho) s
        fun _ d _ mu => attempt (LowerBounds.Exact.fixedHash H) (E rho) s d mu) True := by
    refine (congrArg (· True) (Gyre.Online.law_bind _ _)).trans ?_
    refine (congrArg (fun z : PMF _ => z.bind _ True) ((Gyre.Online.law_map _ _).trans
      (congrArg _ (law_sample _)))).trans ?_
    rw [PMF.bind_map, PMF.bind_apply]
    refine tsum_congr fun rho => congrArg _ ?_
    refine (congrArg (· True) (Gyre.Online.law_bind _ _)).trans ?_
    exact (congrArg (fun z : PMF _ => z.bind _ True) (law_sample _)).trans (PMF.bind_apply _ _ _)
  rw [e]
  simp only [keyed, mean_unif, mean_box, Common.Stock.key, Common.mean_bind', Common.mean_pure', hw]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun s1 => congrArg _ (funext fun s2 => ?_)))
  refine (ahead H 𝒜 rho (E rho) _ (modq s1) [] (K rho (E rho) _)).trans (Eq.trans ?_ (play_eq H E strong _ (rho, E rho) (s1, s2) _).symm)
  simp only [play, id, bind_assoc]
  rw [probH, distH_call_bind, ← probH]
  have h := run_eq H rho (E rho) (s1, s2) (K rho (E rho) (Common.image (E rho) (s1, s2)))
    (Gyre.Online.wins H (.of (rho, E rho) (Common.image (E rho) (s1, s2))) strong) (fun f st log h => hK rho _ f st log h)
    (𝒜 rho (E rho) (Common.image (E rho) (s1, s2)) []) ⟨fun _ => prepare (E rho), [], [], false⟩ [] ⟨rfl, fun f => by simp⟩
  exact h

theorem drawn_calls {Q β : Type} {R : Q → Type} (c : Q → Bool) (p : Coin.P α) (f : α → Common.Prog Q R β) (n : ℕ)
    (h : ∀ a, (f a).Calls c n) : (drawn H p >>= f).Calls c n := by
  induction p with
  | ret a => exact h a
  | coin m k ih => exact ih
  | ask x k ih => exact ih _
theorem online_calls (z : Coin.Prog Call Call.Reply Forgery) : ∀ ts n, z.Calls (· matches .message ..) n →
    (online H z ts).Calls Sum.isRight n := by
  induction z with
  | ret f => exact fun _ _ _ => trivial
  | coin m k ih => exact fun ts n h i => ih i ts n (h i)
  | ask x k ih =>
    intro ts n h
    cases x with
    | hash x => exact ih _ ts n (h.2 _)
    | step i => exact drawn_calls H _ _ _ n fun r => ih _ _ n (h.2 _)
    | message i m =>
      simp only [online]
      split
      · exact ⟨h.1, fun s => drawn_calls H _ _ _ _ fun r => ih _ _ _ (h.2 _)⟩
      · exact ih _ ts n (Calls.mono (h.2 _) (Nat.sub_le _ _))
end Gyre.Async.Circuit.Same

namespace Gyre.Async.Circuit
open Gyre.Async.Circuit.Same Classical
theorem online_holds : Online := fun H E 𝒜 =>
  ⟨keyed_eq H false wins (fun rho A t f ms _ => verify rho A t f >>= fun b => pure (b && decide (f.msg ∉ ms)))
      (fun _ _ _ _ => rfl) E 𝒜 fun rho t f st log h => (verify_eq H rho (E rho) t f _).trans (by rw [h.1]; rfl),
    keyed_eq H true winsStrongly (fun rho A t f _ made => verify rho A t f >>= fun b => pure (b && decide (f ∉ made)))
      (fun _ _ _ _ => rfl) E 𝒜 fun rho t f st log h => (verify_eq H rho (E rho) t f _).trans (by rw [h.2]; rfl),
    fun N h pk => online_calls H _ _ N (h _ _ _ _)⟩
end Gyre.Async.Circuit
