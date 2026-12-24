import Refine.MoulinMajorityFull.Proof.CoordinatorClaim
import MoulinMajority.Proof.CallWalkEarly
open Refine.MoulinMajorityFull
noncomputable section
namespace MoulinMajority.ByteBlame.Ahead
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Road
variable {G : Setup} {α β γ σ Q : Type} {R : Q → Type}

theorem lawOn_bind (ans : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) : ∀ s,
    distOn ans (p.bind f) s = (distOn ans p s).bind fun y => distOn ans (f y.1) y.2 := by
  induction p with
  | ret a => intro s; simp [distOn, Prog.bind]
  | draw d k ih => intro s; simp only [distOn, Prog.bind, ih, PMF.bind_bind]
  | ask x k ih => intro s; simp only [distOn, Prog.bind, ih, PMF.bind_bind]
def Rets (P : α → Prop) : Prog Q R α → Prop | .ret a => P a | .draw _ k => ∀ b, Rets P (k b) | .ask _ k => ∀ r, Rets P (k r)
theorem rets_true (p : Prog Q R α) : Rets (fun _ => True) p := by induction p <;> simp_all [Rets]
theorem rets_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Rets P (f a)) : Rets P (p.bind f) := by
  induction p <;> simp_all [Rets, Prog.bind]
theorem mean_bind (ans : (x : Q) → σ → PMF (R x × σ)) (μ : PMF γ) {P : α → Prop} {f : α → Prog Q R β} {g : γ → α → Prog Q R β}
    (u : ∀ a, P a → ∀ s, distOn ans (f a) s = μ.bind fun b => distOn ans (g b a) s) (p : Prog Q R α) (h : Rets P p) : ∀ s,
    distOn ans (p.bind f) s = μ.bind fun b => distOn ans (p.bind (g b)) s := by
  induction p with
  | ret a => exact u a h
  | draw d k ih => intro s; simp only [distOn, Prog.bind, ih _ (h _)]; exact PMF.bind_comm ..
  | ask x k ih => intro s; simp only [distOn, Prog.bind, ih _ (h _)]; exact PMF.bind_comm ..
def Mean (μ : PMF γ) (p : Coordinator G α) (q : γ → Coordinator G α) : Prop :=
  ∀ (σ : Type) ans m (s : σ), distOn ans (p m) s = μ.bind fun b => distOn ans (q b m) s
variable {μ : PMF γ}
theorem mean_const (p : Coordinator G α) : Mean μ p fun _ => p := fun _ _ _ _ => (PMF.bind_const ..).symm
theorem Mean.after {P : α → Prop} {p : Coordinator G α} {f : α → Coordinator G β} {g : γ → α → Coordinator G β}
    (h : ∀ m, Rets (fun y => P y.1) (p m)) (u : ∀ a, P a → Mean μ (f a) (g · a)) : Mean μ (p >>= f) fun b => p >>= g b :=
  fun σ ans m s => mean_bind ans μ (P := fun y : α × CoordRuns G => P y.1) (f := fun y : α × CoordRuns G => f y.1 y.2)
    (g := fun b (y : α × CoordRuns G) => g b y.1 y.2)
    (fun a c s => u a.1 c σ ans a.2 s) (p m) (h m) s
theorem mean_after (p : Coordinator G α) {f : α → Coordinator G β} {g : γ → α → Coordinator G β} (u : ∀ a, Mean μ (f a) (g · a)) :
    Mean μ (p >>= f) fun b => p >>= g b := Mean.after (P := fun _ => True) (fun _ => rets_true _) fun a _ => u a
theorem Mean.before {p : Coordinator G α} {q : γ → Coordinator G α} (h : Mean μ p q) (f : α → Coordinator G β) :
    Mean μ (p >>= f) fun b => q b >>= f := fun σ ans m s => by
  refine (lawOn_bind ans (p m) _ s).trans ?_
  rw [h, PMF.bind_bind]
  exact congrArg _ (funext fun b => (lawOn_bind ans (q b m) (fun y : α × CoordRuns G => f y.1 y.2) s).symm)
theorem Mean.ite {c : Prop} [Decidable c] {p p' : Coordinator G α} {q q' : γ → Coordinator G α} (h : Mean μ p q) (h' : Mean μ p' q') :
    Mean μ (if c then p else p') fun b => if c then q b else q' b := by split_ifs <;> assumption
def sixty : PMF Bytes := (unif (Fin 64 → Fin 256)).map List.ofFn
theorem drawn_bind (n : ℕ) (f : Bytes → Coordinator G α) (m) :
    (drawn n >>= f) m = .draw (unif (Fin n → Fin 256)) fun x => f (List.ofFn x) m := rfl
theorem mean_drawn (f : Bytes → Coordinator G α) : Mean sixty (drawn 64 >>= f) f := fun _ _ _ _ => by
  rw [drawn_bind, distOn, sixty, PMF.bind_map]; rfl
theorem taking_n (l : Link G) (v : View G) (m) : Rets (fun y => y.1.1.n = l.n + 1) (taking l v m) := by
  unfold taking
  dsimp only
  split_ifs <;> exact rets_bind _ fun _ => rets_bind _ fun _ => rets_bind _ fun _ => rfl
def early' (n : ℕ) (nu dr : Bytes) : PMF (Bytes × Bytes) :=
  if n ≤ 1 then sixty.bind fun x => sixty.map (x, ·) else if n = 2 then sixty.map (nu, ·) else PMF.pure (nu, dr)
variable {key : KeyInfo} {l : Link G} {h : RoundLog G}
theorem earlyOn_fly (task nu dr s f v r c) : coordBeforeCommitOn key task nu dr (.send s f) l h v r c =
    gather l v (l.n = 0) (fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>= fun y =>
      let x := sortMessages l y.1 fun j d => (parts l j d).isSome; let c := if l.n = 0 then y.2 else c; let M := cutAll l y.1
      if x.Nonempty then pure (.inl x) else (if l.n = 1 then pure nu else if l.n = 2 then pure dr else wording key l h r M) >>= fun word =>
        taking l (viewOf l h M word) >>= fun u =>
        let h' : RoundLog G := h ++ [(l, M, viewOf l h M word, u.2.1)]
        let p := coordBeforeCommitOn key task nu dr (f u.2.1 u.2.1.list) u.1 h' (viewOf l h M word) u.2.1 c
        if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (Road.bodies l.task M) then h'.discloseAndReplay l c >>= fun y => pure (.inl y) else
        if l.n = 3 then auditStep l h h' M r c p else p := by
  rw [coordBeforeCommitOn]
  congr 1
  funext ⟨w, at'⟩
  refine if_congr Iff.rfl rfl ?_
  rw [apply_ite (fun p : Coordinator G Bytes => p >>= _), apply_ite (fun p : Coordinator G Bytes => p >>= _)]
  refine ite_congr rfl (fun _ => rfl) fun a => ite_congr rfl (fun _ => rfl) fun b => ?_
  rw [wording, if_neg (not_or.2 ⟨a, b⟩), apply_ite (fun p : Coordinator G Bytes => p >>= _)]
  rfl
theorem early_mean (task : Bytes) (p : PreCommit G (PrepResult G)) : ∀ (l : Link G) h v r c nu dr,
    Mean (early' l.n nu dr) (coordBeforeCommit key task p l h v r c) fun b => coordBeforeCommitOn key task b.1 b.2 p l h v r c := by
  induction p with
  | done κ => intros; simp only [coordBeforeCommit, coordBeforeCommitOn]; exact mean_const _
  | fail => intros; simp only [coordBeforeCommit, coordBeforeCommitOn]; exact mean_const _
  | ask x => exact x.elim
  | send s f ih =>
    intro l h v r c nu dr
    rw [Road.early_fly_eq]
    simp only [earlyOn_fly]
    refine mean_after _ fun y => (mean_const _).ite ?_
    have tail (word nu dr) := Mean.after (μ := early' (l.n + 1) nu dr) (P := fun u : Link G × Broadcast G × Cut G => u.1.n = l.n + 1)
      (p := taking l (viewOf l h (cutAll l y.1) word)) (taking_n l (viewOf l h (cutAll l y.1) word))
      (f := fun u => let h' : RoundLog G := h ++ [(l, cutAll l y.1, viewOf l h (cutAll l y.1) word, u.2.1)]
        let p := coordBeforeCommit key task (f u.2.1 u.2.1.list) u.1 h' (viewOf l h (cutAll l y.1) word) u.2.1 (if l.n = 0 then y.2 else c)
        if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (Road.bodies l.task (cutAll l y.1)) then h'.discloseAndReplay l (if l.n = 0 then y.2 else c) >>= fun y => pure (.inl y) else
        if l.n = 3 then auditStep l h h' (cutAll l y.1) r (if l.n = 0 then y.2 else c) p else p)
      (g := fun b u => let h' : RoundLog G := h ++ [(l, cutAll l y.1, viewOf l h (cutAll l y.1) word, u.2.1)]
        let p := coordBeforeCommitOn key task b.1 b.2 (f u.2.1 u.2.1.list) u.1 h' (viewOf l h (cutAll l y.1) word) u.2.1 (if l.n = 0 then y.2 else c)
        if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (Road.bodies l.task (cutAll l y.1)) then h'.discloseAndReplay l (if l.n = 0 then y.2 else c) >>= fun y => pure (.inl y) else
        if l.n = 3 then auditStep l h h' (cutAll l y.1) r (if l.n = 0 then y.2 else c) p else p) fun u e => by
      have := ih u.2.1 u.2.1.list u.1 (h ++ [(l, cutAll l y.1, viewOf l h (cutAll l y.1) word, u.2.1)]) (viewOf l h (cutAll l y.1) word) u.2.1
        (if l.n = 0 then y.2 else c) nu dr
      rw [e] at this
      exact (mean_const _).ite (Mean.ite (mean_after _ fun _ => (mean_const _).ite (mean_after _ fun _ => (mean_const _).ite this)) this)
    by_cases a : l.n = 1
    · intro σ ans m s
      rw [wording, if_pos (.inl a), mean_drawn, early', if_pos a.le, PMF.bind_bind]
      refine congrArg _ (funext fun x => (tail x x dr σ ans m s).trans ?_)
      rw [early', if_neg (by omega), if_pos (by omega), PMF.bind_map, PMF.bind_map]
      simp only [if_pos a]; rfl
    by_cases b : l.n = 2
    · intro σ ans m s
      rw [wording, if_pos (.inr b), mean_drawn, early', if_neg (show ¬ l.n ≤ 1 by omega), if_pos b, PMF.bind_map]
      refine congrArg _ (funext fun x => (tail x nu x σ ans m s).trans ?_)
      rw [early', if_neg (show ¬ l.n + 1 ≤ 1 by omega), if_neg (show ¬ l.n + 1 = 2 by omega), PMF.pure_bind]
      simp only [if_neg a, if_pos b]; rfl
    simp only [if_neg a, if_neg b]
    rw [show early' l.n nu dr = early' (l.n + 1) nu dr by unfold early'; split_ifs <;> first | rfl | omega]
    exact mean_after _ fun word => tail word nu dr
abbrev Like (p q : Coordinator G α) : Prop := Mean (PMF.pure ()) p fun _ => q
theorem batch_like (a : CorruptReply G) (S i K n) : Like (batch a S i K n) (batchOn a S i K n) := fun σ ans m s => by
  have : Mean (early' 0 [] []) (batch a S i K n) _ := mean_after _ fun _ => mean_after _ fun _ => mean_after _ fun _ =>
    (early_mean _ _ _ _ _ _ _ [] []).before _
  rw [this, PMF.pure_bind, batchOn, mean_drawn, early', if_pos (Nat.zero_le _), PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [mean_drawn, PMF.bind_map]
  rfl
theorem life_like (a : CorruptReply G) (K : ℕ) : ∀ n p, Like (lifetime a K n p) (lifetimeOn a K n p)
  | 0, _ => mean_const _
  | n + 1, p => by
    rw [lifetime, lifetimeOn]
    refine mean_after _ fun z => ?_
    rcases p.pick a.key.committee z.search with ⟨p', _ | _ | ⟨i, S⟩⟩
    · exact mean_const _
    · exact mean_const _
    · intro σ ans m s
      dsimp only
      refine ((batch_like a _ _ _ _).before _ σ ans m s).trans ?_
      rw [PMF.pure_bind]
      exact mean_after _ (fun y => (life_like a K n _).before _) σ ans m s
end MoulinMajority.ByteBlame.Ahead

open MoulinMajority.ByteBlame.Ahead in
theorem Refine.MoulinMajorityFull.Coordinator.ahead : Ahead := fun _ _ σ ans s =>
  (mean_after _ (fun a => (life_like a _ _ _).before _) σ ans _ s).trans (PMF.pure_bind ..)
