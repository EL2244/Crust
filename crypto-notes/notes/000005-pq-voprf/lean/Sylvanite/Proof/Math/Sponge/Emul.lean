import Sylvanite.Spec.Sponge.Emul
import Sylvanite.Spec.Final.Batch
import Sylvanite.Spec.Final.Password
import Sylvanite.Proof.Math.Final.Basic
/-!
Each game treats the adversary as one stateful program and never uses its own operations. So the
game behind an emulation is the game of the adversary with the emulation built in.
-/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M M' : Model Q R} {G G' σ α β Leak : Type} {RG : G → Type}
  {RG' : G' → Type}

namespace Emul
variable (X : Emul M M')

theorem sim_hon (c : Comp Q R α) (t) :
    (hon c : M.Prog α).sim X.onProg t = (·, t) <$> (hon c : M'.Prog α) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query (R := SumR M'.RE R) (.inr q)) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem sim_alone (c : M.Prog α) (t) :
    (alone c : M.Adv G RG α).sim X.onAdv t = alone (c.sim X.onProg t) := by
  induction c generalizing t with
  | pure a => rfl
  | query q k ih =>
    rw [sim_query, alone_bind]
    exact congrArg (alone (X.onProg q t) >>= ·) (funext fun o => ih o.1 o.2)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b t)

/-- `c` and `c'` are the same program, which uses no operation of the adversary. -/
def Pass (c : M.Adv G RG α) (c' : M'.Adv G RG α) : Prop :=
  ∀ t, c.sim X.onAdv t = (·, t) <$> c'

variable {X}
theorem Pass.pure (a : α) : X.Pass (RG := RG) (Pure.pure a) (Pure.pure a) := fun _ => rfl
theorem Pass.call (q : G) : X.Pass (RG := RG) (call q) (call q) := fun _ => sim_ask ..
theorem Pass.coin (p : PMF α) : X.Pass (RG := RG) (coin p) (coin p) := fun _ => rfl
theorem Pass.hon (c : Comp Q R α) : X.Pass (RG := RG) (alone (hon c)) (alone (hon c)) := fun t => by
  rw [sim_alone, sim_hon, alone_map]
theorem Pass.bind {c c'} {f : α → M.Adv G RG β} {f'} (h : X.Pass c c')
    (hf : ∀ a, X.Pass (f a) (f' a)) : X.Pass (c >>= f) (c' >>= f') := fun t => by
  rw [sim_bind, h t, bind_map_left, map_bind]; exact congrArg _ (funext fun a => hf a t)
theorem Pass.map {c : M.Adv G RG α} {c'} (h : X.Pass c c') (f : α → β) :
    X.Pass (f <$> c) (f <$> c') := h.bind fun _ => .pure _
theorem Pass.ite {p : Prop} [Decidable p] {a b : M.Adv G RG α} {a' b'} (h : X.Pass a a')
    (h' : X.Pass b b') : X.Pass (if p then a else b) (if p then a' else b') := by
  split_ifs <;> assumption
theorem Pass.every {ι} (l : List ι) {f : ι → M.Adv G RG Bool} {f'} (h : ∀ i, X.Pass (f i) (f' i)) :
    X.Pass (every (l.map f)) (every (l.map f')) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => exact (h a).bind fun _ => ih.bind fun _ => .pure _

theorem sim_wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {k'} (h : ∀ q s, X.Pass (k q s) (k' q s))
    (A : M.Adv G RG α) (s : σ) (t) : (wrap k A s).sim X.onAdv t =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> wrap k' (A.sim X.onAdv t) s := by
  induction A generalizing s t with
  | pure a => rfl
  | query q f ih =>
    rw [← ask_bind, wrap_bind, sim_bind, sim_bind, wrap_bind, map_bind, sim_ask]
    simp only [ih]
    rcases q with q | q
    · rw [← alone_ask, wrap_alone, sim_map, sim_alone, sim_ask, onAdv, wrap_alone, bind_map_left,
        bind_map_left]
    · rw [onAdv, wrap_map, wrap_call, bind_map_left]
      exact (congrArg (· >>= _) ((congrArg (sim X.onAdv · t) (wrap_call k q s)).trans (h q s t))).trans
        (bind_map_left ..)
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b s t)

theorem adv_wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {k'} (h : ∀ q s, X.Pass (k q s) (k' q s))
    {f : α × σ → M.Adv G' RG' β} {f'} (hf : ∀ o, X.Pass (f o) (f' o)) (A : M.Adv G RG α) (s : σ) :
    X.adv (wrap k A s >>= f) = wrap k' (X.adv A) s >>= f' := by
  simp only [adv, sim_bind, sim_wrap h, hf _ _, wrap_map, bind_map_left, map_bind, Functor.map_map,
    id_map']

theorem adv_wrap_fst {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {k'}
    (h : ∀ q s, X.Pass (k q s) (k' q s)) (A : M.Adv G RG α) (s : σ) :
    X.adv (Prod.fst <$> wrap k A s) = Prod.fst <$> wrap k' (X.adv A) s :=
  adv_wrap h (fun _ => .pure _) A s

variable (X)
theorem sim_serve (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) (t) :
    (serve h A s).sim X.onProg t =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> serve h (A.sim X.onAdv t) s := by
  induction A generalizing s t with
  | pure a => rfl
  | query q f ih =>
    rw [← ask_bind, serve_bind, sim_bind, sim_bind, serve_bind, map_bind, sim_ask]
    simp only [ih]
    rcases q with q | q
    · rw [← alone_ask, serve_alone, sim_map, sim_ask, onAdv, serve_alone, bind_map_left,
        bind_map_left]
    · rw [onAdv, serve_map, serve_call, bind_map_left]
      exact (congrArg (· >>= _) ((congrArg (sim X.onProg · t) (serve_call h q s)).trans
        (X.sim_hon _ t))).trans (bind_map_left ..)
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b s t)

/-- Emulation passes through honest parties and an honest judge. -/
theorem prog_judged (h : ∀ q, σ → Comp Q R (RG q × σ)) (f : α × σ → Comp Q R β)
    (A : M.Adv G RG α) (s : σ) : X.prog (serve h A s >>= fun o => hon (f o)) =
      serve h (X.adv A) s >>= fun o => hon (f o) := by
  simp only [prog, adv, sim_bind, sim_serve, sim_hon, serve_map, bind_map_left, map_bind,
    Functor.map_map, id_map']

theorem prog_serve (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    X.prog (serve h A s) = serve h (X.adv A) s := by
  simpa using X.prog_judged h .pure A s

theorem prog_serve_fst (h : ∀ q, σ → Comp Q R (RG q × σ)) (A : M.Adv G RG α) (s : σ) :
    X.prog (Prod.fst <$> serve h A s) = Prod.fst <$> serve h (X.adv A) s :=
  X.prog_judged h (fun o => .pure o.1) A s

/-! ### Costs -/

theorem calls {A : M.Adv G RG α} {w n} (h : Calls A w n) : Calls (X.adv A) w n := by
  refine Calls.map (Cost.sim ?_ h _) _
  rintro (q | q) t
  exacts [Calls.alone .., (Calls.call w q).map _]

variable {X} in
theorem Cheap.hashes {κ} (hX : X.Cheap κ) (hκ : 1 ≤ κ) {A : M.Adv G RG α} {n} (h : Hashes A n) :
    Hashes (X.adv A) (κ * n) := by
  refine Hashes.map (Cost.sim ?_ (Cost.smul κ h) _) _
  rintro ((e | q) | q) t
  · exact Hashes.alone (hX e t)
  · exact Hashes.alone (((cost_hon (Cost.ask q)).map _).mono (by simpa using hκ))
  · exact ((Hashes.call q).map _).mono (Nat.zero_le _)

/-! ### The games -/
variable (S : Scheme Q R Leak)
open Scheme

theorem noted (q b) : X.Pass (S.noted q b) (S.noted q b) := (Pass.call q).map _

theorem omu (A : M.Adv Srv (Srv.Ans Leak) Forgery) : X.adv (S.omu A) = S.omu (X.adv A) := by
  classical
  exact adv_wrap (X.noted S) (fun _ => .ite (.every _ fun _ => (Pass.call _).map _) (.pure _)) A _

theorem trans (b q u) : X.Pass (trans (Leak := Leak) b q u) (trans b q u) := by
  cases q
  exacts [(Pass.call _).map _, .ite (.pure _) ((Pass.call _).bind fun _ => (Pass.call _).bind fun _ => .pure _)]

theorem victim (q s) : X.Pass (S.victim q s) (S.victim q s) := by
  cases q with
  | srv q => exact (X.noted S _ _).map _
  | enrol D => exact .ite (.pure _) ((Pass.coin _).map _)
  | steal i t => simp only [Scheme.victim]; cases s.pw; exacts [.pure _, (Pass.call _).map _]
  | watch i t => simp only [Scheme.victim]; cases s.pw; exacts [.pure _, (X.noted S _ _).map _]
  | start i t => simp only [Scheme.victim]; cases s.pw; exacts [.pure _, (X.noted S _ _).map _]
  | cli q => exact (Pass.hon _).map _

theorem pw (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) : X.adv (S.pw g p A) = S.pw g p (X.adv A) :=
  adv_wrap (X.victim S) (fun _ => .pure _) A _

theorem leftRight (b q s) : X.Pass (leftRight (Leak := Leak) b q s) (leftRight b q s) := by
  rcases q with _ | ⟨_, _, _, _, _⟩ | _
  exacts [(Pass.call _).map _, .ite (.pure _) ((Pass.call _).map _), (Pass.call _).map _]

theorem pairs (b q s) : X.Pass (pairs (Leak := Leak) b q s) (pairs b q s) := by
  cases q
  exacts [((Pass.call _).map _).map _,
    .ite (.pure _) ((Pass.call _).bind fun _ => (Pass.call _).bind fun _ => .pure _),
    (Pass.call _).bind fun _ => .pure _]

theorem batch (m b q s) : X.Pass (batch (Leak := Leak) m b q s) (batch m b q s) := by
  cases q
  exacts [((Pass.call _).map _).map _, .ite (.pure _) ((Pass.call _).map _), (Pass.call _).map _,
    .pure _]

/-! ### The ideal world of POPRF -/
section ideal
variable {Q₀ : Type} {R₀ : Q₀ → Type} {N : Model Q₀ R₀} (Y : Simulator M' N Leak)

theorem simStep_call (b q t y f) : S.simStep (X.simulator Y) b (.inr q) ((t, y), f) =
    (fun o => (o.1, (t, o.2.1), o.2.2)) <$> S.simStep Y b (.inr q) (y, f) := by
  simp only [simStep, simulator, serve_map, Functor.map_map]

theorem idealCall (b q t y f) : S.idealCall (X.simulator Y) b q ((t, y), f) =
    (fun o => (o.1, (t, o.2.1), o.2.2)) <$> S.idealCall Y b q (y, f) := by
  have key := X.simStep_call S Y
  have swap : ∀ {γ δ : Type} (u : γ → δ) (c : N.Prog (γ × Y.σ × Fn)),
      (fun o => (u o.1, o.2)) <$> (fun o => (o.1, (t, o.2.1), o.2.2)) <$> c =
        (fun o => (o.1, (t, o.2.1), o.2.2)) <$> (fun o => (u o.1, o.2)) <$> c := fun u c => by
    simp only [Functor.map_map]
  cases q with
  | eval i g r =>
    refine (congrArg (· >>= _) (key ..)).trans ((bind_map_left ..).trans (Eq.trans ?_ (map_bind ..).symm))
    refine congrArg _ (funext fun ⟨⟨l, ok⟩, y, f⟩ => ?_)
    cases ok
    · rfl
    · exact (congrArg (_ <$> ·) (key ..)).trans 
        (swap (fun a : Bytes => (l, some a)) (S.simStep Y _ (.inr (.respond i g r)) (y, f)))
  | value i g x =>
    refine (congrArg (· >>= _) (key ..)).trans ((bind_map_left ..).trans (Eq.trans ?_ (map_bind ..).symm))
    refine congrArg _ (funext fun ⟨⟨l, ok⟩, y, f⟩ => ?_)
    cases ok <;> rfl
  | check i g x z =>
    refine (congrArg (· >>= _) (key ..)).trans ((bind_map_left ..).trans (Eq.trans ?_ (map_bind ..).symm))
    refine congrArg _ (funext fun ⟨⟨l, ok⟩, y, f⟩ => ?_)
    refine congrArg (Comp.sample _) (funext fun o => ?_)
    exact (congrArg (_ <$> ·) (key ..)).trans 
      (swap (fun a : List Leak => (a, ok && decide (o.1 = z)))
        (S.simStep Y b (.inr (.verdict i g _ _ _)) (y, o.2)))
  | session i g xs sh =>
    refine (congrArg (· >>= _) (key ..)).trans ((bind_map_left ..).trans (Eq.trans ?_ (map_bind ..).symm))
    refine congrArg _ (funext fun ⟨⟨l, rq, rs, ok⟩, y, f⟩ => ?_)
    cases ok <;> cases sh <;> rfl
  | _ => exact key ..

theorem idealStep_alone (c : M'.Prog α) (b y f) :
    (alone c : M'.Adv Srv (Srv.Ans Leak) α).sim (S.idealStep Y) (b, y, f) =
      (fun o => (o.1.1, b, o.1.2, o.2)) <$>
        serve (S.limited b) (c.sim (fun q => Y.step (.inl q)) y) f := by
  induction c generalizing y f with
  | pure a => rfl
  | query q k ih =>
    rw [sim_query, serve_bind, map_bind, ← ask_bind, alone_bind, sim_bind]
    refine (congrArg (· >>= _) (sim_ask (S.idealStep Y) (.inl q) _)).trans ?_
    refine (bind_map_left ..).trans ((bind_map_left ..).trans ?_)
    exact congrArg _ (funext fun o => ih ..)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun a => ih a y f)

theorem sim_ideal (A : M.Adv Srv (Srv.Ans Leak) α) (b t y f) :
    A.sim (S.idealStep (X.simulator Y)) (b, (t, y), f) =
      (fun o => (o.1.1, o.2.1, (o.1.2, o.2.2.1), o.2.2.2)) <$>
        (A.sim X.onAdv t).sim (S.idealStep Y) (b, y, f) := by
  induction A generalizing b t y f with
  | pure a => rfl
  | query q k ih =>
    rw [sim_query, sim_query, sim_bind, map_bind]
    rcases q with q | q
    · rw [onAdv, idealStep_alone, bind_map_left]
      simp only [idealStep, simStep, simulator, serve_map, Functor.map_map, bind_map_left]
      exact congrArg _ (funext fun o => ih ..)
    · rw [onAdv, sim_map, bind_map_left]
      refine Eq.trans ?_ (congrArg (· >>= _) (sim_ask (S.idealStep Y) (.inr q) _)).symm
      simp only [idealStep, idealCall]
      refine (bind_map_left ..).trans ((bind_map_left ..).trans (Eq.trans ?_ (bind_map_left ..).symm))
      exact congrArg _ (funext fun o => ih ..)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun a => ih a b t y f)

theorem ideal (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.ideal (X.simulator Y) A = S.ideal Y (X.adv A) := by
  have := X.sim_ideal S Y A {} X.init Y.init {}
  rw [Scheme.ideal, Scheme.ideal, adv, sim_map]
  refine congrArg _ ((congrArg _ this).trans ((Functor.map_map ..).trans ?_))
  rw [Functor.map_map]
end ideal

end Emul
end Sylvanite.Final
