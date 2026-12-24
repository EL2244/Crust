import Sylvanite.Proof.Impl.ReduceSpongeTimed
import Sylvanite.Proof.Math.Sample.Small
import Sylvanite.Spec.Cost.Claims
import Sylvanite.Proof.Math.Sponge.Secure
import Sylvanite.Proof.Math.Sponge.Shake
/-! The simulator code answers as `Sponge.sim` does. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost.Sim
open Final Model Leak Impl _root_.Sylvanite.Comp
open _root_.Sylvanite.Shake (State Cap lanes)
variable {α σ : Type} {l : ℕ} {s : sponge.Sim} {t : Sponge.Tab Block Cap}
  (O : Bytes → σ → PMF (Block × σ))

theorem erase_tick (n) : eraseP (tick n) = .pure () := rfl
theorem erase_bind {β} (c : timed.Prog α) (f : α → timed.Prog β) :
    eraseP (c >>= f) = eraseP c >>= fun a => eraseP (f a) := subst_bind ..
theorem erase_map {β} (f : α → β) (c : timed.Prog α) : eraseP (f <$> c) = f <$> eraseP c :=
  subst_map ..
theorem run_draw {β} (n) (f : (Fin n → Word) → Comp Bytes (fun _ => Block) β) (L : σ) :
    (eraseP (draw n) >>= f).run O L = (PMF.uniformOfFintype _).bind fun v => (f v).run O L := by
  induction n with
  | zero =>
    refine .trans ?_ (congrArg _ (funext fun v => congrArg (fun v => (f v).run O L)
      (Subsingleton.elim Fin.elim0 v)))
    exact (PMF.bind_const ..).symm
  | succ n ih =>
    rw [uniform_fin_succ, PMF.bind_bind]
    simp only [draw, erase_bind, erase_tick, pure_bind', erase_map, bind_assoc, bind_map_left,
      PMF.bind_map]
    rw [show eraseP (coin (PMF.uniformOfFintype Word)) = coin _ from rfl, coin_bind, run_sample]
    exact congrArg _ (funext fun w => ih _)
theorem erase_exec {m : Result α} {P} (h : WP.spec m P) :
    ∃ a, P a ∧ ∀ t d, eraseP (exec m t d) = .pure a := by
  obtain ⟨a, rfl, ha⟩ := WP.spec_imp_exists h
  exact ⟨a, ha, fun _ _ => by simp only [exec, Option.ofResult]; rfl⟩

abbrev Alike (l : ℕ) (o : (State × sponge.Sim) × σ) (o' : (State × Sponge.Tab Block Cap) × σ) :
    Prop := o.1.1 = o'.1.1 ∧ Rep l o.1.2 o'.1.2 ∧ o.2 = o'.2

theorem loose (h : Rep l s t) (f : State → State × State) (L : σ) : Lift (Alike l) 0
    ((eraseP (draw 25 >>= fun v => (lanes.symm v, ·) <$>
      record s (f (lanes.symm v)).1 (f (lanes.symm v)).2)).run O L)
    (((fun y => (y, { t with pairs := f y :: t.pairs })) <$>
      coin (PMF.uniformOfFintype State)).run O L) := by
  rw [erase_bind, run_draw, run_map, run_coin, PMF.map_comp,
    ← Sample.uniform_map_equiv lanes.symm, PMF.map_comp]
  refine .bind_same _ fun v _ => ?_
  obtain ⟨a, ha, e⟩ := erase_exec (record_spec h (toArr (f (lanes.symm v)).1)
    (toArr (f (lanes.symm v)).2))
  rw [erase_map, record, e]
  exact .pure ⟨rfl, by simpa using ha, rfl⟩

theorem answer_lift (h : Rep l s t) (hl : 136 * l ≤ Usize.max) (q) (L : σ) :
    Lift (Alike l) 0 ((eraseP (answer q s)).run O L) ((Shake.sponge.sim l q t).run O L) := by
  cases q with
  | fwd x =>
    obtain ⟨o, ho, e⟩ := erase_exec (probe_spec h hl (toArr x))
    rw [ofArr_toArr] at ho
    simp only [answer, erase_bind, erase_tick, e, pure_bind', Sponge.sim]
    cases o with
    | Known y => rw [show t.pairs.lookup x = _ from ho]; exact .pure ⟨rfl, h, rfl⟩
    | Loose => rw [ho.1, ho.2]; exact loose O h (x, ·) L
    | Extend p m =>
      obtain ⟨h1, n, h2, hp, hm, -⟩ := ho
      rw [h1, h2]
      have last : ∀ (a : Block) (L : σ), Lift (Alike l) 0 ((eraseP (draw 8 >>= fun c => ((a, c), ·) <$>
          exec (sponge.extend s (toArr x) (toArr (a, c)) p)
            (Of.sylvanite_reduce.sponge.extend.tr s (toArr x) (toArr (a, c)) p) s)).run O L)
          ((coin (PMF.uniformOfFintype Cap) >>= fun c => Pure.pure ((a, c), (⟨(x, (a, c)) :: t.pairs,
            ⟨c, n.path ++ [Shake.sponge.xor n.out x.1], a⟩ :: t.nodes⟩ : Sponge.Tab Block Cap))).run O L) := by
        intro a L
        rw [erase_bind, run_draw, coin_bind, run_sample]
        refine .bind_same _ fun c _ => ?_
        obtain ⟨r, hr, e⟩ := erase_exec (extend_spec h (toArr x) (toArr (a, c)) p _ hp)
        rw [erase_map, e]
        exact .pure ⟨rfl, by simpa using hr, rfl⟩
      dsimp only
      rw [show Shake.sponge.unpad _ = _ from hm.symm, erase_bind]
      cases m with
      | none =>
        rw [Option.elim, run_draw]
        exact .bind_same _ fun a _ => last a L
      | some m => exact .bind_same (O (bytesV m.val) L) fun a _ => last a.1 a.2
  | inv y =>
    obtain ⟨o, ho, e⟩ := erase_exec (back_spec h (toArr y))
    rw [ofArr_toArr] at ho
    simp only [answer, erase_bind, erase_tick, e, pure_bind', Sponge.sim]
    generalize t.pairs.find? _ = r at ho
    rcases o with _ | x <;> rcases r with _ | r
    exacts [loose O h (·, y) L, (nomatch ho), (nomatch ho), .pure ⟨Option.some.inj ho, h, rfl⟩]

theorem step_lift (d : Usize) (hl : 136 * d.val ≤ Usize.max) {s} (h : Holds d.val s t) (q) (L : σ) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ Holds d.val o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((eraseP ((emul d).step (.inr q) s)).run O L) ((Shake.sponge.sim d.val q t).run O L) := by
  have k : ∀ s, Rep d.val s t → Lift (fun o o' => o.1.1 = o'.1.1 ∧ Holds d.val o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((eraseP (Prod.map id some <$> answer q s)).run O L) ((Shake.sponge.sim d.val q t).run O L) :=
    fun s h => by rw [erase_map, run_map]; exact .map_left (answer_lift O h hl q L)
  cases s with
  | some s => exact k s h
  | none =>
    obtain ⟨a, ha, e⟩ := erase_exec (start_spec d (by omega))
    simp only [emul, Option.elim, erase_bind, e, pure_bind']
    exact k a (h ▸ ha)

/-- Under any meaning of hash calls and game calls, the code answers as `Sponge.sim` does. -/
theorem same_run {G : Type} {RG : G → Type} (d : Usize) (hl : 136 * d.val ≤ Usize.max)
    (A : timedP.Adv G RG α) (h : ∀ q : (Rom.E ⊕ Bytes) ⊕ G, σ → PMF (SumR (SumR Rom.RE fun _ => Block) RG q × σ))
    (x : σ) : (untimed ((emul d).adv A)).run h x = (viaSim d.val ((dropTicks _).adv A)).run h x := by
  have u : ∀ {β} (c : timed.Prog β) x, (untimed (alone c : timed.Adv G RG β)).run h x =
      (eraseP c).run (fun b => h (.inl (.inr b))) x := by
    intro β c
    induction c with
    | pure a => exact fun _ => rfl
    | query q k ih => rcases q with n | b
                      exacts [ih (), fun x => congrArg (PMF.bind (h _ x)) (funext fun o => ih o.1 o.2)]
    | sample p k ih => exact fun x => congrArg _ (funext fun o => ih o x)
  have v : ∀ {β} (c : Comp Bytes (fun _ => Block) β) x, (alone (hon c) : Rom.Adv G RG β).run h x =
      c.run (fun b => h (.inl (.inr b))) x := by
    intro β c
    induction c with
    | pure a => exact fun _ => rfl
    | query q k ih => exact fun x => congrArg (PMF.bind (h _ x)) (funext fun o => ih o.1 o.2)
    | sample p k ih => exact fun x => congrArg _ (funext fun o => ih o x)
  have main : ∀ s t x, Holds d.val s t → Lift (fun o o' => o.1.1 = o'.1.1.1 ∧ o.2 = o'.2) 0
      ((untimed (A.sim (emul d).onAdv s)).run h x)
      (((A.sim (dropTicks _).onAdv ()).sim (Shake.sponge.emul d.val).onAdv t).run h x) := by
    induction A with
    | pure a => exact fun _ _ _ _ => .pure ⟨rfl, rfl⟩
    | sample p k ih => exact fun s t x e => .bind_same p fun b _ => ih b s t x e
    | query q k ih =>
      intro s t x e
      rcases q with ((n | q) | b) | g
      · exact ih () s t x e
      · show Lift _ 0 (Comp.run h (untimed ((alone ((emul d).step (.inr q) s) : timed.Adv G RG _) >>=
          fun o => (k o.1).sim (emul d).onAdv o.2)) x) (Comp.run h ((alone (hon (Shake.sponge.sim d.val q t)) : Rom.Adv G RG _) >>= fun o =>
          ((k o.1).sim (dropTicks _).onAdv ()).sim (Shake.sponge.emul d.val).onAdv o.2) x)
        rw [untimed, subst_bind, run_bind, run_bind, v]
        refine (Lift.bind (δ := 0) ((u _ x).symm ▸ step_lift _ d hl e q x) ?_).mono (fun _ _ h => h) (by simp)
        rintro ⟨⟨y, s⟩, x⟩ - ⟨⟨_, t⟩, _⟩ - ⟨⟨⟩, e, ⟨⟩⟩
        exact ih y s t x e
      · exact .bind_same _ fun o _ => ih o.1 s t o.2 e
      · exact .bind_same _ fun o _ => ih o.1 s t o.2 e
  simp only [Emul.adv, untimed, subst_map, sim_map, run_map, PMF.map_comp]
  exact close_zero ((main none _ x rfl).close fun _ _ e => Prod.ext e.1 e.2)

/-- Ticks are free; all else is weighed by `w`. -/
abbrev free {Q R} {M : Model Q R} (w : M.E ⊕ Q → ℕ) : (ticking M).E ⊕ Q → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) fun e => w (.inl e)) fun q => w (.inr q)

end Sylvanite.Cost.Sim
