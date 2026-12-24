import RimeCapped.Levers.Proof.Any.Front.Rules
/-! # Any T of N: the code of Refine, and the strings that it sends -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Mid (redraw_refine)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b h : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D} {g : Dig} {u : Rec G}
  {sds : Fin G.ρ.T → Seed} {es : Fin G.ρ.K → Option (Fin G.ρ.J)} {lows : Fin G.ρ.T → LowPads G.ρ}

namespace Refine
abbrev Result (G : Sharing) := Option (Vec 6 Fq × G.ρ.Places × Vec 6 ℤ)
/-- The outcome of one attempt as a function of the coins. -/
def coined (D : Draws G) (A : Mat) (y : Pair) (c : Option (Vec 6 Fq × G.ρ.Places)) (w : D.Coins) : Result G :=
  c.bind fun c => (D.finer A y c.2 w).map (c.1, c.2, ·)
theorem outcome_eq (y : Pair) (c : Option (Vec 6 Fq × G.ρ.Places)) : outcome (D := D) a y c = coined D a.2 y c <$> D.coins := by
  rcases c with _ | c
  · exact (PMF.map_const D.coins none).symm
  · exact PMF.map_comp _ _ _
def shown (s : Opened G) (j : Fin G.ρ.K) (r : Vec 6 Fq × G.ρ.Places × Vec 6 ℤ) : G.ρ.Fine × Kept G.ρ :=
  (steps r.2.1 r.2.2 + s.fine j, ⟨r.1, r.2.1, (s.y j).1, (s.y j).2 + r.2.2⟩)
/-- The table holds the keys of the order that give the offset and the set c. -/
def Ordered (os : G.ρ.Offsets) (T : Table D) (vw : Dig) (sds : Fin G.ρ.T → Seed) (j : Fin G.ρ.K) (x : G.ρ.Low) (o : Option (Fin G.ρ.J))
    (c : Option (Vec 6 Fq × G.ρ.Places)) : Prop :=
  (o = none → c = none) ∧ ∀ e, o = some e → ∃ keys, T.order vw sds j = some keys ∧ c = offer os x keys e
theorem Ordered.grows {A vw j x o c} (k : Ordered A T vw sds j x o c) (gr : Grows T T') : Ordered A T' vw sds j x o c :=
  ⟨k.1, fun e q => let ⟨keys, p, r⟩ := k.2 e q; ⟨keys, gr _ _ p, r⟩⟩
theorem run_finer {A : Mat} {s : Opened G} {j c w} (k : Ordered (G.ρ.offsets s.pk s.file) T s.vw sds j (low (s.sums j) - ∑ m, lows m j) (es j) c)
    (h' : T (cell (.draw s.tk 1 j)) = some w) :
    run (Direct.finer D A s lows sds es j).run T = .pure ((coined D A (s.y j) c w).map (shown s j), T) := by
  have e : (Direct.finer D A s lows sds es j).run = (es j).elim (pure none) fun e => call (cell (.order s.vw sds j)) >>= fun (key : G.ρ.Keys) =>
      (offer (G.ρ.offsets s.pk s.file) (low (s.sums j) - ∑ l, lows l j) key e).elim (pure none) fun I => call (cell (.draw s.tk 1 j)) >>= fun (c : D.Coins) =>
        pure (((D.finer A (s.y j) I.2 c).map (I.1, I.2, ·)).map (shown s j)) := by
    simp only [Direct.finer, need_bind, lift_bind]
    refine congrArg _ (funext fun e => congrArg _ (funext fun key => congrArg _ (funext fun I => congrArg _ (funext fun c => ?_))))
    rcases D.finer A (s.y j) I.2 c with _ | r <;> rfl
  rw [e]
  rcases he : es j with _ | e
  · rw [k.1 he]; exact run_pure _ _
  · obtain ⟨keys, p, q⟩ := k.2 e he
    simp only [Option.elim_some]
    rw [q, run_bind, run_known p, PMF.pure_bind]
    show run ((offer _ _ keys e).elim _ _) T = _
    rcases offer (G.ρ.offsets s.pk s.file) (low (s.sums j) - ∑ l, lows l j) keys e with _ | I
    · rfl
    · simp only [Option.elim_some]
      rw [run_bind, run_known h', PMF.pure_bind]; rfl
theorem refine_run (st : State G) (hg : st.gid = some g) (i : Party G) (s : Opened G) :
    (Direct.onRefine D a h sds es st i (.opened s)).run = (Middle.lows D g s.S s.list sds).run >>= fun o => o.elim (pure none) fun lows =>
      each G.ρ.K (fun j => (Direct.finer D a.2 s lows sds es j).run) >>= fun r => Code.ask D (.view2 s.vw sds es) >>= fun vw =>
        pure (some (fun j => (r j).map (·.1), st.put h i (.refined ⟨{ s with vw := vw }, lows, fun j => (r j).map (·.2)⟩) (st.books i))) := by
  simp only [Direct.onRefine, Direct.refine, hg, need_bind, Option.elim_some, bind_assoc, pure_bind]
  rw [step_bind]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | l
  · rfl
  · simp only [Option.elim_some, lift_bind]
    rfl

/-! ## The sets -/
theorem open_sets : Open t ω (sets (D := D) t u sds es lows) G.ρ.K := by
  have A {o : Spot G → Bool} {n : ℕ} (k : ∀ j, (Code.ask D (.order u.vw sds j)).Calls o n) :
      (sets (D := D) t u sds es lows).Calls o (G.ρ.K * n) := by
    unfold sets
    rcases t.joined u.vw with _ | J
    · refine Prog.Calls.each fun j => ?_
      rcases es j with _ | e
      · trivial
      · exact (k j).map
    · trivial
  exact ⟨(A fun j => (open_ask (t := t) (ω := ω) not_covered_order).1).mono (mul_one _).le, A fun j => (open_ask not_covered_order).2⟩
theorem mem_sets (k : ∀ J ∈ t.joined u.vw, ∀ j, T.order u.vw sds j = some (J.keys j) ∧ J.x j = low (u.sums j) - ∑ m, lows m j ∧ J.os = G.ρ.offsets u.pk u.file) :
    ∀ r ∈ (run (sets (D := D) t u sds es lows) T).support, ∀ j,
      Ordered (G.ρ.offsets u.pk u.file) r.2 u.vw sds j (low (u.sums j) - ∑ m, lows m j) (es j) (r.1 j) := by
  unfold sets
  rcases hJ : t.joined u.vw with _ | J
  · simp only [Option.elim_none]
    refine mem_run_each (P := fun j v S => Ordered (G.ρ.offsets u.pk u.file) S u.vw sds j (low (u.sums j) - ∑ m, lows m j) (es j) v)
      (fun j v S S' gr c => c.grows gr) fun j S _ r hr => ?_
    rcases he : es j with _ | e <;> rw [he] at hr
    · rw [mem_run_pure.1 hr]; exact ⟨fun _ => rfl, nofun⟩
    · obtain ⟨x, hx, q⟩ := mem_lawWith_map.1 hr
      rw [← q]
      exact ⟨nofun, fun e' c => ⟨x.1, (mem_run_call hx).2, by rw [← Option.some.inj c]⟩⟩
  · intro r hr j
    rw [mem_run_pure.1 hr]
    exact ⟨fun c => by simp [c], fun e c => ⟨_, (k J hJ j).1, by simp [c, (k J hJ j).2.1, (k J hJ j).2.2]⟩⟩

/-! ## The step of the middle game -/
/-- The end of the step, and the strings that the party's own pads give. -/
def tail (t : St G) (h : ℕ) (u : Rec G) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (lows : Fin G.ρ.T → LowPads G.ρ)
    (r : Fin G.ρ.K → Result G) (v : Fin G.ρ.K → G.ρ.Fine) (w : Dig × Table D) : Done D (Fin G.ρ.K → Option G.ρ.Fine) :=
  (some (fun j => (r j).map fun _ => v j, t.put h (u.refined sds es lows r v w.1)), w.2)
def padded (r : Fin G.ρ.K → Result G) (fine : Fin G.ρ.K → G.ρ.Fine) : Fin G.ρ.K → G.ρ.Fine :=
  fun j => (r j).elim 0 fun r => steps r.2.1 r.2.2 + fine j
/-- The step, with the view read before the draws and the strings drawn by ξ. -/
def stepWith (a : Rho × Mat) (t : St G) (T : Table D) (h : ℕ) (u : Rec G) (g : Dig) (S : Signers G) (sds : Fin G.ρ.T → Seed)
    (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (ξ : (Fin G.ρ.K → Result G) → PMF (Fin G.ρ.K → G.ρ.Fine)) : PMF (Done D (Fin G.ρ.K → Option G.ρ.Fine)) :=
  (run (Middle.lows D g S u.list sds).run T).bind fun l => l.1.elim (pure (none, l.2)) fun lows => if ∀ J ∈ t.joined u.vw, J.seeds = sds then
    (run (sets (D := D) t u sds es lows) l.2).bind fun c => (run (Code.ask D (.view2 u.vw sds es)) c.2).bind fun w =>
      (each G.ρ.K fun j => outcome (D := D) a (u.y j) (c.1 j)).bind fun r => (ξ r).bind fun v => pure (tail t h u sds es lows r v w)
    else pure (none, l.2)
theorem tail_congr {r} {v v' : Fin G.ρ.K → G.ρ.Fine} (k : ∀ j, (r j).isSome → v j = v' j) (w : Dig × Table D) :
    tail t h u sds es lows r v w = tail t h u sds es lows r v' w := by
  have e : (fun j => (r j).map fun _ => v j) = fun j => (r j).map fun _ => v' j := funext fun j => by
    have := k j; rcases hr : r j with _ | y <;> simp_all
  have e' : u.refined sds es lows r v w.1 = u.refined sds es lows r v' w.1 := by
    unfold Rec.refined; congr 1; funext j
    have := k j; rcases hr : r j with _ | y <;> simp_all
  rw [tail, tail, e, e']
theorem fines_padded {r vw} (f : Fin G.ρ.K → G.ρ.Fine) : (u.refined sds es lows r (padded r f) vw).fines f = f := funext fun j => by
  rcases hr : r j with _ | y <;> simp [Rec.fines, Rec.refined, padded, hr]
/-- The strings of the party are uniform, and what stays hidden is untouched. -/
theorem late {S : Signers G} (hs : t.Shape) (hu : t.sessions[h]? = some u) (hS : u.S = some S)
    (Φ : Done D (Fin G.ρ.K → Option G.ρ.Fine) → Hidden G.ρ → ℝ≥0∞) (hΦ : Stable Φ) :
    mean (hidden D.toDraws a.2 t.count) (fun ω => mean (stepWith a t T' h u g S sds es fun r => pure (padded r (ω u.run).fine)) (Φ · ω)) =
      mean (refine a t T' h u g sds es) fun r => mean (hidden D.toDraws a.2 t.count) (Φ r) := by
  have hk := hs.lt u (St.mem_all (List.mem_of_getElem? hu))
  simp only [stepWith, refine, hS, Option.elim_some, mean_bind, mean_bind']
  rw [mean_comm]
  refine congrArg _ (funext fun l => ?_)
  rcases l with ⟨_ | lows, U⟩
  · simp only [Option.elim_none, mean_pure']
  simp only [Option.elim_some]
  split_ifs
  swap; · simp only [mean_pure']
  simp only [mean_bind, mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun c => ?_)
  simp only [mean_comm (unif (Fin G.ρ.K → G.ρ.Fine)) (run _ _)]
  rw [mean_comm (each _ _) (run _ _), mean_comm]
  refine congrArg _ (funext fun w => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun r => ?_)
  rw [redraw_refine hk fun j => (r j).map fun y => steps y.2.1 y.2.2]
  refine congrArg _ (funext fun v => congrArg _ (funext fun ω => ?_))
  rw [update_self, tail_congr (v' := v) fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hj
    simp [padded, hy]]
  refine hΦ _ _ _ _ (agree_put (u' := u.refined sds es lows r v w.1) hs hu rfl rfl ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, funext fun j => ?_⟩⟩)
  rcases hr : r j with _ | y <;> simp [Rec.pads, Rec.fines, Rec.refined, hr]
theorem refine_count : ∀ r ∈ (refine a t T' h u g sds es).support, ∀ v, r.1 = some v → v.2.count = t.count := by
  have no {S : Table D} : All (fun r : Done D (Fin G.ρ.K → Option G.ρ.Fine) => ∀ v, r.1 = some v → v.2.count = t.count) (pure (none, S)) := .pure nofun
  exact All.elim no fun S => .bind fun _ => .elim no fun _ => .ite
    (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure fun _ e => by cases e; rfl) no
end Refine
end RimeCapped.Levers.Any.Middle
