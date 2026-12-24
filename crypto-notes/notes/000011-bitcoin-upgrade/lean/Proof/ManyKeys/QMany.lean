import Proof.ManyKeys
import Proof.ManyKeys.QTail
import Proof.ManyKeys.QRig
/-! The quantum rules for all keys at once, on states that leave out the queries. -/
open ENNReal Sylvanite Sylvanite.Quantum Classical Function
noncomputable section
namespace Upgrade.ManyKeys
open Run Key Key.Cells Scheme
variable {V U α : Type} {K : U → Key V} {G : Reg (Input K)}

def qstep (s : St K) (q : Call K) (a : Answer K q) : St K := if ∃ i, q.2 = .query i then s else step s q a
abbrev Ans (K : U → Key V) := ∀ u, (K u).Past → ∀ c, (K u).Answer c
def orc (f : Ans K) (s : St K) (x : Input K) : Output x := f x.1 (s x.1) (.query x.2)
abbrev wk (f : Ans K) : World (Output (K := K)) (Answer K) (St K) := world qstep (orc f) (lift f)
theorem qstep_all {P : ∀ u, (K u).Past → Prop} {s q a} (h : ∀ u, P u (s u))
    (k : (∀ i, q.2 ≠ .query i) → P q.1 (⟨q.2, a⟩ :: s q.1)) (u) : P u (qstep s q a u) := by
  unfold qstep; split_ifs with e
  exacts [h u, step_all.2 ⟨k (not_exists.1 e), fun u _ => h u⟩ u]
theorem noQ_cons {K : Key V} {s : K.Past} {e} (h : NoQ s) (n : ∀ i, e.1 ≠ .query i) : NoQ (e :: s) :=
  fun i k => (queried_cons.1 k).elim (n i) (h i)

section strip
variable {K : Key V} {s : K.Past}
def strip (s : K.Past) : K.Past := s.filter fun e => ¬ ∃ i, e.1 = .query i
theorem mem_strip {e} (n : ∀ i, e.1 ≠ .query i) : e ∈ strip s ↔ e ∈ s := by simp [strip, n]
theorem answer_strip (w : K.World) : answer w (strip s) = answer w s := by
  have a : count (strip s) = count s := by
    simp only [count, strip, List.countP_filter]
    exact List.countP_congr fun e _ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_iff_left_iff_imp]
      rintro ⟨m, h⟩ ⟨i, k⟩; rw [h] at k; cases k
  have b : ∀ p, Used (strip s) p ↔ Used s p := fun p => exists_congr fun e =>
    and_congr_left fun ⟨m, h⟩ => mem_strip (by simp [h])
  funext c; cases c <;> simp only [answer, a, b]
end strip

theorem wins_strip (o : Outcome K) : Wins (o.1, fun u => strip (o.2 u)) ↔ Wins o :=
  and_congr_right fun _ => and_congr (not_congr (exists_congr fun e => and_congr_left fun h => mem_strip (by simp [h])))
    (not_congr (or_congr (exists_congr fun _ => mem_strip (by simp)) (exists_congr fun _ => mem_strip (by simp))))
theorem abandons_strip (o : Outcome K) : Abandons (o.1, fun u => strip (o.2 u)) ↔ Abandons o :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => mem_strip (by simp)

/-- The game, as a sum over branches. -/
theorem game_eq [Fintype V] [Inhabited V] [Finite U] (A : QProg K G (Forgery K)) (E : Outcome K → Prop)
    (hE : ∀ o : Outcome K, E (o.1, fun u => strip (o.2 u)) ↔ E o) :
    Pr (game A.den) E = Ex (uniform (Om K)) fun ω =>
      fin (wk fun u => answer (ω u).world) (fun a s => if E (a, s) then 1 else 0) (qplay A) (fun _ => []) G.init.1 := by
  rw [(Proj.pi fun u => proj_world).ex fun w =>
    fin (wk fun u => answer (w u)) (fun a s => if E (a, s) then 1 else 0) (qplay A) (fun _ => []) G.init.1, game, pr_bind_ex]
  refine ex_congr _ fun w _ => (pr_eq_ex ..).trans ?_
  have m := ev_map (step := qstep) (ans := lift fun u => answer (w u)) (fun (s : St K) u => strip (s u)) (step' := step)
    (ans' := lift fun u => answer (w u)) (fun t => funext fun q => (congrFun (answer_strip _) _).symm)
    (fun t y a => funext fun u => ?_) (fun o => if E o then 1 else 0) (play A.den) fun _ => []
  · simp only [hE] at m
    refine m.trans ((ev_bind ..).trans (.trans ?_ (fin_bind ..).symm))
    exact ex_den_eq (X := wk fun u => answer (w u)) (fd := fun a s => ev qstep (lift fun u => answer (w u)) (check a) s
      fun o => if E o then 1 else 0) (fun x : Input K => Comp.ask (R := Answer K) ⟨x.1, .query x.2⟩) (fun x s => by
      simp only [Comp.ask, Comp.run, PMF.pure_bind, world, qstep]; rw [ite_eq_left ⟨_, rfl⟩]; rfl) A _
  unfold qstep
  by_cases e : u = y.1
  · subst e; split_ifs with h <;> simp only [step, update_self, strip, List.filter_cons, h] <;> simp
  · split_ifs <;> simp only [step, update_of_ne e]

variable {Ω : U → Type} [∀ u, Finite (Ω u)] [∀ u, Nonempty (Ω u)] [Finite U]
def chargeQ (bad : ∀ u, (K u).Past → (K u).Call → Prop) (s : St K) (x : Input K) : ℝ≥0∞ :=
  if bad x.1 (s x.1) (.query x.2) then 1 else 0
def chargeC (bad : ∀ u, (K u).Past → (K u).Call → Prop) (s : St K) (y : Call K) : ℝ≥0∞ :=
  if bad y.1 (s y.1) y.2 then 1 else 0

theorem many_hits (ans : ∀ u, Ω u → (K u).Past → ∀ c, (K u).Answer c) (bad : ∀ u, Ω u → (K u).Past → (K u).Call → Prop)
    (rel : ∀ u, (K u).Past → Ω u → Ω u → Prop) (lam : ∀ u, Ω u → ℝ≥0∞) (Λ : (∀ u, Ω u) → ℝ≥0∞)
    (le : ∀ ω u, lam u (ω u) ≤ Λ ω) (refl : ∀ u s x, rel u s x x) (anti : ∀ u s e x y, rel u (e :: s) x y → rel u s x y)
    (query : ∀ u s x y i, rel u s x y → ans u x s (.query i) = ans u y s (.query i))
    (same : ∀ u s c a x y, rel u (⟨c, a⟩ :: s) x y → ans u x s c = ans u y s c)
    (rare : ∀ u s c (g : Ω u → ℝ≥0∞), NoQ s → (∀ x y, rel u s x y → g x = g y) →
      Ex (uniform _) (fun ω => if bad u ω s c then g ω else 0) ≤ Key.weight c * Ex (uniform _) fun ω => g ω * lam u ω)
    {A : QProg K G α} {n : ℕ} (h : A.Cost (Quantum.weight 1 cost) n) :
    Ex (uniform (∀ u, Ω u)) (fun ω => hits (wk fun u => ans u (ω u)) (chargeQ fun u => bad u (ω u))
      (chargeC fun u => bad u (ω u)) A (fun _ => []) G.init.1) ≤ n * Ex (uniform _) Λ := by
  have rc : ∀ (s : St K) (q : Call K) (g : (∀ u, Ω u) → ℝ≥0∞), (∀ u, NoQ (s u)) →
      (∀ x y, (∀ u, rel u (s u) (x u) (y u)) → g x = g y) →
      Ex (uniform _) (fun ω => g ω * chargeC (fun u => bad u (ω u)) s q) ≤ cost q * Ex (uniform _) fun ω => g ω * Λ ω := by
    intro s q g n hg
    rw [ex_update q.1, ex_update q.1 fun ω => g ω * Λ ω, ← ex_mul, cost_eq]
    refine ex_le _ fun ω => le_trans (ex_le _ fun v => ?_) ((rare q.1 (s q.1) q.2 (fun v => g (update ω q.1 v)) (n _)
      fun x y r => hg _ _ fun u => ?_).trans ?_)
    · simp [chargeC]
    · by_cases e : u = q.1
      · subst e; simpa using r
      · simpa [update_of_ne e] using refl ..
    · gcongr
      refine ex_le _ fun v => ?_
      gcongr; simpa using le (update ω q.1 v) q.1
  have := hits_le (step := qstep) (uniform (∀ u, Ω u)) (fun ω => orc fun u => ans u (ω u)) (fun ω => lift fun u => ans u (ω u))
    (fun s => ∀ u, NoQ (s u)) (fun s x y => ∀ u, rel u (s u) (x u) (y u)) (fun ω => chargeQ fun u => bad u (ω u))
    (fun ω => chargeC fun u => bad u (ω u)) cost Λ (fun s y a h => qstep_all (P := fun _ => NoQ) h fun n => noQ_cons (h _) n)
    (fun s y a x x' r => by
      unfold qstep at r; split_ifs at r with e
      · obtain ⟨u, c⟩ := y
        obtain ⟨i, rfl⟩ : ∃ i : (K u).In, c = .query i := e
        exact ⟨r, query _ _ _ _ _ (r u)⟩
      · rw [step_all (P := fun u s => rel u s (x u) (x' u))] at r
        exact ⟨(all_split y.1).2 ⟨anti _ _ _ _ _ r.1, r.2⟩, same _ _ _ _ _ _ r.1⟩)
    (fun s x x' r => funext fun i => query _ _ _ _ _ (r _))
    (fun s x g n hg => (rc s ⟨x.1, .query x.2⟩ g n hg).trans_eq (by simp [cost])) rc h (fun _ => []) (fun _ _ ⟨_, k, _⟩ => nomatch k)
    G.init.1 (fun _ => 1) fun _ _ _ => rfl
  simpa [Ket.nsq_eq] using this

theorem rt_hits {μ : PMF α} {H : α → ℝ≥0∞} {n : ℕ} {l : ℝ≥0∞} (h : Ex μ H ≤ n * l) :
    rt (Ex μ fun ω => 4 * n * H ω) ≤ 2 * n * rt l := by
  rw [ex_mul, ← rt_sq_mul]
  exact rt_mono ((mul_le_mul_right h _).trans_eq (by ring))

omit [Finite U] in
theorem wk_diff {f f' : Ans K} {bad : ∀ u, (K u).Past → (K u).Call → Prop} (d : ∀ u s c, ¬ bad u s c → f u s c = f' u s c)
    (q : ∀ u s c, bad u s c → ∃ i, c = .query i) :
    (∀ s x, (wk f).O s x ≠ (wk f').O s x → 1 ≤ chargeQ bad s x) ∧
      ∀ s y, (wk f).g y s ≠ (wk f').g y s → 1 ≤ chargeC bad s y ∧ 1 ≤ cost y := by
  refine ⟨fun s x e => (ite_eq_left (by_contra fun n => e (d _ _ _ n))).ge, fun s y e => ?_⟩
  have b : bad y.1 (s y.1) y.2 := by_contra fun n => e (by simp only [world, lift, d _ _ _ n])
  obtain ⟨u, c⟩ := y
  obtain ⟨i, rfl⟩ : ∃ i : (K u).In, c = .query i := q _ _ _ b
  exact ⟨(ite_eq_left b).ge, le_rfl⟩
end Upgrade.ManyKeys
