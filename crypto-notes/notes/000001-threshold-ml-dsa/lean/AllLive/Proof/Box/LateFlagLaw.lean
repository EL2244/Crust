import AllLive.Proof.Box.LateBindLaw
/-! # A flag, on one content -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime (B Challenge)
open Rime.Core.Late (mean_each_put mean_each_two pmf_ext)
open Rime.Core (each_pmf_map each_pmf_pure each_bind mem_support_each)
variable {r : Row} {C : Finset r.Party} {β : Type} {A : Mat} {x : r.Party → Pair} {c : Held.Content r} {i : r.Party}

def mark (c : Held.Content r) (i : r.Party) (f : Fin r.K → Bool) : Held.Content r :=
  { c with flags := update c.flags i (some f), spoilt := c.picks.isNone }
def markW (c : Inner.Content r) (i : r.Party) (f : Fin r.K → Bool) : Inner.Content r :=
  { c with flags := update c.flags i (some f), spoilt := c.plan.isNone }
/-- The bits of a flag on the nonces `y`. -/
def flags (r : Row) (x : Pair) (ch : Fin r.K → Option Challenge) (y : Fin r.K → Pair) : PMF (Fin r.K → Bool) :=
  each r.K fun k => flagAt r x (ch k) (y k)
theorem map_pair {α β γ : Type} (p : PMF α) (q : PMF β) (f : α × β → γ) :
    (p.bind fun a => q.map (a, ·)).map f = p.bind fun a => q.map fun b => f (a, b) := by
  rw [PMF.map_bind]; exact congrArg _ (funext fun pad => PMF.map_comp _ _ _)
theorem flag_pair (x y : Pair) (c : Challenge) :
    (rounded.bind fun pad => (unif (B 8)).map (pad, ·)).map (fun u => acceptAt r x y c u) = flagLaw r x c y := map_pair _ _ _
theorem any_some {α β : Type} (c : α) (f : β → α → Bool) : (fun u => (some c).any (f u)) = fun u => f u c := rfl
theorem flagAt_some (x y : Pair) (c : Challenge) : flagAt r x (some c) y = flagLaw r x c y := rfl
theorem test_flags (x : Pair) (ch : Fin r.K → Option Challenge) (y : Fin r.K → Pair) :
    (testLaw r true).map (fun u k => (ch k).any fun c => acceptAt r x (y k) c (u k)) = flags r x ch y := by
  have e : testLaw r true = each r.K fun _ => rounded.bind fun pad => (unif (B 8)).map (pad, ·) := pmf_ext fun G => by
    rw [mean_each_two (fun _ => rounded) (fun _ _ => unif (B 8)) (fun _ a b => (a, b)) G, ← Rime.Core.unif_each]
    simp only [testLaw, if_true, bind, pure, mean_bind, mean_pure]
  rw [e]
  refine (each_pmf_map _ fun k u => (ch k).any fun c => acceptAt r x (y k) c u).symm.trans (congrArg _ (funext fun k => ?_))
  rcases ch k with _ | c
  · exact PMF.map_const _ false
  · exact (congrArg (PMF.map · _) (any_some c fun u c => acceptAt r x (y k) c u)).trans ((flag_pair x (y k) c).trans (flagAt_some ..).symm)
theorem Ok.mark (ok : Ok C c) (hy : (c.y i).isSome) (nf : c.flags i = none) (f) : Ok C (mark c i f) := by
  refine ⟨ok.honest, fun j h => ?_, ok.done, fun h h' => by simp [Late.mark] at h h'; simp [h'] at h, fun j w h => ?_⟩
  · by_cases e : j = i
    · exact e ▸ hy
    · exact ok.flagged j (by simpa [Late.mark, update_of_ne e] using h)
  · obtain ⟨g, e, u⟩ := ok.asked j w h
    have ne : j ≠ i := fun z => by simp [z, nf] at e
    exact ⟨g, by simpa [Late.mark, update_of_ne ne] using e, u⟩
theorem entry_mark_ne {j} (e : j ≠ i) (f) : entry C A x (mark c i f) j = entry C A x c j := by
  funext k
  have d : Dead C (mark c i f) j k = Dead C c j k := by simp only [Dead, mark, update_of_ne e]; rfl
  have l : live A x (mark c i f) j k = live A x c j k := by simp only [live, mark, update_of_ne e]; rfl
  rw [entry, entry, d, l]; rfl
theorem row_live (ok : Ok C c) (hy : (c.y i).isSome) (nf : c.flags i = none) :
    entry C A x c i = fun k => coset r A (ys c i k) := by
  funext k
  have nd : ¬ Dead C c i k := fun d => d.elim (fun d => by simpa [nf] using d.2) (ok.closed (ok.honest i hy) nf k)
  rw [entry, if_neg nd, live, nf]; split <;> first | rfl | simp_all
/-- The row of the flagging party, drawn first. -/
theorem flag_left (ok : Ok C c) (hy : (c.y i).isSome) (nf : c.flags i = none) (ch) (Ψ : (Fin r.K → Bool) → Held.Content r → ℝ≥0∞) :
    mean (leftLaw C A x c) (fun b => mean (flags r (x i) ch (ys b i)) fun f => Ψ f (mark b i f)) =
    mean (each r.K fun k => coset r A (ys c i k)) fun a => mean (flags r (x i) ch a) fun f =>
      mean (grid C A x c) fun Y => Ψ f (again (mark c i f) (update Y i a)) := by
  rw [leftLaw, mean_map, grid, mean_each_update _ i, row_live ok hy nf]
  refine mean_congr _ fun a _ => ?_
  rw [Common.mean_comm (flags ..)]
  refine mean_congr _ fun Y _ => ?_
  rw [ys_again hy, update_self]; rfl
/-- The bits that the staged game gives at a flag. -/
def flagsW (A : Mat) (x : Pair) (i : r.Party) (ch : Fin r.K → Option Challenge) (b : Inner.Content r) : PMF (Fin r.K → Bool) :=
  match b.plan with
  | some p => pure fun k => (p k).pick.isSome && (p k).bits i
  | none => each r.K fun k => (ch k).elim (pure false) fun ch => bit (r := r) .real A x ch ((b.w i).elim 0 (· k))
theorem core_open (hV : 0 < r.V) (ok : Ok C c) (hy : (c.y i).isSome) (nf : c.flags i = none) (np : c.picks = none) (ch) (T : Inner.Cover) :
    Core C A x c (fun b => (flags r (x i) ch (ys b i)).map fun f => (some f, mark b i f, T))
      fun b => (flagsW A (x i) i ch b).map fun f => (some f, markW b i f, T) := by
  intro Φ Φ' H
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 hy
  simp only [mean_map, right_open np, mean_pure]
  rw [flag_left ok hy nf ch fun f b => Φ (some f, b, T)]
  have e : flagsW A (x i) i ch (bare A c) = (each r.K fun k => coset r A (ys c i k)).bind (flags r (x i) ch) := by
    refine Eq.trans (congrArg (each r.K) (funext fun k => ?_)) (each_bind (fun k => coset r A (ys c i k)) fun k => flagAt r (x i) (ch k))
    rcases ch k with _ | q
    · exact (PMF.bind_const _ _).symm
    · simp only [bare, ys, ey, Option.map_some, Option.elim, Option.getD_some, bit, if_true]; rfl
  rw [e, mean_bind]
  refine mean_mono _ fun a ha => mean_mono _ fun f _ => ?_
  have g : grid C A x (mark (put c i a) i f) = each r.N (update (fun j => each r.K (entry C A x c j)) i (PMF.pure a)) := by
    refine congrArg _ (funext fun j => ?_)
    by_cases e : j = i
    · subst e
      rw [update_self, ← each_pmf_pure a]; refine congrArg _ (funext fun k => ?_)
      rw [entry, if_pos (.inl ⟨np, by simp [mark]⟩)]; exact congrArg (fun z => PMF.pure (z k)) (ys_put a)
    · rw [update_of_ne e, entry_mark_ne e, entry_put_ne e]
  refine le_trans (Eq.le ?_) ((H (some f) _ T ((ok.put (ok.honest i hy) a).mark (i := i) (by simp [put]) nf f)).trans_eq ?_)
  · rw [leftLaw, mean_map, g, mean_each_put, mean_pure]
    refine mean_congr _ fun Y _ => congrArg (fun b => Φ (some f, b, T)) ?_
    simp only [again, mark, put]; congr 1; funext j
    by_cases e : j = i
    · subst e; simp [ey]
    · simp [update_of_ne e]
  · rw [right_open (c := mark (put c i a) i f) np, mean_pure]
    have im : imgs A a = imgs A y := funext fun k => by simpa [ys, ey, imgs] using coset_mem hV (mem_support_each ha k)
    refine congrArg (fun b => Φ' (some f, b, T)) ?_
    simp only [bare, mark, markW, put, np]; congr 1; funext j
    by_cases e : j = i
    · subst e; simp [ey, im]
    · simp [update_of_ne e]
theorem core_done (ok : Ok C c) (hy : (c.y i).isSome) (nf : c.flags i = none) {p} (hp : c.picks = some p) (ch) (T : Inner.Cover) :
    Core C A x c (fun b => (flags r (x i) (fun k => (p k).map (·.c)) (ys b i)).map fun f => (some f, mark b i f, T))
      fun b => (flagsW A (x i) i ch b).map fun f => (some f, markW b i f, T) := by
  intro Φ Φ' H
  have hi := ok.honest i hy
  simp only [mean_map]
  rw [flag_left ok hy nf _ fun f b => Φ (some f, b, T)]
  simp only [flags]
  rw [mean_post_each (fun k => coset r A (ys c i k))
    (fun k => flagAt r (x i) ((p k).map (·.c))) fun f a => mean (grid C A x c) fun Y => Φ (some f, again (mark c i f) (update Y i a), T)]
  rw [rightLaw, hp, Option.elim_some, mean_map, mean_each_update (bits C A x c p) i, show bits C A x c p i = _ by rw [bits, if_neg hi, nf]]
  refine mean_mono _ fun f hf => ?_
  have g : grid C A x (mark c i f) = each r.N (update (fun j => each r.K (entry C A x c j)) i
      (each r.K fun k => post (coset r A (ys c i k)) (flagAt r (x i) ((p k).map (·.c))) (f k))) := by
    refine congrArg _ (funext fun j => ?_)
    by_cases e : j = i
    · subst e
      rw [update_self]; refine congrArg _ (funext fun k => ?_)
      have nd : ¬ Dead C (mark c j f) j k := fun d => d.elim (fun d => by simpa [mark, hp] using d.1) (ok.closed hi nf k)
      rw [entry, if_neg nd, live, show (mark c j f).picks = some p from hp, show (mark c j f).flags j = some f from update_self ..]
      rfl
    · rw [update_of_ne e, entry_mark_ne e]
  have b : bits C A x (mark c i f) p = update (bits C A x c p) i (PMF.pure f) := by
    funext j
    by_cases e : j = i
    · subst e; simp [bits, mark, hi]
    · simp only [bits, mark, update_of_ne e]; rfl
  refine le_trans (Eq.le ?_) ((H (some f) _ T (ok.mark hy nf f)).trans_eq ?_)
  · rw [leftLaw, mean_map, g, mean_each_put]; rfl
  · rw [rightLaw, show (mark c i f).picks = some p from hp, Option.elim_some, mean_map, b, mean_each_put, mean_pure]
    refine mean_congr _ fun v _ => ?_
    have e : (fun k => (planOf p (update v i f) k).pick.isSome && (planOf p (update v i f) k).bits i) = f := funext fun k => by
      have := mem_support_each hf k
      rcases hk : p k with _ | q
      · rw [hk] at this
        obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 this
        simp [planOf, hk, (PMF.mem_support_pure_iff _ _).1 ha]
      · simp [planOf, hk]
    simp only [flagsW, view, e, pure, mean_pure]
    simp only [bare, mark, markW, hp]; rfl
end AllLive.Proof.Late
