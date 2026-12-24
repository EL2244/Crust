import MoulinMajority.Strong.Proof.Lower
/-! # With no values written below, this is the simulator with one write -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first
open Common.Hop (leaves_true leaves_bind leaves_map avg_eq_mean)
open Shared.Gauss.Core (support_fixed)
open Shared.Gauss.Core.Anew (askLow)
variable (C : Caps) {α β : Type}

theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {E : α → Prop} {p : Prog Q R α} (h : Leaves E p)
    (r : (x : Q) → Prog Q' R' (R x)) : Leaves E (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {E : α → Prop} {p : Prog Q R α} (h : Leaves E p)
    (r : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (E ·.1) (p.serve r s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind (leaves_true (r x s)) fun y _ => ih y.1 (h y.1) y.2
/-- The key was published under a class for which the matrix does not smooth. -/
def Dead (s : Chain.State) : Prop := ∃ n ∈ s.named, ¬ Chain.Good n.1 s.A
theorem reply_dead (code) (x : Reduction.Ask) {s : Chain.State} (d : Dead s) : Leaves (Dead ·.2) (reply code x s) := by
  obtain ⟨n, e, b⟩ := d
  cases x with
  | hashCall y => exact leaves_map _ fun _ => ⟨n, e, b⟩
  | publish cls rho => simp only [reply, show s.named = some n from e, reduceCtorEq, if_false]; exact ⟨n, e, b⟩
  | use u =>
    simp only [reply]; split
    · exact leaves_map _ fun | some _ => ⟨n, e, b⟩ | none => ⟨n, e, b⟩
    · exact ⟨n, e, b⟩
theorem low_dead (x : Reduction.Ask) {s : Chain.State} (d : Dead s) : Leaves (Dead ·.2) (lowHost C x s) := by
  by_cases hx : Other x
  · rw [low_other C hx]; exact leaves_via (reply_dead _ x d) _
  obtain ⟨no, i, m, Wq, rfl⟩ : ∃ no i m Wq, x = .use (.commit no i m Wq) := by simpa [Other] using hx
  simp only [lowHost]
  cases s.named; · exact d
  cases opening C s.tries no i; · exact d
  refine leaves_bind (leaves_true _) fun _ _ z => ?_
  cases z
  exacts [d, leaves_map _ fun _ => d]
theorem kept_dead {s : Chain.State} (d : Dead s) : kept s = false := decide_eq_false fun h => let ⟨n, e, b⟩ := d; b (h n e)
theorem and_false (p : PMF Bool) : p.map (· && false) true = 0 := by
  rw [← mean_ind_eq, mean_map]; simp
theorem and_le (p : PMF Bool) (b : Bool) : p.map (· && b) true ≤ p true := by
  cases b
  · exact (and_false p).trans_le zero_le
  · simp only [Bool.and_true]; exact (congrArg (· true) (PMF.map_id p)).le
theorem quiet {x : Reduction.Ask} (hx : Other x) (s : Chain.State) : Leaves (·.2.tries.mus = s.tries.mus) (reply (sparse C) x s) := by
  rcases x with y | _ | u
  · exact leaves_map _ fun _ => rfl
  · simp only [reply]; change (_ : Chain.State).tries.mus = _; split_ifs <;> rfl
  simp only [reply]; split
  swap; · rfl
  refine leaves_bind (P := fun y : Option (u.Value × Attempts × Cover) => ∀ z ∈ y, z.2.1.mus = s.tries.mus) ?_
    fun | some _, h => h _ rfl | none, _ => rfl
  cases u with
  | commit => exact (hx _ _ _ _ rfl).elim
  | block no a => simp only [sparse, simulate]; split_ifs; exacts [fun _ => by rintro _ ⟨⟩; rfl, nofun]
  | test no i c => simp only [sparse]; change ∀ z ∈ (_ : Option _), _; split; exacts [by rintro _ ⟨⟩; rfl, nofun]
  | release no i =>
    simp only [sparse]; change ∀ z ∈ (_ : Option _), _; split
    · split_ifs; exacts [by rintro _ ⟨⟩; rfl, by rintro _ ⟨⟩; rfl, nofun]
    · nofun
theorem mean_reply (g code) {s : Chain.State} {k} (e : s.named = some k) (u F) : mean (fixed g (reply code (.use u) s)) F =
    mean (fixed g (code k.1.row (s.pk k.2) s.T u (s.tries, s.set))) fun y =>
      F (y.elim (none, s) fun x => (some x.1, { s with tries := x.2.1, set := x.2.2 })) := by
  simp only [reply, e, fixed_map, mean_map]
  exact congrArg _ (funext fun y => by cases y <;> simp only [Option.elim])
theorem start_facts : ∀ y ∈ begin.support, ∃ t, y.2 = .start y.1 t :=
  support_fixed (E := fun y : Mat × Chain.State => ∃ t, y.2 = .start y.1 t) _ (p := KeyOnly.start) fun _ t => ⟨t, rfl⟩
theorem lazy_bound {p p' : P Bool} {c d : ℝ≥0∞} (h : ∀ g, fixed g p true ≤ c * fixed g p' true + d) :
    lazy (fun _ => unif Out) p (fun _ => none) true ≤ c * lazy (fun _ => unif Out) p' (fun _ => none) true + d := by
  have := Hop.lazy_le (fun _ : Bytes => unif Out) p p' (pure false) c d fun g => (h g).trans (add_le_add le_self_add le_rfl)
  rwa [lazy_pure, PMF.pure_apply_of_ne false true (by decide), add_zero] at this
theorem unredrawn (B : Inner) : redrawn C false B ≤ (spared C).chance B := by
  obtain ⟨p, e, hp⟩ := redrawn_eq C false B
  rw [e, spared, Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_bound (c := 1) (d := 0) fun g => ?_).trans_eq (by rw [one_mul, add_zero]))
  rw [hp, on_value, one_mul, add_zero, fixed_start]
  refine mean_mono _ fun y hy => OnBytes.val_le_lost (fun (σ : Mid) s => σ = (s, s.tries.mus.length, fun _ => none)) (Dead ·.1)
    (fun x σ d r hr => ?_) (fun o σ d => ?_) ?_ ?_ _ _ _ ?_
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rw [down_flat] at hz
    exact support_fixed _ (leaves_serve (low_dead C x d) _ _) z hz
  · rw [midFin, lowLast, fixed_map, kept_dead d, and_false]
  · rintro o _ s rfl; rw [midFin, lowLast, fixed_map]; exact and_le ..
  · rintro x _ s F F' rfl zero H
    simp only [avg_eq_mean]
    by_cases d : Dead s
    · refine le_of_eq_of_le (le_zero_iff.1 (mean_le _ fun r hr => (zero r ?_).le)) zero_le
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [down_flat] at hz
      exact support_fixed _ (leaves_serve (low_dead C x d) _ _) z hz
    by_cases hx : Other x
    · rw [mid_other C g false hx]
      refine (mean_map ..).trans_le (mean_mono _ fun y hy => H _ _ _ ?_)
      rw [support_fixed _ (quiet C hx _) y hy]
    obtain ⟨no, i, m, Wq, rfl⟩ : ∃ no i m Wq, x = .use (.commit no i m Wq) := by simpa [Other] using hx
    rcases e : s.named with _ | k
    · rw [mid_refused C g false (.inl e)]; simp only [reply, e, fixed_pure, mean_pure]; exact H _ _ _ rfl
    rw [mean_reply g _ e, new_commit]
    rcases h : opening C s.tries no i with _ | τ
    · rw [mid_refused C g false (.inr h), mean_pure]; exact H _ _ _ rfl
    rw [mean_mid C g false e (not_not.1 fun b => d ⟨k, e, b⟩) h (opening_some h).2.2]
    refine mean_mono _ fun a _ => mean_mono _ fun z _ => ?_
    simp only [Bool.false_eq_true, if_false, mean_const]
    exact H _ _ _ rfl
  · obtain ⟨t, e⟩ := start_facts y hy
    rw [e]; rfl
end MoulinMajority.Strong.Spare
