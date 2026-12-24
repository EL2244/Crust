import Glaze.Game.Engine.Main
import Glaze.Game.Proof.Engine.Relay
/-! # Tools for the witnesses: true runs, and a relayed session -/
noncomputable section
namespace Glaze.Game.OnEngine.Witness
open Common hiding Vec
open Function Classical Sign Fresh
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard Var Task Account Outputs honest distM)
open MoulinUnaided.Engine (Consistent)
open MoulinUnaided.Engine.Witness (relays Plain Lives All Runs truly)

theorem root_one : root 1 ≠ 0 := by
  have h : ∃ a : Fp, a ^ 2 = 1 ∧ 2 * a.val < Moulin.P := ⟨1, one_pow _, by rw [ZMod.val_one]; decide⟩
  rw [root, anyOf, dif_pos h]
  intro e
  have := h.choose_spec.1
  rw [show h.choose = 0 from e, zero_pow two_ne_zero] at this
  exact zero_ne_one this
variable {G : Setup} (r : Request) (cells : Fin 192 → Cell → Fp)
theorem rounds_true (σ : Var → Fp) (ls) : ∀ t (h₀ : Heard G), ∃ seen last out,
    (r.rounds cells ls t).Ran h₀ seen (some out) last ∧ ∀ y ∈ seen, y.2 = ev σ y.1 := by
  induction ls with
  | nil => exact fun t h₀ => ⟨[], h₀, _, ⟨rfl, rfl, rfl⟩, nofun⟩
  | cons l ls ih =>
    intro t h₀
    let v := l.map (r.opened cells t)
    obtain ⟨seen, last, out, h1, h2⟩ := ih (fun y => if y ∈ l then (v.map (ev σ)).getD (l.idxOf y) 0 else t y) ⟨h₀.g, h₀.y, v.map (ev σ)⟩
    refine ⟨v.zip (v.map (ev σ)) ++ seen, last, out, ⟨0, 0, _, seen, by simp [v], rfl, h1⟩, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · rw [List.zip_map_right, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at hz
      obtain ⟨_, -, rfl⟩ := hz; rfl
    · exact h2 y hy
theorem rounds_live (σ g y) (ls) : ∀ t (h₀ : Heard G), (truly σ g y (r.rounds cells ls t) h₀).1 ≠ none := by
  induction ls with
  | nil => exact fun _ _ => nofun
  | cons l ls ih => exact fun _ _ => ih _ _
theorem rounds_runs (ls) : ∀ t, Runs (G := G) (r.rounds cells ls t) ls.length := by
  induction ls with
  | nil => exact fun _ _ => rfl
  | cons l ls ih => exact fun _ => ⟨Nat.succ_pos _, fun _ => ih _⟩
theorem rounds_all {ok : Form → Prop} (ls) (h : ∀ l ∈ ls, ∀ y ∈ l, ∀ t, ok (r.opened cells t y)) : ∀ t, All (G := G) ok (r.rounds cells ls t) := by
  induction ls with
  | nil => exact fun _ => trivial
  | cons l ls ih =>
    refine fun t => ⟨fun f hf => ?_, fun _ => ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) _⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    exact h l List.mem_cons_self y hy t
theorem exact_one (L : Moulin.Engine.Layout G) (v) : L.exact 1 v = 1 := by cases v <;> simp [Moulin.Engine.Layout.exact]
variable {r}
/-- The product of two values lies in no cell of a square. -/
theorem apart (ok : r.Accepted) {k k' y y' a} (hk : k < r.A) (hp : Paired r.n y y') (ne : y ≠ y') (hk' : k' < r.A) (ha : a ∈ signs r.n) :
    r.square k' a ≠ r.product k y y' := fun q => by
  obtain ⟨inj, -, prod⟩ := placing r ⟨0, 0, 0, 0, 0, ∅, 0, 0, 0⟩ ok
  obtain ⟨-, -, -, sq, -⟩ := masking r.n ok.2.1
  have eq (val : Spot → Fp) : val (r.spot k' (source a)) * val (r.spot k' (source a)) = val (r.spot k y) * val (r.spot k y') := by
    rw [← (prod k hk y y' hp).2, ← q, ← (prod k' hk' _ _ (sq a ha)).2]; rfl
  have := eq (Pi.single (r.spot k' (source a)) 1)
  simp only [Pi.single_apply, if_true, mul_one] at this
  split_ifs at this with a b
  · exact ne (inj k hk k hk _ _ hp.1 hp.2.1 (a.trans b.symm)).2
  all_goals simp at this
theorem plain (ok : r.Accepted) {t : Task G} (ht : t.to = none) :
    Plain t (r.layout True G) (max (r.n - 1) 6) := by
  have run (cells g) : (r.layout True G).run cells g = r.program cells := if_pos trivial
  refine ⟨fun cells g => ?_, ⟨by have := ok.2.2.1; omega, fun cells g => ?_⟩, fun h => absurd (by simp [Task.new, ht]) h⟩ <;> rw [run, Request.program] <;> split_ifs
  · refine rounds_all r cells _ (fun l hl y hy t' p c ⟨_, k', hk', a, ha, e⟩ => ?_) _
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    obtain ⟨m, k⟩ := y
    obtain ⟨hm, hk⟩ := List.mem_product.1 hy
    rw [List.mem_range] at hs hk
    let V : Submodule Fp Form := LinearMap.ker ((LinearMap.proj (.inr (p, c) : Var)) ∘ₗ LinearMap.fst Fp (Var → Fp) Fp)
    have cell (y) : (r.wires cells t' k).x y ∈ V := Pi.single_eq_of_ne (M := fun _ : Var => Fp) (i := .inl (r.spot k y)) (i' := .inr (p, c)) nofun 1
    refine V.sub_mem ((reading _ r.far _ s m ok.2.1 ⟨hs, hm⟩).1 V rfl (fun y _ => cell y) fun y y' hp ne _ _ => ?_) (cell m)
    refine Pi.single_eq_of_ne (M := fun _ : Var => Fp) (i := .inr (r.product k y y')) (i' := .inr (p, c)) (fun q => ?_) 1
    exact apart ok hk hp ne hk' ha (e.symm.trans (Sum.inr.inj q))
  · trivial
  · simpa using rounds_runs (G := G) r cells ((List.range (max (r.n - 1) 6)).map fun s => opens r.n s ×ˢ List.range r.A) 0
  · nofun
theorem lives (t : Task G) : Lives t (r.layout True G) := by
  refine ⟨1, fun D g x _ _ hL hx => ?_⟩
  unfold MoulinUnaided.Engine.Witness.Halts MoulinUnaided.Engine.Witness.ran Moulin.Engine.program
  simp only [hx, hL]
  rw [show ∀ cells g, (r.layout True G).run cells g = r.program cells from fun _ _ => if_pos trivial, Request.program, if_pos]
  · exact rounds_live _ _ _ _ _ _ _ _
  · intro k hk s hs
    rw [uncurry, if_pos (show (r.layout True G).Shown D.t (r.square k s).1 (r.square k s).2 from ⟨trivial, k, hk, s, hs, rfl⟩), exact_one]
    exact root_one
theorem output_mem {n far} (hn : 3 ≤ n) (w : Wires) (V : Submodule Fp Form) (one : 1 ∈ V) (hx : ∀ y, y.Used n → w.x y ∈ V)
    (hxx : ∀ y y', Paired n y y' → y ≠ y' → w.xx y y' ∈ V) {v} (hv : v < 23) : w.output n far v ∈ V := by
  have mac (j l) (hj : j < 5) (hl : l < 3) : w.mac j l ∈ V := V.add_mem (hxx _ _ ⟨hl, hj, rfl, by
    interval_cases j <;> rfl, by interval_cases j <;> interval_cases l <;> simp [Fresh.unit, Kind.pairs] <;> decide⟩ nofun) (V.smul_mem _ (hx _ hj))
  unfold Wires.output
  split_ifs
  · exact (reading n far w (max (n - 2) 5) (mask 0) hn (by simp)).1 V one (fun y h => hx y h.1) fun y y' h e _ _ => hxx y y' h e
  · exact hx _ ‹_›
  · exact hx _ (show v - 5 < 3 by omega)
  all_goals exact V.add_mem (mac _ _ (by omega) (by omega)) (V.smul_mem _ (hx _ (show (v - 8) % 3 < 3 by omega)))
theorem rounds_truly (σ g y) (ls) : ∀ t (h₀ : Heard G) out, (truly σ g y (r.rounds cells ls t) h₀).1 = some out → ∃ seen last,
    (r.rounds cells ls t).Ran h₀ seen (some out) last ∧ ∀ y ∈ seen, y.2 = ev σ y.1 := by
  induction ls with
  | nil => exact fun t h₀ out e => ⟨[], h₀, ⟨rfl, e.symm, rfl⟩, nofun⟩
  | cons l ls ih =>
    intro t h₀ out e
    let v := l.map (r.opened cells t)
    obtain ⟨seen, last, h1, h2⟩ := ih _ _ out e
    refine ⟨v.zip (v.map (ev σ)) ++ seen, last, ⟨0, 0, _, seen, by simp [v], rfl, h1⟩, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · rw [List.zip_map_right, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at hz
      obtain ⟨_, -, rfl⟩ := hz; rfl
    · exact h2 y hy
open MoulinUnaided.Engine.Witness Moulin.Engine in
/-- A relayed session on the fresh values `z` reaches each event that holds after such outputs enter. -/
theorem relayed_on {F : Face G} {U : Upper F} {base coins takes} {ρ : Moulin.Engine.Rules G} {t : Task G} {n} (v : F.W)
    (hG : G.Ok) (ht : t.Ok) (hn : G.n ≤ ρ.nb) (hd : Disjoint (t.old ∪ t.new) G.C) (hU : IdealRules 0 U base coins takes ρ.lay)
    (hF : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n) (z) (hz : ∀ (D : Moulin.Engine.Scene G) x, D.t = t → D.L = ρ.lay t → fresh D x = z → ¬ Halts D 0 x) (hR : 0 < G.R)
    {E : U.σ → Prop} (keep : ∀ w c, E w → E (coins w c)) {y} (hy : y ∈ (distM 0 U.init).support)
    (hE : ∀ (e : Outputs G) (D : Moulin.Engine.Scene G) x out (σ : Moulin.Engine.Party G → Var → Fp), e.t = t → D.t = t → D.L = ρ.lay t → fresh D x = z →
      (MoulinUnaided.Engine.Witness.ran D 0 x).1 = some out → (∀ j ∈ t.old, e.shares j = out.held.map (D.share j (σ j))) →
      (∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown t p c) → ∑ j ∈ t.old, σ j v = D.L.exact z v) →
      ∀ r ∈ (distM 0 (U.enter v e y.2)).support, E r.2) :
    0 < Moulin.Engine.chance 0 ρ U (fun _ _ => relays t (ρ.lay t) (n + 7) v) fun _ w => E w := by
  obtain ⟨s, hs, τ', c, hD, hτ, hf, hg⟩ := reaches G t (ρ.lay t) n 0 z hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz ⟨s, t, ρ.lay t, 0, 0, 0, 0⟩ (fun j => (τ' j).x) rfl rfl hf)
  obtain ⟨a, hk, -, sums, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  obtain ⟨e, he, go⟩ := enters G F 0 U base coins takes ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    hG ht hR hn hd hU hF hP (by
      rw [lifts, PMF.mem_support_bind_iff]
      refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
      rw [PMF.mem_support_bind_iff]
      exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩)
    (fun j hj => if_pos hj) fun j hj => (ha j hj).1
  obtain ⟨r, hr⟩ := (distM 0 (U.enter v e y.2)).support_nonempty
  obtain ⟨x, l, hx⟩ := go v y.2 r.1 r.2 (by rw [hU.init y hy]; exact hR) hr
  have ev := hE e ⟨s, t, ρ.lay t, 0, 0, 0, 0⟩ (fun j => (τ' j).x) out (fun j => (a j).σ) he.1 rfl rfl hf ho (fun j hj => (he.2.2.1 j hj).1)
    (fun v h1 h2 => hf ▸ sums v h1 h2) r hr
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (lawM_string (G := G) 0)).mpr hs, ?_⟩
  rw [lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨((r.1, x), coins r.2 l), ?_, by simp [distM, keep _ l ev]⟩
  rw [Upper.play, lawM_bind, PMF.mem_support_bind_iff]
  exact ⟨y, hy, hx⟩
theorem sum_share (D : Moulin.Engine.Scene G) (hS : D.t.old.Nonempty) (σ : Moulin.Engine.Party G → Var → Fp) (f : Form) :
    ∑ j ∈ D.t.old, D.share j (σ j) f = ev (∑ j ∈ D.t.old, σ j) f := by
  simp only [Moulin.Engine.Scene.share, sum_add_distrib, ev_apply, Moulin.Engine.Form.on, Finset.sum_apply, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem (D.t.old.min' hS) (min'_mem ..) fun j hj ne => if_neg fun h => ne (le_antisymm (h _ (min'_mem ..)) (min'_le _ _ hj)),
    if_pos fun i hi => min'_le _ _ hi]
/-- Fresh values with squares 1 and the given bits, masks and keys. -/
theorem exists_fresh (ok : r.Accepted) (f : Fin r.A → Free r.n) : ∃ z : Spot → Fp, ∀ k : Fin r.A,
    (∀ a ∈ signs r.n, z (r.spot k (source a)) * z (r.spot k (source a)) = root 1 ^ 2) ∧ r.free 1 z k = f k := by
  let pl (p : {p : Fin r.A × Fresh // p.2.Used r.n}) := r.spot p.1.1 p.1.2
  have inj : Injective pl := fun p p' e => have := (placing r ⟨0, 0, 0, 0, 0, ∅, 0, 0, 0⟩ ok).1 _ p.1.1.2 _ p'.1.1.2 _ _ p.2 p'.2 e
    Subtype.ext (Prod.ext (Fin.ext this.1) this.2)
  refine ⟨extend pl (fun p => r.target 1 (f p.1.1) p.1.1 p.1.2) 0, fun k => (target_iff (r := r) (cells := 1) (k := k) (fun _ _ => root_one) _ _).1 fun y hy => ?_⟩
  refine inj.extend_apply _ _ ⟨(k, y), ?_⟩
  rcases hy with ⟨a, q, rfl⟩ | ⟨j, q, rfl⟩ | ⟨l, q, rfl⟩
  exacts [q, show 1 + j < 5 by omega, q]

end Glaze.Game.OnEngine.Witness
