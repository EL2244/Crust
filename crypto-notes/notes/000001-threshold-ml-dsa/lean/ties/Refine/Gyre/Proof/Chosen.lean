import Refine.Gyre.Proof.Sets
import Rust.Gyre.Funs.Member
/-! # online.rs: the first attempt of a set that passes, the size of the bands, and `μ` -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust

/-- `j` is the first of `n` places whose test passes, or `n`. `T i b` says that the test at place `i` gave `b`. -/
def FirstOf (T : ℕ → Bool → Prop) (n j : ℕ) : Prop := j ≤ n ∧ (∀ i < j, T i false) ∧ (j < n → T j true)
/-- The same while the places below `k` are read. -/
def FirstBelow (T : ℕ → Bool → Prop) (n k j : ℕ) : Prop := (j = n ∧ ∀ i < k, T i false) ∨ (j < k ∧ (∀ i < j, T i false) ∧ T j true)
variable {T : ℕ → Bool → Prop} {n k j : ℕ}
theorem FirstBelow.done (h : FirstBelow T n n j) : FirstOf T n j := by
  rcases h with ⟨rfl, h⟩ | ⟨h1, h2, h3⟩
  exacts [⟨le_rfl, h, fun h => absurd h (lt_irrefl _)⟩, ⟨h1.le, h2, fun _ => h3⟩]
theorem FirstBelow.kept (h : FirstBelow T n k j) (e : j ≠ n) : FirstBelow T n (k + 1) j :=
  .inr ((h.resolve_left fun h => e h.1).imp_left Nat.lt_succ_of_lt)
theorem FirstBelow.read (h : FirstBelow T n k j) (hk : k < n) (e : j = n) {b} (hb : T k b) :
    FirstBelow T n (k + 1) (if b then k else j) := by
  have h := (h.resolve_right fun h => by omega).2
  cases b
  · exact .inl ⟨e, fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) (· ▸ hb)⟩
  · exact .inr ⟨Nat.lt_succ_self _, h, hb⟩

theorem mu_of_spec {key rho t} (hk : KeyIs key rho t) (m : Slice U8) : online.mu_of key m ⦃ mu =>
    bytes mu.val = take 64 (H (take 64 (H (PK.of (rho, E rho) t).encode) ++ bytes m.val)) ⦄ := mu_is t hk m
theorem first_accepted_spec (key : finish.Key) (chs : Slice finish.Challenge) {o : Slice U32} {u} (hu : Holds o.val u)
    (hl : u.length = chs.val.length * 2816) (h : ∀ i ch, chs.val[i]? = some ch → ∀ s : Slice U32,
      Holds s.val ((u.drop (i * 2816)).take 2816) → finish.accepts key ch s ⦃ T i ⦄) :
    online.first_accepted key chs o ⦃ j => FirstOf T chs.val.length j.val ⦄ := by
  unfold online.first_accepted online.first_accepted_loop
  have := hu.length; have := o.property
  have values : finish.RESPONSE_VALUES ⦃ i => i.val = 2816 ⦄ := by
    have := N1_val; have := N2_val
    unfold finish.RESPONSE_VALUES; step*
  refine index_loop _ (fun k (j : Usize) => FirstBelow T chs.val.length k j.val) _ _ _ _ (by simp) (.inl ⟨by simp, nofun⟩) ?_ ?_
  · intro k it it' j hk e hj
    have hk : k.val < chs.val.length := by simpa using hk
    simp only [online.first_accepted_loop.body, e, bind_tc_ok]
    refine spec_bind values fun i hi => ?_
    step as ⟨a, ha⟩
    rw [hi] at ha
    split
    · have ej : j.val = chs.val.length := by simp [*]
      step as ⟨c, hc⟩
      refine spec_bind values fun i2 hi2 => ?_
      step as ⟨i3, hi3⟩
      refine spec_bind (stretch hu a i3 (by omega)) fun s hs => ?_
      rw [show i3.val - a.val = 2816 by omega, ha] at hs
      refine spec_bind (h k.val c (hc ▸ List.getElem?_eq_getElem hk) s hs) fun b hb => ?_
      have := hj.read hk ej hb
      cases b <;> exact (spec_ok _).2 ⟨_, rfl, this⟩
    · rename_i ne
      exact (spec_ok _).2 ⟨_, rfl, hj.kept fun e => ne (UScalar.eq_of_val_eq (by simpa using e))⟩
  · intro it it' j e hj
    simp only [online.first_accepted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, FirstBelow.done (by simpa using hj)⟩
theorem sum_take_succ {γ : Type} (f : γ → ℕ) (l : List γ) {k : ℕ} (hk : k < l.length) :
    ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k] ∧ ((l.take (k + 1)).map f).sum ≤ (l.map f).sum := by
  refine ⟨by rw [take_succ_getElem l hk, List.map_append, List.sum_append]; simp, ?_⟩
  conv_rhs => rw [← List.take_append_drop (k + 1) l, List.map_append, List.sum_append]
  exact Nat.le_add_right ..
theorem band_values_spec (ds : Slice finish.Doubt) (h : ∀ d ∈ ds.val, finish.Doubt.opens d ⦃ n => n.val = opensOf d ⦄)
    (hs : (ds.val.map opensOf).sum ≤ Usize.max) : online.band_values ds ⦃ n => n.val = (ds.val.map opensOf).sum ⦄ := by
  unfold online.band_values online.band_values_loop
  refine index_loop _ (fun k (c : Usize) => c.val = ((ds.val.take k).map opensOf).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' c hk e hc
    have hk : k.val < ds.val.length := by simpa using hk
    obtain ⟨e1, e2⟩ := sum_take_succ opensOf ds.val hk
    simp only [online.band_values_loop.body, e, bind_tc_ok]
    step as ⟨d, hd⟩
    rw [← hd] at e1
    refine spec_bind (h d (hd ▸ List.getElem_mem _)) fun i hi => ?_
    step as ⟨c', hc'⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' c e hc
    simp only [online.band_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hc⟩
theorem first_cleared_spec (ds : Slice finish.Doubt) {o : Slice U32} {u} (hu : Holds o.val u) (hl : u.length = (ds.val.map opensOf).sum)
    (ho : ∀ d ∈ ds.val, finish.Doubt.opens d ⦃ n => n.val = opensOf d ⦄) (h : ∀ i d, ds.val[i]? = some d → ∀ s : Slice U32,
      Holds s.val ((u.drop ((ds.val.take i).map opensOf).sum).take (opensOf d)) → finish.Doubt.accepts d s ⦃ T i ⦄) :
    online.first_cleared ds o ⦃ j => FirstOf T ds.val.length j.val ⦄ := by
  unfold online.first_cleared online.first_cleared_loop
  have := hu.length; have := o.property
  refine index_loop _ (fun k (s : Usize × Usize) => FirstBelow T ds.val.length k s.1.val ∧
    s.2.val = ((ds.val.take k).map opensOf).sum) _ _ _ _ (by simp) ⟨.inl ⟨by simp, nofun⟩, by simp⟩ ?_ ?_
  · rintro k it it' ⟨j, a⟩ hk e ⟨hj, ha⟩
    dsimp only at hj ha
    have hk : k.val < ds.val.length := by simpa using hk
    obtain ⟨e1, e2⟩ := sum_take_succ opensOf ds.val hk
    simp only [online.first_cleared_loop.body, e, bind_tc_ok]
    step as ⟨d, hd⟩
    rw [← hd] at e1
    refine spec_bind (ho d (hd ▸ List.getElem_mem _)) fun i hi => ?_
    step as ⟨z, hz⟩
    have ez : z.val = ((ds.val.take (k.val + 1)).map opensOf).sum := by omega
    split
    · have ej : j.val = ds.val.length := by simp [*]
      step as ⟨d1, hd1⟩
      obtain rfl : d1 = d := hd1.trans hd.symm
      refine spec_bind (stretch hu a z (by omega)) fun s hs => ?_
      rw [show z.val - a.val = opensOf d1 by omega, ha] at hs
      refine spec_bind (h k.val d1 (hd ▸ List.getElem?_eq_getElem hk) s hs) fun b hb => ?_
      have := hj.read hk ej hb
      cases b <;> exact (spec_ok _).2 ⟨_, rfl, this, ez⟩
    · rename_i ne
      exact (spec_ok _).2 ⟨_, rfl, hj.kept fun e => ne (UScalar.eq_of_val_eq (by simpa using e)), ez⟩
  · rintro it it' ⟨j, a⟩ e ⟨hj, -⟩
    simp only [online.first_cleared_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, FirstBelow.done (by simpa using hj)⟩
/-- What the set does after its last joint round: it tells the values of the chosen attempt, or goes on. -/
theorem settle_chosen (A B : Gyre.Engine.Plan Fq) {cs : List (Gyre.Circuit.Circ Fq (Option Sig))} {call : ℕ → Result field.Shares} {m : ℕ}
    (h : FirstOf (fun i b => ∃ c, cs[i]? = some c ∧ Told (call i) m c b) cs.length j) :
    if j < cs.length then ∃ v, settleOn A B cs = .tell v A ∧ v.length = m ∧ call j ⦃ r => Holds r.val v ⦄ else settleOn A B cs = B := by
  have low : ∀ i < j, cs[i]? = some (.ret none) := fun i hi => let ⟨_, e, hc⟩ := h.2.1 i hi; (show _ = _ from hc) ▸ e
  split
  · obtain ⟨_, e, v, k, rfl, hv⟩ := h.2.2 ‹_›
    exact ⟨v, settle_some A B low e, hv⟩
  · exact settle_none A B fun i hi => low i (by omega)
end Refine.Gyre
