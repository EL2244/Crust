import Stateless.Steps.Proof.Realizes.Grow
import Stateless.Steps.Proof.Tables
import Nunatak.Engine.Proof.Check.Round
import Nunatak.Engine.Proof.Slips.SignerTools
/-! # Chains of coins

A hash fixes the chain that ends in it. A new point that gives no old value can take a chain on a false statement out of a doomed state
only as the first hash of that chain, by its weights, or as its last hash, by its point. Both are drawn after the statement and the
chain are fixed, so the round-by-round bound of the distributed proof applies. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64 Weights relCap Field₂ dealer_nodes_injOn)
open Nunatak.Engine.Check.Field (nodes ofBit)
open Nunatak.Engine.Tools (Extends)

variable {P : Setup}

/-! ## The proof, round by round -/
theorem card_field (F : Field₂) : 2 ^ 16 < Fintype.card F.E := by
  obtain ⟨x, hx⟩ := F.spare
  have := Fintype.card_lt_of_injective_of_notMem F.nd F.nd_inj (b := x) fun ⟨i, e⟩ => hx i e.symm
  rwa [Fintype.card_fin] at this
theorem mean_point {F : Field₂} (f : F.E → ℝ≥0∞) :
    mean (unif F.Point) (fun p => f p.1) = mean (Nunatak.Engine.Check.coin (nodes F)) f := by
  have e : (fun z => ¬ Nunatak.Engine.Check.IsNode (nodes F) z) = fun z => ∀ i, z ≠ F.nd i := funext fun z => propext
    ⟨fun h i e => h ⟨i, i.isLt, by rw [e, nodes, dif_pos i.isLt]⟩, fun h ⟨k, hk, e⟩ => h ⟨k, hk⟩ (by rw [← e, nodes, dif_pos hk])⟩
  rw [Nunatak.Engine.Check.coin, e]
  exact @Nunatak.Engine.Slips.Signer.mean_subtype F.E _ _ (fun z => ∀ i, z ≠ F.nd i) (inferInstanceAs (Fintype F.Point))
    (inferInstanceAs (Nonempty F.Point)) f
namespace Inst
/-- The claim after the first `j` coins is false. -/
def Doomed (z : Inst P) (w : Weights P.F) (ms : Levels P) (pts : Fin 5 → P.F.E) (j : ℕ) : Prop :=
  Nunatak.Engine.Check.Doomed (ofBit P.F) (nodes P.F) z.T₁.1 z.T₁.2.1 z.T₂.2.1 z.T₁.2.2 z.T₂.2.2 (weightSeq w)
    (Nunatak.Engine.Check.Field.stream P.F z.st) z.pv (fun i => Nunatak.Engine.Check.Field.vals P.F (ms i)) pts j
variable {z : Inst P} (f : Fine z.T₁ z.T₂)
include f
theorem rounds : type_of% (Nunatak.Engine.Check.roundByRound (ofBit P.F) (RingHom.injective _) (nodes P.F) (dealer_nodes_injOn P.F)
    (card_field P.F) z.T₁.1 (sizes_of_le f.2.1).2.1 z.T₁.2.1 z.T₂.2.1 z.T₁.2.2 z.T₂.2.2
    (Nunatak.Engine.Check.Field.stream P.F z.st) z.pv) :=
  Nunatak.Engine.Check.roundByRound _ (RingHom.injective _) _ (dealer_nodes_injOn P.F) (card_field P.F) _ (sizes_of_le f.2.1).2.1 ..
theorem doomed_congr (w : Weights P.F) {ms ms' : Levels P} {pts pts' : Fin 5 → P.F.E} {j : ℕ}
    (e : ∀ k : Fin 5, (k : ℕ) < j → ms k = ms' k ∧ pts k = pts' k) : z.Doomed w ms pts j ↔ z.Doomed w ms' pts' j :=
  (rounds f).1 _ _ _ _ _ j fun k hk => ⟨by rw [(e k hk).1], (e k hk).2⟩
theorem doomed_weights (n : ¬ Holds z.T₁ z.T₂) (ms : Levels P) (pts : Fin 5 → P.F.E) :
    mean (unif (Weights P.F)) (fun w => ind (¬ z.Doomed w ms pts 0)) ≤ 1 / Fintype.card P.F.E := by
  refine le_trans (le_of_eq ?_) ((rounds f).2.1 n (fun i => Nunatak.Engine.Check.Field.vals P.F (ms i)) pts)
  rw [← Nunatak.Engine.Slips.Signer.mean_castLE f.2.2]
  refine congrArg _ (funext fun w => ind_congr (not_congr ?_))
  refine exists_congr fun y => and_congr_right fun _ => not_congr (Eq.congr_left ?_)
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [weightSeq, Nunatak.Engine.Check.weights, dif_pos hj', dif_pos (hj'.trans_le f.2.2)]; rfl
theorem doomed_point {w : Weights P.F} {ms : Levels P} {pts : Fin 5 → P.F.E} {j : Fin 5} (d : z.Doomed w ms pts j) :
    mean (unif P.F.Point) (fun p => ind (¬ z.Doomed w ms (update pts j p.1) (j + 1))) ≤ 64 / (Fintype.card P.F.E - 2 ^ 16 : ℕ) := by
  refine ((mean_point fun p => ind (¬ z.Doomed w ms (update pts j p) (j + 1))).trans_le ((rounds f).2.2.1 _ _ _ j d)).trans ?_
  have w := (sizes_of_le f.2.1).1
  have : Nunatak.Engine.Check.deg z.T₁.1.sum j ≤ 64 := by
    unfold Nunatak.Engine.Check.deg
    split_ifs with a b
    · norm_num
    · have := w 4 (by simp); omega
    · have := w j (by simp only [mem_Icc]; omega); omega
  gcongr
  exact_mod_cast this
end Inst

/-! ## Chains -/
section Chain
variable {T T' : Table P} {s s' : B32} {VP VP' : B64} {hs hs' : ℕ → B64} {w w' : Weights P.F} {ms ms' : Levels P}
  {pts pts' : Fin 5 → P.F.E} {j j' : ℕ}
theorem Chain.take (c : Chain T s VP hs w ms pts j) (l : j' ≤ j) : Chain T s VP hs w ms pts j' :=
  ⟨c.1, c.2.1, fun i hi => c.2.2 i (hi.trans_le l)⟩
theorem Chain.of_extends (e : Extends T T') (c : Chain T s VP hs w ms pts j) : Chain T' s VP hs w ms pts j :=
  ⟨e _ _ c.1, e _ _ c.2.1, fun i hi => have ⟨a, z, b, k⟩ := c.2.2 i hi; ⟨e _ _ a, z, e _ _ b, k⟩⟩
/-- **A hash fixes the chain that ends in it.** -/
theorem Chain.unique (i : Inj T) (c : Chain T s VP hs w ms pts j) (c' : Chain T s' VP' hs' w' ms' pts' j') (l : j ≤ 5) (l' : j' ≤ 5)
    (e : hs j = hs' j') : j = j' ∧ s = s' ∧ VP = VP' ∧ w = w' ∧ ∀ k : Fin 5, (k : ℕ) < j → ms k = ms' k ∧ pts k = pts' k := by
  induction j generalizing j' with
  | zero =>
    rcases j' with _ | j'
    · obtain ⟨rfl, rfl⟩ := Call.start.inj (Pt.pub.inj (i _ _ _ _ _ c.1 c'.1 rfl (congrArg some e.symm)))
      exact ⟨rfl, rfl, rfl, Option.some.inj (c.2.1.symm.trans (e ▸ c'.2.1)), fun _ hk => nomatch hk⟩
    · cases i _ _ _ _ _ c.1 (c'.2.2 ⟨j', l'⟩ j'.lt_succ_self).1 rfl (congrArg some e.symm)
  | succ j ih =>
    rcases j' with _ | j'
    · cases i _ _ _ _ _ (c.2.2 ⟨j, l⟩ j.lt_succ_self).1 c'.1 rfl (congrArg some e.symm)
    · obtain ⟨a, z, b, k⟩ := c.2.2 ⟨j, l⟩ j.lt_succ_self
      obtain ⟨a', z', b', k'⟩ := c'.2.2 ⟨j', l'⟩ j'.lt_succ_self
      obtain ⟨-, e₁, e₂⟩ := Call.chain.inj (Pt.pub.inj (i _ _ _ _ _ a a' rfl (congrArg some e.symm)))
      obtain ⟨rfl, r₁, r₂, r₃, r₄⟩ := ih (c.take j.le_succ) (c'.take j'.le_succ) (Nat.le_of_succ_le l) (Nat.le_of_succ_le l') e₁
      refine ⟨rfl, r₁, r₂, r₃, fun m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (r₄ m) fun hm => ?_⟩
      obtain rfl : m = ⟨j, l⟩ := Fin.ext hm
      obtain rfl : z = z' := Option.some.inj (b.symm.trans (by rw [show hs (j + 1) = hs' (j + 1) from e]; exact b'))
      exact ⟨e₂, k.symm.trans k'⟩
theorem extends_old (e : Extends T T') {x : Pt P} {v : Pt.Reply P x} (a : T' x = some v) (n : T x ≠ none) : T x = some v := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 n
  rw [hu, ← e _ _ hu, a]
/-- A chain whose hashes a closed table held was in that table. -/
theorem Chain.old (k : Closed T) (e : Extends T T') (c : Chain T' s VP hs w ms pts j) (a : T (.pub (.start s VP)) ≠ none)
    (b : ∀ i : Fin 5, (i : ℕ) < j → T (.pub (.chain s (hs i) (ms i))) ≠ none) : Chain T s VP hs w ms pts j := by
  have a := extends_old e c.1 a
  refine ⟨a, extends_old e c.2.1 (k.start _ _ _ a), fun i hi => ?_⟩
  obtain ⟨d, z, f, g⟩ := c.2.2 i hi
  have d := extends_old e d (b i hi)
  exact ⟨d, z, extends_old e f (k.chain _ _ _ _ d), g⟩

variable {Cl : Table P → B64 → Inst P → Prop} {x : Pt P} {r : Pt.Reply P x × Table P} {z : Inst P}
/-- A step changes no hash of a chain and no prover's view but its own point. -/
theorem step_frame_out (a : r ∈ (lawWith (ro (Pt.law P)) x.step T).support) {y : Pt P} (n : y ≠ x) {v : Pt.Reply P y} {h : B64}
    (o : y.out v = some h) (e : r.2 y = some v) : T y = some v := by
  rwa [step_frame a n fun c => ?_] at e
  obtain ⟨-, -, -, -, k, -⟩ := Pt.coin_spec c
  rw [(k v).1] at o; cases o
/-- **How a chain on a false statement leaves a doomed state.** -/
theorem leaves_doom (D : Decodes Cl) (k : Closed T) (safe : Safe Cl T) (a : r ∈ (lawWith (ro (Pt.law P)) x.step T).support)
    (n : T x = none) (d : ¬ Dup T x r.1) (cl : Cl r.2 VP z) (c : Chain r.2 s VP hs w ms pts j) (l : j ≤ 5) (f : ¬ Holds z.T₁ z.T₂)
    (u : ¬ z.Doomed w ms pts j) : Cl T VP z ∧ ((x = .pub (.start s VP) ∧ j = 0) ∨
      ∃ i : Fin 5, j = i + 1 ∧ x = .pub (.chain s (hs i) (ms i)) ∧ Chain T s VP hs w ms pts i) := by
  have g := step_grow a d
  have new (i : Fin 5) (hi : (i : ℕ) < j) : x.out r.1 ≠ some (hs i) := fun o => d ⟨n, _, o, by
    by_cases e : Pt.pub (.chain s (hs i) (ms i)) = x
    · exact .inr (e ▸ rfl)
    · exact .inl (mem_names (step_frame_out a e rfl (c.2.2 i hi).1) rfl)⟩
  have out {y : Pt P} {v : Pt.Reply P y} (e : y = x) (b : r.2 y = some v) : x.out r.1 = y.out v := by
    subst e; rw [Option.some.inj ((step_holds a).symm.trans b)]
  by_cases e : Pt.pub (.start s VP) = x
  · obtain ⟨y, V, b, p⟩ := D.view _ _ _ cl
    refine ⟨D.grow g (out_mem_names (step_frame_out a (by rw [← e]; simp) rfl p) rfl) cl, .inl ⟨e.symm, ?_⟩⟩
    by_contra hj
    exact new 0 (Nat.pos_of_ne_zero hj) (out e c.1)
  have st := step_frame_out a e rfl c.1
  have cl := D.grow g (mem_names st rfl) cl
  have last (i : Fin 5) (hi : (i : ℕ) < j) (e : Pt.pub (.chain s (hs i) (ms i)) = x) : j = i + 1 := by
    by_contra hj
    exact new ⟨i + 1, by omega⟩ (by simp only; omega) (out e (c.2.2 i hi).1)
  have old {j' : ℕ} (l' : j' ≤ j) (b : ∀ i : Fin 5, (i : ℕ) < j' → Pt.pub (.chain s (hs i) (ms i)) ≠ x) :
      Chain T s VP hs w ms pts j' := (c.take l').old k g.extends (by simp [st]) fun i hi => by
    simp [step_frame_out a (b i hi) rfl (c.2.2 i (hi.trans_le l')).1]
  by_cases b : ∃ i : Fin 5, (i : ℕ) < j ∧ Pt.pub (.chain s (hs i) (ms i)) = x
  · obtain ⟨i, hi, e⟩ := b
    refine ⟨cl, .inr ⟨i, last i hi e, e.symm, old hi.le fun i' hi' e' => ?_⟩⟩
    have := last i hi e; have := last i' (hi'.trans hi) e'; omega
  · exact absurd (safe _ _ _ _ _ _ _ j l cl (old le_rfl fun i hi e => b ⟨i, hi, e⟩) f) u

/-- Fresh weights leave the statement of `VP` false with no lane's claim false. -/
theorem mean_start (D : Decodes Cl) (i : Inj T) (VP : B64) : mean (unif (Weights P.F))
    (fun w => ind (∃ z ms pts, Cl T VP z ∧ ¬ Holds z.T₁ z.T₂ ∧ ¬ z.Doomed w ms pts 0)) ≤ 1 / Fintype.card P.F.E := by
  by_cases b : ∃ z, Cl T VP z ∧ ¬ Holds z.T₁ z.T₂
  · obtain ⟨z, cl, f⟩ := b
    refine le_trans (mean_ind_mono _ fun w _ ⟨z', ms, pts, cl', _, u⟩ => ?_) (Inst.doomed_weights (D.fine _ _ _ cl) f 0 0)
    obtain rfl := D.unique _ _ _ _ i cl cl'
    exact fun k => u ((Inst.doomed_congr (D.fine _ _ _ cl) w fun _ hk => absurd hk (Nat.not_lt_zero _)).1 k)
  · exact mean_le _ fun w _ => (ind_neg fun ⟨z, _, _, cl, f, _⟩ => b ⟨z, cl, f⟩).trans_le zero_le
/-- A fresh point takes the chain that ends in `h`, with the level `m`, out of a doomed state. -/
theorem mean_chain (D : Decodes Cl) (i : Inj T) (safe : Safe Cl T) (s : B32) (h : B64) (m : Nunatak.Engine.LevelVals P.F) :
    mean (unif P.F.Point) (fun p => ind (∃ VP z hs w ms pts, ∃ j : Fin 5, Cl T VP z ∧ ¬ Holds z.T₁ z.T₂ ∧
      Chain T s VP hs w ms pts j ∧ hs j = h ∧ ms j = m ∧ pts j = p.1 ∧ ¬ z.Doomed w ms pts (j + 1))) ≤
      64 / (Fintype.card P.F.E - 2 ^ 16 : ℕ) := by
  by_cases b : ∃ VP z hs w ms pts, ∃ j : Fin 5, Cl T VP z ∧ ¬ Holds z.T₁ z.T₂ ∧ Chain T s VP hs w ms pts j ∧ hs j = h ∧ ms j = m
  · obtain ⟨VP, z, hs, w, ms, pts, j, cl, f, c, e, e'⟩ := b
    have fine := D.fine _ _ _ cl
    refine le_trans (mean_ind_mono _ fun p _ ⟨VP', z', hs', w', ms', pts', j', cl', _, c', k, k', k'', u⟩ => ?_)
      (Inst.doomed_point fine (safe _ _ _ _ _ _ _ j j.2.le cl c f))
    obtain ⟨ej, -, rfl, rfl, agree⟩ := c.unique i c' j.2.le j'.2.le (e.trans k.symm)
    obtain rfl : j = j' := Fin.ext ej
    obtain rfl := D.unique _ _ _ _ i cl cl'
    refine fun t => u ((Inst.doomed_congr fine w fun q hq => ?_).1 t)
    by_cases o : q = j
    · subst o; exact ⟨e'.trans k'.symm, by rw [update_self, k'']⟩
    · rw [update_of_ne o]
      exact agree q (lt_of_le_of_ne (Nat.le_of_lt_succ hq) fun v => o (Fin.ext v))
  · exact mean_le _ fun p _ => (ind_neg fun ⟨VP, z, hs, w, ms, pts, j, cl, f, c, e, e', _⟩ =>
      b ⟨VP, z, hs, w, ms, pts, j, cl, f, c, e, e'⟩).trans_le zero_le
end Chain
end Stateless.Steps.Ops
