import Glaze.Game.Proof.Generated.PlantPlan
import Glaze.Game.Proof.Seeded.Cells
/-! # Writing a deal into the oracles: cells, invariants and tools -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ : Type}

/-! ## Cells -/
/-- The points of the oracles and of the tables apart. -/
inductive Cell (ρ : Row)
  | ora (z : Ora₅ ρ) | piece (x : Entries ρ × PieceSet ρ) | noise (x : Entries ρ × Finset (Party ρ)) | pair (x : Entries ρ × Party ρ × Party ρ)
abbrev Cell.Val : Cell ρ → Type | ora z => z.Ans | piece _ | noise _ => Pair | pair _ => B32
def noiseLaw (ρ : Row) (G : Finset (Party ρ)) : PMF Pair := (ρ.noise G).elim (pure 0) fun a => wide a
def Cell.law : (c : Cell ρ) → PMF c.Val | ora z => z.law | piece _ => wide ρ.α | noise x => noiseLaw ρ x.2 | pair _ => Common.unif B32
/-- The cells of a deal. At level 3 only reads touch them. -/
def Cell.Lazy : Cell ρ → Prop | ora (.coin ..) | ora (.commit ..) | ora (.digest ..) => False | _ => True
abbrev Cells (ρ : Row) := Tab (Cell.Val (ρ := ρ))
def cells (m : Mach Γ R) : Cells Γ.ρ | .ora z => m.table z | .piece x => m.pieces x | .noise x => m.noises x | .pair x => m.pairs x
def put (m : Mach Γ R) (T : Cells Γ.ρ) : Mach Γ R :=
  { m with table := fun z => T (.ora z), pieces := fun x => T (.piece x), noises := fun x => T (.noise x), pairs := fun x => T (.pair x) }
theorem put_cells (m : Mach Γ R) : put m (cells m) = m := rfl
@[simp] theorem cells_put (m : Mach Γ R) (T) : cells (put m T) = T := funext fun c => by cases c <;> rfl
theorem put_put (m : Mach Γ R) (T T') : put (put m T) T' = put m T' := rfl
/-- The state of level 4: no tables apart, and no fresh strings. -/
def strip (m : Mach Γ R) : Mach Γ R :=
  { m with pieces := fun _ => none, noises := fun _ => none, pairs := fun _ => none, secrets := fun p => { m.secrets p with fresh := 0 } }
/-- An empty cell of a deal may be drawn at once. -/
def Fills (W : Cells ρ → ℝ≥0∞) : Prop := ∀ c T, c.Lazy → T c = none → W T = mean c.law fun a => W (update T c (some a))
/-- The cells of deals keep their values. -/
def Ext (T T' : Cells ρ) : Prop := ∀ c a, c.Lazy → T c = some a → T' c = some a
/-- What makes a point unfit for a new deal: the input of a salt, the seed of a matrix, or a salt. -/
def name : Ora₅ ρ → Option ((Entries ρ × (Party ρ → B32)) ⊕ Rho ⊕ Dig)
  | .salt v c => some (.inl (v, c)) | .matrix rho => some (.inr (.inl rho))
  | .piece _ salt _ | .noise _ salt _ | .pairKey _ _ _ salt => some (.inr (.inr salt)) | _ => none
def names (T : Tab (Ora₅.Ans (ρ := ρ))) : Set ((Entries ρ × (Party ρ → B32)) ⊕ Rho ⊕ Dig) := {a | ∃ z, T z ≠ none ∧ name z = some a}

/-! ## Invariants -/
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ)
structure Good (m : Mach Γ R) : Prop where
  run : ¬ m.stop
  tosses : ∀ i, m.tosses i ≤ R₀ ∧ {run | m.sent (i, run) ≠ none}.encard ≤ m.tosses i
  owner : ∀ v i run, m.owner (v, i) = some run → m.sent (i, run) ≠ none ∧ ∀ v', m.owner (v', i) = some run → v' = v
  got : ∀ v i s, m.got (v, i) = some s → (∃ run, m.owner (v, i) = some run ∧ (m.secrets (i, run)).seeds = s) ∧ ∀ U, s U = none ↔ i ∈ U.1
  opened : ∀ v i c s, m.opened v i = some (c, s) →
    m.got (v, i) = some s ∧ ∀ l ∉ C, ∀ U : PieceSet Γ.ρ, i ∉ U.1 → l ∉ U.1 → (m.got (v, l)).map (· U) = some (s U)
  number : ∀ v r, m.number v = some r → r < m.count ∧ ∀ v', m.number v' = some r → v' = v
  count : ∀ i ∉ C, ∃ S : Finset ℕ, #S = m.count ∧ ∀ run ∈ S, ∃ v, m.number v ≠ none ∧ m.owner (v, i) = some run
  apart : ∀ v, m.number v = none → (∀ U, m.pieces (v, U) = none) ∧ (∀ G, m.noises (v, G) = none) ∧ ∀ a b, m.pairs (v, a, b) = none
/-- The cells that party `i` with the seeds `s` reads on the view `v` hold the deal `d` and the pair keys `K`. -/
structure Hits (T : Cells Γ.ρ) (v : Entries Γ.ρ) (salt : Dig) (d : Deal Γ.ρ) (K : PairKeys Γ.ρ) (i : Party Γ.ρ) (s : SeedList Γ.ρ) : Prop where
  piece : ∀ U, i ∉ U.1 → C ⊆ U.1 → T (.piece (v, U)) = some (d.piece U)
  piece' : ∀ U x, s U = some x → ¬ C ⊆ U.1 → T (.ora (.piece x salt U)) = some (d.piece U)
  zero : ∀ G, Γ.ρ.noise G = none → d.estimate G = 0
  noise : ∀ G, i ∈ G → Γ.ρ.noise G ≠ none → Disjoint C G →
    T (.noise (v, G)) = some (d.estimate G - ∑ U with Disjoint U.1 G, d.piece U)
  noise' : ∀ G, i ∈ G → Γ.ρ.noise G ≠ none → ¬ Disjoint C G → ∃ key, T (.ora (.noiseKey G (among s G))) = some key ∧
    T (.ora (.noise key salt G)) = some (d.estimate G - ∑ U with Disjoint U.1 G, d.piece U)
  pair : ∀ l ∉ C, T (.pair (v, min i l, max i l)) = some (K (min i l) (max i l))
  pair' : ∀ l ∈ C, T (.ora (.pairKey (min i l) (max i l) (among s {i, l}) salt)) = some (K (min i l) (max i l))
/-- The cells of each numbered view hold its draws. -/
def Fits (x : Fin R → Drawn Γ.ρ) (m : Mach Γ R) : Prop := ∀ v r, m.number v = some r → ∃ salt,
  m.table (.salt v (m.coins v)) = some (salt, (x r).1.1) ∧ m.table (.matrix (x r).1.1) = some (x r).1.2 ∧
  ∀ i ∉ C, ∃ s, m.got (v, i) = some s ∧ Hits C (cells m) v salt (x r).2.1 (x r).2.2 i s
/-- The coordinate `j` may be drawn anew from `p`. -/
def Anew {ι β : Type} (μ : PMF (ι → β)) (p : PMF β) (j : ι) : Prop := ∀ g, mean μ g = mean p fun a => mean μ fun y => g (update y j a)
abbrev Deals' (Γ : Setting) (R : ℕ) := PMF (Fin R → Drawn Γ.ρ)
abbrev Noises (Γ : Setting) (R : ℕ) := PMF (Fin R × Party Γ.ρ → Pair)
/-- `μ` and `ν` are the distributions of the deals and the parties' noises at level 4, given the state `m` of level 3. The calls to come cost `q`. -/
structure Inv (Q q : ℕ) (μ : Deals' Γ R) (ν : Noises Γ R) (m : Mach Γ R) : Prop where
  good : Good C R₀ m
  size : (names m.table).encard + q ≤ Q
  fits : ∀ x ∈ μ.support, Fits C x m
  deals : ∀ r : Fin R, m.count ≤ r → Anew μ (drawing (deal Γ.ρ)) r
  noises : ∀ r i, (∀ v, m.number v = some r → m.made (v, i) = none) → Anew ν (ownNoise Γ.ρ) (r, i)
def build (x : Fin R → Drawn Γ.ρ) (ψ : Fin R × Party Γ.ρ → Pair) (r : Fin R) : Full Γ := let d := (x r).2.1
  (((x r).1, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l ∈ Cᶜ, ψ (r, l))⟩, (x r).2.2), fun l => ψ (r, l))
def both (μ : Deals' Γ R) (ν : Noises Γ R) (G : (Fin R → Full Γ) → ℝ≥0∞) : ℝ≥0∞ := mean μ fun x => mean ν fun ψ => G (build C x ψ)
/-- What the views that are still to be numbered can cost. -/
def left (Q : ℕ) (m : Mach Γ R) : ℝ≥0∞ := (R₀ - m.count : ℕ) * (3 * Q / 2 ^ 256)
/-- The values of the rest of a run at the levels 3 and 4. -/
structure Next {β : Type} (Q q : ℕ) (F : (β × Mach Γ R) × σ → ℝ≥0∞) (F' : (Fin R → Full Γ) → (β × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  stop : ∀ r, r.1.2.stop → F r = 0
  fills : ∀ a m h, Fills fun T => F ((a, put m T), h)
  le : ∀ a m h μ ν, Inv C R₀ Q q μ ν m → F ((a, m), h) ≤ both C μ ν (fun X => F' X ((a, strip m), h)) + left R₀ Q m
abbrev Host (Γ : Setting) (σ : Type) := (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)
/-- One call that comes in order. -/
def Step (y : Inner Γ) : Prop := ∀ (R : ℕ) (σ : Type) (H : Host Γ σ) (X₀ : Fin R → Full Γ) Q q F F' m h μ ν,
  Next C R₀ Q q F F' → Inv C R₀ Q (q + cost y) μ ν m → m.Allows C n Qr R₀ y →
  mean (lawWith H (machine test C n Qr R₀ 3 X₀ y m) h) F ≤
    both C μ ν (fun X => mean (lawWith H (machine test C n Qr R₀ 4 X y (strip m)) h) (F' X)) + left R₀ Q m

/-! ## Tools -/
section Tools
variable {Q Q' α β γ τ ι : Type} {A : Q → Type} {A' : Q' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {c : Prog Q A α} {f : α → Prog Q A β} (h : Leaves P c) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_all {P : α → Prop} (c : Prog Q A α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : α → Prop} {P' : β → Prop} {c : Prog Q A α} {f : α → β} (h : Leaves P c) (h' : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> c) := leaves_bind (f := fun a => pure (f a)) h h'
theorem leaves_mono {P P' : α → Prop} {c : Prog Q A α} (h : Leaves P c) (h' : ∀ a, P a → P' a) : Leaves P' c := by
  simpa using leaves_map (f := id) h h'
theorem leaves_each {k : ℕ} {f : Fin k → Prog Q A α} {P : Fin k → α → Prop} (h : ∀ j, Leaves (P j) (f j)) :
    Leaves (fun y => ∀ j, P j (y j)) (each k f) := by
  induction k with
  | zero => exact fun j => j.elim0
  | succ k ih => exact leaves_bind (h 0) fun a ha => leaves_bind (ih fun j => h j.succ) fun y hy j => by cases j using Fin.cases; exacts [ha, hy _]
theorem leaves_across [Fintype ι] {f : ι → Prog Q A α} {P : ι → α → Prop} (h : ∀ j, Leaves (P j) (f j)) :
    Leaves (fun y => ∀ j, P j (y j)) (across f) :=
  leaves_map (leaves_each fun k => h _) fun y hy j => by simpa using hy (Fintype.equivFin ι j)
/-- A property of results, and an invariant of the host. -/
theorem leaves_serve {P : α → Prop} {I : τ → Prop} {k : (x : Q) → τ → Prog Q' A' (A x × τ)} (hk : ∀ x s, I s → Leaves (fun r => I r.2) (k x s))
    {c : Prog Q A α} (hc : Leaves P c) {s : τ} (hs : I s) : Leaves (fun r => P r.1 ∧ I r.2) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact ⟨hc, hs⟩
  | draw l f ih => exact fun b => ih b (hc b) hs
  | ask x f ih => exact leaves_bind (hk x s hs) fun r hr => ih r.1 (hc _) hr
/-- Hosts that differ only at calls which the program does not make. -/
theorem serve_only {o : Q → Bool} {k k' : (x : Q) → τ → Prog Q' A' (A x × τ)} (e : ∀ x s, ¬ o x → k x s = k' x s) {c : Prog Q A α}
    (hc : c.Calls o 0) (s : τ) : c.serve k s = c.serve k' s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b) s)
  | ask x f ih =>
    have h : ¬ o x := fun h => by simpa [h] using hc.1
    show (k x s).bind _ = (k' x s).bind _
    rw [e x s h]; exact congrArg _ (funext fun r => ih r.1 (by simpa using hc.2 r.1) r.2)
theorem each_hit {k : (x : Q) → τ → Prog Q' A' (A x × τ)} {s : τ} {l : ℕ} {f : Fin l → Prog Q A α} {y : Fin l → α}
    (h : ∀ j, (f j).serve k s = pure (y j, s)) : (each l f).serve k s = pure (y, s) := by
  induction l with
  | zero => exact congrArg (fun a => Prog.ret (a, s)) (Subsingleton.elim _ _)
  | succ l ih =>
    simp only [each_succ, serve_seq, h 0, pure_bind, ih fun j => h j.succ, serve_pure]
    exact congrArg (fun a => Prog.ret (a, s)) (Fin.cons_self_tail y)
theorem across_hit [Fintype ι] {k : (x : Q) → τ → Prog Q' A' (A x × τ)} {s : τ} {f : ι → Prog Q A α} {y : ι → α}
    (h : ∀ j, (f j).serve k s = pure (y j, s)) : (across f).serve k s = pure (y, s) := by
  rw [across, serve_map, each_hit (y := fun j => y ((Fintype.equivFin ι).symm j)) fun j => h _]
  exact congrArg (fun a => Prog.ret (a, s)) (funext fun j => congrArg y (Equiv.symm_apply_apply ..))
theorem anew_indep [Fintype ι] (p : ι → PMF β) (j : ι) : Anew (indep p) (p j) j := fun g => by
  let e := Fintype.equivFin ι
  simp only [indep, mean_map]
  rw [mean_each_update _ (e j)]
  simp only [e, Equiv.symm_apply_apply]
  refine congrArg _ (funext fun a => congrArg _ (funext fun y => congrArg g (funext fun k => ?_)))
  simp [update_apply]
theorem Anew.map {μ : PMF (ι → β)} {p : PMF β} {j j' : ι} (h : Anew μ p j) (ne : j ≠ j') (b : β) : Anew (μ.map (update · j' b)) p j := fun g => by
  simp only [mean_map]
  rw [h]; simp only [update_comm ne]
theorem names_update (T : Tab (Ora₅.Ans (ρ := ρ))) (z a) : (names (update T z a)).encard ≤ (names T).encard + 1 := by
  refine le_trans (Set.encard_le_encard (t := names T ∪ {a | name z = some a}) fun b ⟨w, h, e⟩ => ?_) ((Set.encard_union_le ..).trans ?_)
  · by_cases c : w = z
    · exact .inr (c ▸ e)
    · exact .inl ⟨w, by rwa [update_of_ne c] at h, e⟩
  · gcongr; exact Set.encard_le_one_iff.2 fun a b h h' => Option.some.inj (h.symm.trans h')
theorem names_congr {T T' : Tab (Ora₅.Ans (ρ := ρ))} (h : ∀ z, (Cell.ora z).Lazy → T' z = T z) : names T' = names T := by
  ext a; refine exists_congr fun z => and_congr_left fun e => ?_
  rw [h z (by cases z <;> first | trivial | cases e)]
end Tools
variable {C}
theorem Hits.mono {T T' : Cells Γ.ρ} {v salt d K i s} (h : Hits C T v salt d K i s) (e : Ext T T') : Hits C T' v salt d K i s :=
  ⟨fun U a b => e _ _ trivial (h.piece U a b), fun U x a b => e _ _ trivial (h.piece' U x a b), h.zero,
    fun G a b c => e _ _ trivial (h.noise G a b c),
    fun G a b c => let ⟨k, x, y⟩ := h.noise' G a b c; ⟨k, e _ _ trivial x, e _ _ trivial y⟩,
    fun l a => e _ _ trivial (h.pair l a), fun l a => e _ _ trivial (h.pair' l a)⟩
variable {n Qr R₀}
theorem halt_of (m : Mach Γ R) {P : Prop} (h : ¬ P) : m.halt P = m := by simp [Mach.halt, h]
theorem allows_strip (m : Mach Γ R) (y) : (strip m).Allows C n Qr R₀ y ↔ m.Allows C n Qr R₀ y := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl
theorem allows_put (m : Mach Γ R) (T y) : (put m T).Allows C n Qr R₀ y ↔ m.Allows C n Qr R₀ y := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl
theorem machine_of {k X y} {m : Mach Γ R} (h : m.Allows C n Qr R₀ y) : machine test C n Qr R₀ k X y m =
    (fun r => (r.1, r.2.after y r.1)) <$> answer test C k X y (m.before C y) := by rw [machine, halt_of m (not_not.2 h)]

/-! ## The call that opens a coin -/
variable (C)
/-- The state after the coin `c` is written and noted. -/
def tossed (m : Mach Γ R) (i : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) (c : B32) : Mach Γ R :=
  { m with
    table := update m.table (.coin i c) (some (v i).digest)
    opened := update m.opened v (update (m.opened v) i (some (c, (m.secrets (i, run)).seeds))) }
theorem answer_coin {k} (hk : 2 ≤ k) (X) (i run v) (m : Mach Γ R) : answer test C k X (.act i run (.coin v)) m =
    sample (Common.unif B32) >>= fun c => (c, ·) <$> numbering C k X v (tossed m i run v c) := by
  simp only [answer, if_pos hk]; rfl
def coinsOf (m : Mach Γ R) (v : Entries Γ.ρ) (l : Party Γ.ρ) : B32 :=
  (m.opened v l).elim ((anyOf fun c => m.table (.coin l c) = some (v l).digest).getD 0) (·.1)
/-- The state after the view gets the number `r`. -/
def counted (m : Mach Γ R) (v : Entries Γ.ρ) (r : Fin R) : Mach Γ R :=
  { m with count := m.count + 1, number := update m.number v (some r), coins := update m.coins v (coinsOf m v) }
def Due (m : Mach Γ R) (v : Entries Γ.ρ) : Prop := (∀ l ∉ C, m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R
theorem numbering_not {k X v} {m : Mach Γ R} (h : ¬ Due C m v) : numbering C k X v m = pure m := dif_neg h
theorem numbering_three {X v} {m : Mach Γ R} (h : Due C m v) : numbering C 3 X v m = pure (counted m v ⟨m.count, h.2.2⟩) := dif_pos h
theorem numbering_four {X v} {m : Mach Γ R} (h : Due C m v) : numbering C 4 X v m =
    sample (Common.unif Dig) >>= fun salt => sample (Common.unif (Finset (Party Γ.ρ) → B32)) >>= fun κ =>
    pure ({ counted m v ⟨m.count, h.2.2⟩ with table := plant C m.toLab v (early C (X ⟨m.count, h.2.2⟩).1) salt κ }.halt
      (¬ Clean m.table v (coinsOf m v) (X ⟨m.count, h.2.2⟩).1.1.1 salt)) := dif_pos h
/-- The seeds that honest parties hold on a view, and the noise keys. -/
def seedsOf (m : Mach Γ R) (v : Entries Γ.ρ) : SeedList Γ.ρ := fun U => do (← m.opened v (← anyOf fun l => l ∉ C ∧ l ∉ U.1)).2 U
def keyOf (m : Mach Γ R) (v : Entries Γ.ρ) (κ : Finset (Party Γ.ρ) → B32) (G : Finset (Party Γ.ρ)) : B32 :=
  (m.table (.noiseKey G (among (seedsOf C m v) G))).getD (κ G)
/-- The cells after all cells of the view `v` are filled from the draws `x`. -/
def planted (m : Mach Γ R) (v : Entries Γ.ρ) (x : Drawn Γ.ρ) (salt : Dig) (κ : Finset (Party Γ.ρ) → B32) : Cells Γ.ρ :=
  let d := x.2.1; let noise (G : Finset (Party Γ.ρ)) := d.estimate G - ∑ U with Disjoint U.1 G, d.piece U
  fun
  | .ora (.salt v' c) => if v' = v ∧ c = coinsOf m v then some (salt, x.1.1) else m.table (.salt v' c)
  | .ora (.matrix rho) => if rho = x.1.1 then some x.1.2 else m.table (.matrix rho)
  | .ora (.piece s salt' U) => if ¬ C ⊆ U.1 ∧ salt' = salt ∧ seedsOf C m v U = some s then some (d.piece U) else m.table (.piece s salt' U)
  | .ora (.noiseKey G s) => if (¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ ¬ Disjoint C G) ∧ s = among (seedsOf C m v) G then some (keyOf C m v κ G)
      else m.table (.noiseKey G s)
  | .ora (.noise y salt' G) => if (¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ ¬ Disjoint C G) ∧ salt' = salt ∧ y = keyOf C m v κ G then some (noise G)
      else m.table (.noise y salt' G)
  | .ora (.pairKey a b s salt') => if (a < b ∧ ¬ {a, b} ⊆ C ∧ ¬ Disjoint C {a, b}) ∧ salt' = salt ∧ s = among (seedsOf C m v) {a, b} then
      some (x.2.2 a b) else m.table (.pairKey a b s salt')
  | .ora z => m.table z
  | .piece (v', U) => if v' = v ∧ C ⊆ U.1 then some (d.piece U) else m.pieces (v', U)
  | .noise (v', G) => if v' = v ∧ Γ.ρ.noise G ≠ none ∧ Disjoint C G then some (noise G) else m.noises (v', G)
  | .pair (v', a, b) => if v' = v ∧ a ∉ C ∧ b ∉ C then some (x.2.2 a b) else m.pairs (v', a, b)

end Glaze.Game.Generated.Plant.Writing
