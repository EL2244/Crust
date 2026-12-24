import Glaze.Game.Quantum.At228.Proof.Argument.Opened
import Glaze.Game.Quantum.At228.Proof.Argument.Run
/-! # Zero knowledge of one block, from the distribution of what the columns fix -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Top given_holds mean_bijective same_each same_each_draw)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {β : Type} (g : (z : Ora₃ Γ) → z.Ans) (k : Book Γ)

/-- The result of the work under fixed oracles. -/
def workOf (t : Start Γ) (q : Quotients) (v : Values) : ℕ → ℕ → ℕ × Finset (Fin 8192)
  | 0, n => (n, ∅)
  | tries + 1, n => if (g (.finish t q v n)).1 = 0 then (n, (g (.finish t q v n)).2) else workOf t q v tries (n + 1)
theorem run_work (t q v tries n) (f : ℕ × Finset (Fin 8192) → Pen Γ β) :
    run g (reading (work t q v tries n) >>= f) k = run g (f (workOf g t q v tries n)) k := by
  induction tries generalizing n with
  | zero => rfl
  | succ tries ih =>
    rw [work, reading_seq, bind_assoc, run_challenge g k (z := .finish t q v n) trivial, workOf]
    split_ifs
    · rfl
    · exact ih _
theorem workOf_card (hg : ∀ z, g z ∈ z.law.support) (t q v tries n) : #(workOf g t q v tries n).2 ≤ 32 := by
  induction tries generalizing n with
  | zero => exact Nat.zero_le _
  | succ tries ih =>
    rw [workOf]
    split_ifs
    · exact (finish_card (hg (.finish t q v n))).le
    · exact ih _
variable (b : Name Γ) (ds : Fin 8192 → Dig) (f : Front) (d : Dig) (s : Shown)
/-- One position opens with the entries `a`. -/
def openAt (G : Finset (Fin 8192)) (vals : Fin 8192 → Top → Rows × (Fin 22 → Score)) (p : Fin 8192) (a : Top) : Pen Γ (Option Column) :=
  if p ∈ G then do
    let salt ← sample (Common.unif B32); writing (.leaf b p (vals p a) salt) (ds p); pure (some (a, salt, f.tree.path 13 p))
  else pure none
/-- The end of an opening, for the salt of the leaf, the combined values `v₂`, the start of the work and the entries `a`. -/
def ending (m : Told) (salt : B32) (v₂ : Fin 7 → Fin 4 → Fin 32 → Score) (n : ℕ) (a : Fin 8192 → Top) : PMF ((Opened × B32 × Proof) × Book Γ) :=
  let t := startOf b s f m.1 m.2.1; let q := m.2.2.1; let w := workOf g t q (m.2.2.2, v₂) (2 ^ 20) n
  (run g (each 8192 fun p => openAt b ds f w.2 (leafValues (g (.degree b f.tree.top)) f.test (g (.points t q)) (m.2.2.2, v₂)) p (a p))
    (wrote k (.entries b (s.1 % Γ.ρ.K) m.1 salt) d)).map fun r => ((m.1, salt, ⟨f.tree.top, f.test, m.2.1, q, (m.2.2.2, v₂), w.1, r.1⟩), r.2)
/-- The rest of an opening, once the columns have fixed their messages. -/
def rest (m : Told) : PMF ((Opened × B32 × Proof) × Book Γ) :=
  (Common.unif B32).bind fun salt => (Common.unif (Fin 7 → Fin 4 → Fin 32 → Score)).bind fun v₂ => (Common.unif (Fin (2 ^ 63))).bind fun n =>
    (Common.unif (Fin 8192 → Top)).bind (ending g k b ds f d s m salt v₂ n)
theorem loop_fake (G : Finset (Fin 8192)) (vals : Fin 8192 → Top → Rows × (Fin 22 → Score)) :
    (each 8192 fun p => if p ∈ G then do
        let (top, salt) ← sample (Common.unif (Top × B32))
        writing (.leaf b p (vals p top) salt) (ds p); pure (some (top, salt, f.tree.path 13 p))
      else pure none : Pen Γ (Fin 8192 → Option Column)).Same
      (sample (Common.unif (Fin 8192 → Top)) >>= fun a => each 8192 fun p => openAt b ds f G vals p (a p)) := by
  rw [← Ladder.each_unif]
  refine .trans (same_each fun p => ?_) (same_each_draw _ _)
  unfold openAt
  split_ifs
  · rw [unif_prod]
    exact (Prog.Same.sample_pair _ _ fun top salt => do
      writing (.leaf b p (vals p top) salt) (ds p); pure (some (top, salt, f.tree.path 13 p))).symm
  · exact (Prog.Same.sample_const _ _).symm
theorem run_fake (hb : b.2.2 = s.1 / Γ.ρ.K) :
    run g (fakeOpen ds f d b s) k = (drawn b s f (fun t => g (.mix t)) fun t q => g (.points t q)).bind (rest g k b ds f d s) := by
  obtain ⟨id, i, n⟩ := b
  obtain rfl : n = s.1 / Γ.ρ.K := hb
  unfold fakeOpen Faked.prove drawn rest ending
  simp only [Option.elim_some, map_bind, run_draw, unif_prod (α := Opened) (β := B32), PMF.bind_bind, PMF.bind_map, comp_def, run_write,
    run_challenge _ _ (z := .mix _) trivial, run_challenge _ _ (z := .points _ _) trivial, run_work, run_challenge _ _ (z := .degree _ _) trivial]
  refine congrArg _ (funext fun leaf => ?_)
  iterate 3 refine (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  rw [run_seq, run_same _ _ (loop_fake _ ds f _ (leafValues _ _ _ _)), run_draw, PMF.bind_bind]
  rfl
theorem points_apart (hg : ∀ z, g z ∈ z.law.support) (t q) : Injective (g (.points t q)) ∧ ∀ i, 2 ^ 20 ≤ (g (.points t q) i).val :=
  given_holds (P := fun e : Fin 7 → Score => Injective e ∧ ∀ i, 2 ^ 20 ≤ (e i).val) ⟨fun i => ((2 ^ 20 + i.val : ℕ) : Score), by decide⟩ (hg (.points t q))
theorem points_ne (hg : ∀ z, g z ∈ z.law.support) (t q i) : g (.points t q) i ≠ 0 := fun e => by
  have := (points_apart g hg t q).2 i
  rw [e, ZMod.val_zero] at this
  exact absurd this (by norm_num)
theorem loop_half (G : Finset (Fin 8192)) (vals : Fin 8192 → Top → Rows × (Fin 22 → Score)) (top : Fin 8192 → Top) (salts : Fin 8192 → B32)
    (x : Fin 8192 → Rows × (Fin 22 → Score)) (h : ∀ p, vals p (top p) = x p) :
    each 8192 (fun p => (if p ∈ G then some (top p, salts p, f.tree.path 13 p) else none : Option Column).elim (pure none) fun y => do
      let salt ← sample (Common.unif B32); writing (.leaf b p (x p) salt) (ds p); pure (some (y.1, salt, y.2.2))) =
    each 8192 fun p => openAt b ds f G vals p (top p) := by
  refine congrArg _ (funext fun p => ?_)
  unfold openAt
  split_ifs
  · rw [h]; rfl
  · rfl
theorem remask_row (z γ t) : (remask z γ t).row = z.row := by
  funext k r; simp only [Sealed.row, remask]
theorem topsOf_row (z : Sealed) : topsOf z.col (fun u k r => z.more u k (r.castLE (by norm_num))) =
    fun p k r => (z.row k (r.castLE (by norm_num))).eval (pointAt p) := by
  funext p k r; simp only [topsOf, Sealed.row]
theorem run_half (hg : ∀ z, g z ∈ z.law.support) (x : Opened) (w : Spot → Score) (z : Sealed) (last : ∀ g, 236 ≤ g.val → z.col g = 0)
    (masks : z.mask = (remask z (g (.degree b f.tree.top)) f.test).mask) :
    let m := told b s f x w (fun t => g (.mix t)) (fun t q => g (.points t q)) z.col
    run g (halfOpen z ds f d b s x w) k =
      (Common.unif B32).bind fun salt => (Common.unif (Fin (2 ^ 63))).bind fun n => ending g k b ds f d s m salt
        (fun i k u => ∑ r, g (.points (startOf b s f m.1 m.2.1) m.2.2.1) i ^ r.val * z.more u k r) n
        (topsOf z.col fun u k r => z.more u k (r.castLE (by norm_num))) := by
  intro m
  unfold halfOpen Sealed.prove
  simp only [reading_seq, reading_sample, reading_pure, bind_assoc, pure_bind, run_draw, run_write,
    run_challenge _ _ (z := .mix _) trivial, run_challenge _ _ (z := .points _ _) trivial, run_work]
  refine congrArg _ (funext fun salt => congrArg _ (funext fun n => ?_))
  rw [run_seq, loop_half b ds f _ (leafValues (g (.degree b f.tree.top)) f.test (g (.points (startOf b s f m.1 m.2.1) m.2.2.1))
    (m.2.2.2, fun i k u => ∑ r, g (.points (startOf b s f m.1 m.2.1) m.2.2.1) i ^ r.val * z.more u k r)) _ _ _ fun p => by
      rw [masks]
      exact leafValues_true z last _ _ (points_apart g hg (startOf b s f m.1 m.2.1) m.2.2.1).1 (points_ne g hg _ _) p, topsOf_row]
  unfold ending
  simp only [m, told, startOf, run_pure, PMF.map, comp_def]
theorem ending_congr (m salt v₂ n) {a a' : Fin 8192 → Top}
    (h : ∀ p ∈ (workOf g (startOf b s f m.1 m.2.1) m.2.2.1 (m.2.2.2, v₂) (2 ^ 20) n).2, a p = a' p) :
    ending g k b ds f d s m salt v₂ n a = ending g k b ds f d s m salt v₂ n a' := by
  unfold ending
  refine congrArg (fun l => PMF.map _ (run g (each 8192 l) _)) (funext fun p => ?_)
  unfold openAt
  split_ifs with c
  · rw [h p c]
  · rfl
theorem run_honest (hg : ∀ z, g z ∈ z.law.support) (x : Opened) (w : Spot → Score) (col) (last : ∀ g, 236 ≤ g.val → col g = 0) :
    ((Common.unif (Fin 32 → Rows)).bind fun more => (Common.unif Test).bind fun mask => (Common.unif (Fin 8192 → B32)).bind fun salt =>
      run g (halfOpen (remask ⟨col, more, mask, salt⟩ (g (.degree b f.tree.top)) f.test) ds f d b s x w) k) =
    rest g k b ds f d s (told b s f x w (fun t => g (.mix t)) (fun t q => g (.points t q)) col) := by
  have half (more mask salt) := run_half g k b ds f d s hg x w (remask ⟨col, more, mask, salt⟩ (g (.degree b f.tree.top)) f.test) last (by
    conv_rhs => rw [remask, remask_row]
    rfl)
  simp only [half]
  simp only [remask, PMF.bind_const]
  generalize told b s f x w (fun t => g (.mix t)) (fun t q => g (.points t q)) col = m
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun salt => ext_mean fun φ => ?_))
  simp only [mean_bind]
  refine (mean_bijective (split_more (points_apart g hg (startOf b s f m.1 m.2.1) m.2.2.1).1 (points_ne g hg _ _)) fun y =>
    mean (Common.unif (Fin (2 ^ 63))) fun n => mean (ending g k b ds f d s m salt y.1 n (topsOf col y.2)) φ).trans ?_
  rw [mean_unif_prod]
  refine mean_congr _ fun v₂ _ => (mean_comm ..).trans (mean_congr _ fun n _ => ?_)
  exact mean_tops col (workOf_card g hg ..) (fun a => mean (ending g k b ds f d s m salt v₂ n a) φ) fun a a' h => by
    rw [ending_congr g k b ds f d s m salt v₂ n h]

theorem blind_of (h : Columns) : Blind := by
  intro Γ g ds f d b s x y k hg hb hw
  refine Eq.trans ?_ (run_fake g k b ds f d s hb).symm
  rw [← h.2 Γ b s f x y _ _ hw (points_apart g hg), PMF.bind_map]
  unfold sealing
  simp only [Ladder.pmf_bind, Ladder.pmf_pure, PMF.bind_bind, PMF.pure_bind]
  exact bind_congr_support _ fun col hc => run_honest g k b ds f d s hg _ _ col (given_holds (h.1 _) hc).2.2

end Glaze.Game.At228.Argument
