import MoulinUnaided.Proof.Box.GateBlocks
import MoulinUnaided.Proof.Box.GateHandRun
import MoulinUnaided.Proof.Box.GateTry
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} (O : Table)

abbrev Pads (G : Setup) := Streams G (Auth Fp) × Streams G (Vec 5 Fq)
abbrev OwnB := Auth Fp × (Tn → Fin 256 → Fin 3 → Fp)
def simBatch (m : Sim G) (P : Finset (Party G)) (key : StoredShare) (h : Party G) (o : Batch (Sh G)) (e : Fin 8 → Fin 4 → Pair) (A : Mat)
    (π : Pads G) (dth : Party G → Tn → Pair) (x : OwnB) : Firsts G × Sim G :=
  let z := o.map (stand P h)
  let out := m.s.addBatch P key A π.1 π.2
    (fun j => if j = h then ⟨⟨z.entry.k - x.1, z.entry.key⟩,
        fun i => (z.attempts i).map fun (y : Attempt Fp) => { y with digit := fun g => { y.digit g with mask := -x.2 i g } }⟩
      else o.map (share P j))
    fun j i y => if j = h then ⟨flat (x.2 i), e i.1 i.2, 0⟩ else y.third (G.cls key.home).row A (dth j i)
  (out.1, { m with
    s := out.2, told := update m.told m.s.runs.length ⟨x.1, 0, 0, 0, 0⟩
    notes := update m.notes m.s.runs.length fun i => (z.attempts i).elim ⟨0, 0, 0, 0, 0⟩ fun y =>
      ⟨flat fun g => (y.digit g).tie - x.2 i g - (y.digit g).mask, y.test.tie, 0, 0, 0⟩ })
def boxTries (row : Proof.Row) (z : Batch Fp) (b : Fin 8 → Drawn) (d : Fin 8 → Fin 4 → Pair) (j : Fin 8) : Fin 4 → Proof.Box.Attempt :=
  boxTry row (fun i => (z.attempts (j, i)).elim 0 offset) (b j) (d j)
def bothBatch (D : Duo G) (P : Finset (Party G)) (key : StoredShare) (nb : ℕ) (h : Party G) (o : Batch (Sh G)) (b : Fin 8 → Drawn)
    (d : Fin 8 → Fin 4 → Pair) (π : Pads G) (dth : Party G → Tn → Pair) (x : OwnB) : Firsts G × Duo G :=
  let τ := boxTries (G.cls key.home).row (o.map (stand P h)) b d
  let out := simBatch D.1 P key h o (fun j => if j.val < nb then fun i => (τ j i).e else 0) (O (.a key.rho)) π dth x
  (out.1, out.2, D.2.set key.of (addBlocks (D.holder key.of)
    (blocksOf (fun j : Fin 8 => j.val < nb) (fun j => blockNo D.1.s.runs.length (j, 0)) τ)))
variable {O} {D : Duo G} {s : State G} {P : Finset (Party G)} {key : StoredShare} {nb : ℕ} {x : Script G} {h : Party G} {o : Batch (Sh G)}
theorem canBatch_some (hc : s.canBatch P key nb x = some (h, o)) : lead P = some h ∧
    x.out (Box.batch (G.cls key.home).row nb) = some o ∧ s.batches < G.B ∧ s.Takes P key ∧
    x.True P (Box.batch (G.cls key.home).row nb) := by
  simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hc
  obtain ⟨_, h1, _, h2, ⟨h3, h4, -, -, -, h5⟩, rfl, rfl⟩ := hc
  exact ⟨h1, h2, h3, h4, h5⟩
theorem has_cls (f : D.Facts O) (hk : D.Has O key) : (D.holder key.of).cls = G.cls key.home := by
  obtain ⟨u, hu, -, h1, h2⟩ := hk.run
  rw [← h1, ← h2]
  exact (f.runs _ u hu).cls
theorem blockNo_injective (r : ℕ) : Injective fun j : Fin 8 => blockNo r (j, 0) := fun _ _ e =>
  Fin.ext (Nat.add_left_cancel e)
theorem both_batch (f : D.Facts O) (hc : D.1.s.canBatch P key nb x = some (h, o)) (F : Firsts G × Duo G → ℝ≥0∞) :
    avg (fixed O (both (.batch P key nb x) D)) F = avg (each 8 fun _ => dither4 (G.cls key.home).row) fun d =>
      avg (dithers G (G.cls key.home).row) fun dth => avg (unif (Fin 8 → Drawn)) fun b => avg (unif (Pads G)) fun π =>
        avg (unif OwnB) fun y => F (bothBatch O D P key nb h o b d π dth y) := by
  obtain ⟨h1, -, h2, h3, -⟩ := canBatch_some hc
  have hk := has_key f h1 h3
  obtain ⟨-, -, -, -, k1, k2, -⟩ := f.keys _ (holder_mem D hk.lt)
  rw [both_eq, Sim.judged, Sim.batch, hc]
  dsimp only
  rw [run_bind, ← set_holder D hk.lt, run_blocks O _ hk.lt 8 _ _ _ _ (by rw [hk.live]; rfl) (blockNo_injective _)
    (fun j => lookup_none fun x hx => by have := k1 x hx; unfold blockNo; omega) (by change _ ≤ 8 * G.B; omega), each_unif,
    has_cls f hk, mean_comm]
  refine congrArg _ (funext fun d => Eq.trans (congrArg _ (funext fun b => ?_)) (pull3 _ _ _ _))
  rw [run_bind, run_ora, run_bind, run_sample]
  refine congrArg _ (funext fun π => ?_)
  dsimp only
  rw [run_bind, run_sample]
  refine congrArg _ (funext fun dth => ?_)
  rw [run_bind, run_sample]
  exact congrArg _ (funext fun y => run_pure O _ _ _)
theorem both_batch_none (hc : D.1.s.canBatch P key nb x = none) (F : Firsts G × Duo G → ℝ≥0∞) :
    avg (fixed O (both (.batch P key nb x) D)) F = F (none, D) := by
  rw [both_eq, Sim.judged, Sim.batch, hc]
  exact run_pure O _ _ _

def realBatch (s : State G) (P : Finset (Party G)) (key : StoredShare) (A : Mat) (own : Party G → Batch Fp) (π : Pads G)
    (dth : Party G → Tn → Pair) : Firsts G × State G :=
  s.addBatch P key A π.1 π.2 own fun j i y => y.third (G.cls key.home).row A (dth j i)
abbrev FreeB := Auth Fp × (Fin 982 → Moulin.F) × (Fin 8 → Drawn) × (Tn → (Fin 256 → Fin 3 → Fp) × Keys)
def drawnBatch (r : Proof.Row) (P : Finset (Party G)) (h : Party G) (o : Batch (Sh G)) (x : FreeB) (j : Party G) : Batch Fp :=
  if j = h then let z := o.map (stand P h)
    ⟨z.entry.plus x.1 x.2.1, fun i => (z.attempts i).map fun y => y.plus r x.1.v (Proof.slice (x.2.2.1 i.1).1.nonce i.2)
      ((x.2.2.1 i.1).2 i.2).1.gn ((x.2.2.1 i.1).2 i.2).2 (x.2.2.2 i).1 (x.2.2.2 i).2⟩
  else o.map (share P j)
theorem mean_dithers (r : Proof.Row) (h : Party G) (F : (Party G → Tn → Pair) → ℝ≥0∞) : avg (dithers G r) F =
    avg (each 8 fun _ => dither4 r) fun d => avg (dithers G r) fun dth => F (update dth h (uncurry d)) := by
  rw [mean_comm, dithers, each_redraw _ _ h]
  exact congrArg _ (funext fun _ => mean_map' _ _ _)
theorem answer_batch (hB : BatchGives) (hc : s.canBatch P key nb x = some (h, o)) (F : Firsts G × State G → ℝ≥0∞) :
    avg (fixed O (answer (.batch P key nb x) s)) F = avg (each 8 fun _ => dither4 (G.cls key.home).row) fun d =>
      avg (dithers G (G.cls key.home).row) fun dth => avg (unif FreeB) fun y => avg (unif (Pads G)) fun π =>
        F (realBatch s P key (O (.a key.rho)) (drawnBatch (G.cls key.home).row P h o y) π (update dth h (uncurry d))) := by
  obtain ⟨h1, h2, -, -, h4⟩ := canBatch_some hc
  have := congrArg (avg · fun a => avg (unif (Pads G)) fun π => avg (dithers G (G.cls key.home).row) fun dth =>
    F (realBatch s P key (O (.a key.rho)) a π dth)) (hB G _ nb P h x o (mem_sdiff.1 (lead_mem h1)).1 h2 h4)
  rw [mean_map, mean_map, pull3 (unif _), mean_dithers _ h] at this
  rw [answer, hc]
  dsimp only
  rw [at_bind, at_sample]
  refine Eq.trans (congrArg _ (funext fun o' => ?_)) this
  rw [at_bind, at_call, at_bind, at_sample]
  refine congrArg _ (funext fun π => ?_)
  rw [at_bind, at_sample]
  exact congrArg _ (funext fun dth => at_pure O _ _)
theorem answer_batch_none (hc : s.canBatch P key nb x = none) (F : Firsts G × State G → ℝ≥0∞) :
    avg (fixed O (answer (.batch P key nb x) s)) F = F (none, s) := by
  rw [answer, hc]
  exact at_pure O _ _
end MoulinUnaided.Box.Gate
