import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Mldsa87.Masked.Proof.Box.Facts
import Rime.Mldsa87.Masked.Proof.Sessions.InvSpec
import Shared.Games.Base.MeanRime
open Common.Hop Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Masked (Wraps Req)
variable {ρ : Row} {W : World ρ.n} {Z α : Type} {V : Z → Type}

section
variable (t : (z : Z) → V z) {hash : Bytes → Prog Z V Out}
theorem noDraw_digest (h : ∀ y, NoDraw (hash y)) (k : PK) (msg : Bytes) : NoDraw (digest hash k msg) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem eval_digest (k : PK) (msg : Bytes) :
    Hop.eval t (digest hash k msg) = take 64 (Hop.eval t (hash (muIn (fun y => Hop.eval t (hash y)) k msg))) := by
  simp [digest, muIn]
theorem noDraw_steer (h : ∀ y, NoDraw (hash y)) (A T hidden mu w) : NoDraw (steer hash A T hidden mu w) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => trivial
theorem eval_steer (A T hidden mu w) :
    Hop.eval t (steer hash A T hidden mu w) = steerAt (fun y => Hop.eval t (hash y)) A T hidden mu w := by
  simp [steer, steerAt]
theorem noDraw_picks (h : ∀ y, NoDraw (hash y)) (G : Group (Gs ρ W)) (c : Session ρ W) (pad) : NoDraw (Masked.picks G hash c pad) :=
  noDraw_each fun _ => noDraw_steer h ..
theorem eval_picks (G : Group (Gs ρ W)) (c : Session ρ W) (pad) :
    Hop.eval t (Masked.picks G hash c pad) = picksAt (fun y => Hop.eval t (hash y)) G c pad := by
  simp only [Masked.picks, eval_each, eval_steer]; rfl
theorem noDraw_recompute (h : ∀ y, NoDraw (hash y)) (k msg s) : NoDraw (recompute hash k msg s) :=
  noDraw_bind (noDraw_digest h ..) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_pointOf (h : ∀ y, NoDraw (hash y)) (k msg y) : NoDraw (pointOf hash k msg y) := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => trivial
  | some s => exact noDraw_bind (noDraw_bind (noDraw_recompute h ..) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
      noDraw_bind (noDraw_recompute h ..) fun _ => trivial
theorem noDraw_verdict (h : ∀ y, NoDraw (hash y)) (c k l ctx M a b) : NoDraw (verdict (Sg ρ W) c hash k l ctx M a b) :=
  noDraw_bind (noDraw_pointOf h ..) fun _ => noDraw_bind (noDraw_pointOf h ..) fun _ => trivial
end
theorem steerAt_spec {f : Bytes → Out} {A T hidden mu w} {p : Pick} (h : steerAt f A T hidden mu w = some p) :
    p.c = sampleInBall (f p.ctilde) ∧ admissible p.c = true ∧ ∃ w1, p.point = mu ++ w1Encode w1 := by
  simp only [steerAt, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, e⟩ := h
  have := choose_admissible hj
  rw [← e]
  exact ⟨by simp only, by simpa only using this, (cells A hidden w).w1 j, by simp only⟩
theorem length_take (o : Out) : (take 64 o).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
theorem pointOf_spec {f : Bytes → Out} {k msg y x} (h : Hop.eval f (pointOf call k msg y) = some x) :
    x.take 64 = take 64 (f (muIn f k msg)) ∧ muIn f k msg ∈ asked f (pointOf call k msg y) := by
  unfold pointOf at h ⊢
  cases e : Strong.sigDecode y with
  | none => simp [e] at h
  | some s =>
    simp only [e, Option.elim, eval_bind, eval_pure, Option.ite_none_right_eq_some, Option.some.injEq] at h
    refine ⟨?_, by simp [recompute, digest, muIn]⟩
    have r : (Hop.eval f (recompute call k msg s)).1 = take 64 (f (muIn f k msg)) := by simp [recompute, digest, muIn]
    rw [← h.2, r, List.take_left' (length_take _)]

variable (g : Table ρ W)
theorem Grown.refl (K : Kept ρ W) : Grown g K K := ⟨[], rfl, by simp⟩
variable {g}
theorem Grown.trans {K K' K'' : Kept ρ W} (h : Grown g K K') (h' : Grown g K' K'') : Grown g K K'' := by
  obtain ⟨l, rfl, t⟩ := h; obtain ⟨l', rfl, t'⟩ := h'
  exact ⟨l' ++ l, by simp, fun e he => (List.mem_append.1 he).elim (t' e) (t e)⟩
theorem Grown.mem {K K' : Kept ρ W} (h : Grown g K K') {e} (he : e ∈ K.log) : e ∈ K'.log := by
  obtain ⟨l, rfl, -⟩ := h; exact List.mem_append_right _ he
theorem Grown.apart {K K' : Kept ρ W} (h : Grown g K K') (a : K'.Apart) : K.Apart := fun x hx y hy => a x (h.mem hx) y (h.mem hy)
theorem Grown.fields {K K' : Kept ρ W} (h : Grown g K K') :
    K'.cells = K.cells ∧ K'.sent = K.sent ∧ K'.opened = K.opened ∧ K'.signed = K.signed := by
  obtain ⟨l, rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Grown.note (K : Kept ρ W) (z : Low ρ W) : Grown g K (K.note z (g.value z)) := ⟨[(z, g.value z)], rfl, by simp⟩
variable (g)
def heard (p : P α) (K : Kept ρ W) : Kept ρ W := { K with log := (asked g.f p).map (fun y => (.f y, head (g.f y))) ++ K.log }
theorem grown_heard (p : P α) (K : Kept ρ W) : Grown g K (heard g p K) :=
  ⟨_, rfl, fun e he => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 he; rfl⟩
theorem mem_heard {p : P α} {y} (h : y ∈ asked g.f p) (K : Kept ρ W) : (Low.f y, head (g.f y)) ∈ (heard g p K).log :=
  List.mem_append_left _ (List.mem_map_of_mem h)
variable {m : Sim ρ W (Low.Ans (ρ := ρ) (W := W))}
theorem fixed_onF (hm : ∀ y, m.f y = call (Low.f y)) {p : P α} (h : NoDraw p) (K : Kept ρ W) :
    fixed g (onF m p K) = .pure (Hop.eval g.f p, heard g p K) := by
  induction p generalizing K with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih =>
    have := ih (g.f y) (h _) (K.note (.f y) (head (g.f y)))
    simp only [onF, Prog.serve, hm] at this ⊢
    refine this.trans ?_
    simp [heard, asked, Kept.note]
def readAt (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) : (x : Pt ρ W) → x.Ans
  | .commit gid i sd => (cells ((gid, i), sd)).getD ((g (.s (.commit gid i sd))).1, g (.pad gid i (g (.s (.commit gid i sd))).1))
  | x => g (.s x)
theorem noDraw_reads {low : (z : Low ρ W) → Prog Z V z.Ans} (h : ∀ z, NoDraw (low z)) (b cells) (x : Pt ρ W) :
    NoDraw (reads low b cells x) := by
  cases x <;> try exact h _
  simp only [reads]
  cases cells _ with
  | some v => trivial
  | none => exact noDraw_bind (h _) fun v => by cases b; exacts [trivial, noDraw_map _ (h _)]
theorem eval_reads' (t : (z : Z) → V z) (low : (z : Low ρ W) → Prog Z V z.Ans) (cells) (x : Pt ρ W) :
    Hop.eval t (reads low true cells x) = readAt (fun z => Hop.eval t (low z)) cells x := by
  cases x <;> try rfl
  simp only [reads, readAt]
  cases cells _ <;> simp
def looked (x : Pt ρ W) (K : Kept ρ W) : Kept ρ W := if K.written x then K else K.note (.s x) (g.value (.s x))
theorem grown_looked (x : Pt ρ W) (K : Kept ρ W) : Grown g K (looked g x K) := by
  unfold looked; split_ifs; exacts [.refl g K, .note K _]
theorem fixed_look (μ : Masking ρ W) (x : Pt ρ W) (K : Kept ρ W) :
    fixed g (look (masked μ) x K) = .pure (readAt g K.cells x, looked g x K) := by
  have e : fixed g ((masked μ).h x K) = .pure (readAt g K.cells x) :=
    (fixed_eval g (noDraw_reads noDraw_call ..)).trans (congrArg _ (eval_reads' g call _ x))
  simp only [look, fixed_map, e, PMF.pure_map, looked]
  congr 2
  split_ifs with h
  · rfl
  · cases x <;> try rfl
    simp only [Kept.written, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    simp [readAt, h, mark, Table.value]
def padsAt (G : Group (Gs ρ W)) (c : Session ρ W) (sd : Fin ρ.n → Seed) (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) :
    Fin ρ.n → Dig × Wraps ρ := fun j => if j ∈ c.S.1 then readAt g cells (.commit G.gid j (sd j)) else (c.commits j, 0)
theorem fixed_looks {n : ℕ} (μ : Masking ρ W) (gid : Dig) (e : Fin n → Fin ρ.n) (b : Fin n → Prop) [DecidablePred b] (sd : Fin n → Seed)
    (d : Fin n → Dig × Wraps ρ) (K : Kept ρ W) : ∃ K', Grown g K K' ∧
    (∀ j, b j → K.cells ((gid, e j), sd j) = none → (Low.s (.commit gid (e j) (sd j)), g.value (.s (.commit gid (e j) (sd j)))) ∈ K'.log) ∧
    fixed g ((each n fun j => if b j then look (masked μ) (.commit gid (e j) (sd j)) else pure (d j) : KS ρ W _ _) K) =
      .pure (fun j => if b j then readAt g K.cells (.commit gid (e j) (sd j)) else d j, K') := by
  induction n generalizing K with
  | zero => exact ⟨K, .refl g K, fun j => j.elim0, congrArg (fun v => PMF.pure (v, K)) (funext fun j => j.elim0)⟩
  | succ n ih =>
    let K₁ := if b 0 then looked g (.commit gid (e 0) (sd 0)) K else K
    have g₁ : Grown g K K₁ := by simp only [K₁]; split_ifs; exacts [grown_looked g _ K, .refl g K]
    obtain ⟨K', g', m', e'⟩ := ih (fun j => e j.succ) (fun j => b j.succ) (fun j => sd j.succ) (fun j => d j.succ) K₁
    refine ⟨K', g₁.trans g', fun j hb hc => ?_, ?_⟩
    · cases j using Fin.cases with
      | zero => exact g'.mem (by simp [K₁, hb, looked, Kept.written, hc, Kept.note])
      | succ j => exact m' j hb (by rw [g₁.fields.1]; exact hc)
    · have s₁ : fixed g ((if b 0 then look (masked μ) (.commit gid (e 0) (sd 0)) else pure (d 0) : KS ρ W _ _) K) =
          .pure (if b 0 then readAt g K.cells (.commit gid (e 0) (sd 0)) else d 0, K₁) := by
        simp only [K₁]; split_ifs; exacts [fixed_look g μ _ K, rfl]
      show fixed g (_ >>= fun r : _ × Kept ρ W => _ >>= fun r' : _ × Kept ρ W => _) = _
      rw [fixed_bind, s₁, PMF.pure_bind, fixed_bind]
      erw [e']
      rw [PMF.pure_bind, g₁.fields.1]
      exact congrArg (fun v => PMF.pure (v, K')) (funext fun j => by cases j using Fin.cases <;> rfl)
theorem fixed_pads (μ : Masking ρ W) (G : Group (Gs ρ W)) (c : Session ρ W) (sd : Fin ρ.n → Seed) (K : Kept ρ W) :
    ∃ K', Grown g K K' ∧ (∀ j ∈ c.S.1, K.cells ((G.gid, j), sd j) = none →
      (Low.s (.commit G.gid j (sd j)), g.value (.s (.commit G.gid j (sd j)))) ∈ K'.log) ∧
    fixed g ((each ρ.n fun j => if j ∈ c.S.1 then look (masked μ) (.commit G.gid j (sd j)) else pure (c.commits j, 0) : KS ρ W _ _) K) =
      .pure (padsAt g G c sd K.cells, K') := fixed_looks g μ G.gid id (· ∈ c.S.1) sd (fun j => (c.commits j, 0)) K
end Rime.Mldsa87.MaskedForm.Share
