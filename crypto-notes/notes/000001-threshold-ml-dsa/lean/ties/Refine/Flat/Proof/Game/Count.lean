import Refine.Flat.Proof.Game.Carry
/-! # From acceptance by the code to a failure of extraction -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate Refine.Aggregate
open Aggregate.Iop (Word)

section
variable {Q C V α γ : Type} {A : Q → Type}
/-- Answers from G, and notes the answer. -/
abbrev noting (G : C → V) (c : C) (log : C → Option V) : Prog Q A (V × (C → Option V)) :=
  pure (G c, Function.update log c (some (G c)))

theorem ahead_log [Fintype C] [Fintype V] [Nonempty V] (p : Prog C (fun _ => V) α)
    (k : α × (C → Option V) → Prog Q A γ) (T : C → Option V) :
    (p.serve (fun c log => keeps (fun _ => unif V) (.inr c) log) T >>= k).Same
      (sample (unif (C → V)) >>= fun G => p.serve (noting (fill T G)) T >>= k) := by
  induction p generalizing T with
  | ret a => exact (Prog.Same.sample_const _ _).symm
  | draw l n ih =>
    exact (Prog.Same.right (sample l) fun b => ih b T).trans
      (Prog.Same.sample_swap l _ fun b G => (n b).serve (noting (fill T G)) T >>= k)
  | ask c n ih =>
    cases h : T c with
    | some v =>
      have e (G : C → V) : fill T G c = v := by simp [fill, h]
      refine Prog.Same.trans (.of_eq ?_) ((ih v T).trans (.of_eq ?_))
      · simp only [Prog.serve, keeps, h]; rfl
      · congr 1; funext G
        show _ = (n (fill T G c)).serve _ (Function.update T c (some (fill T G c))) >>= k
        rw [e, ← h, Function.update_eq_self]
    | none =>
      refine Prog.Same.trans (.of_eq ?_) ((Prog.Same.right (sample (unif V))
        fun v => ih v (Function.update T c (some v))).trans
          (fresh_fill h fun v G => (n v).serve (noting G) (Function.update T c (some v)) >>= k))
      simp only [Prog.serve, keeps, h]; rfl

theorem served_bind {σ β : Type} {Q' : Type} {R : Q' → Type} (h : (x : Q) → σ → Prog Q' R (A x × σ)) (p : Prog Q A α)
    (f : α → Prog Q A β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b s)
  | ask x k ih => exact (congrArg (h x s >>= ·) (funext fun r => ih r.1 r.2)).trans (bind_assoc _ _ _).symm

theorem below_noted (G : C → V) (q : Prog C (fun _ => V) Prop) (bad B : (C → Option V) → Prop)
    (h : ∀ log, bad log → Accepts G q ∧ B log) (log) :
    (q.serve (noting G) log >>= fun o => (pure (bad o.2) : Closed Prop)).Below
      (q.serve (noting G) log >>= fun o => pure (o.1 ∧ B o.2)) := by
  induction q generalizing log with
  | ret a => exact Prog.Below.pure (h log)
  | draw l n ih => exact Prog.Below.right (sample l) fun b => ih b (fun l hp => ⟨(h l hp).1 b, (h l hp).2⟩) log
  | ask c n ih => exact ih (G c) h _
end

namespace Framing
variable {In : Type} {Φ : Framing In} {w : ℕ}
theorem swap_law (hi : Φ.Inj) (hw : ∀ c, Φ.width c ≤ w) [Fintype (Slice U8)] [Fintype Block]
    (i : Fintype (In → Fin w → Word)) (n : Nonempty (In → Fin w → Word)) {α : Type} (k : (In → Fin w → Word) → Sha → Closed α) :
    (sample (unif Sha) >>= fun H => sample (@unif _ i n) >>= fun G => k (Φ.taken G H) H).Same
      (sample (@unif _ i n) >>= fun G => sample (unif Sha) >>= fun r => k G (Φ.patch (fun c => padded (G c)) r)) := by
  have pair (f : (In → Fin w → Word) → Sha → Closed α) := Prog.Same.sample_pair (@unif _ i n) (unif Sha) f
  simp only [← unif_prod] at pair
  refine (Prog.Same.sample_swap _ _ fun H G => k (Φ.taken G H) H).trans <| (pair fun G H => k (Φ.taken G H) H).trans <|
    (Prog.Same.sample_unif_equiv (swap_swap hi hw).toPerm fun p => k (Φ.taken p.1 p.2) p.2).symm.trans <|
    Prog.Same.trans (.right _ fun p => .of_eq ?_) (pair fun G r => k G (Φ.patch (fun c => padded (G c)) r)).symm
  exact congrArg (k · _) (congrArg Prod.fst (swap_swap hi hw p))
theorem source_streams (hi : Φ.withStreams.Inj) {z : In × ℕ} (hz : 8 * z.2 < Φ.width z.1) (T) (H : Sha) :
    Refine.Flat.withStreams T H (slice (Φ.frame z.1 z.2)) = H (slice (Φ.frame z.1 z.2)) := by
  rw [withStreams_eq, patch, source_none (Φ := streams) (x := slice (Φ.frame z.1 z.2)) fun y hy e => nomatch hi (.inr y.1, y.2) (.inl z.1, z.2) hy hz e]
  rfl
theorem taken_streams (hi : Φ.withStreams.Inj) (G : In → Fin w → Word) (T) (H : Sha) :
    (fun c (i : Fin w) => if i.val < Φ.width c then Φ.read (Refine.Flat.withStreams T H) c i else G c i) = Φ.taken G H := by
  funext c i
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  rw [read, read, source_streams hi (z := (c, i.val / 8)) (by dsimp only; omega)]
end Framing

/-- The chance that the code accepts while found fails is at most the extraction error, if the code accepts only where the
model does, and found follows from the relation on the extracted witness. -/
theorem missed_le {Stmt C W Pf Y β : Type} {w : ℕ} [Fintype C] [Fintype (Slice U8)] [Fintype Block] {Φ : Framing C}
    (hi : Φ.withStreams.Inj) (hw : ∀ c, Φ.width c ≤ w) (iV : Fintype (Fin w → Word)) (nV : Nonempty (Fin w → Word))
    (rel : Stmt → W → Prop) (verify : Stmt → Pf → Prog C (fun _ => Fin w → Word) Prop)
    (extract : (C → Option (Fin w → Word)) → Stmt → Pf → W) {ε : ℕ → ℝ}
    (hS : (@ProofSystem.mk Stmt C (Fin w → Word) W Pf iV nV rel verify extract).Extracts ε) (T)
    (code : Sha → Y → Result (Option β)) (read : Y → Stmt × Pf) (found : Y → (C → Option (Fin w → Word)) → Prop)
    (hc : ∀ G r y, ∃ o, code (Φ.withStreams.patch (both G T) r) y = .ok o ∧ (o.isSome → Accepts G (verify (read y).1 (read y).2)))
    (hf : ∀ y log, rel (read y).1 (extract log (read y).1 (read y).2) → found y log)
    (A : Prog (Slice U8) (fun _ => Block) Y) {n : ℕ} (hA : A.Calls (fun _ => true) n) :
    missed Φ T code (fun y => verify (read y).1 (read y).2) found A ≤ ε n := by
  obtain rfl : iV = Pi.instFintype := Subsingleton.elim _ _
  let ans (r : Sha) (x : Slice U8) : Prog C (fun _ => Fin w → Word) Block :=
    (Φ.source x).elim (pure (withStreams T r x)) fun z => (fun v => Φ.block z (padded v) (r x)) <$> call z.1
  let P : Prog C (fun _ => Fin w → Word) (Sha × Y) := sample (unif Sha) >>= fun r => (r, ·) <$> A.via (ans r)
  have calls (r : Sha) {α : Type} {p : Prog (Slice U8) (fun _ => Block) α} {n : ℕ} (hp : p.Calls (fun _ => true) n) :
      (p.via (ans r)).Calls (fun _ => true) n := by
    induction p generalizing n with
    | ret a => trivial
    | draw l k ih => exact fun a => ih a (hp a)
    | ask x k ih =>
      refine calls_bind (a := 1) ?_ hp.1 fun a => ih a (hp.2 a)
      show Prog.Calls _ ((Φ.source x).elim _ _) 1
      cases Φ.source x with
      | none => trivial
      | some z => exact ⟨le_rfl, fun _ => trivial⟩
  let sha (G : C → Fin w → Word) (r : Sha) := withStreams T (Φ.patch (fun c => padded (G c)) r)
  let asked (G : C → Fin w → Word) (h : Sha) (x : Slice U8) (log : C → Option (Fin w → Word)) :
      Closed (Block × (C → Option (Fin w → Word))) :=
    pure (h x, (Φ.source x).elim log fun z => Function.update log z.1 (some (G z.1)))
  have served (G r) {α : Type} (p : Prog (Slice U8) (fun _ => Block) α) (log) :
      ((p.via (ans r)).serve (noting G) log : Closed _) = p.serve (asked G (sha G r)) log := by
    induction p generalizing log with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b log)
    | ask x k ih =>
      show Prog.serve _ (Prog.bind ((Φ.source x).elim _ _) _) log = Prog.serve _ (k (sha G r x)) ((Φ.source x).elim _ _)
      cases e : Φ.source x with
      | none =>
        have : sha G r x = withStreams T r x := by
          simp only [sha, Framing.withStreams_eq]
          unfold Framing.patch
          rw [e]
          rfl
        rw [this]
        exact ih _ log
      | some z =>
        obtain ⟨hz, rfl⟩ := Framing.source_some e
        have : sha G r (slice (Φ.frame z.1 z.2)) = Φ.block z (padded (G z.1)) (r (slice (Φ.frame z.1 z.2))) := by
          simp only [sha]
          rw [Framing.source_streams hi hz, Framing.patch, e]
          rfl
        rw [this]
        exact ih _ _
  let K (G : C → Fin w → Word) (h : Sha) : Closed Prop := A.serve (asked G h) (fun _ => none) >>= fun s =>
    (verify (read s.1).1 (read s.1).2).serve (noting G) s.2 >>= fun o =>
      pure (∀ r, code h s.1 = .ok r → r.isSome ∧ ¬ found s.1 o.2)
  let Q : Prog C (fun _ => Fin w → Word) ((Stmt × Pf) × Prop) :=
    P >>= fun y => (read y.2, ·) <$> verify (read y.2).1 (read y.2).2
  let k (o : ((Stmt × Pf) × Prop) × (C → Option (Fin w → Word))) : Closed Prop :=
    pure (o.1.2 ∧ ¬ rel o.1.1.1 (extract o.2 o.1.1.1 o.1.1.2))
  refine le_trans ?_ (hS n ((fun y => read y.2) <$> P) (Prog.Calls.map fun r => (calls r hA).map))
  refine Prog.Below.pr (p := sample (unif Sha) >>= fun H => sample (unif (C → Fin w → Word)) >>= fun G =>
    K (fun c i => if i.val < Φ.width c then Φ.read (withStreams T H) c i else G c i) (withStreams T H)) ?_ _
  simp only [Framing.taken_streams hi]
  refine (Prog.Below.of_same (Framing.swap_law hi.left hw _ _ fun G H => K G (withStreams T H))).trans
    (Prog.Below.trans ?_ ((Prog.Below.of_same (ahead_log Q k fun _ => none).symm).trans (Prog.Below.of_same (.of_eq ?_))))
  · refine Prog.Below.right _ fun G => ?_
    have e : (Q.serve (noting (fill (fun _ => none) G)) (fun _ => none) >>= k) = sample (unif Sha) >>= fun r =>
        A.serve (asked G (sha G r)) (fun _ => none) >>= fun s => (verify (read s.1).1 (read s.1).2).serve (noting G) s.2 >>=
          fun o => pure (o.1 ∧ ¬ rel (read s.1).1 (extract o.2 (read s.1).1 (read s.1).2)) := by
      refine congrArg (Prog.draw _) (funext fun r => ?_)
      show Prog.serve (noting G) (((r, ·) <$> A.via (ans r)) >>= _) _ >>= k = A.serve (asked G (sha G r)) (fun _ => none) >>= _
      rw [← served, bind_map_left, served_bind, bind_assoc]
      refine congrArg _ (funext fun s => ?_)
      rw [serve_map, bind_map_left]
    rw [e]
    refine Prog.Below.right _ fun r => Prog.Below.right _ fun s => below_noted G _
      (fun log => ∀ o, code (sha G r) s.1 = .ok o → o.isSome ∧ ¬ found s.1 log)
      (fun log => ¬ rel (read s.1).1 (extract log (read s.1).1 (read s.1).2)) (fun log hb => ?_) _
    obtain ⟨o, eo, ho⟩ := hc G r s.1
    rw [Framing.patch_both hi] at eo
    exact ⟨ho (hb o eo).1, fun hr => (hb o eo).2 (hf _ _ hr)⟩
  · show Prog.serve _ (P >>= _) _ >>= k = Prog.serve _ (_ <$> P) _ >>= _
    rw [serve_map, bind_map_left, served_bind, bind_assoc]
    refine congrArg _ (funext fun s => ?_)
    rw [serve_map, bind_map_left]
    rfl

end Refine.Flat
