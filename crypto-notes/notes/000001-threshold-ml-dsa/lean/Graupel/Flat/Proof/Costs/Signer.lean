import Graupel.Flat.Proof.Costs.Layers
/-! # Flat Graupel: the calls of the solvers that play the ideal signer -/
noncomputable section
namespace Graupel.Flat.Count
open Classical Function Common
open Graupel.Proof
open Graupel.Proof.Sign (Caps Held)
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_le costs_elim costs_each costs_drawn
  costs_sample costs_via)
open Graupel.Flat.Signer (Tries Try Holder Named Close)
variable {Q' Z β γ ρ δ σ κ : Type} {R : Q' → Type} {V : Z → Type} {w : Q' → ℕ} {a d m n : ℕ} {f : Fee}
attribute [local irreducible] Whole.Costs

/-- Each part of the code weighs at most its fee, and a call of H weighs d. The fee for opens holds the two calls for μ. -/
structure Priced (c : Signer.Code R V β γ ρ δ σ) (w : Q' → ℕ) (d : ℕ) (f : Fee) : Prop where
  ora : ∀ z s, Weighs w (c.ora z s) f.ora
  hash : ∀ s y, Weighs w (c.hash s y) d
  more : ∀ x n s, Weighs w (c.more x n s) f.more
  fixes : ∀ x b s, Weighs w (c.fixes x b s) f.fix
  opens : ∀ x μ W s, Weighs w (c.opens x μ W s) (f.opens - 2 * d)
  room : 2 * d ≤ f.opens
  tells : ∀ x r s, Weighs w (c.tells x r s) f.tell
  closes : ∀ x y s, Weighs w (c.closes x y s) f.close
variable (C : Caps)
theorem Priced.serve {c : Signer.Code R V β γ ρ δ σ} (h : Priced c w d f) (pub x s) : Weighs w (c.serve C pub x s) (f.call x) := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x <;> dsimp only [Signer.Code.serve, Fee.call]
  · exact costs_map (h.ora ..)
  · exact costs_map (h.more ..)
  · split
    exacts [ite (costs_map (h.fixes ..)) pure, pure]
  · split
    exacts [next (digest (h.hash s) ..) h.room fun _ => costs_map (h.opens ..), pure]
  · split
    exacts [ite (costs_map (h.tells ..)) pure, pure]
  · split
    exacts [costs_map (h.closes ..), pure]
theorem Priced.forges {c : Signer.Code R V β γ ρ δ σ} (h : Priced c w d f) (pub o s) : Weighs w (c.forges pub o s) (6 * d) :=
  costs_elim pure fun _ => costs_le (verify (h.hash _) ..) (fun _ => costs_add (m := 0) (digest (h.hash _) ..) fun _ => pure)
    (by omega)
theorem hosted {code : κ → Signer.Code R V β γ ρ δ σ} (h : ∀ k, Priced (code k) w d f) (key x s) :
    Weighs w (Signer.hosting C code key x s) (f.call x) := costs_map ((h _).serve C ..)
/-- No call weighs. -/
abbrev Fee.none : Fee := ⟨0, 0, 0, 0, 0, 0⟩
theorem unpaid {α : Type} (p : Prog (Signer.Call Z γ) (Signer.Call.Reply V ρ) α) : Weighs Fee.none.call p 0 :=
  (free p).weaken (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl) le_rfl

/-! ## The parts of an attempt -/
section
variable (k : Holder) {H : Bytes → Prog Q' R Out} (h : ∀ y, Weighs w (H y) d)
include h
theorem picked (x o) : Weighs w (Signer.picked k H x o) (16 * d) := costs_map (firstPick h _)
theorem repicked (x) : Weighs w (Signer.repicked k H x) (32 * d) :=
  costs_le (m := 0) (costs_add (costs_each fun _ => h _) fun _ => picked k h ..) (fun _ => pure) (by omega)
theorem blind (G x) : Weighs w (Signer.blind G H x) (32 * d) :=
  costs_add (m := 0) (pick h ..) fun _ => costs_elim pure fun _ => costs_map (costs_sample _)
omit h
theorem telling {other : Try → Prog Q' R (Option (Fin P4 × Try))} (h : ∀ x, Weighs w (other x) n) (x r) :
    Weighs w (Signer.telling other x r) n := ite pure (h _)
theorem closing (x : Close) (y) {lock : Held → Prog Q' R (x.Symbols × σ)} (h : ∀ u, Weighs w (lock u) n) (masks s) :
    Weighs w (Signer.closing C x y lock masks s) n :=
  costs_elim pure fun _ => ite (costs_add (m := 0) (h _) fun _ => costs_map (costs_sample _))
    (costs_le (n := 0) (m := 0) pure (fun _ => costs_map (costs_sample _)) n.zero_le)
theorem fresh (make : Seed → PMF β) (nb j) (s : σ) : Weighs w (Signer.fresh (R := R) C make nb j s) 0 :=
  ite (costs_drawn fun _ => costs_map (costs_sample _)) pure
theorem unlocked (M shut x y) (s : σ) : Weighs w (Signer.unlocked (R := R) C M shut x y s) 0 :=
  ite (costs_drawn fun _ => closing C _ _ (fun _ => costs_map (costs_sample _)) _ _)
    (closing C _ _ (fun _ => costs_map (costs_sample _)) _ _)
variable {up : (z : Inner) → Prog Q' R z.Ans} (u : ∀ z, Weighs w (up z) d)
include u
theorem looked (set y) : Weighs w (Signer.read up set y) d := costs_elim (u _) fun _ => pure
theorem reading (z set) : Weighs w (Signer.reading up z set) d := by
  rcases z with (_ | _) | _
  exacts [looked u .., u _, u _]
end
/-- The real steps, where the oracles below are free. -/
theorem real (k : Holder) {up : (z : Inner) → Prog Q' R z.Ans} (u : ∀ z, Weighs w (up z) 0)
    {ora : (z : Z) → σ → Prog Q' R (V z × σ)} {more : γ → ℕ → σ → Prog Q' R (Option (ρ × List Named × σ))}
    (h : ∀ z s, Weighs w (ora z s) a) (h' : ∀ x j s, Weighs w (more x j s) m) :
    Priced (Signer.real C k up ora more) w 0 ⟨a, m, 0, 0, 0, 0⟩ :=
  ⟨h, fun _ _ => u _, h', fun _ _ _ => costs_map (costs_sample _),
    fun _ _ _ _ => costs_map (costs_add (m := 0) (costs_each (n := 0) fun _ => u _) fun _ => picked (d := 0) k (fun _ => u _) ..), le_rfl,
    fun _ _ _ => telling (repicked (d := 0) k fun _ => u _) .., fun _ _ _ => closing C _ _
      (fun _ => costs_map (costs_add (m := 0) (matrices u ..) fun _ => costs_sample _)) _ _⟩

/-! ## The rows -/
theorem planted (name k) : Priced (Signer.planted (R := R) C name k) (sided w 0) 0 .none := by
  have u (z : Top) : Weighs (sided w 0) (call (Sum.inr z) : Prog _ (Two R Top.Ans) _) 0 := costs_call _ le_rfl
  refine real C _ (fun _ => u _) ?_ fun _ _ _ => ite (costs_drawn fun _ => costs_add (m := 0) (u _) fun _ =>
    costs_add (m := 0) (few (n := 0) (Fin.isLt _) fun _ => costs_add (m := 0) (u _) fun _ => costs_map (u _)) fun _ => pure) pure
  rintro (z | z) s
  exacts [costs_map (u _), costs_map (written _ _ (fun _ => u _) _)]
theorem tabled (name) {rows : Holder → Prog Q' R (GeneratorSeed × Signer.Rowed)} (h : ∀ k, Weighs w (rows k) n) (B) :
    Weighs w ((Signer.tabled C name rows).run B ()) n := by
  have p : Pays (Signer.tabled C name rows) w 0 Fee.none.call (n + 0) (6 * 0) := by
    refine ⟨fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_add (costs_via (fun _ => ?_) (h _)) fun _ => pure,
      hosted C (planted C name) (·.2.1.pk), fun _ _ => (planted C name _).forges ..⟩
    exact costs_call _ le_rfl
  exact (run p (fun i => unpaid (B i)) ()).mono (by omega)
theorem opening (name B) : Weighs (fun _ => 1) ((Signer.toOpening C name).run B ()) 1 :=
  tabled C name (fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_call _ le_rfl) fun _ => pure) B
theorem circular (name B) : Weighs (fun _ => 1) ((Signer.toCircular C name).run B ()) 1 :=
  tabled C name (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_call _ le_rfl) fun _ => costs_drawn fun _ => pure) B

/-! ## The last lock secret -/
theorem peek (s : Signer.Streamed C) (z) : Weighs (sided (fun _ => 1) 0) (s.look C z) 12 := by
  refine costs_elim (costs_map (costs_drawn fun _ => ?_)) fun _ => pure
  split
  · exact ite (costs_map (costs_each (n := 1 + (1 + 0)) fun _ => costs_add (costs_call _ le_rfl) fun _ =>
      costs_add (costs_call _ le_rfl) fun _ => pure)) pure
  · exact pure
theorem lasting (k) : Priced (Signer.lasting C k) (sided (fun _ => 1) 0) 0 ⟨12, 0, 0, 0, 0, 12⟩ := by
  have u (z : Inner) : Weighs (sided (fun _ => 1) 0) (call (Sum.inr z) : Signer.Solving C z.Ans) 0 := costs_call _ le_rfl
  refine ⟨?_, fun _ _ => u _, fun _ _ _ => costs_map (fresh C ..), fun _ _ _ => costs_map (costs_sample _),
    fun _ _ _ _ => costs_map (costs_add (m := 0) (costs_each (n := 0) fun _ => u _) fun _ => picked (d := 0) k (fun _ => u _) ..), le_rfl,
    fun _ _ _ => telling (repicked (d := 0) k fun _ => u _) .., fun _ _ _ => closing C _ _ (fun _ => ?_) _ _⟩
  · rintro ((_ | _) | _) s
    exacts [costs_then (u _) (Nat.zero_le _), costs_map (peek C ..), costs_then (u _) (Nat.zero_le _)]
  · exact costs_le (m := 12 + 0) (costs_each (n := 0) fun _ => u _) (fun _ => ite (costs_add (peek C ..) fun _ =>
      costs_map (costs_sample _)) (costs_map (costs_sample _))) le_rfl
theorem pays_toLast : Pays (Signer.toLast C) (fun _ => 1) 0 (Fee.call ⟨12, 0, 0, 0, 0, 12⟩) 0 0 :=
  ⟨fun _ => costs_map (costs_sample _), hosted C (lasting C) (·.pk), fun _ _ => (lasting C _).forges ..⟩

/-! ## The unlock key -/
theorem unlocking (k) {up : (z : Inner) → Prog Q' R z.Ans} (u : ∀ z, Weighs w (up z) 0) (i b) :
    Priced (Signer.unlocking C k up i b) w 0 .none :=
  ⟨fun _ _ => costs_map (reading u ..), fun _ _ => looked u .., fun x j s => fresh C (fun _ => Rejection.idealBlock) x j s,
    fun _ _ _ => costs_drawn fun _ => costs_map (costs_sample _),
    fun _ _ _ _ => costs_map (costs_drawn fun _ => costs_map (picked k (looked u _) ..)), le_rfl,
    fun _ _ _ => telling (repicked k (looked u _)) .., fun _ _ _ => costs_map (unlocked C ..)⟩
theorem unlock [NeZero C.tries] (B) : Weighs (fun _ => 1) ((Signer.toUnlock C).run B ()) 1 := by
  have p (k : Holder × Fin C.tries × Masks C.bits) := unlocking C (w := sided (fun _ : Unit => 1) 0)
    (R := Two (fun _ => ZMatrix × Masks C.bits) Inner.Ans) k.1 (fun z => costs_call (Sum.inr z) le_rfl) k.2.1 k.2.2
  have q : Pays (Signer.toUnlock C) (fun _ => 1) 0 Fee.none.call (1 + 0) (6 * 0) :=
    ⟨fun _ => costs_add (costs_call _ le_rfl) fun _ => costs_drawn fun _ => costs_drawn fun _ => pure, hosted C p (·.1.pk),
      fun _ _ => (p _).forges ..⟩
  exact (run q (fun i => unpaid (B i)) ()).mono (by omega)

/-! ## The key-only forger -/
theorem sparing (G) {up : (z : Inner) → Prog Q' R z.Ans} (u : ∀ z, Weighs w (up z) 1) (r) :
    Priced (Signer.sparing C G up r) w 1 ⟨1, 0, 16, 34, 32, 0⟩ := by
  refine ⟨fun _ _ => costs_map (reading u ..), fun _ _ => looked u ..,
    fun x j s => fresh C (fun _ => Rejection.idealBlock) x j s, fun _ _ _ => costs_drawn ?_,
    fun _ _ _ _ => ite pure (costs_drawn fun _ => costs_le (costs_each (n := 1) fun _ => u _)
      (fun _ => costs_add (m := 0) (firstPick (looked u _) _) fun _ => ?_) (by decide)),
    by decide, fun _ _ _ => telling (blind (looked u _) _) .., fun _ _ _ => unlocked C ..⟩
  · rintro (_ | _)
    · exact costs_map (costs_sample _)
    · exact costs_drawn fun _ => costs_drawn fun _ => costs_add (m := 0) (firstPick (looked u _) _) fun _ =>
        costs_elim (costs_map (costs_sample _)) fun _ => costs_drawn fun _ => costs_map (costs_sample _)
  · exact costs_add (n := 0) (m := 0) (costs_elim pure fun _ => costs_map (costs_sample _)) fun _ => pure
theorem pays_toForger : Pays (Signer.toForger C) (fun _ => 1) 0 (Fee.call ⟨1, 0, 16, 34, 32, 0⟩) 0 0 := by
  have u (z) : Weighs (sided (fun _ => 1) 0) (Signer.outer z) 1 := by
    rcases z with (_ | _) | _
    exacts [costs_call _ le_rfl, costs_call _ zero_le_one, costs_call _ zero_le_one]
  refine ⟨fun _ => ?_, fun x s => ?_, fun _ _ => ?_⟩ <;> dsimp only [Signer.toForger]
  · exact costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => pure
  · exact hosted C (fun k : Signer.Given × (Fin 128 → ℝ) => sparing C k.1 u k.2) _ x s
  · exact pure

/-! ## The generator -/
theorem marking {make : Prog Q' R (Streams × Clear)} (h : Weighs w make 1) (k) :
    Priced (Signer.marking C make k) (sided w 0) 0 ⟨0, 8, 0, 0, 0, 0⟩ := by
  have u (z : Mid) : Weighs (sided w 0) (call (Sum.inr z) : Prog _ (Two R Mid.Ans) _) 0 := costs_call _ le_rfl
  have v : Weighs (sided w 0) (make.via fun y => (call (Sum.inl y) : Prog _ (Two R Mid.Ans) _)) 1 :=
    costs_via (fun y => costs_call (Sum.inl y) le_rfl) h
  refine real C _ (fun _ => u _) ?_ fun x _ _ => ite (costs_drawn fun _ => costs_then (rewrite v _ x _)
    (by have := x.extra.2; omega)) pure
  rintro (z | z) s
  exacts [costs_map (u _), costs_map (costs_elim (u _) fun _ => pure)]
/-- Only a request for blocks changes the list of blocks. -/
theorem kept (c : Signer.Code R V β γ ρ δ σ) (pub) (t : Tries β δ) (s) (x) (h : ∀ y, x ≠ .more y) :
    Leaves (fun y => y.2.1.blocks = t.blocks) (c.serve C pub x (t, s)) := by
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x <;> dsimp only [Signer.Code.serve]
  · exact Hop.leaves_map _ fun _ => rfl
  · exact (h _ rfl).elim
  all_goals
    repeat' split
    all_goals first
      | exact rfl
      | exact Hop.leaves_map _ fun _ => rfl
      | exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => rfl
theorem made (make : Prog Q' R (Streams × β)) (ids x T) :
    Leaves (fun r => r.2.1.length = x.extra.val + 1) (Signer.rewrite make ids x T) :=
  Hop.leaves_bind (Hop.leaves_true (sample _)) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => List.length_ofFn
theorem blocks (B) : Law.Calls (fun _ => true) ((Signer.toBlocks C).run B ()) C.blocks := by
  have mark (y : Unit ⊕ Mid) : (onBelow (fun _ => true) y).toNat ≤ sided (fun _ => 1) 0 y := by cases y <;> exact le_rfl
  have p := marking C (R := fun _ : Unit => Streams × Clear) (w := fun _ => 1) (costs_call () le_rfl)
  refine budget (Signer.toBlocks C) (fun s => C.blocks - s.2.1.blocks.length) (fun _ _ _ => Nat.sub_le ..) (fun x ⟨k, t, s⟩ m l => ?_)
    (fun _ _ => ((p _).forges ..).calls mark) B ()
  refine Law.spends_map.2 ?_
  have other (h : ∀ y, x ≠ .more y) (z : Fee.call ⟨0, 8, 0, 0, 0, 0⟩ x = 0) :=
    spends (n := m) (P' := fun y j => C.blocks - y.2.1.blocks.length ≤ j) ((z ▸ (p k).serve C k.pk x (t, s)).calls mark)
      (kept C _ _ t s x h) m.zero_le fun _ _ e u => by rw [e]; exact l.trans u
  rcases x with z | x | _ | _ | _ | _
  pick_goal 2
  · refine Law.spends_map.2 ?_
    dsimp only [Signer.marking, Signer.real]
    split_ifs with u
    · refine spends (k := (x.extra + 1) * 1) (P := fun y => ∃ r, y = some r ∧ r.2.1.length = x.extra.val + 1)
        (Whole.Costs.calls (costs_drawn fun _ => costs_map (rewrite (costs_call (Sum.inl ()) le_rfl) _ x _)) mark) ?_
        (by dsimp only at l; omega) ?_
      · exact Hop.leaves_bind (Hop.leaves_true (sample _)) fun _ _ => Hop.leaves_bind (made _ _ x _) fun r e => ⟨r, rfl, e⟩
      · rintro _ j ⟨r, rfl, e⟩ v
        dsimp only at l ⊢
        rw [List.length_append, e]; omega
    · exact l
  all_goals exact other (fun _ => nofun) rfl
end Graupel.Flat.Count
