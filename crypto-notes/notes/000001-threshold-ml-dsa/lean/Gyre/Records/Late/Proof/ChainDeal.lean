import Gyre.Records.Late.Proof.ChainWit
import Gyre.Records.Late.Proof.Mirror
/-! # The points of honest dealers stay those of their coins -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
variable {p : Setup} {κ : Kinds p} {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem any_leaf {P : α → Prop} (h : ∀ a, P a) (c : Prog Q R α) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem after_any {P : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) :=
  leaves_seq (any_leaf (P := fun _ => True) (fun _ => trivial) c) fun a _ => h a
theorem leaves_served {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun y => P y.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw _ _ ih => exact fun b => ih b (hc b) s
  | ask x k ih => rw [Prog.ask_eq, serve_seq, serve_call]; exact after_any _ fun r => ih r.1 (hc _) _
theorem leaves_through {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (c.via h) := by
  induction c with
  | ret a => exact hc
  | draw _ _ ih => rw [Prog.draw_eq, via_bind, via_sample]; exact fun b => ih b (hc b)
  | ask x k ih => rw [Prog.ask_eq, via_bind, via_call]; exact after_any _ fun r => ih r (hc _)
theorem leaves_all {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [each_succ]
    exact leaves_seq (h 0) fun a ha => leaves_seq (ih fun i => h i.succ) fun v hv i => Fin.cases ha hv i
theorem leaves_if {a : Prop} [Decidable a] {P : α → Prop} {c c' : Prog Q R α} (h : a → Leaves P c) (h' : Leaves P c') :
    Leaves P (if a then c else c') := by split; exacts [h ‹_›, h']
variable {ω : Draws κ} {s : State κ}
/-- The condition of `Dealt` for one process. -/
def Fed (ω : Draws κ) (s : State κ) (x : Proc κ) : Prop := ∀ b ∈ x.batch, ∀ V ∈ x.seen, ∀ i ∈ V.D, i ∉ p.C →
  ∃ (n : ℕ) (y : Proc κ), s.procs[n]? = some y ∧ y.party = i ∧ y.batch.map (·.1) = some b.1 ∧
    x.points i = fun t => x.job.com.at (trim (rows x.job b.2) (dealt ω.1 x.job.com n) t) x.party
theorem dealt_put (h : Dealt ω s) {n x y} (hx : s.procs[n]? = some x) {t : State κ} (ht : t.procs = s.procs.set n y) (e₁ : y.party = x.party)
    (e₂ : x.batch.isSome → y.batch = x.batch) (hy : Fed ω s y) : Dealt ω t := by
  intro z hz b hb V hV i hi hC
  rw [ht] at hz ⊢
  obtain ⟨m, u, a₁, a₂, a₃, a₄⟩ : ∃ (m : ℕ) (u : Proc κ), s.procs[m]? = some u ∧ u.party = i ∧ u.batch.map (·.1) = some b.1 ∧
      z.points i = fun t => z.job.com.at (trim (rows z.job b.2) (dealt ω.1 z.job.com m) t) z.party := by
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    exacts [h z hz b hb V hV i hi hC, hy b hb V hV i hi hC]
  by_cases e : n = m
  · subst e
    cases hx.symm.trans a₁
    refine ⟨n, y, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, e₁.trans a₂, ?_, a₄⟩
    rw [e₂ (by cases hb' : x.batch <;> simp_all), a₃]
  · exact ⟨m, u, by rw [List.getElem?_set_ne e, a₁], a₂, a₃, a₄⟩
theorem dealt_same (h : Dealt ω s) {n x y} (hx : s.procs[n]? = some x) {t : State κ} (ht : t.procs = s.procs.set n y) (e₁ : y.party = x.party) (e₂ : y.batch = x.batch) (e₃ : y.job = x.job)
    (e₄ : y.points = x.points) (e₅ : y.seen.map (·.D) = x.seen.map (·.D)) : Dealt ω t := by
  refine dealt_put h hx ht e₁ (fun _ => e₂) fun b hb V hV i hi hC => ?_
  rw [Option.mem_def.1 hV] at e₅
  obtain ⟨W, hW, e⟩ := Option.map_eq_some_iff.1 e₅.symm
  rw [e₁, e₃, e₄]
  exact h x (List.mem_of_getElem? hx) b (e₂ ▸ hb) W hW i (e ▸ hi) hC
variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (hook : Hook κ Q R σ)
theorem step_dealt (h : Dealt ω s) {n x sid M} (hx : s.procs[n]? = some x) (hb : x.batch = some (sid, M)) (mv z) :
    Leaves (fun y => Dealt ω y.2.1) (step F Γ H E hook ω.1 n x sid M mv s z) := by
  unfold step
  dsimp only
  generalize place Γ H E s x = c
  split
  · show Dealt ω (if _ then _ else _)
    split
    exacts [h, dealt_same h hx rfl rfl rfl rfl rfl rfl]
  · show Dealt ω (Prod.fst (Prod.snd (if _ then _ else _)))
    split <;> exact h
  · rename_i D g w pads
    split
    · exact h
    refine leaves_seq (leaves_all (P := fun i v => i ∉ p.C → ∀ u ∈ v, ∃ (n : ℕ) (y : Proc κ), s.procs[n]? = some y ∧ y.party = i ∧
      y.batch.map (·.1) = some sid ∧ u = fun t => x.job.com.at (trim (rows x.job M) (dealt ω.1 x.job.com n) t) x.party) fun i => ?_) fun v hv => ?_
    · generalize Option.filter _ _ = o
      cases o with
      | none => exact fun _ _ h => by cases h
      | some k =>
        show Leaves _ (points ..)
        unfold points
        dsimp only
        split
        · exact any_leaf (fun _ h => (h ‹_›).elim) _
        · intro _ u hu
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hu
          have hy := (Option.filter_eq_some_iff.1 hy).1
          exact ⟨y.2, y.1, List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hy), (member_mem hy).2.1, (member_mem hy).2.2, rfl⟩
    · refine leaves_if (fun a => after_any _ fun V => dealt_put h hx rfl rfl (fun _ => rfl) fun b hb' W hW i hi hC => ?_)
        (dealt_same h hx rfl rfl rfl rfl rfl rfl)
      cases hb.symm.trans hb'
      cases hW
      have := a.2.2 i
      rw [if_pos hi] at this
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this.2
      simpa only [hu, Option.getD_some] using hv i hC u hu
  · split
    · have nx {y : Proc κ} {t : State κ} (ht : t.procs = s.procs.set n y) (e₁ : y.party = x.party) (e₂ : y.batch = x.batch) (e₃ : y.job = x.job)
          (e₄ : y.points = x.points) (e₅ : y.seen.map (·.D) = some (Seen.D ‹Seen κ›)) : Dealt ω t :=
        dealt_same h hx ht e₁ e₂ e₃ e₄ (by rw [e₅, ‹x.seen = some _›]; rfl)
      split
      · exact leaves_if (fun _ => after_any _ fun _ => h) h
      · refine leaves_if (fun _ => ?_) h
        rw [Functor.map_map]; exact after_any _ fun _ => nx rfl rfl rfl rfl rfl rfl
      · refine after_any _ fun _ => ?_
        rw [Functor.map_map]; exact after_any _ fun _ => nx rfl rfl rfl rfl rfl rfl
      · exact dealt_same h hx rfl rfl rfl rfl rfl rfl
      · refine leaves_if (fun _ => ?_) h
        rw [Functor.map_map]; exact after_any _ fun _ => nx rfl rfl rfl rfl rfl rfl
      · rw [Functor.map_map]; exact after_any _ fun _ => nx rfl rfl rfl rfl rfl rfl
      · refine after_any _ fun _ => after_any _ fun _ => ?_
        show Dealt ω (if _ then if _ then _ else _ else _)
        split
        · split <;> exact dealt_same h hx rfl rfl rfl rfl rfl rfl
        · exact dealt_same h hx rfl rfl rfl rfl rfl rfl
      · split
        · refine after_any _ fun _ => ?_
          rw [bind_map_left]
          refine after_any _ fun _ => ?_
          show Dealt ω (if _ then _ else _)
          split <;> exact nx rfl rfl rfl rfl rfl rfl
        refine after_any _ fun _ => after_any _ fun _ => ?_
        rw [if_pos rfl, bind_map_left]
        refine after_any _ fun _ => ?_
        show Dealt ω (if _ then if _ then _ else _ else _)
        split
        · split <;> exact nx rfl rfl rfl rfl rfl rfl
        · exact nx rfl rfl rfl rfl rfl rfl
      · refine after_any _ fun _ => ?_
        split
        · exact h
        rw [bind_map_left]
        refine after_any _ fun _ => ?_
        split
        · exact after_any _ fun _ => nx rfl rfl rfl rfl rfl rfl
        · exact nx rfl rfl rfl rfl rfl rfl
      · exact h
    · exact h
theorem drive_dealt (I : Inv ω.2 s) (h : Dealt ω s) (mv z) : Leaves (fun y => Dealt ω y.2.1) (drive F Γ H E hook ω mv s z) := by
  unfold drive
  split
  · show Dealt ω (if _ then _ else _)
    refine iteInduction (motive := Dealt ω) (fun _ => ?_) fun _ => ?_
    · intro x hx b hb V hV i hi hC
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨n, y, a, b⟩ := h x hx b hb V hV i hi hC
        exact ⟨n, y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], b⟩
      · rw [List.mem_singleton.1 hx] at hb; cases hb
    · exact h
  · split
    · split
      · unfold settle
        rw [Functor.map_map]; exact after_any _ fun _ => h
      · exact h
    · exact h
  · rename_i x hx
    refine leaves_if (fun a => after_any _ fun _ => after_any _ fun _ => after_any _ fun _ =>
      dealt_put h hx rfl rfl (fun b => by rw [a.1] at b; cases b) fun b _ V hV => ?_) h
    rw [show _ = none from ((I.honest _ x hx).2.2.2.2 a.1).2.1] at hV; cases hV
  · cases hb : Face.batch (Proc.toFace ‹Proc κ›) with
    | none => exact h
    | some b => exact step_dealt F Γ H E hook h ‹_› hb _ _
  · exact h
theorem host_dealt (T) (x) {s : State κ × σ} (I : Inv ω.2 s.1) (h : Dealt ω s.1) :
    Leaves (fun y => Dealt ω y.2.1) (hostL F Γ H E T hook ω x s) := by
  refine leaves_through ?_ _
  unfold answer
  split
  · exact leaves_if (fun _ => fun _ => h) h
  · exact fun _ => h
  · exact leaves_seq (leaves_served (drive_dealt F Γ H E hook I h _ _) _ _) fun _ h => h
end Gyre.Records.Late.Chain
