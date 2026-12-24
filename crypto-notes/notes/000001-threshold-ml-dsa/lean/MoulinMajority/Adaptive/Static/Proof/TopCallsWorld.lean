-- Counterpart under static corruption: `MoulinMajority.Proof.TopCallsWorld`.
import Common.Hops.Proof.Eval
import Common.Hops.Proof.PassOwn
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Common.Hop.Pass (spends_up)
variable {G : Setup} {Q σ α β : Type} {R : Q → Type}

def World.Oks (w : World G) : Prop := ∀ a ∈ w.runs, a.transcript.task.Ok
theorem oks_set {w : World G} (h : w.Oks) (i : ℕ) (y : PrepRun G) (hy : y.transcript.task.Ok) : ∀ a ∈ w.runs.set i y, a.transcript.task.Ok :=
  fun a ha => (List.mem_or_eq_of_mem_set ha).elim (h a) fun e => e ▸ hy

section
variable {c : Q → Bool}
theorem spends_run_bind {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s : σ} {n : ℕ}
    {P : β × σ → ℕ → Prop} (h : Law.Spends c (x.run s) n fun y m => Law.Spends c ((f y.1).run y.2) m P) :
    Law.Spends c ((x >>= f).run s) n P := Law.spends_bind.2 h
theorem spends_run_pure_bind {a : α} {f : α → StateT σ (Prog Q R) β} {s : σ} {n : ℕ} {P : β × σ → ℕ → Prop}
    (h : Law.Spends c ((f a).run s) n P) : Law.Spends c ((pure a >>= f).run s) n P := h
theorem spends_run_map {x : StateT σ (Prog Q R) α} {f : α → β} {s : σ} {n : ℕ} {P : β × σ → ℕ → Prop}
    (h : Law.Spends c (x.run s) n fun y m => P (f y.1, y.2) m) : Law.Spends c ((f <$> x).run s) n P := Law.spends_bind.2 h
theorem spends_free {x : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β} {s : σ} {n : ℕ}
    {P : β × σ → Prop} {Q' : α × σ → Prop} (h0 : Law.Spends c (x.run s) 0 fun y _ => Q' y)
    (h : ∀ y, Q' y → Law.Spends c ((f y.1).run y.2) n fun z _ => P z) : Law.Spends c ((x >>= f).run s) n fun z _ => P z :=
  spends_run_bind (spends_up h0 (Nat.zero_le _) fun y m m' hy e => spends_up (h y hy) (by omega) fun _ _ _ h _ => h)
end

section
variable {c : Q → Bool} {μ : Mode G (StateT σ (Prog Q R))} {I : σ → Prop} {F N : ℕ}
structure Mode.Counts (μ : Mode G (StateT σ (Prog Q R))) (c : Q → Bool) (I : σ → Prop) (F N : ℕ) : Prop where
  table : ∀ w s, I s → Law.Spends c ((μ.table w).run s) 0 fun y _ => I y.2
  dith : ∀ w a s, I s → Law.Spends c ((μ.dither w a).run s) 0 fun y _ => I y.2
  takes : ∀ t j s, I s → Law.Spends c ((μ.takes t j).run s) 0 fun y _ => I y.2
  first : ∀ w a κ s, a.transcript.task.Ok → I s → Law.Spends c ((μ.firstCommit w a κ).run s) F fun y _ => I y.2
  enter : ∀ e s, I s → Law.Spends c ((μ.enter e).run s) 0 fun y _ => I y.2
  after : ∀ x s, I s → Law.Spends c ((μ.online x).run s) N fun y _ => I y.2
variable (hμ : μ.Counts c I F N)
include hμ
theorem spends_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : σ) (ha : a.transcript.task.Ok) (hs : I s) :
    Law.Spends c ((World.commit w μ a κ).run s) F fun y _ => y.1.2.runs = w.runs ∧ I y.2 := by
  unfold World.commit
  cases hr : a.transcript.sid with
  | none => exact ⟨rfl, hs⟩
  | some J =>
    dsimp only [Option.elim]
    split
    · refine spends_run_pure_bind ?_
      exact spends_run_map (spends_up (hμ.enter _ s hs) (Nat.zero_le _) fun b m m' hb _ => ⟨rfl, hb⟩)
    · refine spends_run_bind (spends_run_map (Law.Spends.imp (hμ.first w a κ s ha hs) fun y m h => ?_))
      exact spends_run_map (spends_up (hμ.enter _ _ h) (Nat.zero_le _) fun b m m' hb _ => ⟨rfl, hb⟩)
theorem spends_wsettle (w : World G) (i : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : σ) (hw : w.Oks)
    (ha : a.transcript.task.Ok) (hs : I s) : Law.Spends c ((World.settle w μ i a p).run s) F fun y _ => y.1.2.Oks ∧ I y.2 := by
  cases p with
  | send m k => exact ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, hs⟩
  | done κ =>
    exact (spends_pass hμ { w with runs := w.runs.set i { a with result := κ } } { a with result := κ } κ s ha hs).imp
      fun y _ h => ⟨fun b hb => by
      rw [h.1] at hb
      exact (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, h.2⟩
  | fail => exact ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, hs⟩
  | ask x k => exact x.elim
theorem spends_answerW (ρ : Task G → Plan) (x : Move G) (w : World G) (s : σ) (hw : w.Oks) (hs : I s) (hFN : F ≤ N) :
    Law.Spends c ((answer ρ μ x w).run s) N fun y _ => y.1.2.Oks ∧ I y.2 := by
  cases x with
  | online x => exact spends_run_map ((hμ.after x s hs).imp fun y _ h => ⟨hw, h⟩)
  | look => exact ⟨hw, hs⟩
  | abort i =>
    simp only [answer]
    cases hr : w.runs[i]? with
    | none => exact ⟨hw, hs⟩
    | some a =>
      have ha : a.transcript.task.Ok := hw a (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      exact ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; exact ha, hs⟩
  | start j t =>
    simp only [answer]
    refine spends_free (hμ.takes t j s hs) fun y h => ?_
    split
    · rename_i hc
      refine spends_up (spends_wsettle hμ _ _ _ _ _ (fun b hb => ?_) hc.1 h) hFN fun _ _ _ h _ => h
      rcases List.mem_append.1 hb with hb | hb
      · exact hw b hb
      · rw [List.mem_singleton.1 hb]; exact hc.1
    · exact ⟨hw, h⟩
  | reply i r p =>
    simp only [answer]
    cases hr : w.runs[i]? with
    | none => exact ⟨hw, hs⟩
    | some a =>
      dsimp only
      have ha : a.transcript.task.Ok := hw a (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      have hset (y : PrepRun G) (hy : y.transcript.task = a.transcript.task) : ∀ b ∈ w.runs.set i y, b.transcript.task.Ok := fun b hb =>
        (List.mem_or_eq_of_mem_set hb).elim (hw b) fun e => by subst e; rw [hy]; exact ha
      split
      all_goals first | exact ⟨hw, hs⟩ | skip
      split
      all_goals first | exact ⟨hset _ rfl, hs⟩ | skip
      rename_i k _
      have fin (W : World G) (hW : W.runs = w.runs) (b' : PrepRun G) (hb : b'.transcript.task = a.transcript.task) (s' : σ) (hs' : I s') :
          Law.Spends c ((W.settle μ i b' k).run s') N fun y _ => y.1.2.Oks ∧ I y.2 :=
        spends_up (spends_wsettle hμ W i b' k s' (fun b hb' => hw b (hW ▸ hb')) (hb ▸ ha) hs') hFN fun _ _ _ h _ => h
      split
      · split
        · refine spends_run_pure_bind ?_
          split
          · exact spends_free (hμ.dith _ _ _ hs) fun z hz => fin _ (by rfl) _ (by rfl) _ hz
          · exact spends_run_pure_bind (fin _ (by rfl) _ (by rfl) _ hs)
        · refine spends_free (Q' := fun y => y.1.runs = w.runs ∧ I y.2)
            (spends_run_map ((hμ.table _ s hs).imp fun _ _ h => ⟨rfl, h⟩)) fun y hy => ?_
          split
          · exact spends_free (hμ.dith _ _ _ hy.2) fun z hz => fin _ hy.1 _ (by rfl) _ hz
          · exact spends_run_pure_bind (fin _ hy.1 _ (by rfl) _ hy.2)
      · refine spends_run_pure_bind ?_
        split
        · exact spends_free (hμ.dith _ _ _ hs) fun z hz => fin _ (by rfl) _ (by rfl) _ hz
        · exact spends_run_pure_bind (fin _ (by rfl) _ (by rfl) _ hs)
end
end MoulinMajority.Adaptive
