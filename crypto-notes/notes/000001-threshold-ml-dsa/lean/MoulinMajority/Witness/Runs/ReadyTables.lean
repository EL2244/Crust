import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

def TablesOk (w : World G) : Prop := ∀ I ∈ w.tables.map (·.1), ∃ a ∈ w.runs, a.transcript.sid = some I

def KeepsT {α : Type} (p : Laws (later G g) (α × World G)) : Prop := ∀ s, ∀ y ∈ (p.run s).support, TablesOk y.1.2

theorem keepsT_pure {α : Type} (x : α) {w : World G} (h : TablesOk w) : KeepsT (g := g) (pure (x, w)) := by
  intro s y hy
  rw [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hy; subst hy; exact h

theorem keepsT_bind {α β : Type} {p : Laws (later G g) α} {f : α → Laws (later G g) (β × World G)} (hf : ∀ a, KeepsT (f a)) :
    KeepsT (p >>= f) := by
  intro s y hy
  rw [StateT.run_bind, pmf_bind_eq, PMF.mem_support_bind_iff] at hy
  obtain ⟨v, -, hy⟩ := hy
  exact hf v.1 v.2 y hy

theorem keepsT_map {α β : Type} (f : α → β) {p : Laws (later G g) α} {w : World G} (h : TablesOk w) :
    KeepsT ((fun x => (f x, w)) <$> p) := by
  intro s y hy
  rw [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hy
  obtain ⟨v, -, rfl⟩ := hy; exact h

theorem tables_set {w : World G} {c : ℕ} {b b' : PrepRun G} (hc : c < w.runs.length) (h : TablesOk { w with runs := w.runs.set c b })
    (hd : b'.transcript.sid = b.transcript.sid) : TablesOk { w with runs := w.runs.set c b' } := by
  intro I hI
  obtain ⟨a, ha, hr⟩ := h I hI
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
  by_cases hic : i = c
  · subst hic
    simp only [List.getElem_set_self] at hai; subst hai
    exact ⟨b', List.mem_of_getElem? (List.getElem?_set_self hc), by rw [hd, hr]⟩
  · refine ⟨a, ?_, hr⟩
    have : (w.runs.set c b')[i]? = some a := by
      rw [List.getElem?_set_ne (Ne.symm hic)]
      rw [← hai, ← List.getElem?_eq_getElem]; simp [List.getElem?_set_ne (Ne.symm hic)]
    exact List.mem_of_getElem? this

theorem tablesOk_set_self {w : World G} {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (h : TablesOk w) :
    TablesOk { w with runs := w.runs.set c a } := by
  have : w.runs.set c a = w.runs := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hc
    rw [← he, List.set_getElem_self]
  intro I hI; obtain ⟨x, hx, hr⟩ := h I hI; exact ⟨x, by simp only [this]; exact hx, hr⟩

theorem keepsT_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) (h : TablesOk w) :
    KeepsT (g := g) (w.commit (at' Task.plan g) a κ) := by
  unfold World.commit
  rcases hr : a.transcript.sid with _ | I
  · exact keepsT_pure _ h
  · simp only [Option.elim]
    split
    · simp only [pure_bind]; exact keepsT_map _ h
    · simp only [bind_map_left]; exact keepsT_bind fun v => keepsT_map _ h

theorem keepsT_settle (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (hc : c < w.runs.length)
    (h : TablesOk { w with runs := w.runs.set c a }) : KeepsT (g := g) (w.settle (at' Task.plan g) c a p) := by
  cases p with
  | send m k => exact keepsT_pure _ (tables_set hc h rfl)
  | done κ => exact keepsT_pass _ _ _ (tables_set hc h rfl)
  | fail => exact keepsT_pure _ h
  | ask x k => exact keepsT_pure _ h

theorem rid_cons {d : Transcript G} {r : Broadcast G} {I : SessionId G} (h : d.sid = some I) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = some I := by
  obtain ⟨t, past⟩ := d
  cases past with
  | nil => simp [Transcript.sid] at h
  | cons x l => simpa [Transcript.sid, List.getLast?_cons_cons] using h

theorem keepsT_answer (x : Move G) (w : World G) (h : TablesOk w) : KeepsT (g := g) (answer Task.plan (at' Task.plan g) x w) := by
  cases x with
  | start j t =>
    simp only [answer]
    refine keepsT_bind fun b => ?_
    split
    · apply keepsT_settle _ _ _ _ (by simp)
      intro I hI; obtain ⟨y, hy, hr⟩ := h I hI
      refine ⟨y, ?_, hr⟩
      simp only [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]
      exact List.mem_append_left _ hy
    · exact keepsT_pure _ h
  | reply c r p =>
    simp only [answer]
    rcases hc : w.runs[c]? with _ | a
    · exact keepsT_pure _ h
    dsimp only
    have hlt : c < w.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
    have hbase := tablesOk_set_self hc h
    rcases ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact keepsT_pure _ h
    dsimp only
    have key : ∀ w₁ : World G, w₁.runs = w.runs → (∀ I ∈ w₁.tables.map (·.1), I ∈ w.tables.map (·.1) ∨
        (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) → ∀ b : PrepRun G, b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ →
        TablesOk { w₁ with runs := w₁.runs.set c b } := by
      intro w₁ hr₁ ht₁ b hb I hI
      have hbm : b ∈ w₁.runs.set c b := List.mem_of_getElem? (List.getElem?_set_self (by rw [hr₁]; exact hlt))
      rcases ht₁ I hI with hI | hI
      · obtain ⟨x, hx, hxr⟩ := h I hI
        obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
        by_cases hic : i = c
        · subst hic
          have : x = a := by rw [List.getElem?_eq_getElem hi, hxi] at hc; exact Option.some.inj hc
          subst this
          exact ⟨b, hbm, by rw [hb]; exact rid_cons hxr⟩
        · refine ⟨x, List.mem_of_getElem? (i := i) ?_, hxr⟩
          rw [List.getElem?_set_ne (Ne.symm hic), hr₁, List.getElem?_eq_getElem hi, hxi]
      · exact ⟨b, hbm, by rw [hb]; exact hI⟩
    split
    · rename_i k _
      rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · try simp only [pure_bind]
        split
        · exact keepsT_bind fun v => keepsT_settle _ _ _ _ hlt (key w rfl (fun I hI => .inl hI) _ rfl)
        · exact keepsT_settle _ _ _ _ hlt (key w rfl (fun I hI => .inl hI) _ rfl)
      · dsimp only
        split
        · try simp only [pure_bind]
          split
          · exact keepsT_bind fun v => keepsT_settle _ _ _ _ hlt (key w rfl (fun I hI => .inl hI) _ rfl)
          · exact keepsT_settle _ _ _ _ hlt (key w rfl (fun I hI => .inl hI) _ rfl)
        · simp only [bind_map_left]
          refine keepsT_bind fun T => ?_
          have hJ : ∀ J ∈ ((I, T) :: w.tables).map (·.1), J ∈ w.tables.map (·.1) ∨
              (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some J := by
            intro J hJ
            simp only [List.map_cons, List.mem_cons] at hJ
            rcases hJ with rfl | hJ
            · exact .inr hd
            · exact .inl hJ
          split
          · exact keepsT_bind fun v => keepsT_settle _ _ _ _ hlt (key { w with tables := (I, T) :: w.tables } rfl hJ _ rfl)
          · try simp only [pure_bind]
            exact keepsT_settle _ _ _ _ hlt (key { w with tables := (I, T) :: w.tables } rfl hJ _ rfl)
    · exact keepsT_pure _ (tables_set hlt hbase rfl)
  | abort c =>
    simp only [answer]
    split
    · rename_i a hc
      have hlt : c < w.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
      exact keepsT_pure _ (tables_set hlt (tablesOk_set_self hc h) rfl)
    · exact keepsT_pure _ h
  | look => exact keepsT_pure _ h
  | online a => exact keepsT_map _ h

theorem tables_step {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (hx : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) (h : TablesOk z.1) : TablesOk y.1 := by
  obtain ⟨v, hv, hvy⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have := keepsT_answer x z.1 h z.2 v hv
  have e : y.1 = v.1.2 := (congrArg (·.2.1) hvy).symm
  rw [e]; exact this

theorem tables_path {xs : List (Move G)} {z z' : Play G} (hp : Path Task.plan g z xs z') (h : TablesOk z.1) : TablesOk z'.1 := by
  induction hp with
  | nil => exact h
  | cons x z r y xs z' hx _ ih => exact ih (tables_step hx h)
end MoulinMajority.Witness
