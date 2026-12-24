import Nunatak.Engine.Proof.Posterior.Close
import Nunatak.Engine.Proof.Posterior.Track
/-! # The questions of one exchange

The honest signer of a batch with a corrupt signer asks the box for its halves in order, and the view of its name follows. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.Toward Inputs
open Nunatak.Engine.Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {Q : Type} {R : Q → Type} {σ : Type}
attribute [local instance] sidEq

/-- From the book `b` to `b'`, only the view of the name `sd` changed: it keeps what the corrupt signer knows and saw first, and
holds the halves `m` sent, with the kept roundings `g` and halves received that begin `t`. -/
def Moved (b b' : Book F M) (D : Known F M) (h : Dealt) (g : ℕ → Vec 5 (ZMod 8)) (m t : List (Opening .commit)) : Prop :=
  ¬ b'.spoiled ∧ b'.out = b.out ∧ (∀ s, s ≠ D.sid → b'.view s = b.view s) ∧
    ∃ V, b'.view D.sid = some V ∧ V.D = D ∧ V.h = h ∧ V.m = m ∧ (m = [] ∨ (V.gOld = g ∧ V.t <+: t))

variable {A : Mat} (X : Plug F M (Q ⊕ Question F M) (Two R Question.Reply) σ) (I : Inputs F M) (D : Known F M)
/-- The plug-ins ask the box for the halves of the run with inputs `I`, and nothing else in an exchange. -/
structure Asks : Prop where
  half : ∀ m t o, X.half I.rq I.sid I.me I.gOld m t o = askBox (.half D I.gOld m t o)
  total : I.total = D.total
  ora : ∀ y, Quiet (X.ora y)
  level : ∀ rq sd me x, Quiet (X.level rq sd me x)

variable {X I D} (hX : Asks X I D) {b₀ b : Book F M} {h : Dealt} (S : Stored F M) (cs : Coins F) {st : RunState F M}
theorem Moved.more {g m t} (hm : Moved b₀ b D h g m t) (t' : List (Opening .commit)) : Moved b₀ b D h g m (t ++ t') := by
  obtain ⟨a₁, a₂, a₃, V, a₄, a₅, a₆, a₇, a₈⟩ := hm
  exact ⟨a₁, a₂, a₃, V, a₄, a₅, a₆, a₇, a₈.imp id fun e => ⟨e.1, e.2.trans (List.prefix_append _ _)⟩⟩
theorem Moved.half {g m t} (hm : Moved b₀ b D h g m t) (h₁ : m.length < D.total) (h₂ : m.length ≤ t.length) (y) :
    Moved b₀ (b.note A (.half D g m t m.length) y) D h g (m ++ [y]) t := by
  obtain ⟨a₁, a₂, a₃, V, a₄, a₅, a₆, a₇, a₈⟩ := hm
  refine ⟨?_, a₂, fun s hs => (note_view_ne _ (.half D g m t m.length) y hs).trans (a₃ s hs),
    { V with gOld := g, m := m ++ [y], t := t }, ?_, a₅, a₆, rfl, .inr ⟨rfl, List.prefix_refl _⟩⟩
  · rw [note_spoiled]
    exact fun e => e.elim a₁ fun e => e ⟨V, a₄, a₅, a₇, rfl, h₁, h₂, a₈⟩
  · simp only [Book.note]
    rw [update_self, a₄]; rfl
include hX
theorem quiet_run {α : Type} (p : Ask F M α) : Quiet (X.run p) := quiet_via hX.ora p
theorem nextHalves_track (hm : Moved b₀ b D h I.gOld (halvesOf st true) (halvesOf st false)) :
    Track A (fun hs b' => Moved b₀ b' D h I.gOld (halvesOf st true ++ hs) (halvesOf st false)) (X.nextHalves I st) b := by
  unfold Plug.nextHalves
  rw [nextOpenings_eq]
  have key : ∀ (k : ℕ) (acc : List (Opening .commit)) (b : Book F M),
      (halvesOf st true).length + acc.length + k ≤ min I.total ((halvesOf st false).length + 1) ∨ k = 0 →
      Moved b₀ b D h I.gOld (halvesOf st true ++ acc) (halvesOf st false) →
      Track A (fun hs b' => Moved b₀ b' D h I.gOld (halvesOf st true ++ hs) (halvesOf st false))
        ((List.range' ((halvesOf st true).length + acc.length) k).foldlM (fun acc o => do
          let x ← X.half I.rq I.sid I.me I.gOld (halvesOf st true ++ acc) (halvesOf st false) o
          pure (acc ++ [x])) acc) b := by
    intro k
    induction k with
    | zero => exact fun acc b _ hm => hm
    | succ k ih =>
      intro acc b hk hm
      have hk' := hk.resolve_right (Nat.succ_ne_zero k)
      rw [List.range'_succ, List.foldlM_cons, bind_assoc, hX.half, ← List.length_append]
      refine track_bind (track_askBox (x := .half D I.gOld _ _ _) (P := fun (y : Opening .commit) b' => Moved b₀ b' D h I.gOld (halvesOf st true ++ acc ++ [y]) (halvesOf st false))
        fun y => hm.half (by rw [← hX.total, List.length_append]; omega) (by rw [List.length_append]; omega) y) fun y b' hy => ?_
      rw [pure_bind]
      have := ih (acc ++ [y]) b' (.inl (by rw [List.length_append, List.length_singleton]; omega)) (List.append_assoc .. ▸ hy)
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← List.length_append] at this
      exact this
  exact key _ [] b (by simp only [List.length_nil]; omega) (by rw [List.append_nil]; exact hm)
theorem nextBody_track (hm : Moved b₀ b D h I.gOld (halvesOf st true) (halvesOf st false)) :
    Track A (fun out b' => Moved b₀ b' D h I.gOld (halvesOf st true ++ out.halves) (halvesOf st false) ∧
      (out.fin.isSome → sendsEnd st)) (X.nextBody I S cs st) b := by
  unfold Plug.nextBody
  refine track_bind (nextHalves_track hX hm) fun hs b' hb => ?_
  refine track_bind_all ?_ fun lv => ?_
  · unfold Plug.nextLevel
    split
    · exact quiet_bind (quiet_run hX _) fun _ => quiet_map _ (hX.level ..)
    · exact quiet_pure _
  · unfold Plug.withEnd
    split
    · next e => exact track_bind_all (hX.ora _) fun _ => track_pure ⟨hb, fun _ => e⟩
    · exact track_pure ⟨hb, fun e => by simp at e⟩

omit hX in
theorem ended_send {out : Body F} (he : st.mine.filterMap (·.fin) ≠ [] → 0 < levelsOut st) (h₁ : out.level.isSome ↔ sendsLevel st)
    (h₂ : out.fin.isSome → sendsEnd st) : (st.mine ++ [out]).filterMap (·.fin) ≠ [] →
      0 < levelsOut ({ st with mine := st.mine ++ [out] } : RunState F M) := by
  intro e
  have hl : levelsOut ({ st with mine := st.mine ++ [out] } : RunState F M) = levelsOut st + out.level.toList.length := by
    rw [levelsOut, levels_mine, List.length_append]; rfl
  rw [hl]
  by_cases e' : st.mine.filterMap (·.fin) = []
  · have : out.fin.isSome := by
      rcases hf : out.fin with _ | x
      · simp [List.filterMap_append, e', hf] at e
      · rfl
    have h3 := (h₂ this).2.2.2
    split at h3
    · next hs =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h₁.2 hs)
      simp [hx]
    · omega
  · have := he e'; omega
/-- The counts of an exchange, with the end sent only after a level. -/
def Ordered (n : ℕ) (st : RunState F M) : Prop := Counts n st ∧ (st.mine.filterMap (·.fin) ≠ [] → 0 < levelsOut st)
theorem send_track (hm : Moved b₀ b D h I.gOld (halvesOf st true) (halvesOf st false)) (ho : Ordered I.total st) :
    Track A (fun out b' => Moved b₀ b' D h I.gOld (halvesOf st true ++ out.halves) (halvesOf st false) ∧
      Ordered I.total { st with mine := st.mine ++ [out] }) (X.nextBody I S cs st) b :=
  track_mono (track_and_leaves (nextBody_track hX S cs hm) (nextBody_leaves X I S cs st)) fun _ _ e =>
    ⟨e.1.1, ho.1.send e.2.1 e.2.2, ended_send ho.2 e.2.2 e.1.2⟩
theorem take_track (hm : Moved b₀ b D h I.gOld (halvesOf st true) (halvesOf st false)) (ho : Ordered I.total st) (body : Body F) :
    Track A (fun q b' => Moved b₀ b' D h I.gOld (halvesOf q.2 true) (halvesOf q.2 false) ∧ Ordered I.total q.2)
      (X.take I S cs st body) b := by
  have fail {st : RunState F M} (ho : Ordered I.total st) : Ordered I.total { st with failed := true } :=
    ⟨⟨ho.1.le, ho.1.step, ho.1.theirs, ho.1.full, ho.1.levels, ho.1.sent⟩, ho.2⟩
  unfold Plug.take
  refine track_bind_quiet (quiet_run hX _) (leaves_via (acceptsWith_leaves I _ st S.gs S.first body) _) fun ok hok => ?_
  split
  · next e =>
    obtain ⟨h₁, h₂⟩ := hok e
    have ho' : Ordered I.total { st with theirs := st.theirs ++ [body] } := ⟨ho.1.take h₁ h₂, ho.2⟩
    have hm' : Moved b₀ b D h I.gOld (halvesOf { st with theirs := st.theirs ++ [body] } true)
        (halvesOf { st with theirs := st.theirs ++ [body] } false) := by
      rw [halves_theirs_mine, halves_theirs_theirs]; exact hm.more _
    dsimp only
    split
    · exact track_pure ⟨hm', ho'⟩
    · refine track_bind (send_track hX S cs hm' ho') fun out b' hb => ?_
      split
      · next e => exact track_pure ⟨by have := hb.1; rw [e.1, List.append_nil] at this; exact this, fail ho'⟩
      · exact track_pure ⟨by rw [halves_mine_mine (st := { st with theirs := st.theirs ++ [body] })]; exact hb.1, hb.2⟩
  · exact track_pure ⟨hm, fail ho⟩
end Nunatak.Engine.Posterior
