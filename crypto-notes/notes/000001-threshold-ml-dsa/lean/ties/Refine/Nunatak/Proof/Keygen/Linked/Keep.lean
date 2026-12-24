import Refine.Nunatak.Proof.Keygen.Linked.Defs
import Refine.Nunatak.Proof.Keygen.Top
/-! # Steps that keep the relation, and what the first two steps of the model's party hear -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (Tables Phase hashesAt seedAt inputOf)

section Keep
variable {B : Hashes} {C : Outside B} {T : Tables B} {c i : Party} {t : Table B} {n : Memo} {u : Game.Table B}
theorem Rel.dead (R : Rel C T c t n u) (i : Party) {ph : Phase} (dead : ∀ x, ph ≠ .live x) (s : ℕ) :
    Rel C T c { t with phase := update t.phase i ph } { n with stage := update n.stage i s } { u with phase := update u.phase i ph } := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := R.same
  refine ⟨⟨a₁, a₂, a₃, by simp only [a₄], a₅⟩, R.zero, R.one, fun j z x e => ?_⟩
  by_cases ji : j = i
  · subst ji; exact absurd ((update_self ..).symm.trans e) (dead x)
  · simp only [update_of_ne ji] at e ⊢; exact R.live j z x e
theorem Rel.stop (R : Rel C T c t n u) (i : Party) :
    Rel C T c { t with phase := update t.phase i .stopped } n { u with phase := update u.phase i .stopped } := by
  have := R.dead i (ph := .stopped) nofun (n.stage i)
  rwa [update_eq_self] at this
theorem Rel.moved (R : Rel C T c t n u) {s : ℕ} {x st} {a y : Bytes} {b hello digest}
    (H : Holds (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) x st) (me : st.me = i) (ro : st.roles = t.roles)
    (stage : st.stage = s + 1)
    (h₀ : s = 0 → a = y ∧ hello = update n.hello i y ∧ (∀ j ≠ i, y.length = messageLength t.roles 0 i j) ∧
      helloBytes (hashesAt C.toOutside T t.toTable i) ((st.heard₀ i).getD default) = y) (k₀ : s ≠ 0 → hello = n.hello)
    (h₁ : s = 1 → ∃ d ∈ b, digest = update n.digest i (some (bytes d.val)) ∧ a = headOf i (bytes d.val) ++ y ∧ y.length = i.val * 1568)
    (k₁ : s ≠ 1 → digest = n.digest) :
    Rel C T c { t with
        phase := update t.phase i (.live x), sent := update t.sent s (update (t.sent s) i (some a)), bound := update t.bound i b }
      { n with stage := update n.stage i (s + 1), hello := hello, digest := digest }
      { u with phase := update u.phase i (.live x), sent := update u.sent s (update (u.sent s) i (some y)) } := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := R.same
  refine ⟨⟨a₁, a₂, a₃, by simp only [a₄], a₅⟩, ?_, fun j z => ?_, fun j z x' e => ?_⟩
  · by_cases s₀ : s = 0
    · obtain ⟨rfl, rfl, l, -⟩ := h₀ s₀
      subst s₀
      simp only [update_self, R.zero.1, true_and]
      intro j z w e
      by_cases ji : j = i
      · subst ji
        rw [update_self] at e ⊢
        cases e
        exact ⟨rfl, l⟩
      · rw [update_of_ne ji] at e ⊢; exact R.zero.2 j z w e
    · simp only [update_of_ne (Ne.symm s₀), k₀ s₀]; exact R.zero
  · by_cases s₁ : s = 1
    · obtain ⟨d, -, rfl, rfl, l⟩ := h₁ s₁
      subst s₁
      simp only [update_self]
      by_cases ji : j = i
      · subst ji
        simp only [update_self]
        exact .inr ⟨_, y, by simp, rfl, rfl, rfl, l⟩
      · simp only [update_of_ne ji]; exact R.one j z
    · simp only [update_of_ne (Ne.symm s₁), k₁ s₁]; exact R.one j z
  · by_cases ji : j = i
    · subst ji
      simp only [update_self] at e ⊢
      cases e
      refine ⟨st, H, me, ro, stage.symm, fun o => ?_, fun o => ?_⟩
      · obtain ⟨-, rfl, -, k⟩ := h₀ (by omega)
        rw [update_self]; exact k
      · obtain ⟨d, m, rfl, -⟩ := h₁ (by omega)
        exact ⟨d, m, update_self ..⟩
    · simp only [update_of_ne ji] at e ⊢
      obtain ⟨st', p₁, p₂, p₃, p₄, p₅, p₆⟩ := R.live j z x' e
      refine ⟨st', p₁, p₂, p₃, p₄, fun o => (p₅ o).trans ?_, fun o => ?_⟩
      · by_cases s₀ : s = 0
        · rw [(h₀ s₀).2.1, update_of_ne ji]
        · rw [k₀ s₀]
      · obtain ⟨d, m, k⟩ := p₆ o
        refine ⟨d, m, Eq.trans ?_ k⟩
        by_cases s₁ : s = 1
        · obtain ⟨_, -, rfl, -⟩ := h₁ s₁
          exact update_of_ne ji ..
        · rw [k₁ s₁]
end Keep

variable {H : Hashes} {own early z : Bytes} {x : nunatak.keygen.Keygen} {st : State H} {o : Outbox field (kem H) × State H}
theorem next_run (e : next H own st early z = .ok o) :
    ∃ P, opened H own st z = .ok P ∧ run H own (st.step noExt expandA (inbox H own st P)) = some o := by
  cases p : opened H own st z with
  | error a => have := Game.next_error (early := early) p; rw [e] at this; cases this
  | ok P => have := Game.next_ok (early := early) p; rw [e] at this; exact ⟨P, rfl, this.symm⟩
theorem next_same (e : next H own st early z = .ok o) : o.2.me = st.me ∧ o.2.roles = st.roles ∧ o.2.stage = st.stage + 1 :=
  let ⟨_, _, r⟩ := next_run e
  let S := Game.stepped (A := answers H own) expandA r
  ⟨S.same.1, S.same.2.1, S.stage.1⟩
theorem early_length (e : next H own st early z = .ok o) (lo : st.stage < 2) {j} (ne : j ≠ st.me) :
    (sealed H o.2 st.stage o.1).length = messageLength st.roles st.stage st.me j := by
  obtain ⟨_, -, r⟩ := next_run e
  obtain ⟨m, -, a, b, -⟩ := Game.sealed_early r (by omega) lo ne
  rw [a, b]
/-- In round 0 the party keeps the broadcast that it sends. -/
theorem zero_heard (e : next H own st early z = .ok o) (s : st.stage = 0) :
    helloBytes H ((o.2.heard₀ st.me).getD default) = sealed H o.2 0 o.1 := by
  obtain ⟨P, -, r⟩ := next_run e
  have es : st.step noExt expandA (inbox H own st P) = st.round₀ := by unfold PState.step; rw [s]; rfl
  rw [es, run_round₀] at r
  cases r
  simp [sealed, msgBytes]
/-- In round 1 the party hears the bytes that it is given. -/
theorem one_heard (h : Holds H own x st) (s : st.stage = 1) {w : Party → Bytes} (len : ∀ j, (w j).length = messageLength st.roles 0 j st.me)
    (e : next H own st early (inputOf 0 w) = .ok o) (j : Party) :
    helloBytes H ((o.2.heard₀ j).getD default) = if j = st.me then helloBytes H ((st.heard₀ j).getD default) else w j := by
  obtain ⟨P, p, r⟩ := next_run e
  rw [Game.opened_parts s (by omega) len, if_pos (by omega)] at p
  cases p
  have es : st.step noExt expandA (inbox H own st w) = st.round₁ (inbox H own st w) := by unfold PState.step; rw [s]; rfl
  rw [es, run_round₁ h.early s] at r
  split at r
  · cases r
  cases r
  simp only [Option.getD_some, helloOf]
  split
  · rfl
  · refine hello_read ((len j).trans ?_)
    simp [messageLength, bodyLength, *, Nat.mul_comm]

end Refine.Nunatak.Keygen.Linked
