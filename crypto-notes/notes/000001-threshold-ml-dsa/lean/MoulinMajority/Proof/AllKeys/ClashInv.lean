import MoulinMajority.Proof.AllKeys.ClashInvStep
import MoulinMajority.Proof.AllKeys.ClashInvUse
import MoulinMajority.Proof.AllKeys.ClashMarg
open Common.Hop Shared.Gauss MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open scoped ENNReal
variable (C : Caps) (g : (z : Box.Ora) → z.Ans)

def HolderOK (v : Late) (k : KeyState) : Prop :=
  k.s = v.1 ∧ (∀ ω ∈ omega0 k, ω = v.2.1) ∧ ∀ z ∈ k.live, z.1 = pkWith (g (.a (rhoOf v.2.1))) v ∧ k.shown ≠ Option.none
def MusOK (k : KeyState) (L : Hop.Seen Box.Ora.Ans) : Prop := ∀ mu ∈ k.tries.mus, ∃ z ∈ k.live,
  (∃ o, (⟨.h z.1.encode, o⟩ : (z : Box.Ora) × z.Ans) ∈ L) ∧ ∃ m, (∃ o, (⟨.h (trAt g z.1 ++ m), o⟩ : (z : Box.Ora) × z.Ans) ∈ L) ∧
    mu = muAt g z.1 m
def Inv (w : Plants) (s : Logged) : Prop := s.1.length ≤ C.keys ∧ Consistent g s.2 ∧
  ∀ (i : ℕ) k, s.1[i]? = some k → ∃ v, lateAt w i = some v ∧ HolderOK g v k ∧ MusOK g k s.2

variable {C g}
theorem musOK_mono {k : KeyState} {L L' : Hop.Seen Box.Ora.Ans} (h : MusOK g k L) (s : L ⊆ L') : MusOK g k L' := fun mu hmu =>
  let ⟨z, hz, ⟨o, ho⟩, m, ⟨o', ho'⟩, e⟩ := h mu hmu; ⟨z, hz, ⟨o, s ho⟩, m, ⟨o', s ho'⟩, e⟩
theorem leavesL_of_fixed {β : Type} {P : β → Prop} {p : Box.X β} {L : Hop.Seen Box.Ora.Ans} (hL : Consistent g L)
    (h : ∀ a ∈ (fixed g p).support, P a) : LeavesL g (fun r => P r.1 ∧ Consistent g r.2 ∧ L ⊆ r.2) p L := fun r hr =>
  let ⟨c, s, m⟩ := serve_log g p L hL r hr; ⟨h _ m, c, s⟩
theorem lateAt_full {w : Plants} (hw : Full C w) {i : ℕ} (hi : i < C.keys) :
    ∃ v, lateAt w i = some v ∧ w.1 i = some v.1 ∧ w.2.1 i = some v.2.1 ∧ w.2.2 i = some v.2.2 := by
  obtain ⟨h1, h2, h3⟩ := hw i hi
  obtain ⟨s, e1⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨ω, e2⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨qm, e3⟩ := Option.isSome_iff_exists.1 h3
  exact ⟨(s, ω, qm), by simp [lateAt, e1, e2, e3], e1, e2, e3⟩

theorem inv_set {w : Plants} {l : List KeyState} {L L' : Hop.Seen Box.Ora.Ans} (h : Inv C g w (l, L)) (hc : Consistent g L')
    (hs : L ⊆ L') {κ : ℕ} {k k' : KeyState} (hk : l[κ]? = some k) {v : Late} (hv : lateAt w κ = some v)
    (ok : HolderOK g v k') (mok : MusOK g k' L') : Inv C g w (l.set κ k', L') := by
  refine ⟨by simpa using h.1, hc, fun i k'' hi => ?_⟩
  by_cases e : i = κ
  · subst e
    have hκ : i < l.length := (List.getElem?_eq_some_iff.1 hk).1
    rw [List.getElem?_set_self hκ] at hi
    cases hi
    exact ⟨v, hv, ok, mok⟩
  · rw [List.getElem?_set_ne (Ne.symm e)] at hi
    obtain ⟨v', hv', ok', mok'⟩ := h.2.2 i k'' hi
    exact ⟨v', hv', ok', musOK_mono mok' hs⟩
theorem inv_grow {w : Plants} {l : List KeyState} {L L' : Hop.Seen Box.Ora.Ans} (h : Inv C g w (l, L)) (hc : Consistent g L')
    (hs : L ⊆ L') : Inv C g w (l, L') :=
  ⟨h.1, hc, fun i k hi => let ⟨v, hv, ok, mok⟩ := h.2.2 i k hi; ⟨v, hv, ok, musOK_mono mok hs⟩⟩

theorem holderOK_step {v : Late} {k k' : KeyState} (hok : HolderOK g v k) (y : IdealSigner.Step) (hy : y ≠ .publish)
    (h : StepKeeps v.2.1 y k k') : HolderOK g v k' := by
  obtain ⟨es, eω, elive, -⟩ := h
  obtain ⟨el, esh⟩ := elive hy
  refine ⟨es.trans hok.1, fun ω hω => ?_, fun z hz => ?_⟩
  · rcases eω with e | ⟨-, e⟩
    · exact hok.2.1 ω (e ▸ hω)
    · rw [e] at hω; exact (Option.some_inj.1 hω).symm
  · rw [el] at hz; rw [esh]; exact hok.2.2 z hz
theorem inv_answer {w : Plants} (hw : Full C w) (κ : ℕ) (y : IdealSigner.Step) {l : List KeyState} {L : Hop.Seen Box.Ora.Ans}
    (h : Inv C g w (l, L)) :
    LeavesL g (fun r => Inv C g w (r.1.2, r.2)) (IdealSigner.answer C (stepP C (w.2.1 κ) (w.2.2 κ)) (.under κ y) l) L := by
  simp only [IdealSigner.answer]
  rcases e : l[κ]? with _ | k
  · exact leavesL_pure _ _ h
  obtain ⟨v, hv, hok, hmus⟩ := h.2.2 κ k e
  have hκ : κ < C.keys := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 h.1
  obtain ⟨v', hv', -, h2, h3⟩ := lateAt_full hw hκ
  rw [hv] at hv'; cases hv'
  rw [h2, h3]
  refine leavesL_map ?_
  have key : LeavesL g (fun r => Consistent g r.2 ∧ L ⊆ r.2 ∧ ∀ a ∈ r.1, HolderOK g v a.2 ∧ MusOK g a.2 r.2)
      (stepP C (some v.2.1) (some v.2.2) y k) L := by
    by_cases ho : y = .publish
    · subst ho
      refine leavesL_imp (leavesL_of_fixed h.2.1 (stepP_opens C g k v hok.1 hok.2.1)) fun r ⟨hP, hc, hs⟩ =>
        ⟨hc, hs, fun a ha => ?_⟩
      obtain ⟨es, eω, epk, esh, etr, eks⟩ := hP a ha
      refine ⟨⟨es.trans hok.1, fun ω hω => hok.2.1 ω (eω ▸ hω), fun z hz => ⟨epk z hz, esh⟩⟩, fun mu hmu => ?_⟩
      rw [etr] at hmu
      obtain ⟨z, hz, -⟩ := hmus mu hmu
      exact absurd eks (hok.2.2 z hz).2
    have A := leavesL_of_fixed (g := g) (L := L) h.2.1 fun o ho' =>
      Core.Mix.leaves_fixed g (stepP_prog C v.2.1 (some v.2.2) y k ho) o ho'
    by_cases hy1 : ∃ no i m W, y = .use (.commit no i m W)
    · obtain ⟨no, i, m, W, rfl⟩ := hy1
      refine leavesL_imp (leavesL_and A (stepP_next1 (g := g) C (some v.2.1) (some v.2.2) no i m W k L h.2.1))
        fun r ⟨⟨hP, hc, hs⟩, _, _, hN⟩ => ⟨hc, hs, fun a ha => ?_⟩
      obtain ⟨el, emu⟩ := hN a ha
      refine ⟨holderOK_step hok _ ho (hP a ha), fun mu hmu => ?_⟩
      rcases emu mu hmu with hmu | ⟨z, hz, hl1, hl2, hm⟩
      · obtain ⟨z, hz, ⟨o, hl1⟩, m', ⟨o', hl2⟩, hm⟩ := hmus mu hmu
        exact ⟨z, el ▸ hz, ⟨o, hs hl1⟩, m', ⟨o', hs hl2⟩, hm⟩
      · exact ⟨z, el ▸ hz, hl1, m, hl2, hm⟩
    · refine leavesL_imp A fun r ⟨hP, hc, hs⟩ => ⟨hc, hs, fun a ha => ?_⟩
      have hk' := hP a ha
      refine ⟨holderOK_step hok _ ho hk', ?_⟩
      obtain ⟨-, -, elive, emus⟩ := hk'
      rcases emus with emus | hn
      · intro mu hmu
        rw [emus] at hmu
        obtain ⟨z, hz, ⟨o, hl1⟩, m', ⟨o', hl2⟩, hm⟩ := hmus mu hmu
        exact ⟨z, (elive ho).1 ▸ hz, ⟨o, hs hl1⟩, m', ⟨o', hs hl2⟩, hm⟩
      · exact (hy1 hn).elim
  refine leavesL_imp key fun r ⟨hc, hs, ha⟩ => ?_
  rcases r with ⟨_ | a, L'⟩
  · exact inv_grow h hc hs
  · exact inv_set h hc hs e hv (ha a rfl).1 (ha a rfl).2

theorem inv_host {w : Plants} (hw : Full C w) (x : IdealSigner.Call) {l : List KeyState} {L : Hop.Seen Box.Ora.Ans} (h : Inv C g w (l, L))
    (hx : IdealSigner.Call.isOra x = false) : LeavesL g (fun r => Inv C g w (r.1.2, r.2)) (hostP C w x l) L := by
  rcases x with z | cls | ⟨κ, y⟩
  · cases hx
  · simp only [hostP, answerP]
    split_ifs with hk
    · obtain ⟨v, hv, h1, -, -⟩ := lateAt_full hw hk
      rw [h1]
      refine leavesL_map (leavesL_pure _ _ ⟨by simpa using hk, h.2.1, fun i k hi => ?_⟩)
      rcases Nat.lt_or_ge i l.length with hi' | hi'
      · rw [List.getElem?_append_left hi'] at hi
        exact h.2.2 i k hi
      · rw [List.getElem?_append_right hi'] at hi
        have e0 : i - l.length = 0 := by
          rcases hn : i - l.length with _ | n
          · rfl
          · rw [hn] at hi; simp at hi
        obtain rfl : i = l.length := by omega
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some_inj] at hi
        subst hi
        exact ⟨v, hv, ⟨rfl, by simp [omega0], nofun⟩, nofun⟩
    · exact leavesL_pure _ _ h
  · cases y with
    | use u =>
      simp only [hostP]
      split_ifs
      · exact inv_answer hw κ _ h
      · exact leavesL_pure _ _ h
    | _ => exact inv_answer hw κ _ h
theorem inv_keep {w : Plants} (hw : Full C w) (x : IdealSigner.Call) (s : Logged) (h : Inv C g w s) :
    ∀ r ∈ (hostG C g w x s).support, Inv C g w r.2 := by
  intro r hr
  simp only [hostG, hostL, wrapL] at hr
  by_cases hx : IdealSigner.Call.isOra x = true
  · rw [if_pos hx] at hr
    rcases x with z | cls | ⟨κ, y⟩
    · simp only [hostP, answerP, IdealSigner.answer] at hr
      refine (Core.Mix.leaves_fixed g (P := fun r => r.2 = s)
        (leaves_map' (P' := fun y => y.2 = s.1) (leaves_map _ fun _ => rfl) fun a ha => by simp [ha]) r hr) ▸ h
    all_goals cases hx
  · rw [if_neg hx, fixed_map, PMF.support_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact inv_host hw x h (by simpa using hx) r' hr'
end MoulinMajority.AllKeys
