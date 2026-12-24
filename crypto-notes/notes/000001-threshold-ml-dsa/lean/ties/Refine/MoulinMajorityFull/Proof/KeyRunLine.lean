import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.KeyStore
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Aeneas Aeneas.Std Aeneas.Std.WP
open Aeneas.Std.Result (ok)

theorem exec_not_bare (X : Tables) {α : Type} (p : Common.Prog Query Query.Ans α) (l : Line)
    (hb : link.line.Line.bare l = false) : link.line.Line.bare (exec X p l).2 = false := by
  induction p generalizing l with
  | ret a => exact hb
  | draw p k ih => exact ih _ l hb
  | ask q k ih =>
    cases q with
    | fn f => exact ih _ l hb
    | ora z => exact ih _ l hb
    | trade m =>
      have h1 : link.line.Line.bare (l.trade m).2 = false := by
        unfold link.line.Line.bare at hb ⊢
        unfold Line.trade
        split
        · exact hb
        · split <;> simp_all
      simp only [exec]
      split
      · next r l' heq => rw [heq] at h1; exact ih _ l' h1
      · next l' heq => rw [heq] at h1; exact h1
    | leave m =>
      have h1 : link.line.Line.bare (l.leave m) = false := by
        unfold link.line.Line.bare at hb ⊢
        unfold Line.leave
        split
        · exact hb
        · simp_all
      exact ih () _ h1
    | fresh pu =>
      have h1 : link.line.Line.bare (l.fresh pu).2 = false := onHost_not_bare hb
      simp only [exec]
      split
      · next y l' heq => rw [heq] at h1; exact ih _ l' h1
      · next a l' _ heq => rw [heq] at h1; exact h1
    | lacks a =>
      have h1 : link.line.Line.bare (l.lacks a).2 = false := onHost_not_bare hb
      simp only [exec]
      split
      · next y l' heq => rw [heq] at h1; exact ih _ l' h1
      · next a' l' _ heq => rw [heq] at h1; exact h1
    | create a x =>
      have h1 : link.line.Line.bare (l.create a x).2 = false := onHost_not_bare hb
      simp only [exec]
      split
      · next y l' heq => rw [heq] at h1; exact ih _ l' h1
      · next a' l' _ heq => rw [heq] at h1; exact h1
    | filled e =>
      have h1 : link.line.Line.bare (l.filled e).2 = false := onHost_not_bare hb
      simp only [exec]
      split
      · next y l' heq => rw [heq] at h1; exact ih _ l' h1
      · next a' l' _ heq => rw [heq] at h1; exact h1
    | dec ct =>
      have h1 : link.line.Line.bare (l.dec X ct).2 = false := onHost_not_bare hb
      simp only [exec]
      split
      · next y l' heq => rw [heq] at h1; exact ih _ l' h1
      · next a' l' _ heq => rw [heq] at h1; exact h1
    | spent => exact hb

theorem exec_not_bare_of (X : Tables) {α : Type} {p : Common.Prog Query Query.Ans α} {l l' : Line} {r : Exit α}
    (he : exec X p l = (r, l')) (hb : link.line.Line.bare l = false) : link.line.Line.bare l' = false := by
  have h1 := exec_not_bare X p l hb
  rw [he] at h1
  exact h1

theorem vec_index_to {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v { «end» := i } ⦃ s => s.val = v.val.take i.val ⦄ := by
  unfold alloc.vec.Vec.index
  refine spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by exact h)) fun s h' => ?_
  rw [h'.1]; simp [List.slice]; rfl

theorem meets_bind_line {T₁ T β γ : Type} {X : Tables} {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop}
    {R₁ : T₁ → Line → γ → Prop} {R : T → link.Link → β → Prop} {c₁ : Aeneas.Std.Result (T₁ × Line)}
    {F : T₁ → Line → Aeneas.Std.Result (T × link.Link)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X (fun l => l) kind₁ c₁ p l R₁)
    (hok : ∀ t l' a, R₁ t l' a → Meets X (·.line) kind (F t l') (f a) l' R)
    (herr : ∀ t l' h, kind₁ t h → ∃ t' L', F t l' = Aeneas.Std.Result.ok (t', L') ∧ L'.line = l' ∧ kind t' h) :
    Meets X (·.line) kind (c₁ >>= fun q => F q.1 q.2) (p >>= f) l R := by
  unfold Meets at h₁ ⊢
  intro hg
  have ha := pointsAsked_prg_bind X p f l
  have h₁ := h₁ fun z hz => hg z (by rw [ha]; exact List.mem_append_left _ hz)
  rw [exec_prg_bind]
  rcases he : exec X p.run l with ⟨(h | a) | _ | _, l'⟩ <;> rw [he] at h₁ ha
  · obtain ⟨t, l₁, hc, hl, hk⟩ := h₁
    obtain ⟨t', L', hF, hL', hkind⟩ := herr t l₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hF], hL'.trans hl, hkind⟩
  · obtain ⟨t, l₁, hc, hl, hR⟩ := h₁
    have hm := hok t l₁ a hR
    unfold Meets at hm
    have hl' : l₁ = l' := hl
    subst hl'
    rw [hc, Aeneas.Std.bind_tc_ok]
    exact hm fun z hz => hg z (by rw [ha]; exact List.mem_append_right _ hz)
  · intro ho
    obtain ⟨t, l₁, hc, hl, h, hk⟩ := h₁ ho
    obtain ⟨t', L', hF, hL', hkind⟩ := herr t l₁ h hk
    exact ⟨t', L', by rw [hc, Aeneas.Std.bind_tc_ok, hF], hL'.trans hl, h, hkind⟩
  · trivial

theorem meets_bind_line_pair {T₁ T β γ : Type} {X : Tables} {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop}
    {R₁ : T₁ → Line → γ → Prop} {R : T → link.Link → β → Prop} {c₁ : Aeneas.Std.Result (T₁ × Line)}
    {F : T₁ → Line → Aeneas.Std.Result (T × link.Link)} {p : Prg γ} {f : γ → Prg β} {l : Line}
    (h₁ : Meets X (fun l => l) kind₁ c₁ p l R₁)
    (hok : ∀ t l' a, R₁ t l' a → Meets X (·.line) kind (F t l') (f a) l' R)
    (herr : ∀ t l' h, kind₁ t h → ∃ t' L', F t l' = Aeneas.Std.Result.ok (t', L') ∧ L'.line = l' ∧ kind t' h) :
    Meets X (·.line) kind (do let (t, l') ← c₁; F t l') (p >>= f) l R := by
  have e : (fun x : T₁ × Line => match x with | (t, l') => F t l') = fun x => F x.1 x.2 := by funext x; rcases x; rfl
  have e' : (do let (t, l') ← c₁; F t l') = c₁ >>= fun x => F x.1 x.2 := by rw [← e]; rfl
  exact e'.symm ▸ meets_bind_line h₁ hok herr
end Refine.MoulinMajorityFull
