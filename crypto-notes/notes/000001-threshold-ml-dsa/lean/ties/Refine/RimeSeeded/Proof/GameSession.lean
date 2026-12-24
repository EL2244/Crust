import Refine.RimeSeeded.Proof.GameRepair
import Refine.Rime.Proof.GameSession
/-! # Offer and Commit keep the relation -/
noncomputable section
namespace Rime.Tie.Seeded.Play
attribute [local instance] flagsForm
open Classical Function Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link)
open Rime.Estimates.Repair (Plain.step Plain.sign Plain.give Plain.rebox)
open Rime.Estimates.Repair.Model (seen once)
attribute [local irreducible] keyCheck accept gaussianSample
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} [X : rime.Ext] {O : Oracles (ρ := ρ.toRow) φ κ}
  {D : Description (G φ κ) → Slice U8} {K : Description (G φ κ) → KeyLinks φ κ} {L : Description (G φ κ) → Links φ κ} {vk : Identities φ κ}
  {s : State φ κ} {f : Front φ κ} {m : Outer φ κ} {d : ℕ} (τ : Fresh)

omit X in
theorem at_of {n p g a} {P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop} (hp : m.description = some p)
    (e : m.processes[n]? = some (g, a)) (h : P (L p) g a) : At L m n P := ⟨p, hp, (g, a), e, h⟩
omit X in
theorem sign_decodes {b : Bytes} (l : b.length = 64 + 48 * ρ.t) (S : SignerSet (G φ κ)) : ∃ sd, b = signBytes (fix 64 b) S sd := by
  have hc : (chunks 48 (b.drop 64)).length = (listOf S.1).length := by
    rw [chunks_length, listOf_length, S.2]; simp [l]
  refine ⟨fun j => (chunks 48 (b.drop 64)).getD ((listOf S.1).idxOf j) 0, ?_⟩
  rw [signBytes, bytes_fix _ (by simp [l]), ← List.flatMap_map (f := fun j => (chunks 48 (b.drop 64)).getD
    ((listOf S.1).idxOf j) 0) (g := B.bytes), show (listOf S.1).map _ = chunks 48 (b.drop 64) from
      List.ext_getElem (by simp [hc]) fun k h1 h2 => by
        simp [(listOf_nodup _).idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2],
    flatMap_chunks (n := ρ.t) _ (by simp [l]), List.take_append_drop]
variable (E : Meets O D K L) (h : Sim O K L vk s f m)
include E h
theorem keeps_offer (n) : Keeps O K L vk d τ (.offer n) s f m := by
  obtain ⟨e1, e2, e3⟩ | ⟨x, g, a, p, o, e1, e2, e3, e4, hp, -, -, S⟩ := h.process E n
  · exact .of τ (r := none) (by simp only [serve, e1, Option.elim_none])
      (by simp only [front]; erw [under_send]; rw [at_request_none O d τ m n _ e2]; rfl) h
  obtain ⟨⟨y, out⟩, e, hd, a1, a2, a3⟩ := WP.spec_imp_exists (S.offer (arr 48#usize τ.2))
  rw [seed_arr, link_offer] at a1
  cases a1
  have k : fixed 64 out.val = hs O (.handle τ.2) := by rw [fixed, a2]; exact fix_ofFn _
  exact .of τ (by simp only [serve, e1, Option.elim_some, e, bind_tc_ok]; show ok (some (bytes out.val), _) = _; rw [a2, k])
    (by simp only [front]; erw [under_send]; rw [at_request O d τ m n _ g a e2]; dsimp only; rw [step_offer]; rfl)
    (h.mark n g.gid a.i 0 _ true [.offer] ((h.kept n).set0 _ (y := some y) true ⟨rfl, rfl, at_of hp e2 a3⟩))
theorem keeps_commit (n b) : Keeps O K L vk d τ (.commit n b) s f m := by
  have k0 := (h.kept n).1 (handle b)
  have gone (w) := (h.kept n).set0 (handle b) (y := none) (l := false) w rfl
  have left := gone ((m.kept n).offered (handle b))
  rw [update_eq_self] at left
  cases hk : (s.kept n).offered (handle b) with
  | none =>
    rw [hk] at k0
    refine .of τ (r := none) (s' := s) (by simp only [serve, hk, Option.elim_none]; cases s.processes[n]? <;> rfl)
      (by simp only [front, show f.live n 0 (handle b) = false from k0, Bool.false_eq_true, false_and, if_false, under_pure]; rfl) ?_
    have := h.drop n 0 κ.h 0 (handle b) left
    rwa [← hk, update_eq_self, note_nil] at this
  | some o =>
    rw [hk] at k0
    obtain ⟨el, k1, k2⟩ := k0
    obtain ⟨-, e2, -⟩ | ⟨x, g, a, p, o', e1, e2, e3, e4, hp, -, -, S⟩ := h.process E n
    · cases hk.symm.trans (h.empty e2 _).1
    obtain ⟨r, e, h1, h2⟩ := WP.spec_imp_exists (S.commit o _ b (arr 48#usize τ.2) (k2.get hp e2))
    by_cases l : b.length ≠ 96
    · obtain ⟨w, rfl, hw⟩ := h1 l
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok]; rw [if_neg (by rw [hw]; split <;> nofun)])
        (by simp only [front, l, and_false, if_false, under_pure]) (h.drop n g.gid a.i 0 _ left)
    have l96 : b.length = 96 := not_not.1 l
    have cut : bytes b.val = (handle b).bytes ++ B.bytes (n := 32) (fixed 32 (b.val.drop 64)) := by
      rw [handle, fixed, fixed, bytes_fix _ (by simpa using l96.ge.trans' (by decide)), bytes_fix _ (by simp [show b.val.length = 96 from l96]), bytes_drop,
        List.take_of_length_le (l := List.drop 64 _) (by simp [show b.val.length = 96 from l96]), List.take_append_drop]
    have h3 := h2 _ _ cut
    rw [if_neg (not_not.2 rfl), seed_arr, link_commit] at h3
    have e' : under O d τ (front vk (.inr (.commit n b)) f) m = (fun y : Option (Dig × Wraps ρ × Dig) × Outer φ κ => ((y.1.map commitBytes,
        y.1.elim (f.put n 0 (handle b) false) fun x => ((f.put n 0 (handle b) false).put n 0 x.2.2 true).put n 1 (handle b) true), y.2))
        (answerAt O d τ (.request n (.commit (handle b) (fixed 32 (b.val.drop 64)))) m) := by
      simp only [front, el, l96, and_self, if_true]; rfl
    rw [at_request O d τ m n _ g a e2] at e'
    dsimp only at e'
    rw [step_commit O g a _ _ k1] at e'
    by_cases c2 : ∀ k, ((valuesAt O g a (handle b, fixed 32 (b.val.drop 64))).nonce k).isSome
    swap
    · rw [if_neg c2] at e' h3
      obtain ⟨w, rfl, hw⟩ := h3
      exact .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, hw, if_true]; rfl) e' (h.mark n g.gid a.i 0 _ false [.commit] (gone false))
    rw [if_pos c2] at e' h3
    obtain ⟨⟨c, o2, out⟩, rfl, a1, a2, a3⟩ := h3
    dsimp only at a1 a2 a3
    have k : fixed 64 (out.val.drop (out.length - 64)) = hs O (.handle τ.2) := by
      have := congrArg List.length a1
      rw [fixed, bytes_drop, a1, commitBytes, List.drop_left' (by simp [commitBytes] at this ⊢; omega)]; exact fix_ofFn _
    refine .of τ (by simp only [serve, e1, hk, Option.elim_some, e, bind_tc_ok, k]; rw [a1]; rfl) e' ?_
    refine h.move n g.gid a.i [.offer, .commit] rfl rfl rfl
      (fun _ e => ⟨(put_other _ n 1 _ _ e).trans ((put_other _ n 0 _ _ e).trans (put_other _ n 0 _ _ e)), rfl⟩) ?_
    dsimp only [Option.elim_some]; rw [put_self, put_self, put_self]
    exact (((gone false).set0 _ (y := some o2) true ⟨rfl, rfl, at_of hp e2 a2⟩).set1 (handle b) (y := some c) _ ⟨rfl, _, rfl, _, at_of hp e2 ⟨rfl, a3⟩⟩)
end Rime.Tie.Seeded.Play
