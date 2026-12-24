import Refine.GyreHelped.Witness
import Refine.GyreHelped.Proof.Among
/-! # An approval for one set, on an attempt of another -/
noncomputable section
namespace Refine.GyreHelped.Among
open Aeneas Aeneas.Std Result Rust Classical Common _root_.GyreHelped Refine.GyreHelped.Witness
open gyre_helped

theorem met : Met := by
  intro _ O
  obtain ⟨rho, A, hA⟩ := expands
  let P : Setting := ⟨(rho, Fips204.toMat A), 0, List.replicate 64 0, 3, 2, 3, 1, 1, 1, by simp, by decide, by decide⟩
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let z : Bytes := List.replicate 32 0
  let a : Attempt P := ⟨0, [0, 2], 0, 0⟩
  have ha : a.Formed := ⟨show ([0, 2] : List (Fin 3)).Nodup by decide, rfl, fun _ => show (0 : Fq).val < 1024 by decide⟩
  let s : Signer P := ⟨⟨0, 0, 0, 0, fun _ => z, fun _ => z⟩, [], [(a, .held)], 0⟩
  obtain ⟨x, hx⟩ := exists_signer O s (fun _ => rfl) (fun _ => rfl) (by simp [s, Small])
    ⟨by simp [s, Small], by simpa [s, a] using ha⟩ (by simp [s])
  have small : Small (request1 (a.id, [])) := by simp [Small, request1, Name.bytes_length]
  obtain ⟨msg, hm⟩ := exists_slice (b := []) (by simp [Small])
  obtain ⟨b, hb⟩ := exists_slice small
  have sb : Small b.val := by rwa [Small, ← bytes_length, hb]
  obtain ⟨S, hS⟩ := exists_nats (l := [0, 1]) (by simp [Small]) (by simp)
  obtain ⟨S', hS'⟩ := exists_nats (l := [2, 0]) (by simp [Small]) (by simp)
  have place : s.place a.id = 0 := by rw [Signer.place, List.findIdx_cons, decide_eq_true rfl, if_pos rfl]
  have at0 : s.held[s.place a.id]? = some (a, .held) := by rw [place]; rfl
  have sets : a.S.map Fin.val = [0, 2] := rfl
  have shape : bytes b.val = Name.bytes a.id ++ (le 4 0 ++ []) := by rw [hb, request1, List.append_assoc]; rfl
  obtain ⟨⟨r, x'⟩, e, g, -⟩ := WP.spec_imp_exists (@round1_spec _ O.ext O P p x s (plays_ext O) hp hx msg b sb)
  rw [hm, hb, Signer.round1, read_enc fun _ e => request1_injective e] at g
  simp only [ne_eq, not_true_eq_false, if_false, at0] at g
  cases r with
  | Err _ => exact g.elim
  | Ok v =>
    refine ⟨O.ext, P, p, x, x', s, S.deref, S'.deref, msg, b, v, rfl, plays_ext O, hp, hx, sb, rfl, rfl, by rwa [deref_val],
      by rwa [deref_val], ?_, e, ?_⟩
    · rw [@tests _ O.ext O P x s p _ msg b hx sb, if_pos]
      exact ⟨a.id, _, _, shape, at0, fun k => by simpa [sets, deref_val, hS] using k 2⟩
    · rw [@tests _ O.ext O P x s p _ msg b hx sb, if_neg, e]
      rintro ⟨n, rest, y, e1, e2, k⟩
      obtain ⟨rfl, -⟩ := Name.bytes_append_inj (shape.symm.trans e1)
      obtain rfl := Option.some.inj (at0.symm.trans e2)
      exact k fun i => by simp [sets, deref_val, hS', or_comm]
end Refine.GyreHelped.Among
