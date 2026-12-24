import Refine.Rime.Proof.Follows
import Refine.Rime.Proof.Gated.Passes
import Refine.Rime.Proof.Gated.Unique
/-! # Bound sessions: the front follows the model's layer, and honest Reveal values clear -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
open Classical Function Aeneas Aeneas.Std Rust Rime.Encoding
open Common hiding fixed
theorem follows : Follows := fun φ ρ hρ κ vk m b s => by
  refine ⟨fun i S y f d pr sg hy => ?_, fun want hw => ?_⟩
  · have e : decode (ReadsSign (φ := φ) (κ := κ) i (handle b) S (bytes b.val)) = some y := decode_only hy fun _ a => Play.sign_unique a hy
    simp only [front, d, pr, sg, Option.bind_some, e]
    refine congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret ?_)
    cases r with
    | none => rfl
    | some z => simp only [shown, f, Front.hold, Option.map_some, Option.elim_some, update_pair]; rfl
  · have one (w : Fin ρ.K → Bool) (a : bytes b.val = (handle b).bytes ++ flagBytes w) : w = want :=
      (Tie.unique φ ρ hρ κ []).2.2.2.2 (List.append_cancel_left (a.symm.trans hw))
    refine congrArg Prog.ret (Prod.ext ?_ ?_)
    · show Option.bind (s.held m (handle b)) _ = Option.map _ (Option.bind (s.held m (handle b)) _)
      cases s.held m (handle b) with
      | none => rfl
      | some z =>
        simp only [Option.bind_some]
        by_cases c : (Finset.univ.filter (want ·)).card ≤ 4
        · rw [decode_only (y := want) ⟨hw, c⟩ fun w a => one w a.1]; erw [if_pos c]; rfl
        · erw [if_neg c]; rw [decode, dif_neg fun ⟨w, a, a'⟩ => c (one w a ▸ a')]; rfl
    · exact update_pair s.held m (handle b) none
omit [Form] in
theorem foldr_twice {ι : Type} (f : ι → Seed) : ∀ (l : List ι) (s : Seed),
    l.foldr (fun j s => xor s (f j)) (l.foldr (fun j s => xor s (f j)) s) = s := by
  have out (y : Seed) (l : List ι) (s : Seed) : l.foldr (fun j s => xor s (f j)) (xor s y) = xor (l.foldr (fun j s => xor s (f j)) s) y := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldr_cons, List.foldr_cons, ih, xor_swap]
  intro l s
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, out, ih]
    exact funext fun i => Fin.ext (by simp only [xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
theorem clears : Clears := fun φ ρ κ O g a st hd S cms sum ctx msg w z ssid own sym hc h => by
  have val (j) (hj : j ∈ S.1) : w j = valueAt (a j) S (z j).1.sd ssid := by
    obtain ⟨h1, h2, h3⟩ := h j hj
    rw [step_reveal O (a j) () g (st j) (hd j) S cms sum ctx msg ((own j).symm ▸ hj) hc] at h1 h2
    cases e : (st j).committed (hd j) with
    | none => rw [e] at h1; cases h1
    | some x =>
      rw [e, Option.elim_some] at h1 h2
      dsimp only at h1 h2
      split_ifs at h1 h2
      dsimp only at h1 h2
      rw [update_self, Option.some.injEq] at h2
      rw [← h3, ← h2]; exact (Option.some.inj h1).symm
  have pass (j) (hj : j ∈ S.1) (l) (hl : l ∈ S.1.erase j) : (w l).2 j = passAt (a j) l (number (G := G φ κ) l) ssid := by
    rw [val l (Finset.mem_of_mem_erase hl), valueAt]
    dsimp only
    rw [passes, own l, if_pos (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hl).symm, hj⟩), passAt, passAt, sym]
  have clear (j) (hj : j ∈ S.1) : cleared S w j = (z j).1.sd := by
    have : (fun l => if l ∈ S.1.erase j then (w l).2 j else 0) = passes (a j) S (number (G := G φ κ)) ssid := funext fun l => by
      rw [passes, own j]; split
      exacts [pass j hj l ‹_›, rfl]
    rw [cleared, this, val j hj]; exact foldr_twice _ _ _
  refine fun j hj => ⟨clear j hj, fun l hl => ⟨by rw [tagsFor, pass j hj l hl, passAt, tag_cut], fun t2 => ?_⟩⟩
  have ne := Finset.ne_of_mem_erase hl
  have lS := Finset.mem_of_mem_erase hl
  have jl : j ∈ S.1.erase l := Finset.mem_erase.2 ⟨ne.symm, hj⟩
  have one {j l} (hj : j ∈ S.1) (hl : l ∈ S.1.erase j) : beside j S = [l] := by
    obtain ⟨u, e⟩ := List.length_eq_one_iff.1 (show (beside j S).length = 1 by have := beside_length hj; omega)
    have : l ∈ beside j S := (mem_listOf ..).2 hl
    rw [e] at this ⊢; rw [List.mem_singleton.1 this]
  have at' {j l} (hj : j ∈ S.1) (hl : l ∈ S.1.erase j) : cleared S w j = xor (w j).1 (((w l).2 j).drop 32 48) := by
    have := gated_eq (S.1.erase j) (fun l => (w l).2 j) (w j).1 (List.finRange ρ.n)
    rw [show (List.finRange ρ.n).filter (· ∈ S.1.erase j) = [l] from one hj hl] at this
    exact this
  have v : valueBytes l S (w l) = (w l).1.bytes ++ ((w l).2 j).bytes := by rw [valueBytes, one lS jl]; simp
  have l1 : (w l).1.bytes.length = 48 := length_B _
  have l2 : ((w l).2 j).bytes.length = 80 := length_B _
  refine ⟨?_, ?_, ?_⟩
  · rw [← clear j hj, at' hj hl, early, v]
    dsimp only
    rw [if_pos rfl, show List.drop 80 ((w l).1.bytes ++ ((w l).2 j).bytes) = ((w l).2 j).bytes.drop 32 from
      (List.drop_drop (i := 32) (j := 48) ..).symm.trans (by rw [List.drop_left' l1]), ← gate_bytes, fix_B]
  · rw [← clear l lS, at' lS jl, early, v]
    dsimp only
    rw [if_neg ne, ← fix_of_take _ (le_refl 48), List.take_left' l1, fix_B]
  · rw [early, v, tagsFor]
    dsimp only
    rw [List.drop_left' l1, ← fix_of_take _ (le_refl 32), ← tag_bytes, fix_B]
theorem hashes : Hashes := fun _ _ _ _ _ => rfl
end Rime.Tie.Gated
