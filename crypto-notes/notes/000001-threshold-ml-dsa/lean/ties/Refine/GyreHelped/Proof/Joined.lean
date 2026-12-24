import Refine.GyreHelped.Proof.Completes
/-! # A signer finds the attempt that a hand-off gave it -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

attribute [-simp] List.ofFn_succ

variable {O : Oracles} {P : Setting}

/-- One hand-off gives a signer no two attempts under one name. -/
theorem accept_unique {key : HolderKey P} {nonces b l} (h : (accept O key nonces b).1 = .ok l) :
    ∀ x ∈ l, ∀ y ∈ l, x.id = y.id → x = y := by
  unfold accept at h
  split at h
  · cases h
  rename_i r rid shown given fits _
  split_ifs at h with c
  split at h
  · cases h
  dsimp only at h
  split_ifs at h
  cases h
  simp only [List.mem_flatMap, List.mem_map]
  rintro _ ⟨p, -, s, -, rfl⟩ _ ⟨p', -, s', -, rfl⟩ e
  have k := P.helpers
  have e1 := congrArg (·.2.1.val) e
  have e2 := congrArg (·.2.2.val) e
  have lt (z : Fq) : z.val < 2 ^ 32 := (ZMod.val_lt z).trans (by norm_num [q])
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (lt _), Nat.mod_eq_of_lt (show s.val < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show s'.val < 2 ^ 32 by omega)] at e1 e2
  obtain rfl : p = p' := Fin.ext ((c.1.2.1.getElem_inj_iff).1 (ZMod.val_injective q e1))
  obtain rfl : s = s' := Fin.ext e2
  rfl

theorem take_finds {s : Signer P} {b l a} (h : (accept O s.key s.nonces b).1 = .ok l) (ha : a ∈ l) (new : ∀ x ∈ s.held, x.1.id ≠ a.id) :
    (s.take O b).1 = .ok l.length ∧ (s.take O b).2.key = s.key ∧
      (s.take O b).2.held[(s.take O b).2.place a.id]? = some (a, .held) := by
  have one := accept_unique h
  unfold Signer.take
  rcases e : accept O s.key s.nonces b with ⟨r, live⟩
  rw [e] at h
  subst h
  refine ⟨rfl, rfl, ?_⟩
  simp only [Signer.place]
  set L := s.held ++ l.reverse.map (·, Stage.held) with hL
  have lt : L.findIdx (fun x => decide (x.1.id = a.id)) < L.length :=
    List.findIdx_lt_length_of_exists ⟨(a, .held), by simp [hL, ha], by simp⟩
  have id := of_decide_eq_true (List.findIdx_getElem (w := lt))
  rw [List.getElem?_eq_getElem lt]
  rcases List.mem_append.1 (List.getElem_mem lt) with t | t
  · exact absurd id (new _ t)
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 t
    rw [← e] at id ⊢
    rw [one y (List.mem_reverse.1 hy) a ha id]
end Refine.GyreHelped
