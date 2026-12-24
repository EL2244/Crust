import Freshet.Dealing.Statement.Names
/-! # How the views game reads a named block -/
namespace Freshet.Dealing.Names
open Common

theorem digit_lt {n d : ℕ} (h : d ∈ Nat.digits 255 n) : (Fin.ofNat 256 d).val = d ∧ d < 255 :=
  have := Nat.digits_lt_base (by norm_num) h
  ⟨Nat.mod_eq_of_lt (by omega), this⟩
theorem free (n : ℕ) : ∀ x ∈ (Nat.digits 255 n).map (Fin.ofNat 256), decide (x ≠ (255 : Fin 256)) = true := fun x hx => by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  refine decide_eq_true fun e => ?_
  have := (digit_lt hd).1.symm.trans (congrArg Fin.val e)
  exact absurd (digit_lt hd).2 (by rw [this]; decide)
theorem number_named (n : ℕ) (M : Bytes) : number (named n M) = n := by
  have back : ((Nat.digits 255 n).map (Fin.ofNat 256)).map Fin.val = Nat.digits 255 n := by
    rw [List.map_map]; exact (List.map_congr_left fun d hd => (digit_lt hd).1).trans (List.map_id _)
  unfold number named
  rw [List.takeWhile_append_of_pos (free n), List.takeWhile_cons_of_neg (by simp), List.append_nil, back,
    Nat.ofDigits_digits]
theorem rest_named (n : ℕ) (M : Bytes) : rest (named n M) = M := by
  unfold rest named
  rw [List.dropWhile_append_of_pos (free n), List.dropWhile_cons_of_neg (by simp), List.tail_cons]
theorem named_inj {n n' : ℕ} {M M' : Bytes} (h : named n M = named n' M') : n = n' ∧ M = M' :=
  ⟨by rw [← number_named n M, h, number_named], by rw [← rest_named n M, h, rest_named]⟩

variable {U K L : ℕ} {first : Fin U → ℕ} {view : Bytes → ℕ}
theorem session_some {b : Bytes} {κ : Fin U} (h : session K L first view b = some κ) :
    b = named κ (rest b) ∧ first κ * L ≤ view (rest b) ∧ view (rest b) < first κ * L + K * L := by
  unfold session at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  exact h2
theorem session_named {κ : Fin U} {v : Fin (K * L)} {M : Bytes} (h : view M = first κ * L + v.val) :
    session K L first view (named κ M) = some κ := by
  have hv := v.isLt
  unfold session
  simp only [number_named, rest_named, κ.isLt, dif_pos, Fin.eta]
  exact if_pos ⟨trivial, by omega, by omega⟩
/-- A named block of a view of its session has that view's number, and the block as its body. -/
theorem place_named {κ : Fin U} {v : Fin (K * L)} {M : Bytes} (h : view M = first κ * L + v.val) :
    place K L first view (named κ M) = κ.val * K * L + v.val ∧ body K L first view (named κ M) = M := by
  unfold place body
  rw [session_named h, rest_named, h]
  exact ⟨congrArg _ (Nat.add_sub_cancel_left ..), rfl⟩

theorem recovers : Recovers := by
  intro U K L first view b
  unfold place body block
  rcases h : session K L first view b with _ | κ
  · exact if_neg fun c => by rw [Nat.mul_div_cancel _ c.2] at c; exact lt_irrefl _ c.1
  · obtain ⟨e, h1, h2⟩ := session_some h
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le h1
    have hlt : v < K * L := by omega
    have hL : 0 < L := Nat.pos_of_mul_pos_left (a := K) (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hK : v / L < K := (Nat.div_lt_iff_lt_mul hL).2 hlt
    have e0 : (κ.val * K * L + v) / L = v / L + κ.val * K := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL]
    have e1 : (v / L + κ.val * K) / K = κ.val := by
      rw [Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le _) hK), Nat.div_eq_of_lt hK, Nat.zero_add]
    have e2 : v / L + κ.val * K < U * K := by have := κ.isLt; nlinarith
    simp only [hv, Nat.add_sub_cancel_left, e0, e1, if_pos (And.intro e2 hL), Option.isSome_some, if_true]
    exact e.symm
theorem readsBack : ReadsBack := by
  refine ⟨fun _ _ _ _ => named_inj, fun U K L first view => ⟨fun _ _ _ => place_named, fun b hb => ?_⟩⟩
  unfold place
  rcases h : session K L first view b with _ | κ
  · rfl
  · obtain ⟨e, h1, h2⟩ := session_some h
    exact absurd ⟨κ, ⟨view (rest b) - first κ * L, by omega⟩, rest b, e, by simp only; omega⟩ hb
end Freshet.Dealing.Names
