import MoulinProg.SPartsB
/-! The List or Echo of a round. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {R : Par} {i : Place}
open Pl

/-- li describes the List or Echo on r replies. -/
def IsLst (R : Par) (r : Nat) (li : Vec) : Prop := li.size = 9 ∧ Bnd li 257 ∧ rd li 1 ≤ R.places.length ∧ rd li 2 + rd li 3 ≤ R.places.length ∧
  match R.lst r with
  | none => rd li 0 = 0 ∧ rd li 1 = 0
  | some L => L.snd = span R 0 (rd li 1) ∧ L.rcv = span R (rd li 2) (rd li 3) ∧
      (match L.nm with | none => rd li 0 = 1 | some nm => 2 ≤ rd li 0 ∧ encTn nm = [rd li 0 - 2] ∧ TnOk nm) ∧
      ∀ k (hk : k < R.places.length), k < rd li 1 → L.len R.places[k] = if k < rd li 4 then (rd li 5, rd li 6) else (rd li 7, rd li 8)
theorem _root_.Threshold.JCode.j_row.spec (li : Vec) (a b c d e f g h i : Nat) (hl : li.size = 9) (hb : a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ c < 2 ^ 64 ∧ d < 2 ^ 64 ∧ e < 2 ^ 64 ∧
    f < 2 ^ 64 ∧ g < 2 ^ 64 ∧ h < 2 ^ 64 ∧ i < 2 ^ 64) :
    j_row.Does O [a, b, c, d, e, f, g, h, i] [li] fun _ out => out 0 = #[a, b, c, d, e, f, g, h, i] := by
  vc_start
  vc
  refine vec_ext (by simp [hl]) fun j hj => ?_
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by simp only [size_wr] at hj; omega
  rcases this with e | e | e | e | e | e | e | e | e <;> subst e <;> simp only [rd_wr, size_wr, hl] <;> rfl
namespace Pl
def lstRow (kd s m d k r : Nat) : Vec :=
  if kd = 4 then
    (if r = 1 then #[2, m, 0, s, 0, 0, 0, 0, 0] else if r = 9 then #[17, m, 0, s, 0, 0, 0, 0, 0] else if r = 10 then #[1, d, 0, 0, 0, 0, 0, 24, 32]
    else if r = 12 ∨ r = 14 then #[1, d, 0, 0, 0, 0, 0, 12, 0] else if r = 15 then #[3, m, 0, s, s, 84, 32, 36, 0]
    else if r = 16 then #[4, m, 0, s, 0, 0, 0, 0, 0] else #[0, 0, 0, 0, 0, 0, 0, 0, 0])
  else if r = 1 then #[2, m, 0, m, 0, 0, 0, 0, 0]
  else if kd = 3 then
    (if r = 3 then #[5, s, 0, m, 0, 0, 0, 16, 32] else if r = 4 then #[6, m, s, m - s, 0, 0, 0, 16, 32] else #[0, 0, 0, 0, 0, 0, 0, 0, 0])
  else if r = k then #[1, d, 0, 0, 0, 0, 0, 12, 32] else if r = k + 2 ∨ r = k + 4 then #[1, d, 0, 0, 0, 0, 0, 12, 0]
  else if r = k + 5 then #[3, s, 0, s, d, 60, 32, 12, 32] else if r = k + 6 then #[4, s, 0, s, 0, 0, 0, 0, 0] else #[0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem bnd9 {a b c d e f g h i : Nat} (k : a < 257 ∧ b < 257 ∧ c < 257 ∧ d < 257 ∧ e < 257 ∧ f < 257 ∧ g < 257 ∧ h < 257 ∧ i < 257) :
    Bnd #[a, b, c, d, e, f, g, h, i] 257 := Bnd.toArray (by decide) (by simpa using k)
theorem lst_none {r : Nat} (h : R.lst r = none) : IsLst R r #[0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  ⟨rfl, bnd9 (by decide), Nat.zero_le _, Nat.zero_le _, by rw [h]; exact ⟨rfl, rfl⟩⟩
theorem lst_some {r a b c d e f g h i : Nat} {L : Lst} (h0 : R.lst r = some L) (hs : R.places.Pairwise (· < ·))
    (k : a < 257 ∧ e ≤ b ∧ f < 257 ∧ g < 257 ∧ h < 257 ∧ i < 257) (k1 : b ≤ R.places.length) (k2 : c + d ≤ R.places.length)
    (s : L.snd = span R 0 b) (t : L.rcv = span R c d)
    (n : match L.nm with | none => a = 1 | some nm => 2 ≤ a ∧ encTn nm = [a - 2] ∧ TnOk nm)
    (l : ∀ k (hk : k < R.places.length), k < b → L.len R.places[k] = if k < e then (f, g) else (h, i)) :
    IsLst R r #[a, b, c, d, e, f, g, h, i] := by
  have := length_sorted hs
  refine ⟨rfl, bnd9 (by omega), k1, k2, ?_⟩
  rw [h0]
  exact ⟨s, t, n, l⟩
theorem row_ok (ok : R.Ok) (hs : R.places.Pairwise (· < ·)) (r : Nat) :
    IsLst R r (lstRow (kindOf R) R.S.length (R.S.length + R.N.length) R.D.length R.k r) := by
  have c := kind_iff R
  have l := length_places R
  have d := D_eq ok
  have nd := nodup_sorted hs
  have ix : ∀ k (hk : k < R.places.length), R.places.idxOf R.places[k] = k := fun k hk => nd.idxOf_getElem k hk
  have mS : ∀ k (hk : k < R.places.length), R.places[k] ∈ R.S ↔ k < R.S.length := fun k hk => by rw [mem_S (List.getElem_mem hk), ix]
  have mD : ∀ k (hk : k < R.places.length), R.places[k] ∈ R.D ↔ k < R.D.length := fun k hk => by rw [mem_D (List.getElem_mem hk) ok, ix]
  have sA := (span_all R).symm
  have sS := (span_S R).symm
  have sN : R.N = span R R.S.length (R.S.length + R.N.length - R.S.length) := by rw [Nat.add_sub_cancel_left, span_N]
  have z : ∀ (x y : Nat × Nat) k, x = if k < 0 then y else x := fun _ _ _ => (if_neg (Nat.not_lt_zero _)).symm
  have gS : ∀ k (hk : k < R.places.length), k < R.S.length + R.N.length →
      (if R.places[k] ∈ R.S then (84, 32) else (36, 0)) = if k < R.S.length then (84, 32) else (36, 0) := fun k hk _ => by simp only [mS k hk]
  have gD : ∀ k (hk : k < R.places.length), k < R.S.length →
      ((if R.places[k] ∈ R.D then 60 else 12), 32) = if k < R.D.length then (60, 32) else (12, 32) := fun k hk _ => by
    simp only [mD k hk]; split <;> rfl
  unfold lstRow
  by_cases p : R.pk
  · have e : R.lst r = R.lstP r := if_pos p
    rw [if_pos (c.2.2.1.2 p)]
    unfold Par.lstP at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sA sS ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sA sS ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) d.2.2 rfl rfl fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) d.2.2 rfl rfl fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sA sS ⟨by omega, rfl, trivial⟩ gS
    rename_i x1; rw [if_neg x1] at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sA sS ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    exact lst_none e
  have e := (Par.lst.eq_1 R r).trans (if_neg p)
  rw [if_neg fun x => p (c.2.2.1.1 x)]
  split
  · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sA sA ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
  rename_i x1; rw [if_neg x1] at e
  by_cases q : R.kind = .reshare
  · rw [if_pos q] at e
    rw [if_pos (c.2.1.2 q)]
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sS sA ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    split
    · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sA sN ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
    rename_i x1; rw [if_neg x1] at e
    exact lst_none e
  rw [if_neg q] at e
  rw [if_neg fun x => q (c.2.1.1 x)]
  split
  · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) d.2.2 rfl rfl fun k _ _ => z _ _ k
  rename_i x1; rw [if_neg x1] at e
  split
  · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) d.2.2 rfl rfl fun k _ _ => z _ _ k
  rename_i x1; rw [if_neg x1] at e
  split
  · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sS sS ⟨by omega, rfl, trivial⟩ gD
  rename_i x1; rw [if_neg x1] at e
  split
  · next x => exact lst_some (e.trans (if_pos x)) hs (by omega) (by omega) (by omega) sS sS ⟨by omega, rfl, trivial⟩ fun k _ _ => z _ _ k
  rename_i x1; rw [if_neg x1] at e
  exact lst_none e
end Pl
theorem j_lst.spec (li hd : Vec) (r : Nat) (hl : li.size = 9) (h : Params R i hd) (ok : R.Ok) (hs : R.places.Pairwise (· < ·)) :
    j_lst.Does O [r] [li, hd] fun _ out => IsLst R r (out 0) := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have d := (D_eq ok).2.1
  suffices j_lst.Does O [r] [li, hd] fun _ out => out 0 = lstRow (kindOf R) R.S.length (R.S.length + R.N.length) R.D.length R.k r from
    this.mono fun _ out e => e ▸ row_ok ok hs r
  vc_start
  vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | (unfold lstRow; grind)
end Threshold.JPf
