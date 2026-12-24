import Refine.MoulinMajorityFull.Proof.PackedProgReadyAtValue
import Refine.MoulinMajorityFull.Proof.PackedProgReadyMixed
open Common Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {mw ms : Prog} {c : moulin_majority_full.packed.program.Packed}

theorem flatMap_pw {α β δ : Type} : ∀ (l1 : List α) (l2 : List β) (F : α → List δ) (G' : β → List δ),
    l1.length = l2.length → (∀ g (h1 : g < l1.length) (h2 : g < l2.length), F l1[g] = G' l2[g]) →
    l1.flatMap F = l2.flatMap G'
  | [], [], _, _, _, _ => rfl
  | a :: l1, b :: l2, F, G', hl, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0]
    congr 1
    exact flatMap_pw l1 l2 F G' (by simpa using hl) fun g h1 h2 => h (g + 1) (by simpa using h1) (by simpa using h2)
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

theorem Is.value_get (h : Is c t seat keeps V vq cov γ 12 mw ms) (y : ℕ → Fp) {s i : ℕ} (hsn : s < c.reveals.val.length)
    (hi : i < (viewOf c mw y).values s) :
    (valuesTo t 12)[before (viewOf c mw y).values s + i]? =
      some ((roundAt t (before (viewOf c mw y).values s)).1, (roundAt t (before (viewOf c mw y).values s)).2 + i) := by
  obtain ⟨W, hW⟩ : ∃ W, viewOf c mw y = W := ⟨_, rfl⟩
  rw [hW] at hi ⊢
  obtain ⟨p, hpdef⟩ : ∃ p, before W.values s = p := ⟨_, rfl⟩
  rw [hpdef]
  have hWs : W.shows = c.reveals.val.length := by rw [← hW]; rfl
  have hWv : ∀ s', W.values s' = ((c.reveals.val[s']?).map fun sh => sh.covers.val.length).getD 0 := by
    intro s'; rw [← hW]; rfl
  have hplaced : (placed 0 c.reveals.val)[s]? = some (p, c.reveals.val[s]) := by
    rw [placed_get 0 _ hsn, Nat.zero_add, ← hpdef]
    congr 2
    exact congrArg (before · s) (funext fun s' => (hWv s').symm)
  have hwithin := h.within _ (List.mem_of_getElem? hplaced)
  have hlenv : W.values s = (c.reveals.val[s]).covers.val.length := by rw [hWv, List.getElem?_eq_getElem hsn]; rfl
  simp only at hwithin
  rw [← hlenv] at hwithin
  have htot : p + i < placesTo t 12 := by
    have h1 := h.count_values y
    rw [hW, blocks_length, ← placesTo_eq] at h1
    have h2 := before_mono W.values (show s + 1 ≤ W.shows by rw [hWs]; omega)
    rw [before_succ, hpdef] at h2
    omega
  obtain ⟨he3, he11, hj0, hp⟩ := roundAt_spec (t := t) (show p < placesTo t 12 by omega)
  conv_lhs => rw [hp, Nat.add_assoc]
  exact valuesTo_get he3 he11 (by omega)

theorem ValueAt.mixes {W : View} {s i e j0 : ℕ} {full : Bool} (hv : ValueAt W t V γ s i e j0 full) (k : ℕ) :
    (W.cl k s i).map (fun y => (y.kind, if y.kind = .mixed then y.out else 0)) = mixAt t V e (j0 + i) := by
  have hk := hv.kinds k
  have hm := hv.mixed k
  unfold mixAt
  by_cases e3 : e = 3
  · rw [if_pos e3] at hk ⊢
    obtain ⟨y1, y2, hcl⟩ : ∃ y1 y2, W.cl k s i = [y1, y2] := by
      match hc : W.cl k s i, hk with
      | [y1, y2], _ => exact ⟨y1, y2, rfl⟩
      | [], h' => simp at h'
      | [_], h' => simp at h'
      | _ :: _ :: _ :: _, h' => simp at h'
    rw [hcl] at hk
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk
    simp [hcl, hk.1, hk.2]
  · rw [if_neg e3] at hk ⊢
    obtain ⟨y, hcl⟩ : ∃ y, W.cl k s i = [y] := by
      match hc : W.cl k s i, hk with
      | [y], _ => exact ⟨y, rfl⟩
      | [], h' => simp at h'
      | _ :: _ :: _, h' => simp at h'
    rw [hcl] at hk hm
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk
    simp only [hcl, List.map_cons, List.map_nil, List.cons.injEq, and_true, hk, Prod.mk.injEq, true_and]
    by_cases hmx : kindOf t e (j0 + i) = .Mixed
    · have := hm y (by simp) (by rw [hk, hmx]; rfl)
      simp [hmx, kdOf, this.2.2]
    · have hne : kdOf (kindOf t e (j0 + i)) ≠ .mixed := by
        intro h'; exact hmx (kdOf_inj (by rw [h']; rfl))
      simp [hmx, hne]

theorem Is.readsCheck (ht : Ok t) (h : Is c t seat keeps V vq cov γ 12 mw ms) (hl : mw.count = mw.landed)
    (hs : seat = true) (y : ℕ → Fp) : Reads (viewOf c mw (mw.path y)) t V (checked t γ) keeps := by
  have hpw : ∀ {δ : Type} (F : ℕ × ℕ → List δ) (G' : ℕ × ℕ → List δ),
      (∀ s i, s < c.reveals.val.length → i < (viewOf c mw (mw.path y)).values s →
        ValueAt (viewOf c mw (mw.path y)) t V γ s i (roundAt t (before (viewOf c mw (mw.path y)).values s)).1
          (roundAt t (before (viewOf c mw (mw.path y)).values s)).2 keeps →
        F (s, i) = G' ((roundAt t (before (viewOf c mw (mw.path y)).values s)).1,
          (roundAt t (before (viewOf c mw (mw.path y)).values s)).2 + i)) →
      (blocks (viewOf c mw (mw.path y)).shows (viewOf c mw (mw.path y)).values).flatMap F = (valuesTo t 12).flatMap G' := by
    intro δ F G' hFG
    apply flatMap_pw _ _ _ _ (h.count_values _)
    intro g h1 h2
    obtain ⟨s, i, hs', hi, rfl⟩ := blocks_cover h1
    have hsn : s < c.reveals.val.length := by simpa [viewOf] using hs'
    have hb := blocks_get hs' hi
    have hv := h.value_get (mw.path y) hsn hi
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hb
    rw [List.getElem?_eq_getElem h2, Option.some.injEq] at hv
    rw [hb, hv]
    exact hFG s i hsn hi (h.valueAt ht hl hs y hsn hi)
  have hk0 : 0 < t.slots := Nat.pos_of_ne_zero h.round.2.2
  obtain ⟨A, R, hA, hR, hAl, hsplit⟩ := mixAt_split (t := t) V
  have hmk : ((viewOf c mw (mw.path y)).flat t.slots).map (fun y => (y.kind, if y.kind = .mixed then y.out else 0)) =
      A ++ (List.range (polysPerVector t)).map (fun p => (Kd.mixed, MoulinMajority.read V (mixed t p))) ++ R := by
    rw [← hsplit, flat_blocks, List.map_flatMap]
    exact hpw _ _ fun s i _ _ hv => hv.mixes t.slots
  have hat : ∀ j (hj : j < ((viewOf c mw (mw.path y)).flat t.slots).length),
      (((viewOf c mw (mw.path y)).flat t.slots)[j].kind, if ((viewOf c mw (mw.path y)).flat t.slots)[j].kind = .mixed then
        ((viewOf c mw (mw.path y)).flat t.slots)[j].out else 0) =
      (A ++ (List.range (polysPerVector t)).map (fun p => (Kd.mixed, MoulinMajority.read V (mixed t p))) ++ R)[j]'(by
        rw [← hmk]; simpa using hj) := by
    intro j hj
    have := congrArg (fun l => l[j]?) hmk
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by rw [← hmk]; simpa using hj), Option.some.injEq] at this
    exact this
  refine ⟨?_, fun hk => ?_, fun j hj => ?_, fun j hj hmx => ?_⟩
  · rw [flat_blocks, checked_eq ht γ, List.map_flatMap, List.map_flatMap]
    exact hpw _ _ fun s i _ _ hv => hv.base ht t.slots
  · rw [flat_blocks, checked_eq ht γ, List.map_flatMap, List.map_flatMap]
    exact hpw _ _ fun s i _ _ hv => (hk ▸ hv).low ht hk0
  · have e := congrArg Prod.fst (hat j hj)
    simp only at e
    rw [e, (mixed_index hA hR j (by rw [← hmk]; simpa using hj)).1, hAl]
  · have e := hat j hj
    have hi := (mixed_index hA hR j (by rw [← hmk]; simpa using hj)).2
    rw [← congrArg Prod.fst e] at hi
    have := congrArg Prod.snd e
    simp only [hmx, if_true] at this
    rw [this, hi hmx, hAl]
end Refine.MoulinMajorityFull.Packed
