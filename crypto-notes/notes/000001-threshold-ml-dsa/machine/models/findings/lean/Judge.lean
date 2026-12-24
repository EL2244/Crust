import Model
namespace Moulin.Ident
open Classical

variable {N : Nat}

theorem card_agree_off {F : Type} (Y : PSet N) (p w : Fin N → F) :
    card (agree Y p w) + card (off Y p w) = card Y := by
  have h1 := card_lin2 (agree Y p w) (off Y p w) Y emp (fun x => by
    simp only [agree, off, emp]; cases Y x <;> cases decide (p x = w x) <;> simp)
  have h2 := card_lin2 Y emp (agree Y p w) (off Y p w) (fun x => by
    simp only [agree, off, emp]; cases Y x <;> cases decide (p x = w x) <;> simp)
  simp at h1 h2; omega

theorem card_diff_add {a b : PSet N} (h : Sub b a) : card (diff a b) + card b = card a := by
  have h1 := card_lin2 (diff a b) b a emp (fun x => by
    have := h x
    simp only [diff, emp]; cases ha : a x <;> cases hb : b x <;> simp_all)
  have h2 := card_lin2 a emp (diff a b) b (fun x => by
    simp only [diff, emp]; cases ha : a x <;> cases hb : b x <;> simp)
  simp at h1 h2; omega

theorem matching_restrict {M : List (Pair N)} (h : Matching M) (O) : Matching (restrict M O) :=
  List.Pairwise.sublist List.filter_sublist h

theorem corrupt_in_Y {W C Id : PSet N} {M : List (Pair N)} (hM : Matching M)
    (hC : ∀ p ∈ M, meets C p = true) (hId : Sub Id C) :
    card (inter (ySet W M Id) C) + card Id + (aside M Id).length ≤ card C := by
  have h1 := matching_count (matching_restrict hM Id) C Id
    (fun p hp => hC p (mem_restrict.1 hp).1) (fun p hp => (mem_restrict.1 hp).2)
  have h2 := card_diff_add hId
  have h3 : card (inter (ySet W M Id) C) ≤ card (diff (diff C Id) (ends (restrict M Id))) :=
    card_mono (fun x => by
      simp only [inter, ySet, diff, aside]
      cases W x <;> cases C x <;> cases Id x <;> cases ends (restrict M Id) x <;> simp)
  simp only [aside]; omega

theorem passes_true {f} (L : Shares N f) {W C Id : PSet N} {M : List (Pair N)} (hM : Matching M)
    (hC : ∀ p ∈ M, meets C p = true) (hId : Sub Id C) (hf : card C ≤ f)
    {w p q : Fin N → L.F} (hq : L.code.cw q) (hqw : ∀ i, diff W C i = true → q i = w i)
    (hp : Passes L W M Id w p) : p = q := by
  have h1 := corrupt_in_Y (W := W) hM hC hId
  have h2 := hp.2
  have h3 := card_lin2 (agree (ySet W M Id) p w) emp (inter (ySet W M Id) C)
    (fun i => decide (p i = q i)) (fun x => by
      have := hqw x
      simp only [agree, inter, emp, ySet, diff] at this ⊢
      by_cases e : p x = w x
      · cases hW : W x <;> cases hC : C x <;> cases Id x <;> cases ends (aside M Id) x <;> simp_all
      · simp [e])
  simp only [card_emp] at h3
  exact L.code.mds p q hp.1.1 hq (by omega)

theorem judge_sub {f} {L : Shares N f} {W M} {Id Id' : PSet N} {r} (h : Judge L W M Id Id' r) :
    Sub Id Id' ∧ ∀ x, Id' x = true → Id x = true ∨ W x = true := by
  induction h with
  | nothing => exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
  | isOpen => exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
  | grow Id w p Id' r _ _ _ ih =>
    refine ⟨fun x hx => ih.1 x (by simp [union, hx]), fun x hx => ?_⟩
    rcases ih.2 x hx with h | h
    · simp only [union, off, diff, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1.1
    · exact Or.inr h

theorem FirstMisfit.mem {f} {L : Shares N f} {U w} (h : FirstMisfit L U w) : w ∈ L.words := by
  obtain ⟨pre, post, e, _⟩ := h; rw [e]; simp

theorem FirstMisfit.notFit {f} {L : Shares N f} {U w} (h : FirstMisfit L U w) : ¬ Fit L.code U w := by
  obtain ⟨pre, post, _, _, h⟩ := h; exact h

theorem judge_sound {f} {L : Shares N f} {W C : PSet N} {M : List (Pair N)} (hM : Matching M)
    (hC : ∀ p ∈ M, meets C p = true) (hf : card C ≤ f)
    (hw : ∀ w ∈ L.words, Fit L.code (diff W C) w)
    {Id Id' : PSet N} {r} (h : Judge L W M Id Id' r) (hId : Sub Id C) : Sub Id' C := by
  induction h with
  | nothing => exact hId
  | isOpen => exact hId
  | grow Id w p Id' r h1 h2 _ ih =>
    apply ih
    obtain ⟨q, hq, hqw⟩ := hw w h1.mem
    have e := passes_true L hM hC hId hf hq hqw h2
    subst e
    intro x hx
    simp only [union, off, diff, Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with hx | hx
    · exact hId x hx
    · cases hCx : C x
      · have := hqw x (by simp [diff, hx.1.1, hCx])
        simp [this] at hx
      · rfl

theorem off_nonempty {F : Type} {f} {K : Code N F f} {U : PSet N} {w p : Fin N → F}
    (hp : K.cw p) (h : ¬ Fit K U w) : ∃ x, off U p w x = true := by
  apply Classical.byContradiction
  intro hn
  apply h
  refine ⟨p, hp, fun i hi => ?_⟩
  apply Classical.byContradiction
  intro hne
  exact hn ⟨i, by simp [off, hi, hne]⟩

theorem judge_first {f} {L : Shares N f} {W M} {Id Id' : PSet N} {r} (h : Judge L W M Id Id' r)
    (hg : ¬ Grew Id Id') :
    Id' = Id ∧ ((r = none ∧ ∀ w ∈ L.words, Fit L.code (diff W Id) w) ∨
      ∃ w, r = some w ∧ FirstMisfit L (diff W Id) w ∧ ¬ ∃ p, Passes L W M Id w p) := by
  cases h with
  | nothing _ h => exact ⟨rfl, Or.inl ⟨rfl, h⟩⟩
  | isOpen _ w h1 h2 => exact ⟨rfl, Or.inr ⟨w, rfl, h1, h2⟩⟩
  | grow _ w p _ _ h1 h2 h3 =>
    exfalso; apply hg
    obtain ⟨x, hx⟩ := off_nonempty h2.1.1 h1.notFit
    refine ⟨x, (judge_sub h3).1 x (by simp [union, hx]), ?_⟩
    simp only [off, diff, Bool.and_eq_true] at hx
    simpa using hx.1.2

theorem exists_firstMisfit {f} (L : Shares N f) (U : PSet N) :
    (∀ w ∈ L.words, Fit L.code U w) ∨ ∃ w, FirstMisfit L U w := by
  have : ∀ ws : List (Fin N → L.F), (∀ w ∈ ws, Fit L.code U w) ∨
      ∃ w pre post, ws = pre ++ w :: post ∧ (∀ v ∈ pre, Fit L.code U v) ∧ ¬ Fit L.code U w := by
    intro ws
    induction ws with
    | nil => simp
    | cons v ws ih =>
      by_cases hv : Fit L.code U v
      · rcases ih with h | ⟨w, pre, post, e, h1, h2⟩
        · left; intro w hw; rcases List.mem_cons.1 hw with e | e
          · exact e ▸ hv
          · exact h w e
        · right; refine ⟨w, v :: pre, post, by simp [e], ?_, h2⟩
          intro u hu; rcases List.mem_cons.1 hu with e | e
          · exact e ▸ hv
          · exact h1 u e
      · right; exact ⟨v, [], ws, rfl, by simp, hv⟩
  rcases this L.words with h | ⟨w, pre, post, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, pre, post, h⟩

theorem judge_total {f} (L : Shares N f) (W : PSet N) (M) (Id : PSet N) :
    ∃ Id' r, Judge L W M Id Id' r := by
  generalize hn : card (diff W Id) = n
  induction n using Nat.strongRecOn generalizing Id with
  | _ n ih =>
    rcases exists_firstMisfit L (diff W Id) with h | ⟨w, h⟩
    · exact ⟨Id, none, Judge.nothing Id h⟩
    · by_cases hp : ∃ p, Passes L W M Id w p
      · obtain ⟨p, hp⟩ := hp
        obtain ⟨x, hx⟩ := off_nonempty hp.1.1 h.notFit
        have hlt : card (diff W (union Id (off (diff W Id) p w))) + 1 ≤ card (diff W Id) :=
          card_lt_of_sub (fun y => by
            simp only [diff, union]; cases W y <;> cases Id y <;> simp) x
            (by simp only [off, Bool.and_eq_true] at hx; exact hx.1) (by simp [diff, union, hx])
        obtain ⟨Id', r, hj⟩ := ih _ (by omega) (union Id (off (diff W Id) p w)) rfl
        exact ⟨Id', r, Judge.grow Id w p Id' r h hp hj⟩
      · exact ⟨Id, some w, Judge.isOpen Id w h hp⟩

theorem passes_of_counts {f} (L : Shares N f) {W C Id : PSet N} {M : List (Pair N)} (hM : Matching M)
    (hC : ∀ p ∈ M, meets C p = true) (hId : Sub Id C) (hf : card C ≤ f)
    {w q : Fin N → L.F} (hq : L.code.cw q) (hqw : ∀ i, diff W C i = true → q i = w i)
    (H : 2 * f + 1 ≤ card (diff (ySet W M Id) C) + (aside M Id).length ∨
      (2 * f + 1 ≤ card (ySet W M Id) + (aside M Id).length ∧ f ≤ 2 * card Id)) :
    Passes L W M Id w q := by
  have h1 := corrupt_in_Y (W := W) hM hC hId
  have h2 := card_agree_off (ySet W M Id) q w
  have h3 : card (off (ySet W M Id) q w) ≤ card (inter (ySet W M Id) C) :=
    card_mono (fun x => by
      have := hqw x
      simp only [off, inter, ySet, diff] at this ⊢
      cases hW : W x <;> cases hC : C x <;> cases Id x <;> cases ends (aside M Id) x <;> simp_all)
  have h4 : card (diff (ySet W M Id) C) + card (inter (ySet W M Id) C) ≤ card (ySet W M Id) := by
    have := card_lin2 (diff (ySet W M Id) C) (inter (ySet W M Id) C) (ySet W M Id) emp (fun x => by
      simp only [diff, inter, emp]; cases ySet W M Id x <;> cases C x <;> simp)
    simpa using this
  refine ⟨⟨hq, ?_, ?_⟩, ?_⟩ <;> omega

theorem never_passes_at_2f1 {f} (L : Shares N f) {W : PSet N} (hW : card W = 2 * f + 1)
    {w p : Fin N → L.F} (hw : ¬ Fit L.code W w) : ¬ Passes L W [] emp w p := by
  intro hp
  have e : ySet W [] emp = W := by funext x; simp [ySet, aside, restrict, diff, emp]
  have h2 := hp.2
  obtain ⟨x, hx⟩ := off_nonempty hp.1.1 hw
  have h3 := card_pos_iff.2 ⟨x, hx⟩
  have h4 := card_agree_off W p w
  rw [e] at h2
  simp [aside, restrict] at h2
  omega

end Moulin.Ident
