import LargeFew.Proof.Wire.Fresh.Streams

/-! # Each message reads the cells of its own positions, and keys that are read once are fresh -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly Finset Function Classical
open Common.LowBits (fixed_bind fixed_pure fixed_map)
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Outer R) {C : Finset p.Helper} {C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {v : View p}

theorem law_none (h : Full R) {α : Type} (q : OnBits R α) (T : Bits R) : lawOf (q.via (pin (fun z => (fun _ : Sort' => False) z.1) h)) T = (fixed h q).map (·, T) :=
  via_none _ h q T
theorem late_le (ok : Fine R C Cs C') {D} (fr : Sum.Always C Cs k D {}) : run g C Cs (code₂ g C Cs) D ≤ run g C Cs (code₃ g C Cs) D := by
  refine run_le_of_pin g (fun _ => False) (fun _ => False) fun h => boards_le g (fun _ _ _ _ _ => True) ?_ (fun _ _ _ _ _ _ _ _ _ _ _ e => e) ?_ ?_ trivial fr
  · intro B a x J Ω done _ _ T T' _ gd al e
    simp only [Code.via, law_none, code₂, code₃, three, fixed_map, fixed_bind, fixed_one, fixed_many, fixed_pure, PMF.pure_bind, PMF.pure_map]
    exact .pure ⟨rfl, trivial⟩
  · intro B j v y d J m m' T T' _ gd al hJ e
    have sd := al.2.2.1; have fit := (gd.jobs _ J hJ).1
    simp only [Code.via, law_none, code₂, code₃, three, fixed_map, fixed_bind, fixed_one, fixed_many, fixed_pure, fixed_guardsFor, fixed_guardsAt, PMF.pure_bind,
      PMF.pure_map]
    refine .pure ⟨?_, trivial⟩
    rw [terms_eq (_ - _), map_sub, ← terms_eq, ← terms_eq, terms_held ok sd fit]
    refine only_mix (fun i c => ?_) (fun i c => ?_) (fun o ho c => ⟨?_, fun l _ => ?_⟩) fun i c o ho b hb => ?_
    · simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, only, totals, c, true_or, if_true]; rfl
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, only, totals, c, true_or, or_true, if_true]; rfl
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, only, totals, c, ho, and_self, if_true]
      congr 2
      refine sum_congr rfl fun i _ => ?_
      by_cases q : Answers v i
      · simp only [q, or_true, if_true]; rfl
      · simp only [q, if_false]
    · simp only [terms_raw, Prod.fst_add, Prod.snd_add, Pi.add_apply, only, raw, c, ho, and_self, if_true]
      rw [add_right_comm, ← sum_add_distrib]
      refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
      split_ifs with q; swap; simp
      obtain ⟨b, w, s, -, -, hw, -, -, hk, pl⟩ := place ok sd fit (lt_positions sd (.inr (.inr q)))
      have ho' : o ∈ v.list.coin.1.signers := ho
      simp only [pl, t₃, laid, hw, ho', and_self, if_true, Pi.zero_apply, add_zero]
      rw [show kitAt v i = _ from hk]
    · simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, only, totals, c, ho, hb, and_self, or_true, if_true]; rfl
  · intro B j v i J m m' T T' gd al hJ e
    simp only [Code.via, law_none, code₂, code₃]
    exact of_maps _ fun _ => ⟨rfl, trivial⟩

theorem kitAt_inj (sd : Sound R v) {P : Fin 16 → Prop} (h : ∀ i, P i → Masks v i ∨ Opens v i ∨ Answers v i) (i j : Fin 16) (a : P i) (b : P j)
    (e : kitAt v i = kitAt v j) : i = j := Fin.ext (kit_inj sd (lt_positions sd (h i a)) (lt_positions sd (h j b)) e)
theorem via_late (F : Sort' → Prop) (h : Full R) (a : ¬ F .rows) (b : ¬ F .streams) (J j v i) (T : Bits R) :
    lawOf ((late g C Cs J j v i).via (pin (fun z => F z.1) h)) T = (fixed h (late g C Cs J j v i)).map (·, T) := by
  simp only [late, via_bind, one_out F h a, one_out F h b, pure_bind, via_pure, lawOf, lawWith_pure, fixed_bind, fixed_one, PMF.pure_bind, fixed_pure, PMF.pure_map]
variable (Cs) in
/-- A kit whose Answer is complete. -/
def Spent (B : Sum.Rec R) (κ : Name) : Prop := ∃ v, ∃ i : Fin 16, Done Cs B v ∧ Answers v i ∧ kitAt v i = κ
variable {B : Sum.Rec R} {j y d r}
theorem Spent.after {κ} (a : B.Allows C Cs k (.step j v y d)) (h : Spent Cs B κ) : Spent Cs (B.after (.step j v y d) r) κ :=
  let ⟨u, i, c, e⟩ := h; ⟨u, i, (done_step a).2 (.inl c), e⟩
theorem not_spent (gd : Good C Cs B) (a : B.Allows C Cs k (.step j v y d)) (hd : d ≠ none) {i : Fin 16} (c : Answers v i) : ¬ Spent Cs B (kitAt v i) := by
  rintro ⟨u, i', du, c', e⟩
  exact not_done a (uniq_answers (good_after gd a 0) ((done_step a).2 (.inl du)) ((done_step a).2 (.inr ⟨rfl, hd⟩)) c' c e ▸ du)
/-- Cells that are read at the Answer of their kit only. -/
theorem spent_after {s : Sort'} {ix : Fin 16 → Ix p s} {nm : Ix p s → Name} {T T' : Bits R} {w} (a : B.Allows C Cs k (.step j v y d)) (hd : d ≠ none)
    (e : ∀ z, T ⟨s, z⟩ ≠ none → Spent Cs B (nm z)) (f : Filled T (fun i : Fin 16 => Answers v i) ix w T') (n : ∀ i, nm (ix i) = kitAt v i) (z)
    (hz : T' ⟨s, z⟩ ≠ none) : Spent Cs (B.after (.step j v y d) r) (nm z) := by
  by_cases q : ∃ i : Fin 16, Answers v i ∧ z = ix i
  · obtain ⟨i, c, rfl⟩ := q; exact ⟨v, i, (done_step a).2 (.inr ⟨rfl, hd⟩), c, (n i).symm⟩
  · exact (e z (by rwa [f.2 _ fun i c e => q ⟨i, c, by simpa using e⟩] at hz)).after a
theorem got_new {s : Sort'} {ix : Fin 16 → Ix p s} {nm : Ix p s → Name} {T : Bits R} (gd : Good C Cs B) (a : B.Allows C Cs k (.step j v y d)) (hd : d ≠ none)
    (e : ∀ z, T ⟨s, z⟩ ≠ none → Spent Cs B (nm z)) (n : ∀ i, nm (ix i) = kitAt v i) (f) {i : Fin 16} (c : Answers v i) :
    got T (fun i : Fin 16 => Answers v i) ix f i = f i := by
  rw [got, if_pos c, not_not.1 fun q => not_spent gd a hd c (n i ▸ e _ q)]; rfl
theorem closeWith_congr {m J j ρ W E kk kk' f t} (e : ∀ i : Fin 16, Answers v i → kk i = kk' i) :
    only v (closeWith g C Cs m J j v ρ W E kk f t).1 = only v (closeWith g C Cs m J j v ρ W E kk' f t).1 := by
  refine only_mix (fun _ _ => rfl) (fun _ _ => rfl) (fun o _ _ => ⟨?_, fun _ _ => rfl⟩) fun i c o _ b _ => ?_
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    by_cases c : Answers v i
    · simp only [e i c]
    · simp only [c, if_false]
  · simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, e i c]
def isKey : Sort' → Prop | .key => True | _ => False
theorem keys_le {D} (fr : Sum.Always C Cs k D {}) : run g C Cs (code₄ g C Cs keyCells) D ≤ run g C Cs (code₄ g C Cs keyDraws) D := by
  refine run_le_of_pin g isKey (fun _ => False) fun h => boards_le g (fun B m m' T _ => m = m' ∧ ∀ κ, T ⟨.key, κ⟩ ≠ none → Spent Cs B κ) ?_
    (fun _ _ _ _ _ _ _ _ _ _ a e => ⟨e.1, fun κ n => (e.2 κ n).after a⟩) ?_ ?_ ⟨rfl, fun _ n => (n rfl).elim⟩ fr
  · intro B a x J Ω done _ _ T T' _ gd al e
    simp only [Code.via, code₄, via_map, one_out isKey h (k := .rows) id, one_out (fun _ => False) h (k := .rows) id, map_pure, lawOf, lawWith_pure]
    exact .pure ⟨rfl, e⟩
  · rintro B j v y d J m _ T T' _ gd al hJ ⟨rfl, e⟩
    obtain ⟨fill, law, fl⟩ := many_law .key (fun i : Fin 16 => Answers v i) (kitAt v) (kitAt_inj al.2.2.1 fun _ c => .inr (.inr c)) T
    simp only [Code.via, code₄, keyCells, keyDraws, via_map, via_bind, via_sample, one_out isKey h (k := .rows) id, one_out (fun _ => False) h (k := .rows) id,
      many_in isKey h (k := .key) trivial, pure_bind, lawOf, lawWith_seq, law, lawWith_sample, _root_.Common.lawWith_map, PMF.bind_map, PMF.map_comp]
    refine cbind (couple_equiv (Equiv.refl _)) ?_
    rintro f f' q
    obtain rfl : f' = f := q
    refine cbind (.refl _) ?_; rintro W _ rfl
    refine cbind (.refl _) ?_; rintro E _ rfl
    refine cbind (.refl _) ?_; rintro β _ rfl
    exact of_maps _ fun t => ⟨closeWith_congr g fun i c => got_new (s := .key) (nm := id) gd al nofun e (fun _ => rfl) f' c, rfl,
      spent_after (s := .key) (nm := id) al nofun e (fl f') fun _ => rfl⟩
  · intro B j v i J m m' T T' gd al hJ e
    simp only [Code.via, code₄, via_late g isKey h id id, via_late g (fun _ => False) h id id]
    exact of_maps _ fun _ => ⟨rfl, e⟩

end LargeFew.Wire.Fresh
