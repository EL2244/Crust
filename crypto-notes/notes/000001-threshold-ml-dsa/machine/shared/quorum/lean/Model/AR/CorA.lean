import Model.AR.FaceX
import Model.PF.Prod
/-! Corruptions in the lazy runs. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
attribute [local irreducible] unifT
variable {R R' R'' : Par} {ω ω' ω'' d : Om} {p p' p'' : Pin} {t t' t'' : RunSt} {i : Id}

theorem has_merge {e v} (a : Pinned p e) (h : Has e ω v) : Has e (p.merge ω d) v := by
  cases e <;> intro n <;> simp only [Pin.merge, Pinned] at a ⊢ <;> rw [if_pos a] <;> exact h n
theorem pinned_add {e} (a : Pinned p e) : Pinned (p.add i) e := by
  cases e <;> simp only [Pin.add, Pinned] at a ⊢ <;> rw [a] <;> rfl
theorem addC_false {j} (h : (R.addC i).C j = false) : j ≠ i ∧ R.C j = false := by
  by_cases e : j = i
  · subst e; simp [Par.addC, upd] at h
  · simpa [Par.addC, upd, e] using h
theorem addC_ne {j} (e : j ≠ i) : (R.addC i).C j = R.C j := by simp [Par.addC, upd, e]
theorem mix_freeze {F : Type} [Field F] {C : Id → Bool} {al al' : Id → Alt} {j : Id} (ne : j ≠ i) (u u' : Ix → F)
    (kn : Lab → Id → Id → Nat → F) (h : ∀ l a b n, a = j ∨ b = j → u' (.inl (), l, a, b, n) = u (.inl (), l, a, b, n)) :
    mix (upd C i true) (fun _ => true) al' j u' (fun l a b n => if a = i ∨ b = i then mix C (fun _ => true) al j u' kn l a b n else kn l a b n) =
      mix C (fun _ => true) al j u kn := by
  funext l a b n
  have rd : a = j ∨ b = j → rdS u' (.inl ()) l a b n = rdS u (.inl ()) l a b n := fun q => by
    unfold rdS; split
    · exact h _ _ _ _ q
    · rfl
  unfold mix
  by_cases ea : a = j
  · subst ea
    by_cases eb : b = i
    · subst eb; simp [upd, rd]
    · simp [upd, eb, ne, rd]
  · by_cases eb : b = j
    · subst eb
      by_cases ei : a = i
      · subst ei; simp [upd, rd, ea]
      · simp [upd, ea, ei, ne, rd]
    · simp [ea, eb]
theorem exp_one : Exp R (R.addC i) ω (p.merge ω d) p (p.add i) t (AD.release R.C (p.merge ω d) t i) where
  s y := ⟨fun h => by simp [Pin.add, h], fun h a b => by simpa [Pin.add, (addC_false a).1, (addC_false b).1] using h⟩
  b j h := by simp [Pin.add, (addC_false h).1]
  has _ _ := has_merge
  out j a b := by
    have : j = i := Classical.byContradiction fun e => by rw [addC_ne e, b] at a; cases a
    simp [AD.release, this]
  old j h := by simp [AD.release, h]
  tags g m h := List.mem_filter.2 ⟨m, decide_eq_true (addC_false h).1⟩
  stay j h := by
    have ne := (addC_false h).1
    refine ⟨by simp [AD.release, upd, ne], by simp [AD.release, upd, ne], by simp [AD.release, ne], fun J e lk rd => ?_⟩
    refine ⟨AD.freeze R.C (p.merge ω d) i j J, by simp [AD.release, ne, e], rfl, rfl, ?_, fun b => ?_⟩
    · obtain ⟨l0, kn, ky⟩ := J
      dsimp only at lk; subst lk
      have q : ∀ l a b, a = j ∨ b = j → p.s (.inl (), l, a, b) = true := fun l a b o => rd _ ⟨o, rfl⟩
      simp only [view, AD.freeze, Par.addC, Strm.mk.injEq]
      exact ⟨mix_freeze ne _ _ _ fun l a b n o => by simp only [Pin.merge, q l a b o, if_true],
        mix_freeze ne _ _ _ fun l a b n o => by simp only [Pin.merge, q l a b o, if_true]⟩
    · funext a n k; simp only [view, Pin.merge, b, if_true]
theorem Exp.refl : Exp R R ω ω p p t t :=
  ⟨fun _ => ⟨id, fun h _ _ => h⟩, fun _ _ => rfl, fun _ _ _ h => h, fun _ a b => (by rw [a] at b; cases b), fun _ h => h, fun _ h _ => h,
    fun _ _ => ⟨rfl, rfl, .rfl, fun J e _ _ => ⟨J, e, rfl, rfl, rfl, fun _ => rfl⟩⟩⟩
theorem Exp.trans (a : Exp R R' ω ω' p p' t t') (b : Exp R' R'' ω' ω'' p' p'' t' t'') (m : ∀ j, R''.C j = false → R'.C j = false)
    (pin : ∀ e, Pinned p e → Pinned p' e) : Exp R R'' ω ω'' p p'' t t'' where
  s y := ⟨fun h => (b.s y).1 ((a.s y).1 h), fun h u v => (a.s y).2 ((b.s y).2 h u v) (m _ u) (m _ v)⟩
  b j h := (b.b j h).trans (a.b j (m j h))
  has e v q h := b.has e v (pin e q) (a.has e v q h)
  out j u v := by
    cases e : R'.C j
    · exact b.out j u e
    · exact b.old j (a.out j e v)
  old j h := b.old j (a.old j h)
  tags g q h := b.tags g (a.tags g q (m _ h)) h
  stay j h := by
    obtain ⟨a1, a2, a3, a4⟩ := a.stay j (m j h)
    obtain ⟨b1, b2, b3, b4⟩ := b.stay j h
    refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun J e lk rd => ?_⟩
    obtain ⟨J', e1, e2, e3, e4, e5⟩ := a4 J e lk rd
    obtain ⟨J'', f1, f2, f3, f4, f5⟩ := b4 J' e1 (e2.trans lk) fun y r => (a.s y).1 (rd y r)
    exact ⟨J'', f1, f2.trans e2, f3.trans e3, f4.trans e4, fun q => (f5 ((a.b j (m j h)).trans q)).trans (e5 q)⟩
theorem has_shows {e v} (h : Has e ω v) (hon : ∀ a ∈ e.ends, R.C a = false) (m : i ∈ e.ends) (f : AD.far R i = false) :
    Has e (AD.shows R i ω) v := by
  unfold AD.shows; rw [f]
  cases e <;> intro n <;> simp only [Sl.ends, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hon m
  · rename_i k l a b
    have : AD.touches R.C i (k, l, a, b, n) = true := by rcases m with rfl | rfl <;> simp [AD.touches, hon.1, hon.2]
    exact (if_pos this).trans (h n)
  · rename_i k l a b
    have : AD.touches R.C i (k, l, a, b, n) = true := by rcases m with rfl | rfl <;> simp [AD.touches, hon.1, hon.2]
    exact (if_pos this).trans (h n)
  · exact (if_pos m.symm).trans (h n)

/-- Run n after the corruptions pl. -/
theorem expo_run : ∀ (pl : List (Nat × Id)) (es : List LSt) (r : List Om × List LSt), (expoAll pl es).Supp r →
    r.2.length = es.length ∧ (∀ n : Nat, (∀ j, (n, j) ∉ pl) → r.2[n]? = es[n]?) ∧
    ∀ (n : Nat) R ω p t, es[n]? = some (some (R, ω, p, t)) →
      (∃ ω' p' t', r.2[n]? = some (some ({ R with C := fun j => R.C j || decide ((n, j) ∈ pl) }, ω', p', t')) ∧
        Exp R { R with C := fun j => R.C j || decide ((n, j) ∈ pl) } ω ω' p p' t t') ∧
      ∀ e v j, Pinned p e → Has e ω v → (∀ a ∈ e.ends, R.C a = false ∧ ((n, a) ∈ pl → a = j)) → j ∈ e.ends → (n, j) ∈ pl →
        AD.far R j = false → Has e ((look (pl.zip r.1) (n, j)).getD zeroOm) v
  | [], es, r, h => by
    rw [supp_pure h]
    refine ⟨rfl, fun _ _ => rfl, fun n R ω p t e => ⟨⟨ω, p, t, ?_⟩, fun _ _ _ _ _ _ _ m => nomatch m⟩⟩
    simp only [List.not_mem_nil, decide_false, Bool.or_false]
    exact ⟨e, .refl⟩
  | (a, i) :: l, es, r, h => by
    unfold expoAll at h
    split at h
    case h_2 => obtain ⟨_, h, _⟩ := h; cases h
    rename_i e0 he
    obtain ⟨u, hu, h⟩ := supp_bind h
    obtain ⟨w, hw, rfl⟩ := supp_map h
    obtain ⟨h1, h2, h3⟩ := expo_run l _ w hw
    dsimp only at he h1 h2 h3 hu ⊢
    have lt : a < es.length := (List.getElem?_eq_some_iff.1 he).1
    refine ⟨by rw [h1, List.length_set], fun n q => ?_, fun n R ω p t e => ?_⟩
    · rw [h2 n fun j m => q j (List.mem_cons_of_mem _ m), List.getElem?_set_ne fun z : a = n => q i (z ▸ List.mem_cons_self)]
    · by_cases z : a = n
      · subst z
        rw [e] at he; cases he
        obtain ⟨d, -, rfl⟩ := supp_map hu
        obtain ⟨⟨ω', p', t', g1, g2⟩, g3⟩ := h3 a _ _ _ _ (List.getElem?_set_self lt)
        have ec : (fun j => (R.addC i).C j || decide ((a, j) ∈ l)) = fun j => R.C j || decide ((a, j) ∈ (a, i) :: l) := by
          funext j; by_cases q : j = i <;> simp [Par.addC, upd, q]
        refine ⟨⟨ω', p', t', by rw [g1, ec]; rfl, ?_⟩, fun e v j b1 b2 b3 b4 b5 b6 => ?_⟩
        · have := exp_one.trans g2 (fun j q => (Bool.or_eq_false_iff.1 q).1) fun _ => pinned_add
          rw [ec] at this; exact this
        · by_cases q : i = j
          · subst q
            simp only [List.zip_cons_cons, look, if_true, Option.getD_some]
            exact has_shows (has_merge b1 b2) (fun a m => (b3 a m).1) b4 b6
          · have ne : (a, i) ≠ (a, j) := fun y => q (Prod.mk.inj y).2
            simp only [List.zip_cons_cons, look, if_neg ne]
            refine g3 e v j (pinned_add b1) (has_merge b1 b2) (fun k m => ⟨?_, fun y => (b3 k m).2 (List.mem_cons_of_mem _ y)⟩) b4
              ((List.mem_cons.1 b5).resolve_left ne.symm) b6
            rw [addC_ne fun y => q (y.symm.trans ((b3 k m).2 (y ▸ List.mem_cons_self)))]; exact (b3 k m).1
      · obtain ⟨g1, g3⟩ := h3 n R ω p t (by rw [List.getElem?_set_ne z]; exact e)
        have mem : ∀ j, (n, j) ∈ (a, i) :: l ↔ (n, j) ∈ l := fun j => by simp [Ne.symm z]
        simp only [mem]
        refine ⟨g1, fun e v j b1 b2 b3 b4 b5 b6 => ?_⟩
        have ne : (a, i) ≠ (n, j) := fun y => z (Prod.mk.inj y).1
        simp only [List.zip_cons_cons, look, if_neg ne]
        exact g3 e v j b1 b2 b3 b4 b5 b6
theorem expo_mass : ∀ (pl : List (Nat × Id)) (es : List LSt), (∀ a ∈ pl, ∃ v, es[a.1]? = some (some v)) → (expoAll pl es).mass = 1
  | [], _, _ => E_pure _ _
  | a :: l, es, h => by
    obtain ⟨⟨R, ω, p, t⟩, e⟩ := h a List.mem_cons_self
    unfold expoAll; rw [e]; dsimp only [expoL]
    unfold Dist.mass; rw [E_bind, E_map]
    refine (E_congr _ fun d => ?_).trans (PF.unifT_mass (α := Om))
    rw [E_map]
    refine expo_mass l _ fun b m => ?_
    by_cases z : a.1 = b.1
    · rw [← z]; exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1⟩
    · rw [List.getElem?_set_ne z]; exact h b (List.mem_cons_of_mem _ m)
theorem look_zip_map {α β : Type} [DecidableEq α] (f : α → β) {a : α} : ∀ {l : List α}, a ∈ l → look (l.zip (l.map f)) a = some (f a)
  | b :: l, m => by
    by_cases e : b = a
    · simp [look, e]
    · simp only [List.map_cons, List.zip_cons_cons, look, if_neg e]
      exact look_zip_map f ((List.mem_cons.1 m).resolve_left (Ne.symm e))

end E2E.AR
