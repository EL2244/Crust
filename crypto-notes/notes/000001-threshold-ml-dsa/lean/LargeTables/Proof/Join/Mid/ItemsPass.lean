import LargeTables.Proof.Join.Mid.Items

/-! # Items are drawn late: the call pass -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {α : Type}

/-- Carried wires come from a first batch, which is not filled. -/
theorem given_fill {dealer} {key : KeyOnly.Key} {H : F.Home} {f : F.setting.Func} (h : Reach C C' X (star C' dealer key) (shownKey key) (H, f))
    {rid B} (a : f.records rid = some B) (c d) : givenOf (fillI C' key.2 c (f, d)) B.prog = givenOf f B.prog := by
  obtain ⟨⟨x, ex, px⟩, -⟩ := h.1.record rid B a
  obtain ⟨o, x⟩ := x
  funext ρ w j
  simp only [givenOf, Program.given]
  split
  · rfl
  · next ρ' g x' m e =>
    have : Passed f .first g := by
      rcases carried_of px e with ⟨n, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨i, k, hk⟩ := h.1.some_run a ex
        have st := h.2.items i k _ n (.inl hk.2.2)
        cases dealer with
        | false =>
          obtain ⟨-, g', o', g₂, e', b, -⟩ := (h.2.made rfl).2.2 i _ st
          cases e'; exact b.passed h.1
        | true =>
          rcases (h.2.dealt key rfl).2.2.2.2 with ⟨b, -⟩ | ⟨b, -⟩ <;> cases (b i).symm.trans st
      · exact h.second_first a ex
    have e' : (fillI C' key.2 c (f, d)).outs j g = f.outs j g := by simp only [fillI, Func.outs, madeI, sizeIn_of h this, size?, Option.elim]
    rw [e']
  · rfl
/-- The filling after a first pass. -/
theorem fillI_firstAt {f : F.setting.Func} {i n rid g B o x} (a : f.records rid = some B) (b : B.first = none) (ex : B.x = .inl (o, x))
    (fresh : ∀ o', ¬ Passed f o' g) (s c d out) : fillI C' s c (firstAt f i n rid g B out, d) = firstAt (fillI C' s c (f, d)) i n rid g B
      ((size? o).elim out fun m => refill C' (setMade f g out) g (itemSlots s (setMade f g out) g m ((d g).getD (c (ix g))))) := by
  simp only [fillI]
  show _ = ({ f with passed := _, records := _, made := _ } : F.setting.Func)
  refine congrArg (fun m => ({ firstAt f i n rid g B out with made := m } : F.setting.Func)) (funext fun g' => ?_)
  by_cases e : g' = g
  · subst e
    have sz : sizeIn (Passed (firstAt f i n rid g' B out)) g' = size? o := by
      have one (o') : Passed (firstAt f i n rid g' B out) o' g' ↔ o' = o := by
        rw [passed_firstAt a b, or_iff_right (fresh o')]
        exact ⟨fun ⟨_, x', e'⟩ => by rw [ex] at e'; cases e'; rfl, fun e' => ⟨rfl, x, e' ▸ ex⟩⟩
      simp only [sizeIn]
      split
      · next e => obtain ⟨o', b', e'⟩ := e.choose_spec; rw [← (one o').1 b', e']
      · next e => cases e' : size? o with
        | none => rfl
        | some m => exact absurd ⟨m, o, (one o).2 rfl, e'⟩ e
    simp only [madeI, sz]
    simp only [firstAt, update_self]
    cases size? o with
    | none => rfl
    | some m => rfl
  · have sz : sizeIn (Passed (firstAt f i n rid g B out)) g' = sizeIn (Passed f) g' := by
      simp only [sizeIn, passed_firstAt a b, e, false_and, or_false]
    simp only [madeI, sz, update_of_ne e]
    have m : (firstAt f i n rid g B out).made g' = f.made g' := by simp only [firstAt, update_of_ne e]
    rw [m, refill_congr (f' := { made := (firstAt f i n rid g B out).made }) (f := { made := f.made }) m,
      itemSlots_congr (f' := { made := (firstAt f i n rid g B out).made }) (f := { made := f.made }) m]
theorem setKey_firstAt (key) (f : F.setting.Func) (i n rid g B out) : setKey C' key (firstAt f i n rid g B out) g =
    firstAt f i n rid g B (((setKey C' key (setMade {} g out) g).made g).getD out) := by
  have := setKey_made (C' := C') (f' := firstAt f i n rid g B out) (f := setMade {} g out) (g := g) (by simp only [firstAt, setMade, update_self]) key
  simp only [setKey, update_self] at this
  simp only [setKey, update_self, Option.getD_some, this]
  simp only [firstAt, update_idem]
theorem fillI_unread {s : Pair} {c : Cells F} {f : F.setting.Func} {d g} (h : f.made g = none) (a) :
    fillI C' s (update c (ix g) a) (f, d) = fillI C' s c (f, d) := by
  simp only [fillI]
  congr 1; funext g'
  by_cases e : g' = g
  · subst e; simp only [madeI, h, Option.map_none]
  · have : ix g' ≠ ix g := fun h => e ((Fintype.equivFin F.Dg).injective h)
    simp only [madeI, update_of_ne this]

theorem items_pass (la : LawAttempts) (lk : LawKits) (ok : Setup F X C C') {dealer} {key : KeyOnly.Key} {H : F.Home} {u : F.setting.Func × (F.Dg → Option (Items F))}
    (h : Reach C C' X (star C' dealer key) (shownKey key) (H, u.1)) (hd : ∀ g, u.2 g ≠ none → u.1.made g ≠ none) (i n e shift y) :
    Fills (cells F) (fillI C' key.2) (copyBy C C' X (setKey C' key) (.inr (.pass i n e shift y))) (engineM C C' X key (.inr (.pass i n e shift y))) u := by
  obtain ⟨f, d⟩ := u
  have made {o g} (a : Passed f o g) : f.made g ≠ none := Option.isSome_iff_ne_none.1 (h.made_of ok (rewrites_setKey key) a)
  have mid : engineM C C' X key (.inr (.pass i n e shift y)) (f, d) = _ := engineM_other key (fun _ _ e => by cases e) _
  have base := pass_same C C' i n e shift y
  have op (c) : opening C (fillI C' key.2 c (f, d)) i n = opening C f i n := rfl
  cases ho : opening C f i n with
  | none =>
    refine fills_of_eq fun c => ?_
    simp only [mid, copy_pass, Functor.map_map]
    refine ((base _).map _).trans (.trans (.of_eq ?_) ((base _).map _).symm)
    simp only [op, ho, Option.elim, map_pure]
    have k g (hg : f.passed i n = some g) : f.made g ≠ none := by
      obtain ⟨rid, B, -, b, b'⟩ := h.1.passed i n g hg
      obtain ⟨⟨x, ex, -⟩, -⟩ := h.1.record rid B b
      exact made ⟨rid, B, x.2, b, ex, b'⟩
    rw [changed_of_made (f := f) fun g hg => .inl (k g hg),
      changed_of_made (f := fillI C' key.2 c (f, d)) (f' := fillI C' key.2 c (f, d)) fun g hg => .inl (mt madeI_none.1 (k g hg))]
  | some o =>
    obtain ⟨rid, B⟩ := o
    obtain ⟨j₁, j₂, j₃, j₄⟩ := opening_some ho
    obtain ⟨⟨⟨o, x⟩, ex, px⟩, -⟩ := h.1.record rid B j₂
    refine fills_after (onPrime (descend e 0 rid)) (y := fun c g => (afterPass C' (fillI C' key.2 c (f, d)) i n shift y rid B g).map fun f' =>
      ((), changed (setKey C' key) (fillI C' key.2 c (f, d)) i n f'))
      (y' := fun g => (afterPass C' f i n shift y rid B g).map fun f' => ((), changed (setKey C' key) f i n f', d)) (fun c => ?_) ?_ fun g => ?_
    · rw [copy_pass]
      refine ((base _).map _).trans ?_
      simp only [op, ho, Option.elim, map_bind, Functor.map_map]
      exact Prog.Same.right _ fun g σ k t => by simp only [map_eq_pure_bind, lawWith_sample_seq, lawWith_sample, lawWith_pure, PMF.map_comp]; rfl
    · simp only [mid, copy_pass, Functor.map_map]
      refine ((base _).map _).trans ?_
      simp only [ho, Option.elim, map_bind, Functor.map_map]
      exact Prog.Same.right _ fun g σ k t => by simp only [map_eq_pure_bind, lawWith_sample_seq, lawWith_sample, lawWith_pure, PMF.map_comp]; rfl
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_map]
    by_cases c₁ : B.first = some g
    · have k : f.made g ≠ none := made ⟨rid, B, x, j₂, ex, c₁⟩
      have one {g'} (hg : put f.passed i n (some g) i n = some g') : g = g' := by simpa only [Setting.put, update_self, Option.some.injEq] using hg
      simp only [afterPass, if_pos c₁, mean_pure]
      refine mean_congr _ fun c _ => ?_
      rw [changed_of_made fun g' hg => .inl (one hg ▸ mt madeI_none.1 k), changed_of_made fun g' hg => .inl (one hg ▸ k)]; rfl
    by_cases c₂ : B.first = none ∧ f.made g = none ∧ B.prog.Within shift
    swap
    · have c₂' (c) : ¬ (B.first = none ∧ (fillI C' key.2 c (f, d)).made g = none ∧ B.prog.Within shift) := fun a => c₂ ⟨a.1, madeI_none.1 a.2.1, a.2.2⟩
      simp only [afterPass, if_neg c₁, if_neg c₂, if_neg (c₂' _), mean_pure]
      refine mean_congr _ fun c _ => ?_
      rw [changed_of_made fun g' hg => by simp [fillI, j₃] at hg, changed_of_made fun g' hg => by simp [j₃] at hg]
    have c₂' (c) : B.first = none ∧ (fillI C' key.2 c (f, d)).made g = none ∧ B.prog.Within shift := ⟨c₂.1, madeI_none.2 c₂.2.1, c₂.2.2⟩
    have fresh o' : ¬ Passed f o' g := fun a => made a c₂.2.1
    have dg : d g = none := by_contra fun a => hd g a c₂.2.1
    have ord : orderOf f i n = some o := order_at j₁ j₂ ex
    simp only [afterPass, if_neg c₁, if_pos c₂, if_pos (c₂' _), mean_map, given_fill h j₂]
    by_cases c₃ : o = .first
    · subst c₃
      have ch (f₁ : F.setting.Func) (m : f₁.made g = none) (r : orderOf f₁ i n = some .first) (out) :
          changed (setKey C' key) f₁ i n (firstAt f₁ i n rid g B out) = setKey C' key (firstAt f₁ i n rid g B out) g := by
        simp only [changed, firstAt, Setting.put, update_self]; exact if_pos ⟨m, r⟩
      rw [mean_comm]
      refine mean_congr _ fun u _ => mean_congr _ fun c _ => ?_
      rw [ch _ (c₂' c).2.1 ord, ch _ c₂.2.1 ord, setKey_firstAt, setKey_firstAt, fillI_firstAt j₂ c₂.1 ex fresh]; rfl
    have no (f₁ : F.setting.Func) (r : orderOf f₁ i n = some o) (f') : changed (setKey C' key) f₁ i n f' = f' :=
      changed_of_made fun _ _ => .inr (by rw [r]; simpa using c₃)
    simp only [no f ord, fun c => no (fillI C' key.2 c (f, d)) ord, fillI_firstAt j₂ c₂.1 ex fresh, dg, Option.getD_none]
    cases hs : size? o with
    | none => exact mean_comm ..
    | some m =>
      have l : B.prog.pieces.map (outsOf C' B.prog (givenOf f B.prog) (fun j => (B.priv j).getD 0) shift y) = B.prog.pieces.bind fun u =>
          let f' := setMade f g (outsOf C' B.prog (givenOf f B.prog) (fun j => (B.priv j).getD 0) shift y u)
          (itemsLaw F).map fun a => refill C' f' g (itemSlots key.2 f' g m a) := by
        obtain ⟨s, hs', e'⟩ := Option.map_eq_some_iff.1 px
        cases o with
        | attempts kid k =>
          cases hs; simp only [Frame.sketch] at hs'; split at hs' <;> cases hs'
          have kv e z := (h.key_values ok j₂ ex e z).1
          rw [← e'] at kv ⊢
          exact la p F _ C' kid m key.2 _ _ shift y f g ok.frame ok.sets.2 kv (e' ▸ c₂.2.2)
        | kits kid k =>
          cases hs; simp only [Frame.sketch] at hs'; split at hs' <;> cases hs'
          rw [← e']
          exact lk p F _ C' m key.2 _ _ shift y f g ok.frame ok.sets.2 (e' ▸ c₂.2.2)
        | _ => cases hs
      have l' (c) := congrArg (mean · fun out => φ ((), firstAt (fillI C' key.2 c (f, d)) i n rid g B out)) l
      simp only [mean_map, mean_bind] at l'
      simp only [Option.elim, l']
      rw [mean_comm]
      refine mean_congr _ fun u _ => ?_
      conv => rhs; rw [cells, mean_each_update _ (ix g)]
      simp only [update_self, fillI_unread c₂.2.1]
      exact mean_comm ..

end LargeTables.Run.Over
