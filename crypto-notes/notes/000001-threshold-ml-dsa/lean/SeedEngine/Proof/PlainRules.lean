import SeedEngine.Proof.PlainRulesRuns

/-! Plain programs meet the rules on masks. -/
noncomputable section
namespace SeedEngine.Proof.Plain
open Finset Function Classical Common Setting Setting.Program
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {L : G.Layout} {h h' : G.Hand} {e e' : G.Replies}
  {gap : (G.Sets → Option G.Stream) → G.Vals → G.Replies → G.Replies → G.PerTie}

theorem pick_plus {β : Type} (a : β) (t : G.Sets → β) : pick a t G.plus = a := if_pos rfl

theorem formed_of_matched {p} (hm : P.Matched p) (hl : ¬ P.Loose p) : P.Formed p := by
  unfold Matched at hm
  unfold Formed
  split at hm <;> simp only [*]
  · exact id
  · exact hl ⟨_, _, _, (by assumption)⟩
  · exact hm.elim

theorem masked_of_matched {p} (hm : P.Matched p) (hc : ¬ P.Opens p .covered) : P.Masked p := by
  unfold Matched at hm
  unfold Masked
  split at hm <;> simp only [*]
  exact hc ⟨_, _, (by assumption)⟩

theorem not_masked_of_opens {p how} (ho : P.Opens p how) : ¬ P.Masked p := by
  obtain ⟨_, _, hp⟩ := ho
  simp only [Masked, hp, not_false_eq_true]

theorem free (hw : P.Laid L) : P.Free (P.natural L gap) := by
  intro t m
  obtain ⟨b, hb, hm⟩ := hw.2 (t G.plus) fun p => if P.Matched p then m p else P.mask p (t G.plus)
  refine ⟨b, rest_eq.2 ⟨by rw [pick_plus, hb], fun p k n => by rw [pick_plus, hm p k, if_neg n]⟩, fun p k c => ?_⟩
  change P.mask p (pick b t G.plus) = _
  rw [pick_plus, hm p (masked_of_matched k c), if_pos k]

theorem splits (hw : P.Plain L) : P.Splits (P.natural L gap) := by
  refine fun t => ⟨fun a hr hp => ?_, fun m => (free hw.1.laid t m).imp fun a ha => ⟨ha.1, fun p k => ha.2 p k (hw.2 p)⟩⟩
  have := rest_eq.1 hr
  rw [pick_plus] at this
  refine hw.1.laid.1 _ _ this.1 fun p k => (Classical.em (P.Matched p)).elim (fun m => ?_) (this.2 p k)
  have := hp p m
  change P.mask p (pick a t G.plus) = _ at this
  rwa [pick_plus] at this

theorem shift_of_alike (ha : (P.natural L gap).Alike h h') {p : G.Place}
    (hp : P.Matched p → ¬ P.Loose p → P.mask p (h.t G.plus) = P.mask p (h'.t G.plus)) : P.shift h p = P.shift h' p := by
  unfold shift
  split_ifs with l
  exacts [rfl, congrArg _ (masked_of_alike ha fun m => hp m l)]

/-- The mask of a matched place is its hidden piece plus known pieces. -/
theorem pr_masked_alike (ha : (P.natural L gap).Alike h h') {p : G.Place} (hm : P.Matched p) (hk : P.Masked p) :
    (G.kind _).pr (P.masked p none h) - P.mask p (h.t G.plus) =
      (G.kind _).pr (P.masked p none h') - P.mask p (h'.t G.plus) := by
  have no : ¬ ∃ j ∈ G.plus.1, P.owner (.prog p) = some j := by
    rintro ⟨j, hj, e⟩
    unfold Matched at hm
    unfold owner at e
    split at hm <;> simp only [*, Option.some.injEq, reduceCtorEq] at e
    · exact hm (e ▸ hj)
    · exact hm
  rw [pr_masked P h hk, pr_masked P h' hk, ← add_sum_erase _ _ (mem_univ G.plus), ← add_sum_erase _ _ (mem_univ G.plus),
    if_neg no, if_neg no, add_sub_cancel_left, add_sub_cancel_left]
  exact sum_congr rfl fun U hU => by rw [known_eq ha.1 (ne_of_mem_erase hU)]

theorem ordered (hs : P.Shape X) (hw : P.Plain L) : P.Ordered (P.natural L gap) := by
  intro h h' x e p hV ha hl hm lower
  have key := truth_mask (kin_of_alike ha) hl hV hs hw.1 x (e := e) (e' := e) (p := p) fun p' hp' => by
    rw [shift_of_alike ha fun m _ => lower p' m hp']
  have key' := pr_masked_alike ha hm (masked_of_matched hm (hw.2 p))
  change _ ↔ P.mask p (h.t G.plus) = P.mask p (h'.t G.plus)
  constructor
  · intro t
    rw [t] at key
    rw [add_left_cancel key] at key'
    exact sub_right_injective key'
  · intro t
    rw [t] at key'
    rw [sub_left_injective key'] at key
    exact add_right_cancel key

theorem built_placed {view : G.Replies → G.Replies} {A : G.Place → Prop} (hk : Kin L h h') (hv : view e = view e')
    (hA : ∀ p, A p → Keeps P p → P.masked p none h = P.masked p none h' ∧ e p = e' p) {k : Kind G.H G.σ} {w : G.Wire k}
    (hw : P.Built L view A (fun _ => False) w) (hp : P.Placed False w) : P.wire w none h e = P.wire w none h' e' :=
  (built_exact (h' := { h' with las := h.las }) ⟨hk.src, hk.vals, hk.car⟩ rfl hv hA (fun _ f => f.elim) hw).trans
    (wire_las P _ _ _ hp _)

theorem still_placed (hk : Kin L h h') {k : Kind G.H G.σ} {w : G.Wire k} (hw : P.Still L w) (hp : P.Placed False w) :
    P.wire w none h e = P.wire w none h' e' :=
  built_placed (view := 0) (e := e) (e' := e') hk rfl (fun _ f => False.elim f) hw hp

theorem unread (hs : P.Shape X) (hw : P.Plain L) : P.Unread (P.natural L gap) := by
  refine ⟨fun h h' _ ha => ?_, fun p c => (hw.2 p c).elim⟩
  have hk := kin_of_alike ha
  have fit := fun p => (hs.places p).1
  have wired := hw.1.places
  unfold Fitted at fit
  unfold WiredAt at wired
  refine ⟨fun x x' e e' p ho => ?_, fun e e' p S term ws cut hp => ?_, fun j x e y p => ?_, fun p j value x e d hp => ?_,
    fun j => streams_held hk (hw.1.early j) j⟩
  · have no := not_masked_of_opens ho
    obtain ⟨S, φ, hp⟩ := ho
    have f := fit p
    have w := wired p
    rw [hp] at f w
    simp only [truth, hp]
    rw [masked_other P _ _ no, masked_other P _ _ no,
      form_exact (all_mono (all_and w f.2.2.1) fun _ a => still_placed hk a.1 (placed_not P a.2 fun c => c.2 ⟨S, φ, hp⟩))]
  · have f := fit p
    have w := wired p
    rw [hp] at f w
    simp only [summed, hp]
    rw [linear_exact fun a m => still_placed hk (w.2 a m) (f.2.2.1 a m)]
  · have w := wired p
    unfold privately
    split
    · rename_i hp
      rw [hp] at w
      rw [code_own hk (w.1 j)]
    · rfl
  · have w := wired p
    rw [hp] at w
    rw [code_own hk w]

theorem apart (hs : P.Shape X) (hw : P.Wired L) : P.Apart (P.natural L gap) := by
  intro ns h h' e _ ha hm Same
  have hk := kin_of_alike ha
  have mk : ∀ p, ¬ P.Loose p → P.masked p none h = P.masked p none h' := fun p l => masked_of_alike ha fun m => hm p m l
  have un : ∀ {n} {k : Kind G.H G.σ} {w : G.Wire k}, P.Until L n w → P.Placed False w → Same w := fun a b =>
    built_placed hk rfl (fun p _ c => ⟨mk p c.2, rfl⟩) a b
  refine ⟨fun p => ?_, fun c j φ hc => all_mono (all_and (hw.claims c j φ hc) (hs.claims c j φ hc).2.1) fun _ a => un a.1 a.2.1,
    fun j hj l hl i => un (hw.bits j hj l hl i) (((hs.dealers j hj).2.2.2.1 l hl).2 i).1, fun ι => un (hw.sides ι) (hs.sides ι)⟩
  have f := (hs.places p).1
  have w := hw.places p
  have l : (∀ S φ j, P.role p ≠ .loose S φ j) → P.masked p none h = P.masked p none h' := fun n =>
    mk p fun ⟨_, _, _, e⟩ => n _ _ _ e
  unfold Fitted at f
  unfold WiredAt at w
  rcases hp : P.role p with _ | ⟨j, value⟩ | _ | ⟨S, φ⟩ | ⟨S, φ, how⟩ | _ | ⟨S, term, ws, cut, fixed⟩ <;> rw [hp] at f w l <;>
    simp only []
  · intro x
    simp only [truth, hp]
    rw [l (by simp), code_own hk w]
  · exact ⟨all_mono (all_and w f.2.2.1) fun _ a => un a.1 (placed_not P a.2 fun c => ns c.1), l (by simp)⟩
  · refine ⟨?_, l (by simp)⟩
    cases how
    · exact all_mono (all_and w f.2.2.1) fun _ a => still_placed hk a.1 (placed_not P a.2 fun c => ns c.1)
    all_goals exact all_mono (all_and w f.2.2.1) fun _ a => un a.1 (placed_not P a.2 fun c => ns c.1)
  · intro a m
    have := w.2 a m
    split_ifs at this
    exacts [still_placed hk this (f.2.2.1 a m), un this (f.2.2.1 a m)]

theorem runs_alike (hs : P.Shape X) (hw : P.Wired L) (hV : P.Values h) (ha : (P.natural L gap).Alike h h')
    (hl : h.las = h'.las) (x named r) : Agree P (r + 1) h h' (P.run h x named r) (P.run h' x named r) :=
  runs (kin_of_alike ha) hl hV hs hw x (fun p hf => by rw [shift_of_alike ha fun m l => (hf (formed_of_matched m l)).elim]) r

theorem cancels (hs : P.Shape X) (hw : P.Wired L) : P.Cancels (P.natural L gap) := by
  intro h h' x named r hV ha hl e e' _
  have hk := kin_of_alike ha
  have ag := runs_alike hs hw hV ha hl x named r
  refine ⟨fun p hp => ⟨fun ho => ?_, summed_eq hk hl hV hw (ag.mono hp)⟩, fun hr => endAlike hk hl hV hs hw x (ag.whole hs hr _)⟩
  have := truth_mask hk hl hV hs hw x (ag.mono hp)
  rw [masked_other P _ _ (not_masked_of_opens ho), masked_other P _ _ (not_masked_of_opens ho)] at this
  exact add_right_cancel this

theorem plainRules : PlainRules := fun _ _ _ _ _ _ hs hw =>
  ⟨splits hw, ordered hs hw, unread hs hw, cancels hs hw.1, apart hs hw.1⟩

theorem wiredDrops : WiredDrops := fun _ _ _ _ _ _ hs hw => ⟨free hw.laid, fun h h' x named r hV ha hl hr =>
  have ag := runs_alike hs hw hV ha hl x named r
  ⟨fun p ho => (ag.whole hs hr _).other (Nat.lt_succ_self _) fun k => not_masked_of_opens ho k.1,
    endAlike (kin_of_alike ha) hl hV hs hw x (ag.whole hs hr _)⟩⟩

theorem noMasks : NoMasks := by
  intro G _ X P L hs hw h x named r hV e e₀
  have spec : ∀ U, L.src ((P.unmasked L h).t U) = L.src (h.t U) ∧ ∀ p, P.Masked p → P.mask p ((P.unmasked L h).t U) = 0 :=
    fun U => epsilon_spec (hw.laid.2 (h.t U) 0)
  have hk : Kin L h (P.unmasked L h) := ⟨fun U => (spec U).1.symm, rfl, rfl⟩
  have zero : ∀ p, (G.kind _).pr (P.masked p none (P.unmasked L h)) = 0 := fun p => by
    by_cases m : P.Masked p
    · rw [pr_masked P _ m]
      exact sum_eq_zero fun U _ => by rw [(spec U).2 p m, ite_self]
    · rw [masked_other P _ _ m, map_zero]
  have zero' : ∀ p, P.shift (P.unmasked L h) p = 0 := fun p => by
    unfold shift
    rw [zero, ite_self]
  have ag : Agree P (r + 1) h (P.unmasked L h) e e₀ := runs hk rfl hV hs hw x (fun p _ => by rw [zero', add_zero]; rfl) r
  refine ⟨zero, fun p hp => ?_, fun p l hp => ?_, fun k w r' hr => until_pr hk rfl hV (ag.mono hr)⟩
  · have := ag p (Nat.lt_succ_of_le hp)
    rw [zero', add_zero] at this
    exact eq_sub_of_add_eq this
  · have one := (round_mem P hs (p := p) fun e => by obtain ⟨_, _, _, c⟩ := l; rw [c] at e; cases e).1
    have no : ¬ P.Formed p := fun f => not_loose_of_formed f l
    have := truth_mask hk rfl hV hs hw x (ag.mono (hp.trans r.le_succ))
    rw [zero, add_zero] at this
    exact ⟨run_named P _ x _ one hp no, (run_named P _ x _ one hp no).trans
      ((congrArg (named p + ·) (shift_other (fun k => k.2 l) h)).trans (add_zero _)), eq_sub_of_add_eq this⟩

end SeedEngine.Proof.Plain
