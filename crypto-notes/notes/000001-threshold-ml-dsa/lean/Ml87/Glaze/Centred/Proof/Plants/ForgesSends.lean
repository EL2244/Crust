import Ml87.Glaze.Centred.Proof.Plants.ForgesDefs
-- A copy of `Glaze.Centred.Proof.Plants.ForgesSends` at the constants of ML-DSA-87.
/-! # Forged tags: the calls that send a value -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Forging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
variable {b : Notes π Γ.ρ} {T : Table π Γ R₀} {ω g : Cells Γ R₀}

theorem fixedAt_closed (g : Cells Γ R₀) (p : Prog Empty Nil α) : fixedAt (π := π) g (closed p) = closed p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x => exact x.elim
/-- The draws of a loop over the other parties may come first. -/
theorem hoist_beside {Y : Type} [Fintype Y] [Nonempty Y] (i : Party Γ.ρ) (d : α) {f : Party Γ.ρ → OnLow π Γ R₀ α} {f' : Party Γ.ρ → Y → OnLow π Γ R₀ α}
    (h : ∀ j, (f j).Same (sample (Common.unif Y) >>= f' j)) :
    (beside i d f).Same (sample (Common.unif (Party Γ.ρ → Y)) >>= fun v => beside i d fun j => f' j (v j)) :=
  (each_same fun j => by
    split
    exacts [h j, (Prog.Same.sample_const _ _).symm]).trans (hoist fun j y => if j ∈ univ.erase i then f' j y else pure d)
theorem beside_congr {i : Party Γ.ρ} {d : α} {f f' : Party Γ.ρ → OnLow π Γ R₀ α} (h : ∀ j ≠ i, f j = f' j) : beside i d f = beside i d f' :=
  congrArg (each _) (funext fun j => by split <;> [exact h j (ne_of_mem_erase ‹_›); rfl])

/-! ## Round 1 -/
section Deal
variable (C z) (i : Party Γ.ρ) (cm : Dig) (k : Fin R₀) (keys : Listed Γ π) (s : Box Γ.ρ)
/-- The link that carries the parcel to `j`. -/
def via (j : Party Γ.ρ) : Link Γ R₀ := (linkOf C z j (z.link (k, i, j)).1).getD (k, i, j)
/-- The parcel to `j`, with a given pad and tag if `j` is honest. -/
def parcel (j : Party Γ.ρ) (pad : Box Γ.ρ) (tag : B32) : OnLow π Γ R₀ (Option (Capsule π × Parcel π Γ.ρ)) :=
  if j ∉ C then pure (some (((z.link (k, i, j)).1, 0), ⟨(z.link (k, i, j)).1, Box.only i j (s + pad), tag⟩)) else do
    let e ← closed (π.kem.encaps (keys j).2); let bx := Box.only i j (s + (← low (.pub (.pad i j cm e))))
    pure (some (e, ⟨e.1, bx, ← low (.pub (.tag i j cm e bx))⟩))
def dealt (b : Notes π Γ.ρ) (e : Party Γ.ρ → Option (Capsule π × Parcel π Γ.ρ)) : (Party Γ.ρ → Option (Parcel π Γ.ρ)) × Notes π Γ.ρ :=
  (fun j => (e j).map (·.2), { b with
    sec := update b.sec (i, cm) {
      stage := 1, sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none, origin U := if C ⊆ U.1 ∧ Deals i U then some cm else none }
    mail y := if y.1 = i ∧ y.2.1 = cm ∧ y.2.2 ∉ C then (e y.2.2).map fun p => (p.2.ct, p.2.box, p.2.tag) else b.mail y })
def padsOf (g : Cells Γ R₀) (j : Party Γ.ρ) : Box Γ.ρ := g (.pad i j cm (via C z i k j))
def tagsOf (g : Cells Γ R₀) (s : Box Γ.ρ) (pads : Party Γ.ρ → Box Γ.ρ) (j : Party Γ.ρ) : B32 := g (.tag i j cm (via C z i k j) (Box.only i j (s + pads j)))
def putPads (v : Party Γ.ρ → Box Γ.ρ) (ω : Cells Γ R₀) : Cells Γ R₀
  | .pad i' j cm' x => if i' = i ∧ cm' = cm ∧ x = via C z i k j then v j else ω (.pad i' j cm' x) | c => ω c
def putTags (pads : Party Γ.ρ → Box Γ.ρ) (v : Party Γ.ρ → B32) (ω : Cells Γ R₀) : Cells Γ R₀
  | .tag i' j cm' x y => if i' = i ∧ cm' = cm ∧ x = via C z i k j ∧ y = Box.only i j (s + pads j) ∧ j ∉ C ∧ j ≠ i then v j else ω (.tag i' j cm' x y) | c => ω c
variable {C z i cm k keys s}
theorem via_eq (hi : i ∉ C) {j} (hj : j ∉ C) (ne : j ≠ i) : linkOf C z j (z.link (k, i, j)).1 = some (via C z i k j) := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (linkOf_link (z := z) hi hj ne k)
  rw [via, e]; rfl
theorem deal_two (b : Notes π Γ.ρ) : (dealing C 2 z u i cm k keys b).Same (sample (Common.unif _) >>= fun s => sample (Common.unif _) >>= fun pads : Party Γ.ρ → Box Γ.ρ =>
    sample (Common.unif _) >>= fun tags : Party Γ.ρ → B32 => dealt C i cm s b <$> beside i none fun j => parcel C z i cm k keys s j (pads j) (tags j)) := by
  refine .right _ fun s => .trans (.left (hoist_beside (f' := fun j pad => sample (Common.unif B32) >>= parcel C z i cm k keys s j pad) i none fun j => ?_) _) ?_
  · by_cases hj : j ∈ C
    · refine .symm (.trans (Prog.Same.right _ fun _ => .trans (.of_eq ?_) (Prog.Same.sample_const (Common.unif B32) _)) (Prog.Same.sample_const _ _))
      unfold parcel; simp [hj, padAt, tagAt, linkOf_bad hj]
    · exact .of_eq (by unfold parcel; simp [hj])
  · rw [bind_assoc]
    refine .right _ fun pads => .trans (.left (hoist_beside i none fun j => .refl _) _) (.of_eq ?_)
    unfold dealt; simp
theorem deal_one (hi : i ∉ C) (b : Notes π Γ.ρ) : fixedAt g (dealing C 1 z u i cm k keys b) = sample (Common.unif _) >>= fun s => dealt C i cm s b <$> beside i none fun j =>
    parcel C z i cm k keys s j (padsOf C z i cm k g j) (tagsOf C z i cm k g s (padsOf C z i cm k g) j) := by
  simp only [dealing, fixedAt_bind, fixedAt_sample, fixedAt_pure, fixedAt_beside, map_eq_pure_bind]
  refine congrArg _ (funext fun s => congrArg₂ _ (beside_congr fun j ne => ?_) (by unfold dealt; simp))
  by_cases hj : j ∈ C
  · simp [parcel, hj, padAt, tagAt, linkOf_bad hj, fixedAt_closed, fixedAt_pub, fixedAt_bind, fixedAt_map]; rfl
  · simp [parcel, hj, padAt, tagAt, via_eq hi hj ne, fixedAt_pure, fixedAt_pad, fixedAt_tag, fixedAt_bind, fixedAt_map, padsOf, tagsOf]
/-- What the loop returns for honest parties. -/
def Parcels (pads : Party Γ.ρ → Box Γ.ρ) (tags : Party Γ.ρ → B32) (e : Party Γ.ρ → Option (Capsule π × Parcel π Γ.ρ)) : Prop :=
  ∀ j ∉ C, e j = if j = i then none else some (((z.link (k, i, j)).1, 0), ⟨(z.link (k, i, j)).1, Box.only i j (s + pads j), tags j⟩)
theorem parcels (pads tags) : Leaves (Parcels (C := C) (z := z) (i := i) (k := k) (s := s) pads tags)
    (beside i none fun j => parcel C z i cm k keys s j (pads j) (tags j)) :=
  lv_each (P := fun j e => j ∉ C → e = if j = i then none else some _) fun j => by
    by_cases hj : j ∈ C
    · exact lv_all _ fun _ c => (c hj).elim
    · by_cases e : j = i <;> simp [e, parcel, hj, Leaves, pure]
theorem fits_dealt (good : Good C z b T) (hi : i ∉ C) (st : (b.sec (i, cm)).stage = 0) {pads tags e} (he : Parcels (C := C) (z := z) (i := i) (k := k) (s := s) pads tags e)
    (fits : Fits C z b T (putPads C z i cm k pads (putTags C z i cm k s pads tags ω)) g) {T'} (keep : Keeps T T') : Fits C z (dealt C i cm s b e).2 T' ω g := by
  have none (j) : b.mail (i, cm, j) = none := by_contra fun c => good.mail _ _ _ c st
  have sec (y) (h : (b.sec y).stage ≠ 0) : (dealt C i cm s b e).2.sec y = b.sec y := update_of_ne (by rintro rfl; exact h st) ..
  have same (sid l j) (h : b.said (sid, l, j) ≠ .none) : linkAt C z (dealt C i cm s b e).2 sid l j = linkAt C z b sid l j ∧
      rootOf (dealt C i cm s b e).2 T' sid l j = rootOf b T sid l j := by
    rw [← good.rootOf keep (good.said _ _ _ h)]
    obtain ⟨cm', o⟩ := Option.ne_none_iff_exists'.1 (good.said _ _ _ h)
    have := sec (l, cm') (by have := (good.fine.stage l cm').2.1 (by rw [(good.fine.owner ..).1 o]; simp); omega)
    simp only [linkAt, rootOf, show (dealt C i cm s b e).2.owner = b.owner from rfl, o, Option.bind_some, this, true_and]; rw [this]
  refine ⟨fun c n => ?_, fun l cm' j ct y tag x m lk => ?_, fun sid l j v x root h lk r => ?_⟩
  · cases c with
    | pad l j cm' x =>
      have ne : (l, cm') ≠ (i, cm) := by rintro ⟨⟩; simp [Sent, dealt] at n
      rw [fits.free _ fun c => n (by rwa [Sent, sec _ c])]
      exact if_neg fun c => ne (by rw [c.1, c.2.1])
    | tag l j cm' x y =>
      have old : ¬ Sent C z b T (.tag l j cm' x y) := fun ⟨ct, tag, m, lk⟩ => n ⟨ct, tag, (if_neg fun c => by
        obtain ⟨rfl, rfl, -⟩ := c; simp [none] at m).trans m, lk⟩
      rw [fits.free _ old]
      refine if_neg fun ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ => n ⟨_, tags j, ?_, a₃ ▸ via_eq hi a₅ a₆⟩
      simp [dealt, a₁, a₂, a₄, a₅, a₆, he j a₅]
    | same sid l j x r => exact fits.free _ fun c => n ⟨c.1, (same _ _ _ c.1).1 ▸ c.2.1, (same _ _ _ c.1).2 ▸ c.2.2⟩
  · by_cases c : l = i ∧ cm' = cm ∧ j ∉ C
    · obtain ⟨rfl, rfl, hj⟩ := c
      by_cases ne : j = l
      · subst ne; simp [dealt, hj, he j hj] at m
      simp only [dealt, hj, he j hj, ne, not_false_eq_true, and_self, if_true, if_false, Option.map_some, Option.some.injEq, Prod.mk.injEq] at m
      obtain ⟨rfl, rfl, rfl⟩ := m
      cases lk.symm.trans (via_eq hi hj ne)
      rw [fits.free (.tag ..) fun ⟨_, _, m, _⟩ => by simp [none] at m, funext_iff.2 (congrFun (fits.free (.pad ..) fun c => c st))]
      exact ⟨by simp [putPads, putTags, hj, ne], fun U d n => by simp [dealt, putPads, Box.only, d, n]⟩
    · replace m : b.mail (l, cm', j) = _ := (if_neg c).symm.trans m
      rw [sec _ (good.mail _ _ j (by simp [m]))]
      exact fits.mail _ _ _ _ _ _ _ m lk
  · have := same sid l j (by simp [show b.said _ = _ from h])
    exact fits.said _ _ _ _ _ _ h (this.1 ▸ lk) (this.2 ▸ r)
end Deal
theorem step_deal (i cm count keys) : Step C z u (.deal i cm count keys) := by
  intro b T f good o _
  obtain ⟨hi, st, lt⟩ := o
  let k : Fin R₀ := ⟨count, lt⟩
  refine le_add_right ?_
  have free {ω g} (h : Fits C z b T ω g) (j x) : g (.pad i j cm x) = ω (.pad i j cm x) ∧ ∀ y, g (.tag i j cm x y) = ω (.tag i j cm x y) :=
    ⟨h.free _ fun c => c st, fun y => h.free _ fun ⟨_, _, m, _⟩ => good.mail _ _ j (by simp [m]) st⟩
  let q (s) (pads : Party Γ.ρ → Box Γ.ρ) (tags : Party Γ.ρ → B32) := beside i none fun j => parcel C z i cm k keys s j (pads j) (tags j)
  calc _ ≤ mean (cells Γ R₀) fun ω => mean (Common.unif _) fun s => mean (lawWith (ro Low.law) (q s (padsOf C z i cm k ω) (tagsOf C z i cm k ω s (padsOf C z i cm k ω))) T) fun r =>
          best C z b T ω (f · (dealt C i cm s b r.1, r.2)) := by
        refine mean_mono _ fun ω _ => best_le fun g h => ?_
        rw [code, show count = k from rfl, deal_one hi, mean_lawWith_sample_seq, show padsOf C z i cm k g = padsOf C z i cm k ω from funext fun _ => (free h ..).1,
          show tagsOf C z i cm k g = tagsOf C z i cm k ω from funext₃ fun _ _ _ => (free h ..).2 _]
        simp only [mean_lawWith_map]
        exact mean_mono _ fun s _ => mean_mono _ fun r _ => le_best h (f · _)
    _ ≤ _ := by
        rw [code, show count = k from rfl, deal_two b _ _ T, mean_comm, mean_lawWith_sample_seq]
        refine mean_mono _ fun s _ => ?_
        rw [mean_lawWith_sample_seq, mean_redraw (putPads C z i cm k) (fun ω _ => padsOf C z i cm k ω) fun ω v =>
          ⟨funext fun c => by cases c <;> simp +contextual [putPads]; rintro rfl rfl rfl; rfl, funext fun j => by simp [putPads, padsOf]⟩]
        refine mean_mono _ fun pads _ => ?_
        rw [mean_lawWith_sample_seq, mean_redraw (putTags C z i cm k s pads)
          (fun ω v j => if j ∉ C ∧ j ≠ i then ω (.tag i j cm (via C z i k j) (Box.only i j (s + pads j))) else v j) fun ω v =>
          ⟨funext fun c => by cases c <;> simp +contextual [putTags]; rintro rfl rfl rfl rfl _ _; rfl, funext fun j => by simp +contextual [putTags]⟩]
        refine mean_mono _ fun tags _ => ?_
        rw [mean_lawWith_map, ← mean_comm]
        refine mean_mono _ fun ω _ => ?_
        have e : padsOf C z i cm k (putPads C z i cm k pads (putTags C z i cm k s pads tags ω)) = pads := funext fun j => by simp [putPads, padsOf]
        have : q s pads (tagsOf C z i cm k (putPads C z i cm k pads (putTags C z i cm k s pads tags ω)) s pads) = q s pads tags :=
          beside_congr fun j ne => by by_cases hj : j ∈ C <;> simp [parcel, putPads, putTags, tagsOf, hj, ne]
        rw [e, this]
        exact mean_mono _ fun r hr => best_le fun g h => le_best (fits_dealt good hi st (lawWith_leaves (parcels pads tags) _ r hr) h
          (Ext.run (fun _ _ e => e) _ r hr).keeps) (f · _)

/-! ## Round 2 -/
section Greet
variable (C z) (i : Party Γ.ρ) (cm sid : Dig) (s : Sec π Γ.ρ) (roots : Party Γ.ρ → Dig)
def linked (j : Party Γ.ρ) : Option (Link Γ R₀) := (s.got j).bind fun e => linkOf C z i e.1
/-- The value under same for `j`, which is `v` under a key between honest parties. -/
def value (j : Party Γ.ρ) (v : B32) : OnLow π Γ R₀ B32 :=
  (s.got j).elim (pure 0) fun e => if linkOf C z i e.1 ≠ none then pure v else low (.pub (.same sid i j e (roots j)))
def greeted (b : Notes π Γ.ρ) (same : Party Γ.ρ → B32) : (Party Γ.ρ → B32) × Notes π Γ.ρ := let s := b.sec (i, cm)
  (same, { b with
    sec := update b.sec (i, cm) { s with stage := 3, sid := some sid }, owner := update b.owner (sid, i) (some cm)
    said y := if y.1 = sid ∧ y.2.1 = i ∧ y.2.2 ≠ i ∧ ∃ e ∈ s.got y.2.2, linkOf C z i e.1 ≠ none then some (same y.2.2) else b.said y })
def putSame (v : Party Γ.ρ → B32) (ω : Cells Γ R₀) : Cells Γ R₀
  | .same sid' l j x r => if sid' = sid ∧ l = i ∧ j ≠ i ∧ linked C z i s j = some x ∧ r = roots j then v j else ω (.same sid' l j x r) | c => ω c
abbrev rooted : OnLow π Γ R₀ (Party Γ.ρ → Dig) := each _ fun j => low (.pub (.root sid {i, j} (among s.seeds {i, j})))
variable {C z i cm sid s roots}
theorem greet_two (b : Notes π Γ.ρ) : (greeting C 2 z u i cm sid b).Same (rooted i sid (b.sec (i, cm)) >>= fun roots => sample (Common.unif _) >>=
    fun v : Party Γ.ρ → B32 => greeted C z i cm sid b <$> beside i 0 fun j => value C z i sid (b.sec (i, cm)) roots j (v j)) := by
  simp only [greeting, rootAt_low (show 2 < 4 by omega)]
  refine .right _ fun roots => .trans (.left (hoist_beside (f' := value C z i sid (b.sec (i, cm)) roots) i 0 fun j => ?_) _) (.of_eq (by unfold greeted; simp))
  unfold value
  rcases (b.sec (i, cm)).got j with _ | e
  · exact .symm (Prog.Same.sample_const _ _)
  · rcases h : linkOf C z i e.1 with _ | x
    · exact .symm (.trans (.of_eq (by simp [h, sameAt])) (Prog.Same.sample_const (Common.unif B32) _))
    · exact .of_eq (by simp [h])
theorem greet_one (b : Notes π Γ.ρ) : fixedAt g (greeting C 1 z u i cm sid b) = rooted i sid (b.sec (i, cm)) >>= fun roots => greeted C z i cm sid b <$>
    beside i 0 fun j => value C z i sid (b.sec (i, cm)) roots j ((linked C z i (b.sec (i, cm)) j).elim 0 fun x => g (.same sid i j x (roots j))) := by
  simp only [greeting, rootAt_low (show 1 < 4 by omega), fixedAt_bind, fixedAt_each, fixedAt_pub, fixedAt_pure, fixedAt_beside, map_eq_pure_bind]
  refine congrArg _ (funext fun roots => congrArg₂ _ (beside_congr fun j _ => ?_) rfl)
  unfold value linked
  rcases (b.sec (i, cm)).got j with _ | e
  · rfl
  · rcases h : linkOf C z i e.1 with _ | x <;> simp [h, sameAt, fixedAt_same]
    exact fixedAt_pub ..
theorem values (v : Party Γ.ρ → B32) : Leaves (fun same => ∀ j, j ≠ i → linked C z i s j ≠ none → same j = v j) (beside i 0 fun j => value C z i sid s roots j (v j)) :=
  lv_each (P := fun j y => j ≠ i → linked C z i s j ≠ none → y = v j) fun j => by
    by_cases h : j ≠ i ∧ linked C z i s j ≠ none
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.2
      obtain ⟨e, a, a'⟩ := Option.bind_eq_some_iff.1 hx
      simp [h.1, value, a, a', Leaves, pure]
    · exact lv_all _ fun _ a a' => (h ⟨a, a'⟩).elim
theorem fits_greeted (good : Good C z b T) (st : (b.sec (i, cm)).stage = 2) (o : b.owner (sid, i) = none) {v same}
    (he : ∀ j, j ≠ i → linked C z i (b.sec (i, cm)) j ≠ none → same j = v j) (fits : Fits C z b T (putSame C z i sid (b.sec (i, cm)) roots v ω) g) {T'} (keep : Keeps T T')
    (read : ∀ j, T' (.pub (.root sid {i, j} (among (b.sec (i, cm)).seeds {i, j}))) = some (roots j)) : Fits C z (greeted C z i cm sid b same).2 T' ω g := by
  have none (j) : b.said (sid, i, j) = none := by_contra fun c => good.said _ _ _ c o
  have sec (y) : ((greeted C z i cm sid b same).2.sec y).seeds = (b.sec y).seeds ∧ ((greeted C z i cm sid b same).2.sec y).got = (b.sec y).got ∧
      ((b.sec y).stage ≠ 0 → ((greeted C z i cm sid b same).2.sec y).stage ≠ 0) := by
    by_cases e : y = (i, cm) <;> simp [greeted, e]
  have old (sid' l j) (h : (sid', l) ≠ (sid, i)) : (greeted C z i cm sid b same).2.said (sid', l, j) = b.said (sid', l, j) ∧
      linkAt C z (greeted C z i cm sid b same).2 sid' l j = linkAt C z b sid' l j ∧
      (b.said (sid', l, j) ≠ .none → rootOf (greeted C z i cm sid b same).2 T' sid' l j = rootOf b T sid' l j) := by
    have e : (greeted C z i cm sid b same).2.owner (sid', l) = b.owner (sid', l) := update_of_ne h ..
    refine ⟨if_neg fun c => h (Prod.ext c.1 c.2.1), by simp only [linkAt, e, (sec _).2.1], fun c => ?_⟩
    rw [← good.rootOf keep (good.said _ _ _ c), rootOf, rootOf, e]
    exact congrArg _ (funext fun _ => by rw [(sec _).1])
  have new (j) : linkAt C z (greeted C z i cm sid b same).2 sid i j = linked C z i (b.sec (i, cm)) j ∧ rootOf (greeted C z i cm sid b same).2 T' sid i j = some (roots j) := by
    have e : (greeted C z i cm sid b same).2.owner (sid, i) = some cm := update_self ..
    exact ⟨by rw [linkAt, e, Option.bind_some, (sec _).2.1]; rfl, by rw [rootOf, e, Option.bind_some, (sec _).1, read]⟩
  have said (j) : (greeted C z i cm sid b same).2.said (sid, i, j) = if j ≠ i ∧ linked C z i (b.sec (i, cm)) j ≠ .none then some (same j) else .none := by
    simp only [greeted, true_and, none, linked]
    exact if_congr (and_congr_right fun _ => by rcases (b.sec (i, cm)).got j with _ | e <;> simp) rfl rfl
  refine ⟨fun c n => ?_, fun l cm' j ct y tag x m lk => (sec _).1 ▸ fits.mail _ _ _ _ _ _ _ m lk, fun sid' l j w x r h lk e => ?_⟩
  · cases c with
    | pad l j cm' x => exact fits.free _ fun c => n ((sec _).2.2 c)
    | tag => exact fits.free _ n
    | same sid' l j x r =>
      by_cases e : (sid', l) = (sid, i)
      · cases e
        rw [fits.free (.same ..) fun c => c.1 (none j)]
        exact if_neg fun ⟨_, _, a₁, a₂, a₃⟩ => n ⟨by simp [said, a₁, a₂], (new j).1.trans a₂, a₃ ▸ (new j).2⟩
      · obtain ⟨a₁, a₂, a₃⟩ := old sid' l j e
        rw [fits.free (.same ..) fun c => n ⟨a₁ ▸ c.1, a₂ ▸ c.2.1, a₃ c.1 ▸ c.2.2⟩]
        exact if_neg fun c => e (by rw [c.1, c.2.1])
  · by_cases c : (sid', l) = (sid, i)
    · cases c
      rw [(new j).1] at lk; rw [(new j).2] at e; cases e
      rw [said] at h; split at h <;> cases h
      next p => rw [fits.free (.same ..) fun c => c.1 (none j), he j p.1 p.2]; exact if_pos ⟨rfl, rfl, p.1, lk, rfl⟩
    · obtain ⟨a₁, a₂, a₃⟩ := old sid' l j c
      rw [a₁] at h
      exact fits.said _ _ _ _ _ _ h (a₂ ▸ lk) (a₃ (by simp [h]) ▸ e)
end Greet
theorem step_greet (i cm sid) : Step C z u (.greet i cm sid) := by
  intro b T f good o _
  obtain ⟨hi, st, o⟩ := o
  refine le_add_right ?_
  let s := b.sec (i, cm)
  let q (roots) (v : Party Γ.ρ → B32) := beside i 0 fun j => value C z i sid s roots j (v j)
  calc _ ≤ mean (cells Γ R₀) fun ω => mean (lawWith (ro Low.law) (rooted i sid s) T) fun a => mean (lawWith (ro Low.law)
          (q a.1 fun j => (linked C z i s j).elim 0 fun x => ω (.same sid i j x (a.1 j))) a.2) fun r => best C z b T ω (f · (greeted C z i cm sid b r.1, r.2)) := by
        refine mean_mono _ fun ω _ => best_le fun g h => ?_
        rw [code, greet_one, mean_lawWith_seq]
        simp only [mean_lawWith_map, fun j x r => h.free (.same sid i j x r) fun c => good.said _ _ _ c.1 o]
        exact mean_mono _ fun s _ => mean_mono _ fun r _ => le_best h (f · _)
    _ ≤ _ := by
        rw [code, greet_two b _ _ T, mean_comm, mean_lawWith_seq]
        refine mean_mono _ fun a ha => ?_
        rw [mean_lawWith_sample_seq, mean_redraw (putSame C z i sid s a.1)
          (fun ω v j => if j ≠ i then (linked C z i s j).elim (v j) fun x => ω (.same sid i j x (a.1 j)) else v j) fun ω v =>
          ⟨funext fun c => by
            cases c <;> simp only [putSame]; split
            · next c => obtain ⟨rfl, rfl, a, a', rfl⟩ := c; simp [a, a']
            · next c => rfl,
            funext fun j => by rcases h : linked C z i s j with _ | x <;> simp +contextual [putSame, h]⟩]
        refine mean_mono _ fun v _ => ?_
        rw [mean_lawWith_map, ← mean_comm]
        refine mean_mono _ fun ω _ => ?_
        have : q a.1 (fun j => (linked C z i s j).elim 0 fun x => putSame C z i sid s a.1 v ω (.same sid i j x (a.1 j))) = q a.1 v := by
          refine beside_congr fun j ne => ?_
          unfold value
          rcases h : s.got j with _ | e
          · rfl
          · rcases h' : linkOf C z i e.1 with _ | x <;> simp [linked, putSame, h, h', ne]
        rw [this]
        refine mean_mono _ fun r hr => best_le fun g h => ?_
        have e := Ext.run (T₀ := a.2) (fun _ _ e => e) _ r hr
        exact le_best (fits_greeted good st o (lawWith_leaves (values v) _ r hr) h (fun _ _ _ _ t => e _ _ (Ext.run (fun _ _ e => e) _ a ha _ _ t))
          fun j => e _ _ (each_read (fun j => (sid, {i, j}, among s.seeds {i, j})) T a ha j)) (f · _)

end Glaze.Game.Generated.Plants.Forging
