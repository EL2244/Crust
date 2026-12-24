import Ogive.Proof.Three.HideReleaseSame
import Ogive.Proof.Three.HideAnswersSpares
/-! # Three signers on the box of terms: Release -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
namespace Give
variable {Γ : Setting} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s : St Γ} {a : Rho × Mat} {i : Γ.Party} {d₁ pb lb : Hash} {l : Listed (Ask .three Γ)} {P : Pool Γ}
  {c : Told Γ} {k : ℕ}
theorem run_asked (g : Guard G β e s) (bl : Blocks β e) (x y) : Run G ((run (H (.asked x y))).via tr) s fun d s' => Has G s' (atH (.asked x y)) d ∧ Guard G β e s' ∧ Mild s s' :=
  run_H g bl _ nofun nofun
theorem run_label (g : Guard G β e s) (bl : Blocks β e) (d o n w p) : Run G ((run (do H (.call (← H (.claim d o n w p)) n))).via tr) s fun lb s' =>
    ∃ dd, Has G s' (atH (.claim d o n w p)) dd ∧ Has G s' (atH (.call dd n)) lb ∧ Guard G β e s' ∧ Mild s s' := by
  rw [show run (do H (.call (← H (.claim d o n w p)) n)) = run (H (.claim d o n w p)) >>= fun x => run (H (.call x n)) from Hop.via_bind .., Hop.via_bind]
  exact run_bind (run_H g bl (.claim d o n w p) nofun nofun) fun dd _ _ _ k => (run_H k.2.1 bl (.call dd n) nofun nofun).mono fun _ _ _ _ r =>
    ⟨dd, k.1.later r.2.2.later, r.1, r.2.1, k.2.2.trans r.2.2⟩
/-- The masks that the last Release opens. -/
abbrev others (β : Books Γ) (P : Pool Γ) (d₁ : Hash) : List (Hash × Fin 3) := ((honest P.S).filter (· ≠ P.p)).filterMap fun q => (β.gave (P.S q, d₁)).map (·.pb, q)
theorem mem_others {y : Hash × Fin 3} : y ∈ others β P d₁ ↔ P.S y.2 ≠ Γ.u ∧ y.2 ≠ P.p ∧ ∃ x, β.gave (P.S y.2, d₁) = some x ∧ x.pb = y.1 := by
  simp only [others, honest, List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Option.map_eq_some_iff]
  exact ⟨fun ⟨q, h, x, p, r⟩ => r ▸ ⟨h.1, h.2, x, p, rfl⟩, fun ⟨h, h', x, p, r⟩ => ⟨y.2, ⟨h, h'⟩, x, p, Prod.ext r rfl⟩⟩
variable (t : Tidy late β e) (ha : β.at i d₁ = some (l, P)) (g : β.gave (i, d₁) = none) (sc : SameCall β e i d₁ pb (c, k, lb)) (v : Inv G β e s a)
include t ha g v in
/-- The masks of the other honest parties are made. -/
theorem others_made (last : LastOn e d₁ P lb) {y} (m : y ∈ others β P d₁) : Hd.msk y.1 P.S y.2 lb ∈ s.made := by
  obtain ⟨hu, ne, x, p, r⟩ := mem_others.1 m
  obtain ⟨c', h₁, h₂⟩ := Option.map_eq_some_iff.1 (last _ ne hu)
  obtain ⟨hl, hs⟩ := at_iff.1 ha
  obtain ⟨l', hl'⟩ : ∃ l', β.lists (P.S y.2, d₁) = some l' := Option.ne_none_iff_exists'.1 fun n => by rw [(t.lists.empty _ n).2.1] at p; cases p
  obtain rfl := t.lists.same _ _ _ _ _ hl hl'
  obtain ⟨P₀, m₀, e₀, -⟩ := seat_pool hs
  obtain ⟨P', hP'⟩ := seat_of m₀ (P.S y.2)
  have e₁ : P'.S = P.S := (seat_eq hP' m₀).1.trans e₀.symm
  have e₂ : P'.p = y.2 := seated_inj (seated t ha) (by have := seat_place hP' ⟨y.2, by rw [e₁]⟩; rwa [e₁] at this)
  have := v.lists.masked _ _ _ _ _ _ h₁ p (at_iff.2 ⟨hl', hP'⟩) (sealed_none t.lists ha g _)
  rwa [e₁, e₂, r, h₂] at this
include t ha g sc v in
/-- Half and keys on lb. -/
theorem run_onLabel (r x₀ x ch told) : Run G ((onLabel late a.2 β i P l.pid r x₀ d₁ x ch pb lb
      (fun z keys => { β with gave := update β.gave (i, d₁) (some ⟨k, told, pb, z, keys⟩) }) (LastOn e d₁ P lb)).via tr) s fun y s' =>
    Guard G β (labelled e i d₁ (c, k, lb)) s' ∧ Mid (fun h => h = .bld P.S l.pid lb ∨ h = .msk pb P.S P.p lb) s s' ∧
    ∃ σ, y.2 = given β i d₁ ⟨k, told, pb, y.1.1, y.1.2⟩ σ ∧ (∀ x, σ x = none → β.sealed x = none) ∧ (σ (i, d₁) = none → Hd.msk pb P.S P.p lb ∈ s'.made) := by
  obtain ⟨hl, e₁, e₂, hu⟩ := at_facts t.lists ha
  have bl : Blocks β (labelled e i d₁ (c, k, lb)) := (blocks_of t.blocks).congr
  have me : Sent (labelled e i d₁ (c, k, lb)) (P.S P.p) lb := e₂ ▸ sent_self
  have hb {s₁} (m : Mild s s₁) (S pid') (r : Hd.bld S pid' lb ∈ s₁.made) : S = P.S ∧ pid' = l.pid := filed_bld t ha sc (v.filed _ ((m.made _ r).resolve_right id))
  have old {s₁ s₂} (m : Mild s s₁) (m' : Mid (· = .bld P.S l.pid lb) s₁ s₂) {pb' S p lb'} (r : Hd.msk pb' S p lb' ∈ s₂.made) : Hd.msk pb' S p lb' ∈ s.made :=
    (m.made _ ((m'.made _ r).resolve_right (by simp [Hd.Light]))).resolve_right id
  simp only [onLabel, flags, Bool.false_eq_true, if_false]
  rw [Hop.via_bind]
  refine run_with fun b _ => ?_
  by_cases last : LastOn e d₁ P lb
  · have mx : Masks (Γ := Γ) fun h => ∃ pb S p, h = .msk pb S p lb := fun _ ⟨pb, S, p, r⟩ => ⟨pb, S, p, lb, r⟩
    refine run_bind (run_covered (loose_label t g v.guard) bl mx me) fun keys s₁ _ _ ⟨g₁, m₁⟩ => ?_
    rw [if_pos last, Hop.via_bind]
    refine run_bind (run_realHalves g₁ bl mx (hb m₁) _ _ _ _) fun m s₂ _ _ ⟨g₂, m₂⟩ => ?_
    rw [Hop.via_bind, via_sec]
    refine run_bind (run_unmask g₂ (fun q hq => ?_) (fun y r => m₂.later.made _ (m₁.later.made _ (others_made t ha g v last r))) fun pb' S p r => ?_)
      fun sealed s₃ _ _ ⟨g₃, m₃⟩ => ?_
    · by_cases r : q = P.p
      · exact r ▸ me
      · obtain ⟨c', h₁, h₂⟩ := Option.map_eq_some_iff.1 (last q r hq)
        exact (more_label t g).sent ⟨d₁, c', h₁, h₂⟩
    · have r' := old m₁ m₂ r
      obtain ⟨rfl, ne, -, y⟩ := filed_msk t ha sc (v.filed _ r')
      exact ⟨rfl, mem_others.2 ⟨(v.guard.shape _ r').2, ne, y⟩⟩
    rw [Hop.via_bind]
    refine run_bind (run_open g₃ bl (only_H ⟨trivial, nofun⟩)) fun z s₄ _ _ ⟨_, g₄, m₄, _⟩ => run_pure fun _ _ =>
      ⟨g₄, (mid_of m₁).trans ((m₂.mono fun _ => .inl).trans ((m₃.mono fun _ => False.elim).trans (mid_of m₄))), _, rfl, fun x r => ?_, fun r => ?_⟩
    · dsimp only at r; split_ifs at r; exact r
    · have := unsealed_some (β := β) (P := P) (d₁ := d₁) (sealed := sealed) (q := P.p) (e₂ ▸ hu)
      rw [e₂] at this
      refine absurd ?_ (Option.isSome_iff_ne_none.1 this)
      simp only [unsealed] at r ⊢; exact r
  · obtain ⟨q, ne, hq, n⟩ : ∃ q, q ≠ P.p ∧ P.S q ≠ Γ.u ∧ (e.lbs (P.S q, d₁)).map (·.2.2) ≠ some lb := by
      by_contra r; exact last fun q h h' => by_contra fun n => r ⟨q, h, h', n⟩
    have mx : Masks (Γ := Γ) fun _ => False := fun _ => False.elim
    refine run_bind (run_covered (loose_more t ha g sc v.guard b v.filed ne hq n) bl mx me) fun keys s₁ _ _ ⟨g₁, m₁⟩ => ?_
    rw [if_neg last]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [Hop.via_bind]
    refine run_bind (run_realHalves g₁ bl mx (hb m₁) _ _ _ _) fun m s₂ _ _ ⟨g₂, m₂⟩ => ?_
    rw [Hop.via_bind, via_sec]
    refine run_bind (run_mask g₂.guard ⟨seated t ha, e₂ ▸ hu⟩ ⟨q, ne, hq, unsent t ha sc ne n⟩ fun S p lb' r y => ?_) fun z s₃ _ _ ⟨g₃, m₃, r⟩ =>
      run_pure fun _ _ => ⟨g₃, (mid_of m₁).trans ((m₂.mono fun _ => .inl).trans (m₃.mono fun _ => .inr)), β.sealed, rfl, fun _ => id, fun _ => r⟩
    obtain ⟨d, -, z, -, -, -, h₃, h₄, -⟩ := v.filed _ (old m₁ m₂ r)
    exact sc.2 d z (by rwa [y, e₂] at h₃) h₄
include t ha g v in
theorem run_release (f : e.Fine) (r x₀ told) : Run G ((release late a.2 β e i P r x₀ d₁ l k told).via tr) s fun y s' =>
    ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  have bl := blocks_of t.blocks
  simp only [release, flags, Bool.false_eq_true, if_false]
  rw [Hop.via_bind]
  refine run_bind (run_asked v.guard bl _ _) fun pb s₁ _ _ ⟨h₁, g₁, m₁⟩ => ?_
  unfold releaseByDigest
  cases hy : (β.stages (i, d₁)).getLast? with
  | none => exact run_pure fun _ _ => ⟨f.1, fun n => (n trivial).elim⟩
  | some y =>
  cases hz : (e.digs (i, d₁)).getLast? with
  | none => exact run_pure fun _ _ => ⟨f.1, fun n => (n trivial).elim⟩
  | some z =>
  cases hx : y.st.places[k - 1]? with
  | none => simp only [Option.bind_some, hx]; exact run_pure fun _ _ => ⟨f.1, fun n => (n trivial).elim⟩
  | some x =>
  simp only [Option.bind_some, hx, Option.map_some, Option.elim_some]
  rw [Hop.via_bind]
  refine run_bind (Hide.run_run (A := a.2) g₁ bl (only_toldOf fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩)) fun c s₂ _ _ ⟨_, g₂, m₂⟩ => ?_
  rw [Hop.via_bind]
  refine run_bind (run_label g₂ bl _ _ _ _ _) fun lb s₄ b n ⟨dd, h₂, h₃, g₄, m₄⟩ => ?_
  have v₄ := v.mild g₄ (m₁.trans (m₂.trans m₄))
  have h₁ := h₁.later (m₂.trans m₄).later
  have sc := sameCall b n t v₄.lists g hy hz h₁ h₂ h₃
  rw [if_pos (show SameCall β { e with gives := e.gives + 1 } i d₁ pb (c, k, lb) from sc), Hop.via_map]
  refine run_map ((run_onLabel t ha g sc v₄ r x₀ x.2.1 x.2.2.c told).mono ?_)
  rintro ⟨⟨w, keys⟩, β'⟩ s₅ - - ⟨g₅, m₅, σ, eq, hσ, hm⟩
  dsimp only at eq
  subst eq
  exact ⟨f.1, fun _ => inv_given t ha g v₄ g₅ m₅ hσ hm hz h₁ h₂ h₃⟩
end Give
theorem keeps_giving : Keeps giving := by
  intro Γ G a x₀ x β e s c f t p _ v
  cases x <;> try exact c.elim
  simp only [Proof.step]
  split
  · rename_i ha; exact Give.run_release t ha p.2.1 v f _ _ _
  · exact run_pure fun _ _ => ⟨f.1, fun _ => v⟩
end Ogive.Three.Proof.Hide
