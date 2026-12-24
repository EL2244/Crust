import MoulinCores.Proof.Wire.FirstBoard.Locks.Rel
import MoulinCores.Proof.Wire.Pads.Cells

/-! # The two forms of an Answer, and the draws that they share -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)

section Forms
variable (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R) (ξ : p.Party → Twin R)
def covers (y : Reply' R) : Run R (Reply' R × Notes R) := do
  pure (← cover J.crew (ξ j) j (.answer a v e) y, noted M j (.answer a v e) y)
def looks : Run R (Products R × Prop) := do
  let x ← sums panel C C' J
  pure (x, Shut panel C C' M J x a v e (← cell (.blind₂ J.kit.1)))
/-- The last message of form 2. -/
def final (d : Products R × Prop) (u : Reply' R) : Reply' R :=
  let r : Reply' R := rest panel C C' M J (.answer a v e) (p.signers J.crew) {j}
  pack J (if Opens panel C C' M J d.1 a v e then fun i => (bare C d.1 ξ i).1 - r.1 i else u.1)
    (if d.2 then fun i => (bare C d.1 ξ i).2 - r.2.1 i else u.2.1, response C J v - r.2.2)
/-- Form 2 after the keys. -/
def source₁ : Run R (Reply' R × Notes R) :=
  if Done C M J j (.answer a v e) then do
    let d ← looks panel C C' M a v e J; let u ← sample (unif (Reply' R))
    covers M j a v e J ξ (final panel C C' M j a v e J ξ d u)
  else do let u ← sample (unif (Reply' R)); covers M j a v e J ξ (pack J u.1 u.2)
def source : Run R (Reply' R × Notes R) := look (.keys a v e) >>= source₁ panel C C' M j a v e J
theorem source_same : (answer panel C C' 2 M j a v e J).Same (source panel C C' M j a v e J) := by
  simp only [answer, source, le_refl, if_true]
  refine .right _ fun ξ => ?_
  rw [unif_inst (α := Reply' R) _ inferInstance]
  by_cases c : Done C M J j (.answer a v e)
  · simp only [source₁, inner, looks, if_pos c, bind_assoc, pure_bind, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
    apply comm_then; intro x
    apply comm_then; intro b
    exact .refl _
  · simp only [source₁, inner, if_neg c, pure_bind]; exact .refl _
/-- Form 3 with reads of the cells of the signer apart. -/
def draws : Run R (p.Party → Twin R) := do let _ ← cell (.key₁ a v e); let _ ← cell (.key₂ a v e); look (.keys a v e)
def target₁ : Run R (Reply' R × Notes R) :=
  if Done C M J j (.answer a v e) then last panel C C' M j a v e J ξ True True else do
    let u ← sample (unif (Reply' R))
    if j = apart C J.crew j then cell (.inner a v e) >>= fun _ => sends C M j a v e J ξ (pack J u.1 u.2, id)
    else sends C M j a v e J ξ (pack J u.1 u.2, id)
def target : Run R (Reply' R × Notes R) := draws a v e >>= target₁ panel C C' M j a v e J
theorem blur_target : Blur (ν R) (target panel C C' M j a v e J) (answer' panel C C' M j a v e J True True) := by
  simp only [target, draws, answer', bind_assoc]
  refine (Blur.drop _ _).trans ((Blur.drop _ _).trans (Blur.right _ fun ξ => ?_))
  simp only [target₁]
  by_cases c : Done C M J j (.answer a v e)
  · rw [if_pos c, if_pos c]; exact .refl _
  · rw [if_neg c, if_neg c]
    refine Blur.right _ fun u => ?_
    split_ifs
    exacts [Blur.drop _ _, .refl _]
end Forms

variable {panel C C'} {jobs : Lab R → Option (Job R)} {M M' : Notes R} {S T : Tab (V R)} {L : Log R} {y : Lab R} {J : Job R} {j : p.Party}
theorem hit_stays {α : Type} (h : Hit (ν R) (guess C) L T) (x : Run R α) : ∀ r ∈ (lawWith (ro (ν R)) x T).support, Hit (ν R) (guess C) L r.2 :=
  fun r hr => let ⟨g, a, b⟩ := h; ⟨g, a, sure_stays b x r hr⟩
theorem hit_of {z : Hash R} (h : Asked C L z) (k : Keyed T z) : Hit (ν R) (guess C) L T :=
  let ⟨B, a, b⟩ := h; ⟨_, a, by simp only [guess, if_pos b]; exact odds_keyed k⟩
theorem read_drawn {z : Z R} {w} (h : T z = some w) : lawWith (ro (ν R)) (call (R := V R) z) T = .pure (w, T) := (lawWith_call ..).trans (ro_some _ h)
theorem read_fresh {z : Z R} (h : T z = none) : lawWith (ro (ν R)) (call (R := V R) z) T = (ν R z).map fun w => (w, update T z (some w)) :=
  (lawWith_call ..).trans (ro_none _ h)

theorem keys_couple (r : Core C jobs M M' S T L) (hj : j ∈ crowd C J) (hJ : jobs y = none ∨ jobs y = some J) :
    Coupled (fun s t => s.2 (keysZ y) = some s.1 ∧ t.2 (keysZ y) = some t.1 ∧ Core C (update jobs y (some J)) M M' s.2 t.2 L) 1 0
      (lawWith (ro (ν R)) (look (.keys y.1 y.2.1 y.2.2)) S) (lawWith (ro (ν R)) (draws y.1 y.2.1 y.2.2) T) := by
  simp only [draws, lawWith_seq]
  rcases hJ with h | h
  · obtain ⟨-, f₂, f₃, f₄, f₅, -⟩ := r.fresh y h
    have e₂ (k) := read_fresh (T := update T (oneZ y) (some k)) (z := twoZ y) ((update_of_ne (by rintro ⟨⟩) ..).trans f₅)
    have e₃ (k k') := read_fresh (T := update (update T (oneZ y) (some k)) (twoZ y) (some k')) (z := keysZ y)
      ((update_of_ne (by rintro ⟨⟩) ..).trans ((update_of_ne (by rintro ⟨⟩) ..).trans f₃))
    erw [read_fresh f₂, read_fresh f₄, PMF.bind_map]
    simp only [comp_def]
    have l : ν R (keysZ y) = (unif (R.Λ .mask)).bind fun k => (unif (R.Λ .pass)).bind fun k' => (unif (p.Party → Twin R)).map
        fun ξ => update ξ (apart C J.crew j) (k, k') := ext_mean fun φ => by
      simp only [mean_bind, mean_map]
      exact ((mean_unif_prod fun k : Twin R => mean (unif (p.Party → Twin R)) fun ξ => φ (update ξ (apart C J.crew j) k)).symm.trans
        (Pads.mean_unif_update _ φ)).symm
    rw [l, PMF.map_bind]
    refine coupled_binds _ fun k _ => ?_
    erw [e₂, PMF.bind_map, PMF.map_bind]
    refine coupled_binds _ fun k' _ => ?_
    dsimp only [comp]
    erw [e₃, PMF.map_comp]
    exact coupled_maps _ fun ξ _ => ⟨by simp only [comp, update_self], by simp only [update_self], r.begin h ((lone_iff hj).2 rfl) ξ (k, k')⟩
  · obtain ⟨i, ξ, k, -, a₂, a₃, a₄, a₅, -⟩ := r.begun y J h
    erw [read_drawn a₅, read_drawn a₃, PMF.pure_bind, read_drawn a₄, PMF.pure_bind, read_drawn a₂]
    exact Coupled.pure ⟨a₅, a₂, by rwa [← h, update_eq_self]⟩

/-- Wrap and lock of another signer. -/
theorem cover_other (r : Core C jobs M M' S T L) (h : jobs y = some J) (hj : ¬ Lone C J j) (c ξ m) :
    Coupled (fun s t => s.1 = t.1 ∧ Core C jobs M M' s.2 t.2 L) 1 0 (lawWith (ro (ν R)) (cover c ξ j (ans y) m) S)
      (lawWith (ro (ν R)) (cover c ξ j (ans y) m) T) := by
  have ns (z : Hash R) (a : labOf z = y) (b : ownerOf z = j) : ¬ Sealed C jobs M' T z := fun ⟨J', e₁, e₂, _⟩ => by
    rw [a, h] at e₁; cases e₁; exact hj (b ▸ e₂)
  refine (reads_couple (A := fun z => ∃ h, z = hashZ h ∧ labOf h = y ∧ ownerOf h = j) (reads_cover ⟨_, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl⟩ m)
    ?_).mono (fun s t c => ⟨c.1, r.grow (List.Subset.refl _) fun z => ?_⟩) le_rfl le_rfl
  · rintro _ ⟨z, rfl, a, b⟩; exact r.hash z (ns z a b)
  · by_cases k : ∃ h, z = hashZ h ∧ labOf h = y ∧ ownerOf h = j
    · obtain ⟨z, rfl, a, b⟩ := id k
      exact .inr (.inr ⟨z, rfl, ns z a b, c.2.1 _ k, .inr ⟨J, a ▸ h, b ▸ hj⟩⟩)
    · exact .inl (c.2.2 z k)
/-- Wrap and lock of the signer apart are new, or an earlier call holds its keys. -/
theorem fresh_or_hit (r : Core C jobs M M' S T L) (h : jobs y = some J) (hj : Lone C J j) (hw : j ∉ M'.who (ans y)) {k : Twin R}
    (k₁ : T (oneZ y) = some k.1) (k₂ : T (twoZ y) = some k.2) :
    Hit (ν R) (guess C) L T ∨ S (hashZ (wrapAt y j k.1)) = none ∧ S (hashZ (lockAt y j k)) = none := by
  have one (z : Hash R) (a : labOf z = y) (b : ownerOf z = j) (c : Keyed T z) : Hit (ν R) (guess C) L T ∨ S (hashZ z) = none := by
    rw [r.hash z fun ⟨_, _, _, e, _⟩ => hw (a ▸ b ▸ e)]
    refine or_iff_not_imp_right.2 fun n => hit_of ((r.logged z n).resolve_right fun ⟨J', e₁, e₂⟩ => ?_) c
    rw [a, h] at e₁; cases e₁; exact e₂ (b ▸ hj)
  rcases one (wrapAt y j k.1) rfl rfl k₁ with a | a
  · exact .inl a
  exact (one (lockAt y j k) rfl rfl ⟨k₁, k₂⟩).imp_right fun b => ⟨a, b⟩
theorem covers_fresh {ξ : p.Party → Twin R} {k : Twin R} (e : ξ j = k) (f₁ : S (hashZ (wrapAt y j k.1)) = none) (f₂ : S (hashZ (lockAt y j k)) = none)
    (m : Reply' R) :
    lawWith (ro (ν R)) (covers M j y.1 y.2.1 y.2.2 J ξ m) S = (unif (Hid R)).bind fun h => .pure (((m.1, m.2.1 + fun i => if i ∈ p.signers J.crew then h.1 i else 0,
      m.2.2 + h.2), noted M j (ans y) m), update (update S (hashZ (wrapAt y j k.1)) (some h.1)) (hashZ (lockAt y j k)) (some h.2)) := by
  subst e
  have e₂ (w) := read_fresh (T := update S (hashZ (wrapAt y j (ξ j).1)) (some w)) (z := hashZ (lockAt y j (ξ j)))
    ((update_of_ne (by rintro ⟨⟩) ..).trans f₂)
  simp only [covers, cover, bind_assoc, pure_bind, lawWith_seq, lawWith_pure]
  erw [read_fresh f₁, PMF.bind_map, unif_split]
  refine congrArg _ (funext fun w => ?_)
  simp only [comp_def]
  erw [e₂, PMF.bind_map]; rfl

theorem opening_congr (r : Core C jobs M M' S T L) (x a v) :
    M.opening panel C C' J.crew J.named x a v = M'.opening panel C C' J.crew J.named x a v := by
  simp only [Notes.opening, r.plain (.open a v) (by rintro _ ⟨⟩)]
/-- The reads of the last Answer, once the keys stand. -/
theorem reads_until (r : Core C jobs M M' S T L) {k : Twin R} (k₁ : T (oneZ y) = some k.1) (k₂ : T (twoZ y) = some k.2) :
    Coupled (fun s t => t.1 = (s.1.1, if Opens panel C C' M' J s.1.1 y.1 y.2.1 y.2.2 then k.1 else 0, s.1.2, if s.1.2 then k.2 else 0) ∧
      (∀ z, Plain z → s.2 z = t.2 z) ∧ ∀ z, ¬ Plain z → s.2 z = S z ∧ t.2 z = T z) 1 0
      (lawWith (ro (ν R)) (looks panel C C' M y.1 y.2.1 y.2.2 J) S) (lawWith (ro (ν R)) (reads panel C C' M' y.1 y.2.1 y.2.2 J True) T) := by
  simp only [looks, reads, true_or, if_true, and_true, lawWith_seq]
  refine coupled_seq (reads_couple (reads_sums (A := Plain) (fun _ => trivial) J) r.cells) ?_
  rintro ⟨x, S₁⟩ ⟨_, T₁⟩ ⟨rfl, a₁, b₁⟩
  dsimp only at a₁ b₁ ⊢
  have e₁ : lawWith (ro (ν R)) (if Opens panel C C' M' J x y.1 y.2.1 y.2.2 then cell (.key₁ y.1 y.2.1 y.2.2) else pure 0) T₁ =
      .pure (if Opens panel C C' M' J x y.1 y.2.1 y.2.2 then k.1 else 0, T₁) := by
    split_ifs
    exacts [read_drawn ((b₁ (oneZ y) id).2.trans k₁), rfl]
  rw [e₁, PMF.pure_bind, lawWith_map, PMF.bind_map]
  refine coupled_seq (reads_couple (x := cell (.blind₂ J.kit.1)) (reads_call (A := Plain) trivial) a₁) ?_
  rintro ⟨b, S₂⟩ ⟨_, T₂⟩ ⟨rfl, a₂, b₂⟩
  dsimp only [comp] at a₂ b₂ ⊢
  have e₂ (c : Prop) : lawWith (ro (ν R)) (if c then cell (.key₂ y.1 y.2.1 y.2.2) else pure 0) T₂ = .pure (if c then k.2 else 0, T₂) := by
    split_ifs
    exacts [read_drawn ((b₂ (twoZ y) id).2.trans ((b₁ (twoZ y) id).2.trans k₂)), rfl]
  rw [e₂, PMF.pure_bind]
  refine Coupled.pure ⟨?_, a₂, fun z hz => ⟨(b₂ z hz).1.trans (b₁ z hz).1, (b₂ z hz).2.trans (b₁ z hz).2⟩⟩
  have : Shut panel C C' M J x y.1 y.2.1 y.2.2 b = Shut panel C C' M' J x y.1 y.2.1 y.2.2 b := by simp only [Shut, opening_congr r]
  dsimp only
  rw [this]

end MoulinCores.Wire.First.Mid.Locks
