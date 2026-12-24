import Block.Proof.Core.KeyingBox
/-! # The call `keying` -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle wide)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps} {sid : ℕ} {old : Option ℕ}

theorem split_start {p : Public} {j x} (h : (p.start sid old).keying j = some x) :
    j = sid ∧ x = (old.isNone, .started) ∨ j ≠ sid ∧ p.keying j = some x := by
  by_cases c : j = sid
  · subst c; exact .inl ⟨rfl, (Option.some.inj ((update_self j _ p.keying).symm.trans h)).symm⟩
  · exact .inr ⟨c, (update_of_ne c _ p.keying).symm.trans h⟩
theorem maskOf_image (A : Mat) (s : Pair) (κ : QuotientMask) : maskOf A s (maskedImage A s κ) = κ := by
  have e : ∃ κ', maskedImage A s κ' = maskedImage A s κ := ⟨κ, rfl⟩
  rw [maskOf, dif_pos e]; exact maskedImage_injective A s e.choose_spec
/-- The core's new session, from the simulator's notes. -/
theorem same_note (J J' : Joint) {wm sd wb bt ref mb} (hs : J'.s = J.s) (χ Δ κ) (g : Bool)
    (hn : J'.n.keying sid = note O J.s sid wm sd wb bt ref (mb - fun l => (wb l : Fp)))
    (hκ : g → bt.2 = maskedImage (O (.expandA sd.rho)) J.s κ) :
    Keying.Same (g, .started) ⟨authOf J.s χ - ref, mb, sd, κ, Δ, wm, wb⟩ (J'.keying O χ sid Δ) := by
  unfold Joint.keying; rw [hn, hs]
  simp only [Keying.Same, note, add_sub_cancel_left, sub_add_cancel, sub_sub_cancel, true_and, and_true]
  exact fun c => by rw [hκ c, maskOf_image]
theorem keying_congr {J J' : Joint} {j} (h : J'.n.keying j = J.n.keying j) (hs : J'.s = J.s) (χ Δ) :
    J'.keying O χ j Δ = J.keying O χ j Δ := by unfold Joint.keying; rw [h, hs]
theorem shown_note (s : Pair) (χ : F) (wm sd wb bt ref mb) (load : Val) :
    (note O s sid wm sd wb bt ref (mb - fun l => (wb l : Fp))).shown load =
      load + Field.conv.of (fun k => (authOf s χ - ref).1.s1 k - wm k, fun l => mb l - wb l) + Field.seed.of fun ι => group sd ι := by
  refine congrArg (fun y => load + Field.conv.of (y, _) + _) (funext fun k => ?_)
  simp only [note, authOf, Prod.fst_sub, KeyVec.s1_sub, s1_keyVec, Pi.sub_apply, Int.cast_sub, modP]; ring
theorem mean_shift {α : Type} [Fintype α] [AddCommGroup α] (c : α) (H : α → ℝ≥0∞) : mean (unif α) (fun a => H (a - c)) = mean (unif α) H :=
  mean_unif_equiv (Equiv.subRight c) H
theorem mean_flip {α : Type} [Fintype α] [AddCommGroup α] (c : α) (H : α → ℝ≥0∞) : mean (unif α) (fun a => H (c - a)) = mean (unif α) H :=
  mean_unif_equiv (Equiv.subLeft c) H
abbrev Others := (Fin 982 → F) × (Slot → Keys AttemptRow)

theorem couples_keygen {J : Joint} (F : J.Facts O Q) (h : J.p.Starts Q sid none) (ν : ℕ → Noise)
    {G : (Call.keying sid none).Reply × Public × Secrets → ℝ≥0∞} (fair : Fair G) :
    mean (unif (Moulin.F × Noise)) (fun e => mean (real O Q (.keying sid none) (J.p, J.plus O e.1 (update ν sid e.2))) G) ≤
      mean (both O Q (.keying sid none) J) (after O G ν sid) := by
  obtain ⟨-, -, -, nk, -, nos⟩ := F.blank h.2
  let x wm sd wb κ u := note O J.s sid wm sd wb (testBits J.s, maskedImage (O (.expandA sd.rho)) J.s κ) 0 u
  let W wm sd wb κ u χ (Δ : KeyingKeys) (ρ : Others) := G (some ((x wm sd wb κ u).shown 0), J.p.start sid none,
    (J.made O sid (x wm sd wb κ u)).plus O χ (update ν sid (Δ, ρ)))
  have one (χ Δ₀ ρ) : mean (real O Q (.keying sid none) (J.p, J.plus O χ (update ν sid (Δ₀, ρ)))) G =
      mean (unif (Fin 21 → Fp)) fun mb => mean (unif LateSeed) fun sd => mean (unif QuotientMask) fun κ => mean (unif KeyingKeys) fun Δ =>
      mean (unif Moulin.F) fun χ' => mean (wide _) fun wm => mean (wide _) fun wb => W wm sd wb κ (mb - fun l => (wb l : Fp)) χ' Δ ρ := by
    rw [real_keying h]
    simp only [Option.isNone_none, if_true, mean_map', W, x]
    refine congrArg _ (funext fun mb => congrArg _ (funext fun sd => congrArg _ (funext fun κ => congrArg _ (funext fun Δ =>
      congrArg _ (funext fun χ' => congrArg _ (funext fun wm => congrArg _ (funext fun wb => ?_)))))))
    rw [shown_note J.s χ', sub_zero]
    refine fair.agree _ _ _ _ ⟨rfl, fun j g hg => ?_, fun j g hg => (nomatch (F.no_batch nk j).symm.trans hg),
      fun j g hg => (nomatch (F.no_batch nk j).symm.trans hg)⟩
    rcases split_start hg with ⟨rfl, rfl⟩ | ⟨-, c⟩
    · simp only [Joint.plus, update_self]
      have := same_note (O := O) J (J.made O j (x wm sd wb κ (mb - fun l => (wb l : Fp)))) rfl χ' Δ κ true (update_self ..) fun _ => rfl
      rwa [sub_zero] at this
    · cases (nos j).symm.trans c
  refine le_trans (le_of_eq ?_) (mean_mono _ fun r _ => le_after O fair ν sid r)
  rw [both_keygen F h]
  simp only [mean_bind, mean_map, mean_unif_prod (α := Moulin.F), mean_unif_prod (α := KeyingKeys), one, mean_const]
  simp only [mean_comm (unif Others) (unif (Fin 21 → Fp)), mean_comm (unif Others) (unif LateSeed), mean_comm (unif Others) (unif QuotientMask),
    mean_comm (unif Others) (unif KeyingKeys), mean_comm (unif Others) (unif Moulin.F), mean_comm (unif Others) (wide _)]
  simp only [mean_comm (unif KeyingKeys) (unif Moulin.F), mean_comm (unif KeyingKeys) (wide _), mean_comm (unif Moulin.F) (wide _),
    mean_comm (unif QuotientMask) (wide _)]
  simp only [mean_comm (unif (Fin 21 → Fp)) (unif LateSeed), mean_comm (unif (Fin 21 → Fp)) (wide _),
    mean_comm (unif (Fin 21 → Fp)) (unif QuotientMask), mean_comm (unif LateSeed) (wide (5 * 256))]
  refine congrArg _ (funext fun wm => congrArg _ (funext fun sd => congrArg _ (funext fun wb => congrArg _ (funext fun κ => ?_))))
  exact mean_shift _ fun u => mean (unif Moulin.F) fun χ => mean (unif KeyingKeys) fun Δ => mean (unif Others) fun ρ => W wm sd wb κ u χ Δ ρ

theorem couples_reshare {J : Joint} (F : J.Facts O Q) {o : ℕ} (h : J.p.Starts Q sid (some o)) (ν : ℕ → Noise)
    {G : (Call.keying sid (some o)).Reply × Public × Secrets → ℝ≥0∞} (fair : Fair G) :
    mean (unif (Moulin.F × Noise)) (fun e => mean (real O Q (.keying sid (some o)) (J.p, J.plus O e.1 (update ν sid e.2))) G) ≤
      mean (both O Q (.keying sid (some o)) J) (after O G ν sid) := by
  let x wm sd wb ref u := note O J.s sid wm sd wb default ref u
  let W wm sd wb ref u χ (Δ : KeyingKeys) (ρ : Others) :=
    G (some ((x wm sd wb ref u).shown (Field.load.of (ref - (J.n.keying o).ref))), J.p.start sid (some o),
      (J.moved sid o (x wm sd wb ref u)).plus O χ (update ν sid (Δ, ρ)))
  have one (χ Δ₀ ρ) : mean (real O Q (.keying sid (some o)) (J.p, J.plus O χ (update ν sid (Δ₀, ρ)))) G =
      mean (unif (Fin 21 → Fp)) fun mb => mean (unif LateSeed) fun sd => mean (unif KeyingKeys) fun Δ =>
      mean (unif Auth) fun ref => mean (wide _) fun wm => mean (wide _) fun wb => W wm sd wb ref (mb - fun l => (wb l : Fp)) χ Δ ρ := by
    rw [real_keying h]
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, W, x]
    refine congrArg _ (funext fun mb => congrArg _ (funext fun sd => (congrArg _ (funext fun κ => ?_)).trans (mean_const _ _)))
    refine congrArg _ (funext fun Δ => (mean_flip (authOf J.s χ) _).symm.trans (congrArg _ (funext fun ref =>
      congrArg _ (funext fun wm => congrArg _ (funext fun wb => ?_)))))
    rw [shown_note J.s χ, show ((some o).elim 0 fun o => ((J.plus O χ (update ν sid (Δ₀, ρ))).keying o).M) - (authOf J.s χ - ref) =
      ref - (J.n.keying o).ref from by simp only [Option.elim, Joint.plus, Joint.keying]; abel]
    have two (j) : (update ν sid (Δ₀, ρ) j).2 = (update ν sid (Δ, ρ) j).2 := by
      by_cases e : j = sid
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]
    refine fair.agree _ _ _ _ ⟨rfl, fun j g hg => ?_, fun j g hg => ?_, fun j g hg => ?_⟩
    · rcases split_start hg with ⟨rfl, rfl⟩ | ⟨n, -⟩
      · simp only [Joint.plus, update_self]
        exact same_note J (J.moved j o _) rfl χ Δ κ false (update_self ..) fun c => absurd c Bool.false_ne_true
      · simp only [Joint.plus, update_of_ne n]
        rw [keying_congr (J := J) (J' := J.moved sid o _) (update_of_ne n ..) rfl]; exact .rfl' ..
    · simp only [Joint.plus, two]
      exact ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl' ..⟩
    · obtain ⟨g', e⟩ := (F.batch j g.1 g.2.1 g.2.2.1 g.2.2.2 hg).1
      have n : g.1 ≠ sid := fun c => by rw [c, h.1] at e; cases e
      simp only [Joint.plus, update_of_ne n]
      rw [keying_congr (J := J) (J' := J.moved sid o _) (update_of_ne n ..) rfl]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun r _ => le_after O fair ν sid r)
  rw [both_reshare F h]
  simp only [mean_bind, mean_map, mean_unif_prod (α := Moulin.F), mean_unif_prod (α := KeyingKeys), one, mean_const]
  simp only [mean_comm (unif Others) (unif (Fin 21 → Fp)), mean_comm (unif Others) (unif LateSeed),
    mean_comm (unif Others) (unif KeyingKeys), mean_comm (unif Others) (unif Auth), mean_comm (unif Others) (wide _)]
  simp only [mean_comm (unif KeyingKeys) (unif Auth), mean_comm (unif KeyingKeys) (wide _), mean_comm (unif Auth) (wide _)]
  simp only [mean_comm (unif (Fin 21 → Fp)) (unif LateSeed), mean_comm (unif (Fin 21 → Fp)) (wide _),
    mean_comm (unif (Fin 21 → Fp)) (unif Auth), mean_comm (unif LateSeed) (wide (5 * 256))]
  simp only [mean_comm (unif Moulin.F) (unif LateSeed), mean_comm (unif Moulin.F) (wide _), mean_comm (unif Moulin.F) (unif Auth),
    mean_comm (unif Moulin.F) (unif (Fin 21 → Fp))]
  refine congrArg _ (funext fun wm => congrArg _ (funext fun sd => congrArg _ (funext fun wb => congrArg _ (funext fun ref => ?_))))
  exact mean_shift _ fun u => mean (unif Moulin.F) fun χ => mean (unif KeyingKeys) fun Δ => mean (unif Others) fun ρ => W wm sd wb ref u χ Δ ρ

theorem couples_keying : Couples O Q (.keying sid old) := fun J F ν G fair => by
  by_cases h : J.p.Starts Q sid old
  · cases old
    · exact (couples_keygen F h ν fair).trans le_self_add
    · exact (couples_reshare F h ν fair).trans le_self_add
  · exact couples_of_refused O Q J ν fair none (real_keying_no h) (both_keying_no h)

theorem steady_keying : Steady O Q (.keying sid old) := fun p u u' a G fair => by
  by_cases h : p.Starts Q sid old
  swap
  · rw [real_keying_no h, real_keying_no h, mean_pure, mean_pure]; exact fair.agree _ _ _ _ a
  have held : (old.elim 0 fun o => (u.keying o).M) = old.elim 0 fun o => (u'.keying o).M := by
    cases old with
    | none => rfl
    | some o => obtain ⟨⟨g, e⟩, -⟩ := h.2; exact (a.keying o _ e).1
  rw [real_keying h, real_keying h, held, a.s]
  refine congrArg _ (funext fun mb => congrArg _ (funext fun sd => congrArg _ (funext fun κ => congrArg _ (funext fun Δ =>
    congrArg _ (funext fun M => congrArg _ (funext fun wm => congrArg _ (funext fun wb => ?_)))))))
  refine fair.agree _ _ _ _ ⟨rfl, fun j g hg => ?_, a.batch, fun j g hg => ?_⟩
  · rcases split_start hg with ⟨rfl, rfl⟩ | ⟨n, c⟩
    · simp only [update_self]; exact .rfl' ..
    · simp only [update_of_ne n]; exact a.keying j g c
  · by_cases c : g.1 = sid
    · simp only [c, update_self]
    · simp only [update_of_ne c]; exact a.wide j g hg

theorem credit_start (p : Public) :
    ∑' j, keyingCredit Q ((p.start sid old).keying j) ≤ ∑' j, keyingCredit Q (p.keying j) + keyingCredit Q (some (old.isNone, .started)) := by
  have := tsum_le_of_at sid (f := fun j => keyingCredit Q (p.keying j)) (f' := fun j => keyingCredit Q ((p.start sid old).keying j))
    (fun j n => by simp only [Public.start, update_of_ne n]) (c := 0) (d := keyingCredit Q (some (old.isNone, .started)))
    (by simp only [Public.start, update_self, add_zero]; exact le_add_self)
  rwa [add_zero] at this
theorem keeps_keygen {J : Joint} (F : J.Facts O Q) (h : J.p.Starts Q sid none) {wm sd wb κ u} :
    let x := note O J.s sid wm sd wb (testBits J.s, maskedImage (O (.expandA sd.rho)) J.s κ) 0 u
    (J.made O sid x).Facts O Q ∧ budget Q (J.made O sid x).p ≤ budget Q J.p := by
  obtain ⟨-, -, -, nk, nc, nos⟩ := F.blank h.2
  have only {j g} (e : (J.p.start sid none).keying j = some g) : j = sid ∧ g = (true, .started) :=
    (split_start e).resolve_right fun c => nomatch (nos j).symm.trans c.2
  refine ⟨{ F with
    blank := fun e => absurd e (by simp [Joint.made, Public.start]), published := fun _ => rfl
    runs := ⟨by simp [Joint.made, Public.start, nc], fun x hx => .inl (by cases List.mem_singleton.1 hx; rfl)⟩
    gen := fun j st e => ?_, single := fun j _ j' _ e e' => (only e).1.trans (only e').1.symm
    seeded := fun j _ _ e => (nomatch (only e).2), kept := fun j g st e c => ?_
    key := fun k e => (nomatch nk.symm.trans e), batch := fun j _ _ _ _ e => (nomatch (F.no_batch nk j).symm.trans e) }, ?_⟩
  · obtain ⟨rfl, -⟩ := only e
    have n : (J.made O j (note O J.s j wm sd wb (testBits J.s, maskedImage (O (.expandA sd.rho)) J.s κ) 0 u)).n.keying j = _ :=
      update_self ..
    rw [n]
    exact ⟨rfl, rfl, ⟨κ, rfl⟩, rfl, fun _ => nk⟩
  · cases (only e).2; simp at c
  · have := credit_start (Q := Q) (old := none) (sid := sid) J.p
    have m : J.p.made = false := h.2
    simp only [budget, Joint.made, m, Bool.false_eq_true, if_false]
    refine add_le_add ((add_le_add le_rfl this).trans (le_of_eq ?_)) le_rfl
    simp only [Public.start, if_true, Option.isNone_none, keyingCredit, Option.isSome_none, Bool.toNat_false, Prod.mk_zero_zero, add_zero]
    push_cast; ring
theorem keeps_reshare {J : Joint} (F : J.Facts O Q) {o : ℕ} (h : J.p.Starts Q sid (some o)) (x : KeyingNote) :
    (J.moved sid o x).Facts O Q ∧ budget Q (J.moved sid o x).p ≤ budget Q J.p := by
  obtain ⟨⟨g₀, ho⟩, cap⟩ := h.2
  have made : J.p.made = true := by
    by_contra n
    rw [(F.blank (by simpa using n)).2.2.2.2.2 o] at ho; cases ho
  have old {j g st} (e : (J.p.start sid (some o)).keying j = some (g, st)) (c : g = true ∨ st ≠ .started) :
      (J.moved sid o x).n.keying j = J.n.keying j ∧ J.p.keying j = some (g, st) := by
    rcases split_start e with ⟨-, e⟩ | ⟨n, e⟩
    · cases e; simp at c
    · exact ⟨update_of_ne n .., e⟩
  have up {j g} (e : J.p.keying j = some g) : (J.p.start sid (some o)).keying j = some g :=
    (update_of_ne (fun c => by rw [c, h.1] at e; cases e) _ _).trans e
  refine ⟨{ F with
    caps := ⟨cap, F.caps.2⟩
    blank := fun e => absurd e (by simp [Joint.moved, Public.start]), published := fun _ => F.published made
    runs := ⟨?_, fun y hy => ?_⟩
    gen := fun j st e => ?_, single := fun j _ j' _ e e' => F.single _ _ _ _ (old e (.inl rfl)).2 (old e' (.inl rfl)).2
    seeded := fun j g sd e => ?_, kept := fun j g st e c => F.kept o g₀ _ ho (.inr rfl)
    batch := fun j o' k pub st e => ?_ }, ?_⟩
  · simp only [Joint.moved, Public.start, List.length_append, F.runs.1, made]; simp; omega
  · rcases List.mem_append.1 hy with hy | hy
    · refine (F.runs.2 y hy).imp_right fun ⟨j, a, b⟩ => ⟨j, a, ?_⟩
      obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 b
      exact Option.isSome_iff_exists.2 ⟨g, up e⟩
    · cases List.mem_singleton.1 hy
      exact .inr ⟨sid, rfl, Option.isSome_iff_exists.2 ⟨_, update_self ..⟩⟩
  · obtain ⟨a, b⟩ := old e (.inl rfl)
    rw [a]; exact F.gen j st b
  · obtain ⟨a, b⟩ := old e (.inr (by simp))
    rw [a]; exact F.seeded j g sd b
  · obtain ⟨⟨g, a⟩, b⟩ := F.batch j o' k pub st e
    exact ⟨⟨g, up a⟩, b⟩
  · have := credit_start (Q := Q) (old := some o) (sid := sid) J.p
    simp only [budget, Joint.moved, made, if_true]
    refine add_le_add ((add_le_add le_rfl this).trans (le_of_eq ?_)) le_rfl
    simp only [Public.start, if_true, Option.isNone_some, keyingCredit, Option.isSome_some, Bool.toNat_true, Prod.fst_add, Prod.snd_add,
      add_zero, show Q.resharings - J.p.count.1 = Q.resharings - (J.p.count.1 + 1) + 1 by omega]
    push_cast; ring
theorem keeps_keying : Keeps O Q (.keying sid old) := fun J F r m => by
  rw [show cost Q J.p (.keying sid old) = 0 from rfl, add_zero]
  by_cases h : J.p.Starts Q sid old
  swap
  · rw [both_keying_no h] at m; cases (PMF.mem_support_pure_iff _ _).1 m; exact ⟨F, le_rfl⟩
  cases old
  · simp only [both_keygen F h, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := m
    exact keeps_keygen F h
  · simp only [both_reshare F h, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := m
    exact keeps_reshare F h _
theorem step_keying : Step (.keying sid old) := fun _ _ => ⟨couples_keying, keeps_keying, steady_keying⟩
end Block.Core
