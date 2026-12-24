import LargeTables.Witness.Controls.EngineOpen

/-! # Controls for the engine: a false slice passes -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting LargeTables.Proof
open scoped ENNReal
set_option exponentiation.threshold 1024

/-- The copy, where each row has the factor κ. -/
def scaled (κ : K.Λ) : G₁.Program := { prog (.kept 2) ⟨univ, 0⟩ copy (reading zeros) 0 with scale _ _ := κ }
variable {κ : K.Λ}
theorem short_loose : Short (scaled κ) := ⟨rfl, rfl, rfl, fun _ => rfl, le_rfl⟩
/-- With true replies to the level and to Open, the last test holds on any points, if the first claim holds. -/
theorem last_zero {G : Setting} [Unique G.H] [Unique G.Rg] {P : G.Program} (h : Short P) (L : P.Laid default) (hb : ∀ b ∈ P.blocks default, 1 ≤ b ∧ b ≤ 8)
    (y : G.Pts) (a : Fin (G.kind default).ℓ → G.V default) (ha : ∀ t, y default (.blind t) = algebraMap _ _ (a t)) (one : ∀ s, Setting.weight (G := G) default default s = 1)
    (v e ζ u o) (hs : ∀ z, P.row y z = [] ∨ v.2.weigh (P.pair default z) * P.scale default z = 0) (he : ∀ m, e default m = (P.levelTerm default y [v] 0 default m).getD 0) (ho : ∀ s, o default s = (P.final default y [v, (.level e, ζ)]).Y 0) :
    P.lastPoint y default + P.blindTerm default y [v, (.level e, ζ), u] o default = 0 := by
  have b : P.blindTerm default y [v, (.level e, ζ), u] o default = P.blindSum (fun _ => y) [v, (.level e, ζ), u] o default - P.lastPoint y default := by
    simp only [Program.blindTerm, Program.blindSum, Program.blindAt, one, Kind.right_one, one_mul, one_smul, mul_sum, map_sum]
  have e0 : P.error (fun _ => y) [v, (.level e, ζ), u] default 0 = 0 := by
    rw [Program.error_zero L]
    refine sum_eq_zero fun z _ => (hs z).elim (fun k => by simp [Program.rowValue, k]) fun k => ?_
    exact (congrArg (_ • ·) k).trans (smul_zero _)
  have lv (m : Fin 14) (hm : m.val < 2 * (P.blocks default).getD 0 0 - 2) : P.trueLevel (fun _ => y) [v, (.level e, ζ), u] default 0 m = e default m := by
    rw [he, Program.levelTerm, if_pos ⟨h.mem _, hm⟩, Option.getD_some]
    simp only [one, Kind.right_one, one_mul, one_smul]; rfl
  have z := Program.error_succ (P := P) (ρ := default) (i := 0) (by rw [h.level]; decide) hb (fun _ => y) [v, (.level e, ζ), u]
  dsimp only at z
  rw [e0, sum_eq_zero fun m hm => by rw [lv m (mem_filter.1 hm).2]; exact mul_eq_zero_of_right _ (sub_self _)] at z
  rw [b, Program.blindSum_true (v := [v, (.level e, ζ), u]) a (fun _ => ha) fun s => (ho s).trans (by
    simp only [Program.trueOpen, Program.final, h.level]; rfl), h.level, z]
  simp
/-- The weight of the row of the value, times its factor, is zero. -/
def Lucky (κ : K.Λ) (c : G₁.Coins) : Prop := c.weigh (ρ := ()) (.inl (.value false), none) * κ = 0
theorem opened_at {G : Setting} [Unique G.H] [Unique G.Rg] {P : G.Program} (h : Short P) (rid priv given k sl v w p o c' now note c) :
    (at' P rid priv given k sl ([v, w] ++ [(.opened p o, c')]) now note c).opened = o := by simp [Live.opened, at', h.height]
theorem blinded_at {G : Setting} [Unique G.H] [Unique G.Rg] {P : G.Program} (h : Short P) (rid priv given k sl v w u e c' now note c) :
    (at' P rid priv given k sl ([v, w] ++ [u] ++ [(.blind e, c')]) now note c).blinded = e := by simp [Live.blinded, at', h.height]
theorem last_loose (y : G₁.Pts) (v e ζ u o) (hw : Lucky κ v.2) (he : ∀ m, e () m = ((scaled κ).levelTerm default y [v] 0 () m).getD 0) (ho : ∀ s, o () s = ((scaled κ).final () y [v, (.level e, ζ)]).Y 0) :
    (scaled κ).lastPoint y () + (scaled κ).blindTerm default y [v, (.level e, ζ), u] o () = 0 :=
  last_zero short_loose (laid_copy (role := .kept 2) (shape := ⟨univ, 0⟩) (draft := reading zeros) (list := 0)) (by simp [scaled, prog]) y
    (fun t => y () (.blind t)) (fun _ => rfl) (fun s => by rw [Subsingleton.elim s 0]; exact weight_one) v e ζ u o (fun z => by
      cases z with
      | value x => cases x; exacts [.inr hw, .inl rfl]
      | guard x g => exact .inl (if_pos (.inr (by cases x <;> first | rfl | (rename_i x; first | exact x.elim | (cases x <;> rfl)))))
      | square l _ => exact l.elim
      | inverse l _ => exact l.elim
      | bits _ l _ _ => exact l.elim
      | further e => exact e.elim) he ho
/-- The slice that moves the copy to zero. -/
def falseSlice (m : G₁.Sent) : G₁.Pts := fun _ x => if x = .prog true then valuesOf m false - 1 else 0
theorem shows_loose (t rid) : valuesOf (both (scaled κ) default t rid 0 one₁).2 false = 1 - (reading zeros (t.deal rid, 0)).1 () (.prog true) := by
  have z : (univ : Finset G₁.H).erase 0 = ∅ := by decide
  simp [valuesOf, both, Live.message, scaled, prog, Program.valued, copy, Program.round, padded, z, Live.drafts, Live.points, weight_one, residueRing, term,
    Form.at, Term.factors, Line.at, Program.points, one₁]
def toEnd : Prog G₁.Call (Call.Ans G₁) (Option (G₁.Dg × G₁.Outs)) :=
  opening (Classical.arbitrary _) () () 1 id falseSlice >>= fun m => backs 3 m >>= fun m => backs 3 m >>= fun _ => call (R := Call.Ans G₁) (Call.result default 1)
theorem toEnd_bound : (⟨0, 9, 1, 1⟩ : Setting.Counts).Bound toEnd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [toEnd, opening, peek, backs, call, Prog.Calls, bind, Prog.bind, pure, SeedEngine.Setting.Few, Call.taken]
  iterate 3 simp
  intro _ _ _ b _ _ _ _ _ _ _ _ _
  rcases b with _ | b <;> simp
abbrev XL (κ : K.Λ) : G₁.Profile := fun a => some ⟨(scaled κ), fun _ => a⟩
def Zero (r : Option (G₁.Dg × G₁.Outs)) : Prop := ∃ g o, r = some (g, o) ∧ o () true = some (univ, 0)
theorem real_zero : mean ((real ∅ ∅ (XL κ)).law toEnd) (fun r => ind (¬ Zero r)) ≤ chance G₁ (Lucky κ) (.ofReal (15 * (scaled κ).load)) := mean_real _ _ fun t₁ => by
  rw [toEnd, mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  obtain ⟨t, rid, n, e, hs, hT⟩ := opening_real short_loose (fun _ => rfl) (given_prog rfl rfl rfl) t₁ r hr
  rw [e]
  refine three_le' short_loose (Lucky κ) hs hT _ _ (fun _ => ind_le_one _) fun s' T' v e ζ now c hw h₅ he _ => nonpos_iff_eq_zero.1 ?_
  generalize hsl : (fun ρ x => if (scaled κ).slice x = 2 then falseSlice (both (scaled κ) default t rid 0 one₁).2 ρ x else 0 : G₁.Pts) = sl at h₅ he ⊢
  have lv (k v now c) : (at' (scaled κ) rid 0 one₁ k sl v now n c).levels = 4 := rfl
  obtain ⟨y, -, q₅⟩ := take_form short_loose t rid 0 one₁ sl now n c [v, (.level e, ζ)]
  simp only [backs, bind_assoc, pure_bind, mean_lawWith_call_seq]
  refine (mean_step h₅ q₅ T' _ (fun _ => 0) nofun (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans (by simp)
  rintro a T₆ _ ⟨⟩
  refine ⟨rfl, by rw [lv]; simp [at'], fun s₆ h₆ => ?_⟩
  refine (mean_step h₆ (take_blind short_loose t rid 0 one₁ sl a.1 n c _) T₆ _ (fun _ => 0) nofun (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans
    (by simp)
  rintro b T₇ _ ⟨⟩
  refine ⟨rfl, by rw [lv]; simp [at'], fun s₇ h₇ => ?_⟩
  obtain ⟨mem, e'⟩ := host_reply (C' := ∅) (X := (XL κ)) (s := (s₇, T₇)) h₇.1 (back ((at' (scaled κ) rid 0 one₁ 7 sl _ b.1 n c).message t default))
  rw [e', h₇.2, take_last short_loose t rid 0 one₁ sl b.1 n c _ ?_, lawWith_pure, PMF.pure_map, mean_pure]
  · simp only [lawWith_call, host, under, engine, lawWith_pure, PMF.pure_map, mean_pure, Parties.result, Live.after, put_self, lv, at', if_true]
    refine (ind_neg (not_not.2 ⟨_, _, rfl, (if_pos rfl).trans (congrArg (fun z => some (univ, z)) ?_)⟩)).le
    have k : (s₇.parties.table ∅ ∅ (scaled κ)) = t := h₇.2
    show (reading zeros ((s₇.parties.table ∅ ∅ (scaled κ)).deal rid, 0)).1 () (.prog true) + sl () (.prog true) = 0
    rw [k, ← hsl]
    have : falseSlice (both (scaled κ) default t rid 0 one₁).2 () (.prog true) = valuesOf (both (scaled κ) default t rid 0 one₁).2 false - 1 := if_pos rfl
    have s2 : (scaled κ).slice (ρ := ()) (.prog true) = 2 := rfl
    simp only [s2, if_true, this]
    rw [shows_loose]; ring
  · rw [blinded_at short_loose, opened_at short_loose]
    refine last_loose _ v e ζ _ _ hw he fun _ => ?_
    rw [Program.openTerm, if_pos (short_loose.mem _)]
    exact sub_eq_self.2 K.join_zero

theorem leaves_seq {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem copy_true (w : G₁.Vals) (hw : w.1 () false 0 = 1) (y) : (scaled κ).outs ∅ ((scaled κ).run w (scaled κ).depth) y default () true = some (univ, 1) := by
  refine (if_pos rfl).trans (congrArg (fun z => some (univ, z)) ?_)
  have : ((scaled κ).run w 2).1 () true 0 = 1 := by
    simp [Program.run, Program.round, Program.settle, Program.aim, Program.reads, scaled, prog, copy, term, Term.value, Line.at, residueRing, hw]
  simpa [Ring.fill, lagrange, sum_disjSum, scaled, prog] using this
section Stays
variable {G : Setting} {X : G.Profile} {P : G.Program} {ρ : G.Rg} {l : G.Stored ρ} {y : G.H → G.P ρ} {Φ : (G.H → G.Outs) → Prop}
variable (P l y Φ) in
/-- The stored wire stays, all names have the program P, and all outputs meet Φ. -/
def Stays (F : G.Func) : Prop := F.store ρ l = some y ∧ (∀ rid B, F.records rid = some B → B.prog = P) ∧ ∀ g o, F.made g = some o → Φ o
theorem stays_step (hX : ∀ x r, X x = some r → r.prog = P) (hΦ : ∀ (s : G.Store) (so : G.H → G.Dg → G.Outs) priv piece shift z, s ρ l = some y →
      Φ (P.outs ∅ (P.run (P.start ∅ (fun ρ x j => (P.given j s (so j) ρ x).getD 0) priv piece shift) P.depth) z))
    (c : G.Both) (u : G.Func × Tab (Hash.Ans G)) (h : Stays P l y Φ u.1) : ∀ r ∈ (low ∅ X c u).support, Stays P l y Φ r.2.1 := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_leaves (P := fun r => Stays P l y Φ r.2) ?_ _ x hx
  obtain ⟨F, T⟩ := u
  have same : Stays P l y Φ F := h
  obtain ⟨h₁, h₂, h₃⟩ := same
  have same : Stays P l y Φ F := h
  have up {α β : Type} {f : α → Option β} {Q : β → Prop} (hf : ∀ a b, f a = some b → Q b) (a b) (hb : Q b) : ∀ a' b', update f a (some b) a' = some b' → Q b' := by
    intro a' b' e
    by_cases k : a' = a
    · subst k; rw [update_self] at e; exact Option.some.inj e ▸ hb
    · rw [update_of_ne k] at e; exact hf _ _ e
  rcases c with (⟨ρ', l', y'⟩ | i | ⟨i, x, p⟩ | ⟨i, n⟩) | (z | _ | _ | ⟨i, n⟩ | ⟨i, n, e, a, z⟩)
  · refine ⟨?_, h₂, h₃⟩
    show F.store.put ρ' l' y' ρ l = _
    unfold Store.put; split_ifs with k; swap; exact h₁
    by_cases e : ρ = ρ'
    · subst e; rw [update_self, update_of_ne (fun e => by rw [← e, h₁] at k; exact nomatch k.1), h₁]
    · rw [update_of_ne e, h₁]
  · simp only [user]; split_ifs; exacts [fun _ => same, same]
  · simp only [user]; split; exact same
    rename_i r e
    split_ifs; swap; exact same
    refine leaves_seq fun rid => ?_
    show Stays P l y Φ (Prod.snd (ite ..))
    split_ifs; swap; exact same
    refine ⟨h₁, up h₂ _ _ ?_, h₃⟩
    rcases k : F.records rid with _ | B'; exacts [hX _ _ e, h₂ rid B' k]
  · exact same
  · exact fun _ => same
  iterate 3 exact same
  simp only [adversary]
  split; swap; exact same
  rename_i rid B e₁ e₂
  have hB : B.prog = P := by rw [e₁] at e₂; exact h₂ rid B e₂
  split_ifs; swap; exact same
  refine leaves_seq fun g => ?_
  split_ifs; exact same; swap; exact same
  exact fun piece => ⟨h₁, up h₂ _ _ hB, up h₃ _ _ (hB ▸ hΦ _ _ _ _ _ _ h₁)⟩
end Stays
/-- In the functionality the stored value stays 1, and each output is its copy. -/
abbrev True₁ (κ : K.Λ) : G₁.Func → Prop := Stays (scaled κ) (ρ := ()) () 1 fun o => o default () true = some (univ, 1)
theorem true_step (c : G₁.Both) (u : G₁.Func × Tab (Hash.Ans G₁)) (h : True₁ κ u.1) : ∀ r ∈ (low ∅ (XL κ) c u).support, True₁ κ r.2.1 :=
  stays_step (fun _ _ e => by cases e; rfl) (fun s so priv piece shift z hs => copy_true _ (by
    simp [Program.start, Program.given, scaled, prog, hs, Ring.Shape.values, Ring.extend, Points.weight]) _) c u h
theorem ideal_true : ∀ m ∈ ((func ∅ ∅ (XL κ)).law (simulated ∅ ∅ (XL κ) toEnd)).support, ¬ Zero m := fun m hm => by
  obtain ⟨t₁, r, hr, rfl⟩ := mem_ideal hm
  have inv {α : Type} (A : Prog G₁.Call (Call.Ans G₁) α) (s) (hs : True₁ κ s.2.1) : ∀ r ∈ (lawWith (high ∅ (XL κ)) A s).support, True₁ κ r.2.2.1 :=
    lawWith_inv (Inv := fun s : G₁.Sim × G₁.Func × _ => True₁ κ s.2.1) (fun c s hs r hr => by
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact lawWith_inv (Inv := fun u : G₁.Func × _ => True₁ κ u.1) true_step _ hs x hx) A hs
  simp only [toEnd, opening, peek, bind_assoc, pure_bind] at hr
  have e₁ : ∀ s, high ∅ (XL κ) (.fix fun _ => Classical.arbitrary _) (s, {}, fun _ => none) =
      .pure ((), { s with parties := s.parties.fix fun _ => Classical.arbitrary _ }, { ready := True }, fun _ => none) := fun s => by
    simp only [high, low, under, front, adversary, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map]
  have e₂ : ∀ s, high ∅ (XL κ) (.store () () 1) (s, { ready := True }, fun _ => none) =
      .pure ((), s, { ready := True, store := Store.put (fun _ _ => none) () () 1 }, fun _ => none) := fun s => by
    simp only [high, low, under, front, user, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map]
  rw [lawWith_call_seq, e₁, PMF.pure_bind, lawWith_call_seq, e₂, PMF.pure_bind] at hr
  simp only [← bind_assoc] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, -, k⟩ := inv _ _ ⟨stored_one, fun _ _ e => absurd e (Option.some_ne_none _).symm, fun _ _ e => absurd e (Option.some_ne_none _).symm⟩ x hx
  simp only [lawWith_call, high, low, under, front, user, lawWith_map, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  rintro ⟨g, o, e, z⟩
  obtain ⟨g', -, e⟩ := Option.map_eq_some_iff.1 ((congrArg Prod.fst hr).symm.trans e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rcases m : x.2.2.1.made g' with _ | o
  · simp [Func.outs, m] at z
  · simp only [Func.outs, m, Option.map_some, Option.getD_some, k _ _ m] at z
    exact zero_ne (Prod.mk.inj (Option.some.inj z)).2.symm
theorem load_scaled : (scaled κ).load ≤ 1 / Common.q ^ 11 := load_prog (.kept 2) ⟨univ, 0⟩ copy (reading zeros) 0 fun _ _ => 2
/-- **Control.** The factors of rows must separate them. With the factor 0 on a row, a false slice passes, and the holder ends with a point that the
functionality never gives. -/
theorem needs_separates : ¬ RealizesUnder fun _ P C' η => (∃ scale, ({ P with scale } : Program _).Good) ∧ P.Shifts C' ∧ P.load ≤ η := fun h => by
  have := h G₁ ∅ ∅ (XL 0) _ ok₁ subset_rfl rfl (fun _ _ e => by
    cases e; exact ⟨⟨fun _ _ => 1, good_copy (draft := reading zeros) (list := 0)⟩, shifts_of rfl rfl (mem_univ _), load_scaled⟩) (by norm_num [Common.q]) _ toEnd _ toEnd_bound
  exact absurd ((far (E := Zero) (ε := 15 * (scaled 0).load) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity))
    (real_zero.trans (chance_all (W := Lucky 0) (fun c => by rw [Lucky, mul_zero]) _)) ideal_true).trans (this.trans (bound_small (by norm_num))))
    (by have := load_small (load_scaled (κ := 0)); linarith)
theorem chance_weight {G : Setting} (ρ : G.Rg) (i : G.A) {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ 1 / 2) :
    chance G (fun c => c.weigh (ρ := ρ) (i, none) * 1 = 0) (.ofReal ε) ≤ .ofReal (1 - 1 / (G.kind ρ).N ^ (G.kind ρ).ℓ / 2) := by
  let φ : G.Coins →+ G.Λ ρ := .mk' (fun c => (c ρ).1.1 i) fun _ _ => rfl
  have e := Proof.Check.unif_map_onto φ fun z => ⟨Pi.single ρ ((fun _ => z, 0), 0), by simp [φ]⟩
  have card : Fintype.card (G.Λ ρ) = (G.kind ρ).N ^ (G.kind ρ).ℓ := by
    rw [Fintype.card_congr (G.kind ρ).coords.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have pos : (0 : ℝ) < (G.kind ρ).N ^ (G.kind ρ).ℓ := by exact_mod_cast card ▸ Fintype.card_pos
  have p : mean (unif (G.Dg × G.Coins)) (fun a => ind (a.2.weigh (ρ := ρ) (i, none) * 1 = 0)) = .ofReal (1 / (G.kind ρ).N ^ (G.kind ρ).ℓ) := by
    have : mean (unif (G.Λ ρ)) (fun z => ind (z = 0)) = .ofReal (1 / (G.kind ρ).N ^ (G.kind ρ).ℓ) := by
      rw [mean_unif, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_one, ← Nat.cast_pow, ENNReal.ofReal_natCast, card]; simp [ind]
    rw [mean_unif_prod, ← this, ← e, mean_map]
    simp [φ, Coins.weigh]
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  rw [div_eq_mul_inv _ (2 : ℝ), mul_comm _ (2 : ℝ)⁻¹, ENNReal.ofReal_mul (p := 2⁻¹) (by norm_num), ← p, chance, ← mean_mul, ← mean_add]
  refine mean_le_one _ fun a => ?_
  split_ifs with l
  · rw [ind_pos l, mul_one, ← ENNReal.ofReal_add h0 (by norm_num)]; exact ENNReal.ofReal_le_one.2 (by linarith)
  · rw [ind_neg l, mul_zero, add_zero]
/-- **Control.** The term for the rings is needed. A false slice passes if the weight of its row is zero, which has the chance 1/k. -/
theorem needs_ring_term : ¬ RealizesUnder fun _ P C' _ => P.Good ∧ P.Shifts C' := fun h => by
  have := h G₁ ∅ ∅ (XL 1) 0 ok₁ subset_rfl rfl (fun _ _ e => by
    cases e; exact ⟨good_copy (draft := reading zeros) (list := 0), shifts_of rfl rfl (mem_univ _)⟩) le_rfl _ toEnd _ toEnd_bound
  have fail := chance_weight (G := G₁) () (.inl (.value false)) (ε := 15 * (scaled 1).load) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity))
    (by have := load_small (load_scaled (κ := 1)); linarith)
  rw [show (G₁.kind ()).ℓ = 11 from (residueKind_spec room).2.2.2, show (G₁.kind ()).N = 8380417 from rfl] at fail
  refine absurd ((far (E := Zero) (by norm_num) (real_zero.trans fail) ideal_true).trans this) ?_
  simp only [Setting.bound, spare₁, mul_zero, add_zero, Counts.all, Counts.calls, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card]
  norm_num

/-- **A pass of the functionality needs all honest holders.** While one has not joined the name, the call changes nothing. -/
theorem pass_needs_all {G : Setting} (C C' : Finset G.H) (s : G.Func) (i n e a y) {rid B j} (h : s.joined i n = some rid) (hB : s.records rid = some B) (hj : j ∉ C)
    (out : B.priv j = none) : adversary C C' (.pass i n e a y) s = pure ((), s) := by
  simp only [adversary, h, Option.bind_some, hB]
  exact if_neg fun k => by simpa [out] using k.2 j hj

end LargeTables.Witness.Controls
