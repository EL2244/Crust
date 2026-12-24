import RobustTools.Proof.TalliesUse
import RobustTools.Witness.Words
/-! Entries of tallies at work: a caller that completes a tally and opens its blinds, a setting among four holders, and two controls. -/
noncomputable section
namespace RobustTools.Witness.Tally
open Finset Function Classical Common Tallying Proof Proof.Entries
open Places (four three lone hides_lone)
open SeedEngine (Points Sets Slots residues)

section General
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} (κ : G.Key) (a : G.Frame) (d : H → G.Own)

/-- The listed holders form their entries under one key and one frame, and the program writes them into `m`. -/
def enters : List H → (H → G.Entry) → Prog G.Ask Ask.Ans (H → G.Entry)
  | [], m => .ret m
  | j :: l, m => .ask (.enter κ j a (d j)) fun x => enters l (update m j x)
/-- All honest senders form their entries, and then the blinds open. -/
def completes : Prog G.Ask Ask.Ans ((H → G.Entry) × G.Blinds) :=
  (enters κ a d (a.P \ G.corrupt).toList 0).bind fun m => .ask (.open a.blind) fun β => .ret (m, β)
/-- The result of a caller against the true entries on a uniform table. -/
def entered {α : Type} (A : Prog G.Ask Ask.Ans α) : PMF α := (unif G.Table).bind fun w => fixed (real w) A

theorem enters_real {α : Type} (w : G.Table) (l : List H) (m : H → G.Entry) (k : (H → G.Entry) → Prog G.Ask Ask.Ans α) :
    fixed (real w) ((enters κ a d l m).bind k) = fixed (real w) (k fun j => if j ∈ l then real w (.enter κ j a (d j)) else m j) := by
  induction l generalizing m with
  | nil => simp [enters, Prog.bind]
  | cons j l ih =>
    rw [enters, Prog.bind, fixed, ih]
    congr 2; funext i
    by_cases e : i = j
    · subst e; simp
    · simp [e]

theorem enters_fair (many : 2 * f + 1 ≤ #a.P) (l : List H) (nd : l.Nodup) (m : H → G.Entry) (L : G.Log)
    (new : ∀ j ∈ l, j ∈ a.P \ G.corrupt ∧ L.made κ j = none) (same : ∀ κ' j y, L.made κ' j = some y → κ' = κ ∧ y.1 = a) (fair : ¬ L.foul) :
    ∀ r ∈ (lawWith ideal (enters κ a d l m) L).support, ¬ r.2.foul := by
  induction l generalizing m L with
  | nil => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | cons j l ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have ne (k : H) (hk : k ∈ l) : k ≠ j := fun e => (List.nodup_cons.1 nd).1 (e ▸ hk)
    have own := new j (by simp)
    refine ih nd.of_cons _ (note L κ j a (d j) _) (fun k hk => ⟨(new k (by simp [hk])).1, by
      simpa [note, ne k hk] using (new k (by simp [hk])).2⟩) (fun κ' k y e => ?_) ?_ r hr
    · rcases (note_made own.2 _).1 e with e | ⟨rfl, -, rfl⟩
      exacts [same _ _ _ e, ⟨rfl, rfl⟩]
    · rintro (h | h | h | h | ⟨k, y, e, h⟩ | ⟨-, -, κ', c, k, y, e, -, -, all⟩)
      exacts [fair h, h own.1, not_le.2 h many, h own.2, h (same _ _ _ e).2, by
        obtain ⟨rfl, rfl⟩ := same _ _ _ e
        exact all j (mem_erase.2 ⟨fun b => by simp [← b, own.2] at e, own.1⟩) own.2]

/-- **A tally completes and opens, with no foul.** Let all honest senders among `2f + 1` or more form their entries, with any terms and
factors. The simulation marks no foul and has the distribution of the true entries. In each ring in use, the honest entries less their
terms sum to `Σ β_i Δ_i` for the blinds that open, and this sum is uniform on the ideal of the tested values. -/
theorem entriesPlay (ok : G.Ok) (many : 2 * f + 1 ≤ #a.P) :
    (∀ r ∈ (lawWith ideal (completes κ a d) .start).support, ¬ r.2.foul) ∧
    entered (completes κ a d) = (lawWith ideal (completes κ a d) .start).map Prod.fst ∧ ∀ c ∈ a.rings,
      let Δ (i : G.I c) := ∑ j ∈ a.P \ G.corrupt, (d j).e c i
      (∀ y ∈ (entered (completes κ a d)).support, ∑ j ∈ a.P \ G.corrupt, (y.1 j c - (d j).t c) = ∑ i, y.2 c i * Δ i) ∧
      (entered (completes κ a d)).map (fun y => ∑ j ∈ a.P \ G.corrupt, (y.1 j c - (d j).t c)) =
        given (unif (G.K c)) (· ∈ Ideal.span (Set.range Δ)) := by
  have fair : ∀ r ∈ (lawWith ideal (completes κ a d) .start).support, ¬ r.2.foul := fun r hr => by
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    have := enters_fair κ a d many _ (nodup_toList _) 0 .start (fun j hj => ⟨mem_toList.1 hj, rfl⟩) (fun _ _ _ e => by cases e) id x hx
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [mem_lawWith_pure.1 hr]
    simp only [ideal] at hy
    split at hy
    · rwa [(PMF.mem_support_pure_iff ..).1 hy]
    · obtain ⟨β, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact this
  refine ⟨fair, Table.eq_of_fair (entries H f G ok _ _) fair, fun c hc => ?_⟩
  intro Δ
  have law : entered (completes κ a d) = (unif G.Table).map fun w =>
      (fun j => if j ∈ a.P \ G.corrupt then real w (.enter κ j a (d j)) else 0, w.2 a.blind) :=
    congrArg _ (funext fun w => by simp only [completes, enters_real, mem_toList]; rfl)
  have sum (w : G.Table) : ∑ j ∈ a.P \ G.corrupt, ((if j ∈ a.P \ G.corrupt then real w (.enter κ j a (d j)) else 0 : G.Entry) c - (d j).t c) =
      ∑ i, w.2 a.blind c i * Δ i := by
    simp only [Δ, mul_sum]
    rw [sum_comm, ← add_zero (∑ _ ∈ _, ∑ _, _), ← sum_hid wordSpan ok.1 c many (w.1 κ c), ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [if_pos hj, real_enter, if_pos hc]; ring
  rw [law]
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact sum w
  · let φ : G.Table →+ G.K c := ⟨⟨fun w => ∑ i, w.2 a.blind c i * Δ i, by simp⟩, fun w w' => by simp [add_mul, sum_add_distrib]⟩
    rw [PMF.map_comp, ← Table.unif_map_hom φ fun y => Ideal.mem_span_range_iff_exists_fun.trans
      ⟨fun ⟨v, e⟩ => ⟨(0, fun _ => Pi.single c v), by simpa [φ] using e⟩, fun ⟨w, e⟩ => ⟨_, e⟩⟩]
    exact congrArg (PMF.map · _) (funext sum)
end General

/-! ## Four holders over the field with seven elements -/

/-- Two keys, one label of blinds, one ring with one tested wire, and the corrupt set `C` with the hidden family `F`. -/
abbrev tallyFour (C : Finset (Fin 4)) (F : Finset (Sets (Fin 4) 1)) : Tallying (Fin 4) 1 :=
  { Key := Bool, Blind := Unit, Rg := Unit, Salt := Bool, Dg := Bool, S := Fin 3, K := fun _ => ZMod 7, I := fun _ => Unit,
    pts := fun _ => four, slots := fun _ => three, base := 0, corrupt := C, hidden := F, least := 7, large := fun _ => by simp,
    plain := True }
theorem tallyFour_ok {C F} (h : Hides C F) : (tallyFour C F).Ok :=
  ⟨h, fun _ => ((Nat.card_congr (Equiv.ofBijective _ ⟨(IsLocalRing.residue (ZMod 7)).injective, IsLocalRing.residue_surjective⟩)).symm.trans
    (Nat.card_zmod 7)).ge, fun _ _ => Field.toIsField _⟩
/-- Holder 0 is corrupt. -/
abbrev tallyLone := tallyFour {0} {lone 0}
/-- Holders 0, 1 and 2 send. -/
def trio : tallyLone.Frame := ⟨{0, 1, 2}, univ, ()⟩
theorem mem_trio {l : Fin 4} : l ∈ trio.P ∧ l ∉ ({0} : Finset (Fin 4)) ↔ l = 1 ∨ l = 2 := by fin_cases l <;> simp [trio]
theorem sum_trio {i : DecidableEq (Fin 4)} (φ : Fin 4 → ZMod 7) :
    ∑ l ∈ @SDiff.sdiff _ (@Finset.instSDiff _ i) trio.P {0}, φ l = φ 1 + φ 2 := by
  rw [← sum_pair (show (1 : Fin 4) ≠ 2 by omega)]
  exact sum_congr (Finset.ext fun l => by rw [mem_sdiff, mem_trio, mem_insert, mem_singleton]) fun _ _ => rfl
theorem only_one {i i' : DecidableEq (Fin 4)} {l j k : Fin 4} (h : j = 1 ∧ k = 2 ∨ j = 2 ∧ k = 1) :
    l ∈ @Finset.erase _ i' (@SDiff.sdiff _ (@Finset.instSDiff _ i) trio.P {0}) j ↔ l = k := by
  simp only [mem_erase, mem_sdiff, mem_trio]
  omega

/-- **The premises can be met, with both outcomes.** Among four holders with one corrupt and three senders, the honest entries less their
terms sum to zero if the tested value is zero, and to a uniform value if it is not. -/
theorem entriesMeet : tallyLone.Ok ∧ 2 * 1 + 1 ≤ #trio.P ∧ ∀ d : Fin 4 → tallyLone.Own,
    (entered (completes false trio d)).map (fun y => y.1 1 () - (d 1).t () + (y.1 2 () - (d 2).t ())) =
      if (d 1).e () () + (d 2).e () () = 0 then .pure 0 else unif (ZMod 7) := by
  refine ⟨tallyFour_ok (hides_lone 0), by decide, fun d => ?_⟩
  have := ((entriesPlay false trio d (tallyFour_ok (hides_lone 0)) (by decide)).2.2 () (mem_univ _)).2
  simp only [sum_trio] at this
  rw [this, Set.range_unique]
  change given _ (· ∈ Ideal.span {(d 1).e () () + (d 2).e () ()}) = _
  split_ifs with z
  · rw [z, ← Table.unif_map_hom (0 : ZMod 7 →+ ZMod 7) fun y => by
      rw [Ideal.mem_span_singleton, zero_dvd_iff]; exact ⟨fun e => ⟨0, e.symm⟩, fun ⟨_, e⟩ => e.symm⟩]
    exact PMF.map_const _ _
  · rw [← Table.unif_map_hom (AddMonoidHom.id (ZMod 7)) fun y =>
      ⟨fun _ => ⟨y, rfl⟩, fun _ => Ideal.mem_span_singleton.2 (isUnit_iff_ne_zero.2 z).dvd⟩]
    exact PMF.map_id _

/-! ## Controls -/

/-- Two tallies on one blind complete, with the tested values `x` and `y`, and the program compares their sums. -/
def twoKeys (x y : ZMod 7) : Prog tallyLone.Ask Ask.Ans Prop :=
  .ask (.enter false 1 trio ⟨0, 0⟩) fun m₁ => .ask (.enter false 2 trio ⟨0, fun _ _ => x⟩) fun m₂ =>
    .ask (.enter true 1 trio ⟨0, 0⟩) fun m₃ => .ask (.enter true 2 trio ⟨0, fun _ _ => y⟩) fun m₄ =>
      .ret ((m₁ () + m₂ ()) * y = (m₃ () + m₄ ()) * x)

theorem first_entry (L : tallyLone.Log) (κ : Bool) (h : L.made κ 2 = none) (d : tallyLone.Own) (m u : tallyLone.Entry) :
    (L.goal κ trio d).entry trio.rings (L.Others κ trio.P 1) m u () = u () :=
  Tallies.entry_early m u (mem_univ _) fun all => all 2 ((only_one (.inl ⟨rfl, rfl⟩)).2 rfl) h

theorem second_entry (L : tallyLone.Log) (κ : Bool) (h : ∀ l, L.made κ l = none) (sh : L.shown () = none) {x : ZMod 7} (hx : x ≠ 0)
    (m₁ m u : tallyLone.Entry) : ((note L κ 1 trio ⟨0, 0⟩ m₁).goal κ trio ⟨0, fun _ _ => x⟩).entry trio.rings
      ((note L κ 1 trio ⟨0, 0⟩ m₁).Others κ trio.P 2) m u () = u () := by
  refine (Tallies.entry_field (L := note L κ 1 trio ⟨0, 0⟩ m₁) m u trivial sh (mem_univ _) fun l hl => ?_).trans (if_neg fun z => hx ?_)
  · obtain rfl := (only_one (.inr ⟨rfl, rfl⟩)).1 hl
    simp [note]
  · have := congrFun z ()
    rw [tested, note_total (h 1)] at this
    simpa [Log.total, h] using this

/-- **Two completions on one blind.** The two honest sums then stand in the ratio of the tested values. So the true entries and the
simulation differ once the foul is ignored. -/
theorem oneBlind {x y : ZMod 7} (hx : x ≠ 0) (hy : y ≠ 0) : entered (twoKeys x y) = .pure True ∧
    (lawWith ideal (twoKeys x y) .start).map Prod.fst ≠ .pure True := by
  refine ⟨(congrArg _ (funext fun w => ?_)).trans (PMF.bind_const _ _), fun h => ?_⟩
  · have z (κ : Bool) := sum_hid (G := tallyLone) wordSpan (hides_lone 0) () (P := trio.P) (by decide) (w.1 κ ())
    simp only [sum_trio] at z
    simp only [twoKeys, fixed, real_enter, if_pos (show () ∈ trio.rings from mem_univ _)]
    refine congrArg _ (eq_true ?_)
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add, univ_unique, sum_singleton]
    linear_combination y * z false - x * z true
  · have step {α : Type} (κ j d) (k : tallyLone.Entry → Prog tallyLone.Ask Ask.Ans α) (L : tallyLone.Log) (u : tallyLone.Entry) (r)
        (hr : ∀ m, m = (L.goal κ trio d).entry trio.rings (L.Others κ trio.P j) (L.total κ (·.2)) u →
          r ∈ ((lawWith ideal (k m) (note L κ j trio d m)).map Prod.fst).support) :
        r ∈ ((lawWith ideal (.ask (.enter κ j trio d) k) L).map Prod.fst).support := by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (hr _ rfl)
      exact (PMF.mem_support_map_iff ..).2 ⟨y, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨u, by simp, rfl⟩, hy⟩, rfl⟩
    have : ((0 + 1) * y = (0 + 0) * x) ∈ ((lawWith ideal (twoKeys x y) .start).map Prod.fst).support := by
      refine step _ _ _ _ _ 0 _ fun m₁ e₁ => step _ _ _ _ _ 1 _ fun m₂ e₂ => step _ _ _ _ _ 0 _ fun m₃ e₃ => step _ _ _ _ _ 0 _ fun m₄ e₄ => ?_
      replace e₁ := (congrFun e₁ ()).trans (first_entry _ _ rfl ..)
      replace e₂ := (congrFun e₂ ()).trans (second_entry _ _ (fun _ => rfl) rfl hx ..)
      replace e₃ := (congrFun e₃ ()).trans (first_entry _ _ (by simp [note, Log.start]) ..)
      replace e₄ := (congrFun e₄ ()).trans (second_entry _ _ (fun _ => by simp [note, Log.start]) rfl hy ..)
      simp [lawWith, PMF.pure_map, e₁, e₂, e₃, e₄]
    rw [h, PMF.mem_support_pure_iff, eq_iff_iff, iff_true] at this
    exact hy (by simpa using this)

/-- Nobody is corrupt, and the hidden family holds the sets of holders 1 and 2. -/
abbrev tallyPair := tallyFour ∅ {lone 1, lone 2}

/-- **Fewer than `2f + 1` senders.** With two senders and `f = 1`, a hidden family may give no word. Then the first entry shows its term,
where the simulation sends any value. -/
theorem fewSenders : tallyPair.Ok ∧ (∀ (w : tallyPair.Table) (t : tallyPair.Entry), real w (.enter false 1 ⟨{1, 2}, univ, ()⟩ ⟨t, 0⟩) = t) ∧
    ∀ t u : tallyPair.Entry, u ∈ ((ideal (G := tallyPair) (.enter false 1 ⟨{1, 2}, univ, ()⟩ ⟨t, 0⟩) .start).map Prod.fst).support := by
  refine ⟨tallyFour_ok ⟨by simp, by simp, {1, 2}, by simp, by decide, fun U _ h => ?_⟩, fun w t => funext fun c => ?_, fun t u => ?_⟩
  · obtain ⟨U, hU⟩ := U
    obtain ⟨j, rfl⟩ := card_eq_one.1 hU
    simpa [lone, Subtype.ext_iff] using h
  · have : word three {1, 2} {0} (only {lone 1, lone 2} (w.1 false c)) 1 = 0 := sum_eq_zero fun U _ => by
      by_cases h : U ∈ ({lone 1, lone 2} : Finset (Sets (Fin 4) 1))
      · have : room ({1, 2} : Finset (Fin 4)) ({0} : Finset (Fin 3)) U.1 = 0 := by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl <;> simp [room, lone]
        simp [wordPiece, this]
      · simp [wordPiece, only, h]
    simp [real_enter, hid, this]
  · refine (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨u, by simp, rfl⟩, funext fun c => ?_⟩
    exact Tallies.entry_early (a := ⟨{1, 2}, univ, ()⟩) _ u (mem_univ _) fun all => all 2 (by simp) rfl

end RobustTools.Witness.Tally
