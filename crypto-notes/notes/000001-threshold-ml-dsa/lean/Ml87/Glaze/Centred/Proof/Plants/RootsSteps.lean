import Ml87.Glaze.Centred.Proof.Plants.RootsTie
-- A copy of `Glaze.Centred.Proof.Plants.RootsSteps` at the constants of ML-DSA-87.
/-! # Hidden roots: one call at the levels 4 and 5 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Rooting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named Locking
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
variable {ω : Values Γ} {S : Secs π Γ} {X : Dig → Party Γ.ρ → Party Γ.ρ → Prop} {b : Notes π Γ.ρ} {T T' : Table π Γ R₀}

/-! ## Calls that are answered alike -/
abbrev Plain (p : OnLow π Γ R₀ α) : Prop := p.Calls odd 0
theorem plain_closed (p : Prog Empty Nil α) : Plain (closed p : OnLow π Γ R₀ α) := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x => exact x.elim
theorem plain_low {y : Low π Γ R₀} (h : odd y = false) : Plain (low y) := Prog.Calls.call_zero h 0
theorem Plain.bind {p : OnLow π Γ R₀ α} {f : α → OnLow π Γ R₀ β} (h : Plain p) (hf : ∀ a, Plain (f a)) : Plain (p >>= f) := Prog.Calls.bind h hf
theorem plain_beside {i : Party Γ.ρ} {d : β} {f : Party Γ.ρ → OnLow π Γ R₀ β} (h : ∀ j, Plain (f j)) : Plain (beside i d f) :=
  Prog.Calls.each (a := 0) fun j => Prog.Calls.ite (h j) trivial
theorem plain_pad {k i j cm e} : Plain (padAt C k z u i j cm e) := by
  unfold padAt; cases linkOf C z j e.1 <;> [exact plain_low rfl; exact Prog.Calls.ite (plain_low rfl) (plain_low rfl)]
theorem plain_tag {k i j cm e box} : Plain (tagAt C k z u i j cm e box) := by
  unfold tagAt; cases linkOf C z j e.1 <;> [exact plain_low rfl; exact Prog.Calls.ite (plain_low rfl) (plain_low rfl)]
theorem plain_same {k sid i j e root} : Plain (sameAt C k z u sid i j e root) := by
  unfold sameAt; cases linkOf C z i e.1 <;> [exact plain_low rfl; exact Prog.Calls.ite (plain_low rfl) (plain_low rfl)]
theorem plain_pure (a : α) : Plain (pure a : OnLow π Γ R₀ α) := trivial
theorem plain_root {s : Sec π Γ.ρ} {sid G} : Plain (rootAt (R₀ := R₀) 5 s sid G) := by
  unfold rootAt; rw [if_neg (show ¬ 5 = 4 by norm_num)]; exact Prog.Calls.ite (plain_pure _) (plain_low rfl)
theorem pad_eq : padAt C 5 z u = padAt C 4 z u := by funext i j cm e; simp [padAt]
theorem tag_eq : tagAt C 5 z u = tagAt C 4 z u := by funext i j cm e box; simp [tagAt]
theorem same_eq : sameAt C 5 z u = sameAt C 4 z u := by funext sid i j e x; simp [sameAt]
theorem root_eq {s : Sec π Γ.ρ} {sid G} (h : ¬ (s.name sid G).Hidden) : rootAt (R₀ := R₀) 5 s sid G = rootAt 4 s sid G := by simp [rootAt, h]
theorem open_name (f : b.Fine C 5) {i cm sid G} (mixed : ¬ Disjoint G C) : ¬ ((b.sec (i, cm)).name sid G).Hidden := fun ⟨V, h⟩ => by
  have d : Disjoint V.1 G := by_contra fun c => h (if_neg c)
  exact mixed (d.symm.mono_right ((f.origin i cm V).1 (by simpa [Sec.name, d] using h)).1)
def Alike : Chan π Γ → Prop | .greet .. | .use .. => False | _ => True
theorem alike (f : b.Fine C 5) {y : Chan π Γ} (hy : Alike y) : Plain (code C 5 z u y b) ∧ code C 5 z u y b = code C 4 z u y b := by
  cases y with
  | pub | root => exact ⟨(plain_low rfl).map, rfl⟩
  | peek | put => exact ⟨trivial, rfl⟩
  | deal i cm count keys =>
    refine ⟨Prog.Calls.sample_bind fun s => Plain.bind (plain_beside fun j => ?_) fun _ => plain_pure _, by simp [code, dealing, pad_eq, tag_eq]⟩
    have rest (e : Capsule π) (pad) : Plain (if 2 ≤ 5 ∧ j ∉ C then sample (Common.unif B32) >>= fun t => pure (some (e, (⟨e.1, pad, t⟩ : Parcel π Γ.ρ)))
        else tagAt C 5 z u i j cm e pad >>= fun t => pure (some (e, ⟨e.1, pad, t⟩))) :=
      Prog.Calls.ite (Prog.Calls.sample_bind fun _ => plain_pure _) (plain_tag.bind fun _ => plain_pure _)
    dsimp only; split
    · exact Prog.Calls.ite (Prog.Calls.sample_bind fun _ => rest ..) (plain_pad.bind fun _ => rest ..)
    · exact (plain_closed _).bind fun _ => Prog.Calls.ite (Prog.Calls.sample_bind fun _ => rest ..) (plain_pad.bind fun _ => rest ..)
  | take i cm cms parcels =>
    exact ⟨Plain.bind (plain_beside fun j => Prog.Calls.ite (plain_pure _) (Plain.bind plain_tag fun _ => Prog.Calls.ite plain_pad.map (plain_pure _))) fun _ => plain_pure _,
      by simp [code, taking, pad_eq, tag_eq]⟩
  | meet i cm same =>
    refine ⟨Plain.bind (plain_beside fun l => Prog.Calls.ite ?_ ?_) fun _ => plain_pure _, ?_⟩
    · cases b.owner ((b.sec (i, cm)).sid.getD 0, l) with
      | none => trivial
      | some cm' => simp only [Option.elim_some, show ¬ 5 = 2 by norm_num, if_false]; exact plain_pure _
    · cases (b.sec (i, cm)).sent l with
      | none => trivial
      | some e => exact Plain.bind plain_root fun _ => Plain.bind plain_same fun _ => plain_pure _
    · simp only [code, meeting]
      refine congrArg (· >>= _) (congrArg _ (funext fun l => ?_))
      by_cases c : l ∈ C
      · simp [c, same_eq, root_eq (open_name f (G := {i, l}) (by simp [c]))]
      · simp [c]
  | _ => exact hy.elim

/-! ## What a call does to the runs -/
/-- The values under same that have gone out. -/
def Out (S : Secs π Γ) (sid : Dig) (i _j : Party Γ.ρ) : Prop := ∃ cm, (S (i, cm)).sid = some sid
theorem Out.mono {S' : Secs π Γ} (e : Ext S S') (sid i j) : Out S sid i j → Out S' sid i j := fun ⟨cm, h⟩ => ⟨cm, (e _ _ h).1⟩
/-- The runs on a name. -/
def greeted (S : Secs π Γ) : ℕ∞ := {p | (S p).sid ≠ none}.encard
theorem greeted_update {p s} : greeted (update S p s) ≤ greeted S + 1 := by
  refine le_trans (Set.encard_le_encard fun q h => ?_) (Set.encard_insert_le _ p)
  by_cases c : q = p
  · exact .inl c
  · exact .inr (by simpa [update_of_ne c] using h)
theorem code_ext (f : b.Fine C 5) (pos : 0 < Γ.ρ.N) {k y} (o : b.Open C R₀ y) :
    Leaves (fun r => Ext b.sec r.2.sec ∧ greeted r.2.sec ≤ greeted b.sec + y.cost) (code C k z u y b) := by
  have one {p s} : greeted (update b.sec p s) ≤ greeted b.sec + (2 * Γ.ρ.N : ℕ) := greeted_update.trans (add_le_add_right (by norm_cast; omega) _)
  have new {i cm s} (h : (b.sec (i, cm)).stage < 3) : Ext b.sec (update b.sec (i, cm) s) :=
    .update fun sid e => (h.not_ge ((f.stage i cm).2.1 (by simp [e]))).elim
  cases y with
  | pub | root | use => exact lv_map (lv_all _ fun _ => ⟨.refl, le_self_add⟩)
  | peek | put => exact ⟨.refl, le_self_add⟩
  | deal => exact lv_seq _ fun _ => lv_seq _ fun _ => ⟨new (by rw [o.2.1]; norm_num), one⟩
  | take => exact lv_seq _ fun _ => ⟨new (by rw [o.2.1]; norm_num), one⟩
  | greet => exact lv_seq _ fun _ => lv_seq _ fun _ => ⟨new (by rw [o.2.1]; norm_num), one⟩
  | meet => exact lv_seq _ fun _ => ⟨.update fun sid e => ⟨e, rfl, fun c => by rw [o.2] at c; cases c⟩, one⟩

/-! ## The calls that read hidden roots -/
theorem root_pair {s : Sec π Γ.ρ} {sid G} : Pair ω S X X (fun x' x => x = if (s.name sid G).Hidden then ω (s.name sid G) else x') (rootAt (R₀ := R₀) 5 s sid G) (rootAt 4 s sid G) := by
  by_cases h : (s.name sid G).Hidden
  · intro T T' t g f _ e
    simp only [rootAt, h, low, lawWith_call, mean_lawWith_pure, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, if_true, if_false, le_refl, ro_some _ (t.root _), mean_pure]
    exact e _ _ _ _ (by simp [h]) t
  · rw [← root_eq h]
    exact fun T T' t g f z e => Pair.plain plain_root T T' t g f z fun a _ T T' l => e _ _ T T' (by simp [h, l])
theorem same_pair {sid i j e x} {X' : Dig → Party Γ.ρ → Party Γ.ρ → Prop} (shut : Shut ω S (.same sid i j e x)) (new : ¬ X sid i j) (le : ∀ s a b, X s a b → X' s a b) (x' : X' sid i j) :
    Pair ω S X X' Eq (sample (Common.unif B32)) (low (R₀ := R₀) (.pub (.same sid i j e x))) := fun T T' t g f z h => by
  by_cases a : T (.pub (.same sid i j e x)) = none
  · simp only [low, lawWith_call, mean_lawWith_sample, ro_none _ a, mean_map]
    exact mean_mono _ fun v _ => h _ _ _ _ rfl ((t.mono .refl le).alone shut x' v)
  obtain c | ⟨_, _, _, _, _, c⟩ | ⟨_, _, _, _, _, c, d⟩ := t.only _ a
  · exact (bad_zero _ z (.inl ⟨_, c, shut⟩)).le.trans zero_le
  · exact (spot_ne c.symm).elim
  · cases c; exact (new d).elim
theorem greet_pair (f : b.Fine C 5) {i cm sid} (o : b.Open C R₀ (.greet i cm sid)) : let S := update b.sec (i, cm) { b.sec (i, cm) with stage := 3, sid := some sid }
    Ext b.sec S ∧ Pair ω S (Out b.sec) (Out S) Eq (greeting C 5 z u i cm sid b) (greeting C 4 z u i cm sid b) := by
  intro S
  have e : Ext b.sec S := .update fun sid e => absurd ((f.stage i cm).2.1 (by simp [e])) (by rw [o.2.1]; norm_num)
  let Y (k : ℕ) s a (j : Party Γ.ρ) := Out b.sec s a j ∨ s = sid ∧ a = i ∧ j.val < k
  refine ⟨e, (((Pair.each (fun _ => Out b.sec) fun j => root_pair).widen (X'' := Y 0) fun _ _ _ => .inl).bind fun x' x l =>
    (Pair.each (L := fun _ => Eq) Y fun j => ?_).bind fun v v' l => .pure (by cases funext l; rfl) ?_)⟩
  · have le s a (c : Party Γ.ρ) : Y j s a c → Y (j + 1) s a c :=
      .imp_right fun h => ⟨h.1, h.2.1, h.2.2.trans (Nat.lt_succ_self _)⟩
    split
    swap
    · exact .pure rfl le
    dsimp only
    rcases (b.sec (i, cm)).got j with _ | e
    · exact .pure rfl le
    by_cases c : linkOf C z i e.1 = none
    swap
    · simpa only [Option.elim_some, c, ne_eq, not_false_eq_true, Nat.reduceLeDiff, and_self, true_or, if_true] using Pair.sample _ le
    by_cases h : ((b.sec (i, cm)).name sid {i, j}).Hidden
    · simp only [Option.elim_some, c, h, l j, sameAt, ne_eq, not_true, and_false, le_refl, and_self, or_true, if_true, Nat.reduceLeDiff, false_and, or_self, if_false,
        Option.elim_none]
      refine same_pair ⟨(i, cm), sid, {i, j}, by simp [S], by simp only [S, update_self]; exact h, by simp only [S, update_self, key, l j, if_pos h]; rfl⟩ ?_ le (.inr ⟨rfl, rfl, Nat.lt_succ_self _⟩)
      rintro (⟨cm', d⟩ | ⟨-, -, d⟩)
      · rw [← f.owner, o.2.2] at d; cases d
      · exact lt_irrefl _ d
    · simpa only [Option.elim_some, c, h, l j, same_eq, ne_eq, not_true, and_false, or_self, if_false] using (Pair.plain (plain_same (k := 4))).widen le
  · rintro s a j (h | ⟨rfl, rfl, -⟩)
    exacts [h.mono e _ _ _, ⟨cm, by simp [S]⟩]
theorem read_some {x} {y : Use Γ.ρ} {v} (h : entry T x y = some v) : lawWith (ro Low.law) (y.read (fun p => call (Low.pub p)) x) T = .pure (v, T) := by
  cases y <;> (simp only [entry, Use.read] at h ⊢; exact (lawWith_call ..).trans (ro_some _ h))
theorem read_none {x} {y : Use Γ.ρ} (h : T (.pub (spot y x)) = none) (sid) : ∃ w : y.Ans → _, (∀ v, entry (update T (.pub (spot y x)) (some (w v))) x y = some v) ∧
    lawWith (ro Low.law) (y.read (fun p => call (Low.pub p)) x) T = (Low.law (π := π) (R₀ := R₀) (.cell sid y)).map fun v => (v, update T (.pub (spot y x)) (some (w v))) := by
  cases y <;> (simp only [entry, spot, Use.read, id] at h ⊢; exact ⟨id, fun _ => update_self .., (lawWith_call ..).trans (ro_none _ h)⟩)
theorem use_pair (f : b.Fine C 5) (sz : Keys.Sizes Γ.ρ) (few : #C < Γ.ρ.T) {i cm y} (o : b.Open C R₀ (.use i cm y)) :
    Pair ω b.sec X X Eq (code C 5 z u (.use i cm y) b) (code C 4 z u (.use i cm y) b) := by
  obtain ⟨sid, e⟩ := Option.ne_none_iff_exists'.1 ((f.stage i cm).2.2 (.inr o.2.1))
  have hid := f.hidden (by norm_num) sz few o.2.1 e o.2.2.1 o.2.2.2.1 o.2.2.2.2
  have holds : Holds b.sec sid y.group _ := ⟨i, cm, o.2.1, e, o.2.2.1, rfl⟩
  intro T T' t g F z h
  have e' : (b.sec (i, cm)).sid.getD 0 = sid := by rw [e]; rfl
  subst e'
  simp only [code, le_refl, if_true, Nat.reduceLeDiff, if_false, mean_lawWith_map, mean_lawWith_seq, rootAt, hid, and_self, low, lawWith_call,
    ro_some _ (t.root _), mean_pure]
  generalize (b.sec (i, cm)).name _ y.group = a at hid holds
  generalize (b.sec (i, cm)).sid.getD 0 = sid at holds
  rcases c : T' (.cell sid y) with _ | v
  · rw [ro_none _ c, mean_map]
    by_cases free : T (.pub (spot y (ω a))) = none
    · obtain ⟨w, e, r⟩ := read_none free sid
      rw [r, mean_map]
      exact mean_mono _ fun v _ => h _ _ _ _ rfl (t.cell holds hid free v (e v))
    refine (mean_le _ fun v _ => (z _ ?_).le).trans zero_le
    obtain d | ⟨sid', y', a', d, p, q⟩ | ⟨_, _, _, _, _, d, -⟩ := t.only _ free
    · exact .inl ⟨_, grows _ d, holds.shut hid⟩
    · obtain ⟨rfl, q'⟩ := spot_inj q
      exact .inr ⟨sid, sid', y, a, a', fun n => d (n ▸ c), by simp, grows _ d, holds, p, q'⟩
    · exact (spot_ne d).elim
  · obtain ⟨a', p, -, q⟩ := t.full sid y v c
    cases holds.unique f p
    rw [ro_some _ c, read_some q, mean_pure, mean_pure]
    exact h _ _ _ _ rfl t

/-! ## All calls -/
theorem Tie.put (h : Tie ω S X T T') (w) (good : ¬ Bad ω S (written w T')) : Tie ω S X (written w T) (written w T') := by
  have free {y} (s : Shut ω S y) : w y = none := by_contra fun c => good (.inl ⟨y, by simpa [written] using fun d => (c d).elim, s⟩)
  refine ⟨h.root, h.lock, fun y c => by simp only [written, h.pub y c], fun sid y v c => ?_, fun y c => ?_⟩
  · obtain ⟨a, p, q, r⟩ := h.full sid y v c
    exact ⟨a, p, q, (entry_congr (by simp [written, free (p.shut q)])).trans r⟩
  · by_cases d : w y = none
    · exact (h.only y (by simpa [written, d] using c)).imp_left fun e => by simpa [written, d] using e
    · exact .inl (by simpa [written] using fun e => (d e).elim)
theorem Tie.shown (h : Tie ω S X T T') : shown T = shown T' := funext fun y => by
  cases y <;> first | rfl | exact h.pub _ fun ⟨_, _, _, _, _, e⟩ => nomatch e
theorem step_le (f : b.Fine C 5) (sz : Keys.Sizes Γ.ρ) (few : #C < Γ.ρ.T) {y} (o : b.Open C R₀ y) (t : Tie ω b.sec (Out b.sec) T T')
    (g F : y.Ans × Safe π Γ R₀ → ℝ≥0∞) (z₀ : ∀ r, Bad ω r.2.1.sec r.2.2 → g r = 0) (h : ∀ a b T T', Tie ω b.sec (Out b.sec) T T' → g (a, b, T') ≤ F (a, b, T)) :
    mean (step C 5 z u y (b, T')) g ≤ mean (step C 4 z u y (b, T)) F := by
  have pos : 0 < Γ.ρ.N := sz.pos.trans_le sz.le
  have go (n : Coded y) {S X} (t : Tie ω S X T T') (p : Pair ω S X (Out S) Eq (code C 5 z u y b) (code C 4 z u y b))
      (ext : Leaves (fun r => Ext S r.2.sec) (code C 5 z u y b)) : mean (step C 5 z u y (b, T')) g ≤ mean (step C 4 z u y (b, T)) F := by
    rw [step_code n, step_code n, mean_map, mean_map]
    refine (mean_mono (g' := fun r => if Ext S r.1.2.sec then g (r.1.1, r.1.2, r.2) else 0) _ fun r hr => (if_pos (lawWith_leaves ext _ r hr)).ge).trans
      (p T T' t _ _ (fun r bad => ite_eq_right_iff.2 fun e => z₀ _ (bad.mono e fun _ => id)) ?_)
    rintro a _ T T' rfl t
    dsimp only; split
    · next e => exact h _ _ _ _ (t.mono e (Out.mono e))
    · exact zero_le
  have ext := lv_bind (S := fun r : y.Ans × Notes π Γ.ρ => Ext b.sec r.2.sec) (f := pure) (code_ext (k := 5) (z := z) (u := u) f pos o) fun _ e => e.1
  rw [bind_pure] at ext
  have same (c : Alike y) : Pair ω b.sec (Out b.sec) (Out b.sec) Eq (code C 5 z u y b) (code C 4 z u y b) := (alike f c).2 ▸ .plain (alike f c).1
  cases y with
  | greet i cm sid =>
    have := greet_pair (z := z) (u := u) (ω := ω) f o
    exact go trivial (t.mono this.1 fun _ _ _ => id) this.2 (lv_seq _ fun _ => lv_seq _ fun _ => .refl)
  | use i cm y => exact go trivial t (use_pair f sz few o) ext
  | peek => simpa only [step, mean_pure, t.shown] using h _ _ _ _ t
  | put m w =>
    simp only [step, mean_pure]
    by_cases bad : Bad ω b.sec (written w T')
    · exact (z₀ _ bad).le.trans zero_le
    · exact h _ _ _ _ (t.put w bad)
  | _ => exact go trivial t (same trivial) ext

end Glaze.Game.Generated.Plants.Rooting
