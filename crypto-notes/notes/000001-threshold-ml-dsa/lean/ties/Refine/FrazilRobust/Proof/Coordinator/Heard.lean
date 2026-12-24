import Refine.FrazilRobust.Proof.Coordinator.Apart
/-! # The answers to (D1), holder by holder -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open seed_engine.firm.account.sheet (Sheet)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
/-- The sketches of holder j, if its answer holds them. -/
def drafts (got : Got) (w n j : ℕ) : Option Both :=
  if got[j]?.join.isSome ∧ (n * if 0 < w then 69 else 32) ≤ (got.at j).length then sketchesIn w n (got.at j) else none
omit X in
theorem drafts_some {got w n j} (h : (drafts got w n j).isSome) : (n * if 0 < w then 69 else 32) ≤ (got.at j).length ∧ (sketchesIn w n (got.at j)).isSome := by
  by_cases c : got[j]?.join.isSome ∧ (n * if 0 < w then 69 else 32) ≤ (got.at j).length
  · rw [drafts, if_pos c] at h; exact ⟨c.2, h⟩
  · rw [drafts, if_neg c] at h; cases h
omit X in
/-- What the holders k have left: the call for the accounts of those in made, these accounts, and the blame. -/
structure Hears (n S len : ℕ) (got : Got) (ψ : ℕ → Option Both) (h : coordinator.after.Heard) (k : List ℕ) (made : List (ℕ × Bytes × Sheet)) : Prop where
  inquiry : h.inquiry = inquiryOn S [] (made.map (·.2))
  accounts : gotIn h.accounts.val = (List.range n).map fun j => if j ∈ made.map (·.1) then some ((got.at j).drop len) else none
  blame : blamed h.blame = got.blame k (ψ · = none)
  order : (made.map (·.1)).Sublist k
  cases : ∀ a ∈ made, a.2.1.length < 2 ^ 24
theorem hear_spec (G : Ground g t) (hg : C.group = g) (ht : C.terms = t) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (hx : FitFeud c (feud x))
    (z : Slice story.Bunch) (hz : z.val.map sheaf = c.tale.sheaves g.profile c.opened) (n rings len : Usize) (w : ℕ) (hn : 0 < n.val ∧ n.val ≤ 32)
    (er : rings.val = if 0 < w then 2 else 1) (el : len.val = n.val * if 0 < w then 69 else 32) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (lg : got.val.length = g.profile.n.val)
    (i j : Usize) (hi : i.val < c.voices.length) (hj : j.val < g.profile.n.val) (h : coordinator.after.Heard) {k made} (hk : k.length ≤ 32)
    (H : Hears g.profile.n.val c.tale.signers len.val (gotIn got.val) (drafts (gotIn got.val) w n.val) h k made) :
    Tracks (coordinator.after.Coordinator.hear C (r, x, z) (n, rings, len) (i, j, got) h) (fun h' y => ∃ o, y = .ok o ∧
        Hears g.profile.n.val c.tale.signers len.val (gotIn got.val) (drafts (gotIn got.val) w n.val) h' (k ++ [j.val]) (made ++ o.toList))
      ((drafts (gotIn got.val) w n.val j.val).elim (pure none) fun y => (·.map (j.val, ·)) <$>
        unless' (disputeShadow g t j.val c.tale (feud x) (c.elements g c.opened c.voices[i.val]!) y)) := by
  unfold coordinator.after.Coordinator.hear
  have W := G.words; have M := G.max; have S := G.sizes
  obtain ⟨aes, snd⟩ := G.sound
  simp only [uncurry_apply_pair]
  refine .step (bytes_spec got.deref j (by rw [deref_val]; omega)) fun s hs => .step (sketches_spec W s n rings len w hn er el) fun o ⟨o1, o2, o3⟩ => ?_
  rw [deref_val] at hs
  rw [← bytes_length, hs, el] at o2 o3
  have bad (e : drafts (gotIn got.val) w n.val j.val = none) : Tracks (do
      let o1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) got j
      let b2 ← Blame.fault h.blame j (core.option.Option.is_some o1)
      ok { h with blame := b2 }) (fun h' y => ∃ o, y = .ok o ∧
        Hears g.profile.n.val c.tale.signers len.val (gotIn got.val) (drafts (gotIn got.val) w n.val) h' (k ++ [j.val]) (made ++ o.toList))
      ((drafts (gotIn got.val) w n.val j.val).elim (pure none) fun y => (·.map (j.val, ·)) <$>
        unless' (disputeShadow g t j.val c.tale (feud x) (c.elements g c.opened c.voices[i.val]!) y)) := by
    rw [e]
    refine Tracks.pure ?_
    step as ⟨a, ha⟩
    step with fault_spec _ _ _ (show j.val < 32 by omega) as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [Option.toList_none, List.append_nil]
    exact { H with blame := by rw [hb, blame_concat', if_pos e, H.blame, ha, ← is_some_got]; rfl, order := H.order.trans (List.sublist_append_left ..) }
  refine .step (P := fun a => a = got.val[j.val]) (by step as ⟨a, ha⟩; exact ha) fun a ha => ?_
  have ea : (gotIn got.val)[j.val]?.join.isSome = a.isSome := by rw [gotIn_at _ _ (by omega), ha]; simp
  split
  · rename_i na
    exact bad (if_neg fun c => by rw [ea] at c; cases a; exacts [Bool.noConfusion c.1, Bool.noConfusion na])
  rename_i na
  have sa : a.isSome := by cases a; exacts [absurd rfl na, rfl]
  have : rings.val * n.val ≤ 64 := by rw [er]; split <;> omega
  refine .step (Usize.add_spec (by scalar_tac)) fun u hu => .step (Usize.mul_spec (by scalar_tac)) fun v hv => ?_
  split
  · refine bad ?_
    have : u ≠ v := by simpa using ‹(u != v) = true›
    have : ¬ _ := mt o2.2 fun c => this (by scalar_tac)
    exact Option.not_isSome_iff_eq_none.1 fun c => this (drafts_some c)
  have : u.val = v.val := by simpa using ‹¬ (u != v) = true›
  obtain ⟨k1, k2⟩ := o2.1 (by scalar_tac)
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 k2
  have eψ : drafts (gotIn got.val) w n.val j.val = some y := by rw [drafts, if_pos ⟨ea ▸ sa, k1⟩, ey]
  rw [eψ]
  intro res ex0
  obtain ⟨_, ex1, rfl⟩ := run_map_ok ex0
  obtain ⟨res, ex, rfl⟩ := unless_ok ex1
  step with open_spec G hr hc z hz i hi as ⟨sent, b1, _⟩
  rw [hg, ht]
  step with (lateCases_holds aes snd g t j r.story G.group G.terms.1 G.terms.2 (by omega)).1 x sent o _ _
    (hr.reads.tale ▸ public_at hc.1.tale.1 (hx.1.le.trans hc.2)) b1 (o3 y k1 ey) res (hr.reads.tale ▸ ex) as ⟨p, hp⟩
  have lm : made.length ≤ 32 := by simpa using H.order.length_le.trans hk
  rw [H.inquiry]
  refine spec_bind (add_inquiry W _ _ _ (by simpa using lm) hp) fun ⟨b, I⟩ ⟨hb, hI⟩ => ?_
  simp only [uncurry_apply_pair]
  have bl : blamed h.blame = (gotIn got.val).blame (k ++ [j.val]) (drafts (gotIn got.val) w n.val · = none) := by
    rw [blame_concat', if_neg (by simp [eψ]), H.blame]
  rcases res with e | y
  · rw [if_neg (by simpa [Except.toOption] using hb), spec_ok]
    refine ⟨none, rfl, ?_⟩
    rw [Option.toList_none, List.append_nil]
    exact { H with inquiry := by simpa [Except.toOption] using hI, blame := bl, order := H.order.trans (List.sublist_append_left ..) }
  rw [if_pos (hb.2 rfl)]
  have : len.val ≤ s.val.length := by rwa [← hs, bytes_length, ← el] at k1
  step as ⟨s1, hs1, _⟩
  step as ⟨v, hv⟩
  have la : h.accounts.val.length = g.profile.n.val := by simpa using congrArg List.length H.accounts
  step as ⟨_, back, _, hback⟩
  refine ⟨some (j.val, y), rfl, by simpa [Except.toOption] using hI, ?_, bl, by simpa using H.order.append (.refl [j.val]), fun a m => ?_⟩
  · have := H.accounts
    simp only [gotIn] at this
    simp only [hback, gotIn, alloc.vec.Vec.set_val_eq, List.map_set, this]
    refine List.ext_getElem (by simp) fun l _ _ => ?_
    by_cases c : j.val = l
    · subst c; simp [hv, hs1, bytes_drop, hs, gotIn]
    · simp [c, Ne.symm c]
  · rcases List.mem_append.1 m with m | m
    · exact H.cases a m
    · rw [List.mem_singleton.1 m]; exact dispute_case_le W G.robust hc hx ex
theorem hear_all_spec (G : Ground g t) (hg : C.group = g) (ht : C.terms = t) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel)
    (hx : FitFeud c (feud x)) (z : Slice story.Bunch) (hz : z.val.map sheaf = c.tale.sheaves g.profile c.opened) (rings : Usize) (w : ℕ)
    (er : rings.val = if 0 < w then 2 else 1) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (lg : got.val.length = g.profile.n.val) :
    Tracks (coordinator.after.Coordinator.hear_all C (r, x, z) rings got) (fun h y => ∃ made, y = .ok made ∧
        Hears g.profile.n.val c.tale.signers ((c.all.length - 1) * if 0 < w then 69 else 32) (gotIn got.val) (drafts (gotIn got.val) w (c.all.length - 1)) h
          c.all made.reduceOption)
      ((c.all.zip c.voices).mapM fun a => (drafts (gotIn got.val) w (c.all.length - 1) a.1).elim (pure none) fun y => (·.map (a.1, ·)) <$>
        unless' (disputeShadow g t a.1 c.tale (feud x) (c.elements g c.opened a.2) y)) := by
  unfold coordinator.after.Coordinator.hear_all coordinator.after.Coordinator.hear_all_loop
  have W := G.words; have M := G.max; have S := G.sizes; have u := hc.1.sizes; have Q := hr.reads; have b37 := Large.bytesSix_val
  simp only [uncurry_apply_pair]
  refine .step (members_spec _) fun all hall => ?_
  rw [Q.signers] at hall
  have la : all.val.length = c.all.length := by simp [Course.all, ← hall]
  rw [new_inquiry, bind_tc_ok, Q.signers]
  refine .step (nones_spec ..) fun v hv => .step default_spec fun b hb => .step (Usize.sub_spec (by scalar_tac)) fun n hn =>
    .step (Usize.sub_spec (by split at er <;> scalar_tac)) fun i hi => ?_
  have : i.val ≤ 1 := by split at er <;> scalar_tac
  refine .step (Usize.mul_spec (by rw [b37]; omega)) fun i2 hi2 => .step (Usize.add_spec (by rw [hi2, b37]; scalar_tac)) fun each he => ?_
  have ee : each.val = if 0 < w then 69 else 32 := by rw [he, hi2, b37]; split at er <;> simp [*] <;> scalar_tac
  have en : n.val = c.all.length - 1 := by scalar_tac
  rw [mapM_eq_foldlM, ← en]
  refine Tracks.fold _ _ _ (fun k h y => ∃ made, y = .ok made ∧ Hears g.profile.n.val c.tale.signers (n.val * if 0 < w then 69 else 32) (gotIn got.val)
    (drafts (gotIn got.val) w n.val) h (c.all.take k) made.reduceOption) _ _ _ (by simp; omega) ⟨_, rfl, rfl, ?_, hb, by simp, by simp⟩ ?_
    (by rintro _ _ _ _ _ _ _ ⟨_, ⟨⟩, _⟩) ?_
  · rw [hv, ht, S.2.2.2.2.1]; simp [gotIn]
  · rintro k it it' h made hk e ⟨_, ⟨⟩, H⟩ y ex0
    obtain ⟨y, ex, rfl⟩ := run_map_ok ex0
    have hk' : k.val < c.all.length := by simp at hk; omega
    obtain ⟨_, e1, jn, -, -⟩ := member_at hall hc.1.signers_lt k.val (by omega)
    simp only [coordinator.after.Coordinator.hear_all_loop.body, e, bind_tc_ok]
    have : n.val * each.val ≤ 32 * 69 := Nat.mul_le_mul (by omega) (by rw [ee]; split <;> omega)
    step as ⟨len, hl⟩
    step as ⟨j, hj⟩
    rw [← hj] at e1 jn
    rw [ee] at hl
    rw [← hl] at H ⊢
    rw [List.getElem_zip, ← getElem!_pos c.voices k.val (by omega), show c.all[k.val] = j.val from e1.symm] at ex
    refine spec_bind (hear_spec G hg ht hr hc x hx z hz n rings len w (by omega) er hl got lg k j (by omega) jn h
      ((List.length_take_le' ..).trans (rising_le _)) H y ex) ?_
    rintro h' ⟨o, rfl, H'⟩
    refine (spec_ok _).2 ⟨_, rfl, _, rfl, ?_⟩
    rw [take_step _ hk', show c.all[k.val] = j.val from e1.symm, List.reduceOption_append]
    cases o <;> exact H'
  · rintro it it' h _ e ⟨made, rfl, H⟩
    simp only [coordinator.after.Coordinator.hear_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, _, rfl, by rwa [List.take_of_length_le (by simp; omega)] at H⟩

end Refine.FrazilRobust.Proof.Bureau
