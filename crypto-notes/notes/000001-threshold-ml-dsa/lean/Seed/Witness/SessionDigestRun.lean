import Seed.Witness.SessionDigestRunNet
import Seed.Witness.SessionPlays
/-! # A whole honest run with real digests: a final table, a vote and an answered test -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session.Dig
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ} {Dg : Type}

section Programs
variable {τ : Types} {X : Type 1} (rd : Pr → Inbox p τ → (Option (Post p τ) → X) → X) (proc : F → Pr) (M : Finset F)
  (j : F)
/-- The files of the makers in T. -/
def filesIn (T : Finset F) (a : F → Option (Post p τ)) : F → Option (File p τ) := fun h =>
  if h ∈ T then match a h with | some (_, .file y, _) => some y | _ => none else none
/-- From T echoes to the signatures on the root. k gets the posts of the three openings. -/
def closing (k : Inbox p τ → Inbox p τ → Inbox p τ → X) : (F → Option (Post p τ)) → X :=
  stage rd proc M fun a1 => stage rd proc M (fun a2 => stage rd proc M (fun a3 => stage rd proc M
    (fun _ => k (deliver a1 M j) (deliver a2 M j) (deliver a3 M j)) a3) a2) a1
/-- The whole session of the parties in M. k also gets the joins and the files of the makers in T. -/
def session (full : Prop) (T : Finset F)
    (k : Inbox p τ → (F → Option (File p τ)) → Inbox p τ → Inbox p τ → Inbox p τ → X) : X :=
  stage rd proc M (fun aJ => stage rd proc M (stage rd proc M (stage rd proc M fun aF =>
    if full then closing rd proc M j (k (deliver aJ M j) fun _ => none) aF
    else stage rd proc M (closing rd proc M j (k (deliver aJ M j) (filesIn T aF))) aF)) aJ) fun _ => none
end Programs
variable (w) in
/-- The table that anyone builds from the public posts. -/
def tableFrom (r : w.τ.Run) (M : Finset F) (δ : Dg) (L : F → Option (File p w.τ))
    (x1 x2 x3 : Inbox p (Real.τ w Dg)) : Real.Tab w Dg :=
  { tableAt r M L ((if p.committee r.1 \ M = ∅ then some 0 else
        w.base.decShown r.1 (p.committee r.1 \ M) (Real.shownIn x2)).getD 0)
      (((w.base.decCoin r.1 (Real.coinIn x1)).map (· 0)).getD 0) (w.base.unflat r.1 M fun l =>
        (w.base.decCol r.1 M (Real.gatherIn (τ := Real.τ w Dg) x3)).getD 0 (-((l.val : F) + 1))) with run := δ }

variable {Q St : Type} {R : Q → Type} {host : (x : Q) → St → R x × St} {view : St → Real.State w Dg} {rule : w.Rule}
  {real : Bool} {c : Real.Code w Dg} {z' : Real.Draws w Dg Y} {proc : F → Pr} {s : S} {M : Finset F} {j : F}
  {rd : Pr → Inbox p (Real.τ w Dg) → (Option (Post p (Real.τ w Dg)) → Prog Q R α) → Prog Q R α}
theorem kept_of {z : w.Draws Y} {π m} (h : Team w proc M s) (hm : Has z π m (runOf' w proc M s) M M)
    (hf : ∀ j y, m.files j = some y → j ∈ M) (ht : ∀ i, (m.tally i).2 = ∅) : Kept z (runOf' w proc M s) m := by
  refine ⟨fun i d o e => ?_, fun i d e => ?_, fun i y e => h.sub (hf i y e), ht⟩
  · rw [hm.held, heldOf] at e
    split_ifs at e with hi
    cases e
    exact ⟨h.sub hi, rfl⟩
  · rw [hm.counted, countedOf] at e
    split_ifs at e with hi
    cases e
    exact ⟨h.sub hi, rfl⟩
theorem body_image (y : F → Post p w.τ) (i : F) : deliver (image c z' s (each M y)) M j i =
    if i ∈ M then some (Real.dgB c z'.hash s (y i).2.1, (y i).2.2.1 j, (y i).2.2.2 j) else none := by
  simp only [deliver, image, each]
  split_ifs <;> rfl

theorem closing_runs (hw : w.Ok N B ε η) (hf : AllFind w)
    (hs : ∀ π x, Serves host view rule real z' (.round π x) (rd π x)) (h : Team w proc M s) {t0 : St}
    {m : F → Member p w.τ} {L}
    (hn : Net c z' proc s M (view t0) (each M fun _ => (.echoed (echoedAt (pull c z') (runOf' w proc M s) M L), .echo,
      fun _ => none, fun _ => none)) m) (hL : ∀ j y, L j = some y → j ∈ M)
    (hm : ∀ j ∈ M, Has (pull c z') (proc j) (m j) (runOf' w proc M s) M M ∧ (m j).last = some .echo ∧
      (m j).files = L ∧ (m j).joins = joinsOf w proc M ∧ ∀ i, ((m j).tally i).2 = ∅) :
    ∃ t4 t m' x1 x2 x3,
      Net c z' proc s M (view t4) (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none)) m' ∧
      tableFrom w (runOf' w proc M s) M (z'.hash (.run (runOf' w proc M s))) L x1 x2 x3 = Real.dgT z'.hash t ∧ t.s = s ∧
      (∀ j ∈ M, Has (pull c z') (proc j) (m' j) (runOf' w proc M s) M M ∧ (m' j).passed) ∧
      (view t4).record (runOf' w proc M s) ≠ none ∧ ∀ k o, Runs host (k x1 x2 x3) t4 o →
        Runs host (closing rd proc M j k (image c z' s (each M fun _ => (.echoed (echoedAt (pull c z')
          (runOf' w proc M s) M L), .echo, fun _ => none, fun _ => none)))) t0 o := by
  set r := runOf' w proc M s
  set z := pull c z'
  have hM : M ⊆ w.membersOf r := h.members.ge
  have hT : p.T r.1 ≤ #M := h.many
  have h3 : 2 * p.f r.1 + 1 ≤ #M := (hw.quorum s).1.trans hT
  have pt := fun j hj => (h.proc j hj).2
  have has : ∀ j ∈ M, ∀ l a b c d, Has z (proc j)
      { m j with last := l, passed := a, coin := b, shown := c, table := d } r M M := fun j hj _ _ _ _ _ => by
    obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (hm j hj).1
    exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
  have kp : ∀ j ∈ M, ∀ l a b c d, let m' : Member p w.τ :=
      { m j with last := l, passed := a, coin := b, shown := c, table := d }
      Kept z r m' ∧ (2 ≤ m'.rank → m'.joins = joinsOf w proc M) := fun j hj _ _ _ _ _ =>
    ⟨kept_of h (has j hj _ _ _ _ _) (fun i y e => hL i y ((hm j hj).2.2.1 ▸ e)) (hm j hj).2.2.2.2,
      fun _ => (hm j hj).2.2.2.1⟩
  obtain ⟨σ1, n1, -, x1, r1⟩ := all_runs (α := α) hw hs h hn
    (m' := fun j => { m j with last := some .coin, passed := true })
    (y := fun j => (.echoed (echoedAt z r M L), .coin (some (coinAt z r M j)), fun _ => none, fun _ => none))
    (each_off _) (fun j hj => by
      rw [coin_step (hm j hj).1 (hm j hj).2.1 hM hT fun b hb => by rw [body_each (Subset.refl M), if_pos hb],
        pt j hj]
      simp only [(hm j hj).2.2.1])
    (fun j hj i _ b e => ⟨by rw [each_on e, (hm j hj).1.ctx (.inl (hm j hj).2.1), (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2.1⟩) (fun j hj => kp j hj _ _ _ _ _) fun i b e => by rw [each_on e]; trivial
  obtain ⟨W, hW⟩ := finds (Bs := M) (hf s M).1 (poly_coinAt (z := z) hw hM hT) h3
  obtain ⟨σ2, n2, k2, -, r2⟩ := all_runs (α := α) hw hs h n1
    (m' := fun j => { m j with last := some .spread, passed := true, coin := some (W 0) })
    (y := fun j => (.echoed (echoedAt z r M L), .spread (some (slicesAt z r M (W 0) j, shownAt z r M (W 0) j)),
      fun _ => none, slicesAt z r M (W 0) j)) (each_off _) (fun j hj => by
      rw [spread_step hw (has j hj _ _ _ _ _) rfl (body_each (Subset.refl M) _ j) hW, pt j hj]
      simp only [(hm j hj).2.2.1])
    (fun j hj i _ b e => ⟨by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2.1⟩) (fun j hj => kp j hj _ _ _ _ _) fun i b e => by rw [each_on e]; trivial
  obtain ⟨W', hW'⟩ : ∃ W', (if p.committee r.1 \ M = ∅ then some 0 else w.base.decShown r.1 (p.committee r.1 \ M)
      fun b => if b ∈ M then some (shownAt z r M (W 0) b) else none) = some W' := by
    split_ifs
    · exact ⟨_, rfl⟩
    · exact finds (hf s _).2.1 (poly_shownAt hw hM hT _) h3
  have hc : ∀ j, w.base.decCol r.1 M (fun b => if b ∈ M then some (sliceAt z r M (W 0) b j) else none) =
      some (sliceAt z r M (W 0) · j) := fun j => by
    obtain ⟨W, e⟩ := finds (Bs := M) (hf s M).2.2 (poly_sliceAt (z := z) hw hM hT (W 0) j) h3
    rw [← sound_eq (hw.sound s M).2.2 (poly_sliceAt (z := z) hw hM hT _ j) e]
    exact e
  obtain ⟨σ3, n3, k3, -, r3⟩ := all_runs (α := α) hw hs h n2
    (m' := fun j => { m j with last := some .gather, passed := true, coin := some (W 0), shown := W' })
    (y := fun j => (.echoed (echoedAt z r M L), .gather (some (sliceAt z r M (W 0) 0 j)), fun _ => none,
      fun _ => none)) (each_off _) (fun j hj => by
      rw [gather_step (has j hj _ _ _ _ _) rfl (fun b => by rw [deliver_each (Subset.refl M), pt j hj]) hW' (hc _),
        pt j hj]
      simp only [(hm j hj).2.2.1])
    (fun j hj i _ b e => ⟨by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2.1⟩) (fun j hj => kp j hj _ _ _ _ _) fun i b e => by
      rw [each_on e]
      exact ⟨rfl, fun j hj => if_neg fun a => hj (membersOf_subset a)⟩
  obtain ⟨Z, hZ⟩ := finds (Bs := M) (hf s M).2.2 (poly_sliceAt' (z := z) (r := r) (D := M) (W 0) 0) h3
  set t := tableAt r M L W' (W 0) (w.base.unflat r.1 M fun l => Z (-((l.val : F) + 1))) with ht
  obtain ⟨σ4, n4, k4, -, r4⟩ := all_runs (α := α) hw hs h n3
    (m' := fun j => { m j with last := some .show, passed := true, coin := some (W 0), shown := W', table := some t })
    (y := fun j => (.sid s, .show t, fun _ => none, fun _ => none)) (each_off _) (fun j hj => by
      rw [show_step (has j hj _ _ _ _ _) rfl (body_each (Subset.refl M) _ j) rfl hZ]
      simp only [(hm j hj).2.2.1, ht]
      rfl)
    (fun j hj i _ b e => ⟨by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2.1⟩) (fun j hj => kp j hj _ _ _ _ _) fun i b e => by rw [each_on e]; trivial
  refine ⟨σ4, t, _, _, _, _, n4, ?_, rfl, fun j hj => ⟨has j hj _ _ _ _ _, rfl⟩, k4 _ (k3 _ (k2 _ ?_)),
    fun k o e => r1 _ o (r2 _ o (r3 _ o (r4 _ o e)))⟩
  · have e1 : ∀ y : F → p.Coin, Real.coinIn (deliver (image c z' s (each M fun j => (.echoed (echoedAt z r M L),
        .coin (some (y j)), fun _ => none, fun _ => none))) M j) = fun b => if b ∈ M then some (y b) else none :=
      fun y => funext fun b => by rw [Real.coinIn, body_image]; split_ifs <;> rfl
    have e2 : ∀ (u : F → F → Option (Col → F)) (y : F → Shown p), Real.shownIn (deliver (image c z' s (each M fun j =>
        (.echoed (echoedAt z r M L), .spread (some (u j, y j)), fun _ => none, u j))) M j) =
        fun b => if b ∈ M then some (y b) else none :=
      fun u y => funext fun b => by rw [Real.shownIn, body_image]; split_ifs <;> rfl
    have e3 : ∀ y : F → Col → F, Real.gatherIn (deliver (image c z' s (each M fun j => (.echoed (echoedAt z r M L),
        .gather (some (y j)), fun _ => none, fun _ => none))) M j) = fun b => if b ∈ M then some (y b) else none :=
      fun y => funext fun b => by rw [Real.gatherIn, body_image]; split_ifs <;> rfl
    unfold tableFrom
    rw [e1, e2, e3, hW', show w.base.decCoin r.1 _ = _ from hW, show w.base.decCol r.1 M _ = _ from hZ]
    rfl
  · obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #M by omega)
    have := x1 i hi rfl
    rwa [show ({ m i with last := some .coin, passed := true } : Member p w.τ).joins = _ from (hm i hi).2.2.2.1] at this

theorem session_runs (hw : w.Ok N B ε η) (hf : AllFind w)
    (hs : ∀ π x, Serves host view rule real z' (.round π x) (rd π x)) (h : Team w proc M s) (c : Real.Code w Dg)
    {t0 : St} (h0 : view t0 = {}) :
    ∃ t4 t m' xJ L x1 x2 x3,
      Net c z' proc s M (view t4) (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none)) m' ∧
      Real.joinsIn (τ := Real.τ w Dg) s xJ = joinsOf w proc M ∧
      tableFrom w (runOf' w proc M s) M (z'.hash (.run (runOf' w proc M s))) L x1 x2 x3 = Real.dgT z'.hash t ∧ t.s = s ∧
      (∀ j ∈ M, Has (pull c z') (proc j) (m' j) (runOf' w proc M s) M M ∧ (m' j).passed) ∧
      (view t4).record (runOf' w proc M s) ≠ none ∧ ∀ k o, Runs host (k xJ L x1 x2 x3) t4 o →
        Runs host (session rd proc M j (p.committee s \ M = ∅) (w.base.low (2 * p.f s + 1) M) k) t0 o := by
  set r := runOf' w proc M s
  set z := pull c z'
  have hM : M ⊆ w.membersOf r := h.members.ge
  have pt := fun j hj => (h.proc j hj).2
  have k0 : ∀ l J, Kept z r { last := l, joins := J } := fun _ _ => ⟨nofun, nofun, nofun, fun _ => rfl⟩
  obtain ⟨σ1, n1, -, -, r1⟩ := all_runs (α := α) (c := c) (t := t0) hw hs h (a := fun _ => none) (m := fun _ => {})
    ⟨by rw [h0], by rw [h0], fun _ _ => by rw [h0]; rfl, nofun⟩ (m' := fun _ => { last := some .join })
    (y := fun j => (.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2, fun _ => none, fun _ => none))
    (fun _ _ => rfl) (fun j hj => by rw [← (h.proc j hj).1]; rfl) nofun
    (fun _ _ => ⟨k0 _ _, fun a => absurd a (by simp [Member.rank])⟩) nofun
  obtain ⟨σ2, n2, -, -, r2⟩ := all_runs (α := α) hw hs h n1
    (m' := fun _ => { last := some .deal, joins := joinsOf w proc M })
    (y := fun j => (.run r, .deal (hdealing z r j), hparts z r j, fun _ => none)) (each_off _)
    (fun j hj => by
      have := deal_step (z := z) (π := proc j) (m := { last := some .join }) (J := joinsOf w proc M) rfl
        (fun i => (body_each (Subset.refl M) (fun j => ((.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2,
          fun _ => none, fun _ => none) : Post p w.τ)) j i).trans (by simp only [joinsOf]; split_ifs <;> rfl))
        (fun i hi => by rw [(h.proc j hj).1]; exact h.sub (by by_contra b; simp [joinsOf, b] at hi))
        (by rw [(h.proc j hj).2]; exact if_pos hj) (by rw [(h.proc j hj).1, h.members]; exact h.many)
      rwa [(h.proc j hj).1, (h.proc j hj).2] at this)
    (fun j hj i _ b e => ⟨by rw [each_on e, ← (h.proc j hj).1]; rfl, .inl rfl⟩)
    (fun _ _ => ⟨k0 _ _, fun a => absurd a (by simp [Member.rank, Step.rank])⟩) fun i b e => by rw [each_on e]; trivial
  obtain ⟨σ3, n3, -, -, r3⟩ := all_runs (α := α) hw hs h n2
    (m' := stated proc z M s fun _ => M) (y := statements proc z M s fun _ => M) (each_off _)
    (fun j hj => by
      have := state_step (z := z) hw (h.in hj (m := { last := some .deal, joins := joinsOf w proc M }) rfl) rfl
        (As := M) hM (x := Session.deliver (each M fun j =>
          ((.run r, .deal (hdealing z r j), hparts z r j, fun _ => none) : Post p w.τ)) M j)
        fun i => by rw [deliver_each (Subset.refl M), (h.proc j hj).2]
      rwa [(h.proc j hj).2] at this)
    (fun j hj i _ b e => ⟨by
      rw [each_on e]
      exact congrArg Ctx.run (h.in hj (m := { last := some .deal, joins := joinsOf w proc M }) rfl).run.symm, .inr rfl⟩)
    (fun _ _ => ⟨k0 _ _, fun _ => rfl⟩) fun i b e => by rw [each_on e]; exact ⟨rfl, rfl⟩
  have st := fun j hj => answer_step (z := z) hw (h.in hj (m := stated proc z M s (fun _ => M) j) rfl) rfl (As := M)
    (D := M) (by rw [pt j hj]; rfl) rfl hM hM (a := fun _ => M)
    (x := Session.deliver (each M (statements proc z M s fun _ => M)) M j) (body_each (Subset.refl M) _ j)
    (fun i => ⟨fun hi => ⟨hi, by simpa [hi] using h.many⟩, (·.1)⟩) h.many
  have c0 : ∀ j ∈ M, ∀ i ∈ M, ∀ b, each M (statements proc z M s fun _ => M) i = some b →
      b.1 = context w.plan (w.env z (proc j)) (stated proc z M s (fun _ => M) j) ∧
        ((stated proc z M s (fun _ => M) j).last = some .join ∨
          (stated proc z M s (fun _ => M) j).joins = joinsOf w proc M) := fun j hj i _ b e => ⟨by
    rw [each_on e]
    exact congrArg Ctx.run (h.in hj (m := stated proc z M s (fun _ => M) j) rfl).run.symm, .inr rfl⟩
  have k3 : ∀ j ∈ M, Kept z r (stated proc z M s (fun _ => M) j) ∧
      (2 ≤ (stated proc z M s (fun _ => M) j).rank → (stated proc z M s (fun _ => M) j).joins = joinsOf w proc M) :=
    fun j _ => ⟨⟨fun i d o e => by
      simp only [stated, heldOf] at e
      split_ifs at e with hi
      cases e
      exact ⟨h.sub hi, rfl⟩, nofun, nofun, fun _ => rfl⟩, fun _ => rfl⟩
  have f3 : ∀ i b, each M (statements proc z M s fun _ => M) i = some b → Fair z r i b := fun i b e => by
    rw [each_on e]
    intro l b id e
    simp only [goodsOf] at e
    split_ifs at e
    cases e
    rfl
  let m1 (l : Step) (L : F → Option (File p w.τ)) (j : F) : Member p w.τ := { stated proc z M s (fun _ => M) j with
    tally := tallyOf M M fun _ => M, counted := countedOf z r M, last := some l, files := L }
  have has : ∀ l L, ∀ j ∈ M, Has z (proc j) (m1 l L j) r M M := fun l L j hj => by
    obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (st j hj).1
    exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
  have tl : ∀ i, (tallyOf M M (fun _ => M) i).2 = ∅ := fun i => by unfold tallyOf; split_ifs <;> rfl
  have eJ : Real.joinsIn (τ := Real.τ w Dg) s (deliver (image c z' s (each M fun j => (.sid s,
      .join (w.keys (proc j)).1 (w.keys (proc j)).2, fun _ => none, fun _ => none))) M j) = joinsOf w proc M := by
    funext i
    rw [Real.joinsIn, body_image, joinsOf]
    by_cases hi : i ∈ M
    · rw [if_pos hi, if_pos hi]; exact if_pos (h.sub hi)
    · rw [if_neg hi, if_neg hi]
  unfold session
  by_cases hmiss : p.committee s \ M = ∅
  · obtain ⟨σ4, n4, -, -, r4⟩ := all_runs (α := α) hw hs h n3 (m' := m1 .echo fun _ => none)
      (y := fun _ => (.echoed (echoedAt z r M fun _ => none), .echo, fun _ => none, fun _ => none)) (each_off _)
      (fun j hj => (st j hj).2.trans (if_pos hmiss)) c0 k3 f3
    obtain ⟨σ5, t, m, x1, x2, x3, n5, e1, e2, e4, e3, r5⟩ := closing_runs (α := α) (j := j) hw hf hs h n4 nofun
      fun j hj => ⟨has _ _ j hj, rfl, rfl, rfl, tl⟩
    exact ⟨σ5, t, m, _, _, x1, x2, x3, n5, eJ, e1, e2, e4, e3,
      fun k o e => r1 _ o (r2 _ o (r3 _ o (r4 _ o (by rw [if_pos hmiss]; exact r5 _ o e))))⟩
  · have h3 : 2 * p.f r.1 + 1 ≤ #M := (hw.quorum s).1.trans h.many
    obtain ⟨σ4, n4, -, -, r4⟩ := all_runs (α := α) hw hs h n3 (m' := m1 .file fun _ => none)
      (y := fun j => (.counted (countedAt z r M), .file (fileAt z r M j), fun _ => none, fun _ => none)) (each_off _)
      (fun j hj => (st j hj).2.trans ((if_neg hmiss).trans (by rw [pt j hj]; rfl))) c0 k3 f3
    obtain ⟨σ5, n5, -, -, r5⟩ := all_runs (α := α) hw hs h n4 (m' := m1 .echo (listedOf z r M M))
      (y := fun _ => (.echoed (echoedAt z r M (listedOf z r M M)), .echo, fun _ => none, fun _ => none)) (each_off _)
      (fun j hj => echo_step hw (has _ _ j hj) rfl hM h3 (body_each (Subset.refl M) _ j))
      (fun j hj i _ b e => ⟨by rw [each_on e, ← (has .file (fun _ => none) j hj).countedCtx]; rfl, .inr rfl⟩)
      (fun j hj => ⟨kept_of h (has _ _ j hj) nofun tl, fun _ => rfl⟩) fun i b e => by rw [each_on e]; trivial
    obtain ⟨σ6, t, m, x1, x2, x3, n6, e1, e2, e4, e3, r6⟩ := closing_runs (α := α) (j := j) hw hf hs h n5
      (fun i y e => (hw.low _ _ h3).1 (Option.ite_none_right_eq_some.1 e).1)
      fun j hj => ⟨has _ _ j hj, rfl, rfl, rfl, tl⟩
    have eL : filesIn (w.base.low (2 * p.f s + 1) M) (image c z' s (each M fun j => (.counted (countedAt z r M),
        .file (fileAt z r M j), fun _ => none, fun _ => none))) = listedOf z r M M := by
      funext i
      refine if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl
      simp only [image, each, if_pos ((hw.low _ _ h3).1 hi)]
      rfl
    exact ⟨σ6, t, m, _, _, x1, x2, x3, n6, eJ, e1, e2, e4, e3,
      fun k o e => r1 _ o (r2 _ o (r3 _ o (r4 _ o (by rw [if_neg hmiss, eL]; exact r5 _ o (r6 _ o e)))))⟩

section Probe
variable {X : Type 1} (w) (proc M s j)
  (rd : Pr → Inbox p (Real.τ w Dg) → (Option (Post p (Real.τ w Dg)) → X) → X) (hash : w.τ.Run → (Dg → X) → X)
  (fix : Real.Tab w Dg → (Unit → X) → X) (vote : w.τ.Run → (Option K → X) → X) (test : w.τ.Run → (Option Y → X) → X)
/-- The session of M. Then the table, built from the posts, becomes final, a party votes, and a seed is tested. -/
def probe (ret : Bool → X) : X :=
  session rd proc M j (p.committee s \ M = ∅) (w.base.low (2 * p.f s + 1) M) fun xJ L x1 x2 x3 =>
    let r : w.τ.Run := (s, Real.joinsIn (τ := Real.τ w Dg) s xJ)
    hash r fun δ => fix (tableFrom w r M δ L x1 x2 x3) fun _ => vote r fun a => test r fun b =>
      ret (a.isSome && b.isSome)
end Probe
theorem probe_runs {rd : Pr → Inbox p (Real.τ w Dg) → (Option (Post p (Real.τ w Dg)) → Prog Q R Bool) → Prog Q R Bool}
    {hash fix vote test} (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) (hT : 1 < p.T s)
    (c : Real.Code w Dg) {u : U} {d : A.Ct} (hs : ∀ π x, Serves host view Safe real z' (.round π x) (rd π x))
    (h1 : ∀ r, Serves host view Safe real z' (.hash (.run r)) (hash r))
    (h2 : ∀ t, Serves host view Safe real z' (.fix t) (fix t))
    (h3 : ∀ r, Serves host view Safe real z' (.vote r (p.row u) j 0 d) (vote r))
    (h4 : ∀ r, Serves host view Safe real z' (.testSeed r u) (test r)) {t0 : St} (h0 : view t0 = {}) :
    ∃ t, Runs host (probe w proc s M j rd hash fix vote test .ret) t0 (true, t) ∧ ∃ y, (y, true) ∈ (view t).fixed := by
  obtain ⟨t4, t, m, xJ, L, x1, x2, x3, hn, eJ, eT, es, -, hD, run⟩ := session_runs (α := Bool) (j := j) hw hf hs h c h0
  set r := runOf' w proc M s
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hD
  obtain ⟨t5, v5, r5⟩ := h1 r t4
  obtain ⟨t6, v6, r6⟩ := h2 (Real.dgT z'.hash t) t5
  obtain ⟨t7, v7, r7⟩ := h3 r t6
  obtain ⟨t8, v8, r8⟩ := h4 r t7
  have s6 : (Real.dgT z'.hash t).s = s := es
  simp only [Real.step] at v5 v6 v7 v8
  rw [if_pos (by
    rw [s6, v5]
    exact h.many.trans (card_le_card fun i hi => mem_filter.2 ⟨h.sub hi, h.sub hi,
      .inr ⟨proc i, (h.proc i hi).1, (h.proc i hi).2, hn.log i _ (if_pos hi)⟩⟩))] at v6
  have b6 : (view t6).book = {} := by rw [v6, v5]; exact hn.book
  have b7 : (view t7).book = { votes := {(r, p.row u, j)} } := by
    rw [v7, b6, step_free rfl rfl]; rfl
  have safe : Safe { (view t7).book with seedTests := {(r, u)} } r (p.row u) false := by
    rw [b7]
    refine ⟨by simp [r, exposedIn_team h (X := ∅) (by simp)], lt_of_le_of_lt ?_ hT⟩
    refine (card_le_card (t := {j}) fun i hi => ?_).trans (card_singleton j).le
    simpa [r, exposedIn_team h (X := ∅) (by simp)] using (mem_filter.1 hi).2
  have b8 : (view t8).book = { (view t7).book with seedTests := {(r, u)} } := by
    rw [v8, test_step (by rw [b7]) (by rw [b7]), if_pos safe]
  refine ⟨t8, run _ _ ?_, Real.dgT z'.hash t, ?_⟩
  · simp only [eJ]
    refine r5 _ _ ?_
    rw [show tableFrom w (s, joinsOf w proc M) M (Real.reply z' (view t4) real (view t5) (.hash (.run r))) L x1 x2 x3 =
      _ from eT]
    refine r6 _ _ (r7 _ _ (r8 _ _ ?_))
    have d7 : (view t7).record r = some D := by rw [v7, v6, v5]; exact hD
    simp only [Real.reply, d7, b8, b7, Option.bind_some, mem_singleton, if_true, Option.isSome_some, Bool.and_self]
    exact Runs.ret ..
  · rw [v8, v7, v6, v5]
    simp [hn.book]

variable [Fintype Col] [Fintype Dg] [Nonempty Dg]
variable (w Dg Y proc M s j) in
/-- The probe as an adversary in the game on digests. -/
def player (u : U) (d : A.Ct) : Prog (Real.Call w Dg) (Real.Call.Reply Y) Bool :=
  let ask (x : Real.Call w Dg) := Prog.ask (R := Real.Call.Reply Y) (α := Bool) x
  probe w proc s M j (fun π x => ask (.round π x)) (fun r => ask (.hash (.run r))) (fun t => ask (.fix t))
    (fun r => ask (.vote r (p.row u) j 0 d)) (fun r => ask (.testSeed r u)) .ret
/-- On every draw an honest session on digests ends with a final table, a vote and an answered test. -/
theorem player_play (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) (hT : 1 < p.T s) (c : Real.Code w Dg)
    (u : U) (d : A.Ct) (real : Bool) :
    Real.play Safe real (player Y w Dg proc s M j u d) (fun b _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  have sv : ∀ x, Serves (α := Bool) (fun x σ => (Real.reply z σ real (Real.step z σ Safe x) x, Real.step z σ Safe x)) id
      Safe real z x (.ask x) := fun x σ => ⟨_, rfl, fun _ _ e => Runs.ask e⟩
  obtain ⟨t, e1, e2⟩ := probe_runs (j := j) (u := u) (d := d) (t0 := {}) hw hf h hT c (fun _ _ => sv _) (fun _ => sv _)
    (fun _ => sv _) (fun _ => sv _) (fun _ => sv _) rfl
  exact ⟨_, e1, iff_true_intro ⟨rfl, e2⟩⟩
end Seed.Witness.Session.Dig
