import Seed.Witness.SessionNet
/-! # A whole honest run, from the joins to a final table -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {g : Variant Y w} {rule : w.Rule} {real : Bool} {z : w.Draws Y} {σ : w.State} {M : Finset F} {s : S}

/-- One post of each party in M. -/
def each (M : Finset F) (y : F → Post p w.τ) : Held w := fun i => if i ∈ M then some (y i) else none
theorem deliver_each {T : Finset F} (hT : T ⊆ M) (y : F → Post p w.τ) (j i : F) : deliver (each M y) T j i =
    if i ∈ T then some ((y i).2.1, (y i).2.2.1 j, (y i).2.2.2 j) else none := by
  simp only [deliver, each]
  split_ifs with h1 h2
  · rfl
  · exact absurd (hT h1) h2
  · rfl
theorem body_each {T : Finset F} (hT : T ⊆ M) (y : F → Post p w.τ) (j i : F) :
    (deliver (each M y) T j i).map (·.1) = if i ∈ T then some (y i).2.1 else none := by
  rw [deliver_each hT]; split_ifs <;> rfl

variable (w proc s M) in
/-- The processes proc j of the parties in M, at least T of the committee, take part in the attempt s. -/
structure Team : Prop where
  proc : ∀ j ∈ M, w.attempt (proc j) = s ∧ w.point (proc j) = j
  sub : M ⊆ p.committee s
  many : p.T s ≤ #M
variable (w proc s M) in
abbrev runOf' : w.τ.Run := (s, joinsOf w proc M)
theorem Team.members (h : Team w proc M s) : w.membersOf (runOf' w proc M s) = M := by
  ext j
  rw [membersOf, mem_dom]
  exact ⟨fun a => by by_contra b; simp [joinsOf, b] at a, fun a => ⟨h.sub a, by simp [joinsOf, a]⟩⟩
theorem Team.in (h : Team w proc M s) {j : F} (hj : j ∈ M) {m : Member p w.τ} (hm : m.joins = joinsOf w proc M) :
    In (proc j) m (runOf' w proc M s) :=
  ⟨by rw [hm, (h.proc j hj).1], by rw [h.members, (h.proc j hj).2]; exact hj, by rw [h.members]; exact h.many,
    by rw [hm, (h.proc j hj).2]; exact if_pos hj⟩

/-- A round of all parties in M, where j gets the posts of T j. No member passes the echo, or the record is D. -/
theorem all_runs (h : Team w proc M s) {a m} (hn : Net proc M σ a m) {T : F → Finset F} (hT : ∀ j ∈ M, T j ⊆ M)
    {m' : F → Member p w.τ} {y : F → Post p w.τ} (ha : ∀ i ∉ M, a i = none)
    (hr : ∀ j ∈ M, round w.plan (w.env z (proc j)) (m j) (deliver a (T j) j) = some (m' j, y j))
    (hc : ∀ j ∈ M, ∀ i ∈ T j, ∀ b, a i = some b → b.1 = context w.plan (w.env z (proc j)) (m j) ∧
      ((m j).last = some .join ∨ (m j).joins = joinsOf w proc M)) :
    ∃ σ', Net proc M σ' (each M y) m' ∧ Next proc σ σ' M.toList m' y ∧ ∀ (k : Held w → w.Adversary Y α) r,
      Runs (g.host rule real z) (k (each M y)) σ' r → Runs (g.host rule real z) (stage proc M T k a) σ r := by
  obtain ⟨σ', h1, h2, h3⟩ := stage_runs (α := α) (g := g) (rule := rule) (real := real) h.proc h.sub hn
    (Subset.refl M) hT hr hc
  have e : (fun i => if i ∈ M then some (y i) else a i) = each M y := funext fun i => by
    simp only [each]; split_ifs with hi
    · rfl
    · exact ha i hi
  rw [e] at h1 h3
  exact ⟨σ', ⟨h1.book, h1.fixed, fun j hj => (h1.mem j hj).trans (if_pos hj), h1.rest, h1.log⟩, h2, h3⟩
theorem each_off (y : F → Post p w.τ) : ∀ i ∉ M, each M y i = none := fun _ hi => if_neg hi
theorem each_on {y : F → Post p w.τ} {i b} (h : each M y i = some b) : b = y i := by
  simp only [each] at h; split_ifs at h; exact (Option.some.inj h).symm

variable (proc M) in
/-- All join and deal. Then j gets the dealings of a j and states its verdicts. -/
def opening (a : F → Finset F) (k : Held w → w.Adversary Y α) : w.Adversary Y α :=
  stage proc M (fun _ => M) (stage proc M (fun _ => M) (stage proc M a k)) fun _ => none
variable (z proc M s) in
def stated (a : F → Finset F) (j : F) : Member p w.τ :=
  { last := some .state, joins := joinsOf w proc M, held := heldOf z (runOf' w proc M s) (a j) j }
variable (z proc M s) in
def statements (a : F → Finset F) (j : F) : Post p w.τ :=
  (.run (runOf' w proc M s), .state (goodsOf z (runOf' w proc M s) (a j)), fun _ => none, fun _ => none)
theorem opening_runs (hw : w.Ok N B ε η) (h : Team w proc M s) {a : F → Finset F} (ha : ∀ j ∈ M, a j ⊆ M) :
    ∃ σ, Net proc M σ (each M (statements proc z M s a)) (stated proc z M s a) ∧ (∀ r, σ.record r = none) ∧
      ∀ (k : Held w → w.Adversary Y α) r, Runs (g.host rule real z) (k (each M (statements proc z M s a))) σ r →
        Runs (g.host rule real z) (opening proc M a k) {} r := by
  set r := runOf' w proc M s
  obtain ⟨σ1, n1, x1, r1⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) (σ := {}) h
    (a := fun _ => none) (m := fun _ => {}) ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, nofun⟩ (T := fun _ => M)
    (fun _ _ => Subset.refl M) (m' := fun _ => { last := some .join })
    (y := fun j => (.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2, fun _ => none, fun _ => none))
    (fun _ _ => rfl) (fun j hj => by rw [← (h.proc j hj).1]; rfl) nofun
  obtain ⟨σ2, n2, x2, r2⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n1 (T := fun _ => M)
    (fun _ _ => Subset.refl M) (m' := fun _ => { last := some .deal, joins := joinsOf w proc M })
    (y := fun j => (.run r, .deal (hdealing z r j), hparts z r j, fun _ => none)) (each_off _)
    (fun j hj => by
      have := deal_step (z := z) (π := proc j) (m := { last := some .join }) (J := joinsOf w proc M) rfl
        (fun i => (body_each (Subset.refl M) (fun j => ((.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2,
          fun _ => none, fun _ => none) : Post p w.τ)) j i).trans (by simp only [joinsOf]; split_ifs <;> rfl))
        (fun i hi => by rw [(h.proc j hj).1]; exact h.sub (by by_contra b; simp [joinsOf, b] at hi))
        (by rw [(h.proc j hj).2]; exact if_pos hj) (by rw [(h.proc j hj).1, h.members]; exact h.many)
      rwa [(h.proc j hj).1, (h.proc j hj).2] at this)
    fun j hj i _ b e => ⟨by rw [each_on e, ← (h.proc j hj).1]; rfl, .inl rfl⟩
  obtain ⟨σ3, n3, x3, r3⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n2 ha
    (m' := stated proc z M s a) (y := statements proc z M s a) (each_off _)
    (fun j hj => by
      have := state_step (z := z) hw (h.in hj (m := { last := some .deal, joins := joinsOf w proc M }) rfl) rfl
        (As := a j) (h.members.symm ▸ ha j hj) (x := deliver (each M fun j =>
          ((.run r, .deal (hdealing z r j), hparts z r j, fun _ => none) : Post p w.τ)) (a j) j)
        fun i => by rw [deliver_each (ha j hj), (h.proc j hj).2]
      rwa [(h.proc j hj).2] at this)
    fun j hj i _ b e => ⟨by
      rw [each_on e]
      exact congrArg Ctx.run (h.in hj (m := { last := some .deal, joins := joinsOf w proc M }) rfl).run.symm, .inr rfl⟩
  exact ⟨σ3, n3, x3.none (x2.none (x1.none (fun _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl,
    fun k r e => r1 _ r (r2 _ r (r3 k r e))⟩

variable (proc M) in
/-- From T echoes to the signatures on the root. -/
def closing (k : Held w → w.Adversary Y α) : Held w → w.Adversary Y α :=
  stage proc M (fun _ => M) (stage proc M (fun _ => M) (stage proc M (fun _ => M) (stage proc M (fun _ => M) k)))
/-- The three decoders answer on true points. -/
def AllFind (w : Frame p Pr A K G Col k) : Prop := ∀ s M,
  Finds (p.f s) (w.base.decCoin s) ∧ Finds (p.f s) (w.base.decShown s M) ∧ Finds (p.f s) (w.base.decCol s M)
theorem Has.ctx {π m r As D} (h : Has z π m r As D) (hl : m.last = some .echo ∨ m.last = some .coin ∨
    m.last = some .spread ∨ m.last = some .gather) :
    context w.plan (w.env z π) m = .echoed (echoedAt z r D m.files) := by
  rw [← h.echoCtx]
  rcases hl with e | e | e | e <;> simp [context, e]
theorem closing_runs (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) {m : F → Member p w.τ} {L}
    (hn : Net proc M σ (each M fun _ => (.echoed (echoedAt z (runOf' w proc M s) M L), .echo, fun _ => none,
      fun _ => none)) m) (h0 : ∀ r, σ.record r = none)
    (hm : ∀ j ∈ M, Has z (proc j) (m j) (runOf' w proc M s) M M ∧ (m j).last = some .echo ∧ (m j).files = L ∧
      (m j).joins = joinsOf w proc M) :
    ∃ σ' t m', Net proc M σ' (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none)) m' ∧ t.s = s ∧
      σ'.record (runOf' w proc M s) = some (countedOf z (runOf' w proc M s) M, L) ∧
      (∀ j ∈ M, (m' j).held = heldOf z (runOf' w proc M s) M j ∧ (m' j).joins = joinsOf w proc M ∧
        Has z (proc j) (m' j) (runOf' w proc M s) M M ∧ (m' j).passed = true) ∧
      ∀ (k : Held w → w.Adversary Y α) r,
        Runs (g.host rule real z) (k (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ' r →
        Runs (g.host rule real z) (closing proc M k (each M fun _ => (.echoed (echoedAt z (runOf' w proc M s) M L),
          .echo, fun _ => none, fun _ => none))) σ r := by
  set r := runOf' w proc M s
  have hM : M ⊆ w.membersOf r := h.members.ge
  have hT : p.T r.1 ≤ #M := h.many
  have h3 : 2 * p.f r.1 + 1 ≤ #M := (hw.quorum s).1.trans hT
  have pt := fun j hj => (h.proc j hj).2
  have has : ∀ j ∈ M, ∀ l a b c d, Has z (proc j)
      { m j with last := l, passed := a, coin := b, shown := c, table := d }
      r M M := fun j hj _ _ _ _ _ => by
    obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (hm j hj).1
    exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
  obtain ⟨σ1, n1, x1, r1⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h hn (T := fun _ => M)
    (fun _ _ => Subset.refl M) (m' := fun j => { m j with last := some .coin, passed := true })
    (y := fun j => (.echoed (echoedAt z r M L), .coin (some (coinAt z r M j)), fun _ => none, fun _ => none))
    (each_off _) (fun j hj => by
      rw [coin_step (hm j hj).1 (hm j hj).2.1 hM hT fun b hb => by rw [body_each (Subset.refl M), if_pos hb],
        pt j hj]
      simp only [(hm j hj).2.2.1])
    fun j hj i _ b e => ⟨by rw [each_on e, (hm j hj).1.ctx (.inl (hm j hj).2.1), (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2⟩
  obtain ⟨W, hW⟩ := finds (Bs := M) (hf s M).1 (poly_coinAt (z := z) hw hM hT) h3
  obtain ⟨σ2, n2, x2, r2⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n1 (T := fun _ => M)
    (fun _ _ => Subset.refl M) (m' := fun j => { m j with last := some .spread, passed := true, coin := some (W 0) })
    (y := fun j => (.echoed (echoedAt z r M L), .spread (some (slicesAt z r M (W 0) j, shownAt z r M (W 0) j)),
      fun _ => none, slicesAt z r M (W 0) j)) (each_off _) (fun j hj => by
      rw [spread_step hw (has j hj _ _ _ _ _) rfl (body_each (Subset.refl M) _ j) hW, pt j hj]
      simp only [(hm j hj).2.2.1])
    fun j hj i _ b e => ⟨by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2⟩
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
  obtain ⟨σ3, n3, x3, r3⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n2 (T := fun _ => M)
    (fun _ _ => Subset.refl M)
    (m' := fun j => { m j with last := some .gather, passed := true, coin := some (W 0), shown := W' })
    (y := fun j => (.echoed (echoedAt z r M L), .gather (some (sliceAt z r M (W 0) 0 j)), fun _ => none,
      fun _ => none)) (each_off _) (fun j hj => by
      rw [gather_step (has j hj _ _ _ _ _) rfl (fun b => by rw [deliver_each (Subset.refl M), pt j hj]) hW' (hc _),
        pt j hj]
      simp only [(hm j hj).2.2.1])
    fun j hj i _ b e => ⟨by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2⟩
  obtain ⟨Z, hZ⟩ := finds (Bs := M) (hf s M).2.2 (poly_sliceAt' (z := z) (r := r) (D := M) (W 0) 0) h3
  set t := tableAt r M L W' (W 0) (w.base.unflat r.1 M fun l => Z (-((l.val : F) + 1))) with ht
  obtain ⟨σ4, n4, x4, r4⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n3 (T := fun _ => M)
    (fun _ _ => Subset.refl M)
    (m' := fun j => { m j with last := some .show, passed := true, coin := some (W 0), shown := W', table := some t })
    (y := fun j => (.sid s, .show t, fun _ => none, fun _ => none)) (each_off _) (fun j hj => by
      rw [show_step (has j hj _ _ _ _ _) rfl (body_each (Subset.refl M) _ j) rfl hZ]
      simp only [(hm j hj).2.2.1, ht]
      rfl)
    fun j hj i _ b e => ⟨by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1],
      .inr (hm j hj).2.2.2⟩
  refine ⟨σ4, t, _, n4, rfl, x4.keep _ _ (x3.keep _ _ (x2.keep _ _ ?_)), fun j hj => ?_,
    fun k r e => r1 _ r (r2 _ r (r3 _ r (r4 k r e)))⟩
  · obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #M by omega)
    have := x1.set j (mem_toList.2 hj) rfl
    rw [show (w.attempt (proc j), _) = r from (hm j hj).1.run] at this
    obtain ⟨D, e⟩ := Option.ne_none_iff_exists'.1 this
    rcases x1.from' r D e with e' | ⟨i, hi, -, e'⟩
    · simp [h0] at e'
    · rw [e, e', ← (hm i (mem_toList.1 hi)).1.counted, ← (hm i (mem_toList.1 hi)).2.2.1]
  · exact ⟨(hm j hj).1.held.trans (by rw [pt j hj]), (hm j hj).2.2.2, has j hj _ _ _ _ _, rfl⟩

variable (proc M s) in
/-- The whole session of the parties in M, with files if a party of the committee is missing. -/
def session (k : Held w → w.Adversary Y α) : w.Adversary Y α := opening proc M (fun _ => M) (stage proc M (fun _ => M)
  (if p.committee s \ M = ∅ then closing proc M k else stage proc M (fun _ => M) (closing proc M k)))
theorem session_calls {mark : w.Call → Bool} (hm : ∀ π x, mark (.round π x) = false) {n : ℕ}
    {k : Held w → w.Adversary Y α} (hk : ∀ a, (k a).Calls mark n) : (session proc M s k).Calls mark n := by
  have c : ∀ a, (closing proc M k a).Calls mark n :=
    stage_calls _ hm (stage_calls _ hm (stage_calls _ hm (stage_calls _ hm hk _ _) _ _) _ _) _ _
  refine stage_calls _ hm (stage_calls _ hm (stage_calls _ hm (stage_calls _ hm (fun a => ?_) _ _) _ _) _ _) _ _ _
  split_ifs
  · exact c a
  · exact stage_calls _ hm c _ _ a
theorem session_runs (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) :
    ∃ σ t m L, Net proc M σ (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none)) m ∧ t.s = s ∧
      σ.record (runOf' w proc M s) = some (countedOf z (runOf' w proc M s) M, L) ∧
      (∀ j ∈ M, (m j).held = heldOf z (runOf' w proc M s) M j ∧ (m j).joins = joinsOf w proc M ∧
        Has z (proc j) (m j) (runOf' w proc M s) M M ∧ (m j).passed = true) ∧
      ∀ (k : Held w → w.Adversary Y α) r,
        Runs (g.host rule real z) (k (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ r →
        Runs (g.host rule real z) (session proc M s k) {} r := by
  set r := runOf' w proc M s
  have hM : M ⊆ w.membersOf r := h.members.ge
  have pt := fun j hj => (h.proc j hj).2
  obtain ⟨σ0, n0, z0, r0⟩ := opening_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) hw h
    (a := fun _ => M) fun _ _ => Subset.refl M
  have st := fun j hj => answer_step (z := z) hw (h.in hj (m := stated proc z M s (fun _ => M) j) rfl) rfl (As := M)
    (D := M) (by rw [pt j hj]; rfl) rfl hM hM (a := fun _ => M)
    (x := deliver (each M (statements proc z M s fun _ => M)) M j) (body_each (Subset.refl M) _ j)
    (fun i => ⟨fun hi => ⟨hi, by simpa [hi] using h.many⟩, (·.1)⟩) h.many
  have c0 : ∀ j ∈ M, ∀ i ∈ M, ∀ b, each M (statements proc z M s fun _ => M) i = some b →
      b.1 = context w.plan (w.env z (proc j)) (stated proc z M s (fun _ => M) j) ∧
        ((stated proc z M s (fun _ => M) j).last = some .join ∨
          (stated proc z M s (fun _ => M) j).joins = joinsOf w proc M) := fun j hj i _ b e => ⟨by
    rw [each_on e]
    exact congrArg Ctx.run (h.in hj (m := stated proc z M s (fun _ => M) j) rfl).run.symm, .inr rfl⟩
  let m1 (l : Step) (L : F → Option (File p w.τ)) (j : F) : Member p w.τ := { stated proc z M s (fun _ => M) j with
    tally := tallyOf M M fun _ => M, counted := countedOf z r M, last := some l, files := L }
  have has : ∀ l L, ∀ j ∈ M, Has z (proc j) (m1 l L j) r M M := fun l L j hj => by
    obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (st j hj).1
    exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
  unfold session
  by_cases hmiss : p.committee s \ M = ∅
  · obtain ⟨σ1, n1, x1, r1⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n0
      (T := fun _ => M) (fun _ _ => Subset.refl M) (m' := m1 .echo fun _ => none)
      (y := fun _ => (.echoed (echoedAt z r M fun _ => none), .echo, fun _ => none, fun _ => none)) (each_off _)
      (fun j hj => (st j hj).2.trans (if_pos hmiss)) c0
    obtain ⟨σ2, t, m, n2, e1, e2, e3, r2⟩ := closing_runs (α := α) (g := g) (rule := rule) (real := real) hw hf h n1
      (x1.none z0 fun _ => rfl) fun j hj => ⟨has _ _ j hj, rfl, rfl, rfl⟩
    exact ⟨σ2, t, m, _, n2, e1, e2, e3, fun k r e => r0 _ r (r1 _ r (by rw [if_pos hmiss]; exact r2 k r e))⟩
  · obtain ⟨σ1, n1, x1, r1⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n0
      (T := fun _ => M) (fun _ _ => Subset.refl M) (m' := m1 .file fun _ => none)
      (y := fun j => (.counted (countedAt z r M), .file (fileAt z r M j), fun _ => none, fun _ => none)) (each_off _)
      (fun j hj => (st j hj).2.trans ((if_neg hmiss).trans (by rw [pt j hj]; rfl))) c0
    obtain ⟨σ2, n2, x2, r2⟩ := all_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) h n1
      (T := fun _ => M) (fun _ _ => Subset.refl M) (m' := m1 .echo (listedOf z r M M))
      (y := fun _ => (.echoed (echoedAt z r M (listedOf z r M M)), .echo, fun _ => none, fun _ => none)) (each_off _)
      (fun j hj => echo_step hw (has _ _ j hj) rfl hM ((hw.quorum s).1.trans h.many) (body_each (Subset.refl M) _ j))
      fun j hj i _ b e => ⟨by rw [each_on e, ← (has .file (fun _ => none) j hj).countedCtx]; rfl, .inr rfl⟩
    obtain ⟨σ3, t, m, n3, e1, e2, e3, r3⟩ := closing_runs (α := α) (g := g) (rule := rule) (real := real) hw hf h n2
      (x2.none (x1.none z0 fun _ => rfl) fun _ => rfl) fun j hj => ⟨has _ _ j hj, rfl, rfl, rfl⟩
    exact ⟨σ3, t, m, _, n3, e1, e2, e3,
      fun k r e => r0 _ r (r1 _ r (by rw [if_neg hmiss]; exact r2 _ r (r3 k r e)))⟩
end Seed.Witness.Session
