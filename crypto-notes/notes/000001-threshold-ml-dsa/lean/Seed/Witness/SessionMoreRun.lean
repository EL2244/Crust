import Seed.Witness.SessionMoreNet
import Seed.Proof.SessionTrueAlg
/-! # A whole run from any state, with or without a false complaint -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
theorem answer_form' {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} {q : Plan p τ}
    {e : Env p τ} {m : Member p τ} {x : Inbox p τ} {t : F → ℕ × Finset F}
    (ht : ∀ i, t i = ((m.held i).map fun d =>
      (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i)).getD (0, ∅)) (h0 : ¬ ∀ i, (t i).2 = ∅) :
    answer q e m x = plain { m with tally := t, last := some .answer } (.run (runOf q e m)) (.answer fun j =>
      if j ∈ (t e.me).2 ∧ #(t e.me).2 ≤ p.f e.s then
        (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none) := by
  obtain ⟨t', h, rfl⟩ : ∃ t', (answer q e m x = let m : Member p τ := { m with tally := t' }
      if ∀ i, (m.tally i).2 = ∅ then settle q e m else
        plain { m with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
          if j ∈ (m.tally e.me).2 ∧ #(m.tally e.me).2 ≤ p.f e.s then
            (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none)) ∧ t' = t := by
    refine ⟨_, rfl, funext fun i => ?_⟩
    rw [ht]
    cases m.held i <;> rfl
  exact h.trans (if_neg h0)
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {z : w.Draws Y} {σ₀ σ σ' : w.State} {L M : Finset F} {s : S}
  {H : (x : w.Call) → w.State → x.Reply Y × w.State} {φ : w.τ.Root → w.τ.Root}

section Steps
variable {r : w.τ.Run} {π : Pr} {m : Member p w.τ} {x : Inbox p w.τ}
variable (z r L) in
/-- The post after the count: the echo, or a file if a party is missing. -/
def settled (j : F) : Post p w.τ := if p.committee r.1 \ L = ∅ then
  (.echoed (echoedAt z r L fun _ => none), .echo, fun _ => none, fun _ => none)
  else (.counted (countedAt z r L), .file (fileAt z r L j), fun _ => none, fun _ => none)
variable (r L) in
def afterCount : Step := if p.committee r.1 \ L = ∅ then .echo else .file
theorem afterCount_ne : some (afterCount L r) ≠ some .show := by
  unfold afterCount
  split_ifs <;> exact nofun
theorem settle_step (hw : w.Ok N B ε η) (h : In π m r) (hh : m.held = heldOf z r L (w.point π))
    (hf : m.files = fun _ => none) (hL : L ⊆ w.membersOf r) (hT : p.T r.1 ≤ #L)
    (ht : ∀ i, (m.tally i).2 = ∅ ∧ (i ∈ L → p.T r.1 ≤ (m.tally i).1)) :
    settle w.plan (w.env z π) m =
      some ({ m with counted := countedOf z r L, last := some (afterCount L r) }, settled z L r (w.point π)) := by
  have hm : Has z π { m with counted := countedOf z r L } r L L :=
    ⟨⟨h.run, h.me, h.many, h.own⟩, hh, rfl, Subset.refl _, hL, hT⟩
  have e : (w.env z π).s = r.1 := congrArg Prod.fst h.run
  rw [settle_form (c := countedOf z r L) (fun i => by
      simp only [hh, heldOf, countedOf, e]
      by_cases hi : i ∈ L <;> simp [hi, ht]) (hm.dealers.symm ▸ e ▸ hT)]
  change (if missing (w.env z π) _ = ∅ then plain _ (.echoed (echoCtx w.plan (w.env z π) _)) _ else
    plain _ (.counted (countedCtx w.plan (w.env z π) _)) (.file (fileOf w.plan (w.env z π) _))) = _
  rw [hm.missing, hm.echoCtx, hm.countedCtx, hm.fileOf hw]
  simp only [settled, afterCount, hf]
  split_ifs <;> rfl

variable {a b : F}
variable (z r) in
/-- A complaint on the post of b. -/
def complaint (b : F) : F → Option (Bool × w.τ.Id) :=
  fun i => if i = b then some (false, r, b, hdealing z r b) else none
variable (L) in
def tallyWith (a b : F) : F → ℕ × Finset F := fun i => if i ∈ L then (#L, if i = b then {a} else ∅) else (0, ∅)
variable (z r) in
/-- The answers of j when a has complained of b. -/
def answers (a b j : F) : F → Option (w.τ.Cn × Option (Point p w.τ)) := fun i =>
  if j = b ∧ i = a then (hparts z r j i).map fun o => (w.coins r j i false, o.2) else none
theorem complaint_step (h : In π m r) (hl : m.last = some .state) (hh : m.held = heldOf z r L (w.point π))
    (hL : L ⊆ w.membersOf r) (ha : a ∈ w.membersOf r) (ha' : a ∉ L) (hb : b ∈ L) (hf : 1 ≤ p.f r.1)
    (hx : ∀ i, (x i).map (·.1) = if i ∈ L then some (.state (goodsOf z r L)) else
      if i = a then some (.state (complaint z r b)) else none) :
    round w.plan (w.env z π) m x = some ({ m with tally := tallyWith L a b, last := some .answer }, .run r,
      .answer (answers z r a b (w.point π)), fun _ => none, fun _ => none) := by
  have hs : ∀ i ∈ L, ∀ c, said w.plan (w.env z π) m x i (hdealing z r i) c =
      if c then L else if i = b then {a} else ∅ := by
    intro i hi c
    ext j
    have hr : runOf w.plan (w.env z π) m = r := h.run
    have hM : members (w.env z π) m = w.membersOf r := by rw [← h.run]; rfl
    rw [said, mem_filter, hr, hM]
    have hj := hx j
    constructor
    · rintro ⟨-, y, a', c', e1, e2⟩
      rw [e1] at hj
      split_ifs at hj with h1 h2 <;> simp only [Option.map_some, Option.some.injEq, Body.state.injEq] at hj
      · subst hj
        simp only [goodsOf, if_pos hi, Option.some.injEq, Prod.mk.injEq] at e2
        simp [← e2.1, h1]
      · subst hj
        simp only [complaint] at e2
        split_ifs at e2 with h3
        simp only [Option.some.injEq, Prod.mk.injEq] at e2
        simp [← e2.1, h2, h3]
      · cases hj
    · intro hj'
      cases c
      · simp only [Bool.false_eq_true, if_false] at hj'
        split_ifs at hj' with h3
        · obtain rfl := mem_singleton.1 hj'
          rw [if_neg ha', if_pos rfl] at hj
          obtain ⟨a', c', e1⟩ := body_of hj
          exact ⟨ha, _, a', c', e1, by rw [h3]; exact if_pos rfl⟩
        · cases hj'
      · simp only [if_true] at hj'
        rw [if_pos hj'] at hj
        obtain ⟨a', c', e1⟩ := body_of hj
        exact ⟨hL hj', _, a', c', e1, if_pos hi⟩
  simp only [Session.round, hl]
  rw [answer_form' (t := tallyWith L a b) (fun i => by
    simp only [hh, heldOf, tallyWith]
    split_ifs with h1 h2
    · simp only [Option.map_some, Option.getD_some, hs i h1, if_true, Bool.false_eq_true, if_false, if_pos h2]
      rw [erase_eq_of_notMem (by rw [mem_singleton]; exact fun e => ha' (e ▸ h1))]
    · simp [hs i h1, h2]
    · rfl) fun c => by simpa [tallyWith, hb] using c b]
  obtain ⟨rfl, -, -, -⟩ := h
  refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Body.answer (funext fun i => ?_)) rfl)))
  change (if i ∈ (tallyWith L a b (w.point π)).2 ∧ #(tallyWith L a b (w.point π)).2 ≤ p.f (w.attempt π) then _
    else _) = _
  simp only [answers, parts_eq, tallyWith]
  by_cases h1 : w.point π = b
  · by_cases h2 : i = a <;> simp [h1, h2, hb, show 1 ≤ p.f (w.attempt π) from hf]
    rw [← h1]; rfl
  · by_cases h2 : w.point π ∈ L <;> simp [h1, h2]
theorem answered_step (hw : w.Ok N B ε η) (h : In π m r) (hl : m.last = some .answer)
    (hh : m.held = heldOf z r L (w.point π)) (hf : m.files = fun _ => none) (ht : m.tally = tallyWith L a b)
    (hL : L ⊆ w.membersOf r) (hT : p.T r.1 ≤ #L) (ha : a ∈ w.membersOf r) (ha' : a ∉ L) (hb : b ∈ L)
    (hx : (x b).map (·.1) = some (.answer (answers z r a b b))) :
    round w.plan (w.env z π) m x = some ({ m with
      tally := fun i => ((m.tally i).1, ∅), counted := countedOf z r L, last := some (afterCount L r) },
      settled z L r (w.point π)) := by
  obtain ⟨c1, c2, e1⟩ := body_of hx
  have hp := answer_passes (z := z) (hw.zero _) h.run (mem_erase.2 ⟨fun e : a = b => ha' (e ▸ hb), ha⟩) e1
    (if_pos ⟨rfl, rfl⟩)
  have e : (fun i => ((m.tally i).1, {j ∈ (m.tally i).2 |
      ¬ ∃ d ∈ m.held i, reopens w.plan (w.env z π) m x i j d.1})) = fun i => ((m.tally i).1, (∅ : Finset F)) := by
    funext i
    refine Prod.ext rfl (filter_eq_empty_iff.2 fun j hj hn => ?_)
    simp only [ht, tallyWith] at hj
    split_ifs at hj with h1 h2
    · obtain rfl := mem_singleton.1 hj
      subst h2
      exact hn ⟨_, by rw [hh]; exact if_pos h1, hp⟩
    · cases hj
    · cases hj
  simp only [Session.round, hl, file]
  rw [e]
  exact settle_step hw ⟨h.run, h.me, h.many, h.own⟩ hh hf hL hT fun i => ⟨rfl, fun hi => by
    simp only [ht, tallyWith, if_pos hi]; exact hT⟩
end Steps

variable (w proc M s) in
def joinPost (j : F) : Post p w.τ :=
  (.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2, fun _ => none, fun _ => none)
variable (w proc L M s) in
/-- All of L join, the adversary adds the joins of the corrupt members, and L deals and states its verdicts. -/
def start (k : Held w → w.Adversary Y α) : w.Adversary Y α := go proc L L id
  (go proc L M (fun a i => if i ∈ L then a i else each M (joinPost w proc s) i) (go proc L L id k)) fun _ => none
theorem start_runs (hH : Hosts z H φ) (hw : w.Ok N B ε η) (h : Crew w proc L M s σ₀.book)
    (h0 : ∀ j ∈ L, σ₀.mem (proc j) = {}) (hr : σ₀.record (runOf' w proc M s) = none) :
    ∃ σ, Since proc σ₀ L M σ (each L (statements proc z M s fun _ => L)) (stated proc z M s fun _ => L) ∧
      σ.record (runOf' w proc M s) = none ∧ ∀ (k : Held w → w.Adversary Y α) o,
        Runs H (k (each L (statements proc z M s fun _ => L))) σ o → Runs H (start w proc L M s k) σ₀ o := by
  set r := runOf' w proc M s
  have t := h.team
  have hp := fun j hj => h.proc' j (h.part hj)
  obtain ⟨σ1, n1, x1, r1⟩ := go_runs (α := α) hH h (σ := σ₀) (a := fun _ => none) (m := fun _ => {})
    ⟨rfl, rfl, h0, fun _ _ => rfl, fun _ _ e => e, fun _ _ => rfl, List.Subset.refl _, nofun⟩ h.part
    (f := id) (fun _ _ => rfl)
    (m' := fun _ => { last := some .join }) (y := joinPost w proc s)
    (fun j hj => by rw [joinPost, ← (hp j hj).1]; rfl) nofun (fun _ _ => .inl ⟨rfl, fun _ => rfl, rfl⟩)
  have e1 : (fun i => if i ∈ L then each L (joinPost w proc s) i else each M (joinPost w proc s) i) =
      each M (joinPost w proc s) := funext fun i => by
    split_ifs with hi
    · simp [each, hi, h.part hi]
    · rfl
  obtain ⟨σ2, n2, x2, r2⟩ := go_runs (α := α) hH h n1 (Subset.refl M)
    (f := fun a i => if i ∈ L then a i else each M (joinPost w proc s) i) (fun i hi => if_pos hi)
    (m' := fun _ => { last := some .deal, joins := joinsOf w proc M })
    (y := fun j => (.run r, .deal (hdealing z r j), hparts z r j, fun _ => none))
    (fun j hj => by
      have := deal_step (z := z) (π := proc j) (m := { last := some .join }) (J := joinsOf w proc M) rfl
        (fun i => (body_each (Subset.refl M) (joinPost w proc s) j i).trans
          (by simp only [joinsOf, joinPost]; split_ifs <;> rfl))
        (fun i hi => by rw [(hp j hj).1]; exact h.sub (by by_contra b; simp [joinsOf, b] at hi))
        (by rw [(hp j hj).2]; exact if_pos (h.part hj)) (by rw [(hp j hj).1, t.members]; exact t.many)
      rw [(hp j hj).1, (hp j hj).2] at this
      rw [e1]
      exact this)
    (fun j hj i _ b e => by rw [each_on e, joinPost, ← (hp j hj).1]; rfl) (fun _ _ => .inr (.inl ⟨rfl, rfl⟩))
  obtain ⟨σ3, n3, x3, r3⟩ := go_runs (α := α) hH h n2 h.part (f := id) (fun _ _ => rfl)
    (m' := stated proc z M s fun _ => L) (y := statements proc z M s fun _ => L)
    (fun j hj => by
      have := state_step (z := z) hw
        (t.in (h.part hj) (m := { last := some .deal, joins := joinsOf w proc M }) rfl) rfl
        (As := L) (t.members.symm ▸ h.part) (x := deliver (each L fun j =>
          ((.run r, .deal (hdealing z r j), hparts z r j, fun _ => none) : Post p w.τ)) L j)
        fun i => by rw [deliver_each (Subset.refl L), (hp j hj).2]
      rwa [(hp j hj).2] at this)
    (fun j hj i _ b e => by
      rw [each_on e]
      exact congrArg Ctx.run (t.in (h.part hj) (m := { last := some .deal, joins := joinsOf w proc M }) rfl).run.symm)
    (fun _ _ => .inr (.inr ⟨rfl, rfl⟩))
  exact ⟨σ3, n3, still_none x3 (still_none x2 (still_none x1 hr fun _ _ => rfl) fun _ _ => rfl) fun _ _ => rfl,
    fun k o e => r1 _ o (r2 _ o (r3 k o e))⟩

variable (z proc L M s) in
/-- The members of L have counted L, and their last step was l. -/
def Ready (m : F → Member p w.τ) (l : Step) (Fl : F → Option (File p w.τ)) : Prop := ∀ j ∈ L,
  Has z (proc j) (m j) (runOf' w proc M s) L L ∧ (m j).last = some l ∧ (m j).files = Fl ∧
    (m j).joins = joinsOf w proc M
variable (proc L) in
/-- From T echoes to the signatures on the root. -/
def close (k : Held w → w.Adversary Y α) : Held w → w.Adversary Y α :=
  go proc L L id (go proc L L id (go proc L L id (go proc L L id k)))
variable (z proc σ₀ L M s) in
/-- The run has ended in σ with the root t: all of L signed it, hold all points and got T echoes. -/
structure Ended (σ : w.State) (t : w.τ.Root) (φ : w.τ.Root → w.τ.Root := id) : Prop where
  since : Since proc σ₀ L M σ (each L fun _ => (.sid s, .show t, fun _ => none, fun _ => none)) fun j => σ.mem (proc j)
  att : t.s = s
  run : t.run = runOf' w proc M s
  record : ∃ Fl, σ.record (runOf' w proc M s) = some (countedOf z (runOf' w proc M s) L, Fl)
  has : ∀ j ∈ L, Has z (proc j) (σ.mem (proc j)) (runOf' w proc M s) L L ∧ (σ.mem (proc j)).passed
  tru : ∃ t₀, t = φ t₀ ∧ t₀.dealers = L ∧ ∀ v j, t₀.entry v j 0 = entriesAt z (runOf' w proc M s) L t₀.coin 0 v j
theorem close_runs (hH : Hosts z H φ) (hw : w.Ok N B ε η) (hf : AllFind w) (h : Crew w proc L M s σ₀.book) {m Fl}
    (hn : Since proc σ₀ L M σ (each L fun _ => (.echoed (echoedAt z (runOf' w proc M s) L Fl), .echo, fun _ => none,
      fun _ => none)) m) (h0 : σ.record (runOf' w proc M s) = none) (hm : Ready proc z L M s m .echo Fl) :
    ∃ σ' t, Ended proc z σ₀ L M s σ' t φ ∧ ∀ (k : Held w → w.Adversary Y α) o,
      Runs H (k (each L fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ' o →
      Runs H (close proc L k (each L fun _ => (.echoed (echoedAt z (runOf' w proc M s) L Fl),
        .echo, fun _ => none, fun _ => none))) σ o := by
  set r := runOf' w proc M s
  have hM : L ⊆ w.membersOf r := h.part.trans h.team.members.ge
  have hT : p.T r.1 ≤ #L := h.many
  have h3 : 2 * p.f r.1 + 1 ≤ #L := (hw.quorum s).1.trans hT
  have pt := fun j hj => (h.proc' j (h.part hj)).2
  have has : ∀ j ∈ L, ∀ l a b c d, Has z (proc j)
      { m j with last := l, passed := a, coin := b, shown := c, table := d } r L L := fun j hj _ _ _ _ _ => by
    obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (hm j hj).1
    exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩
  have js := fun j hj => (hm j hj).2.2.2
  obtain ⟨σ1, n1, x1, r1⟩ := go_runs (α := α) hH h hn h.part (f := id) (fun _ _ => rfl)
    (m' := fun j => { m j with last := some .coin, passed := true })
    (y := fun j => (.echoed (echoedAt z r L Fl), .coin (some (coinAt z r L j)), fun _ => none, fun _ => none))
    (fun j hj => by
      rw [id, coin_step (hm j hj).1 (hm j hj).2.1 hM hT fun b hb => by rw [body_each (Subset.refl L), if_pos hb],
        pt j hj]
      simp only [(hm j hj).2.2.1]
      rfl)
    (fun j hj i _ b e => by rw [each_on e, (hm j hj).1.ctx (.inl (hm j hj).2.1), (hm j hj).2.2.1])
    (fun j hj => .inr (.inr ⟨js j hj, js j hj⟩))
  obtain ⟨W, hW⟩ := finds (Bs := L) (hf s L).1 (poly_coinAt (z := z) hw hM hT) h3
  obtain ⟨σ2, n2, x2, r2⟩ := go_runs (α := α) hH h n1 h.part (f := id) (fun _ _ => rfl)
    (m' := fun j => { m j with last := some .spread, passed := true, coin := some (W 0) })
    (y := fun j => (.echoed (echoedAt z r L Fl), .spread (some (slicesAt z r L (W 0) j, shownAt z r L (W 0) j)),
      fun _ => none, slicesAt z r L (W 0) j)) (fun j hj => by
      rw [id, spread_step hw (has j hj _ _ _ _ _) rfl (body_each (Subset.refl L) _ j) hW, pt j hj]
      simp only [(hm j hj).2.2.1])
    (fun j hj i _ b e => by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1])
    (fun j hj => .inr (.inr ⟨js j hj, js j hj⟩))
  obtain ⟨W', hW'⟩ : ∃ W', (if p.committee r.1 \ L = ∅ then some 0 else w.base.decShown r.1 (p.committee r.1 \ L)
      fun b => if b ∈ L then some (shownAt z r L (W 0) b) else none) = some W' := by
    split_ifs
    · exact ⟨_, rfl⟩
    · exact finds (hf s _).2.1 (poly_shownAt hw hM hT _) h3
  have hc : ∀ j, w.base.decCol r.1 L (fun b => if b ∈ L then some (sliceAt z r L (W 0) b j) else none) =
      some (sliceAt z r L (W 0) · j) := fun j => by
    obtain ⟨W, e⟩ := finds (Bs := L) (hf s L).2.2 (poly_sliceAt (z := z) hw hM hT (W 0) j) h3
    rw [← sound_eq (hw.sound s L).2.2 (poly_sliceAt (z := z) hw hM hT _ j) e]
    exact e
  obtain ⟨σ3, n3, x3, r3⟩ := go_runs (α := α) hH h n2 h.part (f := id) (fun _ _ => rfl)
    (m' := fun j => { m j with last := some .gather, passed := true, coin := some (W 0), shown := W' })
    (y := fun j => (.echoed (echoedAt z r L Fl), .gather (some (sliceAt z r L (W 0) 0 j)), fun _ => none,
      fun _ => none)) (fun j hj => by
      rw [id, gather_step (has j hj _ _ _ _ _) rfl (fun b => by rw [deliver_each (Subset.refl L), pt j hj]) hW' (hc _),
        pt j hj]
      simp only [(hm j hj).2.2.1])
    (fun j hj i _ b e => by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1])
    (fun j hj => .inr (.inr ⟨js j hj, js j hj⟩))
  obtain ⟨Z, hZ⟩ := finds (Bs := L) (hf s L).2.2 (poly_sliceAt' (z := z) (r := r) (D := L) (W 0) 0) h3
  set t := tableAt r L Fl W' (W 0) (w.base.unflat r.1 L fun l => Z (-((l.val : F) + 1))) with ht
  obtain ⟨hφ, rd, g1, -, g3⟩ := hH
  obtain ⟨σ4, n4, x4, r4⟩ := go_by (α := α) g1 h n3 h.part (f := id) (fun _ _ => rfl)
    (m' := fun j => { m j with
      last := some .show, passed := true, coin := some (W 0), shown := W', table := some (φ t) })
    (y := fun j => (.sid s, .show (φ t), fun _ => none, fun _ => none)) (fun j hj => by
      have es : (w.env z (proc j)).s = s := (h.proc' j (h.part hj)).1
      rw [g3 _ _ _ t rfl (by
        rw [id, show_step (has j hj _ _ _ _ _) rfl (body_each (Subset.refl L) _ j) rfl hZ, es]
        simp only [(hm j hj).2.2.1, ht]
        rfl), es])
    (fun j hj i _ b e => by rw [each_on e, (has j hj _ _ _ _ _).ctx (by simp), ← (hm j hj).2.2.1])
    (fun j hj => .inr (.inr ⟨js j hj, js j hj⟩))
  refine ⟨σ4, φ t, ⟨⟨n4.book, n4.fixed, fun _ _ => rfl, n4.rest, n4.keep, n4.only, n4.old, n4.log⟩, (hφ t).1,
    (hφ t).2, ⟨Fl, x4.keep _ _ (x3.keep _ _ (x2.keep _ _ ?_))⟩, fun j hj => ?_, t, rfl, rfl, fun v j => ?_⟩,
    fun k o e => r1 _ o (r2 _ o (r3 _ o (r4 k o e)))⟩
  · obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #L by omega)
    have := x1.set j (mem_toList.2 hj) rfl
    rw [show (w.attempt (proc j), _) = r from (hm j hj).1.run] at this
    obtain ⟨D, e⟩ := Option.ne_none_iff_exists'.1 this
    rcases x1.from' r D e with e' | ⟨i, hi, -, e'⟩
    · simp [h0] at e'
    · rw [e, e', ← (hm i (mem_toList.1 hi)).1.counted, ← (hm i (mem_toList.1 hi)).2.2.1]
  · rw [n4.mem j hj]
    exact ⟨has j hj _ _ _ _ _, rfl⟩
  · refine (if_pos rfl).trans (congrFun (congrFun ?_ v) j)
    rw [sound_eq (hw.sound s L).2.2 (poly_sliceAt' (z := z) (r := r) (D := L) (W 0) 0) hZ]
    refine Eq.trans (congrArg _ (funext fun l => sum_basis (hw.slots _) _ l))
      (hw.flat _ _ (h.part.trans h.sub) _ (fun v j hj => if_neg hj) fun v j hj => ?_)
    have hj' : j ∈ w.base.low (p.T r.1) L := hj
    rw [entriesAt, if_pos ((hw.low _ _ hT).1 hj), columnAt, through_node hj', sub_self]
    rfl

variable (proc L s) in
/-- From the count to the root, with files if a party of the committee is missing. -/
def finish (k : Held w → w.Adversary Y α) : Held w → w.Adversary Y α :=
  if p.committee s \ L = ∅ then close proc L k else go proc L L id (close proc L k)
theorem finish_runs (hH : Hosts z H φ) (hw : w.Ok N B ε η) (hf : AllFind w) (h : Crew w proc L M s σ₀.book) {m}
    (hn : Since proc σ₀ L M σ (each L (settled z L (runOf' w proc M s))) m)
    (h0 : σ.record (runOf' w proc M s) = none) (hp : ∀ j ∈ L, (m j).passed = false)
    (hm : Ready proc z L M s m (afterCount L (runOf' w proc M s)) fun _ => none) :
    ∃ σ' t, Ended proc z σ₀ L M s σ' t φ ∧ ∀ (k : Held w → w.Adversary Y α) o,
      Runs H (k (each L fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ' o →
      Runs H (finish proc L s k (each L (settled z L (runOf' w proc M s)))) σ o := by
  set r := runOf' w proc M s
  unfold finish
  by_cases hmiss : p.committee s \ L = ∅
  · have e : settled z L r = fun _ => (.echoed (echoedAt z r L fun _ => none), .echo, fun _ => none, fun _ => none) :=
      funext fun _ => if_pos hmiss
    rw [e] at hn ⊢
    simp only [if_pos hmiss]
    exact close_runs hH hw hf h hn h0 (by rwa [afterCount, if_pos hmiss] at hm)
  · have e : settled z L r = fun j =>
        (.counted (countedAt z r L), .file (fileAt z r L j), fun _ => none, fun _ => none) :=
      funext fun _ => if_neg hmiss
    rw [e] at hn ⊢
    rw [afterCount, if_neg hmiss] at hm
    have hM : L ⊆ w.membersOf r := h.part.trans h.team.members.ge
    obtain ⟨σ2, n2, x2, r2⟩ := go_runs (α := α) hH h hn h.part (f := id) (fun _ _ => rfl)
      (m' := fun j => { m j with last := some .echo, files := listedOf z r L L })
      (y := fun _ => (.echoed (echoedAt z r L (listedOf z r L L)), .echo, fun _ => none, fun _ => none))
      (fun j hj => echo_step hw (hm j hj).1 (hm j hj).2.1 hM ((hw.quorum s).1.trans h.many)
        (body_each (Subset.refl L) _ j))
      (fun j hj i _ b e => by rw [each_on e, ← (hm j hj).1.countedCtx, context, (hm j hj).2.1])
      (fun j hj => .inr (.inr ⟨(hm j hj).2.2.2, (hm j hj).2.2.2⟩))
    obtain ⟨σ3, t, n3, r3⟩ := close_runs (α := α) hH hw hf h n2 (still_none x2 h0 fun j hj => hp j (mem_toList.1 hj))
      fun j hj => by
        obtain ⟨⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩, -, -, a9⟩ := hm j hj
        exact ⟨⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩, rfl, rfl, a9⟩
    exact ⟨σ3, t, n3, fun k o e => by rw [if_neg hmiss]; exact r2 _ o (r3 k o e)⟩

variable (w proc L M s) in
/-- A whole session with no complaint. -/
def quiet (k : Held w → w.Adversary Y α) : w.Adversary Y α := start w proc L M s (go proc L L id (finish proc L s k))
theorem quiet_runs (hH : Hosts z H φ) (hw : w.Ok N B ε η) (hf : AllFind w) (h : Crew w proc L M s σ₀.book)
    (h0 : ∀ j ∈ L, σ₀.mem (proc j) = {}) (hr : σ₀.record (runOf' w proc M s) = none) :
    ∃ σ t, Ended proc z σ₀ L M s σ t φ ∧ ∀ (k : Held w → w.Adversary Y α) o,
      Runs H (k (each L fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ o →
      Runs H (quiet w proc L M s k) σ₀ o := by
  set r := runOf' w proc M s
  have hM : L ⊆ w.membersOf r := h.part.trans h.team.members.ge
  have pt := fun j hj => (h.proc' j (h.part hj)).2
  have hin := fun j (hj : j ∈ L) => h.team.in (h.part hj) (m := stated proc z M s (fun _ => L) j) rfl
  obtain ⟨σ1, n1, z1, r1⟩ := start_runs (α := α) hH hw h h0 hr
  have st := fun j hj => answer_step (z := z) hw (hin j hj) rfl (As := L)
    (D := L) (by rw [pt j hj]; rfl) rfl hM hM (a := fun _ => L)
    (x := deliver (each L (statements proc z M s fun _ => L)) L j) (body_each (Subset.refl L) _ j)
    (fun i => ⟨fun hi => ⟨hi, by simpa [hi] using h.many⟩, (·.1)⟩) h.many
  obtain ⟨σ2, n2, x2, r2⟩ := go_runs (α := α) hH h n1 h.part (f := id) (fun _ _ => rfl)
    (m' := fun j => { stated proc z M s (fun _ => L) j with
      tally := tallyOf L L fun _ => L, counted := countedOf z r L, last := some (afterCount L r) })
    (y := settled z L r) (fun j hj => (st j hj).2.trans (by
      simp only [settled, afterCount, pt j hj]
      split_ifs <;> rfl))
    (fun j hj i _ b e => by rw [each_on e]; exact congrArg Ctx.run (hin j hj).run.symm)
    (fun _ _ => .inr (.inr ⟨rfl, rfl⟩)) fun _ _ => afterCount_ne
  obtain ⟨σ3, t, n3, r3⟩ := finish_runs (α := α) hH hw hf h n2 (still_none x2 z1 fun _ _ => rfl) (fun _ _ => rfl)
    fun j hj => by
      obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (st j hj).1
      exact ⟨⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩, rfl, rfl, rfl⟩
  exact ⟨σ3, t, n3, fun k o e => r1 _ o (r2 _ o (r3 k o e))⟩

/-- The adversary turns the good that b said on its own post into a complaint of a. -/
def complain (a b : F) (h : Held w) : Held w := fun i => if i = a then (h b).map fun y => match y.2.1 with
  | .state x => (y.1, .state fun j => if j = b then (x j).map fun c => (false, c.2) else none, y.2.2) | _ => y
  else h i
variable (w proc L M s) in
/-- A whole session in which the corrupt member a complains of the honest dealer b. -/
def noisy (a b : F) (k : Held w → w.Adversary Y α) : w.Adversary Y α :=
  start w proc L M s (go proc L (insert a L) (complain a b) (go proc L L id (finish proc L s k)))
theorem noisy_runs (hH : Hosts z H φ) (hw : w.Ok N B ε η) (hf : AllFind w) (h : Crew w proc L M s σ₀.book)
    (h0 : ∀ j ∈ L, σ₀.mem (proc j) = {}) (hr : σ₀.record (runOf' w proc M s) = none) {a b : F} (ha : a ∈ M)
    (ha' : a ∉ L) (hb : b ∈ L) (h1 : 1 ≤ p.f s) :
    ∃ σ t, Ended proc z σ₀ L M s σ t φ ∧ (∃ y, (proc b, .run (runOf' w proc M s), .answer y) ∈ σ.log ∧ (y a).isSome) ∧
      ∀ (k : Held w → w.Adversary Y α) o,
        Runs H (k (each L fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ o →
        Runs H (noisy w proc L M s a b k) σ₀ o := by
  set r := runOf' w proc M s
  have hM : L ⊆ w.membersOf r := h.part.trans h.team.members.ge
  have ha2 : a ∈ w.membersOf r := h.team.members.ge ha
  have pt := fun j hj => (h.proc' j (h.part hj)).2
  have hin := fun j (hj : j ∈ L) (m : Member p w.τ) e => h.team.in (h.part hj) (j := j) (m := m) e
  obtain ⟨σ1, n1, z1, r1⟩ := start_runs (α := α) hH hw h h0 hr
  let m2 (j : F) : Member p w.τ :=
    { stated proc z M s (fun _ => L) j with tally := tallyWith L a b, last := some .answer }
  obtain ⟨σ2, n2, x2, r2⟩ := go_runs (α := α) hH h n1 (insert_subset ha h.part) (f := complain a b)
    (fun i hi => if_neg fun e : i = a => ha' (e ▸ hi)) (m' := m2)
    (y := fun j => (.run r, .answer (answers z r a b j), fun _ => none, fun _ => none))
    (fun j hj => by
      rw [complaint_step (hin j hj _ rfl) rfl (by rw [pt j hj]; rfl) hM ha2 ha' hb h1 fun i => ?_, pt j hj]
      simp only [deliver, complain, each, mem_insert, if_pos hb, statements]
      by_cases e : i = a
      · subst e
        simp only [true_or, if_true, if_neg ha', Option.map_some, Option.some.injEq, Body.state.injEq]
        funext j
        simp only [complaint, goodsOf]
        split_ifs with e <;> simp_all
      · by_cases e' : i ∈ L <;> simp [e, e'])
    (fun j hj i _ c e => by rw [each_on e]; exact congrArg Ctx.run (hin j hj _ rfl).run.symm)
    (fun _ _ => .inr (.inr ⟨rfl, rfl⟩))
  obtain ⟨σ3, n3, x3, r3⟩ := go_runs (α := α) hH h n2 h.part (f := id) (fun _ _ => rfl)
    (m' := fun j => { m2 j with
      tally := fun i => (((m2 j).tally i).1, ∅), counted := countedOf z r L, last := some (afterCount L r) })
    (y := settled z L r) (fun j hj => by
      rw [id, answered_step hw (hin j hj (m2 j) rfl) rfl (by rw [pt j hj]; rfl) rfl rfl hM h.many ha2 ha' hb
        (by rw [body_each (Subset.refl L), if_pos hb]), pt j hj])
    (fun j hj i _ c e => by rw [each_on e]; exact congrArg Ctx.run (hin j hj (m2 j) rfl).run.symm)
    (fun _ _ => .inr (.inr ⟨rfl, rfl⟩)) fun _ _ => afterCount_ne
  obtain ⟨σ4, t, n4, r4⟩ := finish_runs (α := α) (σ₀ := σ3) hH hw hf (n3.book.symm ▸ h)
    ⟨rfl, rfl, n3.mem, fun _ _ => rfl, fun _ _ e => e, fun _ _ => rfl, List.Subset.refl _, n3.log⟩
    (still_none x3 (still_none x2 z1 fun _ _ => rfl) fun _ _ => rfl) (fun _ _ => rfl) fun j hj => by
      obtain ⟨a0, a1, a2, a3⟩ := hin j hj (m2 j) rfl
      exact ⟨⟨⟨a0, a1, a2, a3⟩, by rw [pt j hj]; rfl, rfl, Subset.refl _, hM, h.many⟩, rfl, rfl, rfl⟩
  have s4 := n4.since
  refine ⟨σ4, t, ⟨⟨s4.book.trans n3.book, s4.fixed.trans n3.fixed, s4.mem, fun π e => (s4.rest π e).trans (n3.rest π e),
    fun r D e => s4.keep r D (n3.keep r D e), fun r e => (s4.only r e).trans (n3.only r e),
    List.Subset.trans n3.old s4.old, s4.log⟩, n4.att, n4.run, n4.record, n4.has, n4.tru⟩,
    ⟨_, s4.old (x3.log (x2.new b (mem_toList.2 hb))), ?_⟩, fun k o e => r1 _ o (r2 _ o (r3 _ o (r4 k o e)))⟩
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (mem_dom.1 ha2).2
  obtain ⟨o, ho, -⟩ := hchecked_honest (z := z) (i := b) (hw.zero _)
    (mem_erase.2 ⟨fun e : a = b => ha' (e ▸ hb), ha2⟩) (by rw [dealt, hκ]; rfl)
  simp [answers, ho]

theorem quiet_calls {mark : w.Call → Bool} (hm : ∀ π x, mark (.round π x) = false) {n : ℕ}
    {k : Held w → w.Adversary Y α} (hk : ∀ a, (k a).Calls mark n) : (quiet w proc L M s k).Calls mark n := by
  have c : ∀ a, (close proc L k a).Calls mark n :=
    go_calls hm (go_calls hm (go_calls hm (go_calls hm hk _ _) _ _) _ _) _ _
  refine go_calls hm (go_calls hm (go_calls hm (go_calls hm (fun a => ?_) _ _) _ _) _ _) _ _ _
  unfold finish
  split_ifs
  · exact c a
  · exact go_calls hm c _ _ a
end Seed.Witness.Session
