import LargeRobust.Witness.Phases

/-! # List, Number and Release by all honest signers, and single steps of disputes -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Plus)
open LargeTables (Profile Listing Long index)
variable {p : Profile} {W : Wires p}

variable (C S : Finset p.Party) (msg : Bytes) (c : Chal)
/-- The view with the coin t, the challenge c and the polynomial P. -/
def viewOf (t : p.Toss) (P : Option W.F[X]) : View W := ⟨listOf S msg, some t, some c, P⟩
/-- The memories after the stock, after List, after Number with the coin t, and after Release with P. -/
def stocks (j : p.Party) : Own W := if j ∈ C then .blank else .fresh
def joined : Own W := (Own.fresh.markAll (listOf S msg) (.listed 0)).send { list := listOf S msg }
def first (j : p.Party) : Own W := if j ∈ S \ C then joined S msg else stocks C j
def second (t : p.Toss) (j : p.Party) : Own W := if j ∈ S \ C then (joined S msg).send (viewOf S msg c t none) else stocks C j
def third (t : p.Toss) (P : W.F[X]) (j : p.Party) : Own W :=
  if j ∈ S \ C then ((joined S msg).send (viewOf S msg c t none)).send (viewOf S msg c t (some P)) else stocks C j
/-- The one record. -/
def only (x : Record W) : Name → Option (Record W) := update (fun _ => none) 0 (some x)
/-- List by all honest signers, with h last. -/
def listing (h : p.Party) : Steps W := ((S \ C).erase h).toList.map (fun j _ => .list j (listOf S msg)) ++ [fun _ => .list h (listOf S msg)]
/-- A look at the shift, and Number by all honest signers on the coin t, with h last. -/
def numbering (h : p.Party) (t : Book W → p.Toss) : Steps W :=
  (fun B => .plus (t B) (listOf S msg) 0) :: (((S \ C).erase h).toList.map (fun j B => .number j 0 (t B)) ++ [fun B => .number h 0 (t B)])
/-- The coin and the value that have shown, and the true polynomial for this value. -/
def coinOf (B : Book W) : p.Toss := ((B.records 0).map (·.toss)).getD default
def valueOf (B : Book W) : W.F := (((B.records 0).bind (·.numbered)).map (·.2)).getD 0
/-- The vaults hold the same secrets. -/
def Same (V V' : Vault W) : Prop := V'.fill = V.fill ∧ V'.base.nonces = V.base.nonces ∧ V'.base.kits = V.base.kits ∧ V'.base.coins = V.base.coins

variable {C S msg c} {H : Bytes → Out} {key : Key} {r : Option Rule} {C' G : Finset p.Party} {Q : ℕ} {B : Book W} {V : Vault W} {P : Book W → Vault W → Prop}
  {R : Name → Option (Record W)} {O L : Set (View W)} {o : p.Party → Own W} {l : Steps W} {h j : p.Party} {v : View W} {t : p.Toss}
theorem Same.value {V'} (s : Same V V') (a κ c) : V'.value key a κ c = V.value key a κ c := by simp only [Vault.value, s.1, s.2.1, s.2.2.1]
theorem Same.bit {V'} (s : Same V V') (κ D) : V'.Bit κ D ↔ V.Bit κ D := by simp only [Vault.Bit, s.2.2.1]
theorem mem_all {y : Item} : y ∈ LargeTables.Listing.all (listOf S msg) ↔ y = .coin 0 ∨ y = .attempt 0 ∨ y = .kit 0 := by
  simp [LargeTables.Listing.all, listOf, MoulinTables.Listing.items]
theorem At.all (h : At key B R O L o) {l : Listing p} {m} : B.All j l m ↔ ∀ y ∈ LargeTables.Listing.all l, (o j).mark y = some m := by simp only [Book.All, h.mark]
theorem fresh_free : ∀ y ∈ LargeTables.Listing.all (listOf S msg), (Own.fresh : Own W).mark y = some .free := fun y hy => if_pos (mem_all.1 hy)
theorem At.valid (h : At key B R O L o) (hS : #S = p.T) (e : (o j).took = 0) : B.Valid j (listOf S msg) := ⟨hS, rfl, by simp [listOf, h.took, e]⟩

theorem listed (a : At key B (fun _ => none) O L (stocks C)) (hS : #S = p.T) (hh : h ∈ S \ C)
    (next : ∀ B', At key B' (only { list := listOf S msg, toss := V.base.coins 0 }) O L (first C S msg) → Leads H key r C C' Q l B' V P) :
    Leads H key r C C' Q (listing C S msg h ++ l) B V P := by
  have may {B' R o j} (a : At key B' R O L o) (e : o j = stocks C j) (hj : j ∈ S \ C) :
      j ∈ (listOf S msg).signers ∧ B'.Valid j (listOf S msg) ∧ B'.All j (listOf S msg) .free := by
    rw [stocks, if_neg (mem_sdiff.1 hj).2] at e
    exact ⟨(mem_sdiff.1 hj).1, a.valid hS (e ▸ rfl), a.all.2 (e ▸ fresh_free)⟩
  have ch {B' R o j} (a : At key B' R O L o) (e : o j = stocks C j) (hj : j ∈ S \ C) :
      Changes B' ((B'.markAll j (listOf S msg) (.listed 0)).send j { list := listOf S msg }) j (joined S msg) := by
    rw [stocks, if_neg (mem_sdiff.1 hj).2] at e
    exact ⟨rfl, by simp [joined, ← e, ← a.own, own, Own.send, Own.markAll, Book.send, Book.markAll, Book.setMarks],
      fun i hi => by simp [own, Book.send, Book.markAll, Book.setMarks, hi]⟩
  rw [listing, List.append_assoc]
  refine Leads.loop a _ (fun _ => joined S msg) _ (fun j hj B' o' a' e out _ => ?_) fun B' a' => ?_
  · obtain ⟨ne, hj⟩ := mem_erase.1 hj
    have := ((a'.changed (ch a' e hj)).called h).trans (congrArg Own.called ((update_of_ne ne.symm ..).trans (out h (notMem_erase _ _))))
    have no : ¬ ((B'.markAll j (listOf S msg) (.listed (listOf S msg).coin)).send j { list := listOf S msg }).Agreed C { list := listOf S msg } := fun g => by
      have z := this ▸ g h hh; simp [stocks, (mem_sdiff.1 hh).2, Own.fresh, Own.blank] at z
    simp only [actBy, Book.act]
    rw [if_pos (may a' e hj), if_neg no]
    exact ⟨_, _, gives_pure _, ch a' e hj⟩
  · have e : (fun j => if j ∈ (S \ C).erase h then joined S msg else stocks C j) h = (stocks C h : Own W) := if_neg (notMem_erase _ _)
    have a₁ := (a'.changed (ch a' e hh)).congr (o' := first C S msg) fun j => by
      by_cases z : j = h
      · subst z; simp [first, hh]
      · simp [first, z]
    have yes : ((B'.markAll h (listOf S msg) (.listed (listOf S msg).coin)).send h { list := listOf S msg }).Agreed C { list := listOf S msg } := fun j hj =>
      a₁.called j ▸ (by rw [first, if_pos (show j ∈ S \ C from hj)]; exact .inl rfl)
    refine .gives a'.key (a := some { toss := some (V.base.coins 0) }) (by
      simp only [actBy, Book.act]
      rw [if_pos (may a' e hh), if_pos yes]
      exact (gives_vault (x := .complete (listOf S msg)) (a := V.base.coins 0) (PMF.pure_map ..)).map _) (next _ ?_)
    exact ⟨a₁.key, congrArg (update · 0 _) a₁.records, a₁.opened, a₁.released, a₁.own⟩
theorem numbered {κ} {tf : Book W → p.Toss} (a : At key B (only { list := listOf S msg, toss := κ }) O L (first C S msg)) (e : Easy H key msg c Q) (hh : h ∈ S \ C)
    (ht : ∀ B', B'.records = only { list := listOf S msg, toss := κ } → tf B' = t)
    (next : ∀ B' V', Same V V' → At key B' (only ⟨listOf S msg, κ, some (viewOf S msg c t none, V.value key 0 0 c), t = κ ∧ viewOf S msg c t none ∉ O, none⟩) O L
      (second C S msg c t) → Leads H key r C C' Q l B' V' P) : Leads H key r C C' Q (numbering C S msg h tf ++ l) B V P := by
  rw [numbering, List.cons_append, List.append_assoc]
  refine .cons ?_
  rw [step_act a.key, ht B a.records]
  obtain ⟨y, hy⟩ := (MoulinTables.lookUp V.base.shifts (t, listOf S msg, 0)).support_nonempty
  have sh : y.2 (t, listOf S msg, 0) = some y.1 := by
    unfold MoulinTables.lookUp at hy
    cases e : V.base.shifts (t, listOf S msg, 0) with
    | none => rw [e] at hy; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; simp
    | some y => rw [e] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact e
  refine reaches_vault (r := (y.1, { V with base := { V.base with shifts := y.2 } }))
    ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, rfl⟩) ?_
  generalize hV : ({ V with base := { V.base with shifts := y.2 } } : Vault W) = V'
  have same : Same V V' := hV ▸ ⟨rfl, rfl, rfl, rfl⟩
  have pk := gives_pick (V := V') (l := listOf S msg) e.steady (t := t) (y := y.1) (hV ▸ sh)
  have held {B' o j} (a : At key B' (only { list := listOf S msg, toss := κ }) O L o) (e : o j = joined S msg) :
      B'.lists j 0 = some { list := listOf S msg } ∧ B'.Holds j { list := listOf S msg } := by
    have : B'.lists j 0 = some { list := listOf S msg } := by simp [a.lists, e, joined, Own.send, listOf]
    exact ⟨this, this, a.all.2 fun y hy => by simp [e, joined, Own.send, Own.markAll, hy, show (listOf S msg).coin = 0 from rfl]⟩
  refine Leads.loop a _ (fun _ => (joined S msg).send (viewOf S msg c t none)) _ (fun j hj B' o' a' e out _ => ?_) fun B' a' => ?_
  · obtain ⟨ne, hj⟩ := mem_erase.1 hj
    have e := e.trans (if_pos hj)
    have ch := changes_send (v := viewOf S msg c t none) (a'.own j)
    have := ((a'.changed ch).called h).trans (congrArg Own.called ((update_of_ne ne.symm ..).trans (out h (notMem_erase _ _))))
    refine ⟨some {}, _, ?_, e ▸ ch⟩
    simp only [actBy, Book.act, ht B' a'.records, (held a' e).1, Option.elim_some]
    rw [if_pos ⟨trivial, (held a' e).2⟩]
    refine pk.bind ?_
    have rc : (B'.send j (viewOf S msg c t none)).records 0 = some { list := listOf S msg, toss := κ } := by simp [Book.send, a'.records, only]
    change Gives H key (((B'.send j (viewOf S msg c t none)).records 0).elim _ _) _ _
    rw [rc, Option.elim_some, Option.elim_some]
    have no : ¬ (B'.send j (viewOf S msg c t none)).Agreed C (viewOf S msg c t none) := fun g => by
      have z := this ▸ g h hh; rw [first, if_pos hh] at z; simp [joined, Own.send, Own.markAll, Own.fresh, Own.blank, viewOf] at z
    erw [if_neg no]; exact gives_pure _
  · have e : (fun j => if j ∈ (S \ C).erase h then (joined S msg).send (viewOf S msg c t none) else first C S msg j) h = (joined S msg : Own W) :=
      (if_neg (notMem_erase _ _)).trans (if_pos hh)
    have a₁ := (a'.changed (changes_send (v := viewOf S msg c t none) ((a'.own h).trans e))).congr (o' := second C S msg c t) fun j => by
      by_cases z : j = h
      · subst z; rw [update_self, second, if_pos hh]
      · simp only [update_of_ne z, mem_erase, ne_eq, z, not_false_eq_true, true_and, second, first]; split_ifs <;> rfl
    have yes : (B'.send h (viewOf S msg c t none)).Agreed C (viewOf S msg c t none) := fun j hj => a₁.called j ▸ (by rw [second, if_pos (show j ∈ S \ C from hj)]; exact .inl rfl)
    refine .gives a'.key (a := some { value := some (V'.value key 0 0 c) }) (by
      simp only [actBy, Book.act, ht B' a'.records, (held a' e).1, Option.elim_some]
      rw [if_pos ⟨trivial, (held a' e).2⟩]
      refine pk.bind ?_
      change Gives H key (((B'.send h (viewOf S msg c t none)).records 0).elim _ _) _ _
      rw [a₁.records, only, update_self, Option.elim_some, Option.elim_some]
      erw [if_pos yes]; exact (gives_vault rfl).map _) (next _ _ same ?_)
    exact ⟨a₁.key, by simp [Book.note, Book.send, a'.records, a'.opened, only, listOf, same.value, viewOf], a₁.opened, a₁.released, a₁.own⟩

/-! ## Single steps -/
theorem gives_meets {P : W.F[X]} (deg : P.natDegree ≤ p.f) :
    Gives H key (Book.meets C' j v c P) V (P.eval (W.pts.x j) = W.pts.fill W.slot C' (V.value key v.attempt v.kit c) 0 j) := by
  rw [Book.meets, if_pos deg]; exact gives_vault rfl
theorem gives_release {P : W.F[X]} (held : B.lists j 0 = some (viewOf S msg c t none)) (marks : B.All j (listOf S msg) (.listed 0) ∨ Off r .burnt)
    (shown : viewOf S msg c t none ∈ B.opened ∨ ∃ x ∈ B.records 0, ∃ y ∈ x.numbered, y.1 = viewOf S msg c t none ∧ some t = some x.toss) (deg : P.natDegree ≤ p.f)
    (on' : P.eval (W.pts.x j) = W.pts.fill W.slot C' (V.value key 0 0 c) 0 j) :
    Gives H key (actBy r C C' Q B key.pub (.release j 0 P)) V (some {}, B.send j (viewOf S msg c t (some P))) := by
  simp only [actBy, held, Option.elim_some, viewOf]
  rw [if_pos ⟨trivial, marks.imp_left fun m => ⟨held, m⟩, shown⟩]
  exact (gives_meets deg).map' (if_pos on')
theorem gives_burn (k : v.toss ≠ none ∧ B.Holds j v ∨ v.poly = none ∧ B.Witness j v ∧ (B.All j v.list .free ∨ Off r .once ∧ ∃ u, B.All j v.list (.burnt u))) :
    Gives H key (actBy r C C' Q B key.pub (.burn j v G)) V (some {}, (B.burning j v).2) := by
  simp only [actBy]; rw [if_pos k]; rfl
theorem gives_burn' {P : W.F[X]} (k : B.Holds j (viewOf S msg c t none) ∨ B.Witness j (viewOf S msg c t (some P)) ∧ B.All j (listOf S msg) .free)
    (votes : Off r .members ∨ G ⊆ S ∧ B.Counts C G (p.f + 1) (.burn (viewOf S msg c t (some P)))) (deg : P.natDegree ≤ p.f)
    (on' : P.eval (W.pts.x j) = W.pts.fill W.slot C' (V.value key 0 0 c) 0 j ∨ Off r .point) :
    Gives H key (actBy r C C' Q B key.pub (.burn j (viewOf S msg c t (some P)) G)) V (some {}, (B.burning j (viewOf S msg c t (some P))).2) := by
  simp only [actBy]
  refine iteInduction (motive := (Gives H key · V _)) (fun _ => rfl) fun _ => ?_
  exact iteInduction (motive := (Gives H key · V _)) (fun _ => (gives_meets deg).map' (if_pos on')) fun n => (n ⟨k, votes⟩).elim
theorem gives_open (hp : v.poly = none) (m : B.All j v.list (.burnt v)) (votes : B.Counts C G (p.N - p.f) (.burn v) ∨ Off r .quorum ∧ B.Counts C G (p.f + 1) (.burn v)) :
    Gives H key (actBy r C C' Q B key.pub (.dispute j v G)) V
      (some { toss := some (V.base.coins v.list.coin), value := v.chal.map (V.value key v.attempt v.kit) }, { B with opened := insert v B.opened }) := by
  have g : Gives H key (do
      let κ : p.Toss ← vault (.toss v.list.coin)
      let y : Option W.F ← v.chal.elim (pure none) fun c => some <$> vault (.number v.attempt v.kit c false)
      pure (some ({ toss := some κ, value := y } : Shown W), { B with opened := insert v B.opened })) V
      (some { toss := some (V.base.coins v.list.coin), value := v.chal.map (V.value key v.attempt v.kit) }, { B with opened := insert v B.opened }) := by
    refine (gives_vault rfl).bind (Gives.bind (a := v.chal.map (V.value key v.attempt v.kit)) ?_ (gives_pure _))
    cases v.chal; exacts [gives_pure _, (gives_vault rfl).map _]
  simp only [actBy]
  split_ifs with z
  · exact g
  · simp only [Book.act]; rw [if_pos ⟨m, votes.resolve_right fun y => z ⟨y.1, hp, m, y.2⟩⟩, if_pos hp]; exact g
theorem gives_tell (hp : v.poly ≠ none) (m : B.All j v.list (.burnt v)) (votes : B.Counts C G (p.N - p.f) (.burn v)) :
    Gives H key (actBy r C C' Q B key.pub (.dispute j v G)) V (some { bit := V.Bit v.kit v.number }, { B with told := update B.told j (insert v (B.told j)) }) := by
  simp only [actBy, Book.act]
  rw [if_neg fun z => hp z.2.1, if_pos ⟨m, votes⟩, if_neg hp]; exact (gives_vault rfl).map _
theorem changes_tell {x : Own W} (h : own B j = x) : Changes B { B with told := update B.told j (insert v (B.told j)) } j (x.tell v) :=
  ⟨rfl, by simp [← h, own, Own.tell], fun i hi => by simp [own, hi]⟩
theorem gives_pass {R : W.E[X]} (told : v ∈ B.told j) (m : B.All j v.list (.burnt v)) (new : ∀ R', .pass v R' ∉ B.votes j) (deg : R.natDegree ≤ p.f)
    (val : R.eval W.slotE = 1 ∨ Off r .value)
    (on' : R.eval (W.ptsE.x j) = W.ptsE.fill W.slotE C' (if V.Bit v.kit v.number then 1 else 0) 0 j ∨ Off r .bit) :
    Gives H key (actBy r C C' Q B key.pub (.pass j v R)) V (some {}, B.vote j (.pass v R)) := by
  simp only [actBy]
  rw [if_pos ⟨told, m, new, deg, val⟩]
  exact (gives_vault (x := .onB j v.attempt v.kit v.number C' R) rfl).map' (if_pos on')
theorem gives_finish {R : W.E[X]} (voted : .pass v R ∈ B.votes j) (m : B.All j v.list (.burnt v)) (votes : B.Counts C G (p.N - p.f) (.pass v R)) :
    ∃ z, Gives H key (actBy r C C' Q B key.pub (.finish j v R G)) V (some { response := some z }, { B with released := insert v B.released }) := by
  simp only [actBy, Book.act]; rw [if_pos ⟨voted, m, votes⟩]; exact ⟨_, (gives_vault rfl).map _⟩
theorem gives_help (w : B.Witness j v) (hp : v.poly ≠ none) (votes : Off r .helpers ∨ G ⊆ v.list.signers ∧ B.Counts C G (p.f + 1) (.unlock v))
    (m : B.mark j (.attempt v.attempt) = some .free) : ∃ z B', Gives H key (actBy r C C' Q B key.pub (.help j v G)) V (some { response := some z }, B') ∧
      v ∈ B'.released ∧ B'.records = B.records := by
  simp only [actBy]; rw [if_pos ⟨w, hp, votes, .inl m⟩]; exact ⟨_, _, (gives_vault rfl).map _, .inl rfl, rfl⟩

end LargeRobust.Witness
