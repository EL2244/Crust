import Seed.Witness.EpochPlay
import Seed.Witness.EpochKeys
import Seed.Proof.Timelock
/-! # An epoch through step 9, a start beside a corrupt party, and a reader once the row opens

The session runs to its root, the phase starts on the tails that its processes keep, and the batch runs through step 9
to a final root of keys. In the control, the test on the named row is lifted once the challenge is held: T parties vote
on the row, and the adversary takes s from the offset in the root and the tail, and reads the message. -/
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Seed.Witness.Epoch
open Classical Finset Common Seed.Phase Seed.Keys Seed.Witness.Session Seed.Epoch.Frame
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
variable {C Lb : Type} [Fintype C] [Fintype Lb] (m : Timelock.Kem C) (l : Lb)

/-- The session runs, the phase starts, the batch runs to a final root of keys, and c gets the root. -/
def toRoot (c : Option Leaf → (frame m).Adversary Key Lb) : (frame m).Adversary Key Lb :=
  first m (.ask (.start (run4 m) ()) fun _ => viaKeys (Game.wholeKeys (w := (frame m).game (∅, 0, ∅)) (0, ∅) 1) c)
/-- The true tail at 0 of the view's row. -/
def tailOf (z : (frame m).seed.Draws Key) : Unit × Fin 205 → Zp := (frame m).tails fun v =>
  (through ((frame m).seed.base.low 3 (pts 4)) (fun i => Seed.Session.Frame.truePairs z (run4 m) i 0 v) 0).1.2

theorem nil_erase {i : DecidableEq Unit} {j : Fintype Unit} : (@Finset.erase Unit i (@univ _ j) ()).toList = [] := by
  simp [toList_eq_nil, eq_empty_iff_forall_notMem]
/-- The values that give the matrix seed. -/
def dealtDigits (e : (core m).Draws) (x : Fin 44) : Zp := ∑ i ∈ pts 4, e.values (batch m) i () (inValues ((), .inr x))
theorem phase_whole {T : Zp → Unit × Fin 205 → Zp} {H} (lo : Low 1 T) (hh : pts 4 ⊆ H) (e : (core m).Draws) : ∃ τ a y
    o, τ.secret = some (some a) ∧
    ((valsOf a ()).1 = dealt m e ∧ (valsOf a ()).2 = dealtDigits m e) ∧
    ((y, fun q => a (q.1, .inr q.2), o), true) ∈ τ.fixed ∧
    (∀ x ∈ secret (dealt m e), (∀ i c, o (slots.out ((), .inl (i, c))) = (m.keyOf (rho (valsOf a ()).2) x).1.2 i c) ∧
      ∀ g, o (slots.out ((), .inr g)) = pack (x 0) g - T 0 ((), g)) ∧
    Runs (Game.host (w := (frame m).game (∅, T, H)) true e) (Game.wholeKeys (w := (frame m).game (∅, T, H)) (0, ∅) 1)
      ((frame m).game (∅, T, H)).init (some (y, fun q => a (q.1, .inr q.2), o), τ) := by
  have act : ((frame m).game (∅, T, H)).act (0, ∅) = pts 4 := sdiff_empty
  have hl := live m (∅, T, H) lo
  obtain ⟨τ, go, fx, ha⟩ := Game.wholeKeys_runs (w := (frame m).game (∅, T, H)) (z := e) (n := (0, ∅)) (j := 1)
    (σ := ((frame m).game (∅, T, H)).init) hl
    ⟨⟨rfl, rfl⟩, Nat.zero_le _, by simp, fun j hj => ⟨⟨(mem_sdiff.1 hj).1, notMem_empty _, notMem_empty _,
      notMem_empty _⟩, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl (by rw [act, card_pts (by norm_num)]; exact Nat.le_succ 3)
    (by rw [act]; exact hh) (by rw [act]; exact one_mem) (by simp) (by simp) fun _ _ => ⟨Subset.refl _, rfl⟩
  have ev : (valsOf (Game.valuesN (w := (frame m).game (∅, T, H)) e (0, ∅) 0) ()).1 = dealt m e := funext fun v => by
    refine (Game.valuesN_zero (w := (frame m).game (∅, T, H)) (z := e) (n := (0, ∅)) ((), .inl v)).trans ?_
    rw [act]
    exact sum_congr rfl fun i _ => (congrArg (· * _) (pow_zero i)).trans (one_mul _)
  have ed : (valsOf (Game.valuesN (w := (frame m).game (∅, T, H)) e (0, ∅) 0) ()).2 = dealtDigits m e :=
    funext fun v => by
      refine (Game.valuesN_zero (w := (frame m).game (∅, T, H)) (z := e) (n := (0, ∅)) ((), .inr v)).trans ?_
      rw [act]
      exact sum_congr rfl fun i _ => (congrArg (· * _) (pow_zero i)).trans (one_mul _)
  refine ⟨τ, _, _, _, ha, ⟨ev, ed⟩, fx, fun x hx => ?_, go⟩
  have ls : ∀ y : Slot ((frame m).game (∅, T, H)).τ → Zp, listOf (colAt y) = y := fun y =>
    listOf_eq Phase.slots (low_colAt y) (J := pts 4) (by rw [card_pts (by norm_num)]; exact (by norm_num : 1 < 4))
        fun _ _ => rfl
  have sq : Game.squaresN (w := (frame m).game (∅, T, H)) e (0, ∅) =
      ((frame m).game (∅, T, H)).squaresOf (Game.valuesN (w := (frame m).game (∅, T, H)) e (0, ∅) 0) := funext fun s
          => by
    rw [Game.squaresN, trim, ls, Game.masked_zero]
    split_ifs with c
    · rfl
    · rw [Game.squaresOf, show ((frame m).game (∅, T, H)).base.square s = none from Option.not_isSome_iff_eq_none.1 c]
      rfl
  rw [ls, sq]
  obtain ⟨g1, g2⟩ := Keyish.gives (w := (frame m).game (∅, T, H)) (core_maps m)
    (Game.valuesN (w := (frame m).game (∅, T, H)) e (0, ∅) 0) (T 0) ()
  have := (core_holds m _ _ _ () (g1.2 (by rw [ev, hx]; rfl))).trans (g2 x (ev ▸ hx))
  exact ⟨fun i c => congrFun (congrFun (congrArg Prod.fst this) i) c, congrFun (congrArg Prod.snd this)⟩

theorem toRoot_runs (s : Bool) (d : (frame m).Draws Key Lb) : ∃ (σ : (frame m).State Lb) (a : _) (y o : Sl),
    values σ = some (valsOf a ()) ∧ ((valsOf a ()).1 = dealt m d.2.1 ∧ (valsOf a ()).2 = dealtDigits m d.2.1) ∧
    σ.held = none ∧ σ.seed.book.seedTests = ∅ ∧
    ((y, fun q => a (q.1, .inr q.2), o), true) ∈ σ.keys.fixed ∧
    (∀ x ∈ secret (dealt m d.2.1), (∀ i c, o (slots.out ((), .inl (i, c))) = (m.keyOf (rho (valsOf a ()).2) x).1.2 i
        c) ∧
      ∀ g, o (slots.out ((), .inr g)) = pack (x 0) g - tailOf m d.1 ((), g)) ∧
    ∀ {H}, Like s d H → ∀ c r, Runs H (c (some (y, fun q => a (q.1, .inr q.2), o))) σ r → Runs H (toRoot m c) {} r := by
  obtain ⟨ys, hb, hr, hf, hh, t0, run⟩ := first_runs (Lb := Lb) m s d
  set t := Seed.Session.Frame.after Seed.Session.Frame.Safe d.1 ys
  have et := left_tails (w := frame m) (small_ok 1 _ _) hf (r := run4 m)
    (by rw [hb]; exact (congrArg card (exposed_none m)).trans_le (by simp))
  have lo : Low 1 (left d.1 t (run4 m)).2.1 := by rw [et]; exact low_trueTails t _ rfl
  have e0 : (left d.1 t (run4 m)).2.1 0 = tailOf m d.1 := by rw [et]; exact t0
  have e1 : (left d.1 t (run4 m)).1 = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    simp only [left, mem_sdiff] at hj
    exact hj.2 ((team id (fun _ => True) (n := 4) (by norm_num) le_rfl).members.ge hj.1)
  have st : ∃ t', t'.book.seedTests = ∅ ∧ start d.1 (run4 m) ({ seed := t } : (frame m).State Lb) () = (true, ⟨t',
      some (run4 m, (), left d.1 t (run4 m)), ((frame m).game (left d.1 t (run4 m))).init, none⟩) := by
    refine ⟨_, ?_, if_pos ⟨rfl, rfl, rfl, hr, ?_, fun j _ c => ?_, fun π c => ?_⟩⟩
    · rw [nil_erase]
      change (Seed.Session.Frame.Book.step _ t.book _).seedTests = _
      rw [hb, Seed.Session.Frame.Book.step]
      split_ifs <;> simp [Seed.Session.Frame.Book.move]
    · change _ ∈ (Seed.Session.Frame.Book.step _ t.book _).tailTests
      rw [hb]
      exact test_taken m
    · change _ ∈ t.book.corrupt at c
      rw [hb] at c
      exact absurd c (Finset.notMem_empty _)
    · change _ ∈ t.book.cleared at c
      rw [hb] at c
      exact absurd c (Finset.notMem_empty _)
  obtain ⟨t', ts, st⟩ := st
  have hh' : pts 4 ⊆ (left d.1 t (run4 m)).2.2 := hh
  generalize left d.1 t (run4 m) = θ at lo e0 e1 st hh'
  obtain ⟨X, T, Hs⟩ := θ
  obtain rfl : X = ∅ := e1
  obtain ⟨τ, a, y, o, ha, ev, fx, gv, go⟩ := phase_whole m (T := T) (H := Hs) lo hh' d.2.1
  refine ⟨⟨t', some (run4 m, (), ∅, T, Hs), τ, none⟩, a, y, o, by simp [values, ha], ev, rfl, ts, fx, e0 ▸ gv,
    fun hH c r h => run hH _ _ (Runs.ask ?_)⟩
  rw [hH _ _ rfl]
  simp only [Seed.Epoch.Frame.host, st]
  rw [show Game.wholeKeys (w := (frame m).game (∅, 0, ∅)) (0, ∅) 1 = _ from
    Game.whole_eq (w := (frame m).game (∅, T, Hs)) ∅ 0 ∅]
  exact (viaKeys_runs' (w := frame m) (d := d) (s := s) (r := run4 m) (u := ()) (θ := (∅, T, Hs)) hH
    (Game.only_whole (w := (frame m).game (∅, T, Hs)) (fun _ _ => ⟨nofun, fun _ => nofun⟩) fun _ =>
      ⟨nofun, fun _ => nofun⟩) go).2 (by rw [ha]; nofun) _ _ _ rfl rfl rfl h
/-- The session gives a record, all parties keep their tails, the batch runs through step 9, and a root of keys becomes
final beside no corrupt party, on every draw. -/
theorem root_final (s : Bool) : chance (Seed.Epoch.Frame.host true s) {} (toRoot (Lb := Lb) m fun t => .ret t.isSome)
    (fun b _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.keys.fixed) = 1 := by
  refine (chance_of_runs fun d => ?_).trans share_true
  obtain ⟨σ, a, y, o, -, -, -, -, fx, -, run⟩ := toRoot_runs (Lb := Lb) m s d
  exact ⟨(true, σ), run (fun _ _ _ => rfl) _ _ (Runs.ret _ _ _), iff_true_intro ⟨rfl, _, fx⟩⟩

/-! ## A start beside a corrupt party -/
/-- After the session, party 1 is corrupted, the phase starts, and the adversary takes party 1 over in it. -/
def beside : (frame m).Adversary Key Lb := first m (.ask (.seed (.corrupt (setup.party () 1))) fun _ =>
  .ask (.start (run4 m) ()) fun b => .ask (.keys (.corrupt 1)) fun o => .ret (b && o.isSome))
theorem exposed_one {X : Finset (pts 4 × Fin 1)} (h : ∀ π, π ∈ X ↔ π.1.val = 1) :
    (frame m).seed.exposedIn X (run4 m) = {1} := by
  have ht := team (U := Unit) (V := Unit) id (fun _ => True) (n := 4) (by norm_num) le_rfl
  ext j
  rw [mem_singleton]
  refine Iff.trans (@mem_filter _ _ (_) _ _) ?_
  constructor
  · rintro ⟨hj, x, hx, e⟩
    have hj : j ∈ pts 4 := hj
    simp only [joinsOf, if_pos hj] at hx
    by_contra c
    exact e ⟨procOf j, fun a => c ((ht.proc j hj).2.symm.trans ((h _).1 a)), rfl, (ht.proc j hj).2,
      (Option.some.inj hx).symm⟩
  · rintro rfl
    refine ⟨one_mem, (four id fun _ => True).keys (procOf 1), by simp only [joinsOf, if_pos one_mem]; rfl, ?_⟩
    rintro ⟨π, a, -, b, -⟩
    exact a ((h π).2 b)
open Seed.Session.Frame in
/-- A corrupt party whose process has not erased is exposed for tails: the phase starts, and exposes it. -/
theorem starts_beside (s : Bool) : chance (Seed.Epoch.Frame.host true s) {} (beside (Lb := Lb) m)
    (fun b _ σ => b = true ∧ σ.keys.exposed = {1}) = 1 := by
  refine (chance_of_runs fun d => ?_).trans share_true
  obtain ⟨ys, hb, hr, -, -, -, run⟩ := first_runs (Lb := Lb) m s d
  generalize after Safe d.1 ys = t at hb hr run
  let b : (frame m).seed.Book := Book.move {} (.corrupt (setup.party () 1))
  have x1 : (frame m).seed.exposedIn b.exposedTail (run4 m) = {1} := exposed_one m fun π => by
    simp [b, Book.move]; rfl
  have x2 : (frame m).seed.exposedIn b.exposed (run4 m) = {1} := exposed_one m fun π => by simp [b, Book.move]; rfl
  have bt : b.step Safe (.testTail (run4 m) ()) = { b with tailTests := {(run4 m, ())} } := by
    have e : b.move (.testTail (run4 m) ()) = { b with tailTests := {(run4 m, ())} } := by simp [b, Book.move]
    rw [Book.step, e, if_pos]
    refine ⟨fun y hy => absurd hy (notMem_empty _), fun y hy => ?_⟩
    obtain rfl := mem_singleton.1 hy
    refine ⟨(congrArg card x1).le, lt_of_le_of_lt (card_le_card (t := {1}) fun j hj => ?_) (by simp [sized])⟩
    rcases (mem_filter.1 hj).2 with a | a | a
    · exact mem_singleton.2 (by simpa [b, Book.move] using a : setup.party () j = setup.party () 1)
    · exact x2 ▸ a
    · exact absurd a (notMem_empty _)
  let t₁ : (frame m).seed.State := { t with book := b }
  have s1 : onSeed d.1 ({ seed := t } : (frame m).State Lb) s (.corrupt (setup.party () 1)) = (some (), { seed := t₁
      }) := by
    rw [onSeed, if_neg (not_barred nofun nofun)]
    simp only [step, hb]
    rw [Session.step_free (x := .corrupt _) rfl rfl]
  have s2 : start d.1 (run4 m) ({ seed := t₁ } : (frame m).State Lb) () = (true, ⟨{ t with book := { b with
      tailTests := {(run4 m, ())} } }, some (run4 m, (), left d.1 t₁ (run4 m)), ((frame m).game (left d.1 t₁ (run4
          m))).init,
        none⟩) := by
    rw [start, if_pos ⟨rfl, rfl, rfl, hr, by simp only [step, t₁, bt]; exact mem_singleton_self _, fun j _ c => by
      rw [x1]; exact mem_singleton.2 (by simpa [t₁, b, Book.move] using c : setup.party () j = setup.party () 1),
        fun π c => absurd c (notMem_empty _)⟩,
      nil_erase]
    simp only [List.foldr, step, t₁, bt]
  have e1 : 1 ∉ (left d.1 t₁ (run4 m)).1 := fun hj => by
    simp only [left, mem_sdiff] at hj
    exact hj.2 ((team id (fun _ => True) (n := 4) (by norm_num) le_rfl).members.ge one_mem)
  generalize left d.1 t₁ (run4 m) = θ at s2 e1
  refine ⟨(true, ⟨{ t with book := { b with tailTests := {(run4 m, ())} } }, some (run4 m, (), θ),
    Game.step (w := (frame m).game θ) d.2.1 ((frame m).game θ).init true (.corrupt 1), none⟩),
    run (fun _ _ _ => rfl) _ _ (Runs.ask ?_), iff_true_intro ⟨rfl, ?_⟩⟩
  · simp only [Seed.Epoch.Frame.host, s1]
    refine Runs.ask ?_
    simp only [Seed.Epoch.Frame.host, s2]
    refine Runs.ask ?_
    simp only [Seed.Epoch.Frame.host]
    rw [if_pos (by exact ⟨mem_insert_self _ _, .inr (x1 ▸ mem_singleton_self _), nofun⟩)]
    exact Runs.ret _ _ _
  · simp only [Game.step]
    rw [if_neg (by simpa using e1), if_pos ⟨one_mem, Nat.one_pos⟩]
    rfl

/-! ## The message is read once the row opens -/
/-- The game in which the test on the named row is lifted once the challenge is held. -/
def opened (s : Bool) (d : (frame m).Draws Key Lb) (x : (frame m).Call Lb) (σ : (frame m).State Lb) :=
  Seed.Epoch.Frame.host true s d x (if σ.held = none then σ else
    { σ with seed := { σ.seed with book := { σ.seed.book with tailTests := ∅ } } })
/-- The parties of the list vote on the row, and the adversary hashes the keys that the votes show into their pads. -/
def votes (κ : Key) : List Zp → (Zp → setup.Pair ()) → ((Zp → setup.Pair ()) → (frame m).Adversary Key Lb) →
    (frame m).Adversary Key Lb
  | [], y, c => c y
  | j :: L, y, c => .ask (.seed (.vote (run4 m) () j 0 ((frame m).seed.filed (run4 m) j j).1)) fun a =>
      .ask (.seed (.hashPad (run4 m) () j 0 (a.join.getD κ))) fun b => votes κ L (Function.update y j (b.getD 0)) c
/-- After a final root (y, ω, o) and the challenge b on the messages 0 and 1, T parties vote. The adversary takes s from
the offset and the tail, decapsulates and unmasks. -/
def reader (κ : Key) : (frame m).Adversary Key Lb := toRoot m fun t => .ask (.seal (.challenge l 0 1)) fun b =>
  match t, b with
  | some (_, ω, o), some b => votes m κ ((frame m).seed.base.low 3 (pts 4)).toList 0 fun y =>
      let τ := (through ((frame m).seed.base.low 3 (pts 4)) y 0).1.2
      let s := unpack fun g => o (slots.out ((), .inr g)) + Setup.tail205 setup τ g
      .ask (.seal (.reject (pack s))) fun z =>
        let c := m.decaps ((rho fun i => ω ((), i), fun i c => o (slots.out ((), .inl (i, c)))), s) z b.1
        .ask (.seal (.mask (c, b.2.1))) fun v => .ret (b.2.2 - v = 1)
  | _, _ => .ret false
open Seed.Session.Frame in
theorem votes_runs (s : Bool) (d : (frame m).Draws Key Lb) (κ : Key) (L : List Zp) (y) (σ : (frame m).State Lb)
    (h1 : σ.held ≠ none) (h2 : σ.seed.book.seedTests = ∅) : ∃ σ' : (frame m).State Lb, ∀ c r,
      Runs (opened m s d) (c fun j => if j ∈ L then truePairs d.1 (run4 m) j 0 () else y j) σ' r →
        Runs (opened m s d) (votes m κ L y c) σ r := by
  induction L generalizing y σ with
  | nil => exact ⟨σ, fun _ _ h => by simpa [votes] using h⟩
  | cons j L ih =>
    have on : ∀ (σ : (frame m).State Lb) x, σ.held ≠ none → (σ.seed.book.move x).seedTests = ∅ → (∀ r v, x ≠ .testTail
        r v) →
        (∀ π, x ≠ .erase π true) → (∀ π y, x ≠ .round π y) → (∀ t, x ≠ .fix t) → (x matches .vote .. | .hashPad ..) →
        let b := ({ σ.seed.book with tailTests := ∅ } : (frame m).seed.Book)
        opened m s d (.seed x) σ = (some (reply d.1 { σ.seed with book := b } s { σ.seed with book := b.move x } x),
          { σ with seed := { σ.seed with book := b.move x } }) := fun σ x a1 a2 a3 a4 a5 a6 a7 => by
      simp only [opened, if_neg a1, Seed.Epoch.Frame.host, onSeed]
      rw [if_neg (not_barred a3 a4)]
      cases x <;> first | cases a7 | skip
      all_goals
        simp only [step]
        rw [Session.step_free (by exact a2) rfl]
    let b₁ : (frame m).seed.Book :=
      Book.move { σ.seed.book with tailTests := ∅ } (.vote (run4 m) () j 0 ((frame m).seed.filed (run4 m) j j).1)
    let b₂ : (frame m).seed.Book :=
      Book.move { b₁ with tailTests := ∅ } (.hashPad (run4 m) () j 0 (trueKey d.1 (run4 m) () j 0))
    obtain ⟨σ', h⟩ := ih (Function.update y j (truePairs d.1 (run4 m) j 0 ()))
      { σ with seed := { σ.seed with book := b₂ } } h1 h2
    refine ⟨σ', fun c r a => Runs.ask ?_⟩
    rw [on σ (.vote (run4 m) () j 0 ((frame m).seed.filed (run4 m) j j).1) h1 h2 nofun nofun nofun nofun rfl]
    refine Runs.ask ?_
    have e : (Option.join (some (reply d.1 { σ.seed with book := { σ.seed.book with tailTests := ∅ } } s
        { σ.seed with book := Book.move { σ.seed.book with tailTests := ∅ } (.vote (run4 m) () j 0
          ((frame m).seed.filed (run4 m) j j).1) } (.vote (run4 m) () j 0 ((frame m).seed.filed (run4 m) j j).1))) :
          Option Key).getD κ = trueKey d.1 (run4 m) () j 0 := by
      simp [reply, Book.move, derived, trueKey, Seed.Session.Frame.secret]
    dsimp only
    rw [e, on { σ with seed := { σ.seed with book := b₁ } } (.hashPad (run4 m) () j 0 (trueKey d.1 (run4 m) () j 0))
        h1 h2
      nofun nofun nofun nofun rfl]
    refine h c r ?_
    convert a using 3 with i
    by_cases e : i = j
    · subst e; simp
    · simp [e]
theorem hashes_runs (s : Bool) (d : (frame m).Draws Key Lb) (σ : (frame m).State Lb) (u)
    (f : Timelock.Word → Timelock.Word × Timelock.Tag) (g : Timelock.Word → Bool) :
    ∃ σ', Runs (opened m s d) (.ask (.seal (.reject u)) fun z => .ask (.seal (.mask (f z))) fun v => .ret (g v)) σ
      (g (d.2.2.2.2.2.1 (f (d.2.2.2.2.2.2 u))), σ') := ⟨_, Runs.ask (Runs.ask (Runs.ret _ _ _))⟩
/-- If the dealt values give a key and the sender's ciphertext decapsulates, the reader finds the bit. -/
theorem message_read (s : Bool) (κ : Key) (d : (frame m).Draws Key Lb) (x) (hx : secret (dealt m d.2.1) = some x)
    (hd : ∀ z, let k := m.keyOf (rho (dealtDigits m d.2.1)) x
      m.decaps k z (m.encaps k.1 d.2.2.1).2 = (m.encaps k.1 d.2.2.1).1) :
    ∃ σ, Runs (opened m s d) (reader m l κ) {} (d.2.2.2.1, σ) := by
  obtain ⟨σ, a, y, o, hv, ⟨ev, ed⟩, hh, ts, -, gv, run⟩ := toRoot_runs (Lb := Lb) m s d
  rw [← ed] at hd
  dsimp only at hd
  obtain ⟨g1, g2⟩ := gv x hx
  have c0 : opened m s d (.seal (.challenge l 0 1)) σ = (some (Timelock.sealMsg d.2.2.2.2
      (m.encaps (m.keyOf (rho (valsOf a ()).2) x).1 d.2.2.1) l (if d.2.2.2.1 then 1 else 0)),
      { σ with held := some (l, 0, 1) }) := by
    simp [opened, hh, Seed.Epoch.Frame.host, hv, ev, hx, Timelock.answer, Timelock.Call.step]
  obtain ⟨σ', vr⟩ := votes_runs m s d κ ((frame m).seed.base.low 3 (pts 4)).toList 0 { σ with held := some (l, 0, 1) }
    nofun ts
  have es : unpack (fun g => o (slots.out ((), .inr g)) + Setup.tail205 setup (through ((frame m).seed.base.low 3 (pts
      4))
      (fun j => if j ∈ ((frame m).seed.base.low 3 (pts 4)).toList then
        Seed.Session.Frame.truePairs d.1 (run4 m) j 0 () else (0 : Zp → setup.Pair ()) j) 0).1.2 g) = x 0 := by
    rw [Uq.through_congr (y' := fun j => Seed.Session.Frame.truePairs d.1 (run4 m) j 0 ())
      (fun j hj => if_pos (mem_toList.2 hj)) 0, ← Timelock.unpack_pack (secret_range _ x hx 0)]
    exact congrArg unpack (funext fun g => by rw [g2]; exact sub_add_cancel _ _)
  have ek : (fun i c => o (slots.out ((), .inl (i, c)))) = (m.keyOf (rho (valsOf a ()).2) x).1.2 :=
    funext fun i => funext (g1 i)
  obtain ⟨σf, hf⟩ := hashes_runs m s d σ' (pack (x 0)) (fun z => (m.decaps (m.keyOf (rho (valsOf a ()).2) x) z
    (m.encaps (m.keyOf (rho (valsOf a ()).2) x).1 d.2.2.1).2, (Timelock.sealMsg d.2.2.2.2 (m.encaps (m.keyOf (rho
      (valsOf a ()).2) x).1 d.2.2.1) l (if d.2.2.2.1 then 1 else 0)).2.1)) fun v => (Timelock.sealMsg d.2.2.2.2
        (m.encaps (m.keyOf (rho (valsOf a ()).2) x).1 d.2.2.1) l (if d.2.2.2.1 then 1 else 0)).2.2 - v = 1
  refine ⟨σf, run (fun x σ h => by rw [opened, if_pos h]) _ _ (Runs.ask ?_)⟩
  rw [c0]
  refine vr _ _ ?_
  dsimp only
  rw [es, ek]
  refine (congrArg (·, σf) ?_ : _ = (d.2.2.2.1, σf)) ▸ hf
  rw [hd]
  simp only [Timelock.sealMsg, add_sub_cancel_right]
  cases d.2.2.2.1
  · exact decide_eq_false fun e => zero_ne_one (congrFun e 0)
  · exact decide_eq_true rfl
end Seed.Witness.Epoch
