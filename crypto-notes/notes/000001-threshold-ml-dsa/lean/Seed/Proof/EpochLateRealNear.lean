import Seed.Proof.EpochLateRealBook
/-! # The inner states of the two games -/
noncomputable section
namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go Seed.Session Seed.Session.Real
open Session.Frame (Safe Off Near Acts)
variable {w : World} {leaf : w.Root → w.R → Option Timelock.Ek} {y : w.Seeds × w.KeysDraws} {g : w.R}
  {T₀ T₁ : Finset (w.Run × w.V)} {e l : w.State} {β : Type}

def re (g : w.R) (K : KeysOpen.State w.Lb w.keys w.Dg) : KeysOpen.State w.Lb w.keys w.Dg :=
  { K with named := K.named.map fun n => (n.1, g) }
variable (y g T₀ T₁ e l) in
/-- e is the state with the early name g, and l the one with the late name. -/
def IR : Prop := ∃ a, st y e.1 = retail (st y l.1) a T₁ ∧ told e.1 = told l.1 ∧ Near (st y l.1).book a T₀ T₁ ∧
  Recorded (st y l.1) ∧ (∀ q ∈ T₁, (st y l.1).record q.1 ≠ none) ∧ e.2 = re g l.2
theorem early_seed (x σ) : leafHost leaf y (.seed x) σ = (ans y (st y σ.1) (told σ.1) x, x :: σ.1, σ.2) :=
  congrArg (·, x :: σ.1, σ.2) (ans_eq x σ.1)
theorem late_seed (x σ) : lateHost leaf y (.seed x) σ = (ans y (st y σ.1) (told σ.1) x, x :: σ.1, σ.2) :=
  early_seed (leaf := leaf) x σ
theorem ir_seed {a a'} (x : w.SeedCall) (h1 : st y e.1 = retail (st y l.1) a T₁) (h2 : told e.1 = told l.1)
    (h3 : Recorded (st y l.1)) (h4 : ∀ q ∈ T₁, (st y l.1).record q.1 ≠ none) (h5 : e.2 = re g l.2)
    (e1 : nxt y (retail (st y l.1) a T₁) x = retail (nxt y (st y l.1) x) a' T₁)
    (e2 : Near (nxt y (st y l.1) x).book a' T₀ T₁) : IR y g T₀ T₁ (x :: e.1, e.2) (x :: l.1, l.2) :=
  ⟨a', by rw [st_cons, st_cons, h1, e1], by rw [told_cons, told_cons x l.1, h2], by rwa [st_cons],
    by rw [st_cons]; exact (nxt_record x).2 h3, fun q hq => by rw [st_cons]; exact (nxt_record x).1 _ (h4 q hq), h5⟩
/-- The call on the rule behind a call that corrupts, votes or erases. -/
def ruled : w.SeedCall → Option (fr y).Call
  | .signed (.kem (.game (.corrupt a))) => some (.corrupt a) | .signed (.kem (.game (.erase π b))) => some (.erase π b)
  | .signed (.kem (.game (.vote r v j h c))) => some (.vote r v j h c) | _ => none
theorem ruled_spec {x : w.SeedCall} {c} (h : ruled (y := y) x = some c) (σ : Seen y) : Acts c ∧
    (nxt y σ x).book = σ.book.step Safe c ∧ ∀ a a' T, (σ.book.ret a T).step Safe c = (σ.book.step Safe c).ret a' T →
      nxt y (retail σ a T) x = retail (nxt y σ x) a' T := by
  unfold ruled at h
  split at h <;> cases h
  all_goals
    refine ⟨trivial, by rw [nxt_game (by exact id)]; rfl, fun a a' T e => ?_⟩
    rw [nxt_game (by exact id), nxt_game (by exact id)]
    simp only [Call.to, step, retail, e]
    try rfl
theorem plain_step (x : w.Inner) (e l) (hx : Plain x) (h : IR y g T₀ T₁ e l) :
    (leafHost leaf y x e).1 = (lateHost leaf y x l).1 ∧
      IR y g T₀ T₁ (leafHost leaf y x e).2 (lateHost leaf y x l).2 := by
  obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨xe, Ke⟩ := e
  obtain ⟨xl, ⟨n, K, H⟩⟩ := l
  obtain rfl : Ke = _ := h6
  cases x with
  | seed x =>
    rw [early_seed, late_seed]
    by_cases b : Booked x
    · obtain ⟨π, all, rfl⟩ : ∃ π all, x = onGame (.erase π all) := by
        unfold Booked at b
        split at b <;> first | exact hx.elim | exact b.elim | exact ⟨_, _, rfl⟩
      have s := ruled_spec (y := y) (x := onGame (.erase π all)) rfl (st y xl)
      rcases h3.act s.1 with ⟨c1, c2, -⟩ | ⟨-, -, -, c, -⟩
      · exact ⟨rfl, ir_seed _ h1 h2 h4 h5 rfl (s.2.2 _ _ _ c1) (s.2.1 ▸ c2)⟩
      · exact absurd rfl (c _ _)
    · exact ⟨by rw [h1, h2, ans_retail b], ir_seed _ h1 h2 h4 h5 rfl (nxt_free b).1
        ((nxt_free (a := a) (b := T₁) b).2.symm ▸ h3)⟩
  | begin => exact hx.elim
  | keys x => cases n <;> cases x <;> exact ⟨rfl, a, h1, h2, h3, h4, h5, rfl⟩
  | «seal» x =>
    have : ∀ A ek A' ek', sealTo y.2.2 A ek H x = sealTo y.2.2 A' ek' H x := fun A ek A' ek' => by
      cases x <;> first | exact hx.elim | cases ek <;> cases ek' <;> simp only [sealTo, sealAt, Timelock.answer,
        Timelock.Call.step, ite_self]
    exact ⟨congrArg (fun o : x.Reply × Timelock.Held w.Lb => o.1) (this ..), a, h1, h2, h3, h4, h5,
      congrArg (fun o : x.Reply × _ => re g ⟨n, K, o.2⟩) (this ..)⟩
  | _ => exact ⟨rfl, a, h1, h2, h3, h4, h5, rfl⟩
theorem plain_run {p : w.Back β} (hp : Only Plain p) (h : IR y g T₀ T₁ e l) :
    (exec (leafHost leaf y) p e).1 = (exec (lateHost leaf y) p l).1 ∧
      IR y g T₀ T₁ (exec (leafHost leaf y) p e).2 (exec (lateHost leaf y) p l).2 := exec_rel plain_step hp h
theorem named_keep (x : w.Inner) (hx : ∀ r u a, x ≠ .begin r u a) (l : w.State) :
    (lateHost leaf y x l).2.2.named = l.2.named := by
  obtain ⟨xl, ⟨n, K, H⟩⟩ := l
  rcases x with _ | _ | x | _ | _ | _ <;> first | exact absurd rfl (hx _ _ _) | rfl | cases n <;> cases x <;> rfl
def NoBegin (x : w.Inner) : Prop := ∀ r u a, x ≠ .begin r u a
theorem Plain.noBegin {x : w.Inner} (h : Plain x) : NoBegin x := fun _ _ _ e => by subst e; exact h
theorem named_run {p : w.Back β} (hp : Only NoBegin p) (l : w.State) :
    (exec (lateHost leaf y) p l).2.2.named = l.2.named :=
  exec_inv (I := fun s : w.State => s.2.named = l.2.named) (fun x s o r => (named_keep x o s).trans r) hp rfl
theorem off_step {q} (x : w.Inner) (l : w.State) (h : Off q (st y l.1).book) :
    Off q (st y (lateHost leaf y x l).2.1).book := by
  obtain ⟨xl, ⟨n, K, H⟩⟩ := l
  rcases x with x | _ | x | _ | _ | _
  · rw [late_seed, st_cons]
    exact off_nxt h x
  all_goals first | exact h | cases n <;> first | exact h | cases x <;> exact h
theorem off_run {q ok} {p : w.Back β} (hp : Only ok p) {l : w.State} (h : Off q (st y l.1).book) :
    Off q (st y (exec (lateHost leaf y) p l).2.1).book :=
  exec_inv (I := fun s : w.State => Off q (st y s.1).book) (fun x s _ r => off_step x s r) hp h

/-- One call to the session that is not a test: both games take it alike, or the early one refuses it for its test. -/
theorem seed_step (x : w.SeedCall) (h1 : ¬ Barred x) (h2 : ∀ r u, x ≠ onGame (.testSeed r u)) (h : IR y g T₀ T₁ e l) :
    let a := ans y (st y e.1) (told e.1) x
    (a = ans y (st y l.1) (told l.1) x ∧ IR y g T₀ T₁ (x :: e.1, e.2) (x :: l.1, l.2) ∧ (T₀ = ∅ →
      (∀ q ∈ T₁, ¬ Refused q.1 q.2 x (some a)) ∧ ∀ b, x = onGame (.corrupt b) → b ∈ (st y (x :: l.1)).book.corrupt)) ∨
    (T₀ = ∅ ∧ ∃ q ∈ T₁, Off (u := fr y) q (st y (x :: l.1)).book ∧ (Refused q.1 q.2 x (some a) ∨
      ∃ b, x = onGame (.corrupt b) ∧ b ∉ (st y (x :: e.1)).book.corrupt)) := by
  intro a
  by_cases p : Plain (.seed x)
  · have := plain_step (leaf := fun _ _ => none) (.seed x) e l p h
    rw [early_seed, late_seed] at this
    refine .inl ⟨this.1, this.2, fun _ => ⟨fun q _ c => ?_, fun b c => by subst c; exact p.elim⟩⟩
    unfold Refused at c
    split at c <;> first | exact p | exact c
  obtain ⟨t, c1, c2, c3, c4, c5, c6⟩ := h
  rcases x with ((x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> try exact absurd trivial p
  cases x <;> try exact absurd trivial p
  case testSeed => exact absurd rfl (h2 _ _)
  case testTail => exact absurd trivial h1
  case corrupt b =>
    have s := fun σ => ruled_spec (y := y) (x := onGame (.corrupt b)) rfl σ
    rcases c3.act (s (st y l.1)).1 with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3, -, q, d4, d5⟩
    · refine .inl ⟨rfl, ir_seed _ c1 c2 c4 c5 c6 ((s _).2.2 _ _ _ d1) ((s _).2.1 ▸ d2), fun z => ⟨fun _ _ => id, ?_⟩⟩
      rintro _ ⟨⟩
      rw [st_cons, (s _).2.1, d3 z]
      exact mem_insert_self _ _
    · refine .inr ⟨d1, q, d4, by rwa [st_cons, (s _).2.1], .inr ⟨b, rfl, ?_⟩⟩
      rw [st_cons, (s _).2.1, c1]
      exact fun c => c3.new_corrupt d3 (by have : _ = _ := congrArg (·.corrupt) d2; exact this ▸ c)
  case vote r v j i c =>
    have s := fun σ => ruled_spec (y := y) (x := onGame (.vote r v j i c)) rfl σ
    have rep : ∀ σ u, ans y σ u (onGame (.vote r v j i c)) = some (if (r, v, j) ∈ (σ.book.step Safe
        (.vote r v j i c)).votes then some (derived ((expand y.1.2).1.2.to (fr y)) ((expand y.1.2).1.2.hash (.run r))
          r.1 v j i (some c)) else none) := fun _ _ => by
      simp only [ans, sReply]
      rw [if_neg (by exact id)]
      simp only [answerAt, Call.back, Call.to, reply, step]
      split_ifs with d
      · exact congrArg some (if_pos d)
      · exact congrArg some (if_neg d)
    rcases c3.act (s (st y l.1)).1 with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3, -, q, d4, d5⟩
    · have ea : a = ans y (st y l.1) (told l.1) (onGame (.vote r v j i c)) := by
        simp only [a, rep, c1]
        have : _ = (Session.Frame.Book.step Safe (st y l.1).book (.vote r v j i c)).votes := congrArg (·.votes) d1
        exact congrArg (fun B => some (if (r, v, j) ∈ B then _ else none)) this
      refine .inl ⟨ea, ir_seed _ c1 c2 c4 c5 c6 ((s _).2.2 _ _ _ d1) ((s _).2.1 ▸ d2), fun z => ⟨fun q _ => ?_, nofun⟩⟩
      rw [ea, rep, d3 z, if_pos (by simp [Session.Frame.Book.move])]
      nofun
    · refine .inr ⟨d1, q, d4, by rwa [st_cons, (s _).2.1], .inl ?_⟩
      simp only [a, rep, c1]
      rw [if_neg fun c => Session.Frame.new_vote d3 (by have : _ = _ := congrArg (·.votes) d2; exact this ▸ c)]
      rfl
  case tail r v =>
    have nx : ∀ σ : Seen y, nxt y σ (onGame (.tail r v)) = { σ with book := σ.book.step Safe (.tail r v) } :=
      fun σ => nxt_game id
    have rep : ∀ σ u, ans y σ u (onGame (.tail r v)) = some ((σ.record r).bind fun D => if (r, v) ∈
        (σ.book.step Safe (.tail r v)).tails then some (value σ r D v 0).2 else none) := fun _ _ => by
      simp only [ans, sReply]
      rw [if_neg (by exact id)]
      rfl
    by_cases m : (r, v) ∈ T₁
    · rcases c3.sub with z | z
      · have := (Near.tail (u := fr y) (q := (r, v)) c3 (by simp [z])).1
        refine .inr ⟨z, _, m, ?_, .inl rfl⟩
        rw [st_cons, nx]
        change Off _ (Session.Frame.Book.step _ _ _)
        rw [this]
        exact ⟨by simp [z, Session.Frame.Book.ret], .inl (mem_insert_self _ _)⟩
      · have i1 := Session.Frame.tail_idle (B := (st y l.1).book) (q := (r, v)) (c3.tests.trans z ▸ m)
        have i2 := Session.Frame.tail_idle (B := (st y l.1).book.ret t T₁) (q := (r, v)) m
        refine .inl ⟨?_, ir_seed _ c1 c2 c4 c5 c6 ?_ (by rw [nx]; exact i1.symm ▸ c3), fun y => by simp [← z, y] at m⟩
        · simp only [a, rep, c1]
          refine congrArg some (congrArg _ (funext fun D => ?_))
          have : _ = t := congrArg (·.tails) i2
          exact (if_neg fun c => (c3.live _ m).1 (this ▸ c)).trans
            (if_neg (by rw [i1]; exact (c3.live _ m).2.1)).symm
        · rw [nx, nx, i1]
          exact congrArg (fun B => { st y l.1 with book := B }) i2
    · have i1 := Near.tail (u := fr y) (q := (r, v)) c3 fun c => m (c3.le c)
      have i2 := c3.mark m
      refine .inl ⟨?_, ir_seed _ c1 c2 c4 c5 c6 ?_ (by rw [nx]; exact i1.1.symm ▸ i1.2 m),
        fun _ => ⟨fun q hq c => m (Eq.symm c ▸ hq), nofun⟩⟩
      · simp only [a, rep, c1]
        refine congrArg some (congrArg _ (funext fun D => ?_))
        rw [if_pos (by have : _ = _ := congrArg (·.tails) i2; exact this ▸ mem_insert_self _ _), i1.1]
        exact (if_pos (mem_insert_self _ _)).symm
      · rw [nx, nx, i1.1]
        exact congrArg (fun B => { st y l.1 with book := B }) i2
end Seed.EpochReal.Naming
