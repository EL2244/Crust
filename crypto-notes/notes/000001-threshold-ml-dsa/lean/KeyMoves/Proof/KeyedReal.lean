import KeyMoves.Proof.Chance

/-! # Keys that are handed in during the game: births, and the real world

A step reads a key only after its birth. So a course under keys that are handed in is a course under the keys at its end. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {σ α : Type} {k k' : ℕ → T.V} {st : State T} {x : Act T}

def Act.bears : Act T → Bool | .bear .. => true | _ => false
/-- The keys agree wherever a key was born. -/
def Agree (b : ℕ → Option (Birth T)) (k k' : ℕ → T.V) : Prop := ∀ g, (b g).isSome → k g = k' g
theorem step_keys (h : x.bears = true ∨ Agree st.births k k') : step D C k x st = step D C k' x st := by
  cases x
  case keepFirst p g =>
    replace h := h.resolve_left (by simp [Act.bears]) g
    simp only [step, keepFirst]
    refine congrArg _ (funext fun y => ?_)
    rcases e : st.births g with _ | b
    · rfl
    · rw [h (by simp [e])]
  case badPoint p g j =>
    replace h := h.resolve_left (by simp [Act.bears]) g
    simp only [step, badPoint]
    rcases e : st.births g with _ | b
    · rfl
    · rw [h (by simp [e])]
  all_goals rfl
set_option maxHeartbeats 1000000 in
theorem step_births (hx : x.bears = false) : ∀ r, Can (step D C k x st) r → r.2.births = st.births := by
  cases x <;> simp only [Act.bears, reduceCtorEq] at hx <;>
    simp only [step, enter, keepFirst, badPoint, publish, takeGenesis, invite, hear, openCoins, takeTask, disclose, complain, send, roots, accept,
      KeyMoves.admit, dropSetup, deal, KeyMoves.bind, openCoin, combine, commit, openShare, echoShare, passOffset, confirm, store, ask, answer, file, mend,
      testCell, bare, vouch, holdBare, drawSalt, sendTerm, sendVerdict, testVerdict, holdPadded, grow, see, KeyMoves.erase, restart, lose, State.keepRow,
      State.hold]
  all_goals repeat' first | exact ends_pure rfl | with_reducible refine ends_bind fun _ => ?_ | split

/-- The births and the keys after one act, and after a list of acts. They read neither the table nor a secret. -/
def enrol (D : Design T) (z : (ℕ → Option (Birth T)) × (ℕ → T.V)) : Act T → (ℕ → Option (Birth T)) × (ℕ → T.V)
  | .bear g b key => if (z.1 g).isNone ∧ b.zero.length = b.degree D + 1 ∧ b.zero.head? = some 0 then (update z.1 g (some b), update z.2 g key) else z
  | _ => z
def ledger (D : Design T) : List (Act T) → (ℕ → Option (Birth T)) × (ℕ → T.V)
  | [] => (fun _ => none, 0)
  | x :: xs => enrol D (ledger D xs) x
theorem enrol_keeps (z : (ℕ → Option (Birth T)) × (ℕ → T.V)) (x : Act T) {g} (h : (z.1 g).isSome) :
    (enrol D z x).1 g = z.1 g ∧ (enrol D z x).2 g = z.2 g := by
  cases x
  case bear g' b key =>
    simp only [enrol]; split
    · have : g ≠ g' := by rintro rfl; simp_all [Option.isSome_iff_ne_none]
      simp [this]
    · exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩
theorem ledger_keeps {xs ys : List (Act T)} (h : ys <:+ xs) {g} (e : ((ledger D ys).1 g).isSome) :
    (ledger D xs).1 g = (ledger D ys).1 g ∧ (ledger D xs).2 g = (ledger D ys).2 g := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => have := enrol_keeps (D := D) _ x (ih.1 ▸ e); exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
/-- The keys under which an act is taken. -/
def Act.handed (x : Act T) (k : ℕ → T.V) : ℕ → T.V := match x with | .bear g _ key => update k g key | _ => k
theorem keyed_eq (h : (ℕ → T.V) → Act T → σ → Tab T (Reply T × σ)) (x : Act T) (z : σ × (ℕ → T.V)) :
    keyed h x z = (fun r => (r.1, r.2, if r.1.isSome then x.handed z.2 else z.2)) <$> h (x.handed z.2) x z.1 := rfl
theorem handed_of (hx : x.bears = false) : x.handed k = k ∧ ∀ z, enrol D z x = z := by
  cases x <;> first | exact ⟨rfl, fun _ => rfl⟩ | simp [Act.bears] at hx
/-- A step that is taken writes the ledger, and a birth that is refused leaves it. -/
theorem step_enrol (k₀ : ℕ → T.V) : (∀ r, Can (step D C k x st) r → (r.2.births, x.handed k₀) = enrol D (st.births, k₀) x) ∧
    ∀ t, val t (step D C k x st) = none → enrol D (st.births, k₀) x = (st.births, k₀) := by
  cases hx : x.bears
  · exact ⟨fun r e => by rw [step_births hx r e, (handed_of (D := D) hx).1, (handed_of (k := k) hx).2], fun _ _ => (handed_of (k := k) hx).2 _⟩
  · cases x <;> simp only [Act.bears, reduceCtorEq] at hx
    refine ⟨fun r e => ?_, fun t e => if_neg fun c => by simp [step, bear, c] at e⟩
    simp only [step, bear, can_bind, can_guard, can_pure, exists_const] at e
    obtain ⟨c, rfl⟩ := e
    exact (if_pos c).symm

theorem always_of_trace {P : (ℕ → T.V) → State T → Prop} (h : ∀ {k} st tr, Trace D C k (st :: tr) → P k st) : Always D C P := by
  intro A
  suffices ∀ st k tr, (∀ k', Agree st.births k k' → Trace D C k' (st :: tr)) → Leaves (fun r => P r.2.2 r.2.1) (A.serve (keyed (real D C)) (st, k)) from
    this _ _ _ fun _ _ => .start
  induction A with
  | ret a => exact fun st k tr ht => h st tr (ht k fun _ _ => rfl)
  | draw p f ih => exact fun st k tr ht b => ih b st k tr ht
  | ask x f ih =>
    intro st k tr ht
    rw [leaves_iff]; intro r hr
    simp only [Prog.serve, tabCan_bind] at hr
    obtain ⟨a, ha, hr⟩ := hr
    obtain ⟨b, hb, rfl⟩ := (tabCan_bind ..).1 ha
    obtain ⟨_ | ⟨o, st'⟩, h1, rfl⟩ := (tabCan_bind ..).1 hb
    · exact (leaves_iff _ _).1 (ih _ st k tr ht) r hr
    · refine (leaves_iff _ _).1 (ih _ st' (x.handed k) (st :: tr) fun k' e => ?_) r hr
      have w := (step_enrol k).1 _ h1
      have keep {g} (hg : (st.births g).isSome) : st'.births g = st.births g ∧ x.handed k g = k g := by
        have := enrol_keeps (D := D) (st.births, k) x hg
        rwa [← w] at this
      refine .step (x := x) (o := o) (ht k' fun g hg => (keep hg).2.symm.trans (e g ((keep hg).1 ▸ hg))) ?_
      rw [← step_keys (k := x.handed k) (.inr fun g hg => e g ((keep hg).1 ▸ hg))]; exact h1
theorem keyed_hosts {h : (ℕ → T.V) → Act T → σ → Tab T (Reply T × σ)} (hh : ∀ k, Hosts (h k)) : Hosts (keyed h) := fun _ _ => noDraw_map _ (hh _ _ _)

section
variable {h : (ℕ → T.V) → Act T → σ → Tab T (Reply T × σ)} (hh : ∀ k, Hosts (h k)) (b : σ → ℕ → Option (Birth T)) {s₀ : σ} (t : Pos T → Val T)
  (h₀ : b s₀ = fun _ => none)
  (h₁ : ∀ k k₀ x s r, tabVal t (h k x s) = some r → (b r.2, if r.1.isSome then x.handed k₀ else k₀) = enrol D (b s, k₀) x)
include hh h₀ h₁
theorem keyed_ledger (ys : List (Act T)) : (b (stateAfter (keyed h) (s₀, 0) t ys).1, (stateAfter (keyed h) (s₀, 0) t ys).2) = ledger D ys := by
  induction ys with
  | nil => exact Prod.ext h₀ rfl
  | cons x ys ih =>
    rw [ledger, ← ih, stateAfter, keyed_eq, tabVal_map]
    generalize stateAfter (keyed h) (s₀, 0) t ys = z
    obtain ⟨r, e⟩ := tabVal_some t (hh (x.handed z.2) x z.1)
    rw [e]; exact h₁ _ _ _ _ _ e
/-- A world that reads born keys only runs as under the keys at the end. -/
theorem keyed_fixed (h₂ : ∀ k k' x ys s, s = stateAfter (h k) s₀ t ys → x.bears = true ∨ Agree (b s) k k' → tabVal t (h k' x s) = tabVal t (h k x s))
    {xs ys : List (Act T)} (hy : ys <:+ xs) : (stateAfter (keyed h) (s₀, 0) t ys).1 = stateAfter (h (ledger D xs).2) s₀ t ys ∧
      replies (keyed h) (s₀, 0) t ys = replies (h (ledger D xs).2) s₀ t ys := by
  induction ys with
  | nil => exact ⟨rfl, rfl⟩
  | cons x ys ih =>
    have hy' := (List.suffix_cons x ys).trans hy
    obtain ⟨a, c⟩ := ih hy'
    have l := keyed_ledger hh b t h₀ h₁ ys
    simp only [Prod.ext_iff] at l
    have e := h₂ (ledger D xs).2 (x.handed (stateAfter (keyed h) (s₀, 0) t ys).2) x ys _ rfl (by
      cases hx : x.bears
      · refine .inr fun g hg => ?_
        rw [← a, l.1] at hg
        rw [(handed_of (D := D) hx).1, l.2, (ledger_keeps hy' hg).2]
      · exact .inl rfl)
    obtain ⟨r, e'⟩ := tabVal_some t (hh (ledger D xs).2 x (stateAfter (h (ledger D xs).2) s₀ t ys))
    simp only [stateAfter, replies, keyed_eq, tabVal_map, a, c, e, e', Option.map_some, Option.getD_some, and_self]
end

theorem real_enrol (t : Pos T → Val T) (k k₀ : ℕ → T.V) (x : Act T) (s : State T) (r) (e : tabVal t (real D C k x s) = some r) :
    (r.2.births, if r.1.isSome then x.handed k₀ else k₀) = enrol D (s.births, k₀) x := by
  rw [real, tabVal_host t _ (plain_step ..)] at e
  cases e
  rcases e : val t (step D C k x s) with _ | r
  · exact ((step_enrol k₀).2 t e).symm
  · exact (step_enrol k₀).1 r (.of_val e)
/-- The keys after a list of acts in the real world. -/
def keysAfter (D : Design T) (C : Picks T) (t : Pos T → Val T) (xs : List (Act T)) : ℕ → T.V := (stateAfter (keyed (real D C)) ({}, 0) t xs).2
theorem keysAfter_eq (t : Pos T → Val T) (xs : List (Act T)) : keysAfter D C t xs = (ledger D xs).2 :=
  congrArg Prod.snd (keyed_ledger (real_hosts D C) State.births t rfl (real_enrol t) xs)
theorem keyed_real (t : Pos T → Val T) {xs ys : List (Act T)} (h : ys <:+ xs) :
    (stateAfter (keyed (real D C)) ({}, 0) t ys).1 = after D C (keysAfter D C t xs) t ys ∧
    replies (keyed (real D C)) ({}, 0) t ys = replies (real D C (keysAfter D C t xs)) {} t ys := by
  rw [← stateAfter_real, keysAfter_eq]
  refine keyed_fixed (real_hosts D C) State.births t rfl (real_enrol t) (fun k k' x ys s _ e => ?_) h
  simp only [real, host, step_keys e]

end KeyMoves
