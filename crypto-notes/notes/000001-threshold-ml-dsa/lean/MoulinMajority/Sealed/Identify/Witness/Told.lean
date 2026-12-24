import MoulinMajority.Sealed.Identify.Statement
import MoulinMajority.Sessions.Witness
/-! # A set-up that keeps a key only after a report

A party reports a key on the reply to the echo that follows its storing. The driver sees the storing in the public list, and a quiet
answer to the next reply. -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Approvals.Core MoulinMajority.Linking.Mch
open MoulinMajority.Approvals (Does)
open MoulinMajority.Sessions (drive)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {o : Oracles} {z z' : GameState G} {s : State G} {key : KeyInfo}

/-! ## Steps report only after they store -/
def Reports (key : KeyInfo) (k : Broadcast G → (Party G → Vals) → PostCommit G β) : Prop := ∀ r l, ∃ b, k r l = .ask (.report key) fun _ => .done b
def Strict : PostCommit G β → Prop
  | .ask x k => (∀ key, x ≠ .report key) ∧ ∀ y, (∀ key v, x = .store key v → ∃ s k', k y = .send s k' ∧ s.lists = false ∧ Reports key k') ∧
      ((∀ key v, x ≠ .store key v) → Strict (k y))
  | .send _ k => ∀ r l, Strict (k r l)
  | _ => True
def Plain : PostCommit G β → Prop
  | .ask x k => (∀ key, x ≠ .report key) ∧ (∀ key v, x ≠ .store key v) ∧ ∀ y, Plain (k y)
  | .send _ k => ∀ r l, Plain (k r l)
  | _ => True
theorem Plain.bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Plain p) (h' : ∀ a, Strict (f a)) : Strict (p >>= f) := by
  show Strict (p.bind f)
  induction p with
  | ask x k ih => exact ⟨h.1, fun y => ⟨fun _ _ e => (h.2.1 _ _ e).elim, fun _ => ih y (h.2.2 y)⟩⟩
  | send s k ih => exact fun r l => ih r l (h r l)
  | done a => exact h' a
  | fail => trivial
theorem Plain.then {p : PostCommit G α} {f : α → PostCommit G β} (h : Plain p) (h' : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  show Plain (p.bind f)
  induction p with
  | ask x k ih => exact ⟨h.1, h.2.1, fun y => ih y (h.2.2 y)⟩
  | send s k ih => exact fun r l => ih r l (h r l)
  | done a => exact h' a
  | fail => trivial
theorem Strict.map {p : PostCommit G α} (f : α → β) (h : Strict p) : Strict (f <$> p) := by
  show Strict (p.bind _)
  induction p with
  | ask x k ih =>
    refine ⟨h.1, fun y => ⟨fun key v e => ?_, fun n => ih y ((h.2 y).2 n)⟩⟩
    obtain ⟨s, k', e, u, w⟩ := (h.2 y).1 key v e
    exact ⟨s, _, by dsimp only; rw [e]; rfl, u, fun r l => let ⟨b, e⟩ := w r l; ⟨f b, by rw [e]; rfl⟩⟩
  | send s k ih => exact fun r l => ih r l (h r l)
  | _ => trivial
theorem plain_exchange (m) : Plain (exchange m : PostCommit G _) := fun _ _ => trivial
theorem plain_require (p : Prop) : Plain (require p : PostCommit G _) := by unfold require; split <;> trivial
theorem plain_fitted (s f l) : Plain (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem plain_listing (i s e x st) : Plain (listing i s e x st : PostCommit G _) := fun _ _ => trivial
theorem plain_pure (a : α) : Plain (pure a : PostCommit G α) := trivial
theorem strict_pure (a : α) : Strict (pure a : PostCommit G α) := trivial
theorem plain_ask {x : Ask} (h : ∀ key, x ≠ .report key) (h' : ∀ key v, x ≠ .store key v) : Plain (ask x : PostCommit G _) := ⟨h, h', fun _ => trivial⟩
theorem strict_storing (S : Finset (Party G)) (key x) : Strict (storing S key x) :=
  ⟨nofun, fun _ => ⟨fun _ _ e => by cases e; exact ⟨_, _, rfl, rfl, fun _ _ => ⟨(), rfl⟩⟩, fun n => (n _ _ rfl).elim⟩⟩
theorem strict_last (m) : Strict (.send m fun _ _ => .fail : PostCommit G Unit) := fun _ _ => trivial
section
attribute [local irreducible] Plain Strict
theorem plain_opened (t i x st) : Plain (openChecked (G := G) t i x st) := by
  unfold openChecked
  exact (plain_listing ..).then fun _ => (plain_fitted ..).then fun _ => plain_pure _
theorem plain_spread (t i n x y st) : Plain (openBatched (G := G) t i n x y st) := by
  unfold openBatched
  exact (plain_exchange _).then fun ⟨_, _⟩ => (plain_fitted ..).then fun _ => (plain_listing ..).then fun _ => (plain_fitted ..).then fun _ => plain_pure _
theorem strict_keying (t i sid no of) : Strict (keygenFinish (G := G) t i sid no of) := by
  unfold keygenFinish
  exact (plain_exchange _).bind fun ⟨_, _⟩ => (plain_opened ..).bind fun _ => (plain_ask (by exact nofun) (by exact nofun)).bind fun _ => (plain_ask (by exact nofun) (by exact nofun)).bind fun _ =>
    (plain_spread ..).bind fun ⟨_, _⟩ => (plain_require _).bind fun _ => (plain_require _).bind fun _ => strict_storing ..
theorem strict_handing (t i key ρ no) : Strict (resharing (G := G) t i key ρ no) := by
  unfold resharing
  exact (plain_exchange _).bind fun ⟨_, _⟩ => (plain_listing ..).bind fun _ => (plain_fitted ..).bind fun _ => (plain_listing ..).bind fun _ =>
    (plain_require _).bind fun _ => (plain_fitted ..).bind fun _ => (plain_fitted ..).bind fun _ => (plain_require _).bind fun _ => strict_storing ..
theorem strict_loading (t i key word told) : Strict (openMaskedKey (G := G) t i key word told) := by
  unfold openMaskedKey
  exact (plain_spread ..).bind fun ⟨_, _⟩ => (plain_ask (by exact nofun) (by exact nofun)).bind fun _ => strict_pure _
theorem strict_signing (t i p ts m) : Strict (signing (G := G) t i p ts m) := by
  unfold signing
  exact (plain_ask (by exact nofun) (by exact nofun)).bind fun _ => (plain_exchange _).bind fun _ => (plain_spread ..).bind fun ⟨_, _⟩ => (plain_ask (by exact nofun) (by exact nofun)).bind fun _ =>
    (plain_require _).bind fun _ => (plain_opened ..).bind fun _ => (plain_opened ..).bind fun _ => (plain_require _).bind fun _ => strict_last _
end

/-! ## Runs -/
abbrev Face (G : Setup) := Option (Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) × Option Bool
def face (s : State G) (c : ℕ) : Option (Face G) := s.runs[c]?.map fun a => (a.wait, a.log.head?.map (·.1.lists))
def Loose (f : Face G) : Prop := ∀ k ∈ f.1, ∀ r l, Strict (k r l)
def Armed (key : KeyInfo) (f : Face G) : Prop := f.2 = some false ∧ ∃ k ∈ f.1, Reports key k
/-- Only run c has moved, and it has stored a key or not. -/
def Tidy (c : ℕ) (s s' : State G) : Prop := (∀ k ≠ c, face s' k = face s k) ∧ s'.reports = s.reports ∧
  (s'.stored = s.stored ∧ (∀ f ∈ face s' c, Loose f) ∨ ∃ j key v, s'.stored = (j, key, v) :: s.stored ∧ ∃ f ∈ face s' c, Armed key f)
theorem face_set (s : State G) (c a k) {s' : State G} (e : s'.runs = s.runs.set c a) (n : k ≠ c) : face s' k = face s k := by
  simp only [face, e, List.getElem?_set_ne n.symm]
theorem settle_tidy (c : ℕ) {p : PostCommit G (Option ReadyBatch)} (h : Strict p) (s : State G) (w : ∀ f ∈ face s c, f.1 = none) :
    At o (Tidy c s ·.2) (State.settle realHooks c p s) := by
  have idle {s' : State G} (e : ∀ k, face s' k = face s k) (e' : s'.reports = s.reports) (e'' : s'.stored = s.stored) : Tidy c s s' :=
    ⟨fun k _ => e k, e', .inl ⟨e'', fun f m k u => by rw [w f (e c ▸ m)] at u; cases u⟩⟩
  have sends {s₁ : State G} {a m k} (ha : s₁.runs[c]? = some a) : At o (fun r => (∀ k ≠ c, face r.2 k = face s₁ k) ∧ r.2.reports = s₁.reports ∧
      r.2.stored = s₁.stored ∧ face r.2 c = some (some k, some m.lists)) (State.settle realHooks c (.send m k) s₁) := by
    rw [State.settle, ha]
    exact at_pure ⟨fun k n => face_set s₁ c _ k rfl n, rfl, rfl, by simp [face, ha, (List.getElem?_eq_some_iff.1 ha).1, Run.send]⟩
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle]
    rcases ha : s.runs[c]? with _ | a
    · exact at_pure (idle (fun _ => rfl) rfl rfl)
    by_cases st : ∃ key v, x = .store key v
    · obtain ⟨key, v, rfl⟩ := st
      obtain ⟨m, k', e, u, rp⟩ := (h.2 ()).1 key v rfl
      refine at_bind (P := fun r => r.2 = { s with stored := (a.party, key, v a.own.2) :: s.stored }) (at_pure rfl) fun ⟨(), s₁⟩ e₁ => ?_
      cases e₁
      dsimp only; rw [e]
      exact (sends (s₁ := { s with stored := (a.party, key, v a.own.2) :: s.stored }) (a := a) ha).mono fun r q => ⟨q.1, q.2.1, .inr ⟨_, _, _, q.2.2.1, _, q.2.2.2, congrArg some u, _, rfl, rp⟩⟩
    refine at_bind (P := fun r => r.2.runs = s.runs ∧ r.2.reports = s.reports ∧ r.2.stored = s.stored) ?_ fun r q => ?_
    · cases x <;> first | exact at_map (at_any fun _ => ⟨rfl, rfl, rfl⟩) | exact (h.1 _ rfl).elim | exact (st ⟨_, _, rfl⟩).elim
    have e (k) : face r.2 k = face s k := by simp only [face, q.1]
    refine (ih r.1 ((h.2 r.1).2 fun key v n => st ⟨key, v, n⟩) r.2 (e c ▸ w) fun e₁ e₂ e₃ =>
      ⟨fun k _ => e₁ k, e₂, .inl ⟨e₃, fun f m k u => by rw [w f (e c ▸ e₁ c ▸ m)] at u; cases u⟩⟩).mono fun y t => ?_
    exact ⟨fun k n => (t.1 k n).trans (e k), t.2.1.trans q.2.1, by rw [← q.2.2]; exact t.2.2⟩
  | send m k =>
    rcases ha : s.runs[c]? with _ | a
    · rw [State.settle, ha]; exact at_pure (idle (fun _ => rfl) rfl rfl)
    exact (sends ha).mono fun r q => ⟨q.1, q.2.1, .inl ⟨q.2.2.1, fun f v k' u => by rw [q.2.2.2] at v; cases v; cases u; exact h⟩⟩
  | done b =>
    refine at_pure (idle (fun k => ?_) rfl rfl)
    simp only [face, List.getElem?_modify]
    cases s.runs[k]? <;> simp only [Option.map_eq_map, Option.map_none, Option.map_some]
    split_ifs <;> rfl
  | fail => exact at_pure (idle (fun _ => rfl) rfl rfl)
theorem added_tidy {p : PostCommit G (Option ReadyBatch)} (h : Strict p) (s s₁ : State G) {a : OnlineRun G} (w : a.wait = none) {l : List (OnlineRun G)}
    (e : s₁.runs = l ++ [a]) (len : l.length = s.runs.length) (old : ∀ k, l[k]?.map (fun a => (a.wait, a.log.head?.map (·.1.lists))) = face s k)
    (e' : s₁.reports = s.reports) (e'' : s₁.stored = s.stored) : At o (Tidy s.runs.length s ·.2) (State.settle realHooks s.runs.length p s₁) := by
  refine (settle_tidy _ h s₁ fun f m => ?_).mono fun y t => ⟨fun k n => (t.1 k n).trans ?_, t.2.1.trans e', e'' ▸ t.2.2⟩
  · simp only [face, e, ← len, List.getElem?_concat_length, Option.map_some, Option.mem_def, Option.some.injEq] at m; rw [← m]; exact w
  · rw [← old, face, e]
    rcases lt_or_gt_of_ne n with u | u
    · rw [List.getElem?_append_left (len ▸ u)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem Tidy.refl (s : State G) : Tidy s.runs.length s s := ⟨fun _ _ => rfl, rfl, .inl ⟨rfl, fun f m => by simp [face] at m⟩⟩
theorem fresh_tidy {p : PostCommit G (Option ReadyBatch)} (h : Strict p) (s : State G) (j d own) :
    At o (Tidy s.runs.length s ·.2) (State.settle realHooks s.runs.length p { s with runs := s.runs ++ [⟨j, d, own, [], none, none⟩] }) :=
  added_tidy h s _ (a := ⟨j, d, own, [], none, none⟩) (l := s.runs) rfl rfl rfl (fun _ => rfl) rfl rfl
theorem enter_tidy (e : Entry G) (s : State G) : At o (Tidy s.runs.length s ·.2) (State.enter realHooks e s) := by
  unfold State.enter; dsimp only
  split
  · exact at_bind (P := fun y => Strict y.2) (at_map (at_any fun _ => (strict_keying _ _ _ _ _).map _)) fun _ u => fresh_tidy u _ _ _ _
  · exact fresh_tidy ((strict_loading _ _ _ _ _).map _) _ _ _ _
  · exact fresh_tidy ((strict_handing _ _ _ _ _).map _) _ _ _ _
theorem early_tidy (w : World G) (s : State G) (c : ℕ) (a : PrepRun G) (q) : At o (fun y => Tidy s.runs.length s y.2) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure (.refl _)
  | send m k => exact at_pure (.refl _)
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure (.refl _)
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.2 = s) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      · exact at_pure rfl
      · exact at_map (at_map (at_pure rfl))
    · obtain rfl : s' = s := u
      exact at_map (enter_tidy _ _)
/-- A move other than a reply after the commit point touches a new run alone. -/
theorem other_tidy (x : Move G) {y} (d : Does o x z y z') (n : ∀ c r p, x ≠ .online (.next c r p)) : Tidy z.2.runs.length z.2 z'.2 := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_at (U := fun r => Tidy s.runs.length s r.2) d (at_pure (.refl _))
  | abort e =>
    refine does_at (U := fun r => Tidy s.runs.length s r.2) d ?_
    rw [answer_stop]
    cases w.runs[e]? <;> exact at_pure (.refl _)
  | start j t =>
    refine does_at (U := fun r => Tidy s.runs.length s r.2) d ?_
    rw [answer_start]
    refine at_then o (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
    cases u
    split_ifs <;> exact at_pure (.refl _)
  | reply e r p =>
    refine does_at (U := fun r => Tidy s.runs.length s r.2) d ?_
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact at_pure (.refl _)
    rcases ha : w.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure (.refl _)
    rw [answer_reply _ _ _ ha hh]
    refine at_then o (P := fun y => y.2 = s) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure rfl
      · dsimp only; split_ifs
        exacts [at_pure rfl, at_map (at_map (at_any fun _ => rfl))]
    obtain rfl : s₁ = s := u
    refine at_then o (P := fun y => y.2 = s₁) ?_ fun dv s₂ u => ?_
    · split_ifs
      exacts [at_map (at_any fun _ => rfl), at_pure rfl]
    obtain rfl : s₂ = s₁ := u
    exact early_tidy _ _ _ _ _
  | online x =>
    refine (does_after (U := fun r => Tidy s.runs.length s r.2) d ?_).2
    cases x with
    | ora => exact at_map (at_any fun _ => .refl _)
    | look => exact at_pure (.refl _)
    | next e r p => exact (n _ _ _ rfl).elim
    | sign e ts m =>
      rcases ha : s.runs[e]? with _ | a
      · simp only [State.answer, ha]; exact at_pure (.refl _)
      rcases hr : a.result with _ | _ | pool <;> simp only [State.answer, ha, hr]
      · exact at_pure (.refl _)
      · exact at_pure (.refl _)
      split_ifs
      all_goals first | exact at_pure (.refl _) | refine added_tidy ((strict_signing _ _ _ _ _).map _) s _ rfl rfl List.length_set (fun k => ?_) rfl rfl
      all_goals
        by_cases u : e = k
        · subst u; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, face, ha]; rfl
        · rw [List.getElem?_set_ne u]; rfl
theorem take_cases (a : OnlineRun G) (tags r p) {k m b} (w : a.wait = some k) (hd : a.log.head? = some (m, b)) :
    m.lists = true ∧ a.take tags (fun _ => False) r p = some (.inl .quiet) ∨ (∃ j, a.take tags (fun _ => False) r p = some (.inl (.complaint j))) ∨
      ∃ l, a.take tags (fun _ => False) r p = some (.inr (k r l)) := by
  simp only [Run.take, w, hd, Option.bind_eq_bind, Option.bind_some]
  generalize (if m.spread = true then p.received false else r.list) = l
  split_ifs with u
  · exact .inl ⟨u.1, rfl⟩
  · generalize Finset.min (α := Party G) _ = x
    cases x
    exacts [.inr (.inr ⟨_, rfl⟩), .inr (.inl ⟨_, rfl⟩)]
/-- A reply after the commit point. An armed run complains, or it reports and stays quiet. -/
theorem next_tidy {c r p y} (d : Does o (.online (.next c r p)) z y z') :
    ((∀ f ∈ face z.2 c, Loose f) → Tidy c z.2 z'.2) ∧ ∀ key, (∃ f ∈ face z.2 c, Armed key f) → (∀ k ≠ c, face z'.2 k = face z.2 k) ∧
      z'.2.stored = z.2.stored ∧ (∀ f ∈ face z'.2 c, Loose f) ∧
      (y ≠ Response.quiet ∧ z'.2.reports = z.2.reports ∨ y = Response.quiet ∧ ∃ j, z'.2.reports = (j, key) :: z.2.reports) := by
  obtain ⟨w, s⟩ := z
  rcases ha : s.runs[c]? with _ | a
  · have := (does_after (U := fun r => r.2 = s) d (by simp only [State.answer, ha]; exact at_pure rfl)).2
    exact ⟨fun u => by rw [show z'.2 = s from this]; exact ⟨fun _ _ => rfl, rfl, .inl ⟨rfl, u⟩⟩, fun key ⟨f, m, _⟩ => by simp [face, ha] at m⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  let s₁ : State G := { s with runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none } }
  have f₁ : ∀ f ∈ face s₁ c, f.1 = none := fun f m => by simp [face, s₁, lt] at m; rw [← m]
  have l₁ : ∀ f ∈ face s₁ c, Loose f := fun f m k u => by rw [f₁ f m] at u; cases u
  refine ⟨fun u => (does_after (U := fun r => Tidy c s r.2) d ?_).2, fun key ⟨f, m, e, k, wk, rp⟩ => ?_⟩
  · rcases hy : a.take s.tags (fun _ => False) r p with _ | y | q <;> simp only [State.answer, ha, hy]
    · exact at_pure ⟨fun _ _ => rfl, rfl, .inl ⟨rfl, u⟩⟩
    · exact at_pure ⟨fun k n => face_set s c _ k rfl n, rfl, .inl ⟨rfl, l₁⟩⟩
    have : Strict q := by
      rcases hk : a.wait with _ | k
      · simp [Run.take, hk] at hy
      rcases hd : a.log.head? with _ | ⟨m, b⟩
      · simp [Run.take, hk, hd] at hy
      rcases take_cases a s.tags r p hk hd with ⟨-, e⟩ | ⟨_, e⟩ | ⟨l, e⟩ <;> cases e.symm.trans hy
      exact u _ (by simp only [face, ha]; rfl) k hk _ _
    exact (settle_tidy c this s₁ f₁).mono fun y t => ⟨fun k n => (t.1 k n).trans (face_set s c _ k rfl n), t.2⟩
  · simp only [face, ha, Option.map_some, Option.mem_def, Option.some.injEq] at m; subst m
    obtain ⟨⟨m, b⟩, hd, ls⟩ := Option.map_eq_some_iff.1 e
    refine (does_after (U := fun r => (∀ k ≠ c, face r.2 k = face s k) ∧ r.2.stored = s.stored ∧ (∀ f ∈ face r.2 c, Loose f) ∧
      (r.1 ≠ Response.quiet ∧ r.2.reports = s.reports ∨ r.1 = Response.quiet ∧ ∃ j, r.2.reports = (j, key) :: s.reports)) d ?_).2
    have tk : (∃ j, a.take s.tags (fun _ => False) r p = some (.inl (.complaint j))) ∨ ∃ l, a.take s.tags (fun _ => False) r p = some (.inr (k r l)) := by
      exact (take_cases a s.tags r p wk hd).resolve_left fun v => by rw [show m.lists = false from ls] at v; cases v.1
    rcases tk with ⟨j, hy⟩ | ⟨l, hy⟩ <;> simp only [State.answer, ha, hy]
    · exact at_pure ⟨fun k n => face_set s c _ k rfl n, rfl, l₁, .inl ⟨nofun, rfl⟩⟩
    obtain ⟨b', e'⟩ := rp r l
    rw [e', Sum.elim_inr, State.settle.eq_def]
    simp only [List.getElem?_set_self lt, Option.elim_some]
    refine at_pure ⟨fun k n => ?_, rfl, fun f m k u => ?_, .inr ⟨rfl, _, rfl⟩⟩
    · simp only [face, List.getElem?_modify_ne _ _ n.symm, List.getElem?_set_ne n.symm]
    · simp [face, lt] at m; rw [← m] at u; cases u

/-! ## The driver -/
def target (n : ℕ) : Move G → ℕ | .online (.next c ..) => c | _ => n
def hushed : (x : Move G) → x.Reply → Bool
  | .online (.next ..), y => (y matches Response.quiet)
  | _, _ => false
def arming (key : KeyInfo) (c : ℕ) (armed : List ℕ) (l l' : List (Party G × KeyInfo)) : List ℕ :=
  (if l'.length = l.length + 1 ∧ l'.head?.map (·.2) = some key then [c] else []) ++ armed.filter (· ≠ c)
/-- Makes the moves l, and says whether a run that had just stored the key gave a quiet answer. -/
def telling (key : KeyInfo) : List (Move G) → List ℕ → Bool → Sessions.Moves G Bool
  | [], _, b => .ret b
  | x :: l, armed, b => .ask (.online .look) fun v => .ask x fun y => .ask (.online .look) fun v' =>
      telling key l (arming key (target v.2.1.length x) armed v.2.2 v'.2.2) (b || (target v.2.1.length x ∈ armed && hushed x y))
structure Watch (key : KeyInfo) (armed : List ℕ) (b : Bool) (s : State G) : Prop where
  runs : ∀ c, ∀ f ∈ face s c, Loose f ∧ c ∉ armed ∨ ∃ k, Armed k f ∧ (k = key ↔ c ∈ armed)
  known : ∀ c ∈ armed, (face s c).isSome
  told : b ↔ ∃ j, (j, key) ∈ s.reports
theorem Watch.tidy {armed b c s'} (h : Watch key armed b s) (t : Tidy c s s') : Watch key (arming key c armed (keys s) (keys s')) b s' := by
  have mem {k} (n : k ≠ c) : k ∈ arming key c armed (keys s) (keys s') ↔ k ∈ armed := by unfold arming; split_ifs <;> simp [n]
  refine ⟨fun k f m => ?_, fun k m => ?_, t.2.1 ▸ h.told⟩
  · by_cases n : k = c
    swap; · rw [mem n]; exact h.runs k f (t.1 k n ▸ m)
    subst n
    rcases t.2.2 with ⟨e, u⟩ | ⟨j, k', v, e, f', m', u⟩
    · exact .inl ⟨u f m, by simp [arming, keys, e]⟩
    · cases m.symm.trans m'
      exact .inr ⟨k', u, by simp [arming, keys, e]⟩
  · by_cases n : k = c
    swap; · rw [t.1 k n]; exact h.known k ((mem n).1 m)
    subst n
    rcases t.2.2 with ⟨e, u⟩ | ⟨j, k', v, e, f', m', u⟩
    · simp [arming, keys, e] at m
    · rw [m']; rfl
theorem Watch.step {armed b} (h : Watch key armed b z.2) (x : Move G) {y} (d : Does o x z y z') : let c := target z.2.runs.length x
    Watch key (arming key c armed (keys z.2) (keys z'.2)) (b || (c ∈ armed && hushed x y)) z'.2 := by
  intro c
  by_cases n : ∃ e r p, x = .online (.next e r p)
  swap
  · have e : c = z.2.runs.length := by
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (n ⟨_, _, _, rfl⟩).elim
    have : hushed x y = false := by
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (n ⟨_, _, _, rfl⟩).elim
    rw [this, Bool.and_false, Bool.or_false, e]
    exact h.tidy (other_tidy x d fun e r p u => n ⟨e, r, p, u⟩)
  obtain ⟨e, r, p, rfl⟩ := n
  obtain ⟨loose, armd⟩ := next_tidy d
  by_cases u : ∀ f ∈ face z.2 e, Loose f ∧ e ∉ armed
  · have : e ∉ armed := fun m => let ⟨f, v⟩ := Option.isSome_iff_exists.1 (h.known e m); (u f v).2 m
    rw [show decide (c ∈ armed) = false from decide_eq_false this, Bool.false_and, Bool.or_false]
    exact h.tidy (loose fun f m => (u f m).1)
  obtain ⟨f, m, k, ak, same⟩ : ∃ f ∈ face z.2 e, ∃ k, Armed k f ∧ (k = key ↔ e ∈ armed) := by
    by_contra v
    exact u fun f m => (h.runs e f m).resolve_right fun w => v ⟨f, m, w⟩
  obtain ⟨off, st, ls, out⟩ := armd k ⟨f, m, ak⟩
  have mem {k} : k ∈ arming key c armed (keys z.2) (keys z'.2) ↔ k ∈ armed ∧ k ≠ e := by simp [arming, keys, st, c, target]
  refine ⟨fun k' f' m' => ?_, fun k' m' => by rw [off k' (mem.1 m').2]; exact h.known k' (mem.1 m').1, ?_⟩
  · by_cases n : k' = e
    · subst n; exact .inl ⟨ls f' m', fun v => (mem.1 v).2 rfl⟩
    · rw [mem, and_iff_left n]; exact h.runs k' f' (off k' n ▸ m')
  · rcases out with ⟨q, rp⟩ | ⟨rfl, j, rp⟩
    · have : hushed (.online (.next e r p)) y = false := by cases y <;> first | rfl | exact (q rfl).elim
      rw [this, Bool.and_false, Bool.or_false, rp]; exact h.told
    · simp only [rp, hushed, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, h.told, List.mem_cons, Prod.mk.injEq, c, target, ← same]
      exact ⟨fun v => v.elim (fun ⟨i, w⟩ => ⟨i, .inr w⟩) fun w => ⟨j, .inl ⟨rfl, w.symm⟩⟩, fun ⟨i, w⟩ => w.elim (fun w => .inr w.2.symm) fun w => .inl ⟨i, w⟩⟩
theorem watch_init : Watch key [] false (GameState.init (G := G)).2 := ⟨fun c f m => by simp [face, GameState.init] at m, nofun, by simp [GameState.init]⟩
theorem telling_cons (x : Move G) (l armed b) (z : GameState G) : (telling key (x :: l) armed b).serve Sessions.core z = Sessions.core x z >>= fun r =>
    (telling key l (arming key (target z.2.runs.length x) armed (keys z.2) (keys r.2.2)) (b || (target z.2.runs.length x ∈ armed && hushed x r.1))).serve Sessions.core r.2 := by
  show Sessions.core x z >>= _ = _
  simp only [List.length_map]; rfl
theorem telling_sound (l : List (Move G)) {armed b} (h : Watch key armed b z.2) :
    At o (fun r => r.1 ↔ ∃ j, (j, key) ∈ r.2.2.reports) ((telling key l armed b).serve Sessions.core z) := by
  induction l generalizing armed b z with
  | nil => exact at_pure h.told
  | cons x l ih => rw [telling_cons]; exact at_bind (at_self _) fun r m => ih (h.step x (y := r.1) (z' := r.2) m)
theorem telling_path (l : List (Move G)) (armed b) (m : ((), z') ∈ (fixed o ((drive l).serve Sessions.core z)).support) :
    ∃ b', (b', z') ∈ (fixed o ((telling key l armed b).serve Sessions.core z)).support := by
  induction l generalizing armed b z with
  | nil => cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨b, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | cons x l ih =>
    obtain ⟨r, u, v⟩ := (PMF.mem_support_bind_iff ..).1 ((Hop.fixed_bind ..) ▸ m)
    obtain ⟨b', w⟩ := ih _ _ v
    exact ⟨b', by rw [telling_cons, Hop.fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨r, u, w⟩⟩
theorem telling_calls (c : Move G → Bool) (k : ℕ) (h : (c (.online .look)).toNat ≤ k) (l : List (Move G)) (armed b) :
    Law.Calls c (telling key l armed b) (l.countP c + 2 * k * l.length) := by
  induction l generalizing armed b with
  | nil => trivial
  | cons x l ih =>
    rw [List.countP_cons, List.length_cons, Nat.mul_succ]
    have e : (if c x = true then 1 else 0) = (c x).toNat := by cases c x <;> rfl
    rw [e]
    exact ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => Law.calls_mono (ih _ _) (by omega)⟩⟩⟩
/-- The set-up that makes the moves l and keeps the key if it was reported. -/
def watching (key : KeyInfo) (l : List (Move G)) : Sessions.Driver G Unit :=
  ((fun b => ((), fun k => decide (k = key) && b)) <$> telling key l [] false : Sessions.Moves _ _)
theorem told_sound {D : Form G Unit} {l} (e : D.driver = watching key l) : Reported D := fun o y m x _ u => by
  rw [e, watching, Common.serve_map, Hop.fixed_map] at m
  obtain ⟨r, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at u
  exact u.1 ▸ (telling_sound l watch_init r v).1 u.2
theorem told_path {l : List (Move G)} (m : ((), z') ∈ (fixed o ((drive l).serve Sessions.core GameState.init)).support) (h : ∃ j, (j, key) ∈ z'.2.reports) :
    (((), fun k => decide (k = key)), z') ∈ (fixed o ((watching key l).serve Sessions.core GameState.init)).support := by
  obtain ⟨b, v⟩ := telling_path (key := key) l [] false m
  obtain rfl : b = true := (telling_sound l watch_init _ v).2 h
  rw [watching, Common.serve_map, Hop.fixed_map]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, v, by simp⟩
end MoulinMajority.Sealed.Identify
