import LargeRobust.Proof.Sound

/-! # A kit shows one value, and points are tested after it; parts (a) and (b) of the lemma on votes -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fit)
open LargeTables (Profile Listing Long)
open OutsideTables (After Runs anyReply anyReply_mono runs_any)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {α σ : Type}

theorem kit_mem {l : Listing p} (h : l.positions.length = 1) : .kit (head l).kit ∈ all l := by simp [all_eq h]
theorem attempt_mem {l : Listing p} (h : l.positions.length = 1) : .attempt (head l).attempt ∈ all l := by simp [all_eq h]
namespace Book
variable {B B' : Book W} {v v' : View W} {j : p.Party}
/-- The value on this view has been asked for. -/
def Showed (B : Book W) (v : View W) : Prop := v ∈ B.opened ∨ ∃ n r y, B.records n = some r ∧ r.numbered = some (v, y)
theorem Keyed.showed {n} (h : B.Keyed n v) : B.Showed v := h.imp_right fun ⟨r, a, y, b, c, _⟩ => ⟨n, r, y.2, a, c ▸ b⟩
namespace Sound
variable (h : B.Sound C) (ok : Bounded W C C')
include h ok
theorem showed_sized (a : B.Showed v) : B.Sized v.list :=
  a.elim (fun a => (h.quorum_sized ok (h.opened v a).1).1) fun ⟨n, r, _, b, c⟩ => ((h.records n r b).numbered _ c).1 ▸ (h.records n r b).sized
theorem showed_one (a : B.Showed v) (b : B.Showed v') (s : Shares v.list v'.list) : v' = v := by
  have mixed {v v' : View W} (a : v ∈ B.opened) (b : ∃ n r y, B.records n = some r ∧ r.numbered = some (v', y)) (s : Shares v.list v'.list) : v' = v := by
    obtain ⟨n, r, y, b, c⟩ := b
    obtain ⟨x₁, x₂, x₃, -, x₅⟩ := (h.records n r b).numbered _ c
    exact h.opened_numbered ok (h.opened v a).1 (h.opened v a).2 (x₁.trans (h.burn_list ok (h.opened v a).1 b (x₁ ▸ s))) x₂ x₃ x₅
  rcases a with a | a <;> rcases b with b | b
  · exact h.one_burn ok (h.opened v a).1 (h.opened v' b).1 s
  · exact mixed a b s
  · exact (mixed b a s.symm).symm
  · obtain ⟨n, r, y, a, c⟩ := a; obtain ⟨n', r', y', b, d⟩ := b
    have F := h.records n r a; have F' := h.records n' r' b
    have e := h.one_list ok F.complete F.sized.card b ((F.numbered _ c).1 ▸ (F'.numbered _ d).1 ▸ s)
    obtain rfl : n = n' := by rw [← F.coin, ← F'.coin, e]
    cases a.symm.trans b; cases c.symm.trans d; rfl
theorem showed_kit (a : B.Showed v) (b : B.Showed v') (e : v.kit = v'.kit) : v' = v :=
  h.showed_one ok a b ⟨_, kit_mem (h.showed_sized ok a).one, (show (head v.list).kit = (head v'.list).kit from e) ▸ kit_mem (h.showed_sized ok b).one⟩
theorem showed_up (q : Next C B B') (a : B.Showed v) : B'.Showed v := a.imp (q.grows.opened ·) fun ⟨n, _, y, b, c⟩ =>
  let ⟨r', e, le⟩ := h.records_up ok q b; ⟨n, r', y, e, le.numbered _ c⟩
theorem joined_showed {G c P} (a : B.Joined C j v G c P) : B.Showed v.second := by
  obtain ⟨i, b⟩ := honest_one ok.few a.votes.1
  obtain ⟨i', e⟩ := h.first i v (a.votes.2 i b) (by simp [a.poly])
  exact (h.keyed i' v e (by simp [a.poly])).showed
end Sound
/-- The pairs of an attempt and a challenge on which kits have shown values. -/
structure Valued (B : Book W) (s : Name → Option (Name × Chal)) : Prop where
  source : ∀ κ a c, s κ = some (a, c) → ∃ v, B.Showed v ∧ v.kit = κ ∧ v.attempt = a ∧ v.chal = some c
  sink : ∀ v c, B.Showed v → v.chal = some c → s v.kit = some (v.attempt, c)
variable {s : Name → Option (Name × Chal)}
theorem Valued.same (h : Valued B s) (e : ∀ v, v.chal ≠ none → (B'.Showed v ↔ B.Showed v)) : Valued B' s :=
  ⟨fun κ a c z => let ⟨v, x, y⟩ := h.source κ a c z; ⟨v, (e v (by simp [y.2.2])).2 x, y⟩, fun v c x y => h.sink v c ((e v (by simp [y])).1 x) y⟩
theorem Valued.show (h : Valued B s) (hs : B'.Sound C) (ok : Bounded W C C') {c} (hc : v.chal = some c) (e : ∀ u, B'.Showed u ↔ u = v ∨ B.Showed u) :
    (∀ y ∈ s v.kit, y = (v.attempt, c)) ∧ Valued B' (update s v.kit (some (v.attempt, c))) := by
  have one {u} (a : B.Showed u) (b : u.kit = v.kit) : u = v := hs.showed_kit ok ((e v).2 (.inl rfl)) ((e u).2 (.inr a)) b.symm
  refine ⟨fun y z => ?_, fun κ a c' z => ?_, fun u c' x y => ?_⟩
  · obtain ⟨u, x₁, x₂, x₃, x₄⟩ := h.source _ y.1 y.2 z
    obtain rfl := one x₁ x₂
    exact Prod.ext x₃.symm (Option.some.inj (x₄.symm.trans hc))
  · rw [update_apply] at z; split_ifs at z with w
    · cases z; exact ⟨v, (e v).2 (.inl rfl), w.symm, rfl, hc⟩
    · obtain ⟨u, x, y⟩ := h.source κ a c' z; exact ⟨u, (e u).2 (.inr x), y⟩
  · rw [update_apply]; split_ifs with w
    · obtain rfl : u = v := ((e u).1 x).elim id (one · w)
      rw [Option.some.inj (y.symm.trans hc)]
    · exact h.sink u c' (((e u).1 x).resolve_left fun z => w (z ▸ rfl)) y
theorem Quiet.rest (q : Quiet C B B') : B'.records = B.records ∧ B'.opened = B.opened ∧ B'.made = B.made ∧ B'.committed = B.committed ∧ B'.tries = B.tries ∧
    B'.key = B.key ∧ B'.told = B.told ∧ B'.signed = B.signed := by cases q <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem showed_congr (a : B'.records = B.records) (b : B'.opened = B.opened) : B'.Showed v ↔ B.Showed v := by simp only [Showed, a, b]
theorem showed_note {n r} {r' : Record W} {B₀ : Book W} (a : B₀.records = B.records) (b : B₀.opened = B.opened) (hr : B.records n = r) (c : r'.list.coin = n)
    (u : View W) : (B₀.note r').Showed u ↔ (∃ y, r'.numbered = some (u, y)) ∨ u ∈ B.opened ∨ ∃ m x y, m ≠ n ∧ B.records m = some x ∧ x.numbered = some (u, y) := by
  simp only [Showed, note_records, c, a, show (B₀.note r').opened = B.opened from b]
  constructor
  · rintro (z | ⟨m, x, y, z, w⟩)
    · exact .inr (.inl z)
    · split_ifs at z with e
      · cases z; exact .inl ⟨y, w⟩
      · exact .inr (.inr ⟨m, x, y, e, z, w⟩)
  · rintro (⟨y, z⟩ | z | ⟨m, x, y, e, z, w⟩)
    exacts [.inr ⟨n, r', y, if_pos rfl, z⟩, .inl z, .inr ⟨m, x, y, (if_neg e).trans z, w⟩]
theorem showed_split {n r} (hr : B.records n = r) (u : View W) : B.Showed u ↔
    (∃ x ∈ r, ∃ y, x.numbered = some (u, y)) ∨ u ∈ B.opened ∨ ∃ m x y, m ≠ n ∧ B.records m = some x ∧ x.numbered = some (u, y) := by
  constructor
  · rintro (z | ⟨m, x, y, z, w⟩)
    · exact .inr (.inl z)
    · by_cases e : m = n
      exacts [.inl ⟨x, hr ▸ e ▸ z, y, w⟩, .inr (.inr ⟨m, x, y, e, z, w⟩)]
  · rintro (⟨x, z, y, w⟩ | z | ⟨m, x, y, -, z, w⟩)
    exacts [.inr ⟨n, x, y, hr.trans z, w⟩, .inl z, .inr ⟨m, x, y, z, w⟩]
theorem showed_complete {l t} (un : B.records l.coin = none) (u : View W) : (B.completed j l t).Showed u ↔ B.Showed u :=
  (showed_note (B := B) (B₀ := B.listed j l) (r' := { list := l, toss := t }) rfl rfl un rfl u).trans (by simp [showed_split un u])
theorem showed_numbered {n r t y} (hr : B.records n = some r) (c : r.list.coin = n) (un : r.numbered = none) (u : View W) :
    (B.numbered j v r t y).Showed u ↔ u = v ∨ B.Showed u :=
  (showed_note (B := B) (B₀ := B.send j v) (r' := { r with numbered := some (v, y), live := t = r.toss ∧ v ∉ B.opened }) rfl rfl hr c u).trans (by simp [showed_split hr u, un, eq_comm])
theorem showed_ask {n r b} (hr : B.records n = some r) (c : r.list.coin = n) (u : View W) : (B.note { r with passed := b }).Showed u ↔ B.Showed u :=
  (showed_note (B := B) (r' := { r with passed := b }) rfl rfl hr c u).trans (by simp [showed_split hr u])
theorem showed_opens (u : View W) : ({ B with opened := insert v B.opened } : Book W).Showed u ↔ u = v ∨ B.Showed u := by simp [Showed, or_assoc]
end Book
open Book
attribute [local irreducible] pick sampleInBall w1Encode MoulinTables.firstAdmitted

theorem runs_and' {Z : Type} {V : Z → Type} {w : After V σ} (m : w.Mono) {Φ : α → σ → Prop} {P : α → Prop} {c : Prog Z V α} {s} (h : Runs w Φ c s) (l : Leaves P c) :
    Runs w (fun a s => P a ∧ Φ a s) c s := (runs_and m h l).mono m fun _ _ => And.symm
theorem leaves_imp {Z : Type} {V : Z → Type} {P P' : α → Prop} {c : Prog Z V α} (h : Leaves P c) (e : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
/-- A relation between the book and the state of a host that each call keeps holds at the end. -/
theorem around_runs (ok : Bounded W C C') {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) σ} (m : w.Mono) (L : Book W → σ → Prop)
    (hash' : ∀ x B s, L B s → w (.inl x) s fun _ s => L B s) (asks : ∀ B s, B.Sound C → L B s → Asks C C' Q w L B s) (A : Adversary W α) {s} (first : L {} s) :
    Runs w (fun r s => r.2.Sound C ∧ L r.2 s) (around C C' Q A) s := by
  unfold around
  suffices ∀ (B : Book W) s, B.Sound C → L B s → Runs w (fun r s => r.2.Sound C ∧ L r.2 s) (A.serve _ B) s from this _ _ .first' first
  induction A with
  | ret a => exact fun _ _ a b => ⟨a, b⟩
  | draw q k ih => exact fun B s a b x => ih x B s a b
  | ask x k ih =>
    intro B s a b
    rcases x with x | x
    · exact m _ _ _ _ (fun r s z => ih r B s a z) (hash' x B s b)
    · refine Runs.bind m (Runs.bind m ((runs_and' m ((asks B s a b).call m (x := x)) (leaves_imp (step_next x B) fun _ => a.next ok)).mono m fun r s z => ?_))
      exact ih r r.2 s z.1 z.2
theorem around_sound (ok : Bounded W C C') (A : Adversary W α) : Leaves (fun r => r.2.Sound C) (around C C' Q A) :=
  Runs.leaves ((around_runs ok anyReply_mono (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ =>
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => (runs_any _).mono anyReply_mono fun _ _ _ _ => ⟨fun _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
      fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩,
      fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩) A trivial).mono anyReply_mono fun _ _ => And.left)

def shows (W : Wires p) : After (Two (fun _ : Bytes => Out) (Ask.Reply (W := W))) (Name → Option (Name × Chal))
  | .inr (.number a κ c _), s, Φ => (∀ y ∈ s κ, y = (a, c)) ∧ ∀ r, Φ r (update s κ (some (a, c)))
  | .inr (.onP _ a κ c ..), s, Φ => s κ = some (a, c) ∧ ∀ r, Φ r s
  | _, s, Φ => ∀ r, Φ r s
theorem shows_mono : (shows W).Mono := by
  rintro (x | x) s Φ Φ' h a
  · exact fun r => h _ _ (a r)
  · cases x <;> first | exact fun r => h _ _ (a r) | exact ⟨a.1, fun r => h _ _ (a.2 r)⟩
theorem tested_of {Φ} {c : Code W α} {s} (h : Runs (shows W) Φ c s) : Tested c s := by
  induction c generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · cases x <;> first | exact fun r => ih r (h r) | exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem testsShown : TestsShown := fun p W C C' Q α A ok => tested_of <| around_runs ok shows_mono Valued (fun _ _ _ h _ => h) (fun B s hs h => by
  have same {B' : Book W} (a : B'.records = B.records) (b : B'.opened = B.opened) : Valued B' s := h.same fun _ _ => showed_congr a b
  have ite {t : Prop} {B' : Book W} (a : B'.records = B.records) (b : B'.opened = B.opened) : Valued (if t then B' else B) s := by split_ifs; exacts [same a b, h]
  refine ⟨fun _ q => same q.rest.1 q.rest.2.1, fun _ _ => same rfl rfl, fun _ _ _ => same rfl rfl, fun _ _ _ => same rfl rfl, fun _ _ _ => same rfl rfl,
    fun _ _ _ _ _ _ => same rfl rfl, fun _ _ _ _ => h, fun j l a b _ => h.same fun u _ => showed_complete (hs.untossed ok a b) u, fun k j n v t _ a => ?_,
    fun j n v c P a _ => ⟨h.sink v c a.keyed.showed a.chal, fun _ => ite rfl rfl⟩, fun n r y c a _ _ _ _ _ => h.same fun u _ => showed_ask a (hs.records n r a).coin u,
    fun j v G c P a _ => ⟨h.sink v.second c (hs.joined_showed ok a) a.chal, fun _ => ite rfl rfl⟩, fun j v G a b c _ => ⟨fun d => h.same fun u e => ?_, fun c' d => ?_⟩,
    fun _ _ _ _ _ _ _ => same rfl rfl, fun _ _ _ _ _ => ite rfl rfl, fun _ _ _ _ _ _ _ => same rfl rfl, fun _ _ _ _ _ => same rfl rfl⟩
  · refine pick_runs shows_mono (fun _ _ => True) (fun _ _ _ a r => a r trivial) fun _ _ _ _ _ _ _ _ fit => ⟨fun _ => same rfl rfl, fun r c e hr ag => ?_⟩
    rw [e] at fit ag ⊢
    have z (y) := h.show (v := v.tossed t (some c)) (hs.next ok (.numbered (y := y) a (fit c rfl) hr ag)) ok rfl
      (showed_numbered hr (hs.records n r hr).coin (hs.aligned ok a hr ag).2)
    exact ⟨(z 0).1, fun y => (z y).2⟩
  · exact (showed_opens u).trans (or_iff_right fun z => e (z ▸ d))
  · have z := h.show (hs.next ok (.opens a b c)) ok d showed_opens
    exact ⟨z.1, fun _ => z.2⟩) A ⟨nofun, by simp [Showed]⟩

theorem sound_end (ok : Bounded W C C') (A : Adversary W α) (H : Bytes → Out) (key : Key) :
    ∀ e ∈ (fixed H ((around C C' Q A).serve (keeper key) {})).support, e.1.2.Sound C := by
  have (c : Code W (α × Book W)) (l : Leaves (fun r => r.2.Sound C) c) (V) : Leaves (fun e => e.1.2.Sound C) (c.serve (keeper key) V) := by
    induction c generalizing V with
    | ret a => exact l
    | draw q k ih => exact fun b => ih b (l b) V
    | ask x k ih =>
      rcases x with x | x
      exacts [fun r => ih r (l r) V, fun r => ih r.1 (l r.1) r.2]
  intro e he
  rw [fixed_eq_lawWith] at he
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
  exact lawWith_leaves (this _ (around_sound ok A) _) _ r hr
theorem oneBurn : OneBurn := fun _ _ _ _ _ _ A H key ok e he v q =>
  have h := sound_end ok A H key e he; ⟨fun _ q' => h.one_burn ok q q', fun _ _ hr => h.burn_list ok q hr⟩
theorem noRelease : NoRelease := fun _ _ _ _ _ _ A H key ok e he _ q w _ a b => (sound_end ok A H key e he).no_release ok q w a b

end LargeRobust
