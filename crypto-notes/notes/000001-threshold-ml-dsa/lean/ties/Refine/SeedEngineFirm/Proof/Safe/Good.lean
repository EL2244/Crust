import Refine.SeedEngineFirm.Proof.Safe.Reply
/-! # Firm parties: the invariant -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me σ : ℕ} {m m' : Mem}

/-- The wire was given before test c, or shown by reply d, or drawn at the start. -/
def Due (P : Plan) (c d w : ℕ) : Prop :=
  (node P w).op = .Given ∧ (node P w).ready.val < c ∨ (node P w).op = .Shown ∧ (node P w).ready.val ≤ d ∨ Early P w
/-- A star that was kept in the first s messages, on wires that stay. -/
def StarAt (P : Plan) (s : ℕ) (x : ℕ → Vec) (e : (ℕ × ℕ) × Vec) : Prop := ∃ n count, StarOk P (.Z n) count e.1.1 e.1.2 ∧
  (∀ w ∈ [e.1.1, e.1.2], Free P w ∧ ¬ IsDrawn P w ∧ IsZ P w ∧ (node P w).ready.val < s) ∧ e.2 = starred (.Z n) count (x e.1.1) (x e.1.2)
theorem StarAt.keep {s s' x x' e} (h : StarAt P s x e) (le : s ≤ s')
    (same : ∀ w, Free P w → ¬ IsDrawn P w → IsZ P w → (node P w).ready.val < s → x' w = x w) : StarAt P s' x' e := by
  obtain ⟨n, c, a, b, e⟩ := h
  refine ⟨n, c, a, fun w hw => ⟨(b w hw).1, (b w hw).2.1, (b w hw).2.2.1, (b w hw).2.2.2.trans_le le⟩, ?_⟩
  have s (w) (hw) := same w (b w hw).1 (b w hw).2.1 (b w hw).2.2.1 (b w hw).2.2.2
  rw [s _ (by simp), s _ (by simp), e]
/-- What is there after d replies, c tests and s messages. -/
structure Mems (P : Plan) (me : ℕ) (m : Mem) (d c s : ℕ) : Prop where
  points : ∀ w < P.nodes.val.length, Left P d w → Due P c d w → (m.points w).There
  values : P.run = false → ∀ w < P.nodes.val.length, Left P d w → Due P c s w → Knows P w me → (m.values w).There
  publics : ∀ p < P.steps.val.length, (step P p).round.val ≤ d → ∀ u ∈ (step P p).public, (m.publics u.val).There
  shaped : Shaped P m
  stars : ∀ a ∈ m.stars, StarAt P s m.points a
  few : m.stars.length ≤ s * 2 ^ 33
/-- The sums of bits are formed, or wait for a round from c on. -/
def Waits (P : Plan) (me : ℕ) (m : Mem) (wait : List (List ℕ)) (d c : ℕ) : Prop :=
  (∀ l ∈ wait, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) ∧ ∀ w < P.nodes.val.length, Local (node P w).op → Left P d w →
    Formed P me m w ∨ c ≤ max (node P w).ready.val d ∧ w ∈ wait[max (node P w).ready.val d]!
/-- The state of the link after d replies and c tests. -/
structure Links (P : Plan) (o : Option Linked) (d c : ℕ) : Prop where
  there : o.isSome → P.link.isSome
  early : ∀ y ∈ o, ∀ l ∈ P.link, d ≤ l.after.val → y.weights = []
  weights : ∀ y ∈ o, ∀ l ∈ P.link, l.after.val + 1 ≤ d → y.weights.length = P.ties.val.length
  before : ∀ y ∈ o, ∀ l ∈ P.link, c ≤ l.after.val + 3 → y.coin = none
  coin : ∀ y ∈ o, ∀ l ∈ P.link, c = l.after.val + 4 → y.coin.isSome
theorem links_none (d c : ℕ) : Links P none d c := ⟨nofun, nofun, nofun, nofun, nofun⟩
def key (a : Work) : ℕ × ℕ := (a.check, a.ring)
def IsRing (P : Plan) (z : ℕ × ℕ) : Prop := z.1 < (tallies P).length ∧ z.2 < (ringsOf P z.1).length
/-- The level that the claims of a test have reached after d replies. -/
def levelAt (P : Plan) (d : ℕ) (z : ℕ × ℕ) : ℕ := min (d - (testAt P z.1 z.2).weighed.val) (testAt P z.1 z.2).blocks.val.length
/-- The claims in work are those in In, each once. -/
structure Works (P : Plan) (l : List Work) (d : ℕ) (In : ℕ × ℕ → Prop) : Prop where
  nodup : (l.map key).Nodup
  keys : ∀ z, z ∈ l.map key ↔ IsRing P z ∧ In z
  level : ∀ a ∈ l, a.level = levelAt P d (key a)
/-- Weighed in one of c tests, and not committed in one of s messages. -/
def Open (P : Plan) (c s : ℕ) (z : ℕ × ℕ) : Prop := (testAt P z.1 z.2).weighed.val < c ∧ s < (tallies P)[z.1]!.commit.val
structure At (x : Member) (c s : ℕ) : Prop where
  mems : Mems x.plan x.me x.mem x.done c s
  waits : Waits x.plan x.me x.mem x.waiting x.done c
  links : Links x.plan x.link x.done c
  works : Works x.plan x.works x.done (Open x.plan c s)
  names : x.plan.run = true → ∀ r < x.plan.regions.val.length, (region x.plan r).«name».1.val < x.names.length
  lock : x.plan.run = false → s = 0 → (x.mem.handed (locks x.plan)[(listed (preparers x.plan)).idxOf x.me]!).There
/-- What holds in all states. -/
def Core (x : Party) : Prop := FirmOk x.plan ∧ x.Prepares ∧ x.done ≤ rounds x.plan ∧ x.claims = [] ∧ x.coins = none
/-- Before the pass of Join. -/
def Joins (x : Member) : Prop := x.plan.run = false ∧ x.done = 0 ∧
  x.waiting = (List.range (rounds x.plan + 1)).map (waitsAt x.plan) ∧ x.link = none ∧ x.works = [] ∧ Shaped x.plan x.mem ∧ x.mem.stars = []
/-- After the lock. -/
def Locks (x : Member) : Prop := x.plan.run = false ∧ ∀ j ∈ listed (preparers x.plan), (x.noteOf j).There
/-- The invariant. -/
def Good (x : Member) : Prop := Core x.toParty ∧ (x.stage ≠ .Stopped → (x.phase = .Joining → x.stage = .Joined ∧ Joins x) ∧
  (x.phase = .Locked → Locks x) ∧ (x.phase = .Working → x.stage ≠ .Prepared ∧ (x.stage = .Ready → At x x.done x.done) ∧
    (x.stage = .Sent → x.done < rounds x.plan ∧ At x (x.done + 1) (x.done + 1))))
theorem good_stop {x : Member} (h : Core x.toParty) : Good x.stop := ⟨⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2⟩, fun t => absurd rfl t⟩
theorem good_ends {α : Type} {a : Member.Move α} (h : Core a.2.toParty) (g : ∀ u, a.1 = .ok u → Good a.2) : Good (Member.ends a).2 := by
  obtain ⟨_ | u, x⟩ := a
  · exact good_stop h
  · exact g u rfl
theorem good_idle {x : Member} (h : Core x.toParty) (a : x.phase ≠ .Joining) (b : x.phase ≠ .Locked) (c : x.phase ≠ .Working) : Good x :=
  ⟨h, fun _ => ⟨fun t => absurd t a, fun t => absurd t b, fun t => absurd t c⟩⟩
theorem good_ready {x : Member} (h : Core x.toParty) (p : x.phase = .Working) (s : x.stage = .Ready) (A : At x x.done x.done) : Good x :=
  ⟨h, fun _ => ⟨by simp [p], by simp [p], fun _ => ⟨by simp [s], fun _ => A, by simp [s]⟩⟩⟩
theorem now_eq {x : Member} {p} (h : x.now = p) (n : p ≠ .Stopped) : x.stage ≠ .Stopped ∧ x.phase = p := by
  unfold Member.now at h
  split at h
  exacts [absurd h.symm n, ⟨‹_›, h⟩]
theorem Core.me_lt {x : Party} (h : Core x) : x.me < x.plan.terms.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.1.preparers_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
  rw [show (preparers x.plan).testBit x.me = true from h.2.1] at this
  cases this
theorem Core.listed {x : Party} (h : Core x) : x.me ∈ listed (preparers x.plan) :=
  mem_listed.2 ⟨by have := h.me_lt; have := h.1.n_le; omega, h.2.1⟩

theorem Mems.grows {d c s : ℕ} (h : Mems P me m d c s) (g : Grows P s m m') : Mems P me m' d c s :=
  ⟨fun w a b c => g.points w (h.points w a b c), fun r w a b c k => g.values w (h.values r w a b c k),
    fun p a b u hu => g.publics _ (h.publics p a b u hu), g.shaped h.shaped,
    fun a ha => (h.stars a (g.stars ▸ ha)).keep le_rfl fun w _ => g.still w, g.stars ▸ h.few⟩
theorem Waits.grows {wait d c} (h : Waits P me m wait d c) (g : Grows P σ m m') : Waits P me m' wait d c :=
  ⟨h.1, fun w a b l => (h.2 w a b l).imp_left (·.grows g)⟩
theorem At.grows {x : Member} {c s} (h : At x c s) (g : Grows x.plan s x.mem m) : At { x with mem := m } c s :=
  ⟨h.mems.grows g, h.waits.grows g, h.links, h.works, h.names, fun r t => g.handed _ (h.lock r t)⟩
theorem Works.congr {l d In In'} (h : Works P l d In) (e : ∀ z, IsRing P z → (In z ↔ In' z)) : Works P l d In' :=
  ⟨h.nodup, fun z => (h.keys z).trans (and_congr_right (e z)), h.level⟩
theorem Works.has {l d In} (h : Works P l d In) {a} (ha : a ∈ l) : IsRing P (key a) ∧ In (key a) := (h.keys _).1 (List.mem_map_of_mem ha)
theorem op_cases (P : Plan) (w : ℕ) : (node P w).op = .Given ∨ (node P w).op = .Shown ∨ IsDrawn P w ∨ Local (node P w).op := by
  unfold IsDrawn
  cases (node P w).op <;> simp [Local]
section
variable {wait d c s w} (M : Mems P me m d c s) (A : Waits P me m wait d (d + 1)) (f : Free P w)
include M A f
/-- Once no sum waits in round d, all that stands by then is there. -/
theorem there (r : (node P w).ready.val ≤ d) (g : (node P w).op = .Given → (node P w).ready.val < c) : (m.points w).There := by
  rcases op_cases P w with e | e | e | e
  · exact M.points w f.1 (f.2.1 d) (.inl ⟨e, g e⟩)
  · exact M.points w f.1 (f.2.1 d) (.inr (.inl ⟨e, r⟩))
  · exact M.points w f.1 (f.2.1 d) (.inr (.inr (f.2.2 e)))
  · exact ((A.2 w f.1 e (f.2.1 d)).resolve_right fun c => by omega).1
theorem known (b : P.run = false) (r : (node P w).ready.val < c) (r' : c ≤ d) (r'' : d ≤ s) (k : Knows P w me) : (m.values w).There := by
  rcases op_cases P w with e | e | e | e
  · exact M.values b w f.1 (f.2.1 d) (.inl ⟨e, r⟩) k
  · exact M.values b w f.1 (f.2.1 d) (.inr (.inl ⟨e, by omega⟩)) k
  · exact M.values b w f.1 (f.2.1 d) (.inr (.inr (f.2.2 e))) k
  · exact ((A.2 w f.1 e (f.2.1 d)).resolve_right fun c => by omega).2 k
end
theorem Mems.reply {d c s p : ℕ} (M : Mems P me m d c s) (h : FirmOk P) (hp : p < P.steps.val.length) (t : (step P p).round.val ≤ d) :
    (Check.shownAt P m p).There := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (has_public h hp)
  simpa [Check.shownAt, hu] using M.publics p hp t u hu
theorem Mems.out {d c s p : ℕ} (M : Mems P me m d c s) (h : FirmOk P) (hp : p < P.steps.val.length) (t : (step P p).round.val ≤ d)
    {o : Wire} (ho : (step P p).out = some o) : (m.points o.val).There := by
  obtain ⟨a, ha, rfl⟩ := out_moves (h.steps p hp) ho
  obtain ⟨-, w, e, r, -⟩ := (flows h).wires p hp a ha
  exact M.points _ w.1 ((flows h).left_shown e d) (.inr (.inl ⟨e, r ▸ t⟩))
/-- After all places of round d + 1. -/
theorem Mems.read {d c : ℕ} (M : Mems P me m d c (d + 1)) (h : FirmOk P)
    (r : Read P m m' (Masks P (d + 1)) (Outs P (d + 1)) (Replies P (d + 1))) : Mems P me m' (d + 1) c (d + 1) := by
  have F := flows h
  have no {w} (l : Left P (d + 1) w) : ¬ Masks P (d + 1) w := fun ⟨p, hp, e, a, ha, q⟩ => by have := l p hp a ha q; omega
  refine ⟨fun w hw l du => ?_, fun b w hw l du k => r.values w (no l) (M.values b w hw (l.mono (by omega)) du k), fun p hp t u hu => ?_,
    r.shaped, fun a ha => (M.stars a (r.stars ▸ ha)).keep le_rfl fun w f _ _ lt => r.same w (no (f.2.1 _)) ?_, r.stars ▸ M.few⟩
  · by_cases c : (node P w).op = .Shown ∧ (node P w).ready.val = d + 1
    · obtain ⟨p, hp, a, ha, rfl, -⟩ := F.shown w hw c.1
      exact r.outs _ ⟨p, hp, (F.wires p hp a ha).2.2.2.1 ▸ c.2, a, ha, rfl⟩
    · refine r.points w (no l) (M.points w hw (l.mono (by omega)) (du.imp_right (.imp_left fun du => ⟨du.1, ?_⟩)))
      have := du.2; have : _ ≠ _ := fun t => c ⟨du.1, t⟩; omega
  · by_cases c : (step P p).round.val = d + 1
    · exact r.stored _ ⟨p, hp, c, u, hu, rfl⟩
    · exact r.publics _ (M.publics p hp (by omega) u hu)
  · rintro ⟨p, hp, e, a, ha, rfl⟩
    rw [(F.wires p hp a ha).2.2.2.1] at lt
    omega
theorem Waits.read {wait d B U} (A : Waits P me m wait d (d + 1)) (r : Read P m m' (Masks P (d + 1)) B U) :
    Waits P me m' wait (d + 1) (d + 1) := by
  refine ⟨A.1, fun w hw lo l => (A.2 w hw lo (l.mono (by omega))).imp (fun t => ?_) fun t => ?_⟩
  · have no : ¬ Masks P (d + 1) w := fun ⟨p, hp, e, a, ha, q⟩ => by have := l p hp a ha q; omega
    exact ⟨r.points w no t.1, fun k => r.values w no (t.2 k)⟩
  · rwa [show max (node P w).ready.val (d + 1) = max (node P w).ready.val d by omega]
/-- The masks of the next round are there. -/
theorem masks_there {wait d c s w} (M : Mems P me m d c s) (A : Waits P me m wait d (d + 1)) (h : FirmOk P) (k : Masks P (d + 1) w) :
    (m.points w).There := by
  obtain ⟨p, hp, e, a, ha, rfl⟩ := k
  have l := (flows h).left_mask hp ha (d := d) (by omega)
  obtain ⟨w, -, -, -, t | t⟩ := (flows h).wires p hp a ha
  · exact M.points _ w.1 l (.inr (.inr t))
  · exact ((A.2 _ w.1 t.1 l).resolve_right fun c => by omega).1

end Refine.SeedEngineFirm.Proof.Safe
