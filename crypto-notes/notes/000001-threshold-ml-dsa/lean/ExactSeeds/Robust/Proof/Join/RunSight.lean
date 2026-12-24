import ExactSeeds.Robust.Proof.Join.RunDefs
/-! # The rounds of runs and audits do not read the names of attempts and gates -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Shares (Rg Place Wire)
open Engine (Sight Seen Mem Test auditing)

variable {Γ : Profile} {G : Engine Γ} {φ : ℕ → ℕ} {u u' : G.Sight} {m : G.Mem noRule}

namespace Blank
variable {s s' : G.Seen} (h : nameless s' = nameless s)
include h
theorem tag : s'.tag = s.tag := (congrArg Seen.tag h :)
theorem lay : s'.lay = s.lay := (congrArg Seen.lay h :)
theorem slot : s'.slot = s.slot := (congrArg Seen.slot h :)
theorem ct : s'.ct = s.ct := (congrArg Seen.ct h :)
theorem c : s'.c = s.c := (congrArg Seen.c h :)
theorem doubt : s'.doubt = s.doubt := (congrArg Seen.doubt h :)
theorem got : s'.got = s.got := (congrArg Seen.got h :)
theorem wt : s'.wt = s.wt := (congrArg Seen.wt h :)
theorem z : s'.z = s.z := (congrArg Seen.z h :)
theorem home : s'.home = s.home := by
  funext c x
  rcases c with _ | _ | _ <;> cases x <;> simp only [Seen.home, lay h, slot h]
end Blank
theorem left_onRefusal (y : Refusal Γ) : (onRefusal φ y).Left = y.Left := by
  simp only [Refusal.Left, onRefusal, short_onRun]

/-- The view after a reply, before it takes the digest and the weights. -/
def heard (u : G.Sight) (t : Vec 6 Fq) (e : G.Msg) (ch : ℕ → Bytes × Chal) (y : G.Dg × G.Coins) : G.Sight :=
  let v := u.took t e ch
  { v with
    round := u.round + 1
    seen := fun a => { v.seen a with z := fun c n => if u.level t c = some (a, n) then (y.2 c).2 else (v.seen a).z c n } }

theorem like (h : Sights φ m u u') : Like φ u u' :=
  ⟨h.task, h.same.1, h.same.2.1, h.same.2.2.1, h.same.2.2.2.1, h.same.2.2.2.2.1, h.same.2.2.2.2.2, h.seen⟩

namespace Like
variable (h : Like φ u u')
include h
theorem O : u'.O = u.O := by
  unfold Sight.O
  rw [h.task]
  rcases u.task with _ | _ | _ <;> rfl
theorem full : u'.full = u.full := by simp only [Sight.full, h.O]
theorem mode : u'.mode = u.mode := by
  unfold Sight.mode
  rw [h.task]
  cases u.task <;> simp only [onTask, onRun, List.length_map]
theorem au : u'.au = u.au := by simp only [Sight.au, h.mode]
theorem hints (t) : u'.hints t = u.hints t := by funext a; simp only [Sight.hints, Blank.c (h.seen a)]
theorem step (t) : u'.step t = u.step t := by
  unfold Sight.step
  rw [h.task, h.view, h.hints]
  cases u.task
  · exact step_onRun ..
  · rcases u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
/-- The tests of the two views have the same sizes, rows and public values. -/
theorem test (k a) : (u'.test k a).T = (u.test k a).T ∧ (u'.test k a).mode = (u.test k a).mode ∧ (u'.test k a).use = (u.test k a).use ∧
    (u'.test k a).folds = (u.test k a).folds ∧ (u'.test k a).covers = (u.test k a).covers ∧
    ∀ n, nameless ((u'.test k a).seen n) = nameless ((u.test k a).seen n) := by
  unfold Sight.test
  rw [h.task, h.O, h.mode, h.full]
  cases u.task
  · exact ⟨rfl, rfl, rfl, rfl, by simp only [onTask, short_onRun], fun _ => h.seen a⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, fun n => h.seen n⟩
    funext i c x
    simp only [onTask, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, eq_iff_iff]
    exact ⟨fun ⟨_, ⟨y, e, rfl⟩, o⟩ => ⟨y, e, left_onRefusal y ▸ o⟩, fun ⟨y, e, o⟩ => ⟨_, ⟨y, e, rfl⟩, (left_onRefusal y).symm ▸ o⟩⟩
theorem blocks (k a) : (u'.test k a).blocks = (u.test k a).blocks := by
  funext c; simp only [Test.blocks, (h.test k a).1, (h.test k a).2.1]
theorem uses (k a) : (u'.test k a).Uses = (u.test k a).Uses := by funext c; simp only [Test.Uses, (h.test k a).2.2.2.2.1]
theorem folds (k a) : (u'.test k a).Folds = (u.test k a).Folds := by
  funext c; simp only [Test.Folds, h.uses, (h.test k a).2.2.2.1]
theorem has (k a) : (u'.test k a).Has = (u.test k a).Has := by
  funext i c p t
  unfold Test.Has
  split <;> simp only [(h.test k a).2.2.2.2.1, Blank.lay ((h.test k a).2.2.2.2.2 i)]
theorem busy (k a) : (u'.test k a).Busy = (u.test k a).Busy := by funext c t; simp only [Test.Busy, h.has]
theorem active : u'.Active = u.Active := by
  funext a
  simp only [Sight.Active, h.task, h.view]
  cases u.task <;> simp [onTask, onRun]
theorem levels : u'.levels = u.levels := by simp only [Sight.levels, h.O, h.mode]
theorem clock (t) : u'.clock t = u.clock t := by simp only [Sight.clock, h.step, h.mode, h.sub]
theorem folding (t) : (u'.folding t).blocks = (u.folding t).blocks ∧ (u'.folding t).Folds = (u.folding t).Folds ∧
    (u'.folding t).Busy = (u.folding t).Busy := by
  simp only [Sight.folding, h.clock, h.blocks, h.folds, h.busy, and_self]
theorem level (t) : u'.level t = u.level t := by
  funext c; simp only [Sight.level, h.clock, h.folding t, h.levels]
theorem holds (t) : u'.Holds t = u.Holds t := by
  funext a x
  rcases x with ⟨_ | _ | _, x⟩ | _ | _
  all_goals try cases x
  all_goals simp only [Sight.Holds, h.step, h.active, h.full, h.sub, h.au, h.level, h.clock, h.folding t, h.levels]
theorem among (t) : u'.among t = u.among t := by funext c p; simp only [Sight.among, h.holds]
theorem home : u'.home = u.home := by funext c y; simp only [Sight.home, Blank.home (h.seen _)]
theorem pos (t) : u'.pos t = u.pos t := by funext c y; simp only [Sight.pos, h.O, h.among, h.home]
theorem line (t) : u'.line t = u.line t := by funext c y; simp only [Sight.line, h.among]
theorem places (t) {c : Rg} (e : G.Elem c) : u'.places t e = u.places t e := by
  cases e <;> simp only [Sight.places, h.among, h.pos, h.line]
theorem factor (t) {c : Rg} (y) (e : G.Elem c) : u'.factor t y e = u.factor t y e := by
  cases e <;> simp only [Sight.factor, h.pos, h.line]
theorem sends (t) {c : Rg} (e : G.Elem c) : u'.Sends t e = u.Sends t e := by
  cases e <;> simp only [Sight.Sends, h.places, h.holds, h.au]
theorem zone (t) {c : Rg} (e : G.Elem c) : u'.zone t e = u.zone t e := by
  cases e <;> simp only [Sight.zone, h.O, h.among, h.home]
theorem weight (t) {c : Rg} (j n) (e : G.Elem c) : u'.weight t j n e = u.weight t j n e := by
  cases e <;> simp only [Sight.weight, h.O, h.zone]
theorem keep (t) : u'.keep t = u.keep t := by funext e a x; simp only [Sight.keep, h.holds]
theorem ends (t) : u'.Ends t = u.Ends t := by simp only [Sight.Ends, h.step, h.full, h.sub, h.levels]
theorem said (t) : u'.said t = u.said t := by funext e; simp only [Sight.said, h.step]; rfl
theorem skips (t) : u'.skips t = u.skips t := by simp only [Sight.skips, h.step, h.folding t]
theorem stops (t) : u'.Stops t = u.Stops t := by funext y; simp only [Sight.Stops, h.level]
theorem goes (t) : u'.Goes t = u.Goes t := by simp only [Sight.Goes, h.step]
theorem reveals (t) : u'.Reveals t = u.Reveals t := by simp only [Sight.Reveals, h.step]
theorem took (t e ch) : Like φ (u.took t e ch) (u'.took t e ch) := by
  refine ⟨h.task, ?_, ?_, h.round, h.g, h.prev, h.last, fun a => ?_⟩
  · simp only [Sight.took, h.ends, h.view, h.said]
  · simp only [Sight.took, h.ends, h.sub]
  · have := h.seen a
    simp only [Sight.took, nameless, h.au, Blank.tag this, Blank.lay this, Blank.slot this, Blank.ct this, Blank.c this, Blank.doubt this,
      Blank.got this, Blank.wt this, Blank.z this]
theorem replies (t e ch) : u'.replies t e ch = u.replies t e ch := by
  simp only [Sight.replies, h.ends, h.said, (h.took t e ch).skips]
theorem check (t) : (u.check t = none ∧ u'.check t = none) ∨
    ∃ k a, u.check t = some (u.test k a) ∧ u'.check t = some (u'.test k a) := by
  unfold Sight.check
  rw [h.step, h.full, h.mode]
  split
  · exact .inr ⟨_, _, rfl, rfl⟩
  · split_ifs
    exacts [.inr ⟨_, _, rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
  · exact .inl ⟨rfl, rfl⟩
theorem frame (k a) : u'.frame (u'.test k a) = u.frame (u.test k a) := by
  simp only [Sight.frame, h.O, h.uses, (h.test k a).2.2.1, Blank.tag ((h.test k a).2.2.2.2.2 0)]
theorem arm (t y) : Like φ (u.arm t y) (u'.arm t y) := by
  let mid (u : G.Sight) : G.Sight := { u with view := u.view ++ u.skips t, prev := u.g, g := y.1, last := fun c => (y.2 c).1 }
  have m : Like φ (mid u) (mid u') := ⟨h.task, by simp only [mid, h.view, h.skips], h.sub, h.round, rfl, h.g, rfl, h.seen⟩
  refine ⟨m.task, m.view, m.sub, m.round, rfl, m.prev, rfl, fun a => ?_⟩
  have := h.seen a
  have l := m.level t
  have s := m.step t
  simp only [mid] at l s
  simp only [Sight.arm, nameless, Blank.tag this, Blank.lay this, Blank.slot this, Blank.ct this, Blank.c this, Blank.doubt this,
    Blank.got this, Blank.wt this, Blank.z this, l, s]
theorem heard (t e ch y) : Like φ (heard u t e ch y) (heard u' t e ch y) := by
  have k := h.took t e ch
  refine ⟨k.task, k.view, k.sub, congrArg (· + 1) h.round, k.g, k.prev, k.last, fun a => ?_⟩
  have := k.seen a
  simp only [Runs.heard, nameless, Blank.tag this, Blank.lay this, Blank.slot this, Blank.ct this, Blank.c this, Blank.doubt this,
    Blank.got this, Blank.wt this, Blank.z this, h.level]
theorem next (t e ch y) : Like φ (u.next t e ch y) (u'.next t e ch y) := (h.heard t e ch y).arm t y
end Like

theorem gate_arm (t : Vec 6 Fq) (u : G.Sight) (y : G.Dg × G.Coins) (a : ℕ) : ((u.arm t y).seen a).gate =
    match (u.arm t y).step t, u.task with
    | .low a' g, .run r _ => if a = a' then r.gates.getD g default else (u.seen a).gate
    | _, _ => (u.seen a).gate := rfl
theorem sights_of (k : Like φ u u')
    (run : ∀ r l, u.task = .run r l → ∀ (a : ℕ) (x : Name), r.attempts[a]? = some x → Seens φ m r x (u.seen a) (u'.seen a))
    (audit : ∀ l, u.task = .audit l → ∀ (a : ℕ) y, l[a]? = some y → Seens φ m y.req y.name (u.seen a) (u'.seen a)) : Sights φ m u u' :=
  ⟨k.task, ⟨k.view, k.sub, k.round, k.g, k.prev, k.last⟩, k.seen, run, audit⟩
theorem sights_arm (h : Sights φ m u u') (t y) : Sights φ m (u.arm t y) (u'.arm t y) := by
  have k := (like h).arm t y
  refine sights_of k (fun r l q a x e => ?_) fun l q a z e => ?_
  · have o := h.run r l q a x e
    refine ⟨k.seen a, o.own, o.names, ?_⟩
    replace q : u.task = .run r l := q
    rw [gate_arm, gate_arm, k.step, h.task, q]
    cases (u.arm t y).step t <;> try exact o.gate
    rename_i b g
    simp only [onTask]
    split_ifs
    · by_cases c : g < r.gates.length
      · exact .inr ⟨by simp [c], by simp [onRun, c]⟩
      · exact .inl ⟨by simp [not_lt.1 c], by simp [onRun, not_lt.1 c]⟩
    · exact o.gate
  · have o := h.audit l q a z e
    refine ⟨k.seen a, o.own, o.names, ?_⟩
    replace q : u.task = .audit l := q
    rw [gate_arm, gate_arm, k.step, h.task, q]
    cases (u.arm t y).step t <;> exact o.gate
theorem sights_next (h : Sights φ m u u') (t e ch y) : Sights φ m (u.next t e ch y) (u'.next t e ch y) := by
  have k := (like h).heard t e ch y
  exact sights_arm (sights_of k (fun r l q a x e => let o := h.run r l q a x e; ⟨k.seen a, o.own, o.names, o.gate⟩)
    fun l q a z e => let o := h.audit l q a z e; ⟨k.seen a, o.own, o.names, o.gate⟩) t y
/-- The first views of a run stand side by side. -/
theorem sights_first {ρ : Rule} {m' : G.Mem ρ} {r : Request Γ} (l : List G.Lay) (d : G.Dg)
    (k : ∀ x ∈ r.attempts, m'.tag (onName φ x) = m.tag x ∧ m.digest x.1 ≠ none ∧ ∃ q, (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some q ∧
      (m'.reqs[φ x.1]?).bind (·.attempts[x.2]?) = some (onName φ q.1, onName φ q.2)) :
    Sights φ m (m.first r l d) (m'.first (onRun φ r) l d) := by
  have seen (a : ℕ) : nameless ((m'.first (onRun φ r) l d).seen a) = nameless ((m.first r l d).seen a) := by
    rcases e : r.attempts[a]? with _ | x
    · simp [Mem.first, nameless, onRun, e]
    · simp [Mem.first, nameless, onRun, e, (k x (List.mem_of_getElem? e)).1]
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, seen, fun r' l' q a x e => ?_, fun _ q => nomatch q⟩
  obtain ⟨rfl, rfl⟩ : r = r' ∧ l = l' := by simpa [Mem.first] using q
  obtain ⟨-, n, q, b, b'⟩ := k x (List.mem_of_getElem? e)
  refine ⟨seen a, ?_, ?_, .inl ⟨rfl, rfl⟩⟩
  · simp [Mem.first, e, b, n]
  · simp [Mem.first, onRun, e, b, show (onName φ x).1 = φ x.1 from rfl, show (onName φ x).2 = x.2 from rfl, b']
theorem pairs_get {α β : Type} {P : α → β → Prop} {l l'} (h : List.Forall₂ P l l') (n : ℕ) :
    (l[n]? = none ∧ l'[n]? = none) ∨ ∃ x x', l[n]? = some x ∧ l'[n]? = some x' ∧ P x x' := by
  induction h generalizing n with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons r _ ih => cases n; exacts [.inr ⟨_, _, rfl, rfl, r⟩, ih _]
/-- So do the first views of an audit. -/
theorem sights_auditing {y y' ys ys'} (h : List.Forall₂ (Entries φ m) (y :: ys) (y' :: ys')) (t g) :
    Sights φ m (auditing t y ys g) (auditing t y' ys' g) := by
  have task : (y' :: ys').map (·.1) = ((y :: ys).map (·.1)).map (onRefusal φ) := by
    generalize y :: ys = l, y' :: ys' = l' at h
    induction h with
    | nil => rfl
    | cons r _ ih => simp only [List.map_cons, ih, r.1]
  unfold auditing
  refine sights_arm ?_ t g
  refine ⟨congrArg Engine.Task.audit task, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun a => ?_, fun _ _ q => (nomatch q), fun l q a z e => ?_⟩
  · simp only [List.getD_eq_getElem?_getD]
    rcases pairs_get h a with ⟨e, e'⟩ | ⟨x, x', e, e', r⟩ <;> rw [e, e']
    exacts [(List.forall₂_cons.1 h).1.2.2.same, r.2.2.same]
  · obtain rfl : (y :: ys).map (·.1) = l := Engine.Task.audit.inj q
    rw [List.getElem?_map] at e
    simp only [List.getD_eq_getElem?_getD]
    rcases pairs_get h a with ⟨k, -⟩ | ⟨x, x', k, k', r⟩
    · rw [k] at e; cases e
    · rw [k] at e
      obtain rfl : x.1 = z := Option.some.inj e
      rw [k, k']
      exact r.2.2
/-- The entries that a view of a run leaves for an audit stand side by side. -/
theorem entries_shut (h : Sights φ m u u') {r l} (q : u.task = .run r l) {a : ℕ} (o : a < r.attempts.length) (w : List Reply) :
    Entries φ m (⟨r, w, a⟩, u.g, u.seen a) (⟨onRun φ r, w, a⟩, u'.g, u'.seen a) :=
  ⟨rfl, h.same.2.2.2.1, h.run r l q a _ (by simp [Refusal.name, Request.name, o])⟩
/-- The message in the round of a reveal has no element. -/
theorem silent {t} (q : u.Reveals t) (A j) (p : G.Store) : u.message A t j p = 0 := by
  obtain ⟨k, b, g, q⟩ := q
  have clock : u.clock t = none := by simp only [Sight.clock, q]
  have none (a) : ∀ x, ¬ u.Holds t a x := by
    intro x
    rcases x with ⟨_ | _ | _, x⟩ | _ | _
    all_goals try cases x
    all_goals simp [Sight.Holds, Sight.level, q, clock]
  funext c e
  refine if_neg ?_
  cases e <;> simp [Sight.Sends, Sight.places, Sight.among, none]
end ExactSeeds.Robust.Join.Proof.Runs
