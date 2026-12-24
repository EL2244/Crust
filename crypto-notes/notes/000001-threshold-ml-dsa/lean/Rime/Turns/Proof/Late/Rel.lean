import Rime.Turns.Proof.Late.Right
/-! # Rime in turns: what ties the links of turns, a layer's records and the links of Rime below -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ}
def ids (log : Log ρ W) : Finset Dig := sessionIds (G := setting ρ W) log
def isOffer : Note (setting ρ W) → Bool | .offer => true | _ => false
def isCommit : Note (setting ρ W) → Bool | .commit => true | _ => false
theorem room_offer (log : Log ρ W) (gid free) : (roomAt log gid free).offer = (free && decide (log.countP (isOffer ·.2) < W.qOff)) := by
  simp only [roomAt, room, List.countP_map]
  congr 4; funext x; rcases x with ⟨_, _ | _ | _ | _⟩ <;> rfl
theorem room_commit (log : Log ρ W) (gid free) : (roomAt log gid free).commit = decide (log.countP (isCommit ·.2) < W.qC) := by
  simp only [roomAt, room, Share.under_map]
  congr 3; funext x; rcases x with ⟨_, _ | _ | _ | _⟩ <;> rfl
theorem room_bind (log : Log ρ W) (gid free ct) : (roomAt log gid free).bind ct ↔ ct ∈ ids log ∨ #(ids log) < W.qS := by
  simp only [roomAt, room, Share.under_map, decide_eq_true_eq, ids]
theorem mem_ids {log : Log ρ W} {ct} : ct ∈ ids log ↔ ∃ j S msg, (j, .bind S ct msg) ∈ log := by
  simp only [ids, sessionIds, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨⟨j, n⟩, m, e⟩ => ?_, fun ⟨j, S, msg, m⟩ => ⟨_, m, rfl⟩⟩
  cases n <;> cases e; exact ⟨j, _, _, m⟩
theorem ids_bind {log : Log ρ W} {gid free ct} (f : #(ids log) ≤ W.qS) (h : (roomAt log gid free).bind ct) (i S msg) :
    #(ids ((i, .bind S ct msg) :: log)) ≤ W.qS := by
  have e : ids ((i, .bind S ct msg) :: log) = insert ct (ids log) := by simp [ids, sessionIds]
  rw [e]
  rcases (room_bind ..).1 h with m | m
  · rwa [insert_eq_of_mem m]
  · exact (card_insert_le ..).trans m
theorem ids_same {log : Log ρ W} (i) {ns : List (Note (setting ρ W))} (h : ∀ S ct msg, .bind S ct msg ∉ ns) :
    ids (ns.map (i, ·) ++ log) = ids log := by
  ext ct; simp only [mem_ids, List.mem_append, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨j, S, msg, m⟩ => m.elim (fun ⟨_, a, _, e⟩ => (h _ _ _ (e ▸ a)).elim) fun m => ⟨j, S, msg, m⟩,
    fun ⟨j, S, msg, m⟩ => ⟨j, S, msg, .inr m⟩⟩
theorem bind_below {log log' : Log ρ W} (sub : ∀ e ∈ log', e ∈ log) (f : #(ids log) ≤ W.qS) {i S ct msg}
    (m : (i, .bind S ct msg) ∈ log) (gid free) : (roomAt log' gid free).bind ct := by
  rw [room_bind, or_iff_not_imp_left]
  refine fun n => (card_lt_card ⟨fun c hc => ?_, fun s => n (s (mem_ids.2 ⟨_, _, _, m⟩))⟩).trans_le f
  obtain ⟨j, S, msg, m⟩ := mem_ids.1 hc
  exact mem_ids.2 ⟨j, S, msg, sub _ m⟩

def Held.session (b : Held ρ W T) : Session ρ W := ⟨b.x.Wk, b.x.mu, b.x.ssid, b.cms, b.sum⟩
variable (t : Lo ρ W) (ts : Si ρ W T)
def vals (g : Group (setting ρ W)) (i : Fin ρ.n) (k : Fin ρ.n → Key) (u : Dig) (salt : Key) : Values ρ := valAt t g ⟨i, 0, 0⟩ k u salt
theorem val_eq (g i ks E k u salt) : valAt t g ⟨i, ks, E⟩ k u salt = vals (W := W) t g i k u salt := rfl
def Seat (d : DS ρ W) (g : Group (setting ρ W)) (i : Fin ρ.n) (k : Fin ρ.n → Key) : Prop := d.group = some g ∧ ∃ E, d.shares i = some (E, k)
theorem Seat.eq {d : DS ρ W} {g g' i k k'} (h : Seat d g i k) (h' : Seat d g' i k') : g' = g ∧ k' = k := by
  obtain ⟨a, E, b⟩ := h; obtain ⟨a', E', b'⟩ := h'
  rw [a] at a'; rw [b] at b'; cases a'; cases b'; exact ⟨rfl, rfl⟩
structure Good (g : Group (setting ρ W)) (i : Fin ρ.n) (k : Fin ρ.n → Key) (b : Held ρ W T) (salt : Key) : Prop where
  eq : b = heldAt t ts g i k b.u b.x.S b.x.Wk b.cms b.sum b.ctx b.M
  sub : b.x.Wk.1 ⊆ b.x.S.1
  mem : i ∈ b.x.Wk.1
  short : b.ctx.length < 256
  cm : b.cms i = (vals t g i k b.u salt).commit
structure SlotOk (d : DS ρ W) (log : Log ρ W) (wt : Prop) (i : Fin ρ.n) (l : Link ρ W T) (sl : Slot ρ W T) (dl : Masked.Link ρ W) : Prop where
  offer : dl.offer = l.base.offer
  used : l.used = sl.used
  fresh : ¬ sl.used → dl.other = none ∧ sl.made = none ∧ sl.held = none
  made : ∀ u cm, sl.made = some (u, cm) → sl.held = none ∧ ∃ g k salt, Seat d g i k ∧ l.base.other = some ((u, salt), none) ∧
    dl.other = some ((u, salt), none) ∧ cm = (vals t g i k u salt).commit
  held : ∀ b, sl.held = some b → sl.made = none ∧ ∃ g k salt, Seat d g i k ∧ Good t ts g i k b salt ∧
    l.base.other = some ((b.u, salt), some b.session) ∧ l.S = some b.x.S ∧ (i, b.note) ∈ log ∧
    dl.other = some ((b.u, salt), if wt then none else some b.session)
  none : sl.made = none → sl.held = none → l.base.other = none
def WaitOk (d : DS ρ W) (log : Log ρ W) (i : Fin ρ.n) (b : Held ρ W T) (sl : Slot ρ W T) (dl : Masked.Link ρ W) : Prop :=
  ∃ g k salt, Seat d g i k ∧ Good t ts g i k b salt ∧ dl.other = some ((b.u, salt), none) ∧ sl.used ∧ sl.made = none ∧
    (∀ b' ∈ sl.held, b' = b) ∧ (i, b.note) ∈ log
structure Base (L : Place ρ → Link ρ W T) (a : Above ρ W T) (d : DS ρ W) : Prop where
  rho : a.rho = d.rho
  A : a.A = d.A
  img : a.img = d.img
  keys : ∀ i, a.keys i = (d.shares i).map (·.2)
  group : a.group = d.group
  honest : ∀ i, (d.shares i).isSome → i ∉ W.C
  named : d.group.isSome → ∀ i ∉ W.C, (d.shares i).isSome
  offers : d.log.countP (isOffer ·.2) = a.log.countP (isOffer ·.2)
  commits : d.log.countP (isCommit ·.2) = a.log.countP (isCommit ·.2)
  sub : ∀ e ∈ d.log, e ∈ a.log
  low : ∀ j ct pts, (j, .answer ct pts) ∈ d.log → ∀ y ∈ pts, y.1 < ρ.K
  few : #(ids a.log) ≤ W.qS
  slot : ∀ x, SlotOk t ts d a.log (x ∈ a.waiting.map (·.1)) x.1 (L x) (a.slots x) (d.links x)
  wait : ∀ w ∈ a.waiting, WaitOk t ts d a.log w.1.1 w.2.1 (a.slots w.1) (d.links w.1)
  once : (a.waiting.map (·.1)).Nodup
variable {t ts} {L : Place ρ → Link ρ W T} {a a' : Above ρ W T} {d d' : DS ρ W} {log log' : Log ρ W}
theorem SlotOk.mono {wt wt' i l sl dl} (h : SlotOk t ts d log wt i l sl dl) (s : ∀ g k, Seat d g i k → Seat d' g i k)
    (m : ∀ e ∈ log, e ∈ log') (w : wt' ↔ wt) : SlotOk t ts d' log' wt' i l sl dl := { h with
  made := fun u cm e => let ⟨a, g, k, salt, b, c⟩ := h.made u cm e; ⟨a, g, k, salt, s g k b, c⟩
  held := fun b e => by
    obtain ⟨a, g, k, salt, b, c, x, y, z, v⟩ := h.held b e
    exact ⟨a, g, k, salt, s g k b, c, x, y, m _ z, by simp only [w]; convert v⟩ }
theorem WaitOk.mono {i b sl dl} (h : WaitOk t ts d log i b sl dl) (s : ∀ g k, Seat d g i k → Seat d' g i k) (m : ∀ e ∈ log, e ∈ log') :
    WaitOk t ts d' log' i b sl dl := let ⟨g, k, salt, a, b, c, x, y, z, v⟩ := h; ⟨g, k, salt, s g k a, b, c, x, y, z, m _ v⟩
/-- The fields that no session request changes. -/
structure Above.Same (a a' : Above ρ W T) : Prop where
  (rho : a'.rho = a.rho) (A : a'.A = a.A) (img : a'.img = a.img) (keys : a'.keys = a.keys) (group : a'.group = a.group)
theorem Base.put (h : Base t ts L a d) (x : Place ρ) {l : Link ρ W T} {sl : Slot ρ W T} {dl : Masked.Link ρ W} {ns ns' : List (Note (setting ρ W))}
    (same : a.Same a') (slots : a'.slots = update a.slots x sl) (log : a'.log = ns.map (x.1, ·) ++ a.log)
    (offers : ns'.countP isOffer = ns.countP isOffer) (commits : ns'.countP isCommit = ns.countP isCommit)
    (sub : ∀ n ∈ ns', (x.1, n) ∈ a'.log) (low : ∀ ct pts, .answer ct pts ∈ ns' → ∀ y ∈ pts, y.1 < ρ.K) (few : #(ids a'.log) ≤ W.qS)
    (slot : SlotOk t ts d a'.log (x ∈ a'.waiting.map (·.1)) x.1 l sl dl)
    (others : ∀ y ≠ x, y ∈ a'.waiting.map (·.1) ↔ y ∈ a.waiting.map (·.1)) (old : ∀ w ∈ a'.waiting, w.1 ≠ x → w ∈ a.waiting)
    (new : ∀ w ∈ a'.waiting, w.1 = x → WaitOk t ts d a'.log x.1 w.2.1 sl dl) (once : (a'.waiting.map (·.1)).Nodup) :
    Base t ts (update L x l) a' (d.after x dl ns') := by
  have m : ∀ e ∈ a.log, e ∈ a'.log := fun e he => log ▸ List.mem_append_right _ he
  refine ⟨same.rho.trans h.rho, same.A.trans h.A, same.img.trans h.img, same.keys ▸ h.keys, same.group.trans h.group, h.honest, h.named,
    ?_, ?_, fun e he => ?_, fun j ct pts he => ?_, few, fun y => ?_, fun w hw => ?_, once⟩
  · simp only [log, DS.after, List.countP_append, List.countP_map, h.offers]; exact congrArg (· + _) offers
  · simp only [log, DS.after, List.countP_append, List.countP_map, h.commits]; exact congrArg (· + _) commits
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he; exact sub n hn
    · exact m e (h.sub e he)
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨n, hn, e⟩ := List.mem_map.1 he; exact low ct pts ((Prod.mk.inj e).2 ▸ hn)
    · exact h.low j ct pts he
  · by_cases e : y = x
    · subst e; simp only [slots, DS.after, update_self]; exact slot.mono (fun _ _ => id) (fun _ => id) Iff.rfl
    · simp only [slots, DS.after, update_of_ne e]; exact (h.slot y).mono (fun _ _ => id) m (others y e)
  · by_cases e : w.1 = x
    · simp only [slots, DS.after, e, update_self]; exact (new w hw e).mono (fun _ _ => id) fun _ => id
    · simp only [slots, DS.after, update_of_ne e]; exact (h.wait w (old w hw e)).mono (fun _ _ => id) m
theorem DS.after_self (d : DS ρ W) (x : Place ρ) : d.after x (d.links x) [] = d := by simp [DS.after]
/-- A change of the layer's state alone, with notes that are no offer, commitment or bound session. -/
theorem Base.note (h : Base t ts L a d) (i : Fin ρ.n) {ns : List (Note (setting ρ W))} (same : a.Same a') (slots : a'.slots = a.slots) (w : a'.waiting = a.waiting)
    (log : a'.log = ns.map (i, ·) ++ a.log) (o : ns.countP isOffer = 0) (c : ns.countP isCommit = 0) (b : ∀ S ct msg, .bind S ct msg ∉ ns) :
    Base t ts L a' d := by
  have m : ∀ e ∈ a.log, e ∈ a'.log := fun e he => log ▸ List.mem_append_right _ he
  have := h.put (a' := a') (i, 0, 0) (l := L (i, 0, 0)) (sl := a.slots (i, 0, 0)) (dl := d.links (i, 0, 0)) (ns := ns) (ns' := []) same
    (by rw [slots, update_eq_self]) log o.symm c.symm (by simp) (by simp) (by rw [log, ids_same i b]; exact h.few)
    ((h.slot _).mono (fun _ _ => id) m (by rw [w])) (fun _ _ => by rw [w]) (fun _ hw _ => w ▸ hw)
    (fun y hy e => ((e ▸ h.wait y (w ▸ hy) :)).mono (fun _ _ => id) m) (w ▸ h.once)
  rwa [update_eq_self, DS.after_self] at this
theorem Base.not_waiting (h : Base t ts L a d) {x : Place ρ} (e : ¬ (a.slots x).used ∨ (a.slots x).made ≠ none) : x ∉ a.waiting.map (·.1) := by
  intro m
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 m
  obtain ⟨-, -, -, -, -, -, u, n, -⟩ := h.wait w hw
  exact e.elim (· u) (· n)
theorem Base.rooms (h : Base t ts L a d) (gid free) : (roomAt d.log gid free).offer = (roomAt a.log gid free).offer ∧
    (roomAt d.log gid free).commit = (roomAt a.log gid free).commit := by
  rw [room_offer, room_offer, room_commit, room_commit, h.offers, h.commits]; exact ⟨rfl, rfl⟩
end Rime.Turns
