import Refine.RimeEarned.Proof.HostBound.Counts
/-! # Rations bound the opened attempts, and these bound the responses -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped Relation Host
namespace Rations
variable {φ : Fns} {rowOf : Bytes → Row} {p : Process} {account gid b : Bytes}
/-- The attempts under gid of a session that has not passed Open. -/
def due (rowOf : Bytes → Row) (gid : Bytes) (s : Slot) : ℕ := if s.gid = gid ∧ s.state.waits = 2 then (rowOf gid).K else 0
def dues (rowOf : Bytes → Row) (gid : Bytes) (h : Host) : ℕ := (h.slots.map (due rowOf gid)).sum
/-- The attempts that may still pass Commit under tr with no further grant. -/
def stock (h : Host) (tr : Bytes) : ℕ := (h.callers.map fun c => (c.ration tr).getD 0).sum
def Fits (rowOf : Bytes → Row) (keyOf : Bytes → Bytes) (p : Process) : Prop :=
  ∀ k ∈ p.keys, k.a.g.ρ = rowOf k.a.g.gid ∧ k.a.g.key = keyOf k.a.g.gid
theorem Fits.rows {keyOf} (h : Fits rowOf keyOf p) : Rows rowOf p := fun k m => (h k m).1
theorem Fits.tr {keyOf} (h : Fits rowOf keyOf p) {x} (hx : p.key gid = some x) : x.a.g.key = keyOf gid := by
  obtain ⟨m, rfl⟩ := key_some hx; exact (h x m).2
structure Holds (rowOf : Bytes → Row) (w : Ledger) : Prop where
  rows : Fits rowOf w.keyOf w.host.proc
  under : ∀ s ∈ w.host.slots, Under s.gid s.state
  paid : ∀ gid (A : Finset Bytes), (rowOf gid).D * w.res gid + ∑ c ∈ A, w.host.proc.credit gid c ≤ w.att gid
  opened : ∀ gid, w.att gid + dues rowOf gid w.host ≤ w.com gid
  spent : ∀ tr (G : Finset Bytes), (∀ gid ∈ G, w.keyOf gid = tr) → ∑ gid ∈ G, w.com gid + stock w.host tr ≤ w.granted tr
variable {w : Ledger} {h : Host}
/-- The host h gains no credit and no session before Open over the host h₀, and its stock rises by n at most. -/
structure Quiet (rowOf : Bytes → Row) (keyOf : Bytes → Bytes) (h₀ h : Host) (n : Bytes → ℕ) : Prop where
  rows : Fits rowOf keyOf h.proc
  under : ∀ s ∈ h.slots, Under s.gid s.state
  credit : ∀ g c, h.proc.credit g c ≤ h₀.proc.credit g c
  dues : ∀ g, dues rowOf g h ≤ dues rowOf g h₀
  stock : ∀ tr, stock h tr ≤ stock h₀ tr + n tr
theorem Holds.quiet (I : Holds rowOf w) {n} (q : Quiet rowOf w.keyOf w.host h n) :
    Holds rowOf ⟨h, w.keyOf, fun tr => w.granted tr + n tr, w.com, w.att, w.res⟩ :=
  ⟨q.rows, q.under, fun g A => (Nat.add_le_add_left (Finset.sum_le_sum fun c _ => q.credit g c) _).trans (I.paid g A),
    fun g => (Nat.add_le_add_left (q.dues g) _).trans (I.opened g),
    fun tr G hG => by have := I.spent tr G hG; have := q.stock tr; dsimp only; omega⟩
theorem Holds.same (I : Holds rowOf w) (n) : Quiet rowOf w.keyOf w.host w.host n :=
  ⟨I.rows, I.under, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => Nat.le_add_right ..⟩
theorem Holds.drops (I : Holds rowOf w) (q : Slot → Bool) (hp : h.proc = w.host.proc) (hc : h.callers = w.host.callers)
    (hs : h.slots = w.host.slots.filter q) : Quiet rowOf w.keyOf w.host h fun _ => 0 :=
  ⟨hp ▸ I.rows, fun s m => I.under s (List.mem_of_mem_filter (hs ▸ m)), fun _ _ => by rw [hp], fun g => by
    unfold Rations.dues; rw [hs]; exact filter_le _ q _, fun _ => by unfold Rations.stock; rw [hc]; omega⟩
theorem Holds.tries (I : Holds rowOf w) {α : Type} {n} (r : Except Why (α × Host))
    (hr : ∀ x h, r = .ok (x, h) → Quiet rowOf w.keyOf w.host h n) : Quiet rowOf w.keyOf w.host (w.host.tries r).2 n := by
  rcases r with e | ⟨x, h⟩
  · exact I.same n
  · exact hr x h rfl
theorem sum_credit (v) (A : Finset Bytes) : ∑ c ∈ A, (p.set gid account v).credit gid c + p.credit gid account ≤
    ∑ c ∈ insert account A, p.credit gid c + v := by
  have m := Finset.mem_insert_self account A
  have h1 := Finset.sum_le_sum_of_subset (f := (p.set gid account v).credit gid) (Finset.subset_insert account A)
  have h2 : ∑ c ∈ (insert account A).erase account, (p.set gid account v).credit gid c =
      ∑ c ∈ (insert account A).erase account, p.credit gid c :=
    Finset.sum_congr rfl fun c hc => if_neg fun e => (Finset.mem_erase.1 hc).1 e.2
  rw [← Finset.add_sum_erase _ _ m, h2] at h1
  rw [← Finset.add_sum_erase _ _ m]
  have : (p.set gid account v).credit gid account = v := if_pos ⟨rfl, rfl⟩
  omega
/-- The ledger after a request that leaves the host h. -/
def after (rowOf : Bytes → Row) (w : Ledger) (b : Bytes) (h : Host) : Ledger := { w with
  host := h, com := fun gid => w.com gid + (rowOf gid).K * w.host.begun h gid
  att := fun gid => w.att gid + (rowOf gid).K * w.host.passed h gid 2
  res := fun gid => w.res gid + (b.length - 73) / 2 * w.host.passed h gid 6 }
theorem Holds.idle (I : Holds rowOf w) (q : Quiet rowOf w.keyOf w.host h fun _ => 0) (z : ∀ gid step, w.host.passed h gid step = 0)
    (l : h.slots.length ≤ w.host.slots.length) : Holds rowOf (after rowOf w b h) := by
  simpa only [after, z, begun_short l, Nat.mul_zero, Nat.add_zero] using I.quiet q
theorem Holds.stays (I : Holds rowOf w) : Holds rowOf (after rowOf w b w.host) :=
  I.idle (I.same _) (fun _ _ => passed_prefix [] (List.append_nil _).symm) le_rfl
theorem Holds.commit (I : Holds rowOf w) (a fresh now) :
    Holds rowOf (after rowOf w b (w.host.commit φ account (part b 1 64) a fresh now b).2) := by
  unfold Host.commit
  dsimp only
  split
  · exact I.stays
  next x hx =>
  split_ifs with c
  · exact I.stays
  obtain ⟨k1, k2, k3⟩ := commit_cases (φ := φ) (p := w.host.proc) (account := account) (b := b) fresh
  have sp (tr) := modify_spend (fun c : Caller => (c.ration tr).getD 0) (n := if tr = x.a.g.key then x.a.g.ρ.K else 0)
    (g := fun c => c.put x.a.g.key ((c.ration x.a.g.key).getD 0 - x.a.g.ρ.K)) (fun _ => by unfold Caller.put; split_ifs with e <;> simp [e])
    rfl w.host.callers a (by
      split_ifs with e
      · refine not_lt.1 fun l => c (.inr (.inl fun n hn => ?_))
        rwa [e, Option.mem_def.1 hn] at l
      · exact Nat.zero_le _)
  have hr : Fits rowOf w.keyOf (RimeEarned.commit φ w.host.proc account fresh b).2 := fun k m => I.rows k (k1 ▸ m)
  rcases e : (RimeEarned.commit φ w.host.proc account fresh b).1 with r | ⟨d, z⟩
  · refine I.idle ⟨hr, I.under, fun _ _ => le_of_eq (congrFun (congrFun k2 _) _), fun _ => le_rfl, fun tr => ?_⟩
      (fun _ _ => passed_prefix [] (List.append_nil _).symm) le_rfl
    have := sp tr
    simp only [Rations.stock, Except.map, Host.tries]; omega
  · simp only [Except.map, Host.tries]
    generalize hs : Slot.mk _ _ _ _ _ _ _ _ = s
    generalize hh : Host.mk _ _ _ _ _ _ _ = h
    have g : s.gid = part b 1 64 := by rw [← hs]
    have sx : s.state = .committed d := by rw [← hs]
    have sl : h.slots = w.host.slots ++ [s] := by rw [← hh]
    have z (gid step) := passed_prefix (gid := gid) (step := step) _ sl
    have o (gid) := begun_one (gid := gid) sl
    refine ⟨hh ▸ hr, fun t m => ?_, fun gid A => ?_, fun gid => ?_, fun tr G hG => ?_⟩
    · rcases List.mem_append.1 (sl ▸ m) with m | m
      · exact I.under t m
      · rw [List.mem_singleton.1 m, g, sx]; exact k3 d _ e
    · have : h.proc.credit = w.host.proc.credit := by rw [← hh]; exact k2
      simpa only [after, z, this, Nat.mul_zero, Nat.add_zero] using I.paid gid A
    · have := I.opened gid
      simp only [after, z, o, dues, sl, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        due, sx, State.waits, and_true] at this ⊢
      split_ifs <;> omega
    · have h1 := I.spent tr G hG
      have h2 : stock h tr + (if tr = w.keyOf s.gid then (rowOf s.gid).K else 0) ≤ stock w.host tr := by
        rw [g, ← I.rows.rows.row hx, ← I.rows.tr hx, ← hh]; exact sp tr
      have h4 : ∑ gid ∈ G, (rowOf gid).K * (if s.gid = gid then 1 else 0) ≤ if tr = w.keyOf s.gid then (rowOf s.gid).K else 0 := by
        by_cases m : s.gid ∈ G
        · simp [m, show tr = w.keyOf s.gid from (hG _ m).symm]
        · simp [m]
      simp only [after, o, Finset.sum_add_distrib] at h1 ⊢
      omega
/-- The session at place i keeps its replies, and its state stays or ends. -/
theorem Holds.puts (I : Holds rowOf w) {i} (hi : i < w.host.slots.length) {q x} (hq : q = w.host.proc)
    (hx : x = w.host.slots[i].state ∨ x = .ended) :
    Holds rowOf (after rowOf w b { w.host with proc := q, slots := w.host.slots.set i { w.host.slots[i] with state := x } }) := by
  subst hq
  refine I.idle ⟨I.rows, fun s m => ?_, fun _ _ => le_rfl, fun g => ?_, fun _ => le_rfl⟩ (fun _ _ => by rw [passed_set hi rfl]; simp) (by simp)
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact I.under s m
    · rcases hx with rfl | rfl
      · exact I.under _ (List.getElem_mem hi)
      · trivial
  · have := sum_set (due rowOf g) _ i hi { w.host.slots[i] with state := x }
    have : due rowOf g { w.host.slots[i] with state := x } ≤ due rowOf g w.host.slots[i] := by
      rcases hx with rfl | rfl
      · exact le_rfl
      · simp [due, State.waits]
    simp only [Rations.dues] at *; omega
theorem Holds.advance (I : Holds rowOf w) (a step now) {i} (hi : i < w.host.slots.length) :
    Holds rowOf (after rowOf w b (w.host.advance φ account a i step now b).2) := by
  have u := I.under _ (List.getElem_mem hi)
  have mv := step_cases (φ := φ) (account := account) (b := b) w.host I.rows.rows a _ u
  unfold Host.advance
  rw [getElem!_pos w.host.slots i hi]
  dsimp only
  generalize w.host.step φ account _ a b _ = r at mv ⊢
  rcases mv with ⟨no, e⟩ | ⟨x, z, v, rfl, ux, wx, le⟩
  · split
    · next k => exact (no _ _ k).elim
    · exact I.puts hi e (.inl rfl)
    · exact I.puts hi e (.inl rfl)
    · dsimp only
      split_ifs
      · exact I.idle ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
          (fun _ _ => by simp [passed, Host.end]) (Nat.zero_le _)
      · exact I.puts hi e (.inr rfl)
  dsimp only
  generalize hs : Slot.mk _ _ _ _ _ _ _ _ = s
  have g : s.gid = w.host.slots[i].gid := by rw [← hs]; exact note_keeps ..
  have sx : s.state = x := by rw [← hs]
  have more : w.host.slots[i].replies.length < s.replies.length := by rw [← hs]; simp
  have ps (gid step) := passed_set (h := w.host) (gid := gid) (step := step) (s := s)
    (h' := { w.host with proc := w.host.proc.set w.host.slots[i].gid account v, slots := w.host.slots.set i s }) hi rfl
  simp only [more, and_true] at ps
  have o (gid) := begun_short (h := w.host) (gid := gid)
    (h' := { w.host with proc := w.host.proc.set w.host.slots[i].gid account v, slots := w.host.slots.set i s }) (by simp)
  refine ⟨I.rows, fun t m => ?_, fun gid A => ?_, fun gid => ?_, fun tr G hG => by
    simpa only [after, o, Nat.mul_zero, Nat.add_zero, stock] using I.spent tr G hG⟩
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact I.under t m
    · rw [g, sx]; exact ux
  · simp only [after, ps]
    by_cases e : w.host.slots[i].gid = gid
    · subst e
      have h1 := sum_credit (p := w.host.proc) (gid := w.host.slots[i].gid) (account := account) v A
      have h2 := I.paid w.host.slots[i].gid (insert account A)
      simp only [true_and, mul_ite, Nat.mul_one, Nat.mul_zero, Nat.mul_add, Nat.mul_comm (rowOf _).D ((b.length - 73) / 2)]
      omega
    · have : (w.host.proc.set w.host.slots[i].gid account v).credit gid = w.host.proc.credit gid :=
        funext fun _ => if_neg fun k => e k.1.symm
      simpa [e, this] using I.paid gid A
  · have h1 := I.opened gid
    have h2 := sum_set (due rowOf gid) _ i hi s
    have h3 : due rowOf gid s = 0 := if_neg fun c => wx (sx ▸ c.2)
    have h4 : (rowOf gid).K * (if w.host.slots[i].gid = gid ∧ w.host.slots[i].state.waits = 2 then 1 else 0) =
        due rowOf gid w.host.slots[i] := by unfold due; split_ifs <;> simp
    simp only [after, ps, o, Rations.dues] at h1 ⊢
    omega
theorem Holds.request (I : Holds rowOf w) (fresh now) : Holds rowOf (after rowOf w b (w.host.request φ account fresh now b).2) := by
  unfold Host.request
  split
  · exact I.stays
  · exact I.stays
  next a step cm _ hb =>
  split
  · exact I.stays
  split
  · exact I.stays
  split_ifs
  · obtain rfl : part b 1 64 = cm := by
      unfold head at hb; split_ifs at hb; cases hb; rfl
    exact I.commit a fresh now
  · generalize e : List.findIdx? _ _ = o
    cases o with
    | none => exact I.stays
    | some i => exact I.advance a step now (List.findIdx?_eq_some_iff_getElem.1 e).1
theorem Holds.call (I : Holds rowOf w) {w'} (c : Call φ rowOf w w') : Holds rowOf w' := by
  cases c with
  | takeUp a date row tr =>
    refine I.quiet (n := fun _ => 0) ?_
    unfold Host.takeUp Process.takeUp
    split_ifs
    · exact I.same _
    · exact I.same _
    refine ⟨fun k m => ?_, I.under, fun _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
    rcases List.mem_append.1 m with m | m
    · exact I.rows k m
    · rw [List.mem_singleton.1 m]; exact ⟨row, tr⟩
  | «admit» account =>
    refine I.quiet (n := fun _ => 0) (I.tries _ fun x h e => ?_)
    split_ifs at e
    · cases e; exact I.same _
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    refine ⟨?_, I.under, fun _ _ => ?_, fun _ => le_rfl, fun _ => by simp [Rations.stock]⟩ <;> unfold Process.admit <;> split_ifs <;>
      first | exact I.rows | exact le_rfl
  | grant account gid n =>
    refine I.quiet ?_
    unfold Host.grant
    cases w.host.caller account with
    | none => exact I.same _
    | some a =>
      cases hx : w.host.proc.key gid with
      | none => exact I.same _
      | some x =>
        refine ⟨I.rows, I.under, fun _ _ => le_rfl, fun _ => le_rfl, fun tr => modify_le (fun c : Caller => (c.ration tr).getD 0)
          (g := (·.put x.a.g.key n)) (fun c => ?_) w.host.callers a⟩
        rw [← I.rows.tr hx, Caller.put]
        by_cases e : tr = x.a.g.key
        · subst e; simp [Except.isOk, Except.toBool, Host.tries, must, bind, Except.bind, pure, Except.pure]
        · simp [e]
  | install account gid b =>
    refine I.quiet (n := fun _ => 0) (I.tries _ fun x h e => ?_)
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    dsimp only at e
    split at e
    · cases e; exact I.same _
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    refine ⟨I.rows, I.under, fun _ _ => le_rfl, fun _ => le_rfl, fun tr => ?_⟩
    exact modify_le (fun c : Caller => (c.ration tr).getD 0) (by intro _; exact le_rfl) _ _
  | approveMessage gid ctx msg => exact ⟨I.rows, I.under, I.paid, I.opened, I.spent⟩
  | withdrawMessage gid ctx msg => exact I.quiet (I.drops (h := w.host.withdrawMessage φ gid ctx msg) _ rfl rfl rfl)
  | approveSet gid set => unfold approveSet; split_ifs <;> exact ⟨I.rows, I.under, I.paid, I.opened, I.spent⟩
  | withdrawSet gid set => exact I.quiet (I.drops (h := w.host.withdrawSet gid set) _ rfl rfl rfl)
  | expire account cm => exact I.quiet (I.drops (h := w.host.expire account cm) _ rfl rfl rfl)
  | sweep before => exact I.quiet (I.drops (h := w.host.sweep before) _ rfl rfl rfl)
  | request account fresh now b h e => subst e; exact I.request fresh now
end Rations
theorem rationed_all : Rationed := by
  refine ⟨Rations.counted, fun φ rowOf machine process limits keyOf w hw => ?_⟩
  have I : Rations.Holds rowOf w := by
    induction hw with
    | refl => exact ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ _ => by simp [Ledger.new, Host.new, Process.new],
        fun _ => by simp [Rations.dues, Ledger.new, Host.new], fun _ _ _ => by simp [Rations.stock, Ledger.new, Host.new]⟩
    | tail _ c ih => exact ih.call c
  exact ⟨fun gid => ⟨by simpa using I.paid gid ∅, (Nat.le_add_right ..).trans (I.opened gid)⟩, 
    fun tr G hG => (Nat.le_add_right ..).trans (I.spent tr G hG)⟩
end Refine.RimeEarned
