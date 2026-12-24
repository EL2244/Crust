import Refine.RimeEarned.Proof.HostOnce
import Refine.RimeEarned.Statement.HostDuties
import Refine.RimeEarned.Proof.HostDuties.Cases
import Refine.RimeEarned.Proof.HostDuties.Named
/-! # The host meets its duties -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust RimeCapped Host Hosting Relation
open Fips204 (Bytes)
namespace Dutiful
variable {φ : Fns} {h h' : Host} {account gid b fresh : Bytes} {a now : ℕ} {limits : Host.Limits}
theorem caller_mem (e : h.caller account = some a) : h.callers[a]! ∈ h.callers ∧ h.callers[a]!.account = account := by
  obtain ⟨ha, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  rw [getElem!_pos h.callers a ha]
  exact ⟨List.getElem_mem _, of_decide_eq_true hp⟩
theorem get_set {l : List Slot} {i j : ℕ} {s t : Slot} (e : t ∈ (l.set j s)[i]?) : t ∈ l[i]? ∧ j ≠ i ∨ j = i ∧ t = s := by
  by_cases c : j = i
  · subst c
    rw [List.getElem?_set_self', Option.mem_def] at e
    cases k : l[j]? <;> rw [k] at e <;> cases e
    exact .inr ⟨rfl, rfl⟩
  · rw [List.getElem?_set_ne c] at e; exact .inl ⟨e, c⟩
theorem get_append {l : List Slot} {i : ℕ} {s t u : Slot} (e : t ∈ (l ++ [s])[i]?) (hu : u ∈ l[i]?) : t = u := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hu).1] at e
  exact Option.mem_unique e hu
theorem get_eq {l : List Slot} {i : ℕ} {u : Slot} (hi : i < l.length) (hu : u ∈ l[i]?) : l[i] = u :=
  (List.getElem?_eq_some_iff.1 hu).2
/-- The session after a Reveal that passed. -/
theorem consents {s : Slot} {d x rs} (hs : s.state = .refined d) (n : Next φ h account s.gid a b x s.state) :
    h.Consents φ { h.note φ s.state.waits b s with state := x, touched := now, replies := rs } := by
  rw [hs] at n ⊢
  obtain ⟨v, ρ, ctx, msg, rfl, -, r1, r2, r3, k, k1, k2⟩ := n
  refine ⟨ctx, msg, ?_, by simp [note, r1, r2, State.waits], fun v e => ?_⟩
  · simpa only [(note_keeps _ _).1] using r3
  · cases e; exact ⟨k, by simpa only [(note_keeps _ _).1] using k1, k2⟩
theorem approved_step (i : ℕ) : ∀ s ∈ h.slots[i]?, ∀ s' ∈ (h.request φ account fresh now b).2.slots[i]?,
    (∀ d o, s.state = .committed d → s'.state = .opened o → (s.gid, o.set) ∈ h.sets ∧
      ∃ c ∈ h.callers, c.account = account ∧ ∃ F ∈ c.files, F.gid = s.gid ∧ F.fd = o.fd) ∧
    ∀ d v, s.state = .refined d → s'.state = .revealed v → s'.gid = s.gid ∧ h.Consents φ s' := by
  intro s hs s' hs'
  have same (e : s'.state = s.state ∨ s'.state = .ended) : (∀ d o, s.state = .committed d → s'.state = .opened o → (s.gid, o.set) ∈ h.sets ∧
      ∃ c ∈ h.callers, c.account = account ∧ ∃ F ∈ c.files, F.gid = s.gid ∧ F.fd = o.fd) ∧
      ∀ d v, s.state = .refined d → s'.state = .revealed v → s'.gid = s.gid ∧ h.Consents φ s' :=
    ⟨fun d o e1 e2 => (by rw [e1, e2] at e; rcases e with e | e <;> cases e),
      fun d o e1 e2 => (by rw [e1, e2] at e; rcases e with e | e <;> cases e)⟩
  have D := request_does (φ := φ) (h := h) (account := account) (fresh := fresh) (now := now) (b := b)
  generalize h.request φ account fresh now b = r at D hs'
  cases D with
  | stays | spends | rests => exact same (.inl (by rw [Option.mem_unique hs' hs]))
  | commits => exact same (.inl (by rw [get_append hs' hs]))
  | ends => cases hs'
  | stops =>
    rcases get_set hs' with ⟨e, -⟩ | ⟨-, rfl⟩
    exacts [same (.inl (by rw [Option.mem_unique e hs])), same (.inr rfl)]
  | passes reply a q j x rs hj ha _ n =>
    rcases get_set hs' with ⟨e, -⟩ | ⟨rfl, rfl⟩
    · exact same (.inl (by rw [Option.mem_unique e hs]))
    obtain rfl := get_eq hj hs
    refine ⟨fun d o e1 e2 => ?_, fun d v e1 _ => ⟨(note_keeps _ _).1, consents e1 n⟩⟩
    rw [e1] at n
    obtain ⟨o', ρ, rfl, -, -, r3, F⟩ := n
    cases e2
    exact ⟨r3, _, (caller_mem ha).1, (caller_mem ha).2, F⟩
theorem unstored : Unstored := by
  intro φ h account fresh now b i r s' hs'
  have D : Does φ h account b now r := request_does
  clear_value r
  cases D with
  | stays | spends | rests => exact ⟨fun _ _ => ⟨s', hs', rfl⟩, fun s hs _ _ _ _ => Option.mem_unique hs' hs⟩
  | commits => exact ⟨nofun, fun s hs _ _ _ _ => get_append hs' hs⟩
  | ends => cases hs'
  | stops w a q j hj _ _ _ c =>
    rcases get_set hs' with ⟨e, -⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ _ => ⟨s', e, rfl⟩, fun s hs _ _ _ _ => Option.mem_unique e hs⟩
    · exact ⟨fun _ _ => ⟨_, List.getElem?_eq_getElem hj, rfl⟩, fun s hs f e1 e2 e3 => (e3 (c f (get_eq hj hs ▸ e1) e2)).elim⟩
  | passes reply a q j x rs hj ha _ n =>
    refine ⟨nofun, fun s hs f e1 e2 e3 => ?_⟩
    rcases get_set hs' with ⟨e, -⟩ | ⟨rfl, rfl⟩
    · exact Option.mem_unique e hs
    rw [get_eq hj hs, e1] at n
    obtain ⟨_, -, -, n⟩ := n
    exact (n ⟨e2, e3⟩).elim
theorem fault_ends : let r := h.request φ account fresh now b; r.1 = .error .fault → r.2.ended := by
  intro r e
  have D : Does φ h account b now r := request_does
  clear_value r
  cases D with
  | stays _ c | rests _ _ _ _ _ c => exact (c e).elim
  | spends _ _ _ _ c | stops _ _ _ _ _ c => cases e; exact (c rfl).elim
  | commits | passes => cases e
  | ends => rfl

/-- The approvals stand for the session. -/
def Bound (φ : Fns) (h : Host) (s : Slot) : Prop :=
  (∀ set ∈ s.state.set, s.set = set ∧ (s.gid, set) ∈ h.sets) ∧ (5 ≤ s.state.waits → h.Consents φ s)
theorem Bound.grow {s} (k : Bound φ h s) (g : Grows h.proc h'.proc) (e1 : (s.gid, s.set) ∈ h.sets → (s.gid, s.set) ∈ h'.sets)
    (e2 : ∀ ctx msg, s.message = some (φ.H "filed" [ctx, msg]) → (s.gid, ctx, msg) ∈ h.messages → (s.gid, ctx, msg) ∈ h'.messages) :
    Bound φ h' s :=
  ⟨fun set m => have ⟨p, q⟩ := k.1 set m; ⟨p, p ▸ e1 (p ▸ q)⟩, fun w => have ⟨c, m, p, q, r⟩ := k.2 w
    ⟨c, m, e2 c m q p, q, fun v e => have ⟨x, y, z⟩ := r v e; ⟨x, g _ _ y, z⟩⟩⟩
theorem Bound.next {s : Slot} {x rs} (k : Bound φ h s) (n : Next φ h account s.gid a b x s.state) :
    Bound φ h { h.note φ s.state.waits b s with state := x, touched := now, replies := rs } := by
  have idle {step} (h2 : step ≠ 2) (h4 : step ≠ 4) : h.note φ step b s = s := by
    unfold note; cases h.row s.gid <;> simp [h2, h4]
  cases e : s.state with
  | committed d =>
    rw [e] at n
    obtain ⟨o, ρ, rfl, r1, r2, r3, -⟩ := n
    refine ⟨fun set m => ?_, fun w => by simp [State.waits] at w⟩
    cases m
    exact ⟨by simp [note, r1, r2, State.waits], by simpa only [(note_keeps _ _).1] using r3⟩
  | opened d =>
    rw [e] at n
    obtain ⟨o, rfl, r⟩ := n
    rw [idle (by simp [State.waits]) (by simp [State.waits])]
    exact ⟨fun set m => by cases m; exact k.1 _ (by rw [e, r]; rfl), fun w => by simp [State.waits] at w⟩
  | refined d =>
    refine ⟨fun set m => ?_, fun _ => e ▸ consents e n⟩
    rw [e] at n
    obtain ⟨v, ρ, ctx, msg, rfl, r, r1, -⟩ := n
    cases m
    have := k.1 v.set (by rw [e, r]; rfl)
    simpa [note, r1, State.waits] using this
  | revealed d =>
    rw [e] at n
    obtain ⟨o, rfl, r⟩ := n
    rw [idle (by simp [State.waits]) (by simp [State.waits])]
    have ⟨c, m, p, q, _⟩ := k.2 (by rw [e]; exact le_rfl)
    exact ⟨fun set m => by cases m; exact k.1 _ (by rw [e, r]; rfl), fun _ => ⟨c, m, p, q, nofun⟩⟩
  | flagged d =>
    rw [e] at n
    obtain ⟨o, rfl, r, -⟩ := n
    rw [idle (by simp [State.waits]) (by simp [State.waits])]
    have ⟨c, m, p, q, _⟩ := k.2 (by rw [e]; exact Nat.le_succ 5)
    exact ⟨fun set m => by cases m; exact k.1 _ (by rw [e, r]; rfl), fun _ => ⟨c, m, p, q, nofun⟩⟩
  | ended => rw [e] at n; exact n.elim
theorem count_set {l : List Slot} {i} (hi : i < l.length) {s : Slot} (e : s.account = l[i].account) :
    (l.set i s).countP (·.account = account) = l.countP (·.account = account) := by
  have : (l.set i s).map (·.account) = l.map (·.account) := by
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    simp only [List.getElem_map, List.getElem_set]
    split
    · next c => subst c; exact e
    · rfl
  have k (m : List Slot) : m.countP (·.account = account) = (m.map (·.account)).countP (· = account) := by
    rw [List.countP_map]; rfl
  rw [k, k, this]
theorem mem_modify {l : List Caller} {g : Caller → Caller} {c} (m : c ∈ l.modify a g) : c ∈ l ∨ ∃ ha : a < l.length, c = g l[a] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  rw [List.getElem_modify]
  split
  · next e => subst e; exact .inr ⟨by simpa using hi, rfl⟩
  · exact .inl (List.getElem_mem _)
structure Inv (φ : Fns) (limits : Host.Limits) (h : Host) : Prop where
  slot : ∀ s ∈ h.slots, Bound φ h s
  acc : h.callers.length ≤ h.limits.accounts ∧ h.limits.accounts ≤ limits.accounts
  ses : (h.limits.sessions = limits.sessions ∧ h.limits.bytes = limits.bytes) ∧ ∀ account, h.sessions account ≤ limits.sessions
  fil : h.limits.files = limits.files ∧ ∀ c ∈ h.callers, c.files.length ≤ limits.files
  fin : h.ended → h.limits.accounts = 0 ∧ h.slots = [] ∧ h.proc.keys = []
theorem Inv.none (I : Inv φ limits h) (e : h.ended) : h.caller account = none := by
  have := I.acc.1
  rw [(I.fin e).1, Nat.le_zero, List.length_eq_zero_iff] at this
  rw [caller, this]; rfl
theorem Inv.live (I : Inv φ limits h) (e : h.caller account = some a) {p : Prop} (k : h.ended) : p := by
  rw [I.none k] at e; cases e
theorem Inv.files (I : Inv φ limits h) {g : Caller → Caller} (hg : ∀ c, (g c).files = c.files) :
    ∀ c ∈ h.callers.modify a g, c.files.length ≤ limits.files := fun c m => by
  rcases mem_modify m with m | ⟨_, rfl⟩
  · exact I.fil.2 c m
  · rw [hg]; exact I.fil.2 _ (List.getElem_mem _)
theorem Inv.request (I : Inv φ limits h) : Inv φ limits (h.request φ account fresh now b).2 := by
  have D := request_does (φ := φ) (h := h) (account := account) (fresh := fresh) (now := now) (b := b)
  generalize h.request φ account fresh now b = r at D
  cases D with
  | stays => exact I
  | spends w a q g _ ha k hg =>
    exact ⟨fun s m => (I.slot s m).grow (.of_eq k) id fun _ _ _ => id, by simpa using I.acc, I.ses, ⟨I.fil.1, I.files hg⟩, I.live ha⟩
  | commits reply a q g s d ha k hg lt e1 e2 =>
    refine ⟨fun t m => ?_, by simpa using I.acc, ⟨I.ses.1, fun c => ?_⟩, ⟨I.fil.1, I.files hg⟩, I.live ha⟩
    · rcases List.mem_append.1 m with m | m
      · exact (I.slot t m).grow (.of_eq k) id fun _ _ _ => id
      · rw [List.mem_singleton.1 m]
        exact ⟨fun _ m => (by rw [e2] at m; cases m), fun w => by simp [e2, State.waits] at w⟩
    · have := I.ses.2 c
      rw [I.ses.1.1] at lt
      simp only [sessions, List.countP_append, List.countP_singleton, e1, decide_eq_true_eq] at this lt ⊢
      split
      · next e => subst e; omega
      · omega
  | passes reply a q i x rs hi ha k n =>
    refine ⟨fun t m => ?_, I.acc, ⟨I.ses.1, fun c => le_of_eq_of_le (count_set hi (by exact (note_keeps _ _).2)) (I.ses.2 c)⟩, I.fil, I.live ha⟩
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact (I.slot t m).grow (.of_eq k) id fun _ _ _ => id
    · exact ((I.slot _ (List.getElem_mem hi)).next n).grow (.of_eq k) id fun _ _ _ => id
  | rests r a q i hi _ ha k =>
    exact ⟨fun s m => (I.slot s m).grow (.of_eq k) id fun _ _ _ => id, I.acc, I.ses, I.fil, I.live ha⟩
  | stops w a q i hi _ ha k =>
    refine ⟨fun t m => ?_, I.acc, ⟨I.ses.1, fun c => le_of_eq_of_le (count_set hi (by rfl)) (I.ses.2 c)⟩, I.fil, I.live ha⟩
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact (I.slot t m).grow (.of_eq k) id fun _ _ _ => id
    · exact ⟨nofun, fun w => by simp [State.waits] at w⟩
  | ends => exact ⟨nofun, ⟨le_rfl, Nat.zero_le _⟩, ⟨I.ses.1, fun _ => Nat.zero_le _⟩, ⟨I.fil.1, nofun⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
/-- A call that drops sessions. -/
theorem Inv.drops (I : Inv φ limits h) (q : Slot → Bool) (ms ss)
    (k : ∀ s ∈ h.slots, q s → Bound φ { h with slots := h.slots.filter q, messages := ms, sets := ss } s) :
    Inv φ limits { h with slots := h.slots.filter q, messages := ms, sets := ss } :=
  ⟨fun s m => k s (List.mem_filter.1 m).1 (List.mem_filter.1 m).2, I.acc,
    ⟨I.ses.1, fun c => (List.filter_sublist.countP_le).trans (I.ses.2 c)⟩, I.fil,
    fun e => ⟨(I.fin e).1, by simp [(I.fin e).2.1], (I.fin e).2.2⟩⟩
theorem Inv.refuses (I : Inv φ limits h) (e : h.ended) (account) :
    h.admit account = (.error .refused, h) ∧ (∀ gid n, h.grant account gid n = (.error .refused, h)) ∧
      (∀ gid b, h.install φ account gid b = (.error .refused, h)) ∧
      ∀ fresh now b, h.request φ account fresh now b = (.error .refused, h) := by
  have c := I.none (account := account) e
  refine ⟨?_, fun gid n => ?_, fun gid b => ?_, fun fresh now b => ?_⟩
  · unfold Host.admit need; rw [c, (I.fin e).1, if_neg (by simp), if_neg (by simp)]; rfl
  · unfold Host.grant; rw [c]; rfl
  · unfold Host.install; rw [c]; rfl
  · unfold Host.request; rw [c]
theorem Inv.long (I : Inv φ limits h) (l : limits.bytes < b.length) : ∃ w, h.request φ account fresh now b = (.error w, h) := by
  unfold Host.request
  split
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, if_pos (I.ses.1.2 ▸ l)⟩]
theorem Inv.call {rowOf w w'} (I : Inv φ limits w.host) (c : Host.Call φ rowOf w w') :
    Inv φ limits w'.host ∧ (w.host.ended → w'.host.ended) := by
  have keep (s m) {h' : Host} (g : Grows w.host.proc h'.proc) (e1 : ∀ x ∈ w.host.sets, x ∈ h'.sets)
    (e2 : ∀ x ∈ w.host.messages, x ∈ h'.messages) : Bound φ h' s := (I.slot s m).grow g (e1 _) fun _ _ _ => e2 _
  have refl : Grows w.host.proc w.host.proc := .of_eq rfl
  cases c with
  | takeUp a date =>
    unfold Host.takeUp
    split
    · exact ⟨I, id⟩
    · next n => exact ⟨⟨fun s m => keep s m (grows_takeUp a date) (fun _ => id) fun _ => id, I.acc, I.ses, I.fil, fun e => (n e).elim⟩, id⟩
  | «admit» account =>
    refine ⟨?_, fun e => by rw [(I.refuses e account).1]; exact e⟩
    unfold Host.admit need
    split
    · exact I
    split
    swap
    · exact I
    next lt =>
    refine ⟨fun s m => keep s m (.of_eq (keys_admit account)) (fun _ => id) fun _ => id, ⟨?_, I.acc.2⟩, I.ses, ⟨I.fil.1, fun c m => ?_⟩,
      fun e => by rw [(I.fin e).1] at lt; cases lt⟩
    · show (w.host.callers ++ [_]).length ≤ w.host.limits.accounts
      simpa using lt
    · rcases List.mem_append.1 m with m | m
      · exact I.fil.2 c m
      · rw [List.mem_singleton.1 m]; exact Nat.zero_le _
  | grant account gid n =>
    refine ⟨?_, fun e => by rw [(I.refuses e account).2.1]; exact e⟩
    show Inv φ limits (w.host.grant account gid n).2
    unfold Host.grant
    cases w.host.caller account with
    | none => exact I
    | some a =>
      cases w.host.proc.key gid with
      | none => exact I
      | some x => exact ⟨I.slot, ⟨(List.length_modify ..).trans_le I.acc.1, I.acc.2⟩, I.ses, ⟨I.fil.1, I.files fun _ => rfl⟩, I.fin⟩
  | install account gid b =>
    refine ⟨?_, fun e => by rw [(I.refuses e account).2.2.1]; exact e⟩
    show Inv φ limits (w.host.install φ account gid b).2
    unfold Host.install
    generalize e : (_ >>= _ : Except Why (Bytes × Host)) = r
    rcases r with _ | ⟨x, h⟩
    · exact I
    obtain ⟨a, ha, e⟩ := bind_ok e
    iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    dsimp only at e
    split at e
    · cases e; exact I
    obtain ⟨_, c, e⟩ := bind_ok e
    cases e
    have c := need_ok c
    refine ⟨I.slot, ⟨(List.length_modify ..).trans_le I.acc.1, I.acc.2⟩, I.ses, ⟨I.fil.1, fun c' m => ?_⟩, I.fin⟩
    rcases mem_modify m with m | ⟨_, rfl⟩
    · exact I.fil.2 c' m
    have le := I.fil.2 _ (caller_mem (must_ok ha)).1
    rw [I.fil.1] at c ⊢
    simp only [List.length_append, List.length_singleton]
    split
    · next full =>
      obtain ⟨E, m, fr⟩ := c full
      rw [List.length_eraseP_of_mem m (decide_eq_true fr)]
      have := List.length_pos_of_mem m
      omega
    · omega
  | approveMessage => exact ⟨⟨fun s m => keep s m refl (fun _ => id) fun _ => List.mem_append_left _, I.acc, I.ses, I.fil, I.fin⟩, id⟩
  | withdrawMessage gid ctx msg =>
    refine ⟨I.drops _ _ _ fun s m n => (I.slot s m).grow refl id fun c x q p => List.mem_filter.2 ⟨p, decide_eq_true fun e => ?_⟩, id⟩
    cases e; exact of_decide_eq_true n ⟨rfl, q⟩
  | approveSet gid set =>
    unfold Host.approveSet
    split
    · exact ⟨I, id⟩
    · exact ⟨⟨fun s m => keep s m refl (fun _ => List.mem_append_left _) fun _ => id, I.acc, I.ses, I.fil, I.fin⟩, id⟩
  | withdrawSet gid set =>
    refine ⟨I.drops _ _ _ fun s m n => (I.slot s m).grow refl (fun p => List.mem_filter.2 ⟨p, decide_eq_true fun e => ?_⟩)
      fun _ _ _ => id, id⟩
    cases e; exact of_decide_eq_true n ⟨rfl, rfl⟩
  | expire => exact ⟨I.drops _ _ _ fun s m _ => keep s m refl (fun _ => id) fun _ => id, id⟩
  | sweep => exact ⟨I.drops _ _ _ fun s m _ => keep s m refl (fun _ => id) fun _ => id, id⟩
  | request account fresh now b h' e =>
    subst e
    exact ⟨I.request, fun e => by rw [(I.refuses e account).2.2.2]; exact e⟩
theorem inv (r : Reached φ limits h) : Inv φ limits h := by
  obtain ⟨rowOf, machine, process, w₀, w, e, hw, rfl⟩ := r
  induction hw with
  | refl => rw [e]; exact ⟨nofun, ⟨Nat.zero_le _, le_rfl⟩, ⟨⟨rfl, rfl⟩, fun _ => Nat.zero_le _⟩, ⟨rfl, nofun⟩, nofun⟩
  | tail _ c ih => exact (ih.call c).1
theorem withdrawn : Withdrawn := fun φ limits h gid r => by
  refine ⟨fun set => ⟨fun m => of_decide_eq_true (List.mem_filter.1 m).2 rfl, fun s m e k => ?_⟩,
    fun ctx msg => ⟨fun m => of_decide_eq_true (List.mem_filter.1 m).2 rfl, fun s m e k => ?_⟩⟩
  · exact of_decide_eq_true (List.mem_filter.1 m).2 ⟨e, (((inv r).slot s (List.mem_filter.1 m).1).1 set k).1⟩
  · exact of_decide_eq_true (List.mem_filter.1 m).2 ⟨e, k⟩
end Dutiful
open Dutiful in
theorem duties_all : Duties :=
  ⟨⟨fun _ _ _ _ _ _ => approved_step, fun _ _ _ r => (inv r).slot⟩, withdrawn, unstored,
    fun _ _ _ r => ⟨(inv r).acc.1.trans (inv r).acc.2, (inv r).ses.2, (inv r).fil.2, fun _ _ _ _ => (inv r).long⟩,
    ⟨fun _ _ _ _ _ _ => fault_ends, fun _ _ _ r e => ⟨((inv r).fin e).2.2, ((inv r).fin e).2.1, fun _ _ => if_pos e, (inv r).refuses e,
      fun _ _ _ k c => by subst k; exact ((inv r).call c).2 e⟩⟩, named, single_use⟩
end Refine.RimeEarned
