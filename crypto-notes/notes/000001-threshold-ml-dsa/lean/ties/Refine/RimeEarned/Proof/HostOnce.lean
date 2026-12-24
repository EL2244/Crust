import Refine.RimeEarned.Statement.HostOnce
import Refine.RimeEarned.Proof.HostBound.Counts
/-! # The host uses each state once -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped Host Rations List
namespace Uses
section
variable {α β : Type} {P : (α × α) × β → Bool}
theorem changes_push (hP : ∀ x n, P ((x, x), n) = false) (l : List α) (ns : List β) (e : ns.length = l.length) (d s m) :
    (((l ++ [d]).zip (l ++ [s])).zip (ns ++ [m])).filter P = [((d, s), m)].filter P := by
  induction l generalizing ns with
  | nil => obtain rfl := List.length_eq_zero_iff.1 e; rfl
  | cons x l ih => cases ns with
    | nil => cases e
    | cons n ns => simp only [List.cons_append, List.zip_cons_cons, List.filter_cons, hP, ih ns (by simpa using e)]; simp
theorem changes_none (hP : ∀ x n, P ((x, x), n) = false) (l : List α) (ns : List β) (d) :
    (((l ++ [d]).zip l).zip ns).filter P = [] := by
  induction l generalizing ns with
  | nil => simp
  | cons x l ih => cases ns with
    | nil => simp
    | cons n ns => simp only [List.cons_append, List.zip_cons_cons, List.filter_cons, hP, ih ns]; simp
theorem changes_set (hP : ∀ x n, P ((x, x), n) = false) (l : List α) (ns : List β) (i) (hi : i < l.length) (hn : i < ns.length)
    (d s m) : (((l ++ [d]).zip (l.set i s)).zip (ns ++ [m])).filter P = [((l[i], s), ns[i])].filter P := by
  induction l generalizing ns i with
  | nil => cases hi
  | cons x l ih => cases ns with
    | nil => cases hn
    | cons n ns => cases i with
      | zero => simp only [List.cons_append, List.set_cons_zero, List.zip_cons_cons, List.filter_cons, changes_none hP,
          List.getElem_cons_zero, List.filter_nil]
      | succ i =>
        simp only [List.cons_append, List.set_cons_succ, List.zip_cons_cons, List.getElem_cons_succ]
        rw [List.filter_cons, hP, ih ns i (by simpa using hi) (by simpa using hn)]; simp
theorem mem_zip_set {l : List α} {ns : List β} (nd : ns.Nodup) {i} (hn : i < ns.length) {s x} (m : x ∈ (l.set i s).zip ns) :
    x = (s, ns[i]) ∨ x ∈ l.zip ns ∧ x.2 ≠ ns[i] := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 m
  simp only [List.length_zip, List.length_set, lt_min_iff] at hk
  rw [List.getElem_zip, List.getElem_set]
  split_ifs with c
  · subst c; exact .inl rfl
  · refine .inr ⟨List.mem_iff_getElem.2 ⟨k, by simp [hk], List.getElem_zip⟩, fun e => c ?_⟩
    exact ((nd.getElem_inj_iff).1 e).symm
end
variable {φ : Fns} {account gid b : Bytes} {h : Host} {t : Trace}
theorem map_next {α β : Type} {f : α → β} {s : Step α} {x z} (e : s.map f = .next x z) : ∃ y, s = .next y z ∧ x = f y := by
  cases s <;> cases e; exact ⟨_, rfl, rfl⟩
theorem runs_next {α : Type} {n : Name} {p account} {r : Except Why (α × Bytes × Process)} {x z}
    (e : (n.runs p account r).1 = .next x z) : ∃ q, r = .ok (x, z, q) := by
  rcases runs_cases n p account r with c | ⟨_, _, q, -, k, c⟩
  · exact absurd e (c.1 _ _)
  · rw [c] at e; cases e; exact ⟨q, k⟩
/-- A step goes on to a later step, or it is Respond, which flags nothing new. -/
theorem follows {a x x' z} (e : (h.step φ account gid a b x).1 = .next x' z) :
    x ≠ .ended ∧ (x.waits < x'.waits ∨ x.waits = 6 ∧ x'.waits = 6 ∧ ∀ j, x.ready j = none → x'.ready j = none) := by
  cases x with
  | committed d =>
    simp only [Host.step] at e
    split at e
    · obtain ⟨y, -, rfl⟩ := map_next e; exact ⟨nofun, .inl (by simp [State.waits])⟩
    · cases e
  | opened d =>
    simp only [Host.step] at e
    generalize h.file a gid d.fd = o at e
    cases o
    · cases e
    · obtain ⟨y, -, rfl⟩ := map_next e; exact ⟨nofun, .inl (by simp [State.waits])⟩
  | refined d =>
    simp only [Host.step] at e
    generalize Option.filter _ _ = o at e
    cases o
    · cases e
    · obtain ⟨y, -, rfl⟩ := map_next e; exact ⟨nofun, .inl (by simp [State.waits])⟩
  | revealed d => obtain ⟨y, -, rfl⟩ := map_next e; exact ⟨nofun, .inl (by simp [State.waits])⟩
  | flagged d =>
    simp only [Host.step, Flagged.respond] at e
    split_ifs at e
    · cases e
    obtain ⟨y, e', rfl⟩ := map_next e
    obtain ⟨q, k⟩ := runs_next e'
    iterate 4 obtain ⟨_, -, k⟩ := bind_ok k
    cases k
    refine ⟨nofun, .inr ⟨rfl, rfl, fun j hj => ?_⟩⟩
    simp only [State.ready] at hj ⊢
    split_ifs
    exacts [rfl, hj]
  | ended => cases e
/-- The change u lies before the state x. -/
def Before (u : Use) (x : State) : Prop :=
  u.before.waits < x.waits ∨ u.before.waits = 6 ∧ x.waits = 6 ∧ ∀ j, u.answers j → x.ready j = none
def Live (uses : List Use) (x : Slot × ℕ) : Prop := x.1.state ≠ .ended →
  (∃ u ∈ uses, u.label = x.2 ∧ u.after = x.1.state) ∧ ∀ u ∈ uses, u.label = x.2 → Before u x.1.state
def Good (φ : Fns) (uses : List Use) : Prop :=
  ∀ u earlier, u :: earlier <:+ uses → u.Comes φ earlier ∧ ∀ v ∈ earlier, v.label = u.label → u.After v
structure Inv (φ : Fns) (t : Trace) : Prop where
  len : t.names.length = t.host.slots.length
  nodup : t.names.Nodup
  names : ∀ n ∈ t.names, n < t.made
  uses : ∀ u ∈ t.uses, u.label < t.made
  live : ∀ x ∈ t.host.slots.zip t.names, Live t.uses x
  good : Good φ t.uses
theorem Good.cons {uses u} (g : Good φ uses) (c : u.Comes φ uses) (a : ∀ v ∈ uses, v.label = u.label → u.After v) :
    Good φ (u :: uses) := fun v e m => by
  rcases List.suffix_cons_iff.1 m with m | m
  · cases m; exact ⟨c, a⟩
  · exact g v e m
theorem Live.cons {uses x} {u : Use} (l : Live uses x) (c : x.2 ≠ u.label) : Live (u :: uses) x := fun k =>
  ⟨let ⟨v, m, e⟩ := (l k).1; ⟨v, .tail _ m, e⟩, fun v m e => by
    rcases List.mem_cons.1 m with rfl | m
    · exact absurd e.symm c
    · exact (l k).2 v m e⟩
theorem Inv.drop (I : Inv φ t) (p : Slot → Bool) (e : h.slots = t.host.slots.filter p) : Inv φ (t.next h) := by
  unfold Trace.next
  rw [if_pos (e ▸ List.filter_sublist)]
  generalize hZ : (t.host.slots.zip t.names).filter (·.1 ∈ h.slots) = Z
  have sub : Z <+ t.host.slots.zip t.names := hZ ▸ List.filter_sublist
  have fst : Z.map (·.1) = h.slots := by
    have : Z.map Prod.fst = ((t.host.slots.zip t.names).map Prod.fst).filter (· ∈ h.slots) := by
      rw [List.filter_map, ← hZ]; rfl
    rw [List.map_fst_zip I.len.ge] at this
    refine this.trans (.trans (List.filter_congr fun s m => ?_) e.symm)
    simp [e, m]
  have snd : Z.map (·.2) <+ t.names := by
    have := sub.map Prod.snd
    rwa [List.map_snd_zip I.len.le] at this
  refine ⟨by simp [← fst], I.nodup.sublist snd, fun n m => I.names n (snd.subset m), I.uses, fun x m => ?_, I.good⟩
  dsimp only at m
  rw [← fst, List.zip_map'] at m
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  exact I.live y (sub.subset m')
theorem Inv.set (I : Inv φ t) {i s} (hi : i < t.host.slots.length) (e : h.slots = t.host.slots.set i s)
    (k : s.state = .ended ∨ ∃ account gid a b z, (t.host.step φ account gid a b t.host.slots[i].state).1 = .next s.state z) :
    Inv φ (t.next h) := by
  by_cases c : h.slots <+ t.host.slots
  · exact I.drop (fun _ => true) (by rw [c.eq_of_length (by simp [e])]; simp)
  have hn : i < t.names.length := I.len ▸ hi
  have ne : t.host.slots[i] ≠ s := fun x => c (by rw [e, ← x, List.set_getElem_self])
  have old := I.live (t.host.slots[i], t.names[i]) (List.mem_iff_getElem.2 ⟨i, by simp [hi, hn], List.getElem_zip⟩)
  unfold Trace.next
  rw [if_neg c]
  dsimp only
  rw [e, changes_set (by simp) _ _ i hi hn, List.take_left' (by simp [I.len])]
  have lt (n) (m : n ∈ t.names) := Nat.lt_succ_of_lt (I.names n m)
  have lu (u) (m : u ∈ t.uses) := Nat.lt_succ_of_lt (I.uses u m)
  rcases k with k | ⟨account, gid, a, b, z, k⟩
  · rw [List.filter_cons_of_neg (by simp [k])]
    refine ⟨by simp [e, I.len], I.nodup, lt, lu, fun x m => ?_, I.good⟩
    rcases mem_zip_set I.nodup hn (e ▸ m) with rfl | m
    · exact fun n => absurd k n
    · exact I.live x m.1
  obtain ⟨f1, f2⟩ := follows k
  obtain ⟨o1, o2⟩ := old f1
  have live : s.state ≠ .ended := fun x => by rw [x] at f2; simp [State.waits] at f2
  rw [List.filter_cons_of_pos (by simp [ne, live])]
  refine ⟨by simp [e, I.len], I.nodup, lt, fun u m => ?_, fun x m => ?_, I.good.cons (.inr ⟨o1, _, _, _, _, _, k⟩) fun v m n => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact lt _ (List.getElem_mem hn)
    · exact lu u m
  · rcases mem_zip_set I.nodup hn (e ▸ m) with rfl | m
    · refine fun _ => ⟨⟨_, .head _, rfl, rfl⟩, fun v m n => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact f2.imp id fun f => ⟨f.1, f.2.1, fun j a => a.2⟩
      · rcases o2 v m n with o | o <;> rcases f2 with f | f
        · exact .inl (o.trans f)
        · exact .inl (o.trans_eq (f.1.trans f.2.1.symm))
        · exact .inl ((o.1.trans o.2.1.symm).trans_lt f)
        · exact .inr ⟨o.1, f.2.1, fun j a => f.2.2 j (o.2.2 j a)⟩
    · exact (I.live x m.1).cons m.2
  · refine (o2 v m n).imp id fun o => ⟨o.1, o.2.1, fun j a => ?_⟩
    have := a.2.1
    rw [o.2.2 j a.1] at this
    cases this
theorem Inv.push (I : Inv φ t) {s d fresh z} (e : h.slots = t.host.slots ++ [s]) (k : s.state = .committed d)
    (c : (commit φ t.host.proc account fresh b).1 = .ok (d, z)) : Inv φ (t.next h) := by
  have ne : default ≠ s := fun x => by rw [← x] at k; cases k
  unfold Trace.next
  rw [if_neg fun x => by have := x.length_le; simp [e] at this]
  dsimp only
  rw [e, changes_push (by simp) _ _ I.len, List.take_of_length_le (by simp [I.len]), List.filter_cons_of_pos (by simp [ne, k])]
  have fresh (v) (m : v ∈ t.uses) : v.label ≠ t.made := (I.uses v m).ne
  refine ⟨by simp [e, I.len], ?_, fun n m => ?_, fun u m => ?_, fun x m => ?_,
    I.good.cons (.inl ⟨fresh, rfl, _, _, _, _, _, c, k⟩) fun v m n => absurd n (fresh v m)⟩
  · exact List.nodup_append.2 ⟨I.nodup, List.nodup_singleton _, fun n m _ x => by
      rw [List.mem_singleton.1 x]; exact (I.names n m).ne⟩
  · rcases List.mem_append.1 m with m | m
    · exact Nat.lt_succ_of_lt (I.names n m)
    · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
  · rcases List.mem_cons.1 m with rfl | m
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (I.uses u m)
  · dsimp only at m
    rw [e, List.zip_append I.len.symm] at m
    rcases List.mem_append.1 m with m | m
    · exact (I.live x m).cons (I.names _ (List.of_mem_zip m).2).ne
    · obtain rfl := List.mem_singleton.1 m
      refine fun _ => ⟨⟨_, .head _, rfl, rfl⟩, fun v m n => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl (by dsimp only; rw [k]; exact Nat.zero_lt_two)
      · exact absurd n (fresh v m)
theorem tries_slots {α : Type} (r : Except Why (α × Host)) (hr : ∀ x h', r = .ok (x, h') → h'.slots = h.slots) :
    (h.tries r).2.slots = h.slots := by
  rcases r with e | ⟨x, h'⟩
  exacts [rfl, hr x h' rfl]
theorem Inv.call (I : Inv φ t) {rowOf w w'} (hw : t.host = w.host) (c : Call φ rowOf w w') : Inv φ (t.next w'.host) := by
  have same {h : Host} (e : h.slots = w.host.slots) : Inv φ (t.next h) := I.drop (fun _ => true) (by simp [e, hw])
  have drop {h : Host} (p) (e : h.slots = w.host.slots.filter p) : Inv φ (t.next h) := I.drop p (hw ▸ e)
  cases c with
  | takeUp a date row => exact same (by unfold Host.takeUp; split_ifs <;> rfl)
  | «admit» account =>
    refine same (tries_slots _ fun x h e => ?_)
    split_ifs at e
    · cases e; rfl
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e; rfl
  | grant account gid n =>
    refine same (tries_slots _ fun x h e => ?_)
    iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
    cases e; rfl
  | install account gid b =>
    refine same (tries_slots _ fun x h e => ?_)
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    dsimp only at e
    split at e
    · cases e; rfl
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e; rfl
  | approveMessage gid ctx msg => exact same rfl
  | withdrawMessage gid ctx msg => exact drop _ rfl
  | approveSet gid set => exact same (by unfold approveSet; split_ifs <;> rfl)
  | withdrawSet gid set => exact drop _ rfl
  | expire account cm => exact drop _ rfl
  | sweep before => exact drop _ rfl
  | request account fresh now b h e =>
    have D := does (φ := φ) (h := w.host) (account := account) (b := b) fresh now
    subst e
    dsimp only
    rw [← hw] at D ⊢
    cases D with
    | idle e => exact same (hw ▸ e)
    | ends i _ hi _ e => exact I.set hi e (.inl rfl)
    | fault _ _ e => exact I.drop (fun _ => false) (by simp [e])
    | begins s d z _ _ e _ k _ c => exact I.push e k c
    | passes i a s z hi _ _ _ e _ _ _ k => exact I.set hi e (.inr ⟨_, _, _, _, _, k⟩)
theorem next_host : (t.next h).host = h := by unfold Trace.next; split_ifs <;> rfl
end Uses
theorem single_use : SingleUse := by
  intro φ rowOf w t tr
  have I : t.host = w.host ∧ Uses.Inv φ t := by
    induction tr with
    | start => exact ⟨rfl, rfl, .nil, fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m),
        fun _ _ m => by simp at m⟩
    | call _ c ih => exact ⟨Uses.next_host, ih.2.call ih.1 c⟩
  exact ⟨I.1, I.1 ▸ I.2.len, I.2.nodup, I.2.good⟩
end Refine.RimeEarned
