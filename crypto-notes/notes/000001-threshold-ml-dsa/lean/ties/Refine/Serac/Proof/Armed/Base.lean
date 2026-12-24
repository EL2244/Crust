import Refine.Serac.Statement.Armed
import Refine.NunatakCores.Proof.Armed.Pass
/-! # Lists of known items and pools -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident Stand Due out)
open Refine.NunatakCores.Proof.Armed (out_perm nodup_parts place_inj places_inj)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

/-- b' is tracked, and knows no item or kit that b does not know. -/
def Goes (c : Coordinator) (b b' : Board) : Prop := Tracked c b' ∧ b'.ids ⊆ b.ids ∧ b'.kits ⊆ b.kits

theorem same_of_id {l : List Known} (hn : (l.map (·.id)).Nodup) {a b : Known} (ha : a ∈ l) (hb : b ∈ l) (e : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map hn ha hb e
theorem has_same {l : List Known} (hn : (l.map (·.id)).Nodup) {x i j s t} (p : Has l x i s) (q : Has l x j t) : i = j ∧ s = t := by
  obtain ⟨a, ma, x₁, x₂, x₃⟩ := p
  obtain ⟨b, mb, y₁, y₂, y₃⟩ := q
  have := same_of_id hn ma mb (x₁.trans y₁.symm)
  subst this
  exact ⟨x₂.symm.trans y₂, x₃.symm.trans y₃⟩

theorem lastOf_some {α : Type} {hit : α → Prop} {l : List α} {i : ℕ} (h : lastOf hit l = some i) : ∃ x, l[i]? = some x ∧ hit x := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this).2
theorem lastOf_none {α : Type} {hit : α → Prop} {l : List α} (h : lastOf hit l = none) : ∀ k ∈ l, ¬ hit k := by
  intro k hk e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  have := List.getLast?_eq_none_iff.1 h
  have := List.filter_eq_nil_iff.1 this i (by simpa using hi)
  simp [hi, e] at this

/-- Erasing the place of a name leaves the items with other names. -/
theorem out_mem {l : List Known} (hn : (l.map (·.id)).Nodup) {i : ℕ} {k : Known} (hk : l[i]? = some k) :
    ((out l i).map (·.id)).Nodup ∧ ∀ h, h ∈ out l i ↔ h ∈ l ∧ h.id ≠ k.id := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have p := out_perm l i hi
  have q : l.Perm (l[i] :: l.eraseIdx i) := (List.getElem_cons_eraseIdx_perm hi).symm
  have hn' := (q.map (·.id)).nodup_iff.1 hn
  simp only [List.map_cons, List.nodup_cons] at hn'
  refine ⟨(p.map _).nodup_iff.2 hn'.2, fun h => ?_⟩
  rw [p.mem_iff, q.mem_iff, List.mem_cons]
  constructor
  · intro m
    exact ⟨.inr m, fun e => hn'.1 (e ▸ List.mem_map_of_mem m)⟩
  · rintro ⟨rfl | m, e⟩
    · exact absurd rfl e
    · exact m

theorem spend_spec (b : Board) (hn : b.ids.Nodup) (x : Live) {k : Known} (hk : k ∈ b.items) : ∃ l,
    b.spend k.id x = ({ b with items := l, spent := b.spent ++ if 0 < k.part then [k.id] else [] }, { x with nonce := k.sums }) ∧
    (l.map (·.id)).Nodup ∧ ∀ h, h ∈ l ↔ h ∈ b.items ∧ h.id ≠ k.id := by
  unfold Board.spend
  cases e : placeOf b.items k.id with
  | none => exact absurd rfl (lastOf_none e k hk)
  | some i =>
    obtain ⟨k', hk', i'⟩ := lastOf_some e
    obtain rfl := same_of_id hn (List.mem_of_getElem? hk') hk i'
    exact ⟨out b.items i, by simp [hk'], out_mem hn hk'⟩

theorem pull_spec (hit : Known → Prop) (l : List Known) (list : List Ident) (hn : (l.map (·.id)).Nodup) :
    ((pull hit l list).1.map (·.id)).Nodup ∧ (∀ h ∈ (pull hit l list).1, h ∈ l) ∧ ∀ h ∈ l, ¬ hit h → h ∈ (pull hit l list).1 := by
  unfold pull
  generalize l.length = n
  generalize 0 = i
  induction n generalizing i l list with
  | zero => exact ⟨hn, fun _ m => m, fun _ m _ => m⟩
  | succ n ih =>
    unfold sweep
    split
    · rename_i e
      obtain ⟨k, hk, hs⟩ := e
      obtain ⟨o, m⟩ := out_mem hn hk
      obtain ⟨n', a, c⟩ := ih (out l i) _ o i
      refine ⟨n', fun h x => ((m h).1 (a h x)).1, fun h x s => c h ((m h).2 ⟨x, fun i => s ?_⟩) s⟩
      rw [same_of_id hn x (List.mem_of_getElem? hk) i]; exact hs
    · exact ih l list hn _

theorem restate_ids (l : List Known) (s t : Stand) : (restate l s t).map (·.id) = l.map (·.id) := by
  simp only [restate, List.map_map]; congr 1; funext h; simp only [Function.comp]; split <;> rfl
theorem restate_keeps {l : List Known} {s t : Stand} {h : Known} (m : h ∈ l) (e : h.state ≠ s) : h ∈ restate l s t :=
  List.mem_map.2 ⟨h, m, by simp [e]⟩
/-- Each item of l' has the name, part and sums of an item of l. -/
def Stems (l' l : List Known) : Prop := ∀ h ∈ l', ∃ k ∈ l, h.id = k.id ∧ h.part = k.part ∧ h.sums = k.sums
theorem Stems.of {l' l : List Known} (h : ∀ x ∈ l', x ∈ l) : Stems l' l := fun x m => ⟨x, h x m, rfl, rfl, rfl⟩
theorem restate_stems (l : List Known) (s t : Stand) : Stems (restate l s t) l := fun h m => by
  obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
  refine ⟨k, mk, ?_⟩
  split <;> simp

def kitsOf (P : List Stock) : List Ident := P.flatMap fun s => s.free.map (s.id, ·.1)
/-- The pools P' hold no more than the pools P. -/
def Less (P' P : List Stock) : Prop := (kitsOf P').Sublist (kitsOf P) ∧ ∀ s' ∈ P', ∃ s ∈ P, s'.sums = s.sums ∧ s'.free ⊆ s.free
theorem Less.of {P' P : List Stock} (h : P'.Sublist P) : Less P' P := ⟨h.flatMap _, fun s m => ⟨s, h.subset m, rfl, fun _ x => x⟩⟩
theorem Less.rfl {P : List Stock} : Less P P := .of (.refl _)
/-- An attempt in flight has the sums that it has asked for. -/
def Loaded (c : Coordinator) (l : List Live) : Prop := c.group.profile.kind = .First → ∀ x ∈ l,
  (stages c.group.profile ≤ x.sent → x.kit.Holds (1 + T c.group.profile, 63 + T c.group.profile)) ∧
  (stages c.group.profile < x.sent → x.nonce.Holds (256, 0))
theorem loaded (T : Tracked c b) : Loaded c b.flights := fun k => (T.sums k).flights
theorem Loaded.sub {l l' : List Live} (h : Loaded c l) (s : l' ⊆ l) : Loaded c l' := fun k x m => h k x (s m)

/-- All parts of the invariant but those on pending attempts, if items and pools shrink. -/
theorem shrink {b' : Board} (T : Tracked c b) (hn : b'.ids.Nodup) (back : Stems b'.items b.items) (pools : Less b'.pools b.pools)
    (keys : (b'.pending.map (·.1.key)).Nodup) (finds : ∀ a ∈ b'.pending, Finds (stages c.group.profile) b'.items a) (flights : Loaded c b'.flights)
    (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order ∧ ∀ h ∈ b.items, h.state = .locked → h ∈ b'.items) : Goes c b b' := by
  refine ⟨⟨⟨hn, pools.1.nodup T.apart.2.1, keys⟩, finds, fun k => ⟨fun h m p => ?_, fun s m => ?_, flights k⟩, fun w hw => ?_⟩,
    fun x m => ?_, pools.1.subset⟩
  · obtain ⟨k', mk, -, e, e'⟩ := back h m
    rw [e']; exact (T.sums k).nonces k' mk (e ▸ p)
  · obtain ⟨s', m', e, u⟩ := pools.2 s m
    exact ⟨e ▸ ((T.sums k).pools s' m').1, fun κ x => ((T.sums k).pools s' m').2 κ (u x)⟩
  · obtain ⟨w', hw', e, keep⟩ := work w hw
    obtain ⟨p, q, r⟩ := T.work w' hw'
    rw [e] at p q r
    refine ⟨p, fun a m => ⟨(q a m).1, (q a m).2.1, fun i x hx => ?_⟩, r⟩
    obtain ⟨h, m, y⟩ := (q a m).2.2 i x hx
    exact ⟨h, keep h m y.2.2, y⟩
  · obtain ⟨h, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨k, mk, i, -⟩ := back h m'
    exact List.mem_map.2 ⟨k, mk, i.symm⟩

/-- A tracked board stays tracked if items and pools shrink in this way, and fewer attempts are pending. -/
theorem change {b' : Board} (T : Tracked c b) (hn : b'.ids.Nodup) (back : Stems b'.items b.items) (pools : Less b'.pools b.pools)
    (sub : b'.pending.Subperm b.pending) (bound : ∀ h ∈ b.items, ∀ a ∈ b'.pending, h.state = .bound a.1.key → h ∈ b'.items)
    (flights : Loaded c b'.flights)
    (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order ∧ ∀ h ∈ b.items, h.state = .locked → h ∈ b'.items) : Goes c b b' := by
  refine shrink T hn back pools ?_ (fun a ha i hi hs => ?_) flights work
  · obtain ⟨l, p, s⟩ := sub
    exact (p.map _).nodup_iff.1 ((s.map _).nodup T.apart.2.2)
  · obtain ⟨h, m, x⟩ := T.finds a (sub.subset ha) i hi hs
    exact ⟨h, bound h m a ha x.2.2, x⟩

theorem Goes.trans {a d : Board} (x : Goes c a b) (y : Goes c b d) : Goes c a d :=
  ⟨y.1, fun _ m => x.2.1 (y.2.1 m), fun _ m => x.2.2 (y.2.2 m)⟩
theorem refl (T : Tracked c b) : Goes c b b := ⟨T, fun _ m => m, fun _ m => m⟩

/-- The same items and pools, and fewer attempts. -/
theorem fewer {b' : Board} (T : Tracked c b) (items : b'.items = b.items) (pools : b'.pools = b.pools) (sub : b'.pending.Subperm b.pending)
    (flights : Loaded c b'.flights) (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order) : Goes c b b' :=
  change T (by simpa [Board.ids, items] using T.apart.1) (.of fun h m => items ▸ m) (pools ▸ .rfl) sub
    (fun h m _ _ _ => items ▸ m) flights fun w hw => let ⟨w', a, e⟩ := work w hw; ⟨w', a, e, fun h m _ => items ▸ m⟩

theorem fewer' {b' : Board} (T : Tracked c b) (items : b'.items = b.items) (pools : b'.pools = b.pools) (sub : b'.pending.Subperm b.pending)
    (flights : Loaded c b'.flights) (work : ∀ w ∈ b'.work, ∃ w' ∈ b.work, w'.order = w.order) : Tracked c b' :=
  (fewer T items pools sub flights work).1

/-- The two boards agree on all that the invariant reads. -/
def Alike (b b' : Board) : Prop := b'.items = b.items ∧ b'.pools = b.pools ∧ b'.ready = b.ready ∧ b'.current = b.current ∧ b'.ahead = b.ahead ∧
  b'.work = b.work
theorem unread {b' : Board} (T : Tracked c b) (h : Alike b b' := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) : Goes c b b' :=
  have e : b'.flights = b.flights := by simp [Board.flights, h.2.2.2.1, h.2.2.2.2.1]
  fewer T h.1 h.2.1 (by simp [Board.pending, e, h.2.2.1, List.Subperm.refl]) (e ▸ loaded T) fun w hw => ⟨w, h.2.2.2.2.2 ▸ hw, rfl⟩
theorem still {b' : Board} (T : Tracked c b) (h : Alike b b' := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) : Tracked c b' := (unread T h).1
/-- Goes reads the names of the first board alone. -/
theorem via {d : Board} (a : Board) (F : Goes c a d) (e : a.items = b.items := by rfl) (e' : a.pools = b.pools := by rfl) : Goes c b d :=
  ⟨F.1, by simpa [Board.ids, e] using F.2.1, by simpa [Board.kits, e'] using F.2.2⟩

/-- An attempt that is not pending may be closed. -/
theorem close (T : Tracked c b) (x : Live) (h : ∀ a ∈ b.pending, a.1.key ≠ x.of.key) : Goes c b (b.close x) :=
  change T (by simp only [Board.ids, Board.close, restate_ids]; exact T.apart.1) (restate_stems _ _ _) .rfl
    (List.Subperm.refl _) (fun k m a ha s => restate_keeps m (by rw [s]; simpa using h a ha)) (loaded T :)
    fun w hw => ⟨w, hw, rfl, fun k m s => restate_keeps m (by simp [s])⟩
theorem cut (T : Tracked c b) (x : Live) (h : ∀ a ∈ b.pending, a.1.key ≠ x.of.key) : Goes c b (b.cut x) :=
  (close T x h).trans (unread (close T x h).1)

end Refine.Serac.Proof.Armed
