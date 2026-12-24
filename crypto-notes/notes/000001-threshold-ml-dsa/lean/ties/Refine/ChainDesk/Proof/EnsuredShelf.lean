import Refine.ChainDesk.Proof.EnsuredGood
/-! # Digests, replies and grants -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Post Place Entry Parties Dig partOf rank)
set_option linter.unusedSectionVars false

theorem look_filter_val {K V : Type} [LinearOrder K] {m : List (K × V)} (h : Rises m) (q : K × V → Bool) (k : K) :
    look (m.filter q) k = (look m k).filter fun v => q (k, v) := by
  cases o : look m k with
  | none => exact look_eq_none.2 fun x hx => look_eq_none.1 o x (List.mem_filter.1 hx).1
  | some v =>
    by_cases c : q (k, v)
    · rw [Option.filter_some, if_pos c]; exact look_of_mem (h.filter q) (List.mem_filter.2 ⟨mem_of_look o, c⟩)
    · rw [Option.filter_some, if_neg c]
      refine look_eq_none.2 fun x hx e => c ?_
      have := Rises.eq_of_key h (List.mem_filter.1 hx).1 (mem_of_look o) e
      exact this ▸ (List.mem_filter.1 hx).2
theorem mapM_some {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β), l.mapM f = some r →
    List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by cases h; exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .cons hb (mapM_some f l t ht)
theorem mem_placed {posts : ℕ → Option Place} {x : ℕ × Place} (h : x ∈ placed posts) : posts x.1 = some x.2 ∧ 1 ≤ x.1 := by
  obtain ⟨j, hj, e⟩ := List.mem_filterMap.1 h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨ha, (List.mem_range'_1.1 hj).1⟩

theorem mem_those {c : Session} {p : Place → Prop} {i : ℕ} : i ∈ c.those p ↔ (1 ≤ i ∧ i ≤ c.rules.n) ∧ ∃ a ∈ c.posts i, p a := by
  simp only [Session.those, Finset.mem_filter, Finset.mem_Icc]

variable {P : Type} [LinearOrder P]

namespace Shelf
variable {s : Shelf P}
theorem holds_iff {n : Name} : s.Holds n ↔ (s.bytes n).isSome := by simp [Holds, bytes]
theorem bytes_change (s : Shelf P) (n : Name) (f : Piece → Piece) (hb : ∀ x, (f x).bytes = x.bytes) (m : Name) :
    (s.change n f).bytes m = s.bytes m := by
  unfold change bytes
  cases o : look s.pieces n with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.getD_some, look_put]
    split_ifs with c
    · rw [c, o]; simp [hb]
    · rfl
theorem bytes_renew (s : Shelf P) (n since m) : (s.renew n since).bytes m = s.bytes m := 
  s.bytes_change n (fun x => { x with since := max x.since since }) (fun _ => rfl) m
theorem bytes_put (s : Shelf P) (n b since m) :
    (s.put n b since).bytes m = if m = n ∧ s.bytes n = none then some b else s.bytes m := by
  unfold put
  split_ifs with c d d
  · rw [holds_iff, d.2] at c; cases c
  · exact s.bytes_renew ..
  · simp [bytes, look_put, d.1]
  · have : m ≠ n := fun e => d ⟨e, by simpa [holds_iff] using c⟩
    simp [bytes, look_put, this]
theorem head_congr {s' : Shelf P} (st) (p : Post) (h : s'.bytes (named 0 p.digest) = s.bytes (named 0 p.digest)) :
    s'.head st p = s.head st p := by rw [head, h, head]

theorem sound_change {hash} (h : s.Sound hash) (n : Name) (f : Piece → Piece) (hb : ∀ x, (f x).bytes = x.bytes) :
    (s.change n f).Sound hash := by
  unfold change
  cases o : look s.pieces n with
  | none => exact h
  | some x =>
    intro y hy
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    exacts [by simpa [hb] using h _ (mem_of_look o), h y hy]
theorem sound_put {hash} (h : s.Sound hash) {n b} (hn : Named hash n b) (since) : (s.put n b since).Sound hash := by
  unfold put
  split_ifs
  · exact sound_change h _ _ fun _ => rfl
  · intro y hy
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    exacts [hn, h y hy]
theorem vote_pieces (s : Shelf P) (v h d b) : (s.vote v h d b).bundles = s.bundles ∧
    ((s.vote v h d b).pieces = ChainStreams.Spec.put s.pieces (toLex (5, d)) ⟨b, h, none⟩ ∨
      ∃ old, (s.vote v h d b).pieces = erase (ChainStreams.Spec.put s.pieces (toLex (5, d)) ⟨b, h, none⟩) (toLex (5, old))) := by
  unfold vote
  dsimp only
  split
  · split_ifs
    exacts [⟨rfl, .inr ⟨_, rfl⟩⟩, ⟨rfl, .inl rfl⟩]
  · exact ⟨rfl, .inl rfl⟩

variable (st : setup.Setup) (void : Dig)

/-- A final block renews pieces, may forget and clear, and then grants. -/
theorem finalized_ind (s : Shelf P) (c : Session) (h me : ℕ) (w : Option ℕ) (I J : Shelf P → Prop) (h0 : I s)
    (hr : ∀ t n r, I t → I (t.renew n r))
    (hf : c.since = h ∧ c.stage = .posts → ∀ t r, I t → J { t.forget r 0 with bundles := [], turn := t.turn + 1 })
    (hn : ¬ (c.since = h ∧ c.stage = .posts) → ∀ t, I t → J t) (hg : ∀ t n S r, J t → J (t.grant n S r)) :
    J (s.finalized st c h me w) := by
  unfold finalized
  dsimp only
  refine foldl_ind J _ _ _ ?_ fun t ht a _ => foldl_ind J _ _ _ (hg _ _ _ _ ht) fun t ht _ _ => hg _ _ _ _ ht
  have a : I (((c.closed.map placed).getD []).foldl (fun s => s.count st me (c.round - 1)) s) := by
    refine foldl_ind I _ _ _ h0 fun t ht x _ => ?_
    unfold count
    dsimp only
    cases (t.head st x.2.post).bind fun b => partOf (nums b) me with
    | none => exact hr _ _ _ ht
    | some d => exact hr _ _ _ (hr _ _ _ ht)
  generalize List.foldl _ s _ = s1 at a ⊢
  have b : J (if c.since = h ∧ c.stage = .posts then
      { s1.forget (some (min (c.round - 2) (w.getD c.round))) 0 with bundles := [], turn := s1.turn + 1 } else s1) := by
    split_ifs with q
    exacts [hf q _ _ a, hn q _ a]
  generalize (if c.since = h ∧ c.stage = .posts then _ else s1) = s2 at b ⊢
  split_ifs
  exacts [foldl_ind J _ _ _ b fun t ht _ _ => hg _ _ _ _ ht, b]

theorem part_ok {p : Post} {j : ℕ} {b : Bytes} (h : s.part st void p j = .ok b) : s.Has st void p j := by
  unfold part at h
  split at h
  · cases h
  · rename_i signed e
    refine ⟨signed, e, fun d hd => ?_⟩
    by_cases c : d = void
    · exact .inl c
    · rw [Option.mem_def.1 hd, Option.filter_some, if_pos (by simpa using c)] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i e'; exact .inr (by rw [holds_iff, e']; rfl)

theorem reply_receipt {c : Session} {me : ℕ} {e : Entry} {w : Bool} (h : (s.reply st void c me).2.1 = .receipt e w) :
    c.Listed me ∧ ¬ c.Done ∧
    (c.stage = .heads ∧ e = .heads c.round me (c.those fun a => (s.head st a.post).isSome)
        (c.those (fun a => s.HasPart st void a.post me) ∩ c.bound) [] ∨
      c.stage = .bundles ∧
        e = .bundles c.round me (((placed c.posts).filter (s.tested c.round · = some true)).map (·.1)).toFinset []) := by
  unfold reply at h
  by_cases q : ¬ c.Listed me ∨ c.Done
  · rw [if_pos q] at h; cases h
  · rw [if_neg q] at h
    rw [not_or, not_not] at q
    refine ⟨q.1, q.2, ?_⟩
    split at h
    · cases h
    · cases h; exact .inl ⟨‹_›, rfl⟩
    · split at h
      · cases h
      · dsimp only at h
        generalize List.mapM (m := Option) _ _ = o at h
        cases o <;> cases h
    · cases h; exact .inr ⟨‹_›, rfl⟩
theorem mem_passed {c : Session} {i : ℕ}
    (h : i ∈ (((placed c.posts).filter (s.tested c.round · = some true)).map (·.1)).toFinset) : 1 ≤ i ∧
    ∃ a ∈ c.posts i, ∃ x ∈ a.shown, look s.bundles (shown c.round i x.2) = some (some true) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  obtain ⟨hy, t⟩ := List.mem_filter.1 hy
  obtain ⟨x, hx, t⟩ := Option.bind_eq_some_iff.1 (of_decide_eq_true t)
  exact ⟨(mem_placed hy).2, y.2, (mem_placed hy).1, x, hx, Option.join_eq_some_iff.1 t⟩
end Shelf

theorem digests : Digests := by
  intro P _ hash s h
  refine ⟨fun n b since hn => Shelf.sound_put h hn since, fun _ _ _ => h, fun _ x hx => h x (List.mem_filter.1 hx).1,
    fun v ht d b x hx => ?_, fun n b => Shelf.sound_change h _ _ fun _ => rfl, fun st c ht me w => ?_,
    fun st void c me => ?_, fun key turn parts => ?_⟩
  · have : x ∈ put s.pieces (toLex (5, d)) ⟨b, ht, none⟩ := by
      rcases (s.vote_pieces v ht d b).2 with e | ⟨old, e⟩ <;> rw [e] at hx
      exacts [hx, (mem_erase.1 hx).1]
    rcases mem_put.1 this with rfl | ⟨hx, -⟩
    exacts [fun c => absurd c (by show ¬ 5 < 3; omega), h x hx]
  · exact s.finalized_ind st c ht me w (·.Sound hash) (·.Sound hash) h
      (fun _ _ _ a => Shelf.sound_change a _ _ fun _ => rfl) (fun _ _ _ a x hx => a x (List.mem_filter.1 hx).1)
      (fun _ _ a => a) fun _ _ _ _ a => a
  · rcases s.reply_shelf st void c me with e | e
    · rw [e.1]; exact h
    · rw [e.2.2]; exact h
  · unfold Shelf.unbundled
    split_ifs
    · refine foldl_ind (fun t : Shelf P => t.Sound hash) _ _ _ h fun t ht x hx => Shelf.sound_put ht ?_ _
      cases parts with
      | none => simp at hx
      | some l =>
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact fun _ => rfl
    · exact h

theorem Shelf.voted_change {s : Shelf P} (h : s.Voted) (n : Name) (f : Piece → Piece) : (s.change n f).Voted := by
  unfold Shelf.change
  cases o : look s.pieces n with
  | none => exact h
  | some x =>
    intro y hy
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    exacts [h (_, x) (mem_of_look o), h y hy]
theorem Shelf.voted_put {s : Shelf P} (h : s.Voted) {n : Name} (hn : n.kind ≠ 5) (b since) : (s.put n b since).Voted := by
  unfold Shelf.put
  split_ifs
  · exact Shelf.voted_change h _ _
  · intro y hy
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    exacts [fun c => absurd c hn, h y hy]
theorem name_five {n : Name} (h : n.kind = 5) : n = toLex (5, n.digest) := h ▸ rfl
theorem Shelf.voted_vote {s : Shelf P} (h : s.Voted) (v ht d b) : (s.vote v ht d b).Voted := by
  have all : ∀ x ∈ ChainStreams.Spec.put s.pieces (toLex (5, d)) (⟨b, ht, none⟩ : Piece), x.1.kind = 5 →
      ∃ y ∈ (if s.Holds (toLex (5, d)) then s.voted else s.voted ++ [(d, v)]), y.1 = x.1.digest := by
    intro x hx k
    rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    · split_ifs with q
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 q
        exact h (_, z) (mem_of_look hz) rfl
      · exact ⟨(d, v), by simp, rfl⟩
    · obtain ⟨y, hy, e⟩ := h x hx k
      exact ⟨y, by split_ifs <;> simp [hy], e⟩
  unfold Shelf.vote
  dsimp only
  split
  · rename_i old later e
    rw [e] at all
    split_ifs
    · intro x hx k
      obtain ⟨hx, ne⟩ := mem_erase.1 hx
      obtain ⟨y, hy, q⟩ := all x hx k
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [absurd (by rw [q]; exact name_five k) ne, ⟨y, hy, q⟩]
    · exact all
  · rename_i e
    rw [e] at all
    intro x hx k
    simpa using all x hx k

theorem Shelf.vote_bytes {s : Shelf P} {B : ℕ} (g : s.Good B) (v ht d b) :
    (¬ s.Holds (toLex (5, d)) → (∀ y ∈ s.voted, y.1 ≠ d) → (s.vote v ht d b).bytes (toLex (5, d)) = some b) ∧
    ∀ n, n ≠ toLex (5, d) → (∀ y ∈ s.voted.head?, n ≠ toLex (5, y.1)) → (s.vote v ht d b).bytes n = s.bytes n := by
  have key : (s.vote v ht d b).pieces = ChainStreams.Spec.put s.pieces (toLex (5, d)) ⟨b, ht, none⟩ ∨
      ∃ y ∈ s.voted.head?, (s.vote v ht d b).pieces =
        erase (ChainStreams.Spec.put s.pieces (toLex (5, d)) ⟨b, ht, none⟩) (toLex (5, y.1)) := by
    unfold Shelf.vote
    dsimp only
    split
    · rename_i old later e
      split_ifs with q
      · refine .inr ⟨old, ?_, rfl⟩
        split_ifs at e
        · rw [e]; rfl
        · cases hv : s.voted with
          | nil => rw [hv] at e; cases e; simp at q
          | cons z l => rw [hv] at e; cases e; rfl
      · exact .inl rfl
    · exact .inl rfl
  unfold Shelf.bytes
  refine ⟨fun _ hn => ?_, fun n hn ho => ?_⟩ <;> rcases key with e | ⟨y, hy, e⟩ <;> rw [e]
  · simp [look_put]
  · have : (toLex (5, d) : Name) ≠ toLex (5, y.1) := fun q =>
      hn y (List.mem_of_mem_head? hy) (congrArg Name.digest q).symm
    simp [look_erase, look_put, this]
  · rw [look_put, if_neg hn]
  · rw [look_erase, if_neg (ho y hy), look_put, if_neg hn]

theorem served : Served := by
  intro P _ B s g h
  refine ⟨?_, fun n b since hn => Shelf.voted_put h hn b since, fun _ _ _ => h, fun _ x hx => h x (List.mem_filter.1 hx).1,
    Shelf.voted_vote h, fun n b => Shelf.voted_change h _ _, fun st c ht me w => ?_, fun st void c me => ?_,
    fun key turn parts => ?_, Shelf.vote_bytes g⟩
  · rw [List.countP_eq_length_filter]
    set L := s.pieces.filter _ with hL
    have mem : ∀ x ∈ L, x ∈ s.pieces ∧ x.1.kind = 5 := fun x hx => by simpa [hL] using hx
    have nd : (L.map (·.1.digest)).Nodup := by
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb lt e => ?_) (List.Pairwise.filter _ g.maps.1))
      exact ne_of_lt lt (by rw [name_five (mem a ha).2, name_five (mem b hb).2, e])
    have sub : L.map (·.1.digest) ⊆ s.voted.map (·.1) := by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      obtain ⟨y, hy, e⟩ := h x (mem x hx).1 (mem x hx).2
      exact List.mem_map.2 ⟨y, hy, e⟩
    have := (List.subperm_of_subset nd sub).length_le
    simp only [List.length_map] at this
    exact this.trans g.voted.1
  · exact s.finalized_ind st c ht me w (·.Voted) (·.Voted) h (fun _ _ _ a => Shelf.voted_change a _ _)
      (fun _ _ _ a x hx => a x (List.mem_filter.1 hx).1) (fun _ _ a => a) fun _ _ _ _ a => a
  · rcases s.reply_shelf st void c me with e | e
    · rw [e.1]; exact h
    · rw [e.2.2]; exact h
  · unfold Shelf.unbundled
    split_ifs
    · exact foldl_ind (fun t : Shelf P => t.Voted) _ _ _ h fun t ht x _ => Shelf.voted_put ht (by show 1 ≠ 5; omega) _ _
    · exact h

theorem replies : Replies := by
  intro P _ s st void
  refine ⟨fun c me hc => ⟨fun e w h hm => ?_, fun p parts h => ?_⟩, fun counted reader age held h => ?_⟩
  · obtain ⟨l, d, ⟨sg, rfl⟩ | ⟨sg, rfl⟩⟩ := Shelf.reply_receipt st void h
    · refine ⟨fun x hx => by cases hx; exact ⟨rfl, sg.symm, l⟩, d, hm, fun i hi => ?_, fun i hi => ?_⟩
      · obtain ⟨a, b, hb, -⟩ := mem_those.1 hi
        exact mem_those.2 ⟨a, b, hb, trivial⟩
      · obtain ⟨hi, hb⟩ := Finset.mem_inter.1 hi
        obtain ⟨a, b, hb', z, hz⟩ := mem_those.1 hi
        obtain ⟨x, hx, -⟩ := Shelf.part_ok st void hz
        exact Finset.mem_inter.2 ⟨mem_those.2 ⟨a, b, hb', Option.isSome_of_mem hx⟩, hb⟩
    · refine ⟨fun x hx => by cases hx; exact ⟨rfl, sg.symm, l⟩, d, hm, fun i hi => ?_⟩
      obtain ⟨h1, a, ha, x, hx, -⟩ := Shelf.mem_passed hi
      refine mem_those.2 ⟨⟨h1, ?_⟩, a, ha, Option.isSome_of_mem hx⟩
      by_contra q
      rw [hc i (by omega)] at ha
      cases ha
  · unfold Shelf.reply at h
    by_cases q : ¬ c.Listed me ∨ c.Done
    · rw [if_pos q] at h; cases h
    · rw [if_neg q] at h
      split at h
      · cases h
      · cases h
      · split at h
        · cases h
        · rename_i a e
          dsimp only at h
          cases o : (members a.owed).mapM fun j => (s.part st void a.post j).toOption with
          | none => rw [o] at h; cases h
          | some l =>
            rw [o] at h
            cases h
            refine ⟨a, (Option.filter_eq_some_iff.1 e).1, rfl, (mapM_some _ _ _ o).imp fun j b e => ?_⟩
            cases q : s.part st void a.post j <;> rw [q] at e <;> cases e
            rfl
      · cases h
  · unfold Shelf.deliver at h
    dsimp only at h
    split at h
    · rename_i l o
      cases h
      refine (mapM_some _ _ _ o).imp fun x y e => ?_
      obtain ⟨signed, hs, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      · rename_i b q; cases e; exact ⟨rfl, hs, .inl q⟩
      · rename_i z r
        split_ifs at e with q
        cases e
        exact ⟨rfl, hs, .inr ⟨fun ⟨b, hb⟩ => (by rw [r] at hb; cases hb), q, rfl⟩⟩
    · split_ifs at h

/-! ## Grants -/

/-- The piece, if held, is kept from r on. -/
def Shelf.From (s : Shelf P) (n : Name) (r : ℕ) : Prop := ∀ x ∈ look s.pieces n, r ≤ x.since
theorem Shelf.from_renew (s : Shelf P) (m n : Name) (r k : ℕ) (h : s.From n r ∨ m = n ∧ r ≤ k) : (s.renew m k).From n r := by
  unfold Shelf.renew Shelf.change Shelf.From
  cases o : look s.pieces m with
  | none =>
    rcases h with h | ⟨rfl, -⟩
    exacts [h, by simp [o]]
  | some y =>
    simp only [Option.map_some, Option.getD_some, look_put]
    intro x hx
    split_ifs at hx with c
    · cases hx
      rcases h with h | h
      exacts [le_trans (h y (c ▸ o)) (le_max_left ..), le_trans h.2 (le_max_right ..)]
    · exact (h.resolve_right fun q => c q.1.symm) x hx
theorem Shelf.rises_renew {s : Shelf P} (h : Rises s.pieces) (m k) : Rises (s.renew m k).pieces := by
  unfold Shelf.renew Shelf.change
  cases look s.pieces m
  exacts [h, h.put ..]

theorem Shelf.count_fold (st : setup.Setup) (me r : ℕ) (l : List (ℕ × Place)) (s : Shelf P) (hs : Rises s.pieces) :
    let t := l.foldl (fun s => s.count st me r) s
    Rises t.pieces ∧ t.readers = s.readers ∧ (∀ n, t.bytes n = s.bytes n) ∧ (∀ n, s.From n r → t.From n r) ∧
      ∀ a ∈ l, t.From (named 0 a.2.post.digest) r ∧
        ∀ b ∈ s.head st a.2.post, ∀ d ∈ partOf (nums b) me, t.From (named 1 d) r := by
  induction l generalizing s with
  | nil => simpa using hs
  | cons x l ih =>
    have one : Rises (s.count st me r x).pieces ∧ (s.count st me r x).readers = s.readers ∧
        (∀ n, (s.count st me r x).bytes n = s.bytes n) ∧ (∀ n, s.From n r → (s.count st me r x).From n r) ∧
        (s.count st me r x).From (named 0 x.2.post.digest) r ∧
        ∀ b ∈ s.head st x.2.post, ∀ d ∈ partOf (nums b) me, (s.count st me r x).From (named 1 d) r := by
      unfold Shelf.count
      dsimp only
      cases o : (s.head st x.2.post).bind fun b => partOf (nums b) me with
      | none =>
        refine ⟨Shelf.rises_renew hs .., rfl, s.bytes_renew _ _, fun n h => s.from_renew _ _ _ _ (.inl h),
          s.from_renew _ _ _ _ (.inr ⟨rfl, le_rfl⟩), fun b hb d hd => ?_⟩
        rw [Option.mem_def.1 hb, Option.bind_some, Option.mem_def.1 hd] at o; cases o
      | some e =>
        refine ⟨Shelf.rises_renew (Shelf.rises_renew hs ..) .., rfl,
          fun n => (Shelf.bytes_renew ..).trans (s.bytes_renew ..),
          fun n h => Shelf.from_renew _ _ _ _ _ (.inl (s.from_renew _ _ _ _ (.inl h))),
          Shelf.from_renew _ _ _ _ _ (.inl (s.from_renew _ _ _ _ (.inr ⟨rfl, le_rfl⟩))), fun b hb d hd => ?_⟩
        rw [Option.mem_def.1 hb, Option.bind_some, Option.mem_def.1 hd] at o; cases o
        exact Shelf.from_renew _ _ _ _ _ (.inr ⟨rfl, le_rfl⟩)
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ one.1
    refine ⟨a1, a2.trans one.2.1, fun n => (a3 n).trans (one.2.2.1 n), fun n h => a4 n (one.2.2.2.1 n h), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨a4 _ one.2.2.2.2.1, fun b hb d hd => a4 _ (one.2.2.2.2.2 b hb d hd)⟩
    · exact ⟨(a5 a ha).1, fun b hb => (a5 a ha).2 b (by rw [Shelf.head_congr st _ (one.2.2.1 _)]; exact hb)⟩

theorem Shelf.bytes_forget {s : Shelf P} (hs : Rises s.pieces) {n : Name} {r k : ℕ} (hn : n.kind < 3) (h : s.From n r)
    (hk : k ≤ r) (e : ℕ) : (s.forget (some k) e).bytes n = s.bytes n := by
  unfold Shelf.forget Shelf.bytes
  dsimp only
  rw [look_filter_val hs]
  cases o : look s.pieces n with
  | none => rfl
  | some x =>
    have := h x o
    rw [Option.filter_some, if_pos (by simp [show ¬ 3 ≤ n.kind by omega]; omega)]

theorem Shelf.from_forget {s : Shelf P} (hs : Rises s.pieces) {n : Name} {r : ℕ} (h : s.From n r) (k e) :
    (s.forget k e).From n r := by
  intro x hx
  unfold Shelf.forget at hx
  dsimp only at hx
  rw [look_filter_val hs] at hx
  exact h x (Option.filter_eq_some_iff.1 hx).1
theorem Shelf.count_from (st : setup.Setup) (me r : ℕ) (l : List (ℕ × Place)) (s : Shelf P) {n k} (h : s.From n k) :
    (l.foldl (fun s => s.count st me r) s).From n k := by
  refine foldl_ind (fun t : Shelf P => t.From n k) _ _ _ h fun t ht x _ => ?_
  unfold Shelf.count
  dsimp only
  cases (t.head st x.2.post).bind fun b => partOf (nums b) me with
  | none => exact t.from_renew _ _ _ _ (.inl ht)
  | some d => exact Shelf.from_renew _ _ _ _ _ (.inl (t.from_renew _ _ _ _ (.inl ht)))
theorem Shelf.look_forget {s : Shelf P} (hs : Rises s.pieces) {n : Name} {y : Piece} (h : look s.pieces n = some y) {k : ℕ}
    (hk : k ≤ y.since) : look (s.forget (some k) 0).pieces n = some y := by
  unfold Shelf.forget
  dsimp only
  rw [look_filter_val hs, h, Option.filter_some, if_pos (by by_cases q : 3 ≤ n.kind <;> simp [q, hk])]

/-- Party j may draw the stream n. -/
def Shelf.May (s : Shelf P) (n : Name) (j : ℕ) : Prop := ∃ x ∈ look s.readers n, j ∈ x.1
theorem Shelf.may_grant {s : Shelf P} {m n : Name} {S r j} (h : (s.grant m S r).May n j) : s.May n j ∨ n = m ∧ j ∈ S := by
  obtain ⟨x, hx, hj⟩ := h
  simp only [Shelf.grant, look_put] at hx
  split_ifs at hx with c
  · cases hx
    rcases Finset.mem_union.1 hj with hj | hj
    · cases o : look s.readers m with
      | none => simp [o] at hj
      | some y => rw [o] at hj; exact .inl ⟨y, c ▸ o, hj⟩
    · exact .inr ⟨c, hj⟩
  · exact .inl ⟨x, hx, hj⟩

theorem grants : Grants := by
  intro P _ s st c h me w hp _ s' counted
  let R (n : Name) (j : ℕ) : Prop := s.May n j ∨
    (∃ a ∈ counted ++ if 2 ≤ rank c.stage then placed c.posts else [],
      n = named 8 a.2.post.digest ∧ j ∈ c.participants ∧ j ∉ a.2.heads) ∨
    ∃ a ∈ counted, j ∈ a.2.owed ∧ ∃ b ∈ s.head st a.2.post, ∃ d ∈ partOf (nums b) j, n = named 9 d
  let J (t : Shelf P) : Prop := (∀ n j, t.May n j → R n j) ∧ (∀ a ∈ counted,
    t.bytes (named 0 a.2.post.digest) = s.bytes (named 0 a.2.post.digest) ∧ t.From (named 0 a.2.post.digest) (c.round - 1) ∧
    ∀ b ∈ s.head st a.2.post, ∀ d ∈ partOf (nums b) me, t.bytes (named 1 d) = s.bytes (named 1 d) ∧
      t.From (named 1 d) (c.round - 1)) ∧
    ∀ n, ∀ x ∈ look s.pieces n, c.round - 2 ≤ x.since → ∃ y ∈ look t.pieces n, y.bytes = x.bytes ∧ x.since ≤ y.since
  have grant : ∀ t m S r, J t → (∀ j ∈ S, R m j) → J (t.grant m S r) := fun t m S r ht hS =>
    ⟨fun n j q => (Shelf.may_grant q).elim (ht.1 n j) fun q => q.1 ▸ hS j q.2, ht.2⟩
  have head : ∀ t r a, J t → a ∈ counted ++ (if 2 ≤ rank c.stage then placed c.posts else []) →
      J (t.grantHead c.participants r a) := fun t r a ht ha =>
    grant _ _ _ _ ht fun j hj => .inr (.inl ⟨a, ha, rfl, Finset.mem_sdiff.1 hj⟩)
  suffices H : J s' from ⟨fun n x hx j hj => H.1 n j ⟨x, hx, hj⟩, fun a ha =>
    ⟨Shelf.head_congr st _ (H.2.1 a ha).1, (H.2.1 a ha).2⟩, H.2.2⟩
  show J (s.finalized st c h me w)
  unfold Shelf.finalized
  dsimp only
  refine foldl_ind J _ _ _ ?_ fun t ht a ha => ?_
  · obtain ⟨a1, a2, a3, -, a5⟩ := Shelf.count_fold st me (c.round - 1) counted s hp
    have a6 := fun n k => Shelf.count_from st me (c.round - 1) counted s (n := n) (k := k)
    generalize List.foldl _ s _ = s1 at a1 a2 a3 a5 a6 ⊢
    have kept : ∀ n, ∀ x ∈ look s.pieces n, ∃ y ∈ look s1.pieces n, y.bytes = x.bytes ∧ x.since ≤ y.since := by
      intro n x hx
      have e := a3 n
      rw [Shelf.bytes, Shelf.bytes, Option.mem_def.1 hx] at e
      obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e
      exact ⟨y, hy, e, a6 n x.since (fun z hz => by rw [Option.mem_unique hz hx]) y hy⟩
    have b : J (if c.since = h ∧ c.stage = .posts then
        { s1.forget (some (min (c.round - 2) (w.getD c.round))) 0 with bundles := [], turn := s1.turn + 1 } else s1) := by
      split_ifs
      · have le : min (c.round - 2) (w.getD c.round) ≤ c.round - 1 := le_trans (min_le_left ..) (by omega)
        refine ⟨fun n j ⟨x, hx, hj⟩ => .inl ⟨x, ?_, hj⟩, fun a ha =>
          ⟨(Shelf.bytes_forget a1 (by show 0 < 3; omega) (a5 a ha).1 le 0).trans (a3 _), Shelf.from_forget a1 (a5 a ha).1 _ _,
            fun b hb d hd => ⟨(Shelf.bytes_forget a1 (by show 1 < 3; omega) ((a5 a ha).2 b hb d hd) le 0).trans (a3 _),
              Shelf.from_forget a1 ((a5 a ha).2 b hb d hd) _ _⟩⟩, fun n x hx q =>
          let ⟨y, hy, e1, e2⟩ := kept n x hx
          ⟨y, Shelf.look_forget a1 hy (le_trans (min_le_left ..) (q.trans e2)), e1, e2⟩⟩
        have := look_filter (fun k : Name => (look (s1.forget (some (min (c.round - 2) (w.getD c.round))) 0).pieces
          k.piece).isSome) s1.readers n
        have hx := this.symm.trans hx
        split_ifs at hx
        exact a2 ▸ hx
      · exact ⟨fun n j q => .inl (by unfold Shelf.May at q ⊢; rwa [a2] at q), fun a ha =>
          ⟨a3 _, (a5 a ha).1, fun b hb d hd => ⟨a3 _, (a5 a ha).2 b hb d hd⟩⟩, fun n x hx _ => kept n x hx⟩
    generalize (if c.since = h ∧ c.stage = .posts then _ else s1) = s2 at b ⊢
    by_cases q : 2 ≤ rank c.stage
    · rw [if_pos q]
      exact foldl_ind J _ _ _ b fun t ht a ha => head t _ a ht (List.mem_append_right _ (by rwa [if_pos q]))
    · rw [if_neg q]; exact b
  · refine foldl_ind J _ _ _ (head t _ a ht (List.mem_append_left _ ha)) fun u hu y hy => grant _ _ _ _ hu fun j hj => ?_
    rw [Shelf.head_congr st _ (ht.2.1 a ha).1] at hy
    cases o : s.head st a.2.post with
    | none => simp [o] at hy
    | some b =>
      rw [o] at hy
      obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hy
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
      cases Finset.mem_singleton.1 hj
      exact .inr (.inr ⟨a, ha, by simpa using (List.mem_filter.1 hi).2, b, o, d, hd, rfl⟩)

end Refine.ChainDesk.Spec
