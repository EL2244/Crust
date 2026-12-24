import Refine.ChainDesk.Proof.EnsuredShelf
/-! # Who does draw -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Post Place Entry Parties Dig partOf rank)
set_option linter.unusedSectionVars false

variable {P : Type} [LinearOrder P]

/-- A fold keeps K, and gives each item its Q, which later steps keep. -/
theorem foldl_each {α β : Type} (f : β → α → β) (K : β → Prop) (Q : α → β → Prop) (l : List α) (b : β) (h0 : K b)
    (hK : ∀ t a, K t → K (f t a)) (hQ : ∀ t a, K t → Q a (f t a)) (hm : ∀ t a x, Q x t → Q x (f t a)) :
    K (l.foldl f b) ∧ ∀ a ∈ l, Q a (l.foldl f b) := by
  induction l generalizing b with
  | nil => simpa using h0
  | cons y l ih =>
    obtain ⟨k, q⟩ := ih (f b y) (hK b y h0)
    refine ⟨k, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [foldl_ind (Q a) f l _ (hQ b a h0) fun t ht z _ => hm t z a ht, q a ha]

namespace Shelf
theorem may_keep {s : Shelf P} {n : Name} {j : ℕ} (h : s.May n j) (m S r) : (s.grant m S r).May n j := by
  obtain ⟨x, hx, hj⟩ := h
  simp only [May, grant, look_put]
  split_ifs with c
  · subst c
    exact ⟨_, rfl, Finset.mem_union_left _ (by rw [Option.mem_def.1 hx]; exact hj)⟩
  · exact ⟨x, hx, hj⟩
theorem may_new (s : Shelf P) (m : Name) {S : Parties} (r : ℕ) {j : ℕ} (hj : j ∈ S) : (s.grant m S r).May m j := by
  simp only [May, grant, look_put, if_true]
  exact ⟨_, rfl, Finset.mem_union_right _ hj⟩

/-- From t to t' pieces stay and readers only join. -/
def Joins (t t' : Shelf P) : Prop := t'.pieces = t.pieces ∧ ∀ n j, t.May n j → t'.May n j
theorem Joins.refl (t : Shelf P) : Joins t t := ⟨rfl, fun _ _ => id⟩
theorem Joins.trans {a b c : Shelf P} (h : Joins a b) (h' : Joins b c) : Joins a c :=
  ⟨h'.1.trans h.1, fun n j q => h'.2 n j (h.2 n j q)⟩
theorem joins_grant (t : Shelf P) (m S r) : Joins t (t.grant m S r) := ⟨rfl, fun _ _ q => may_keep q ..⟩
theorem counted_spec (t : Shelf P) (st : setup.Setup) (S : Parties) (r : ℕ) (a : ℕ × Place) :
    Joins t (t.grantCounted st S r a) ∧ (∀ j ∈ S, j ∉ a.2.heads → (t.grantCounted st S r a).May (named 8 a.2.post.digest) j) ∧
    ∀ j ∈ members a.2.owed, ∀ b ∈ t.head st a.2.post, ∀ d ∈ partOf (nums b) j, (t.grantCounted st S r a).May (named 9 d) j := by
  unfold grantCounted
  dsimp only
  obtain ⟨k, q⟩ := foldl_each (fun (s : Shelf P) (y : ℕ × Dig) => s.grant (named 9 y.2) {y.1} r) (Joins (t.grantHead S r a))
    (fun y u => u.May (named 9 y.2) y.1)
    (((t.head st a.2.post).map fun b => (members a.2.owed).filterMap fun j => (partOf (nums b) j).map (j, ·)).getD [])
    _ (.refl _) (fun u _ h => h.trans (joins_grant ..)) (fun u _ _ => u.may_new _ _ (Finset.mem_singleton_self _))
    fun _ _ _ h => may_keep h ..
  refine ⟨(joins_grant ..).trans k, fun j hj hn => k.2 _ _ (t.may_new _ _ (Finset.mem_sdiff.2 ⟨hj, hn⟩)),
    fun j hj b hb d hd => q (j, d) ?_⟩
  rw [Option.mem_def.1 hb]
  exact List.mem_filterMap.2 ⟨j, hj, by rw [Option.mem_def.1 hd]; rfl⟩
theorem heads_fold (t : Shelf P) (S : Parties) (r : ℕ) (l : List (ℕ × Place)) :
    Joins t (l.foldl (fun s => s.grantHead S r) t) ∧
    ∀ a ∈ l, ∀ j ∈ S, j ∉ a.2.heads → (l.foldl (fun s => s.grantHead S r) t).May (named 8 a.2.post.digest) j :=
  foldl_each (fun s : Shelf P => s.grantHead S r) (Joins t) (fun a u => ∀ j ∈ S, j ∉ a.2.heads → u.May (named 8 a.2.post.digest) j)
    l t (.refl t) (fun u a h => h.trans (joins_grant u (named 8 a.2.post.digest) (S \ a.2.heads) r))
    (fun u a _ _ hj hn => u.may_new (named 8 a.2.post.digest) r (Finset.mem_sdiff.2 ⟨hj, hn⟩))
    fun _ a _ h j hj hn => may_keep (h j hj hn) (named 8 a.2.post.digest) (S \ a.2.heads) r
theorem counted_fold (t : Shelf P) (st : setup.Setup) (S : Parties) (r : ℕ) (l : List (ℕ × Place)) :
    Joins t (l.foldl (fun s => s.grantCounted st S r) t) ∧ ∀ a ∈ l,
      (∀ j ∈ S, j ∉ a.2.heads → (l.foldl (fun s => s.grantCounted st S r) t).May (named 8 a.2.post.digest) j) ∧
      ∀ j ∈ members a.2.owed, ∀ b ∈ t.head st a.2.post, ∀ d ∈ partOf (nums b) j,
        (l.foldl (fun s => s.grantCounted st S r) t).May (named 9 d) j := by
  refine foldl_each (fun s : Shelf P => s.grantCounted st S r) (Joins t)
    (fun a u => (∀ j ∈ S, j ∉ a.2.heads → u.May (named 8 a.2.post.digest) j) ∧
      ∀ j ∈ members a.2.owed, ∀ b ∈ t.head st a.2.post, ∀ d ∈ partOf (nums b) j, u.May (named 9 d) j) l t (.refl t)
    (fun u a h => h.trans (counted_spec u st S r a).1) (fun u a h => ?_) fun u a x h => ?_
  · have e : u.head st a.2.post = t.head st a.2.post := by rw [head, bytes, h.1]; rfl
    exact ⟨(counted_spec u st S r a).2.1, e ▸ (counted_spec u st S r a).2.2⟩
  · have k := (counted_spec u st S r a).1.2
    exact ⟨fun j hj hn => k _ _ (h.1 j hj hn), fun j hj b hb d hd => k _ _ (h.2 j hj b hb d hd)⟩
theorem put_readers (s : Shelf P) (n b since) : (s.put n b since).readers = s.readers := by
  unfold put; split_ifs <;> rfl
end Shelf

theorem readers : Readers := by
  intro P _ s hp _
  refine ⟨fun st c h me w => ?_, s.put_readers, fun v h d b => ?_, fun _ _ => rfl, fun st void c me => ?_,
    fun key turn parts => ?_, fun e => ⟨fun x hx => ?_, fun key turn parts ht => ?_⟩⟩
  · intro s' counted
    show (∀ a ∈ counted ++ if 2 ≤ rank c.stage then placed c.posts else [], ∀ j ∈ c.participants, j ∉ a.2.heads → s'.May (named 8 a.2.post.digest) j) ∧
      (∀ a ∈ counted, ∀ j ∈ members a.2.owed, ∀ b ∈ s.head st a.2.post, ∀ d ∈ partOf (nums b) j, s'.May (named 9 d) j) ∧
      ∀ n, ∀ x ∈ look s.readers n, s'.Holds n.piece → ∀ j ∈ x.1, s'.May n j
    have e : s' = s.finalized st c h me w := rfl
    clear_value s'
    unfold Shelf.finalized at e
    dsimp only at e
    obtain ⟨a1, a2, a3, -, a5⟩ := Shelf.count_fold st me (c.round - 1) counted s hp
    generalize List.foldl (fun s => s.count st me (c.round - 1)) s _ = s1 at a1 a2 a3 a5 e
    have b : ∀ s2, s2 = (if c.since = h ∧ c.stage = .posts then
        { s1.forget (some (min (c.round - 2) (w.getD c.round))) 0 with bundles := [], turn := s1.turn + 1 } else s1) →
        (∀ a ∈ counted, s2.head st a.2.post = s.head st a.2.post) ∧ ∀ n j, s.May n j → s2.Holds n.piece → s2.May n j := by
      rintro _ rfl
      split_ifs
      · have le : min (c.round - 2) (w.getD c.round) ≤ c.round - 1 := le_trans (min_le_left ..) (by omega)
        refine ⟨fun a ha => Shelf.head_congr st _
          ((Shelf.bytes_forget a1 (by show 0 < 3; omega) (a5 a ha).1 le 0).trans (a3 _)), fun n j ⟨x, hx, hj⟩ q => ⟨x, ?_, hj⟩⟩
        have := look_filter (fun k : Name => (look (s1.forget (some (min (c.round - 2) (w.getD c.round))) 0).pieces
          k.piece).isSome) s1.readers n
        exact this.trans ((if_pos q).trans (by rw [a2]; exact hx))
      · exact ⟨fun a _ => Shelf.head_congr st _ (a3 _), fun n j q _ => by unfold Shelf.May at q ⊢; rwa [a2]⟩
    generalize (if c.since = h ∧ c.stage = .posts then _ else s1) = s2 at b e
    obtain ⟨b1, b2⟩ := b s2 rfl
    have d : ∀ s3, s3 = (if 2 ≤ rank c.stage then
        (placed c.posts).foldl (fun s => s.grantHead c.participants c.round) s2 else s2) → s2.Joins s3 ∧
        ∀ a ∈ (if 2 ≤ rank c.stage then placed c.posts else []), ∀ j ∈ c.participants, j ∉ a.2.heads →
          s3.May (named 8 a.2.post.digest) j := by
      rintro _ rfl
      split_ifs
      · exact s2.heads_fold _ _ _
      · exact ⟨.refl _, by simp⟩
    generalize (if 2 ≤ rank c.stage then List.foldl _ s2 _ else s2) = s3 at d e
    obtain ⟨d1, d2⟩ := d s3 rfl
    obtain ⟨k, q⟩ := s3.counted_fold st c.participants (c.round - 1) counted
    rw [← e] at k q
    refine ⟨fun a ha j hj hn => ?_, fun a ha j hj b hb => (q a ha).2 j hj b ?_, fun n x hx hh j hj =>
      k.2 _ _ (d1.2 _ _ (b2 n j ⟨x, hx, hj⟩ ?_))⟩
    · rcases List.mem_append.1 ha with ha | ha
      exacts [(q a ha).1 j hj hn, k.2 _ _ (d2 a ha j hj hn)]
    · rw [Shelf.head, Shelf.bytes, d1.1]
      exact (b1 a ha).trans hb
    · rwa [Shelf.Holds, k.1, d1.1] at hh
  · unfold Shelf.vote
    dsimp only
    split
    · split_ifs <;> rfl
    · rfl
  · rcases s.reply_shelf st void c me with e | e
    · rw [e.1]
    · rw [e.2.2]
  · unfold Shelf.unbundled
    split_ifs
    exacts [foldl_ind (fun t : Spec.Shelf P => t.readers = s.readers) _ _ _ rfl fun t ht _ _ => (t.put_readers ..).trans ht, rfl]
  · obtain ⟨-, q⟩ := List.mem_filter.1 hx
    obtain ⟨y, hy, k⟩ := look_isSome.1 q
    have := (List.mem_filter.1 hy).2
    by_contra z
    rw [k] at this
    simp [z] at this
  · exact if_neg fun q => absurd q.1 (Nat.ne_of_lt (Nat.lt_succ_of_le ht))

end Refine.ChainDesk.Spec
