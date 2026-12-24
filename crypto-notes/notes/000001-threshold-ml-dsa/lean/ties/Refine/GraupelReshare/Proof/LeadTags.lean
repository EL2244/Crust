import Refine.GraupelReshare.Proof.Relay
import Refine.GraupelReshare.Proof.Task
import Refine.GraupelReshare.Proof.Values
/-! # The coordinator's rounds of tags, points, bytes and lists -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay
namespace Lead
variable {L : Line} {q : Request L}
theorem from_iff {x : Replies} {S : Finset Number} {f : Number → Option Bytes} :
    From x S f ↔ x.length = #S ∧ ∀ k ∈ S, some (at' x.val (place S k)) = f k := map_sort_iff
theorem to_of {y : alloc.vec.Vec (alloc.vec.Vec U8)} {S : Finset Number} {f : Number → Bytes} {G : ℕ → Bytes} {c : ℕ}
    (h : y.val.map (bytes ·.val) = (List.range c).map G) (hc : c = #S) (hG : ∀ k ∈ S, G (place S k) = f k) : To y S f := by
  subst hc; exact h.trans (sort_eq_range S f G hG)
theorem mem_olds {k : Number} : k ∈ olds q ↔ q.Old k := by simp [olds]
theorem mem_news' {k : Number} : k ∈ news q ↔ q.New k := by simp [news]
theorem mem_members {k : Number} : k ∈ members q ↔ q.Old k ∨ q.New k := by simp [members]
def oldE : Party ↪ Number := ⟨oldNo, fun a b h => Fin.ext (by simpa [oldNo] using congrArg Fin.val h)⟩
def newE : Party ↪ Number := ⟨newNo, fun a b h => Fin.ext (by have := congrArg Fin.val h; simp only [newNo, Fin.val_natAdd] at this; omega)⟩
theorem olds_eq : olds q = q.signers.map oldE := by
  ext k; rw [mem_olds, Request.Old, mem_map]; change _ ↔ ∃ a ∈ q.signers, oldNo a = k
  constructor
  · rintro ⟨a, b⟩; exact ⟨_, b, Fin.ext (by simp [oldNo, Number.party]; omega)⟩
  · rintro ⟨j, hj, rfl⟩
    have : (oldNo j).party = j := Fin.ext (by simp [oldNo, Number.party])
    exact ⟨by simp [oldNo], by rwa [this]⟩
theorem card_olds : #(olds q) = #q.signers := by rw [olds_eq, card_map]
theorem party_new (i : Party) : (newNo i).party = i := Fin.ext (by have := i.2; simp [newNo, Number.party])
theorem party_old (i : Party) : (oldNo i).party = i := Fin.ext (by have := i.2; simp [oldNo, Number.party])
theorem mem_news {k : Number} : k ∈ news q ↔ ∃ i : Party, k = newNo i ∧ i.val < L.n q.new := by
  rw [mem_news', Request.New]
  constructor
  · rintro ⟨a, b⟩; exact ⟨k.party, Fin.ext (by have := k.2; simp [newNo, Number.party]; omega), b⟩
  · rintro ⟨i, rfl, h⟩; exact ⟨by simp [newNo], by rwa [party_new]⟩
theorem card_lt_fin (c : ℕ) (h : c ≤ 128) : #{i : Party | i.val < c} = c := by
  rw [← card_range c]
  exact card_bij (fun i _ => i.val) (by simp) (fun a _ b _ => Fin.ext) fun b hb => ⟨⟨b, by simp at hb; omega⟩, by simpa using hb, rfl⟩
theorem news_eq : news q = ({i : Party | i.val < L.n q.new} : Finset Party).map newE := by
  ext k; simp only [mem_news, mem_map, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, a, b⟩ => ⟨i, b, a.symm⟩, fun ⟨i, a, b⟩ => ⟨i, b.symm, a⟩⟩
theorem card_news (h : L.n q.new ≤ 128) : #(news q) = L.n q.new := by rw [news_eq, card_map, card_lt_fin _ h]
theorem place_map {n m : ℕ} (S : Finset (Fin n)) (f : Fin n ↪ Fin m) (hf : StrictMono f) (j : Fin n) :
    place (S.map f) (f j) = place S j := by
  unfold place; rw [filter_map, card_map]; exact congrArg _ (filter_congr fun i _ => hf.lt_iff_lt)
theorem place_news {i : Party} (h : i.val < L.n q.new) : place (news q) (newNo i) = i.val := by
  rw [news_eq]
  refine (place_map _ newE (fun a b h => show 128 + a.val < 128 + b.val from Nat.add_lt_add_left h _) i).trans ?_
  rw [← card_lt_fin i.val (by have := i.2; omega)]
  refine congrArg card (Finset.ext fun j => ?_)
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega
theorem place_olds (j : Party) : place (olds q) (oldNo j) = place q.signers j := by
  rw [olds_eq]; exact place_map _ oldE (fun a b h => show a.val < b.val from h) j
theorem place_erase {n : ℕ} (T : Finset (Fin n)) (f t : Fin n) :
    place (T.erase f) t = if f ∈ T ∧ f < t then place T t - 1 else place T t := by
  unfold place; rw [filter_erase, card_erase_eq_ite]; simp

/-- Tags from S to T, where the members of T come first in S. -/
theorem tags_round (x : Replies) (S T : Finset Number) (old a new b e : Usize) (hc : old.val + new.val = #S) (he : e.val = #T)
    (hsub : T ⊆ S) (hp : ∀ k ∈ T, place S k = place T k) (hfirst : ∀ f ∈ S, f ∉ T → ∀ k ∈ T, k < f)
    (hlen : ∀ f ∈ S, (if place S f < old.val then a.val else b.val) = 32 * #(T.erase f))
    (loop' : Span → alloc.vec.Vec (alloc.vec.Vec U8) → Result (alloc.vec.Vec (alloc.vec.Vec U8)))
    (body : Span × alloc.vec.Vec (alloc.vec.Vec U8) → Result (ControlFlow (Span × alloc.vec.Vec (alloc.vec.Vec U8)) _))
    (hl : ∀ it v, loop' it v = loop body (it, v))
    (hb : ∀ it it' v i, nextOf it = .ok (some i, it') → body (it, v) = do
      let y ← graupel_reshare.tags_to x i; let v' ← v.push y; .ok (.cont (it', v')))
    (hd : ∀ it it' v, nextOf it = .ok (none, it') → body (it, v) = .ok (.done v))
    (k : core.result.Result Unit graupel.Abort → Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) graupel.Abort))
    (hk : k (.Ok ()) = do let y ← loop' ⟨0#usize, e⟩ (.new _); .ok (.Ok y)) (hk' : k (.Err .Malformed) = .ok (.Err .Malformed)) :
    Relays (graupel_reshare.sized x old a new b >>= k) (Tagged x S T)
      fun t y => To y T fun k => row (entries fun j => if j ∈ S then t j k else none) := by
  have hS : #S ≤ 256 := by simpa using S.card_le_univ
  have hT := card_le_card hsub
  have := usize_big
  unfold Relays
  step with sized_spec x old a new b (by omega) as ⟨r, hr⟩
  subst hr
  split
  · rename_i h
    have sizes : ∀ f ∈ S, (at' x.val (place S f)).length = 32 * #(T.erase f) := fun f hf =>
      (h.2 _ (by have := place_lt hf; omega)).trans (hlen f hf)
    have slot : ∀ f ∈ S, ∀ k ∈ T, f ≠ k → Relay.slotOf (place S f) (place T k) = place (T.erase f) k := fun f hf k hk hne => by
      rw [place_erase, Relay.slotOf, ← hp k hk]
      refine if_congr ((place_lt_place hf (hsub hk)).trans ⟨fun c => ⟨?_, c⟩, And.right⟩) rfl rfl
      by_contra hm
      exact (hfirst f hf hm k hk).not_gt c
    rw [hk, hl]
    have main := push_loop body (fun y => bytes y.val) (fun t => (List.range x.length).flatMap fun f =>
      if f = t then [] else cutAt (at' x.val f) 32 (Relay.slotOf f t)) 0#usize e (by simp) (fun i it it' v _ hi hn hv => by
        rw [hb it it' v i hn]
        obtain ⟨kk, hkk, e1⟩ := exists_place (S := T) (k := i.val) (by omega)
        step with tags_to_spec x i (by omega) (by omega) (fun f hf hne => by
          obtain ⟨g, hg, rfl⟩ := exists_place (S := S) (k := f) (by omega)
          have hgk : g ≠ kk := fun c => hne (by rw [c, hp kk hkk, e1])
          rw [sizes g hg, ← e1, slot g hg kk hkk hgk]
          exact Nat.mul_le_mul_left _ (place_lt (mem_erase.2 ⟨hgk.symm, hkk⟩))) as ⟨y, hy⟩
        step as ⟨v', hv'⟩
        exact ⟨_, y, rfl, hv', by simpa using hy⟩) fun it it' v hn => by rw [hd it it' v hn]; simp
    step with main as ⟨y, hy⟩
    refine ⟨fun no => ?_, fun t ht => ⟨y, rfl, to_of hy (by simpa using he) fun k hk => ?_⟩⟩
    · have : ∀ f, ∃ t : Number → Option Key, On (· ∈ T.erase f) t ∧ (f ∈ S → row (entries t) = at' x.val (place S f)) := fun f => by
        by_cases hf : f ∈ S
        · obtain ⟨t, a, b⟩ := exists_on (T.erase f) _ (sizes f hf); exact ⟨t, a, fun _ => b⟩
        · exact ⟨fun j => if j ∈ T.erase f then some 0 else none, fun j => by dsimp only; split <;> simp_all, fun c => absurd c hf⟩
      choose t h1 h2 using this
      exact (no t ⟨h1, from_iff.2 ⟨by omega, fun f hf => by rw [said, h2 f hf]⟩⟩).elim
    · obtain ⟨h1, h2⟩ := from_iff.1 ht.2
      rw [h1]
      refine row_by_place S _ _ fun f hf => ?_
      by_cases c : f = k
      · subst c
        have : t f f = none := by simpa using (ht.1 f f).not.2 (by simp)
        simp [hp f hk, this]
      · rw [if_neg fun e => c (place_inj hf (hsub hk) (e.trans (hp k hk).symm)), slot f hf k hk c,
          Option.some.inj (h2 f hf), cut_row (ht.1 f) (mem_erase.2 ⟨Ne.symm c, hk⟩)]
  · rename_i h
    rw [hk']
    refine ok_of ⟨fun _ => rfl, fun t ht => (h ?_).elim⟩
    obtain ⟨h1, h2⟩ := from_iff.1 ht.2
    refine ⟨by omega, fun k hk => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_place (S := S) (k := k) (by omega)
    rw [hlen f hf, Option.some.inj (h2 f hf), row_on_length (ht.1 f)]

variable {C : Setting} {st : graupel_reshare.Coordinator} {q : Request C.L} (h : C.Leads st q) (x : Replies)
include h
theorem sizes : 2 ≤ st.old.val ∧ st.old.val ≤ 128 ∧ 2 ≤ st.threshold.val ∧ st.threshold.val ≤ st.new.val ∧ st.new.val ≤ 128 := by
  have := C.sizes q.old; have := C.sizes q.new; have := card_le q.signers; have := h.1.2.1
  obtain ⟨-, -, -, a, b, c, -⟩ := h; omega
theorem weighed_spec : Relays (graupel_reshare.Coordinator.weighed st x) (Tagged x (news q) (news q))
    fun t y => To y (news q) fun k => row (entries fun j => if j ∈ news q then t j k else none) := by
  have hs := sizes h; have hn := card_news (q := q) (C.sizes q.new).2.2; have e := h.2.2.2.2.1
  unfold graupel_reshare.Coordinator.weighed graupel_reshare.TAG Relays
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  refine tags_round x _ _ 0#usize 0#usize st.new a st.new (by simp; omega) (by omega) Subset.rfl (fun _ _ => rfl)
    (fun f hf c => absurd hf c) (fun f hf => by rw [card_erase_of_mem hf]; simp; omega)
    (fun it v => graupel_reshare.Coordinator.weighed_loop it x v) _ (fun _ _ => rfl) ?_ ?_ _ (by simp) (by simp)
  · intro it it' v i hn; simp [graupel_reshare.Coordinator.weighed_loop.body, hn]
  · intro it it' v hn; simp [graupel_reshare.Coordinator.weighed_loop.body, hn]
theorem joined_spec : Relays (graupel_reshare.Coordinator.joined st x) (Tagged x (members q) (olds q))
    fun t y => To y (olds q) fun k => row (entries fun j => if j ∈ members q then t j k else none) := by
  have hs := sizes h; have hm := card_members (q := q) (C.sizes q.new).2.2; have e := h.2.2.2.2.1; have e' := h.2.2.2.1
  have ho := card_olds (q := q)
  unfold graupel_reshare.Coordinator.joined graupel_reshare.TAG Relays
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine tags_round x _ _ st.old a st.new b st.old (by omega) (by omega) (fun k hk => ?_) (fun k hk => ?_)
    (fun f hf c k hk => ?_) (fun f hf => ?_)
    (fun it v => graupel_reshare.Coordinator.joined_loop it x v) _ (fun _ _ => rfl) ?_ ?_ _ (by simp) (by simp)
  · exact mem_members.2 (.inl (mem_olds.1 hk))
  · rw [olds_eq] at hk; obtain ⟨j, hj, rfl⟩ := mem_map.1 hk
    exact (place_old hj).trans (place_olds j).symm
  · have := ((mem_members.1 hf).resolve_left (mt mem_olds.2 c)).1; have := (mem_olds.1 hk).1
    rw [Fin.lt_def]; omega
  · rcases number_cases f with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj := old_mem.1 hf
      have : oldNo j ∈ olds q := by rw [olds_eq]; exact mem_map_of_mem _ hj
      rw [place_old hj, if_pos (by have := place_lt hj; omega), card_erase_of_mem this]; omega
    · have : newNo j ∉ olds q := fun c => by simpa [newNo] using (mem_olds.1 c).1
      rw [place_new (new_mem.1 hf), if_neg (by omega), erase_eq_of_notMem this]; omega
  · intro it it' v i hn; simp [graupel_reshare.Coordinator.joined_loop.body, hn]
  · intro it it' v hn; simp [graupel_reshare.Coordinator.joined_loop.body, hn]
end Lead
end Refine.GraupelReshare
