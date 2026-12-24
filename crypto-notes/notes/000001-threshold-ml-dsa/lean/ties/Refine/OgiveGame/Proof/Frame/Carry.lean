import Refine.OgiveGame.Proof.Bytes.Bits
import Refine.OgiveGame.Proof.Holds
/-! # Holds under a change of one part -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
open _root_.Ogive (Hash Listed)
variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K K' : Keeper} {k k' : Kept Y} {id : Bytes} {pid : Hash} {P P' : Held Y}

theorem hash_inj {x y : Hash} (h : bits x = bits y) : x = y := bits_injective h
theorem hash_back (x : Hash) : hashOf (bits x) = x := hashOf_bits x

/-! ## Pools -/
theorem Has.name (h : Has W i K k id pid P) : id = nameOf (bits pid) := by
  obtain ⟨-, x, -, rfl, p⟩ := h; rw [Pool.id, p.names.2.2.1]
theorem same_pool (n : (K.pools.map (·.id)).Nodup) {x y : Pool} (hx : x ∈ K.pools) (hy : y ∈ K.pools) (e : x.id = y.id) : x = y :=
  List.inj_on_of_nodup_map n hx hy e
theorem Has.unique (n : (K.pools.map (·.id)).Nodup) {pid'} (h : Has W i K k id pid P) (h' : Has W i K k id pid' P') : pid = pid' ∧ P = P' := by
  obtain ⟨a, x, mx, ex, px⟩ := h; obtain ⟨b, y, my, ey, py⟩ := h'
  obtain rfl := same_pool n mx my (ex.trans ey.symm)
  obtain rfl := hash_inj (px.names.2.2.1.symm.trans py.names.2.2.1)
  exact ⟨rfl, Option.some.inj (a.symm.trans b)⟩
/-- The pool of this name at its place. -/
theorem Has.at (n : (K.pools.map (·.id)).Nodup) (h : Has W i K k id pid P) {q : ℕ} (e : K.pool id = .ok q) : PoolIs W i K.pools[q]! pid P := by
  obtain ⟨-, x, mx, ex, px⟩ := h
  obtain ⟨l, eq⟩ := pool_ok e
  rw [getElem!_pos K.pools q l] at eq ⊢
  rwa [same_pool n (List.getElem_mem l) mx (eq.trans ex.symm)]
theorem Has.found (h : Has W i K k id pid P) : ∃ q, K.pool id = .ok q := by
  obtain ⟨-, x, mx, ex, -⟩ := h
  cases e : K.pools.findIdx? (·.id = id) with
  | none => simpa [ex] using List.findIdx?_eq_none_iff.1 e x mx
  | some q => exact ⟨q, by rw [Keeper.pool, e]; rfl⟩
theorem Has.pidIn (n : (K.pools.map (·.id)).Nodup) (h : Has W i K k id pid P) : pidIn K id = pid := by
  obtain ⟨-, x, mx, ex, px⟩ := h
  cases e : K.pools.find? (·.id = id) with
  | none => simpa [ex] using List.find?_eq_none.1 e x mx
  | some y =>
    obtain rfl := same_pool n (List.mem_of_find?_eq_some e) mx ((by simpa using List.find?_some e : y.id = id).trans ex.symm)
    rw [Play.pidIn, e, Option.elim, px.names.2.2.1, hash_back]
theorem Holds.has (H : Holds W i K k) {q : ℕ} (e : K.pool id = .ok q) :
    ∃ pid P, Has W i K k id pid P ∧ PoolIs W i K.pools[q]! pid P ∧ hashOf K.pools[q]!.pid = pid := by
  obtain ⟨l, eq⟩ := pool_ok e
  rw [getElem!_pos K.pools q l] at eq ⊢
  obtain ⟨pid, P, a, p⟩ := H.pools _ (List.getElem_mem l)
  exact ⟨pid, P, ⟨a, _, List.getElem_mem l, eq, p⟩, p, by rw [p.names.2.2.1, hash_back]⟩

/-- The fields of a pool that blocks, attempts and lists read. -/
def Alike : {f : Shape} → {Y : Setup f} → Held Y → Held Y → Prop
  | .three, _, P, P' => P'.S = P.S ∧ P'.p = P.p ∧ P'.toss = P.toss ∧ P'.J = P.J ∧ P'.more.named = P.more.named
  | .pairs _, _, P, P' => P'.S = P.S ∧ P'.p = P.p ∧ P'.toss = P.toss ∧ P'.J = P.J
theorem Alike.refl (P : Held Y) : Alike P P := by cases f <;> simp [Alike]
theorem Alike.next (P : Held Y) (n : ℕ) : Alike P { P with next := n } := by cases f <;> simp [Alike]
theorem Alike.fields (h : Alike P P') : P'.S = P.S ∧ P'.p = P.p ∧ P'.toss = P.toss ∧ P'.J = P.J := by
  cases f
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · exact h
theorem DrawnIs.alike {j d} (h : DrawnIs W pid P j d) (a : Alike P P') : DrawnIs W pid P' j d := by
  obtain ⟨a, b, c, -⟩ := a.fields
  unfold DrawnIs at h ⊢; rwa [a, b, c]
theorem ListMore.alike {l d L} (h : ListMore W l d L P) (a : Alike P P') : ListMore W l d L P' := by
  cases f
  · obtain ⟨_, _, _, _, _, _, _, _⟩ := P; obtain ⟨_, _, _, _, _, _, _, _⟩ := P'; obtain ⟨rfl, rfl, -, -, rfl⟩ := a; exact h
  · obtain ⟨_, _, _, _, _, _⟩ := P; obtain ⟨_, _, _, _, _, _⟩ := P'; obtain ⟨rfl, rfl, -⟩ := a; exact h
/-- The pools whose names meet keep stay, up to their counters and links. -/
def Carry (W : World Y) (i : Y.Party) (K : Keeper) (k : Kept Y) (K' : Keeper) (k' : Kept Y) (keep : Bytes → Prop) : Prop :=
  ∀ id pid P, keep id → Has W i K k id pid P → ∃ P', Has W i K' k' id pid P' ∧ Alike P P'
theorem Carry.same {keep} (h : K'.pools = K.pools) (h' : k'.pools = k.pools) : Carry W i K k K' k' keep :=
  fun _ _ P _ a => ⟨P, by unfold Has; rw [h, h']; exact a, .refl P⟩
/-- Both sides change the pool at place q. -/
theorem Carry.set {keep} (n : (K.pools.map (·.id)).Nodup) (h : Has W i K k id pid P) {q : ℕ} (e : K.pool id = .ok q) {x' : Pool}
    (hK : K'.pools = K.pools.set q x') (hk : k'.pools = update k.pools pid (some P')) (p : PoolIs W i x' pid P') (a : Alike P P') :
    Has W i K' k' id pid P' ∧ Carry W i K k K' k' keep := by
  obtain ⟨l, eq⟩ := pool_ok e
  have here : Has W i K' k' id pid P' :=
    ⟨by rw [hk, update_self], x', by rw [hK]; exact List.mem_set l x', by rw [h.name, Pool.id, p.names.2.2.1], p⟩
  refine ⟨here, fun id' pid' Q _ b => ?_⟩
  by_cases c : id' = id
  · subst c; obtain ⟨rfl, rfl⟩ := h.unique n b; exact ⟨P', here, a⟩
  · have ne : pid' ≠ pid := fun e => c (by rw [b.name, h.name, e])
    obtain ⟨b, y, my, ey, py⟩ := b
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem my
    have mq : q ≠ m := fun e => c (by rw [← ey, ← eq, getElem!_pos K.pools q l]; simp only [e])
    exact ⟨Q, ⟨by rw [hk, update_of_ne ne, b], _, by
      rw [hK, ← List.getElem_set_ne mq (by simpa using hm)]; exact List.getElem_mem _, ey, py⟩, .refl Q⟩
theorem AttemptIs.carry {keep x y} (c : Carry W i K k K' k' keep) (hx : keep x.pool) (h : AttemptIs W i K k x y) : AttemptIs W i K' k' x y := by
  obtain ⟨P, a, b, d, e, r, s, t, u⟩ := h
  obtain ⟨P', a', l⟩ := c _ _ _ hx a
  exact ⟨P', a', by rw [l.fields.1, b], d, e, r, s, by rw [l.fields.2.2.1, t], u.alike l⟩
theorem BlockIs.carry {keep b} (c : Carry W i K k K' k' keep) (hb : keep b.pool)
    (e : ∀ pid P, Has W i K k b.pool pid P → k'.blocks (pid, b.first) = k.blocks (pid, b.first)) (h : BlockIs W i K k b) : BlockIs W i K' k' b := by
  obtain ⟨pid, P, a, d, r, s, t, u, v, w, z⟩ := h
  obtain ⟨P', a', l⟩ := c _ _ _ hb a
  exact ⟨pid, P', a', d, r, by rw [l.fields.2.2.2]; exact s, t, u, v, fun m hm => (w m hm).alike l, by rw [e pid P a]; exact z⟩
theorem forall₂_mem {α β : Type} {R S : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys) (c : ∀ x ∈ xs, ∀ y, R x y → S x y) :
    List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (c _ (by simp) _ r) (ih fun x m => c x (by simp [m]))
theorem ListIs.carry {keep l} (c : Carry W i K k K' k' keep) (hl : keep l.pool) (hx : ∀ x ∈ l.attempts, keep x.pool)
    (e : ∀ d, l.d1 = bits d → l.id = nameOf (bits d) → k'.lists d = k.lists d) (h : ListIs W i K k l) : ListIs W i K' k' l := by
  obtain ⟨d, L, P, a, b, r, s, t, u, v, w, y, z⟩ := h
  obtain ⟨P', s', m⟩ := c _ _ _ hl s
  exact ⟨d, L, P', a, b, by rw [e d a b, r], s', t, u, v, forall₂_mem w fun x mx _ h => h.carry c (hx x mx), by rw [m.fields.1]; exact y, z.alike m⟩

/-! ## One step -/
/-- Each block, free attempt and list is an old one, on which the model has not moved, or is shown anew. -/
structure Parts (W : World Y) (i : Y.Party) (K : Keeper) (k : Kept Y) (K' : Keeper) (k' : Kept Y) (keep : Bytes → Prop) : Prop where
  blocks : ∀ b ∈ K'.blocks, (b ∈ K.blocks ∧ keep b.pool ∧
    ∀ pid P, Has W i K k b.pool pid P → k'.blocks (pid, b.first) = k.blocks (pid, b.first)) ∨ BlockIs W i K' k' b
  free : ∀ x ∈ K'.free, (x ∈ K.free ∧ keep x.pool ∧ ∀ pid P, Has W i K k x.pool pid P → k'.free (pid, x.j) = k.free (pid, x.j)) ∨
    ∃ y, k'.free (y.pid, y.j) = some y ∧ AttemptIs W i K' k' x y
  lists : ∀ l ∈ K'.lists, (l ∈ K.lists ∧ keep l.pool ∧ (∀ x ∈ l.attempts, keep x.pool) ∧
    ∀ d, l.d1 = bits d → l.id = nameOf (bits d) → k'.lists d = k.lists d) ∨ ListIs W i K' k' l
theorem Holds.step {keep} (H : Holds W i K k) (c : Carry W i K k K' k' keep) (hs : K'.s = K.s)
    (pools : ∀ x ∈ K'.pools, ∃ pid P, k'.pools pid = some P ∧ PoolIs W i x pid P)
    (seen : (∀ pid ∈ k'.seen, nameOf (bits pid) ∈ K'.named) ∧ ∀ pid, (k'.pools pid).isSome → pid ∈ k'.seen)
    (p : Parts W i K k K' k' keep) : Holds W i K' k' := by
  refine ⟨hs ▸ H.signer, pools, seen, fun b m => (p.blocks b m).elim (fun h => (H.blocks b h.1).carry c h.2.1 h.2.2) fun h => h,
    fun x m => (p.free x m).elim (fun h => ?_) fun h => h,
    fun l m => (p.lists l m).elim (fun h => (H.lists l h.1).carry c h.2.1 h.2.2.1 h.2.2.2) fun h => h⟩
  obtain ⟨y, e, a⟩ := H.free x h.1
  refine ⟨y, ?_, a.carry c h.2.1⟩
  obtain ⟨P, a, -, j, -⟩ := a
  rw [← j, h.2.2 _ _ a, j, e]
/-- A step that leaves pools and names as they are. -/
theorem Holds.same (H : Holds W i K k) (hs : K'.s = K.s) (hp : K'.pools = K.pools) (hn : K'.named = K.named) (kp : k'.pools = k.pools)
    (ks : k'.seen = k.seen) (p : Parts W i K k K' k' fun _ => True) : Holds W i K' k' :=
  H.step (.same hp kp) hs (by rw [hp, kp]; exact H.pools) (by rw [hn, kp, ks]; exact H.seen) p
/-- A step that changes the pool at place q on both sides. -/
theorem Holds.set (H : Holds W i K k) (n : (K.pools.map (·.id)).Nodup) (h : Has W i K k id pid P) {q : ℕ} (e : K.pool id = .ok q) {x' : Pool}
    (hs : K'.s = K.s) (hp : K'.pools = K.pools.set q x') (hn : K'.named = K.named) (kp : k'.pools = update k.pools pid (some P'))
    (ks : k'.seen = k.seen) (px : PoolIs W i x' pid P') (a : Alike P P') (p : Parts W i K k K' k' fun _ => True) : Holds W i K' k' := by
  obtain ⟨here, c⟩ := Carry.set (keep := fun _ => True) n h e hp kp px a
  refine H.step c hs (fun x mx => ?_) ⟨by rw [hn, ks]; exact H.seen.1, fun z s => ?_⟩ p
  · rw [hp] at mx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem mx
    by_cases c : q = m
    · subst c; rw [List.getElem_set_self]; exact ⟨pid, P', here.1, px⟩
    · rw [List.getElem_set_ne c]
      have l : m < K.pools.length := by simpa using hm
      obtain ⟨z, Q, b, py⟩ := H.pools _ (List.getElem_mem l)
      suffices ne : z ≠ pid from ⟨z, Q, by rw [kp, update_of_ne ne, b], py⟩
      rintro rfl
      obtain ⟨lq, eq⟩ := pool_ok e
      rw [getElem!_pos K.pools q lq] at eq
      have := (List.nodup_iff_injective_getElem.1 n) (a₁ := ⟨q, by simpa using lq⟩) (a₂ := ⟨m, by simpa using l⟩)
        (by simp only [List.getElem_map]; rw [eq, h.name, Pool.id, py.names.2.2.1])
      exact c (congrArg Fin.val this)
  · rw [ks]
    by_cases c : z = pid
    · exact c ▸ H.seen.2 pid (by rw [h.1]; rfl)
    · rw [kp, update_of_ne c] at s; exact H.seen.2 z s
/-- Nothing but pools has moved. -/
theorem Parts.sub (hb : K'.blocks ⊆ K.blocks) (hf : K'.free ⊆ K.free) (hl : K'.lists ⊆ K.lists) (kb : k'.blocks = k.blocks) (kf : k'.free = k.free)
    (kl : k'.lists = k.lists) : Parts W i K k K' k' fun _ => True :=
  ⟨fun _ m => .inl ⟨hb m, trivial, fun _ _ _ => by rw [kb]⟩, fun _ m => .inl ⟨hf m, trivial, fun _ _ _ => by rw [kf]⟩,
    fun _ m => .inl ⟨hl m, trivial, fun _ _ => trivial, fun _ _ _ => by rw [kl]⟩⟩
end Refine.Ogive.Play
