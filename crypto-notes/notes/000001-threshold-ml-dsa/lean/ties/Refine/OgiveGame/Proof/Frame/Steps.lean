import Refine.OgiveGame.Proof.Frame.Carry
import Refine.OgiveGame.Proof.Frame.Tidy
/-! # Holds under the common changes -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
open _root_.Ogive (Hash Listed)
set_option maxRecDepth 4000
variable {f : Shape} {Y : Setup f} {W : World Y} {i : Y.Party} {K K' : Keeper} {k k' : Kept Y} {id : Bytes} {pid : Hash} {P P' : Held Y}

/-- The text drops blocks, free attempts or lists. -/
theorem Holds.sub (H : Holds W i K k) {b x l} (hb : b ⊆ K.blocks) (hf : x ⊆ K.free) (hl : l ⊆ K.lists) :
    Holds W i { K with blocks := b, free := x, lists := l } k := H.same rfl rfl rfl rfl rfl (.sub hb hf hl rfl rfl rfl)
theorem AttemptIs.same {x y} (h : AttemptIs W i K k x y) (hp : K'.pools = K.pools) (kp : k'.pools = k.pools) : AttemptIs W i K' k' x y :=
  h.carry (.same (keep := fun _ => True) hp kp) trivial
theorem Has.same (h : Has W i K k id pid P) (hp : K'.pools = K.pools) (kp : k'.pools = k.pools) : Has W i K' k' id pid P := by
  unfold Has; rw [hp, kp]; exact h
theorem AttemptIs.name {x y} (h : AttemptIs W i K k x y) : x.id = (nameOf (bits y.pid), y.j) := by
  obtain ⟨P, a, -, j, -⟩ := h; rw [Attempt.id, a.name, j]

/-! ## Ending a pool -/
theorem forget_mem {x : Pool} (n : (K.pools.map (·.id)).Nodup) : x ∈ (K.forget id).pools ↔ x ∈ K.pools ∧ x.id ≠ id := by
  refine ⟨fun m => ⟨List.mem_of_mem_eraseP m, fun e => ?_⟩, fun m => (List.mem_eraseP_of_neg (by simpa using m.2)).2 m.1⟩
  obtain ⟨y, l₁, l₂, -, py, e₁, e₂⟩ := List.exists_of_eraseP (p := fun y : Pool => decide (y.id = id)) (List.mem_of_mem_eraseP m) (by simpa using e)
  rw [Keeper.forget, e₂] at m
  rw [e₁, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at n
  exact n.1 ((of_decide_eq_true py).trans e.symm ▸ List.mem_map_of_mem m)
/-- The text ends a pool. The model keeps all pools of other names, with their blocks, attempts and lists. -/
theorem Holds.forgotten (H : Holds W i K k) (n : (K.pools.map (·.id)).Nodup) (ks : k'.seen = k.seen)
    (kp : ∀ z, k'.pools z = k.pools z ∨ k'.pools z = none ∧ nameOf (bits z) = id)
    (kb : ∀ z a, nameOf (bits z) ≠ id → k'.blocks (z, a) = k.blocks (z, a)) (kf : ∀ z a, nameOf (bits z) ≠ id → k'.free (z, a) = k.free (z, a))
    (kl : ∀ d, ∀ L ∈ k.lists d, nameOf (bits L.pid) ≠ id → (∀ x ∈ L.places, nameOf (bits x.pid) ≠ id) → k'.lists d = some L) :
    Holds W i (K.forget id) k' := by
  have pool {z Q} (c : nameOf (bits z) ≠ id) (e : k.pools z = some Q) : k'.pools z = some Q := ((kp z).resolve_right fun h => c h.2).trans e
  refine H.step (keep := (· ≠ id)) (fun id' z Q c h => ⟨Q, ⟨pool (h.name ▸ c) h.1, ?_⟩, .refl Q⟩) rfl (fun x m => ?_)
    ⟨ks ▸ H.seen.1, fun z s => ks ▸ H.seen.2 z ?_⟩ ⟨fun b m => ?_, fun x m => ?_, fun l m => ?_⟩
  · obtain ⟨-, x, m, e, p⟩ := h
    exact ⟨x, (forget_mem n).2 ⟨m, e ▸ c⟩, e, p⟩
  · obtain ⟨m, c⟩ := (forget_mem n).1 m
    obtain ⟨z, Q, e, p⟩ := H.pools x m
    exact ⟨z, Q, pool (by rwa [← p.names.2.2.1]) e, p⟩
  · rcases kp z with e | e
    · rwa [← e]
    · rw [e.1] at s; cases s
  · obtain ⟨m, c⟩ := List.mem_filter.1 m
    exact .inl ⟨m, by simpa using c, fun z Q h => kb z _ (h.name ▸ by simpa using c)⟩
  · obtain ⟨m, c⟩ := List.mem_filter.1 m
    exact .inl ⟨m, by simpa using c, fun z Q h => kf z _ (h.name ▸ by simpa using c)⟩
  · obtain ⟨m, c⟩ := List.mem_filter.1 m
    have c : l.pool ≠ id ∧ ∀ a ∈ l.attempts, a.pool ≠ id := by simpa [Listing.Reads] using c
    refine .inl ⟨m, c.1, c.2, fun d e _ => ?_⟩
    obtain ⟨d', L, Q, a, -, r, s, -, -, -, w, -⟩ := H.lists l m
    obtain rfl := hash_inj (e.symm.trans a)
    rw [r]
    refine kl d L r (s.name ▸ c.1) fun y my => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem my
    have lj : j < l.attempts.length := w.length_eq ▸ hj
    have := (List.forall₂_iff_get.1 w).2 j lj hj
    have nm := congrArg Prod.fst this.name
    exact fun e => c.2 _ (List.getElem_mem lj) (nm.trans e)
theorem Holds.forget (H : Holds W i K k) (n : (K.pools.map (·.id)).Nodup) (id : Bytes) : Holds W i (K.forget id) k :=
  H.forgotten n rfl (fun _ => .inl rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ e _ _ => e
/-- Both sides end the pool. -/
theorem Holds.drop (H : Holds W i K k) (n : (K.pools.map (·.id)).Nodup) (pid : Hash) : Holds W i (K.forget (nameOf (bits pid))) (k.drop pid) := by
  have ne {z : Hash} (c : nameOf (bits z) ≠ nameOf (bits pid)) : z ≠ pid := fun e => c (e ▸ rfl)
  refine H.forgotten n rfl (fun z => ?_) (fun z a c => if_neg (ne c)) (fun z a c => if_neg (ne c)) fun d L e a b => ?_
  · by_cases c : z = pid
    · exact .inr ⟨c ▸ update_self .., c ▸ rfl⟩
    · exact .inl (update_of_ne c ..)
  · show (k.lists d).filter _ = _
    rw [Option.mem_def.1 e, Option.filter_some, if_pos (decide_eq_true ⟨ne a, fun x m => ne (b x m)⟩)]

/-! ## Keeping a pool -/
theorem Holds.keep (H : Holds W i K k) {x : Pool} (ok : (K.keep x).2.isOk) (p : PoolIs W i x pid P) : Holds W i (K.keep x).1 (k.keep pid P) := by
  unfold Keeper.keep at ok ⊢
  split at ok
  swap; · cases ok
  rename_i c
  rw [if_pos c]
  have new : pid ∉ k.seen := fun m => c.2.2.1 (by rw [Pool.id, p.names.2.2.1]; exact H.seen.1 pid m)
  have ne {z Q} (e : k.pools z = some Q) : z ≠ pid := fun h => new (h ▸ H.seen.2 z (by rw [e]; rfl))
  rw [_root_.Ogive.Keeper.keep, if_neg new]
  refine H.step (keep := fun _ => True) (fun id z Q _ h => ⟨Q, ⟨(update_of_ne (ne h.1) ..).trans h.1, ?_⟩, .refl Q⟩) rfl (fun y m => ?_)
    ⟨fun z m => ?_, fun z s => ?_⟩ (.sub (fun _ m => m) (fun _ m => m) (fun _ m => m) rfl rfl rfl)
  · obtain ⟨-, y, m, e⟩ := h
    exact ⟨y, List.mem_append_left _ m, e⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨z, Q, e, py⟩ := H.pools y m
      exact ⟨z, Q, (update_of_ne (ne e) ..).trans e, py⟩
    · exact ⟨pid, P, update_self .., List.mem_singleton.1 m ▸ p⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_append_right _ (by rw [Pool.id, p.names.2.2.1]; simp)
    · exact List.mem_append_left _ (H.seen.1 z m)
  · by_cases c : z = pid
    · simp [c]
    · exact List.mem_cons_of_mem _ (H.seen.2 z ((congrArg Option.isSome (update_of_ne c _ k.pools)).symm.trans s))
/-- Both sides change the counters or links of the pool at place q, and nothing else. -/
theorem Holds.setPool (H : Holds W i K k) (n : (K.pools.map (·.id)).Nodup) (h : Has W i K k id pid P) {q : ℕ} (e : K.pool id = .ok q) {x' : Pool}
    (px : PoolIs W i x' pid P') (a : Alike P P') : Holds W i { K with pools := K.pools.set q x' } (k.setPool pid P') :=
  H.set n h e rfl rfl rfl rfl rfl px a (.sub (fun _ m => m) (fun _ m => m) (fun _ m => m) rfl rfl rfl)

/-! ## Blocks -/
/-- The model changes a block that the text does not hold. -/
theorem Holds.staleBlock (H : Holds W i K k) {a : ℕ} (h : ∀ b ∈ K.blocks, ¬ (b.pool = nameOf (bits pid) ∧ b.first = a)) (o) :
    Holds W i K (k.setBlock (pid, a) o) :=
  H.same rfl rfl rfl rfl rfl ⟨fun b m => .inl ⟨m, trivial, fun z _ c => update_of_ne (fun e => h b m
      ⟨by rw [c.name, (Prod.mk.inj e).1], (Prod.mk.inj e).2⟩) ..⟩, fun _ m => .inl ⟨m, trivial, fun _ _ _ => rfl⟩,
    fun _ m => .inl ⟨m, trivial, fun _ _ => trivial, fun _ _ _ => rfl⟩⟩
theorem Holds.blocks_apart (H : Holds W i K k) (T : Tidy K) {y rest} (p : K.blocks.Perm (y :: rest)) :
    ∀ b ∈ rest, ¬ (b.pool = y.pool ∧ b.first = y.first) := fun b m e => by
  have one (z) (mz : z ∈ K.blocks) : (z.pool, z.first) ∈ z.ids := by
    obtain ⟨-, -, -, c, -⟩ := H.blocks z mz
    exact List.mem_map.2 ⟨0, List.mem_range.2 c, rfl⟩
  have a := (T.live (y.pool, y.first)).1
  have c := List.count_pos_iff.2 (one y (p.symm.subset (by simp)))
  have d := List.count_pos_iff.2 (List.mem_flatMap.2 ⟨b, m, e.1 ▸ e.2 ▸ one b (p.symm.subset (by simp [m]))⟩)
  rw [live_count, count_perm _ p] at a
  omega
/-- The text takes a block out, and the model sets its entry to any value. -/
theorem Holds.setBlock (H : Holds W i K k) (T : Tidy K) {y rest} (p : K.blocks.Perm (y :: rest)) (e : y.pool = nameOf (bits pid)) (o) :
    Holds W i { K with blocks := rest } (k.setBlock (pid, y.first) o) :=
  (H.sub (fun _ m => p.symm.subset (List.mem_cons_of_mem _ m)) (fun _ m => m) fun _ m => m).staleBlock (e ▸ H.blocks_apart T p) o
theorem Holds.snocBlock (H : Holds W i K k) {y} (h : BlockIs W i K k y) : Holds W i { K with blocks := K.blocks ++ [y] } k :=
  { H with blocks := fun b m => (List.mem_append.1 m).elim (H.blocks b) fun m => List.mem_singleton.1 m ▸ h }

/-! ## Lists -/
/-- The model changes a list that the text does not hold. -/
theorem Holds.staleList (H : Holds W i K k) {d : Hash} (h : ∀ l ∈ K.lists, l.id ≠ nameOf (bits d)) (o) : Holds W i K (k.setList d o) :=
  H.same rfl rfl rfl rfl rfl ⟨fun _ m => .inl ⟨m, trivial, fun _ _ _ => rfl⟩, fun _ m => .inl ⟨m, trivial, fun _ _ _ => rfl⟩,
    fun l m => .inl ⟨m, trivial, fun _ _ => trivial, fun z _ c => update_of_ne (fun e : z = d => h l m (e ▸ c)) ..⟩⟩
/-- The text takes a list out, and the model sets its entry to any value. -/
theorem Holds.setList (H : Holds W i K k) (T : Tidy K) {l rest} (p : K.lists.Perm (l :: rest)) {d : Hash} (e : l.id = nameOf (bits d)) (o) :
    Holds W i { K with lists := rest } (k.setList d o) :=
  (H.sub (fun _ m => m) (fun _ m => m) fun _ m => p.symm.subset (List.mem_cons_of_mem _ m)).staleList (e ▸ T.apart p) o
theorem Holds.snocList (H : Holds W i K k) {l} (h : ListIs W i K k l) : Holds W i { K with lists := K.lists ++ [l] } k :=
  { H with lists := fun y m => (List.mem_append.1 m).elim (H.lists y) fun m => List.mem_singleton.1 m ▸ h }

/-! ## The stock -/
/-- Both sides free attempts. -/
theorem Holds.release (H : Holds W i K k) {xs ys} (h : List.Forall₂ (AttemptIs W i K k) xs ys) (n : ((K.free ++ xs).map Attempt.id).Nodup) :
    Holds W i { K with free := K.free ++ xs } (k.release ys) := by
  have ids : xs.map Attempt.id = ys.map fun y => (nameOf (bits y.pid), y.j) := by
    clear n; induction h with
    | nil => rfl
    | cons r _ ih => rw [List.map_cons, List.map_cons, r.name, ih]
  rw [List.map_append, List.nodup_append, ids] at n
  refine H.same rfl rfl rfl rfl rfl ⟨fun _ m => .inl ⟨m, trivial, fun _ _ _ => rfl⟩, fun x m => ?_,
    fun _ m => .inl ⟨m, trivial, fun _ _ => trivial, fun _ _ _ => rfl⟩⟩
  rcases List.mem_append.1 m with m | m
  · refine .inl ⟨m, trivial, fun z Q c => ?_⟩
    show (ys.find? _ <|> _) = _
    rw [List.find?_eq_none.2 fun y my e => n.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem my) (by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (of_decide_eq_true e); rw [Attempt.id, c.name, e₁, e₂])]; rfl
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have lj : j < ys.length := h.length_eq ▸ hj
    refine .inr ⟨ys[j], ?_, ((List.forall₂_iff_get.1 h).2 j hj lj).same rfl rfl⟩
    show (ys.find? _ <|> _) = _
    cases e : ys.find? fun a => (a.pid, a.j) = (ys[j].pid, ys[j].j) with
    | none => simpa using List.find?_eq_none.1 e _ (List.getElem_mem lj)
    | some y =>
      have e' := List.find?_some e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (of_decide_eq_true e')
      rw [List.inj_on_of_nodup_map n.2.1 (List.mem_of_find?_eq_some e) (List.getElem_mem lj) (by simp only [e₁, e₂])]; rfl
/-- Both sides take attempts out of the stock. -/
theorem Holds.unfree (H : Holds W i K k) {x : List Attempt} (hx : x ⊆ K.free) (gone : List (Hash × ℕ))
    (h : ∀ a ∈ x, ∀ y ∈ gone, a.id ≠ (nameOf (bits y.1), y.2)) :
    Holds W i { K with free := x } { k with free := fun z => if z ∈ gone then none else k.free z } :=
  H.same rfl rfl rfl rfl rfl ⟨fun _ m => .inl ⟨m, trivial, fun _ _ _ => rfl⟩,
    fun a m => .inl ⟨hx m, trivial, fun _ _ c => if_neg fun e => h a m _ e (by rw [Attempt.id, c.name])⟩,
    fun _ m => .inl ⟨m, trivial, fun _ _ => trivial, fun _ _ _ => rfl⟩⟩
theorem Holds.new (s : Signer) (h : s.g = Y.group W.a W.t ∧ s.i = i + 1 ∧ s.key = keyName (i + 1) ∧ s.seed = seedName) :
    Holds W i (.new s) .empty := ⟨h, nofun, ⟨nofun, nofun⟩, nofun, nofun, nofun⟩
end Refine.Ogive.Play
