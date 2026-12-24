import Refine.Ogive.Proof.Once
/-! # What frees an attempt, and what opens a list -/
noncomputable section
namespace Refine.Ogive.Single
open Classical Common

theorem shape {α : Type} (K : Keeper) (b : Bytes) (step : Keeper → Listing → Step (Keeper × α)) :
    (K.onList b step).1.free = K.free ∨ ∃ l rest r, K.listOf b = some l ∧ step { K with lists := rest } l = .ok ((K.onList b step).1, r) := by
  unfold Keeper.onList
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i l rest e
  split
  · rename_i K' r k
    exact .inr ⟨l, rest, r, by rw [Keeper.listOf, e]; rfl, k⟩
  · exact .inl rfl
/-- Take frees attempts of the block that it names alone. -/
theorem take_frees (φ : Fns) (K : Keeper) (b : Bytes) : ∀ a ∈ (K.take φ b).1.free, a ∈ K.free ∨ ∃ y ∈ K.blocks, y.opened.isSome ∧ a.id ∈ y.ids ∧
    y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1 ∧ (K.take φ b).2 = .ok () := by
  intro a h
  simp only [Keeper.take, Keeper.onBlock] at h ⊢
  split at h
  · exact .inl h
  split at h
  · exact .inl h
  rename_i hl _ y rest e
  obtain ⟨-, -, my, py, -⟩ := takeOut_some e
  split at h
  · rename_i K' r k
    obtain ⟨n, -, k⟩ := bind_ok.1 k
    obtain ⟨⟨cms, sums, ct⟩, o, k⟩ := bind_ok.1 k
    simp only [bind_ok, pure_ok, need_ok, Prod.mk.injEq] at k
    obtain ⟨-, c, -, -, w, -, rfl, -⟩ := k
    rcases List.mem_append.1 h with h | h
    · exact .inl h
    · refine .inr ⟨y, my, by rw [must_ok.1 o]; rfl, ?_, py.1, py.2, ?_⟩
      · simp only [upTo, List.mem_map, List.mem_range] at h
        obtain ⟨m, hm, rfl⟩ := h
        simp only [Block.ids, upTo, List.mem_map, List.mem_range, Attempt.id]
        exact ⟨m, c ▸ hm, rfl⟩
      · rw [if_neg hl]
  · exact .inl h
theorem frees : Frees := fun φ K m a h => by
  cases m with
  | keep p => left; simp only [Keeper.move, Keeper.keep] at h; split at h <;> exact h
  | forget id => exact .inl (List.mem_of_mem_filter h)
  | close id => exact .inl h
  | dropBlocks => exact .inl h
  | commit b =>
    left; simp only [Keeper.move, Keeper.commit] at h
    repeat' (split at h)
    all_goals first | exact h | exact List.mem_of_mem_filter h
  | «open» b =>
    left; simp only [Keeper.move, Keeper.open, Keeper.onBlock] at h
    split at h
    · exact h
    split at h
    · exact h
    split at h
    · rename_i K' r k
      simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at k
      obtain ⟨n, -, -, -, -, -, -, -, -, -, v, -, rfl, -⟩ := k
      exact h
    · exact h
  | take b => exact (take_frees φ K b a h).imp id fun c => .inl ⟨b, rfl, c⟩
  | list b did gid i S ctx msg =>
    refine .inl (unless_free _ (fun y e => ?_) h)
    simp only [bind_ok] at e
    obtain ⟨x, -, -, -, e⟩ := e
    exact listed_free φ e
  | help b =>
    refine .inl (unless_free _ (fun y e => ?_) h)
    simp only [bind_ok] at e
    obtain ⟨x, -, -, -, e⟩ := e
    exact listed_free φ e
  | decline b =>
    refine .inl (unless_free _ (fun y e => ?_) h)
    simp only [bind_ok, pure_ok] at e
    obtain ⟨x, -, rfl⟩ := e
    exact fun _ h => (lessNamed_sub _ _ _).subset h
  | score b =>
    left; simp only [Keeper.move] at h
    rcases shape K b _ with e | ⟨l, rest, r, -, e⟩
    · rw [Keeper.score, e] at h; exact h
    rw [← Keeper.score] at e
    simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at e
    obtain ⟨n, -, -, -, -, -, l', -, -, -, e, -⟩ := e
    rw [← e] at h; exact h
  | release b =>
    left; simp only [Keeper.move] at h
    rcases shape K b _ with e | ⟨l, rest, r, -, e⟩
    · rw [Keeper.release, e] at h; exact h
    rw [← Keeper.release] at e
    simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at e
    obtain ⟨n, -, -, -, -, -, x, -, e, -⟩ := e
    rw [← e] at h; exact h
  | reclaim b =>
    simp only [Keeper.move] at h
    rcases shape K b _ with e | ⟨l, rest, r, o, e⟩
    · rw [Keeper.reclaim, e] at h; exact .inl h
    rw [← Keeper.reclaim] at e
    simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at e
    obtain ⟨-, -, -, f, -, g, e, -⟩ := e
    rw [← e] at h
    rcases List.mem_append.1 h with h | h
    · exact .inl h
    · exact .inr (.inr ⟨b, l, o, .inl ⟨rfl, f, g, h⟩⟩)
  | flags b =>
    left; simp only [Keeper.move] at h
    rcases shape K b _ with e | ⟨l, rest, r, -, e⟩
    · rw [Keeper.flags, e] at h; exact h
    rw [← Keeper.flags] at e
    simp only [bind_ok, need_ok] at e
    obtain ⟨n, -, k, -, -, -, -, -, e⟩ := e
    split at e <;> simp only [bind_ok, pure_ok, Prod.mk.injEq] at e <;> obtain ⟨f, -, e, -⟩ := e <;> rw [← e] at h <;> exact h
  | call b =>
    simp only [Keeper.move] at h
    rcases shape K b _ with e | ⟨l, rest, r, o, e⟩
    · rw [Keeper.call, e] at h; exact .inl h
    rw [← Keeper.call] at e
    simp only [bind_ok, need_ok, pure_ok, must_ok, Prod.mk.injEq] at e
    obtain ⟨n, -, -, -, y, f, -, g, e, -⟩ := e
    rw [← e] at h
    rcases List.mem_append.1 h with h | h
    · exact .inl h
    · exact .inr (.inr ⟨b, l, o, .inr ⟨rfl, ⟨y, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, g.1, g.2.2, g.2.1⟩, h⟩⟩)

/-- What a list keeps from its start, and the call at which it began. -/
def tag (l : Listing) : Bytes × List Attempt := (l.mu, l.attempts)
def Began (s : Signer) (m : Move) (t : Bytes × List Attempt) : Prop :=
  (∃ b S ctx msg, m = .list b s.g.did s.g.gid s.i S ctx msg ∧ t.1 = muOf s.g.tr ctx msg ∧ ∀ a ∈ t.2, a.set = S) ∨
  ∃ b x, m = .help b ∧ readList b = .ok x ∧ ¬ has x.approvers s.i ∧ size x.approvers = s.g.τ.T ∧ t.1 = muOf s.g.tr x.ctx x.msg ∧
    (∀ j, has x.approvers j → has x.set j) ∧ ∀ a ∈ t.2, a.set = x.set
def Carries (K K' : Keeper) (m : Move) : Prop := K'.s = K.s ∧ ∀ l ∈ K'.lists, (∃ l₀ ∈ K.lists, tag l = tag l₀) ∨ Began K.s m (tag l)
theorem got_set (free : List Attempt) (S : ℕ) : ∀ (l : List (Bytes × ℕ)) (got : List Attempt),
    l.mapM (fun y => must .refused (free.find? (Names S y ·))) = (.ok got : Step _) → ∀ a ∈ got, a.set = S := by
  intro l
  induction l with
  | nil => intro got h; simp only [List.mapM_nil, pure_ok] at h; subst h; simp
  | cons y l ih =>
    intro got h
    simp only [List.mapM_cons, bind_ok, pure_ok, must_ok] at h
    obtain ⟨a, ha, r, hr, rfl⟩ := h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · have := List.find?_some ha
      simp only [decide_eq_true_eq] at this
      exact this.2.2
    · exact ih r hr u hu
theorem Carries.sub {K K' : Keeper} {m} (hs : K'.s = K.s) (h : K'.lists ⊆ K.lists) : Carries K K' m := ⟨hs, fun l k => .inl ⟨l, h k, rfl⟩⟩
theorem onList_carries {α : Type} (K : Keeper) (m) (b : Bytes) (step : Keeper → Listing → Step (Keeper × α))
    (hs : ∀ K₀ l y, step K₀ l = .ok y → y.1.s = K₀.s ∧ ∀ u ∈ y.1.lists, u ∈ K₀.lists ∨ tag u = tag l) : Carries K (K.onList b step).1 m := by
  unfold Keeper.onList
  split
  · exact .sub rfl fun _ k => k
  split
  · exact .sub rfl fun _ k => k
  rename_i l rest e
  obtain ⟨-, er, ml, -, -⟩ := takeOut_some e
  have sub : rest ⊆ K.lists := er ▸ List.eraseP_sublist.subset
  split
  · rename_i K' r k
    exact ⟨(hs _ _ _ k).1, fun u mu => .inl (((hs _ _ _ k).2 u mu).elim (fun c => ⟨u, sub c, rfl⟩) fun c => ⟨l, ml, c⟩)⟩
  · exact .sub rfl sub
theorem snoc_mu {rest : List Listing} {l l' : Listing} (h : tag l' = tag l) : ∀ u ∈ rest ++ [l'], u ∈ rest ∨ tag u = tag l :=
  fun _ k => (List.mem_append.1 k).imp id fun c => by rw [List.mem_singleton.1 c, h]
theorem listed_carries (φ : Fns) {K : Keeper} {x y m} (e : K.listed φ x = .ok y)
    (h : ∀ got : List Attempt, (∀ j, has x.approvers j → has x.set j) → size x.approvers = K.s.g.τ.T → (∀ a ∈ got, a.set = x.set) → Began K.s m (muOf K.s.g.tr x.ctx x.msg, got)) : Carries K y.1 m := by
  simp only [Keeper.listed, bind_ok, need_ok, pure_ok] at e
  obtain ⟨n, -, -, c, -, -, got, hg, -, -, rfl⟩ := e
  exact ⟨rfl, fun l k => (List.mem_append.1 k).imp (fun c => ⟨l, c, rfl⟩) fun d => by rw [List.mem_singleton.1 d]; exact h got c.2.1 c.2.2.1 (got_set _ _ _ _ hg)⟩
theorem unless_carries {α : Type} {K : Keeper} {m} (s : Step (Keeper × α)) (hs : ∀ y, s = .ok y → Carries K y.1 m) :
    Carries K (K.unlessRefused s).1 m := by
  cases s with
  | ok y => exact hs y rfl
  | error w => exact .sub rfl fun _ k => k
theorem onBlock_carries {α : Type} (K : Keeper) (m) (b : Bytes) (step : Keeper → Block → ℕ → Step (Keeper × α))
    (hs : ∀ K₀ x n y, step K₀ x n = .ok y → y.1.s = K₀.s ∧ y.1.lists = K₀.lists) : Carries K (K.onBlock b step).1 m := by
  unfold Keeper.onBlock
  split
  · exact .sub rfl fun _ k => k
  split
  · exact .sub rfl fun _ k => k
  dsimp only
  split
  · rename_i K' r k
    obtain ⟨n, -, k⟩ := bind_ok.1 k
    exact .sub (hs _ _ _ _ k).1 fun _ c => (hs _ _ _ _ k).2 ▸ c
  · exact .sub rfl fun _ k => k
theorem carries (φ : Fns) (K : Keeper) (m : Move) : Carries K (K.move φ m) m := by
  cases m with
  | keep a => simp only [Keeper.move, Keeper.keep]; split <;> exact .sub rfl fun _ k => k
  | forget id => exact .sub rfl List.filter_sublist.subset
  | close id => exact .sub rfl List.eraseP_sublist.subset
  | dropBlocks => exact .sub rfl fun _ k => k
  | commit b =>
    simp only [Keeper.move, Keeper.commit]
    repeat' split
    all_goals first | exact .sub rfl fun _ k => k | exact .sub rfl List.filter_sublist.subset
  | «open» b =>
    refine onBlock_carries K _ b _ fun K₀ x n y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨-, -, -, -, -, -, -, -, v, -, rfl⟩ := e
    exact ⟨rfl, rfl⟩
  | take b =>
    refine onBlock_carries K _ b _ fun K₀ x n y e => ?_
    obtain ⟨⟨cms, sums, ct⟩, -, e⟩ := bind_ok.1 e
    simp only [bind_ok, pure_ok] at e
    obtain ⟨-, -, -, -, w, -, rfl⟩ := e
    exact ⟨rfl, rfl⟩
  | list b did gid i S ctx msg =>
    refine unless_carries _ fun y e => ?_
    simp only [bind_ok, need_ok] at e
    obtain ⟨x, -, -, c, e⟩ := e
    exact listed_carries φ e fun _ _ _ z => .inl ⟨b, S, ctx, msg, by rw [c.1, c.2.1, c.2.2.1], by rw [c.2.2.2.2.1, c.2.2.2.2.2],
      c.2.2.2.1 ▸ z⟩
  | help b =>
    refine unless_carries _ fun y e => ?_
    simp only [bind_ok, need_ok] at e
    obtain ⟨x, r, -, c, e⟩ := e
    exact listed_carries φ e fun _ w d z => .inr ⟨b, x, rfl, r, c, d, rfl, w, z⟩
  | decline b =>
    refine unless_carries _ fun y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨x, -, rfl⟩ := e
    exact .sub rfl fun _ k => k
  | score b =>
    refine onList_carries K _ b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨n, -, -, -, -, -, l', r, -, -, rfl⟩ := e
    refine ⟨rfl, snoc_mu ?_⟩
    unfold Listing.reopen at r
    split at r <;> simp only [bind_ok, pure_ok] at r
    · obtain ⟨_, -, rfl⟩ := r; rfl
    · obtain ⟨-, -, -, -, rfl⟩ := r; rfl
  | release b =>
    refine onList_carries K _ b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨n, -, -, -, -, -, x, -, rfl⟩ := e
    exact ⟨rfl, snoc_mu rfl⟩
  | reclaim b =>
    refine onList_carries K _ b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨-, -, -, -, -, -, rfl⟩ := e
    exact ⟨rfl, fun _ k => .inl k⟩
  | flags b =>
    refine onList_carries K _ b _ fun K₀ l y e => ?_
    simp only [bind_ok] at e
    obtain ⟨n, -, link, -, -, -, -, -, e⟩ := e
    split at e <;> simp only [bind_ok, pure_ok] at e <;> obtain ⟨u, v, e⟩ := e <;> rw [← e] <;> refine ⟨rfl, snoc_mu ?_⟩
    · simp only [openChain, bind_ok, pure_ok] at v
      obtain ⟨-, -, rfl⟩ := v; rfl
    · rw [← v]; rfl
  | call b =>
    refine onList_carries K _ b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨n, -, -, -, x, -, -, -, rfl⟩ := e
    exact ⟨rfl, fun _ k => .inl k⟩
theorem approved : Approved := fun φ s ms => by
  suffices ∀ (K : Keeper) (past : List Move), K.s = s → (∀ l ∈ K.lists, ∃ m ∈ past, Began s m (tag l)) →
      ∀ l ∈ (ms.foldl (Keeper.move φ) K).lists, ∃ m ∈ past ++ ms, Began s m (tag l) by
    intro l k
    obtain ⟨m, hm, c⟩ := this (.new s) [] rfl (by simp [Keeper.new]) l k
    rcases c with ⟨b, S, ctx, msg, rfl, c⟩ | ⟨b, x, rfl, c⟩
    · exact .inl ⟨b, S, ctx, msg, hm, c⟩
    · exact .inr ⟨b, x, hm, c⟩
  induction ms with
  | nil => exact fun K past _ h => by simpa using h
  | cons m ms ih =>
    intro K past hs h
    have c := carries φ K m
    rw [List.foldl_cons, List.append_cons]
    refine ih _ _ (c.1.trans hs) fun l k => (c.2 l k).elim (fun ⟨l₀, a, e⟩ => ?_) fun d => ⟨m, by simp, hs ▸ d⟩
    obtain ⟨m₀, a, d⟩ := h l₀ a
    exact ⟨m₀, by simp [a], e ▸ d⟩
end Refine.Ogive.Single
