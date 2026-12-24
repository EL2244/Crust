import Refine.OgiveGame.Proof.Holds
/-! # What each call of the text keeps -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
variable {K K' : Keeper}

theorem Tidy.new (s : Signer) : Tidy (.new s) :=
  ⟨⟨by simp [Keeper.new], by simp [Keeper.new], by simp [Keeper.new], by simp [Keeper.new]⟩, by simp [Keeper.new, Keeper.live], by simp [Keeper.new]⟩
theorem Tidy.goes (h : Tidy K) {gone} (g : Goes K K' [] gone) (ids : (K'.lists.map (·.id)).Nodup) : Tidy K' :=
  ⟨g.base, fun x => by
    have a := g.live x; have c := h.live x
    rw [List.count_nil] at a
    exact ⟨by omega, fun k => g.next x (c.2 (by omega))⟩, ids⟩
theorem Tidy.sub (h : Tidy K) {b f l} (hb : b.Sublist K.blocks) (hf : f.Sublist K.free) (hl : l.Sublist K.lists) :
    Tidy { K with blocks := b, free := f, lists := l } := h.goes (less_goes h.base hb hf hl) (h.ids.sublist (hl.map _))
theorem Tidy.forget (h : Tidy K) (id : Bytes) : Tidy (K.forget id) :=
  h.goes (forget_goes h.base id) (h.ids.sublist (List.filter_sublist.map _))
theorem Tidy.keep (h : Tidy K) (a : Pool) (ha : a.link = none) : Tidy (K.keep a).1 :=
  h.goes (keep_goes h.base a ha) (by unfold Keeper.keep; split <;> exact h.ids)
theorem Tidy.pools (h : Tidy K) : (K.pools.map (·.id)).Nodup := h.base.ids
theorem Tidy.nodup (h : Tidy K) : K.live.Nodup := List.nodup_iff_count_le_one.2 fun x => (h.live x).1
theorem Tidy.free (h : Tidy K) : (K.free.map Attempt.id).Nodup := h.nodup.sublist (by
  rw [Keeper.live, List.append_assoc]; exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
/-- The other lists have other names. -/
theorem Tidy.apart (h : Tidy K) {l rest} (p : K.lists.Perm (l :: rest)) : ∀ y ∈ rest, y.id ≠ l.id := fun y m e =>
  (List.nodup_cons.1 ((p.map _).nodup_iff.1 h.ids)).1 (e ▸ List.mem_map_of_mem m)

/-- A call keeps the names of lists apart and adds no pool. -/
def Slim (K K' : Keeper) : Prop := ((K.lists.map (·.id)).Nodup → (K'.lists.map (·.id)).Nodup) ∧ K'.pools.length ≤ K.pools.length ∧
  K'.named = K.named
theorem Slim.sub (hl : K'.lists.Sublist K.lists) (hp : K'.pools.length ≤ K.pools.length) (hn : K'.named = K.named := by rfl) : Slim K K' :=
  ⟨fun h => h.sublist (hl.map _), hp, hn⟩
theorem onList_lean {α : Type} (K : Keeper) (b : Bytes) (step : Keeper → Listing → Step (Keeper × α))
    (hs : ∀ K₀ l y, step K₀ l = .ok y → (y.1.pools.length = K₀.pools.length ∧ y.1.named = K₀.named) ∧
      (y.1.lists = K₀.lists ∨ ∃ u, y.1.lists = K₀.lists ++ [u] ∧ u.id = l.id)) :
    Slim K (K.onList b step).1 := by
  unfold Keeper.onList
  split
  · exact .sub (.refl _) le_rfl
  split
  · exact .sub (.refl _) le_rfl
  rename_i l rest e
  obtain ⟨-, er, -, -, perm⟩ := takeOut_some e
  have sub : rest.Sublist K.lists := er ▸ List.eraseP_sublist
  split
  · rename_i K' r k
    obtain ⟨a, c | ⟨u, c, d⟩⟩ := hs _ _ _ k
    · exact .sub (c ▸ sub) a.1.le a.2
    · refine ⟨fun h => ?_, a.1.le, a.2⟩
      rw [show K'.lists = rest ++ [u] from c, List.map_append, List.map_cons, List.map_nil, d]
      exact (List.perm_append_singleton _ _).nodup_iff.2 ((perm.map _).nodup_iff.1 h)
  · exact .sub sub le_rfl
theorem onBlock_lean {α : Type} (K : Keeper) (b : Bytes) (step : Keeper → Block → ℕ → Step (Keeper × α))
    (hs : ∀ K₀ x n y, step K₀ x n = .ok y → (y.1.pools.length = K₀.pools.length ∧ y.1.named = K₀.named) ∧ y.1.lists = K₀.lists) :
    Slim K (K.onBlock b step).1 := by
  unfold Keeper.onBlock
  split
  · exact .sub (.refl _) le_rfl
  split
  · exact .sub (.refl _) le_rfl
  dsimp only
  split
  · rename_i K' r k
    obtain ⟨n, -, k⟩ := bind_ok.1 k
    exact .sub ((hs _ _ _ _ k).2 ▸ .refl _) (hs _ _ _ _ k).1.1.le (hs _ _ _ _ k).1.2
  · exact .sub (.refl _) le_rfl
theorem unless_lean {α : Type} (s : Step (Keeper × α)) (hs : ∀ y, s = .ok y → Slim K y.1) : Slim K (K.unlessRefused s).1 := by
  cases s with
  | ok y => exact hs y rfl
  | error w => exact .sub (.refl _) le_rfl
theorem forget_lean (K : Keeper) (id : Bytes) : Slim K (K.forget id) := .sub List.filter_sublist List.eraseP_sublist.length_le
variable [Shake] (φ : Fns)
theorem listed_lean {x y} (e : K.listed φ x = .ok y) : Slim K y.1 := by
  simp only [Keeper.listed, bind_ok, need_ok, pure_ok] at e
  obtain ⟨n, -, -, -, -, -, got, -, -, c, rfl⟩ := e
  refine ⟨fun h => ?_, le_rfl, rfl⟩
  rw [List.map_append, List.nodup_append]
  exact ⟨h, by simp, fun u m v n e => by
    obtain ⟨l, m', rfl⟩ := List.mem_map.1 m
    exact c.2 l m' (e.trans (by simpa using n))⟩
theorem move_lean (K : Keeper) (m : Move) (hm : ∀ a, m ≠ .keep a) : Slim K (K.move φ m) := by
  cases m with
  | keep a => exact absurd rfl (hm a)
  | forget id => exact forget_lean K id
  | close id => exact .sub List.eraseP_sublist le_rfl
  | dropBlocks => exact .sub (.refl _) le_rfl
  | commit b =>
    simp only [Keeper.move, Keeper.commit]
    repeat' split
    all_goals first | exact .sub (.refl _) (by simp) | exact .sub List.filter_sublist (List.eraseP_sublist.length_le.trans (by simp))
  | «open» b =>
    refine onBlock_lean K b _ fun K₀ x n y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨-, -, -, -, -, -, -, -, v, -, rfl⟩ := e
    exact ⟨⟨by dsimp only; split <;> simp, rfl⟩, rfl⟩
  | take b =>
    refine onBlock_lean K b _ fun K₀ x n y e => ?_
    obtain ⟨⟨cms, sums, ct⟩, -, e⟩ := bind_ok.1 e
    simp only [bind_ok, pure_ok] at e
    obtain ⟨-, -, -, -, w, -, rfl⟩ := e
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  | list b did gid j S ctx msg =>
    refine unless_lean _ fun y e => ?_
    simp only [bind_ok] at e
    obtain ⟨x, -, -, -, e⟩ := e
    exact listed_lean φ e
  | help b =>
    refine unless_lean _ fun y e => ?_
    simp only [bind_ok] at e
    obtain ⟨x, -, -, -, e⟩ := e
    exact listed_lean φ e
  | decline b =>
    refine unless_lean _ fun y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨x, -, rfl⟩ := e
    exact .sub (.refl _) le_rfl
  | score b =>
    refine onList_lean K b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨n, -, -, -, -, -, l', r, -, -, rfl⟩ := e
    refine ⟨⟨by simp, rfl⟩, .inr ⟨_, rfl, ?_⟩⟩
    unfold Listing.reopen at r
    split at r <;> simp only [bind_ok, pure_ok] at r
    · obtain ⟨_, -, rfl⟩ := r; rfl
    · obtain ⟨-, -, -, -, rfl⟩ := r; rfl
  | release b =>
    refine onList_lean K b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨n, -, -, -, -, -, x, -, rfl⟩ := e
    exact ⟨⟨rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩⟩
  | reclaim b =>
    refine onList_lean K b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨-, -, -, -, -, -, rfl⟩ := e
    exact ⟨⟨rfl, rfl⟩, .inl rfl⟩
  | flags b =>
    refine onList_lean K b _ fun K₀ l y e => ?_
    simp only [bind_ok] at e
    obtain ⟨n, -, link, -, -, -, -, -, e⟩ := e
    split at e <;> simp only [bind_ok, pure_ok] at e <;> obtain ⟨u, v, e⟩ := e <;> rw [← e] <;> refine ⟨⟨rfl, rfl⟩, .inr ⟨_, rfl, ?_⟩⟩
    · simp only [openChain, bind_ok, pure_ok] at v
      obtain ⟨-, -, rfl⟩ := v; rfl
    · rw [← v]; rfl
  | call b =>
    refine onList_lean K b _ fun K₀ l y e => ?_
    simp only [bind_ok, pure_ok] at e
    obtain ⟨n, -, -, -, x, -, -, -, rfl⟩ := e
    exact ⟨⟨rfl, rfl⟩, .inl rfl⟩
theorem Tidy.move (h : Tidy K) (m : Move) (hm : ∀ a, m ≠ .keep a) : Tidy (K.move φ m) := by
  have g := Single.goes φ h.base m fun a e => absurd e (hm a)
  obtain ⟨d1, d2⟩ := drawn_new φ h.base m
  refine ⟨g.base, fun x => ?_, (move_lean φ K m hm).1 h.ids⟩
  have a := g.live x
  have b := List.nodup_iff_count_le_one.1 d1 x
  have c := h.live x
  by_cases z : 0 < K.live.count x
  · have : (K.drawn m).count x = 0 := List.count_eq_zero.2 fun k => (d2 x k).1 (c.2 z)
    exact ⟨by omega, fun _ => g.next x (c.2 z)⟩
  · exact ⟨by omega, fun k => (d2 x (List.count_pos_iff.1 (by omega))).2⟩
/-- Each request keeps Tidy and the signer, and adds no pool. -/
theorem Tidy.run (φ : ℕ → Fns) (h : Tidy K) (r : Request) :
    Tidy (r.run φ K).2 ∧ (r.run φ K).2.s = K.s ∧ (r.run φ K).2.pools.length ≤ K.pools.length ∧ (r.run φ K).2.named = K.named := by
  have one (n : ℕ) (m : Move) (hm : ∀ a, m ≠ .keep a) :
      Tidy (K.move (φ n) m) ∧ (K.move (φ n) m).s = K.s ∧ (K.move (φ n) m).pools.length ≤ K.pools.length ∧ (K.move (φ n) m).named = K.named :=
    ⟨h.move _ m hm, (Single.goes _ h.base m fun a e => absurd e (hm a)).s, (move_lean _ K m hm).2⟩
  cases r with
  | forget id => exact one 0 (.forget id) nofun
  | close id => exact one 0 (.close id) nofun
  | dropBlocks => exact one 0 .dropBlocks nofun
  | commit b =>
    obtain ⟨a, c, d⟩ := one 0 (.commit b) nofun
    simp only [Request.run]
    split
    · exact ⟨a.forget _, c, (forget_lean _ _).2.1.trans d.1, d.2⟩
    · exact ⟨a, c, d⟩
  | «open» b => exact one 0 (.open b) nofun
  | take b => exact one 0 (.take b) nofun
  | list b did gid j S ctx msg => exact one 0 (.list b did gid j S ctx msg) nofun
  | help b => exact one 0 (.help b) nofun
  | decline b => exact one 0 (.decline b) nofun
  | score b => exact one 0 (.score b) nofun
  | release b => exact one 1 (.release b) nofun
  | reclaim b => exact one 0 (.reclaim b) nofun
  | flags b => exact one _ (.flags b) nofun
  | call b => exact one 0 (.call b) nofun
end Refine.Ogive.Play
