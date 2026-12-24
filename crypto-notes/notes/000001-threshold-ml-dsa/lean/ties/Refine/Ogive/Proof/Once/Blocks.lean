import Refine.Ogive.Proof.Once.Base
/-! # Commit, Open, Take and List -/
noncomputable section
namespace Refine.Ogive.Single
open Classical Common
variable [Shake] {K : Keeper} (φ : Fns)

theorem admits_ok {b : Bytes} {n : ℕ} (h : K.admits b = .ok n) : n < K.pools.length ∧ K.pools[n]!.id = b.take 16 ∧
    K.pools[n]!.next ≤ num b 16 2 := by
  simp only [Keeper.admits, readHead, bind_ok, need_ok, pure_ok] at h
  obtain ⟨-, -, m, h1, -, h2, rfl⟩ := h
  exact ⟨(pool_ok h1).1, (pool_ok h1).2, h2.2.2.1⟩
theorem commit_goes (h : Base K) (b : Bytes) : Goes K (K.commit φ b).1 (K.drawn (.commit b)) [] ∧
    ∀ x ∈ K.drawn (.commit b), ¬ Old (·.next) K x ∧ Old (·.next) (K.commit φ b).1 x := by
  simp only [Keeper.commit, Keeper.drawn]
  cases e : K.admits b with
  | error w => exact ⟨.refl h, by simp [Except.isOk, Except.toBool]⟩
  | ok n =>
    obtain ⟨hn, id, nx⟩ := admits_ok e
    have mem : K.pools[n]! ∈ K.pools := by rw [getElem!_pos K.pools n hn]; exact List.getElem_mem hn
    have one (p) (m : p ∈ K.pools) (k : p.id = K.pools[n]!.id) : p = K.pools[n]! := List.inj_on_of_nodup_map h.ids m mem k
    simp only [readHead, Except.isOk, Except.toBool, if_true]
    have moved {y : Pool} (a : y.id = K.pools[n]!.id) (c : y.next = num b 16 2 + num b 18 1) (d : y.counter = K.pools[n]!.counter)
        (f : y.link = K.pools[n]!.link) (bs : List Block) (hb : ∀ x, (bs.flatMap Block.ids).count x ≤ (K.blocks.flatMap Block.ids).count x +
          (upTo (num b 18 1) fun m => (b.take 16, num b 16 2 + m)).count x) :
        Goes K { K with pools := K.pools.set n y, blocks := bs } (upTo (num b 18 1) fun m => (b.take 16, num b 16 2 + m)) [] ∧
        ∀ x ∈ upTo (num b 18 1) fun m => (b.take 16, num b 16 2 + m), ¬ Old (·.next) K x ∧
          Old (·.next) { K with pools := K.pools.set n y, blocks := bs } x := by
      have g : Goes K { K with pools := K.pools.set n y, blocks := bs } (upTo (num b 18 1) fun m => (b.take 16, num b 16 2 + m)) [] :=
        .set h rfl hn rfl rfl a (by omega) d.ge (fun _ => f) h.lists fun x => by
          have := hb x; simp only [live_count, List.count_nil] at *; omega
      refine ⟨g, fun x m => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
      refine ⟨fun o => absurd (o.2 _ mem id) (by simp only; omega), id ▸ h.named _ mem, fun p m k => ?_⟩
      have : p = y := List.inj_on_of_nodup_map g.base.ids m (List.mem_set hn y) (k.trans (a.trans id).symm)
      have := List.mem_range.1 hj
      subst p; simp only; omega
    have plain := moved (y := { K.pools[n]! with next := num b 16 2 + num b 18 1 }) rfl rfl rfl rfl K.blocks fun x => by omega
    split
    · exact plain
    · split
      · have f := forget_goes plain.1.base (b.take 16)
        exact ⟨plain.1.trans f, fun x m => ⟨(plain.2 x m).1, f.next x (plain.2 x m).2⟩⟩
      · refine moved ?_ ?_ ?_ ?_ _ fun x => ?_
        iterate 4 rfl
        simp [List.flatMap_append, List.count_append, Block.ids]

theorem onBlock_goes {α : Type} (h : Base K) (b : Bytes) (step : Keeper → Block → ℕ → Step (Keeper × α))
    (hs : ∀ y rest n K' r, K.blocks.Perm (y :: rest) → y.pool = b.take 16 → n < K.pools.length →
      step { K with blocks := rest } y n = .ok (K', r) → Goes K K' [] []) : Goes K (K.onBlock b step).1 [] [] := by
  unfold Keeper.onBlock
  split
  · exact .refl h
  split
  · exact .refl h
  rename_i y rest e
  obtain ⟨-, er, -, p, perm⟩ := takeOut_some e
  dsimp only
  split
  · rename_i K' r k
    obtain ⟨n, k1, k2⟩ := bind_ok.1 k
    exact hs y rest n K' r perm p.1 (pool_ok k1).1 k2
  · exact less_goes h (er ▸ List.eraseP_sublist) (.refl _) (.refl _)
theorem open_goes (h : Base K) (b : Bytes) : Goes K (K.open φ b).1 [] [] := by
  refine onBlock_goes h b _ fun y rest n K' r perm _ hn k => ?_
  simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at k
  obtain ⟨-, -, -, -, -, -, -, -, v, -, rfl, -⟩ := k
  have live (x) : ((rest ++ [{ y with opened := some (Fips204.part b 19 (64 * K.pools[n]!.places.length), v, content φ K.s.g K.pools[n]!.pid
      K.pools[n]!.set y.first (readHead b).2.2 (Fips204.part b 19 (64 * K.pools[n]!.places.length))
      (Fips204.part b (19 + 64 * K.pools[n]!.places.length) (2 * (readHead b).2.2 * K.s.g.τ.row.h))) }]).flatMap Block.ids).count x =
      (K.blocks.flatMap Block.ids).count x := by
    rw [count_perm _ perm, List.flatMap_append, List.count_append, Nat.add_comm]; simp [Block.ids]
  split
  · rename_i t
    exact .set h rfl hn rfl rfl rfl le_rfl le_rfl (fun f => absurd f t.1) h.lists fun x => by simp only [live_count, live, List.count_nil]; rfl
  · exact .same h rfl rfl rfl h.lists fun x => by simp only [live_count, live, List.count_nil]; rfl
theorem take_goes (h : Base K) (b : Bytes) : Goes K (K.take φ b).1 [] [] := by
  refine onBlock_goes h b _ fun y rest n K' r perm _ hn k => ?_
  obtain ⟨⟨cms, sums, ct⟩, -, k⟩ := bind_ok.1 k
  simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at k
  obtain ⟨-, e, -, -, w, -, rfl, -⟩ := k
  refine .same h rfl rfl rfl h.lists fun x => ?_
  have := count_perm Block.ids perm x
  have f : (upTo (readHead b).2.2 fun m => (⟨y.pool, K.pools[n]!.set, y.first + m, ct, w[m]!, y.drawn[m]!⟩ : Attempt)).map Attempt.id = y.ids := by
    simp [upTo, Block.ids, e, Attempt.id, Function.comp_def]
  simp only [live_count, List.count_nil, List.map_append, List.count_append, f]; omega

theorem lessNamed_sub (free : List Attempt) (S : ℕ) (named : List (Bytes × ℕ)) : (lessNamed free S named).Sublist free := by
  induction named generalizing free with
  | nil => exact .refl _
  | cons y l ih => exact (ih _).trans List.eraseP_sublist
theorem lessNamed_count (free : List Attempt) (S : ℕ) (named : List (Bytes × ℕ)) (hn : named.Nodup)
    (hf : ∀ y ∈ named, ∃ a ∈ free, Names S y a) (x) :
    ((lessNamed free S named).map Attempt.id).count x + named.count x = (free.map Attempt.id).count x := by
  induction named generalizing free with
  | nil => simp [lessNamed]
  | cons y l ih =>
    obtain ⟨a, ha, na⟩ := hf y (by simp)
    obtain ⟨c, l1, l2, -, hc, e1, e2⟩ := List.exists_of_eraseP (p := fun a => decide (Names S y a)) ha (by simpa using na)
    have ec : c.id = y := by have : Names S y c := by simpa using hc
                             exact Prod.ext this.1 this.2.1
    have := ih (free.eraseP (Names S y ·)) (List.nodup_cons.1 hn).2 fun z hz => by
      obtain ⟨u, hu, nu⟩ := hf z (by simp [hz])
      refine ⟨u, (List.mem_eraseP_of_neg ?_).2 hu, nu⟩
      have : z ≠ y := fun e => (List.nodup_cons.1 hn).1 (e ▸ hz)
      simp only [decide_eq_true_eq]
      exact fun k => this (Prod.ext (nu.1.symm.trans k.1) (nu.2.1.symm.trans k.2.1))
    show ((lessNamed (free.eraseP (Names S y ·)) S l).map Attempt.id).count x + _ = _
    rw [e2] at this ⊢
    rw [e1]
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, ec] at this ⊢
    omega
theorem found_ids {free : List Attempt} {S : ℕ} {named : List (Bytes × ℕ)} {got : List Attempt}
    (h : named.mapM (fun y => must .refused (free.find? (Names S y ·))) = .ok got) :
    got.map Attempt.id = named ∧ ∀ y ∈ named, ∃ a ∈ free, Names S y a := by
  induction named generalizing got with
  | nil => obtain rfl := pure_ok.1 h; simp
  | cons y l ih =>
    simp only [List.mapM_cons, bind_ok, must_ok, pure_ok] at h
    obtain ⟨a, h1, r, h2, rfl⟩ := h
    have na : Names S y a := by simpa using List.find?_some h1
    refine ⟨by rw [List.map_cons, (ih h2).1]; exact congrArg (· :: l) (Prod.ext na.1 na.2.1), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨a, List.mem_of_find?_eq_some h1, na⟩
    · exact (ih h2).2 z hz
theorem listed_goes (h : Base K) {x : Asked} {y} (e : K.listed φ x = .ok y) : Goes K y.1 [] [] := by
  simp only [Keeper.listed, bind_ok, need_ok, pure_ok] at e
  obtain ⟨n, -, -, -, -, nd, got, f, -, -, rfl⟩ := e
  obtain ⟨f1, f2⟩ := found_ids f
  refine .same h rfl rfl rfl (fun l m => ?_) fun z => ?_
  · rcases List.mem_append.1 m with m | m
    · exact h.lists l m
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨Nat.zero_le _, by simp [Stage.new], by simp [Chain.new], fun _ => rfl, by simp⟩
  · have := lessNamed_count K.free x.set x.attempts nd f2 z
    simp only [live_count, List.count_nil, List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil, Listing.ids,
      reduceCtorEq, if_false]
    rw [f1]; omega
theorem unless_goes {α : Type} (h : Base K) (s : Step (Keeper × α)) (hs : ∀ y, s = .ok y → Goes K y.1 [] []) :
    Goes K (K.unlessRefused s).1 [] [] := by
  cases s with
  | ok y => exact hs y rfl
  | error w => exact .refl h
theorem list_goes (h : Base K) (b did gid i S ctx msg) : Goes K (K.list φ b did gid i S ctx msg).1 [] [] := unless_goes h _ fun y e => by
  simp only [bind_ok] at e
  obtain ⟨x, -, -, -, e⟩ := e
  exact listed_goes φ h e
theorem help_goes (h : Base K) (b) : Goes K (K.help φ b).1 [] [] := unless_goes h _ fun y e => by
  simp only [bind_ok] at e
  obtain ⟨x, -, -, -, e⟩ := e
  exact listed_goes φ h e
theorem decline_goes (h : Base K) (b) : Goes K (K.decline b).1 [] [] := unless_goes h _ fun y e => by
  simp only [bind_ok, pure_ok] at e
  obtain ⟨x, -, rfl⟩ := e
  exact less_goes h (.refl _) (lessNamed_sub _ _ _) (.refl _)
end Refine.Ogive.Single
