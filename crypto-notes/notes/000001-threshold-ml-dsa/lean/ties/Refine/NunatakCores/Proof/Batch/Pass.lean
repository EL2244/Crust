import Refine.NunatakCores.Proof.Batch.Pass.Attempt
/-! # Pass -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y : State}

theorem mapM_forall₂ {α β : Type} {f : α → Halts β} {l : List α} {r : List β} (h : l.mapM f = .ok r) :
    List.Forall₂ (fun a c => f a = .ok c) l r := by
  induction l generalizing r with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨c, e, d, e', rfl⟩ := h
    exact .cons e (ih e')
theorem forall₂_pick {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) {a : α} (ha : a ∈ l) : ∃ c, R a c := by
  induction h with
  | nil => cases ha
  | cons e _ ih => rcases List.mem_cons.1 ha with rfl | ha; exacts [⟨_, e⟩, ih ha]
theorem forall₂_join {α β γ : Type} {R : α → β → Prop} {S : γ → α → Prop} {Q : γ → β → Prop} {l : List α} {r : List β} {z : List γ}
    (h : List.Forall₂ R l r) (g : List.Forall₂ S z l) (e : ∀ c a d, S c a → R a d → Q c d) : List.Forall₂ Q z r := by
  induction h generalizing z with
  | nil => cases g; exact .nil
  | cons e1 _ ih => cases g with | cons e2 g => exact .cons (e _ _ _ e2 e1) (ih g)
theorem flatten_get {α : Type} [Inhabited α] {n : ℕ} (L : List (List α)) (h : ∀ a ∈ L, a.length = n) :
    L.flatten.length = L.length * n ∧ ∀ i < L.length * n, L.flatten[i]! = (L[i / n]!)[i % n]! := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have la := h a List.mem_cons_self
    refine ⟨by simp only [List.flatten_cons, List.length_append, List.length_cons, h1, la]; ring, fun i hi => ?_⟩
    have pos : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hi
    simp only [List.flatten_cons, List.getElem!_eq_getElem?_getD] at h2 ⊢
    by_cases c : i < n
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [List.length_cons, Nat.succ_mul] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      rw [List.getElem?_append_right (by omega), la, Nat.add_sub_cancel, h2 j (by omega), Nat.add_div_right _ pos, Nat.add_mod_right]; rfl
/-- The index and number of a new item. -/
def newAt (a : Origin × ℕ) : Option (ℕ × ℕ) := match a.1 with
  | .New x => some (a.2, x.val)
  | .Carried _ _ => none
theorem origins_get {p o A l P} (h : Lays p o A l P) : (origins o).flatten.length = attempts o * (1 + p.stages.val) ∧
    ∀ i < attempts o * (1 + p.stages.val), (origins o).flatten[i]! = ((origins o)[i / (1 + p.stages.val)]!)[i % (1 + p.stages.val)]! := by
  obtain ⟨f1, -, -, f2⟩ := h.from_length
  have e : origins o = l.from.val.map (·.val) := h.from.symm
  have := flatten_get (n := 1 + p.stages.val) (origins o) fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (e ▸ ha : a ∈ l.from.val.map (·.val)); exact f2 v hv
  rwa [show (origins o).length = attempts o by rw [e, List.length_map, f1]] at this

instance : Inhabited Attempt := ⟨⟨False, [], [], [], [], (0, 0), [], []⟩⟩

theorem made_spec (W : Words64) (h : Prepares sh b y) (d : Array U8 64#usize) {made : List (ℕ × Item)} {ready : List Attempt}
    (e1 : (news y.order).mapM (fun i => (i.1, ·) <$> item sh.group.profile y (i.1 / (1 + sh.group.profile.stages.val))
      (i.1 % (1 + sh.group.profile.stages.val)) i.2) = .ok made)
    (e2 : y.rank.elim (pure []) (fun j => (List.range (attempts y.order)).mapM (attempt sh.group.profile y j)) = .ok ready) :
    batch.Batch.made b sh.group.profile d ⦃ z => IsMade (deg sh.group.profile) z (bytes d.val, made, ready) ⦄ := by
  have lays := h.layout.2
  have bl := lays.row.block_eq
  obtain ⟨f1, f0, f64, f2⟩ := lays.from_length
  obtain ⟨g1, g2⟩ := origins_get lays
  have m1 := mapM_forall₂ e1
  have lb : b.layout.from.len.val = attempts y.order := by rw [h.layout.1]; exact f1
  unfold batch.Batch.made
  step as ⟨parts, hp⟩
  have : b.layout.from.len.val * parts.val ≤ 64 * 7 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, hn⟩
  rw [lb, hp] at hn
  rw [← hp] at g1 g2 e1 m1
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec (Usize × items.Item) =>
    List.Forall₂ (fun a c => a.1.val = c.1 ∧ IsItem (deg sh.group.profile) a.2 c.2) z.val made) ?_ fun its hits => ?_
  · unfold batch.Batch.made_loop0
    refine index_loop _ (fun i (z : alloc.vec.Vec (Usize × items.Item)) => z.val.length ≤ i ∧ List.Forall₂ (fun a c => a.1.val = c.1 ∧
      ∀ v, item sh.group.profile y (c.1 / parts.val) (c.1 % parts.val) c.2 = .ok v → IsItem (deg sh.group.profile) a.2 v) z.val
      (((origins y.order).flatten.zipIdx.take i).filterMap newAt)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' z hi en ⟨lz, hz⟩
      rw [hn, ← hp] at hi
      have hk : i.val / parts.val < attempts y.order := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hi
      have ht : i.val % parts.val < parts.val := Nat.mod_lt _ (by omega)
      have tk : (origins y.order).flatten.zipIdx.take (i.val + 1) = (origins y.order).flatten.zipIdx.take i.val ++ [((origins y.order).flatten[i.val]!, i.val)] := by
        rw [List.take_succ_eq_append_getElem (by simpa [g1] using hi), List.getElem_zipIdx, getElem!_pos _ i.val (by omega), Nat.zero_add]
      unfold batch.Batch.made_loop0.body
      simp only [en, bind_tc_ok]
      step as ⟨k, ek⟩
      refine spec_bind (read_vec _ _ (by rw [ek, h.layout.1, f1]; exact hk)) fun a ha => ?_
      step as ⟨t, et⟩
      have ea : a.val = (origins y.order)[k.val]! := by
        rw [← lays.from, ha, h.layout.1, lists, getElem!_pos _ k.val (by omega), getElem!_pos (List.map _ _) k.val (by simp; omega), List.getElem_map]
      have la : a.val.length = parts.val := by
        rw [hp, ha, h.layout.1, getElem!_pos _ k.val (by omega)]; exact f2 _ (List.getElem_mem _)
      refine spec_bind (read_vec _ _ (by omega)) fun o ho => ?_
      rw [ea] at ho
      rw [tk, g2 _ hi, ← ek, ← et, ← ho, List.filterMap_append]
      cases o with
      | Carried _ _ => exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [List.filterMap_cons_none rfl, List.filterMap_nil, List.append_nil]; exact hz⟩
      | New x =>
        dsimp only
        step as ⟨k', ek'⟩
        step as ⟨t', et'⟩
        obtain rfl : k' = k := UScalar.eq_of_val_eq (ek'.trans ek.symm)
        obtain rfl : t' = t := UScalar.eq_of_val_eq (et'.trans et.symm)
        have mem : (i.val, x.val) ∈ news y.order := List.mem_filterMap.2 ⟨(.New x, i.val), List.mem_zipIdx_iff_getElem?.2 (by
          rw [ho, ek, et, ← g2 _ hi, getElem!_pos _ i.val (by omega)]; simp), rfl⟩
        obtain ⟨c, ec⟩ := forall₂_pick m1 mem
        obtain ⟨v, ev, -⟩ := map_ok.1 ec
        rw [← ek, ← et] at ev
        refine spec_bind (item_spec W h k' t' x (by omega) (by omega) ho.symm ev) fun w hw => ?_
        step as ⟨z', hz'⟩
        refine ⟨_, rfl, by simp [hz']; omega, ?_⟩
        rw [hz']
        refine List.rel_append hz (.cons ⟨rfl, fun v' ev' => ?_⟩ .nil)
        rw [← ek, ← et, ev] at ev'
        exact Except.ok.inj ev' ▸ hw
    · rintro it it' z en ⟨-, hz⟩
      unfold batch.Batch.made_loop0.body
      simp only [en, bind_tc_ok]
      rw [List.take_of_length_le (by simp [g1, hn, hp])] at hz
      refine (spec_ok _).2 ⟨_, rfl, forall₂_join m1 hz fun c a d ⟨s1, s2⟩ r => ?_⟩
      obtain ⟨v, ev, rfl⟩ := map_ok.1 r
      exact ⟨s1, s2 v ev⟩
  have rk := h.rank.1
  cases er : b.rank with
  | none =>
    rw [← rk, er] at e2
    cases e2
    exact (spec_ok _).2 ⟨rfl, hits, .nil⟩
  | some j =>
    rw [er] at rk
    rw [← rk] at e2
    obtain ⟨lr, ea⟩ := mapM_range e2
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec items.Attempt => List.Forall₂ (IsAttempt (deg sh.group.profile)) z.val ready) ?_
      fun z hz => (spec_ok _).2 ⟨rfl, hits, hz⟩
    unfold batch.Batch.made_loop1
    refine index_loop _ (fun i (z : alloc.vec.Vec items.Attempt) => List.Forall₂ (IsAttempt (deg sh.group.profile)) z.val (ready.take i))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' z hk en hz
      rw [lb] at hk
      unfold batch.Batch.made_loop1.body
      simp only [en, bind_tc_ok]
      rw [← er]
      refine spec_bind (attempt_spec W h k j hk rk.symm (ea k.val hk)) fun a ha => ?_
      have lz := hz.length_eq
      simp only [List.length_take] at lz
      step as ⟨z', hz'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hz', List.take_succ_eq_append_getElem (by omega)]
      exact List.rel_append hz (.cons (by rwa [getElem!_pos ready k.val (by omega)] at ha) .nil)
    · intro it it' z en hz
      unfold batch.Batch.made_loop1.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hz⟩

end Refine.NunatakCores.Prep
