import Refine.Serac.Proof.Joined.AttemptsPlan
import Refine.Serac.Proof.Book.Join
/-! # The items that a request names meet the premises of Join -/
noncomputable section
namespace Refine.Serac.Proof.Joined.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.NunatakCores (Ident lists keeps placesIn groupsIn block deg)
open Refine.Serac.Attempts Refine.Serac.Proof.Att
variable {p : profile.Profile} {S j : ℕ}

theorem mapM_rel {α β : Type} {f : α → Option β} {l : List α} {out} (h : l.mapM f = some out) : List.Forall₂ (fun a b => f a = some b) l out := by
  induction l generalizing out with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, e, t, e', rfl⟩ := h
    exact .cons e (ih e')
theorem held_items {P : pool.Pool} {names} {at' : List Usize} (F : FitMemory p j (memory id P))
    (e : (memory id P).admits names S j = some (nats at')) : (∀ i ∈ at', i.val < P.items.val.length) ∧ at'.length = (owed names S j).length ∧
    List.Forall₂ (fun x y => partOf y = x.2 ∧ FitItem p j y) (owed names S j) (at'.filterMap fun i => P.items.val[i.val]?.map (·.item)) := by
  have r := mapM_rel e
  generalize owed names S j = l at r
  clear e
  induction at' generalizing l with
  | nil => cases r; simp
  | cons i t ih =>
    obtain ⟨x, l, a, r', rfl⟩ := List.forall₂_cons_right_iff.1 r
    obtain ⟨b1, b2, b3⟩ := ih l r'
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at a
    obtain ⟨-, h, hh, d, -⟩ := a
    have fit := F.items h (List.mem_of_getElem? hh)
    obtain ⟨z, hz, rfl⟩ : ∃ z, P.items.val[i.val]? = some z ∧ keptOf z = h := by simpa [memory] using hh
    refine ⟨List.forall_mem_cons.2 ⟨(List.getElem?_eq_some_iff.1 hz).1, b1⟩, by simp [b2], ?_⟩
    rw [List.filterMap_cons, hz]
    exact .cons ⟨d, fit⟩ b3
theorem kinds {l : List (Ident × ℕ)} {items} (h : List.Forall₂ (fun x y => partOf y = x.2 ∧ FitItem p j y) l items) :
    (blocksIn items).length = l.countP (·.2 ≠ 0) ∧ (sharesIn items).length = l.countP (·.2 = 0) ∧ (∀ b ∈ blocksIn items, FitBlock p b) ∧
      ∀ a ∈ sharesIn items, a.length = 1280 ∧ ∀ x ∈ a, x < 2 ^ 17 := by
  induction h with
  | nil => simp [blocksIn, sharesIn]
  | @cons x y _ _ a _ ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨a, f⟩ := a
    cases y with
    | Block b =>
      have : x.2 ≠ 0 := by rw [← a, partOf]; omega
      exact ⟨by simpa [blocksIn, this] using i1, by simpa [sharesIn, this] using i2, List.forall_mem_cons.2 ⟨f, i3⟩, i4⟩
    | Nonce y _ =>
      have : x.2 = 0 := a.symm
      refine ⟨by simpa [blocksIn, this] using i1, by simpa [sharesIn, this] using i2, i3, List.forall_mem_cons.2 ⟨⟨?_, fun v hv => ?_⟩, i4⟩⟩
      · rw [nats_length, f.1.share.1, if_pos f.2.1]
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv; exact f.1.share.2 u hu
theorem owed_tail (t : List (Option Ident)) (k : ℕ) :
    let m := (t.zipIdx (k + 1)).filterMap fun x => if x.2 = 0 ∧ ¬ S.testBit j then none else x.1.map (·, x.2)
    m.countP (·.2 ≠ 0) = (t.map (·.isSome)).count true ∧ m.countP (·.2 = 0) = 0 := by
  induction t generalizing k with
  | nil => simp
  | cons x t ih =>
    have := ih (k + 1)
    cases x <;> simpa [List.zipIdx_cons, List.filterMap_cons] using this
theorem owed_counts (names : List (alloc.vec.Vec (Option order.Name))) (h : ∀ a ∈ partsOf names, a[0]! ≠ none) :
    (owed (partsOf names) S j).countP (·.2 ≠ 0) = (carries (lists names)).count true ∧
      (owed (partsOf names) S j).countP (·.2 = 0) = if S.testBit j then names.length else 0 := by
  induction names with
  | nil => simp [owed, partsOf, carries, lists]
  | cons a names ih =>
    obtain ⟨i1, i2⟩ := ih fun b m => h b (List.mem_cons_of_mem _ m)
    have h0 := h _ List.mem_cons_self
    obtain ⟨x, t, e⟩ : ∃ x t, a.val = some x :: t := by
      rcases c : a.val with _ | ⟨_ | x, t⟩
      · simp [c] at h0; exact (h0 rfl).elim
      · simp [c] at h0
      · exact ⟨x, t, rfl⟩
    obtain ⟨t1, t2⟩ := owed_tail (S := S) (j := j) (t.map (·.map nameId)) 0
    simp only [owed, partsOf, carries, lists, List.map_cons, List.flatMap_cons, List.countP_append, List.count_append, e, List.tail_cons,
      List.zipIdx_cons, List.filterMap_cons, List.length_cons] at i1 i2 t1 t2 ⊢
    rw [i1, i2]
    have e3 : (t.map (·.map nameId)).map (·.isSome) = t.map (·.isSome) := by simp
    rw [e3] at t1
    generalize List.filterMap _ (List.zipIdx _ (0 + 1)) = m at t1 t2 ⊢
    cases S.testBit j <;> simp [-List.countP_eq_zero] at t1 t2 ⊢ <;> omega
theorem whole_of (hp : Row p) {x : attempts.Block} (h : FitBlock p x) : ∃ y, IsBlock (deg p.cores) x y ∧ Attempts.Whole p y := by
  have bl := block_facts hp
  refine ⟨⟨x.signers.val, x.stage.val, x.points.val.map res, x.bits.val.map fun v => Batch.lanesOf (deg p.cores) (deg p.cores) (block p.cores) v.val⟩,
    ⟨rfl, rfl, ⟨h.points.2, rfl⟩, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v m => ?_)⟩, by simpa using h.points.1,
    by simpa [(keeps_facts hp).1] using h.bits.1, by simp [Batch.lanesOf]⟩
  have e : (Batch.lanesOf (deg p.cores) (deg p.cores) (block p.cores) v.val).length = block p.cores := by simp [Batch.lanesOf]
  rw [e]
  exact ⟨by rw [h.bits.2 v m]; congr 1; omega, fun _ _ i a b => by omega, rfl⟩
theorem wholes (hp : Row p) {l : List attempts.Block} (h : ∀ x ∈ l, FitBlock p x) :
    ∃ blocks, List.Forall₂ (IsBlock (deg p.cores)) l blocks ∧ ∀ y ∈ blocks, Attempts.Whole p y := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons x l ih =>
    obtain ⟨b, b1, b2⟩ := ih fun y m => h y (List.mem_cons_of_mem _ m)
    obtain ⟨y, y1, y2⟩ := whole_of hp (h x List.mem_cons_self)
    exact ⟨y :: b, .cons y1 b1, List.forall_mem_cons.2 ⟨y2, b2⟩⟩
theorem body_short {P : party.Party} {b s q o places} (e : admitted P b = .ok (s, q, o, places)) : q.body.val.length < 2 ^ 32 := by
  unfold admitted at e
  iterate 2 obtain ⟨_, -, e⟩ := Model.bind_ok e
  obtain ⟨r, c, e⟩ := Model.bind_ok e
  iterate 6 obtain ⟨_, -, e⟩ := Model.bind_ok e
  cases e
  unfold NunatakCores.requestOf at c
  split at c
  · rename_i x; cases c; exact x.choose_spec.1.1
  · cases c

end Refine.Serac.Proof.Joined.Att
