import Refine.SeedEngine.Proof.After.SafeSend
/-! # A run after the message: the invariant holds in all states that are reached -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m : Mem} {x y : Online} {aes : Cipher} {k : keys.Keys}

theorem le_foldr {l : List ℕ} {a b : ℕ} (h : b ∈ l ∨ b ≤ a) : b ≤ l.foldr max a := by
  induction l with
  | nil => simpa using h
  | cons c l ih =>
    rw [List.foldr_cons]
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left ..
      · exact (ih (.inl h)).trans (le_max_right ..)
    · exact (ih (.inr h)).trans (le_max_right ..)
theorem foldl_masks (names : List Bytes) (a b : ℕ) (l : List ℕ) (m : Mem) {w G i} (k' : IsMask P w) (e : (node P w).op = .Drawn G i)
    (h : Shape (node P w).ring (m.points w) ∨ ∃ j ∈ l, Among P .RunMask j a b G.val) :
    Shape (node P w).ring ((l.foldl (fun m i => drawnOn aes P k names[i]! (Among P .RunMask i a b) m) m).points w) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons j l ih =>
    refine ih _ (h.elim (fun t => .inl ((grows_drawn ..).masks w k' t)) fun ⟨u, hu, t⟩ => ?_)
    rcases List.mem_cons.1 hu with rfl | hu
    · exact .inl (drawn_at _ _ _ e t)
    · exact .inr ⟨u, hu, t⟩
/-- What the new plan P finds in x, where regions from number a on are new. -/
structure Before (x : Online) (P : Plan) (a : ℕ) : Prop where
  wires : ∀ w, Stays P w → (node P w).op = .Given ∧ (node P w).ready.val < x.done ∨ (node P w).op = .Shown ∧ (node P w).ready.val ≤ x.done →
    w < x.plan.nodes.val.length ∧ (x.mem.points w).There
  masks : ∀ w G i, IsMask P w → (node P w).op = .Drawn G i → G.val < a → Lives P w x.done →
    (∀ t ∈ P.steps.val, t.mask.map (·.val) = some w → x.done < t.round.val) → w < x.plan.nodes.val.length ∧ Shape (node P w).ring (x.mem.points w)
  publics : ∀ p < P.steps.val.length, (step P p).round.val ≤ x.done → Stored (step P p) → ∀ u ∈ (step P p).public,
    u.val < x.plan.publics.val.length ∧ (x.mem.publics u.val).There
  bits : (∀ w < x.plan.nodes.val.length, (node P w).ring = .Bit → (x.mem.points w).There → IsK (x.mem.points w)) ∧
    ∀ p < x.plan.publics.val.length, (shown P p).ring = .Bit → (x.mem.publics p).There → IsK (x.mem.publics p)
  waits : (∀ l ∈ x.waiting, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) ∧ ∀ w < x.plan.nodes.val.length, Stays P w →
    Local (node P w).op → (x.mem.points w).There ∨ w ∈ x.waiting[max (node P w).ready.val x.done]!
  due : Due P x.pending x.done (Open P x.done x.done)
  names : ∀ r < a, (region P r).«name».1.val < x.names.length
  coins : 1 ≤ x.done → x.coins.isSome
theorem masks_keeps (x : Online) (a : ℕ) : ∃ m, (x.masks aes k a).2 = { x with mem := m } := by
  unfold Online.masks
  dsimp only
  split <;> exact ⟨_, rfl⟩
theorem room_at (R : Running P) {a} (B : Before x P a) (ok : ((x.room P).masks aes k a).1 = .ok ()) :
    At ((x.room P).masks aes k a).2 x.done x.done := by
  unfold Online.masks at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · cases ok
  rename_i n
  rw [if_neg n]
  have na : ∀ r < P.regions.val.length, (region P r).«name».1.val < x.names.length := fun r hr => by
    by_contra c
    exact n ⟨r, Nat.le_of_not_lt fun t => c (B.names r t), hr, Nat.le_of_not_lt c⟩
  have pt {w} (h : w < x.plan.nodes.val.length) : (x.room P).mem.points w = x.mem.points w := if_pos h
  have b : Bits P (x.room P).mem := by
    refine ⟨fun w r t => ?_, fun w r t => ?_⟩ <;> simp only [Online.room] at t ⊢ <;> split at t <;>
      first | exact absurd rfl t | rw [if_pos ‹_›]
    exacts [B.bits.1 w ‹_› r t, B.bits.2 w ‹_› r t]
  have g := grows_foldl (P := P) (fun m i => drawnOn aes P k x.names[i]! (Among P .RunMask i a P.regions.val.length) m)
    (List.range x.names.length) (fun m _ _ => grows_drawn ..) (x.room P).mem
  refine ⟨⟨fun w s d => g.points w ?_, fun w s l f => ?_, fun p hp r s u hu => g.publics _ ?_, g.bits b, g.stars⟩,
    ⟨fun l hl w hw => ?_, fun w s lo => ?_⟩, B.due, na, B.coins⟩
  · exact pt (B.wires w s d).1 ▸ (B.wires w s d).2
  · obtain ⟨hw, G, i, e, st⟩ := id s
    refine foldl_masks _ _ _ _ _ s e ?_
    have hG : G.val < P.regions.val.length := by
      have := (R.plain.1.nodes w hw).2.2.2.2
      simp only [show (node P w).op = _ from e] at this
      exact this.1
    by_cases c : G.val < a
    · exact .inl (pt (B.masks w G i s e c l f).1 ▸ (B.masks w G i s e c l f).2)
    · exact .inr ⟨_, List.mem_range.2 (na _ hG), Nat.le_of_not_lt c, hG, st, rfl⟩
  · obtain ⟨h1, h2⟩ := B.publics p hp r s u hu
    simpa only [Online.room, if_pos h1] using h2
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_append.1 hw with hw | hw
    · by_cases c : r < x.waiting.length
      · exact B.waits.1 _ (List.getElem_mem c) w (by rwa [List.getD_eq_getElem _ _ c] at hw)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt c)] at hw; cases hw
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
      have := List.mem_range'_1.1 h1
      exact ⟨by show w < P.nodes.val.length; omega, (of_decide_eq_true h2).1⟩
  · have into {j} (h1 : j < x.waiting.length ∨ j + 1 ∈ (List.range' x.plan.nodes.val.length (P.nodes.val.length - x.plan.nodes.val.length)).map
        fun w => max (node P w).ready.val x.done + 1) : (x.room P).waiting[j]! = x.waiting.getD j [] ++
        (List.range' x.plan.nodes.val.length (P.nodes.val.length - x.plan.nodes.val.length)).filter fun w =>
          Local (node P w).op ∧ max (node P w).ready.val x.done = j := by
      simp only [Online.room]
      rw [bang (by
        rw [List.length_map, List.length_range]
        exact le_foldr (h1.symm.imp_right fun c => le_max_of_le_left c)), List.getElem_map, List.getElem_range]
    by_cases c : w < x.plan.nodes.val.length
    · refine (B.waits.2 w c s lo).imp (fun t => g.points w (pt c ▸ t)) fun t => ⟨le_max_right .., ?_⟩
      have l := (bang_sub t).1
      show w ∈ (x.room P).waiting[max (node P w).ready.val x.done]!
      rw [into (.inl l), List.getD_eq_getElem _ _ l, ← bang l]
      exact List.mem_append_left _ t
    · have mem : w ∈ List.range' x.plan.nodes.val.length (P.nodes.val.length - x.plan.nodes.val.length) :=
        List.mem_range'_1.2 (by have : w < P.nodes.val.length := s.1
                                omega)
      refine .inr ⟨le_max_right .., ?_⟩
      show w ∈ (x.room P).waiting[max (node P w).ready.val x.done]!
      rw [into (.inr (List.mem_map_of_mem mem))]
      exact List.mem_append_right _ (List.mem_filter.2 ⟨mem, decide_eq_true ⟨lo, rfl⟩⟩)

/-! ## A plan that extends the present one -/
theorem pre {α : Type} [Inhabited α] {l l' : List α} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'[i]! = l[i]! := by
  rw [bang hi, bang (hi.trans_le h.length_le), h.getElem hi]
theorem post {α : Type} [Inhabited α] {l : List α} {n i : ℕ} (h : n ≤ i) (hi : i < l.length) : l[i]! ∈ l.drop n := by
  rw [bang hi]
  exact List.mem_drop_iff_getElem.2 ⟨i - n, by omega, by congr 1; omega⟩
section
variable {Q : Plan} {d : ℕ} (E : Extends P Q d)
include E
theorem node_old {w} (h : w < Q.nodes.val.length) : node P w = node Q w := pre E.earlier.1 h
theorem step_old {p} (h : p < Q.steps.val.length) : step P p = step Q p := pre E.earlier.2.1 h
theorem shown_old {p} (h : p < Q.publics.val.length) : shown P p = shown Q p := pre E.earlier.2.2.1 h
theorem region_old {p} (h : p < Q.regions.val.length) : region P p = region Q p := pre E.earlier.2.2.2.1 h
theorem step_new {p} (h : p < P.steps.val.length) (r : (step P p).round.val ≤ d) : p < Q.steps.val.length := by
  by_contra c
  have := E.steps _ (post (Nat.le_of_not_lt c) h)
  exact absurd r (Nat.not_le.2 this)
theorem check_old {c} (h : c < Q.checks.val.length) : c < P.checks.val.length ∧ (checkOf P c).folds = (checkOf Q c).folds ∧
    (checkOf P c).verdict = (checkOf Q c).verdict ∧ (checkOf P c).wires = (checkOf Q c).wires := by
  have le : c < P.checks.val.length := h.trans_le (by simpa [bareChecks] using E.earlier.2.2.2.2.2.length_le)
  have := E.earlier.2.2.2.2.2.getElem (i := c) (by simpa [bareChecks] using h)
  simp only [bareChecks, List.getElem_map, runs.Checked.mk.injEq] at this
  rw [checkOf, checkOf, bang h, bang le]
  exact ⟨le, this.2.1.symm, this.2.2.1.symm, this.2.2.2.2.1.symm⟩
theorem lives_old {w r} (h : Lives P w r) : Lives Q w r := fun c hc a b => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨h1, -, h3, h4⟩ := check_old E hi
  rw [← bang hi] at a b ⊢
  exact h3 ▸ h _ (check_mem h1) (h4 ▸ a) (h4 ▸ b)
theorem stays_old {w} (h : Stays P w) (hw : w < Q.nodes.val.length) : Stays Q w :=
  ⟨hw, node_old E hw ▸ h.2.1, fun r => lives_old E (h.2.2 r)⟩
end
theorem pieces_pos {n : Node} (h : 0 < n.count.val) : 0 < pieces n := by unfold pieces; split <;> omega
theorem before_of (C : Core x) (A : At x x.done x.done) (R : Running P) (F : FlowRun P) (E : Extends P x.plan x.done) :
    Before x P x.plan.regions.val.length := by
  obtain ⟨R', F', -⟩ := C
  have ring {z} (h : IsRing x.plan z) : foldsAt P z.1 z.2 = foldsAt x.plan z.1 z.2 := by rw [foldsAt, (check_old E h.1).2.1]; rfl
  refine ⟨fun w s d => ?_, fun w G i s e c l f => ?_, fun p hp r s u hu => ?_, ⟨fun w hw r => A.mems.bits.points w (node_old E hw ▸ r),
    fun p hp r => A.mems.bits.publics p (shown_old E hp ▸ r)⟩, ⟨fun l hl w hw => ?_, fun w hw s lo => ?_⟩, ⟨A.due.sorted, fun z => ?_,
    fun a ha => ?_⟩, fun r hr => region_old E hr ▸ A.names r hr, A.coins⟩
  · have hw : w < x.plan.nodes.val.length := by
      rcases d with d | d
      · by_contra c
        exact absurd d.2 (Nat.not_lt.2 (E.nodes _ (post (Nat.le_of_not_lt c) s.1) d.1))
      · obtain ⟨t, ht, ho⟩ := F.shown w s.1 d.1
        obtain ⟨p, hp, rfl⟩ := exists_step ht
        obtain ⟨o, ho', rfl⟩ := Option.map_eq_some_iff.1 ho
        have old := step_new E hp ((out_facts (R.plain.1.steps p hp) ho').2.2.2 ▸ d.2)
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hout, -⟩ := R'.plain.1.steps p old
        exact (hout o (step_old E old ▸ ho')).1
    exact ⟨hw, A.mems.wires w (stays_old E s hw) (node_old E hw ▸ d)⟩
  · have hw : w < x.plan.nodes.val.length := by
      by_contra n
      obtain ⟨u, hu, G', j, eu, eg, full⟩ := F'.filled _ c
      obtain rfl : G' = G := UScalar.eq_of_val_eq eg
      have := R.draw.1.order u w G' j i (by omega) s.1 (node_old E hu ▸ eu) e
      obtain ⟨-, pos, -, -, fit⟩ := R.plain.1.nodes w s.1
      simp only [e] at fit
      have := pieces_pos pos
      rw [node_old E hu] at *
      rw [region_old E c] at fit
      omega
    refine ⟨hw, node_old E hw ▸ A.mems.masks w ⟨hw, G, i, node_old E hw ▸ e, ?_⟩ (lives_old E l) fun t ht => f t (E.earlier.2.1.subset ht)⟩
    obtain ⟨-, G', _, e', st⟩ := s
    rw [e] at e'; cases e'
    exact region_old E c ▸ st
  · have old := step_new E hp r
    rw [step_old E old] at r s hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hpub, -⟩ := R'.plain.1.steps p old
    exact ⟨(hpub u hu).1.1, A.mems.publics p old r s u hu⟩
  · obtain ⟨a, b⟩ := A.waits.1 l hl w hw
    exact ⟨a.trans_le E.earlier.1.length_le, node_old E a ▸ b⟩
  · rw [node_old E hw] at lo ⊢
    exact (A.waits.2 w (stays_old E s hw) lo).imp_right (·.2)
  · rw [A.due.keys]
    refine ⟨fun ⟨h, o⟩ => ⟨⟨(check_old E h.1).1, (check_old E h.1).2.1 ▸ h.2⟩, ring h ▸ o.1, (check_old E h.1).2.2.1 ▸ o.2⟩, fun ⟨h, o⟩ => ?_⟩
    have old : z.1 < x.plan.checks.val.length := by
      by_contra c
      exact absurd o.1 (Nat.not_lt.2 (E.checks _ (post (Nat.le_of_not_lt c) h.1) _ (folds_mem h)))
    have h' : IsRing x.plan z := ⟨old, (check_old E old).2.1 ▸ h.2⟩
    exact ⟨h', ring h' ▸ o.1, (check_old E old).2.2.1 ▸ o.2⟩
  · have : a.folds P = a.folds x.plan := ring (A.due.has ha).1
    rw [this]; exact A.due.level a ha

theorem grow_good (G : Good x) (R : Running P) (F : FlowRun P) : Good (x.grow aes k P).2 := by
  unfold Online.grow
  split
  swap
  · exact good_stop G.1
  rename_i c
  obtain ⟨s, -, E⟩ := c
  have A := G.2
  rw [s] at A
  have at' := room_at (aes := aes) (k := k) R (before_of G.1 A R F E)
  obtain ⟨m, e⟩ := masks_keeps (aes := aes) (k := k) (x.room P) x.plan.regions.val.length
  have C : Core ((x.room P).masks aes k x.plan.regions.val.length).2 := by
    rw [e]
    exact ⟨R, F, by have := G.1.2.2.1; rwa [Party.Prepares, preparers, ← E.runs.2.2.2.1] at this, G.1.2.2.2.trans E.runs.2.2.2.2⟩
  refine good_ends C fun u ok => ?_
  replace at' := at' ok
  rw [e] at at' C ⊢
  exact good_ready C s at'
theorem start_good {id names} (R : Running P) (F : FlowRun P) (e : Online.start aes k id names P = .ok x) : Good x := by
  unfold Online.start at e
  split at e
  swap
  · cases e
  rename_i c
  dsimp only at e
  generalize hz : (Online.mk _ names [] : Online) = z at e
  have no {p : Prop} (t : Vec.none.There) : p := absurd rfl t
  have B : Before z P 0 := by
    subst hz
    refine ⟨fun w s d => ?_, nofun, fun p hp r => ?_, ⟨nofun, fun _ _ _ => no⟩, ⟨nofun, nofun⟩, ⟨.nil, by simp [Open], nofun⟩, nofun, nofun⟩
    · obtain ⟨t, ht, ho⟩ := F.shown w s.1 (d.resolve_left nofun).1
      obtain ⟨p, hp, rfl⟩ := exists_step ht
      obtain ⟨o, ho', rfl⟩ := Option.map_eq_some_iff.1 ho
      have := (out_facts (R.plain.1.steps p hp) ho').2.2.2 ▸ (d.resolve_left nofun).2
      have := (R.plain.1.steps p hp).2.2.2.1
      dsimp only at *
      omega
    · have := (R.plain.1.steps p hp).2.2.2.1
      dsimp only at *
      omega
  have at' := room_at (aes := aes) (k := k) R B
  obtain ⟨m, em⟩ := masks_keeps (aes := aes) (k := k) (z.room P) 0
  generalize Online.masks aes k _ 0 = a at *
  obtain ⟨_ | u, y⟩ := a <;> cases e
  subst hz
  dsimp only at em
  subst em
  exact ⟨⟨R, F, c.2.2.2.1, Nat.zero_le _⟩, at' rfl⟩
theorem settle_good (G : Good x) : Good x.settle.2 := by
  unfold Online.settle
  split
  swap
  · exact good_stop G.1
  rename_i s
  have A := G.2
  rw [s] at A
  exact good_ready (x := { x with toParty := x.form }) G.1 s (form_at G.1 A)
theorem good_grows (G : Good x) {r} (u : x.Until r) (g : Grows x.plan x.mem m) : Good { x with mem := m } := by
  have A := G.2
  rcases u.1 with s | s <;> rw [s] at A
  · exact good_ready (x := { x with mem := m }) G.1 s (A.grows g)
  · exact A.elim
theorem gift_good (G : Good x) (g : x.Gift y) : Good y := by
  cases g with
  | give w ring c d v h i t =>
    exact good_grows G h.2.2 (grows_points (by rintro ⟨_, _, e⟩; rw [h.2.1] at e; cases e) t fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t)
  | «show» p c d v h i t => exact good_grows G h.2.2 (grows_publics t fun _ => isK_of_isVec i t)
  | picks p l h => exact good_grows G h.2.2.2 (grows_publics nofun fun r => nomatch h.2.1.2.symm.trans r)
theorem reached_good (h : Online.Reached aes x) : Good x := by
  induction h with
  | start k id names P x _ R F e => exact start_good R F e
  | grow x k P _ _ R F ih => exact grow_good ih R F
  | take x k reply a _ _ e ih => exact (take_fine ih _).2 a e
  | send x k a _ _ e ih => exact (send_fine ih).2 a e
  | settle x _ ih => exact settle_good ih
  | stop x _ ih => exact good_stop ih.1
  | gift x x' _ g ih => exact gift_good ih g

end Refine.SeedEngine.Batch.Proof.SafeRun
