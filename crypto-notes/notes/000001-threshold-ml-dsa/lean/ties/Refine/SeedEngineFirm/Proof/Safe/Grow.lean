import Refine.SeedEngineFirm.Proof.Safe.Send
/-! # Firm parties: the invariant holds when a run starts or grows -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m : Mem} {x : Member} {aes : Cipher} {k : keys.Keys}

/-! ## Room for a new plan -/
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
theorem foldl_masks (names : List Bytes) (a b : ℕ) (l : List ℕ) (m : Mem) {w G i} (e : (node P w).op = .Drawn G i)
    (h : (m.points w).There ∨ ∃ j ∈ l, Among P .RunMask j a b G.val) :
    ((l.foldl (fun m i => drawnOn aes P k names[i]! (Among P .RunMask i a b) m) m).points w).There := by
  induction l generalizing m with
  | nil => simpa using h
  | cons j l ih =>
    refine ih _ (h.elim (fun t => .inl ((grows_drawn (σ := 0) ..).points w t)) fun ⟨u, hu, t⟩ => ?_)
    rcases List.mem_cons.1 hu with rfl | hu
    · exact .inl (drawn_at _ _ _ (.inl e) t)
    · exact .inr ⟨u, hu, t⟩
/-- What the new plan P finds in y, where regions from number a on are new. -/
structure Before (y : Online) (P : Plan) (a : ℕ) : Prop where
  points : ∀ w < P.nodes.val.length, Left P y.done w → Due P y.done y.done w → (∀ G i, (node P w).op = .Drawn G i → G.val < a) →
    w < y.plan.nodes.val.length ∧ (y.mem.points w).There
  publics : ∀ p < P.steps.val.length, (step P p).round.val ≤ y.done → ∀ u ∈ (step P p).public,
    u.val < y.plan.publics.val.length ∧ (y.mem.publics u.val).There
  shaped : (∀ w < y.plan.nodes.val.length, ((y.mem.points w).There → Shape (node P w).ring (y.mem.points w)) ∧
    ((node P w).ring = .Bit → (y.mem.values w).There → IsK (y.mem.values w))) ∧
    ∀ p < y.plan.publics.val.length, (shown P p).ring = .Bit → (y.mem.publics p).There → IsK (y.mem.publics p)
  waits : (∀ l ∈ y.waiting, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) ∧ ∀ w < y.plan.nodes.val.length,
    Local (node P w).op → Left P y.done w → Formed P y.me y.mem w ∨ w ∈ y.waiting[max (node P w).ready.val y.done]!
  names : ∀ r < a, (region P r).«name».1.val < y.names.length
theorem masks_keeps (y : Online) (a : ℕ) : ∃ m, (y.masks aes k a).2 = { y with mem := m } := by
  unfold Online.masks
  dsimp only
  split <;> exact ⟨_, rfl⟩
theorem room_at {y : Online} (h : FirmOk P) (r : P.run = true) {a} (B : Before y P a) (ok : ((y.room P).masks aes k a).1 = .ok ()) :
    let z := ((y.room P).masks aes k a).2
    Mems P y.me z.mem y.done y.done y.done ∧ Waits P y.me z.mem z.waiting y.done y.done ∧
      ∀ r < P.regions.val.length, (region P r).«name».1.val < y.names.length := by
  unfold Online.masks at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · cases ok
  rename_i n
  rw [if_neg n]
  have na : ∀ r < P.regions.val.length, (region P r).«name».1.val < y.names.length := fun r hr => by
    by_contra c
    exact n ⟨r, Nat.le_of_not_lt fun t => c (B.names r t), hr, Nat.le_of_not_lt c⟩
  have pt {w} (h : w < y.plan.nodes.val.length) : (y.room P).mem.points w = y.mem.points w := if_pos h
  have b : Shaped P (y.room P).mem := by
    refine ⟨fun w t => ?_, fun w r t => ?_, fun w r t => ?_⟩ <;> simp only [Online.room] at t ⊢ <;> split at t <;>
      first | exact absurd rfl t | rw [if_pos ‹_›]
    exacts [(B.shaped.1 w ‹_›).1 t, (B.shaped.1 w ‹_›).2 r t, B.shaped.2 w ‹_› r t]
  have g := grows_foldl (P := P) (σ := 0) (fun m i => drawnOn aes P k y.names[i]! (Among P .RunMask i a P.regions.val.length) m)
    (List.range y.names.length) (fun m _ _ => grows_drawn ..) (y.room P).mem
  refine ⟨⟨fun w hw l d => ?_, by simp [r], fun p hp r u hu => g.publics _ ?_, g.shaped b, fun a ha => (List.not_mem_nil (g.stars ▸ ha :)).elim,
    (congrArg List.length g.stars).trans_le (Nat.zero_le _)⟩, ⟨fun l hl w hw => ?_, fun w hw lo l => ?_⟩, na⟩
  · by_cases c : ∀ G i, (node P w).op = .Drawn G i → G.val < a
    · exact g.points w (pt (B.points w hw l d c).1 ▸ (B.points w hw l d c).2)
    simp only [not_forall, Nat.not_lt] at c
    obtain ⟨G, i, e, c⟩ := c
    have hG : G.val < P.regions.val.length := by
      have := (h.nodes w hw).2.2.2.2
      rw [e] at this
      exact this.1
    refine foldl_masks _ _ _ _ _ e (.inr ⟨_, List.mem_range.2 (na _ hG), c, hG, ?_, rfl⟩)
    simp only [Due, Early, r, e, if_true, reduceCtorEq, false_and, false_or] at d
    obtain ⟨G', i', e' | e', st⟩ := d <;> rw [e] at e' <;> cases e'
    exact st
  · obtain ⟨h1, h2⟩ := B.publics p hp r u hu
    simpa only [Online.room, if_pos h1] using h2
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_append.1 hw with hw | hw
    · by_cases c : r < y.waiting.length
      · exact B.waits.1 _ (List.getElem_mem c) w (by rwa [List.getD_eq_getElem _ _ c] at hw)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt c)] at hw; cases hw
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
      have := List.mem_range'_1.1 h1
      exact ⟨by show w < P.nodes.val.length; omega, (of_decide_eq_true h2).1⟩
  · have into {j} (h1 : j < y.waiting.length ∨ j + 1 ∈ (List.range' y.plan.nodes.val.length (P.nodes.val.length - y.plan.nodes.val.length)).map
        fun w => max (node P w).ready.val y.done + 1) : (y.room P).waiting[j]! = y.waiting.getD j [] ++
        (List.range' y.plan.nodes.val.length (P.nodes.val.length - y.plan.nodes.val.length)).filter fun w =>
          Local (node P w).op ∧ max (node P w).ready.val y.done = j := by
      simp only [Online.room]
      rw [bang (by
        rw [List.length_map, List.length_range]
        exact le_foldr (h1.symm.imp_right fun c => le_max_of_le_left c)), List.getElem_map, List.getElem_range]
    by_cases c : w < y.plan.nodes.val.length
    · refine (B.waits.2 w c lo l).imp (fun t => Formed.grows ⟨pt c ▸ t.1, fun k => ?_⟩ g) fun t => ⟨le_max_right .., ?_⟩
      · simpa only [Online.room, if_pos c] using t.2 k
      have l := (bang_sub t).1
      show w ∈ (y.room P).waiting[max (node P w).ready.val y.done]!
      rw [into (.inl l), List.getD_eq_getElem _ _ l, ← bang l]
      exact List.mem_append_left _ t
    · have mem : w ∈ List.range' y.plan.nodes.val.length (P.nodes.val.length - y.plan.nodes.val.length) :=
        List.mem_range'_1.2 (by omega)
      refine .inr ⟨le_max_right .., ?_⟩
      show w ∈ (y.room P).waiting[max (node P w).ready.val y.done]!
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
  exact absurd r (Nat.not_le.2 (E.steps _ (post (Nat.le_of_not_lt c) h)))
theorem left_old {w} (h : Left P d w) : Left Q d w := fun p hp a ha e =>
  step_old E hp ▸ h p (hp.trans_le E.earlier.2.1.length_le) a (step_old E hp ▸ ha) e
theorem tally_old {c} (h : c < (tallies Q).length) : c < (tallies P).length ∧ (tallies P)[c]!.tests = (tallies Q)[c]!.tests ∧
    (tallies P)[c]!.commit = (tallies Q)[c]!.commit := by
  have pr : (tallies Q).map (fun c => { c with rule := 0#u64 }) <+: (tallies P).map fun c => { c with rule := 0#u64 } := E.kinds.1.tallies.1
  have le : c < (tallies P).length := h.trans_le (by simpa using pr.length_le)
  have := pr.getElem (i := c) (by simpa using h)
  simp only [List.getElem_map, program.firm.Tallied.mk.injEq] at this
  rw [bang h, bang le]
  exact ⟨le, by simp [this], by simp [this]⟩
theorem works_old {l} (D : Works Q l d (Open Q d d)) : Works P l d (Open P d d) := by
  have ring {z : ℕ × ℕ} (h : z.1 < (tallies Q).length) : testAt P z.1 z.2 = testAt Q z.1 z.2 ∧ ringsOf P z.1 = ringsOf Q z.1 := by
    simp only [testAt, ringsOf, (tally_old E h).2.1, and_self]
  refine ⟨D.nodup, fun z => ?_, fun a ha => by rw [D.level a ha, levelAt, levelAt, (ring (D.has ha).1.1).1]⟩
  rw [D.keys]
  refine ⟨fun ⟨h, o⟩ => ⟨⟨(tally_old E h.1).1, (ring h.1).2 ▸ h.2⟩, (ring h.1).1 ▸ o.1, (tally_old E h.1).2.2 ▸ o.2⟩, fun ⟨h, o⟩ => ?_⟩
  have old : z.1 < (tallies Q).length := by
    by_contra c
    exact absurd o.1 (Nat.not_lt.2 (E.kinds.1.tallies.2 _ (post (l := tallies P) (Nat.le_of_not_lt c) h.1) _
      (bang_mem (by simpa [ringsOf] using h.2))))
  exact ⟨⟨old, (ring old).2 ▸ h.2⟩, (ring old).1 ▸ o.1, (tally_old E old).2.2 ▸ o.2⟩
end
theorem pieces_pos {n : Node} (h : 0 < n.count.val) : 0 < pieces n := by unfold pieces; split <;> omega
theorem before_of (h' : FirmOk x.plan) (A : At x x.done x.done) (h : FirmOk P) (E : Extends P x.plan x.done) :
    Before x.toOnline P x.plan.regions.val.length := by
  refine ⟨fun w s l d n => ?_, fun p hp r u hu => ?_, ⟨fun w hw => node_old E hw ▸ ⟨A.mems.shaped.points w, A.mems.shaped.values w⟩,
    fun p hp => shown_old E hp ▸ A.mems.shaped.publics p⟩, ⟨fun l hl w hw => ?_, fun w hw lo l => ?_⟩,
    fun r hr => region_old E hr ▸ A.names E.runs.2.1 r hr⟩
  · suffices w < x.plan.nodes.val.length ∧ (Early P w → Early x.plan w) from
      ⟨this.1, A.mems.points w this.1 (left_old E l) (by unfold Due at *; rw [← node_old E this.1]; exact d.imp_right (.imp_right this.2))⟩
    rcases d with d | d | d
    · refine ⟨?_, fun e => by obtain ⟨G, i, e | e⟩ := e.drawn <;> rw [d.1] at e <;> cases e⟩
      by_contra c
      exact absurd d.2 (Nat.not_lt.2 (E.nodes _ (post (Nat.le_of_not_lt c) s) d.1))
    · refine ⟨?_, fun e => absurd e.drawn (shown_not_drawn d.1)⟩
      obtain ⟨p, hp, a, ha, rfl, -⟩ := (flows h).shown w s d.1
      have old := step_new E hp (((flows h).wires p hp a ha).2.2.2.1 ▸ d.2)
      exact ((flows h').wires p old a (step_old E old ▸ ha)).2.1.1
    · simp only [Early, E.runs.1, E.runs.2.1, if_true] at d ⊢
      obtain ⟨G, i, e | e, st⟩ := d
      swap
      · exact absurd e (no_second h s G i)
      have c := n G i e
      have hw : w < x.plan.nodes.val.length := by
        by_contra n
        obtain ⟨u, hu, G', j, eu, eg, full⟩ := (online_of h' E.runs.2.1).filled _ c
        obtain rfl : G' = G := UScalar.eq_of_val_eq eg
        have := h.draw.1.order u w G' j i (by omega) s (node_old E hu ▸ eu) e
        obtain ⟨-, pos, -, -, fit⟩ := h.nodes w s
        simp only [e] at fit
        have := pieces_pos pos
        rw [node_old E hu] at *
        rw [region_old E c] at fit
        omega
      exact ⟨hw, fun _ => ⟨G, i, .inl (node_old E hw ▸ e), region_old E c ▸ st⟩⟩
  · have old := step_new E hp r
    rw [step_old E old] at r hu
    exact ⟨(public_in (h'.steps p old) u hu).1.1, A.mems.publics p old r u hu⟩
  · obtain ⟨a, b⟩ := A.waits.1 l hl w hw
    exact ⟨a.trans_le E.earlier.1.length_le, node_old E a ▸ b⟩
  · unfold Formed Knows
    rw [node_old E hw] at lo ⊢
    exact (A.waits.2 w hw lo (left_old E l)).imp_right (·.2)

theorem grow_good (G : Good x) (h : FirmOk P) : Good (x.grow aes k P).2 := by
  unfold Member.grow
  split
  swap
  · exact G
  obtain ⟨ns, ph⟩ := now_eq ‹x.now = .Working› nofun
  unfold Online.grow
  split
  swap
  · exact good_stop (good_stop G.1).1
  rename_i c
  obtain ⟨s, -, E⟩ := c
  have A := ((G.2 ns).2.2 ph).2.1 s
  have at' := room_at (aes := aes) (k := k) h E.runs.1 (before_of G.1.1 A h E)
  obtain ⟨m, e⟩ := masks_keeps (aes := aes) (k := k) (x.toOnline.room P) x.plan.regions.val.length
  generalize Online.masks aes k _ _ = a at *
  obtain ⟨res, y⟩ := a
  dsimp only at e
  subst e
  have C : Core { (x.toOnline.room P).toParty with mem := m } := ⟨h, by
    have := G.1.2.1; rwa [Party.Prepares, preparers, ← E.runs.2.2.2.1] at this, G.1.2.2.1.trans E.runs.2.2.2.2, G.1.2.2.2⟩
  cases res with
  | error _ => exact good_stop (x := { x with toOnline := Online.stop _ }) ⟨C.1, C.2.1, C.2.2.1, rfl, C.2.2.2.2⟩
  | ok _ =>
    obtain ⟨M, W, N⟩ := at' rfl
    have : x.link = none := Option.not_isSome_iff_eq_none.1 fun t => by simpa [(online_of G.1.1 E.runs.2.1).unlinked.1] using A.links.there t
    exact good_ready C ph s ⟨M, W, (show x.link = none from this) ▸ links_none .., works_old E A.works, fun _ => N,
      fun b => absurd (E.runs.1.symm.trans b) nofun⟩
theorem open_good {id names coins} (h : FirmOk P) (e : Member.open aes k id names P coins = .ok x) : Good x := by
  unfold Member.open Online.start at e
  split at e
  swap
  · cases e
  rename_i c
  dsimp only at e
  generalize hz : (Online.mk _ names [] : Online) = z at e
  have no {p : Prop} (t : Vec.none.There) : p := absurd rfl t
  have B : Before z P 0 := by
    subst hz
    refine ⟨fun w s l d n => ?_, fun p hp r => ?_, ⟨nofun, fun _ _ _ => no⟩, ⟨nofun, nofun⟩, nofun⟩
    · rcases d with d | d | d
      · exact nomatch d.2
      · obtain ⟨p, hp, a, ha, rfl, -⟩ := (flows h).shown w s d.1
        have := (round_in (h.steps p hp)).1
        have := ((flows h).wires p hp a ha).2.2.2.1 ▸ d.2
        dsimp only at *
        omega
      · obtain ⟨G, i, e | e⟩ := d.drawn
        exacts [absurd (n G i e) (Nat.not_lt_zero _), absurd e (no_second h s G i)]
    · have := (round_in (h.steps p hp)).1
      dsimp only at *
      omega
  have at' := room_at (aes := aes) (k := k) h c.2.1 B
  obtain ⟨m, em⟩ := masks_keeps (aes := aes) (k := k) (z.room P) 0
  generalize Online.masks aes k _ 0 = a at *
  obtain ⟨_ | u, y⟩ := a <;> cases e
  subst hz
  dsimp only at em
  subst em
  obtain ⟨M, W, N⟩ := at' rfl
  exact good_ready ⟨h, c.2.2.2.1, Nat.zero_le _, rfl, rfl⟩ rfl rfl ⟨M, W, links_none .., ⟨.nil, by simp [Member.fresh, Open, Online.room], nofun⟩,
    fun _ => N, fun b => absurd (c.2.1.symm.trans b) nofun⟩

end Refine.SeedEngineFirm.Proof.Safe
