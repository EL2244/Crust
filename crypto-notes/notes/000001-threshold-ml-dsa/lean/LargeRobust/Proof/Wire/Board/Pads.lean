import LargeRobust.Proof.Wire.Board.Record

/-! # Pads are drawn late. It is exact. -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open LargeTables (Profile Listing)
open LargeFew.Wire (Fair)
open LargeFew.Wire.Fresh (pin)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {α β α' β' : Type} {g : Fix R}

def IsPad : Table R → Prop | .pads .. => True | _ => False
abbrev Maps (R : Rings W) := (z : Table R) → z.Val → z.Val
abbrev Cells (R : Rings W) := Tab (Table.Val (R := R))
abbrev Reading (W : Wires p) := Set (View W × Names W × Values W)
variable (g) in
def Sim (P : α → Maps R → β → Cells R → Prop) (a : Maps R) (K : Cells R) (q : OnCells R α) (q' : OnCells R β) : Prop :=
  ∀ (k : α → OnCells R Prop) (Φ : β × Cells R → ℝ≥0∞), (∀ r a' r' K', P r a' r' K' → val Table.law IsPad g (k r) a' ≤ Φ (r', K')) →
    val Table.law IsPad g (q >>= k) a ≤ mean (lawWith (ro Table.law) q' K) Φ
variable {a : Maps R} {K : Cells R}
theorem Sim.pure {P : α → Maps R → β → Cells R → Prop} {x y} (h : P x a y K) : Sim g P a K (pure x) (pure y) := fun k Φ e => by
  rw [mean_lawWith_pure]; exact e _ _ _ _ h
theorem Sim.bind {P : α → Maps R → β → Cells R → Prop} {P' : α' → Maps R → β' → Cells R → Prop} {q q'} {f : α → OnCells R α'} {f' : β → OnCells R β'}
    (h : Sim g P a K q q') (n : ∀ r a r' K, P r a r' K → Sim g P' a K (f r) (f' r')) : Sim g P' a K (q >>= f) (q' >>= f') := fun k Φ e => by
  rw [LawfulMonad.bind_assoc, mean_lawWith_seq]; exact h _ _ fun r a r' K z => n r a r' K z k Φ e
theorem Sim.left {P : α → Maps R → β → Cells R → Prop} {q q₀ : OnCells R α} {q'} (e : q.via (seen IsPad g a) = q₀.via (seen IsPad g a)) (h : Sim g P a K q₀ q') :
    Sim g P a K q q' := fun k Φ z => by have := h k Φ z; rwa [val, via_bind, ← e, ← via_bind] at this
def padsAt (u : Use) (v : View W) : OnCells R (Pads W) := call (R := Table.Val) (.pads u v)
theorem val_pads {u v} {f : Pads W → OnCells R Prop} {q} (h : ∀ w, f (a (.pads u v) w) = q) : val Table.law IsPad g (padsAt u v >>= f) a = val Table.law IsPad g q a := by
  rw [← val_touch (.pads u v) q]
  exact (val_soft (F := IsPad) (z := .pads u v) trivial f a _).trans (mean_congr _ fun r _ => by rw [h])
variable (C C' g) in
abbrev T (N : Names W) (v : View W) (x : Values W) (u : Use) := tm R C C' (g (.blinds v.attempt)) (fun j => g (.key v j)) N v x u
variable (C C' g) in
def Held (Rd : Reading W) (M : Notes W) (a : Maps R) (K : Cells R) : Prop := ∀ u v, (∀ π, M.pads u v = some π → a (.pads u v) = fun _ => π) ∧
  (M.pads u v = none → K (.pads u v) = none ∧ ∃ d, a (.pads u v) = adj C u v (sentOf C M u v) d ∧ Gap C u v (sentOf C M u v) d ∧
    ∀ j ∈ sentOf C M u v, ∃ N x, (v, N, x) ∈ Rd ∧ d j = (M.sent u v j).getD 0 - T C C' g N v x u j)
variable {Rd : Reading W} {M : Notes W} {u : Use} {v : View W} {N : Names W} {x : Values W} {j : p.Party}
theorem noted_sent {y u' v' i} : (noted M u v j y).sent u' v' i = if u' = u ∧ v' = v ∧ i = j then some y else M.sent u' v' i := by
  by_cases a : u' = u <;> by_cases b : v' = v <;> by_cases c : i = j <;> simp [noted, a, b, c]
theorem sentOf_noted {y} (hj : j ∈ hon C v) : sentOf C (noted M u v j y) u v = insert j (sentOf C M u v) := by
  ext i; by_cases c : i = j <;> simp [sentOf, noted_sent, c, mem_sdiff.1 hj]
theorem Held.note (h : Held C C' g Rd M a K) (hj : j ∈ hon C v) (m : (v, N, x) ∈ Rd) (e : M.pads u v = none) {d y} (hd : Gap C u v (insert j (sentOf C M u v)) d)
    (old : ∀ i ∈ sentOf C M u v, i ≠ j → ∃ N x, (v, N, x) ∈ Rd ∧ d i = (M.sent u v i).getD 0 - T C C' g N v x u i) (new : d j = y - T C C' g N v x u j) :
    Held C C' g Rd (noted M u v j y) (update a (.pads u v) (adj C u v (insert j (sentOf C M u v)) d)) K := by
  intro u' v'
  by_cases c : u' = u ∧ v' = v
  · obtain ⟨rfl, rfl⟩ := c
    refine ⟨fun π z => (by cases e.symm.trans z), fun _ => ⟨((h _ _).2 e).1, d, by rw [update_self, sentOf_noted hj], by rwa [sentOf_noted hj], fun i hi => ?_⟩⟩
    rw [sentOf_noted hj] at hi
    by_cases z : i = j
    · subst z; exact ⟨N, x, m, by simp [noted_sent, new]⟩
    · simpa [noted_sent, z] using old i ((mem_insert.1 hi).resolve_left z) z
  · have s (i) : (noted M u v j y).sent u' v' i = M.sent u' v' i := by rw [noted_sent, if_neg fun z => c ⟨z.1, z.2.1⟩]
    have s' : sentOf C (noted M u v j y) u' v' = sentOf C M u' v' := by simp only [sentOf, s]
    rw [update_of_ne (by rintro ⟨⟩; exact c ⟨rfl, rfl⟩)]
    simpa only [s, s', show (noted M u v j y).pads = M.pads from rfl] using h u' v'
theorem say_sim (h : Held C C' g Rd M a K) (pair : ∀ y ∈ Rd, ∀ y' ∈ Rd, Pair y y') (m : (v, N, x) ∈ Rd) (f : Fits u v) (hj : j ∈ hon C v) (new : M.sent u v j = none)
    {last : Prop} (hl : last ↔ (hon C v).erase j ⊆ sentOf C M u v) :
    Sim g (fun r a' r' K' => r' = (r, noted M u v j r) ∧ Held C C' g Rd r'.2 a' K') a K ((fun π => padded C u v π (T C C' g N v x u j) j) <$> padsAt u v)
      (sayOn C M u v j last (T C C' g N v x u)) := by
  intro k Φ e
  rw [bind_map_left, sayOn]
  have out : j ∉ sentOf C M u v := by simp [sentOf, new]
  rcases hp : M.pads u v with _ | π
  swap
  · rw [val_pads (q := k (padded C u v π (T C C' g N v x u j) j)) fun w => by rw [(h u v).1 π hp]]
    simp only [Option.elim, map_pure, mean_lawWith_pure]
    refine e _ _ _ _ ⟨rfl, fun u' v' => ⟨(h u' v').1, fun z => ?_⟩⟩
    have c : ¬ (u' = u ∧ v' = v) := by rintro ⟨rfl, rfl⟩; cases hp.symm.trans z
    have s (i) : (noted M u v j (padded C u v π (T C C' g N v x u j) j)).sent u' v' i = M.sent u' v' i := by rw [noted_sent, if_neg fun z => c ⟨z.1, z.2.1⟩]
    simpa only [sentOf, s] using (h u' v').2 z
  obtain ⟨-, d, ea, gap, src⟩ := (h u v).2 hp
  have reply {d'} (gap' : Gap C u v (insert j (sentOf C M u v)) d') (w) : padded C u v (adj C u v (insert j (sentOf C M u v)) d' w) (T C C' g N v x u j) j =
      T C C' g N v x u j + d' j := by rw [padded_eq, mask_tm, ← padL_apply, adj_spec gap' _ (mem_insert_self ..)]
  have old {y} (i) (hi : i ∈ sentOf C M u v) (ne : i ≠ j) : ∃ N x, (v, N, x) ∈ Rd ∧ update d j y i = (M.sent u v i).getD 0 - T C C' g N v x u i := by
    rw [update_of_ne ne]; exact src i hi
  simp only [Option.elim]
  split_ifs with c
  · have full := hl.1 c
    have eS : sentOf C M u v = (hon C v).erase j := Subset.antisymm (fun i hi => mem_erase.2 ⟨by rintro rfl; exact out hi, gap.sub hi⟩) full
    have sum : ∑ i ∈ hon C v, T C C' g N v x u i - ∑ i ∈ (hon C v).erase j, (M.sent u v i).getD 0 = T C C' g N v x u j + -∑ i ∈ sentOf C M u v, d i := by
      rw [sum_congr rfl fun i hi => show d i = (M.sent u v i).getD 0 - T C C' g N v x u i by
        obtain ⟨N', x', a, b⟩ := src i hi; rw [b, T, tm_same (pair _ a _ m) f], eS, ← add_sum_erase _ _ hj, sum_sub_distrib]; abel
    rw [review (z := .pads u v) (.pure ()) (fun _ => adj C u v (insert j (sentOf C M u v)) (update d j (-∑ i ∈ sentOf C M u v, d i)))
      (fun φ => by rw [ea, mean_pure]; exact law_last gap hj out full φ), mean_pure,
      val_pads (q := k (T C C' g N v x u j + -∑ i ∈ sentOf C M u v, d i)) fun w => by rw [update_self, reply (gap.last hj out), update_self], sum]
    simp only [map_pure, mean_lawWith_pure]
    exact e _ _ _ _ ⟨rfl, h.note hj m hp (gap.last hj out) old (by simp)⟩
  · have open' := mt hl.2 c
    rw [review (z := .pads u v) (unif (p.Party → W.E)) (fun y => adj C u v (insert j (sentOf C M u v)) (update d j (mask u v y - T C C' g N v x u j)))
      (fun φ => by rw [ea]; exact law_more gap hj out open' (mask_tm ..) φ), mean_lawWith_map, mean_lawWith_map, mean_lawWith_sample]
    refine mean_mono _ fun y _ => ?_
    have gap' := gap.more hj open' (m := mask u v y - T C C' g N v x u j) (by rw [mask_sub, mask_mask, mask_tm])
    rw [val_pads (q := k (mask u v y)) fun w => by rw [update_self, reply gap', update_self, add_sub_cancel]]
    exact e _ _ _ _ ⟨rfl, h.note hj m hp gap' old (by simp)⟩
/-- Notes.fix on the terms t. -/
def fixOn (C : Finset p.Party) (M : Notes W) (u : Use) (v : View W) (t : p.Party → p.Party → W.E) : OnCells R (Notes W) := if M.pads u v = none then
  (fun π => fixedAt M u v (adj C u v (sentOf C M u v) (fun j => (M.sent u v j).getD 0 - mask u v (t j)) π)) <$> padsAt u v else pure M
/-- All but more pads is kept. -/
def More (M M' : Notes W) : Prop := M'.sent = M.sent ∧ M'.names = M.names ∧ M'.values = M.values ∧ ∀ u v π, M.pads u v = some π → M'.pads u v = some π
theorem fix_sim (h : Held C C' g Rd M a K) {t} (agree : ∀ i ∈ sentOf C M u v, ∀ N x, (v, N, x) ∈ Rd → T C C' g N v x u = t) :
    Sim g (fun _ a' M' K' => Held C C' g Rd M' a' K' ∧ More M M' ∧ M'.pads u v ≠ none) a K (pure ()) (fixOn C M u v t) := by
  intro k Φ e
  rw [fixOn, pure_bind]
  split_ifs with hp
  swap; · rw [mean_lawWith_pure]; exact e _ _ _ _ ⟨h, ⟨rfl, rfl, rfl, fun _ _ _ => id⟩, hp⟩
  obtain ⟨hK, d, ea, gap, src⟩ := (h u v).2 hp
  rw [adj_congr (d' := d) fun i hi => by obtain ⟨N, x, a, b⟩ := src i hi; rw [b, ← agree i hi N x a, T, mask_tm],
    review (z := .pads u v) (unif (Pads W)) (fun w _ => adj C u v (sentOf C M u v) d w) (fun φ => by rw [ea]; simp only [mean_const]; rfl),
    mean_lawWith_map, padsAt, lawWith_call, ro_none _ hK, mean_map]
  refine mean_mono _ fun w _ => e _ _ _ _ ⟨fun u' v' => ?_, ⟨rfl, rfl, rfl, fun u' v' π z => ?_⟩, by simp [fixedAt]⟩
  · by_cases c : u' = u ∧ v' = v
    · obtain ⟨rfl, rfl⟩ := c
      exact ⟨fun π z => by simp only [fixedAt, update_self] at z ⊢; cases z; rfl, fun z => by simp [fixedAt] at z⟩
    · have ne : (Table.pads u' v' : Table R) ≠ .pads u v := by rintro ⟨⟩; exact c ⟨rfl, rfl⟩
      have s : (fixedAt M u v (adj C u v (sentOf C M u v) d w)).pads u' v' = M.pads u' v' := by
        by_cases a : u' = u <;> by_cases b : v' = v <;> simp_all [fixedAt]
      dsimp only
      rw [update_of_ne ne, update_of_ne ne, s]; exact h u' v'
  · by_cases a : u' = u <;> by_cases b : v' = v <;> simp_all [fixedAt]
theorem read_sim {P : Pads W → Maps R → β → Cells R → Prop} {π y} (e : a (.pads u v) = fun _ => π) (h : P π a y K) : Sim g P a K (padsAt u v) (pure y) := fun k Φ z => by
  rw [val_pads (q := k π) fun w => by rw [e], mean_lawWith_pure]; exact z _ _ _ _ h

theorem ev_touch {Z : Type} {V : Z → Type} {s : (z : Table R) → Prog Z V z.Val} (hs : ∀ z, ¬ IsPad z → s z = pure (g z)) (M : Notes W) (v) : ev s (touch C M v) = pure M := by
  rw [touch, ev_foldlM]
  induction (hon C v).toList with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldlM_cons, ev_map, sealed, ev_bind, ev_key, hs (.key v i) id, pure_bind, ev_bind, ev_tag, hs (.hash _) id, pure_bind, ev_ite, ev_map, ev_map, ev_wrap, ev_lock,
      hs (.hash _) id, hs (.hash _) id]
    split_ifs <;> exact ih
variable (C C' g) in
structure Tied (B : Rec W) (M : Notes W) (a : Maps R) (K : Cells R) : Prop where
  (good : Good C B) (held : Held C C' g B.read M a K) (sent : ∀ u v j, M.sent u v j ≠ none ↔ j ∈ B.who v ∧ Fits u v)
theorem Held.mono (h : Held C C' g Rd M a K) {Rd'} (s : Rd ⊆ Rd') : Held C C' g Rd' M a K := fun u v =>
  ⟨(h u v).1, fun z => let ⟨b, d, c, e, f⟩ := (h u v).2 z; ⟨b, d, c, e, fun j hj => let ⟨N, x, m, n⟩ := f j hj; ⟨N, x, s m, n⟩⟩⟩
theorem pin_hard (z : Table R) (h : ¬ IsPad z) : pin IsPad g z = pure (g z) := if_neg h
theorem seen_hard (z : Table R) (h : ¬ IsPad z) : seen IsPad g a z = pure (g z) := if_neg h
theorem ev_hard {q : Bare R α} {x' : α} (h : ∀ {Z V} (s : (z : Table R) → Prog Z V z.Val), (∀ z, ¬ IsPad z → s z = pure (g z)) → ev s q = pure x') (M : Notes W)
    {P : α × Unit → Maps R → α × Notes W → Cells R → Prop} (e : P (x', ()) a (x', M) K) :
    Sim g P a K (onCells ((·, ()) <$> q)) ((onCells ((·, M) <$> q)).via (pin IsPad g)) := by
  rw [via_onCells, ev_map, h _ pin_hard]
  exact Sim.left (q₀ := pure (x', ())) (by rw [via_onCells, ev_map, h _ seen_hard]; rfl) (Sim.pure e)

theorem ev_mine {Z : Type} {V : Z → Type} {s : (z : Table R) → Prog Z V z.Val} {b} (hb : s (.blinds v.attempt) = pure b) : ev s (mineOf C' N v x j) = pure (pts R C' b N v x j) := by
  rw [mineOf, ev_map, ev_blinds, hb]; rfl
theorem terms_pin (e : M.names = N) (e' : M.values = fun _ => x) (u v) : ev (pin IsPad g) (M.terms C C' u v) = pure (T C C' g N v x u) := by
  rw [ev_terms C C' (pin_hard _ id) u fun _ j _ => pin_hard (.key v j) id, e, e']
theorem some_or {c : Prop} [Decidable c] {y : α} {o : Option α} : (if c then some y else o) ≠ none ↔ c ∨ o ≠ none := by split_ifs with h <;> simp [h]
theorem pad_send {B : Rec W} {last} (al : B.Allows R C (.send N v x j last)) (h : Tied C C' g B M a K) :
    Sim g (fun r a' r' K' => r'.1 = r.1 ∧ Tied C C' g (B.after (.send N v x j last) r.1) r'.2 a' K') a K (real R C C' (.send N v x j last) ())
      ((first R C C' (.send N v x j last) M).via (pin IsPad g)) := by
  have good := h.good.after al
  have held : Held C C' g (insert (v, N, x) B.read) (knowing M N x) a K := h.held.mono (Set.subset_insert ..)
  have pair := pair_insert h.good al.2.2.2.2.1
  have new (u) : M.sent u v j = none := by_contra fun z => al.2.2.1 ((h.sent u v j).1 z).1
  have hl {u} (f : Fits u v) : last ↔ (hon C v).erase j ⊆ sentOf C M u v := al.2.2.2.1.trans (forall₂_congr fun i hi => by
    simp [sentOf, h.sent, f, mem_sdiff.1 (mem_of_mem_erase hi)])
  have link {M' : Notes W} (e : ∀ u' v' i, M'.sent u' v' i ≠ none ↔ M.sent u' v' i ≠ none ∨ v' = v ∧ i = j ∧ Fits u' v) (r u' v' i) :
      M'.sent u' v' i ≠ none ↔ i ∈ (B.after (.send N v x j last) r).who v' ∧ Fits u' v' := by
    rw [e, h.sent]; simp only [Rec.after, update_apply]; split_ifs with c
    · subst c; simp only [mem_insert]; tauto
    · simp [c]
  have tj (u) : term R u v (pts R C' (g (.blinds v.attempt)) N v x j) (if u = .number ∨ u = .release then g (.key v j) else 0) j = T C C' g N v x u j := by
    simp only [T, tm, show j ∈ hon C v from al.1, true_and]
  rw [first, via_onCells, ev_bind, sayingBy, ev_ite]
  by_cases c₁ : v.toss = none
  · simp only [if_pos c₁, if_pos (Or.inl c₁), ev_map, ev_say C C' (terms_pin (M := knowing M N x) (N := N) (x := x) rfl rfl _ _), ev_pure, bind_pure]
    rw [← bind_pure_comp]
    refine Sim.left (q₀ := ((fun π => padded C .list v π (T C C' g N v x .list j) j) <$> padsAt .list v) >>= fun t => pure ({ terms := t }, ())) ?_
      ((say_sim (u := .list) held pair (.inl rfl) c₁ al.1 (new _) (hl (u := .list) c₁)).bind ?_)
    · rw [real, via_onCells, ev_map, ev_bind, ev_mine (seen_hard _ id), pure_bind, send, if_pos c₁, ev_map, ev_pads, ← tj]
      simp only [padsAt, via_bind, via_map, via_call, via_pure, bind_pure_comp, Functor.map_map, reduceCtorEq, or_self, if_false]
    · rintro r a' _ K' ⟨rfl, z⟩
      refine Sim.pure ⟨rfl, good _, z, link (fun u' v' i => ?_) _⟩
      dsimp only
      rw [noted_sent, some_or]; cases u' <;> simp [Fits, c₁, knowing] <;> tauto
  rw [if_neg c₁, ev_ite]
  by_cases c₂ : v.chal = none
  · simp only [if_pos c₂, if_pos (Or.inr c₂), ev_pure, pure_bind]
    refine Sim.left (q₀ := pure ({}, ())) (by rw [real, via_onCells, ev_map, ev_bind, ev_mine (seen_hard _ id), pure_bind, send, if_neg c₁, if_pos c₂]; rfl)
      (Sim.pure ⟨rfl, good _, held, link (fun u' v' i => ?_) _⟩)
    cases u' <;> simp [Fits, c₁, c₂, knowing]
  rw [if_neg c₂, ev_ite]
  simp -index only [if_neg (not_or.2 ⟨c₁, c₂⟩), ev_look, ev_bind, ev_mine (pin_hard _ id), pure_bind, sealed, ev_key, pin_hard (.key v j) id, ev_tag, pin_hard (.hash _) id, ev_ite, ev_map,
    ev_wrap, ev_lock, ev_touch pin_hard, ev_pure, ite_self, ev_tagged, ev_wrapped, ev_locked, pin_hard (.tagged ..) id, pin_hard (.wrapped ..) id, pin_hard (.locked ..) id]
  by_cases c₃ : v.poly = none
  · simp only [if_pos c₃, ev_say C C' (terms_pin (M := knowing M N x) (N := N) (x := x) rfl rfl _ _), LawfulMonad.bind_assoc, pure_bind, map_pure]
    refine Sim.left (q₀ := ((fun π => padded C .number v π (T C C' g N v x .number j) j) <$> padsAt .number v) >>= fun t => pure ({
        terms := t, tag := g (.hash (.tag v j (g (.key v j)))), wrap := (pts R C' (g (.blinds v.attempt)) N v x j).number + g (.hash (.wrap v j (g (.key v j)))) }, ())) ?_
      ((say_sim (u := .number) held pair (.inl rfl) ⟨c₁, c₂, c₃⟩ al.1 (new _) (hl (u := .number) ⟨c₁, c₂, c₃⟩)).bind ?_)
    · rw [real, via_onCells, ev_map, ev_bind, ev_mine (seen_hard _ id), pure_bind, send, if_neg c₁, if_neg c₂, ← tj]
      simp -index only [ev_bind, ev_map, ev_look, seen_hard (.key v j) id, ev_tag, ev_wrap, seen_hard (.hash _) id, pure_bind, if_pos c₃, ev_pads, ev_pure, padsAt, via_bind, via_map, via_call,
        via_pure, bind_pure_comp, Functor.map_map, true_or, if_true, map_pure]
    · rintro r a' _ K' ⟨rfl, z⟩
      refine Sim.pure ⟨rfl, good _, z, link (fun u' v' i => ?_) _⟩
      dsimp only
      rw [noted_sent, some_or]; cases u' <;> simp [Fits, c₁, c₂, c₃, knowing] <;> tauto
  · simp only [if_neg c₃, ev_say C C' (terms_pin (M := knowing M N x) (N := N) (x := x) rfl rfl _ _), LawfulMonad.bind_assoc, pure_bind, map_pure]
    refine Sim.left (q₀ := ((fun π => padded C .release v π (T C C' g N v x .release j) j) <$> padsAt .release v) >>= fun t =>
        ((fun π => padded C .refusal v π (T C C' g N v x .refusal j) j) <$> padsAt .refusal v) >>= fun t' => pure ({
        terms := t, refusal := t', tag := g (.hash (.tag v j (g (.key v j))))
        lock := (pts R C' (g (.blinds v.attempt)) N v x j).response + g (.hash (.lock v j (g (.key v j)))) }, ())) ?_
      ((say_sim (u := .release) held pair (.inl rfl) ⟨c₁, c₂, c₃⟩ al.1 (new _) (hl (u := .release) ⟨c₁, c₂, c₃⟩)).bind ?_)
    · rw [real, via_onCells, ev_map, ev_bind, ev_mine (seen_hard _ id), pure_bind, send, if_neg c₁, if_neg c₂, ← tj, ← tj]
      simp -index only [ev_bind, ev_map, ev_look, seen_hard (.key v j) id, ev_tag, ev_lock, seen_hard (.hash _) id, pure_bind, if_neg c₃, ev_pads, ev_pure, padsAt, via_bind, via_map, via_call,
        via_pure, bind_pure_comp, Functor.map_map, or_true, if_true, map_pure, reduceCtorEq, or_self, if_false, bind_map_left, _root_.map_bind]
    · rintro r a' _ K' ⟨rfl, z⟩
      dsimp only
      rw [ev_say C C' (terms_pin (N := N) (x := x) rfl rfl ..)]
      refine (say_sim (u := .refusal) z pair (.inl rfl) ⟨c₁, c₂, c₃⟩ al.1 (by simpa [noted_sent, knowing] using new .refusal)
        (by simpa [sentOf, noted_sent, knowing] using hl (u := .refusal) ⟨c₁, c₂, c₃⟩)).bind ?_
      rintro r' a' _ K' ⟨rfl, z⟩
      refine Sim.pure ⟨rfl, good _, z, link (fun u' v' i => ?_) _⟩
      dsimp only
      rw [noted_sent, some_or, noted_sent, some_or]; cases u' <;> simp [Fits, c₁, c₂, c₃, knowing] <;> tauto
theorem fix_pin (e : M.names = N) (e' : M.values = fun _ => x) (u v) : ev (pin IsPad g) (M.fix C C' u v) = fixOn C M u v (T C C' g N v x u) := by
  rw [ev_fix C C' (terms_pin e e' ..), fixOn, show pin IsPad g (.pads u v) = padsAt u v from if_pos trivial]
theorem pad_bare {B : Rec W} {o signer} (al : B.Allows R C (.bare o N v x j signer)) (h : Tied C C' g B M a K) :
    Sim g (fun r a' r' K' => r'.1 = r.1 ∧ Tied C C' g (B.after (.bare o N v x j signer) r.1) r'.2 a' K') a K (real R C C' (.bare o N v x j signer) ())
      ((first R C C' (.bare o N v x j signer) M).via (pin IsPad g)) := by
  have good := h.good.after al
  have pair := pair_insert h.good al.2.2.2.1
  let M₀ := signing C' (knowing M N x) v signer
  have held : Held C C' g (insert (v, N, x) B.read) M₀ a K := h.held.mono (Set.subset_insert ..)
  have one {M' a K} (m : More M₀ M') (z : Held C C' g (insert (v, N, x) B.read) M' a K) (e : Option (Use × View W)) (he : ∀ y ∈ e, y = (.list, { list := v.list }) ∨ y.2 = v) :
      Sim g (fun _ a' M'' K' => Held C C' g (insert (v, N, x) B.read) M'' a' K' ∧ More M' M'' ∧ ∀ y ∈ e, M''.pads y.1 y.2 ≠ none) a K (pure ())
        (e.elim (pure M') fun y => fixOn C M' y.1 y.2 (T C C' g N y.2 x y.1)) := by
    rcases e with _ | ⟨u, w⟩
    · exact Sim.pure ⟨z, ⟨rfl, rfl, rfl, fun _ _ _ => id⟩, nofun⟩
    refine fun k Φ e => fix_sim z (fun i hi N' x' m' => ?_) k Φ fun r a M K y => e r a M K ⟨y.1, y.2.1, by rintro _ ⟨⟩; exact y.2.2⟩
    rcases he _ rfl with c | c
    · cases c; exact tm_list (pair _ m' _ (.inl rfl)) rfl rfl ..
    · cases c; exact tm_same (pair _ m' _ (.inl rfl)) ((h.sent u _ i).1 (by have := (mem_filter.1 hi).2; rwa [m.1] at this)).2 ..
  have e₁ : ∀ y ∈ (o.uses v).1, y = (.list, { list := v.list }) ∨ y.2 = v := by cases o <;> simp [Opening.uses]
  have pts' {M' : Notes W} (m : More M₀ M') : ev (pin IsPad g) (M'.points C' v) = pure (pts R C' (g (.blinds v.attempt)) N v x) := by
    rw [ev_points C' (pin_hard _ id), m.2.1, m.2.2.1]; rfl
  have r₁ : ev (pin IsPad g) ((o.uses v).1.elim (pure M₀) fun u => M₀.fix C C' u.1 u.2) = (o.uses v).1.elim (pure M₀) fun y => fixOn C M₀ y.1 y.2 (T C C' g N y.2 x y.1) := by
    rcases (o.uses v).1 with _ | y; exacts [rfl, fix_pin rfl rfl ..]
  have r₂ {M'} (m : More M₀ M') : ev (pin IsPad g) ((o.uses v).2.elim (pure M') fun u => do touch C (← M'.fix C C' u v) v) =
      ((o.uses v).2.map (·, v)).elim (pure M') fun y => fixOn C M' y.1 y.2 (T C C' g N y.2 x y.1) := by
    rcases (o.uses v).2 with _ | y
    · rfl
    · simp only [Option.elim, Option.map, ev_bind, ev_touch pin_hard, bind_pure]; exact fix_pin m.2.1 m.2.2.1 ..
  rw [first, via_onCells, showingBy, ev_bind, r₁, ← pure_bind () fun _ => real R C C' (.bare o N v x j signer) ()]
  refine (one ⟨rfl, rfl, rfl, fun _ _ _ => id⟩ held _ e₁).bind ?_
  rintro _ a M₁ K ⟨z, m₁, f₁⟩
  rw [ev_bind, r₂ m₁, ← pure_bind () fun _ => real R C C' (.bare o N v x j signer) ()]
  refine (one m₁ z _ (by simp)).bind ?_
  rintro _ a M₂ K ⟨z, m₂, f₂⟩
  have m : More M₀ M₂ := ⟨m₂.1.trans m₁.1, m₂.2.1.trans m₁.2.1, m₂.2.2.1.trans m₁.2.2.1, fun u v π e => m₂.2.2.2 u v π (m₁.2.2.2 u v π e)⟩
  have tied (r) : Tied C C' g (B.after (.bare o N v x j signer) r) M₂ a K := ⟨good _, z, by rw [m.1]; exact h.sent⟩
  rw [ev_bind, pts' m, pure_bind, ev_ite]
  split_ifs with c
  swap; · exact Sim.left (q₀ := pure _) (by rw [real, via_onCells, ev_map, ev_bind, ev_mine (seen_hard _ id), pure_bind, bare, if_neg c]; rfl) (Sim.pure ⟨rfl, tied _⟩)
  let get (e : Option (Use × View W)) : OnCells R (Pads W) := e.elim (pure 0) fun y => padsAt y.1 y.2
  have got (e : Option (Use × View W)) (he : ∀ y ∈ e, M₂.pads y.1 y.2 ≠ none) :
      Sim g (fun π a' (_ : Unit) K' => π = (e.bind fun u => M₂.pads u.1 u.2).getD 0 ∧ a' = a ∧ K' = K) a K (get e) (pure ()) := by
    rcases e with _ | y
    · exact Sim.pure ⟨rfl, rfl, rfl⟩
    · obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 (he y rfl)
      exact read_sim ((z _ _).1 π hπ) ⟨by simp [hπ], rfl, rfl⟩
  have key : ev (pin IsPad g) ((o.uses v).2.elim (pure 0) fun _ => (look (.key v j) : Bare R W.E)) = pure ((o.uses v).2.elim 0 fun _ => g (.key v j)) := by
    rcases (o.uses v).2 with _ | y; exacts [rfl, (ev_key ..).trans (pin_hard _ id)]
  rw [ev_bind, key, pure_bind, ev_pure, ← pure_bind () fun _ => pure _, ← pure_bind () fun _ => pure () >>= _]
  refine Sim.left (q₀ := get (o.uses v).1 >>= fun π => get ((o.uses v).2.map (·, v)) >>= fun π' => pure ({
      bare := o.cut v (pts R C' (g (.blinds v.attempt)) N v x j), key := (o.uses v).2.elim 0 fun _ => g (.key v j), pads := own C v π j, pads' := own C v π' j }, ())) ?_
    ((got _ fun y e => ?_).bind ?_)
  · rw [real, via_onCells, ev_map, ev_bind, ev_mine (seen_hard _ id), pure_bind, bare, if_pos c]
    rcases (o.uses v).1 with _ | y <;> rcases (o.uses v).2 with _ | y' <;>
      simp -index only [get, Option.elim, Option.map, ev_bind, ev_pure, ev_key, ev_pads, ev_look, seen_hard (.key v j) id, pure_bind, padsAt, via_bind, via_call, via_pure, _root_.map_bind,
        map_pure, LawfulMonad.bind_assoc] <;> rfl
  · obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.1 (f₁ y e); simp [m₂.2.2.2 _ _ π hπ]
  · rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
    refine (got _ f₂).bind ?_
    rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
    refine Sim.pure ⟨?_, tied _⟩
    rcases (o.uses v).2 with _ | y <;> rfl
theorem pad_step {B : Rec W} {y : Post W} (al : B.Allows R C y) (h : Tied C C' g B M a K) :
    Sim g (fun r a' r' K' => r'.1 = r.1 ∧ Tied C C' g (B.after y r.1) r'.2 a' K') a K (real R C C' y ()) ((first R C C' y M).via (pin IsPad g)) := by
  have good := h.good.after al
  cases y with
  | hash z => exact ev_hard (fun s hs => (ev_look s (.hash z)).trans (hs (.hash z) id)) M (by exact ⟨rfl, h⟩)
  | key v j k ok =>
    rw [real, first, ← Functor.map_map (fun y => k = y) (·, ()), ← Functor.map_map (fun y => k = y) (·, M)]
    exact ev_hard (fun s hs => by rw [ev_map, ev_look, hs (.key v j) id]; rfl) M (by exact ⟨rfl, h⟩)
  | vote w j => exact ev_hard (fun s hs => ev_voting C (fun _ _ _ => hs _ id) w j) M (by exact ⟨rfl, good {}, h.held, h.sent⟩)
  | count w j G t voted => exact ev_hard (fun s hs => ev_counted C (fun _ _ _ => hs _ id) w j G t) M (by exact ⟨rfl, h⟩)
  | send N v x j last => exact pad_send al h
  | bare o N v x j s => exact pad_bare al h
theorem pads_le {D : Prog (Post W) Post.Reply Prop} (fair : Fair (Rec.Allows R C) (fun _ _ => True) Rec.after D {}) : win (real R C C') () D ≤ win (first R C C') {} D := by
  rw [win_ends, win_ends]
  refine LargeFew.Wire.Fresh.lazy_le_of_pin Table.law IsPad IsPad _ _ fun g => ?_
  rw [← val_pin, via_bind, via_serve, LargeFew.Wire.Fresh.lazy_true, mean_lawWith_seq, mean_lawWith_serve]
  refine view_sim (Inv := fun B _ a t => Tied C C' g B t.1 a t.2) (Bad := fun _ => False) (fun B y s a t al h k Φ e _ => ?_) nofun
    (fun y _ _ _ _ _ => ?_) nofun D fair ⟨.first, fun u v => ⟨nofun, fun _ => ⟨rfl, 0, by simp [sentOf, adj_empty], by simpa [sentOf] using ⟨by simp, by simp, by simp⟩, by simp [sentOf]⟩⟩, by simp⟩
  · rw [under, mean_map]
    exact pad_step al h k _ fun r a' r' K' z => by rw [z.1]; exact e _ _ _ _ z.2
  · simp only [via_pure, mean_lawWith_pure]; exact (pure_true y).le

end LargeRobust.Wire.Board
