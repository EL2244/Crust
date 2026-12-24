import Coordinator.DThink
import Honest.BCut
/-! Seals, lists and keys keep what is true. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes}
attribute [local irreducible] decode valsRead readQ under asm pickSeed evalH

theorem unlock_bytes {x : Bytes} (b : IsBytes (h.m1.getD []) ∧ ∀ k, IsBytes (h.tags k)) (e : unlock o s h i x = some h') :
    IsBytes (h'.m1.getD []) ∧ ∀ k, IsBytes (h'.tags k) := by
  unfold unlock at e
  dsimp only at e
  split at e
  · cases e
  cases e
  split
  · refine ⟨b.1, fun k => ?_⟩
    show IsBytes (upd h.tags 0 _ k)
    unfold upd
    split
    · exact fun y hy => Hon.xor_bytes (fun z hz => b.1 z (List.mem_of_mem_drop hz)) (Hon.octs_take _ _).2 y (List.mem_of_mem_drop hy)
    · exact b.2 k
  · exact b
/-- An honest holder is not named. -/
theorem True'.unnamed (t : True' o s hon V D) (hi : i ∈ s.S) (hh : hon i) : (D.partySlot i).named = false :=
  if c : V.act i then (t.partySlot i c).named else (t.idle i hi hh c).1
/-- Each holder's slot stays, or false holders are named. -/
theorem True'.lift (t : True' o s hon V D) (F : Face o U s hon P V)
    (h1 : ∀ i, D'.partySlot i = D.partySlot i ∨ D'.partySlot i = (D.partySlot i).name ∧ ¬ hon i) (h2 : ∀ k c, D'.C k = some c → c = V.c s k ∧ ∃ i, V.act i)
    (h3 : D'.void = false ∧ (D'.chalIx < 8 → D'.chalIx = V.chalIx)) (h4 : D'.done = true → D'.chalIx < 6 → asm o s D' (V.cz 0) ≠ [] → D'.sig ≠ []) :
    True' o s hon V D' := by
  have e : ∀ i, (D'.partySlot i).ent = (D.partySlot i).ent ∧ (D'.partySlot i).m1 = (D.partySlot i).m1 ∧ (D'.partySlot i).tags = (D.partySlot i).tags := fun i => by
    rcases h1 i with a | ⟨a, -⟩ <;> rw [a] <;> exact ⟨rfl, rfl, rfl⟩
  have z : ∀ i, hon i → D'.partySlot i = D.partySlot i := fun i c => (h1 i).resolve_right fun a => a.2 c
  have e1 : ∀ i j u, term s D' i j u = term s D i j u := fun i j u => by unfold term; rw [(e u).1]
  have e2 : ∀ i u, vtag s D' u i = vtag s D u i := fun i u => by unfold vtag; rw [(e u).2.1]
  refine ⟨fun i c => ?_, fun i a b c => z i b ▸ t.idle i a b c, fun i => by rw [(e i).2.1, (e i).2.2]; exact t.bytes i, h2, h3, h4⟩
  rw [z i (F.a.act i c).2.1]
  have y := t.partySlot i c
  exact ⟨y.named, y.m1, y.sum, y.ent, y.keys, y.z, fun j u a => e1 .. ▸ y.pass j u a, fun j u a => e1 .. ▸ y.tick j u a, fun u a => e2 .. ▸ y.deny u a⟩
theorem good_brand {p : Place → Prop} (c : ∀ i ∈ X, p i → ¬ hon i) (i : Place) :
    (D.brand X p).partySlot i = D.partySlot i ∨ (D.brand X p).partySlot i = (D.partySlot i).name ∧ ¬ hon i := by
  unfold PhaseCoord.brand
  dsimp only
  split
  · next a => exact .inr ⟨rfl, c i a.1 a.2⟩
  · exact .inl rfl
theorem good_put (D : PhaseCoord) (i : Place) : D.put i (D.partySlot i) = D := by
  have : upd D.partySlot i (D.partySlot i) = D.partySlot := funext fun u => by
    unfold upd; split
    · next a => rw [a]
    · rfl
  unfold PhaseCoord.put; rw [this]
/-- The true sum opens the true entry. -/
theorem unlock_true (F : Face o U s hon P V) (c : V.act i) (y : PartySlotTrue s V D i h) (m : h.m1 ≠ none)
    (e : unlock o s h i (V.sk i) = some h') : PartySlotTrue s V D i h' := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 m
  rw [F.a.opens i c h (y.m1 a ha ▸ ha)] at e
  cases e
  refine ⟨y.named, y.m1, fun x a => (Option.some.inj a).symm, fun k v a => ?_, y.keys, y.z, y.pass, y.tick, y.deny⟩
  dsimp only [upd] at a ⊢
  by_cases z : k = 0
  · subst z
    rw [if_pos rfl] at a ⊢
    exact ⟨(Option.some.inj a).symm, fun _ => rfl, nofun⟩
  · rw [if_neg z] at a ⊢; exact y.ent k v a
theorem peel_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hi : i ∈ s.S) (c : CalmV o s V (peel o s D i)) :
    True' o s hon V (peel o s D i) := by
  unfold peel at c ⊢
  dsimp only at c ⊢
  split
  case isFalse => exact t
  next a =>
  rw [if_pos a] at c
  have m : (D.partySlot i).m1 ≠ none := Option.isSome_iff_ne_none.1 a.1
  cases e : unlock o s (D.partySlot i) i (sumU s D i) with
  | none => rw [Option.getD_none, good_put]; exact t
  | some h' =>
    rw [e] at c
    obtain ⟨a1, a2, -, a4, -⟩ := unlock_wf (w.partySlot i hi) a.2.1 m e
    refine t.put F w a1 a2 (fun z => ?_) (fun x z => absurd (t.idle i hi x z).2 m) (unlock_bytes (t.bytes i) e)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 m
    rw [(c i z).1 (sumU s D i) (D.partySlot i) (by rw [put_self]; exact a4) ((t.partySlot i z).m1 v hv ▸ hv) (by rw [e]; nofun)] at e
    exact unlock_true F z (t.partySlot i z) m e
theorem peels_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hX : X ⊆ s.S) (c : CalmV o s V (X.foldl (peel o s) D)) :
    True' o s hon V (X.foldl (peel o s) D) := by
  induction X generalizing D with
  | nil => exact t
  | cons x X ih =>
    have m := hX List.mem_cons_self
    have r : X ⊆ s.S := fun _ a => hX (List.mem_cons_of_mem _ a)
    have w1 := (peel_thinks w m).1.wf
    exact ih w1 (peel_true F w t m (CalmV.mono c (peels_thinks w1 r).1.grow)) r c
theorem good_few (F : Face o U s hon P V) (p : Place → Bool) : ((s.S.filter p).filter fun i => decide (¬ hon i)).length ≤ s.f :=
  Nat.le_trans (List.filter_sublist.filter _).length_le F.few
theorem good_entry (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hk : k < 2 + s.n) (m : i ∈ s.S.filter (has D k ·)) (hh : hon i) :
    V.act i ∧ entry s D k i = V.c s k (ptP i) := by
  obtain ⟨hi, a⟩ := List.mem_filter.1 m
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true a).2
  have z := t.act w hi hh (.inr (.inl ⟨k, by rw [hv]; nofun⟩))
  refine ⟨z, ?_⟩
  unfold entry
  rw [hv, ((t.partySlot i z).ent k v hv).1]
  exact (F.c.on i z).1 k hk
theorem good_some {p : Place → Bool} (F : Face o U s hon P V) (l : s.f < (s.S.filter p).length) : ∃ i ∈ s.S.filter p, hon i :=
  Classical.byContradiction fun n => by
    have := good_few F p
    rw [List.filter_eq_self.2 fun i m => decide_eq_true (show ¬ hon i from fun z => n ⟨i, m, z⟩)] at this
    omega
theorem sift_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hk : k < 2 + s.n) : True' o s hon V (sift s D k) := by
  unfold sift
  dsimp only
  split
  case h_2 => exact t
  next c e =>
  have z : (c = V.c s k ∧ ∃ i, V.act i) ∧ (D.C k ≠ none → D.C k = some c) := by
    cases x : D.C k with
    | some c' => rw [x] at e; cases e; exact ⟨t.C k _ x, fun _ => rfl⟩
    | none =>
      rw [x, Option.none_or] at e
      obtain ⟨i, m, y⟩ := good_some F (decode_count e).1
      exact ⟨⟨decode_true (F.sheet.dp.filter _) e (F.c.poly.1 k) (fun i => decide (¬ hon i)) (by have := good_few F (has D k ·); omega)
        fun i m y => (good_entry F w t hk m (by simpa using y)).2, i, (good_entry F w t hk m y).1⟩, fun a => absurd rfl a⟩
  refine t.lift F (good_brand fun i m a y => a (z.1.1 ▸ (good_entry F w t hk m y).2)) (fun k' c' a => ?_) t.chalIx fun a b y => t.sig a b ?_
  · dsimp only [upd] at a
    split at a
    · next q => cases a; exact q ▸ z.1
    · exact t.C _ _ a
  · have q : upd D.C k (some c) 0 = D.C 0 := by
      unfold upd; split
      · next q => subst q; exact (z.2 (w.known b).1).symm
      · rfl
    unfold asm val at y ⊢
    dsimp only at y ⊢
    rw [q] at y
    exact y
theorem sift_finds (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hk : k < 2 + s.n)
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (c : ∀ i ∈ X, (D.partySlot i).ent k ≠ none) : (sift s D k).C k ≠ none := by
  have e := decode_good (n := s.len k) (e := entry s D k) (F.sheet.dp.filter (has D k ·)) (F.c.poly.1 k) (fun i => decide (¬ hon i))
    (good_few F _) (fun i m y => (good_entry F w t hk m (by simpa using y)).2) hX.1 (fun i m => ⟨List.mem_filter.2 ⟨(hX.2.2 i m).1,
      decide_eq_true ⟨by rw [t.unnamed (hX.2.2 i m).1 (hX.2.2 i m).2]; nofun, Option.isSome_iff_ne_none.2 (c i m)⟩⟩,
      decide_eq_false fun n => n (hX.2.2 i m).2⟩) hX.2.1
  unfold sift
  dsimp only
  split
  · dsimp only [upd]; rw [if_pos rfl]; nofun
  · next x => rw [e] at x; cases y : D.C k <;> rw [y] at x <;> cases x
theorem lead_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (a : D.C 0 ≠ none) : True' o s hon V (lead o s D) := by
  unfold lead
  split
  case isFalse => exact t
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨rfl, i, z⟩ := t.C 0 c hc
  unfold pick
  split
  · next L e =>
    refine t.lift F (fun _ => .inl rfl) t.C t.chalIx fun x b y => t.sig x b ?_
    have p := (w.picks (.inl (w.known b).2.1)).2
    rw [e] at p
    rw [← db_asm (D := D) (D' := { D with picks := flatP L }) rfl rfl p.1.symm]
    exact y
  · next e =>
    rw [show val D 0 0 = V.c s 0 0 by unfold val; rw [hc]; rfl, F.c.picks i z] at e
    exact t.lift F (fun _ => .inl rfl) t.C ⟨t.chalIx.1, fun _ => ((F.c.chalIx i z).1 e).symm⟩ fun _ b => absurd b (show ¬ 7 < 6 by omega)
theorem good_pair (t : True' o s hon V D) (F : Face o U s hon P V) (p : Picked o s D) (c : D.chalIx ≠ 7 ∨ D.picks ≠ []) : V.L ≠ none := fun n => by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 p.1
  obtain ⟨rfl, i, z⟩ := t.C 0 v hv
  have p := p.2
  rw [show val D 0 0 = V.c s 0 0 by unfold val; rw [hv]; rfl, F.c.picks i z, n] at p
  exact c.elim (· p.1) (· p.2)
theorem True'.pair (t : True' o s hon V D) (F : Face o U s hon P V) (w : Wf o s D) (c : D.picks ≠ []) : V.L ≠ none :=
  good_pair t F (w.picks (.inr (.inl c))) (.inr c)
/-- Before the late coin no later entry stands. -/
theorem good_early (w : Wf o s D) (a : Thinks o s D D' (· = 0)) (z : D.C 0 = none) (hi : i ∈ s.S) :
    (D'.partySlot i).ent 1 = none ∧ (D'.partySlot i).ent 2 = none ∧ (D'.partySlot i).last ≠ 3 := by
  have v := w.partySlot i hi
  have e : (D.partySlot i).ent 1 = none := Classical.byContradiction fun y => (v.chain.2.2.2.1 y).2 z
  have l : (D'.partySlot i).last = (D.partySlot i).last := congrArg (·.2.2.1) (a.ctl.2 i)
  rw [a.ent i 1 (by omega), a.ent i 2 (by omega), l]
  exact ⟨e, Classical.byContradiction fun y => (v.chain.2.2.2.2 y).1 e, fun y => v.last.2.2.2.1 y z⟩
end Threshold.Moulin.Out
