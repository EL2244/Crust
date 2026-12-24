import Coordinator.DGood
import Coordinator.DTake1
import Honest.BRead
/-! An answer: the frame, bytes, and the first two calls. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {j k : Nat} {a : Bytes} {late : Bool}

theorem tk_upd {α β : Type} [DecidableEq α] (g : α → β) (x : α) (y : β) : upd g x y x = y := if_pos rfl
theorem tk_ne {α β : Type} [DecidableEq α] (g : α → β) {x z : α} (y : β) (n : z ≠ x) : upd g x y z = g z := if_neg n
theorem tk_on (ov : D.over = false) (hi : i ∈ s.S) (op : (D.partySlot i).opn = k) (k0 : k ≠ 0) (nm : (D.partySlot i).named = false) :
    take o s D i a = D.put i (answer o s D { D.partySlot i with opn := 0 } i k a) := by
  subst op
  unfold take
  exact if_neg (by simp [ov, hi, k0, nm])
theorem tk_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (e : take o s D i a = D.put i h')
    (h3 : V.act i → PartySlotTrue s V (D.put i h') i (D.partySlot i) → PartySlotTrue s V (D.put i h') i h')
    (h4 : i ∈ s.S → hon i → ¬ V.act i → h'.named = false ∧ h'.m1 = none)
    (h5 : IsBytes (h'.m1.getD []) ∧ ∀ k, IsBytes (h'.tags k)) : True' o s hon V (take o s D i a) := by
  have g := (take_wf (i := i) (a := a) w).2
  rw [e] at g ⊢
  have m := fun u (c : V.act u) => (t.partySlot u c).mono (w.partySlot u (F.a.act u c).1) g
  refine ⟨fun u c => ?_, fun u hu x y => ?_, fun u => ?_, t.C, t.chalIx, t.sig⟩ <;> by_cases z : u = i
  · subst z; rw [put_self]; exact h3 c (m u c)
  · rw [put_ne z]; exact m u c
  · subst z; rw [put_self]; exact h4 hu x y
  · rw [put_ne z]; exact t.idle u hu x y
  · subst z; rw [put_self]; exact h5
  · rw [put_ne z]; exact t.bytes u
theorem tk_bytes (b : IsBytes (h.m1.getD []) ∧ ∀ k, IsBytes (h.tags k)) (ba : IsBytes a) :
    IsBytes ((answer o s D h i k a).m1.getD []) ∧ ∀ n, IsBytes ((answer o s D h i k a).tags n) := by
  unfold answer
  dsimp only
  split
  · split <;> exact b
  split
  · split
    · exact ⟨ba, b.2⟩
    · exact b
  split
  · unfold unsealed
    dsimp only
    split
    · exact b
    split
    · exact b
    split
    · exact b
    split
    · split <;> exact b
    · generalize e : unlock o s _ i _ = y
      cases y with
      | none => exact b
      | some y => exact unlock_bytes (by exact b) e
  split
  · split
    · split
      · refine ⟨b.1, fun n => ?_⟩
        dsimp only [upd]
        split
        · exact fun x m => ba x (List.mem_of_mem_drop m)
        · exact b.2 n
      · exact b
    · exact b
  split
  · split
    · split <;> exact b
    · exact b
  split
  · split <;> exact b
  split
  · unfold content
    split <;> exact b
  · exact b
/-- The empty answer. -/
theorem tk_nil (t : PartySlotTrue s V D' i h) : PartySlotTrue s V D' i (answer o s D { h with opn := 0 } i k []) := by
  unfold answer
  dsimp only
  rw [if_pos rfl]
  split
  · next c =>
    refine ⟨t.named, t.m1, t.sum, t.ent, t.keys, t.z, t.pass, fun j u x => t.tick j u ?_, fun u x => t.deny u ?_⟩
    · dsimp only at x; rwa [tk_ne _ _ (by omega)] at x
    · dsimp only at x; rwa [tk_ne _ _ (by omega)] at x
  · exact ⟨t.named, t.m1, t.sum, t.ent, t.keys, t.z, t.pass, t.tick, t.deny⟩
theorem tk_slab {b : Bytes} (hb : IsBytes b) (x n : Nat) : Octs n (slab b x n) := by
  refine ⟨by simp [slab, tab], fun y m => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 m
  rw [List.getD_eq_getElem?_getD]
  cases e : b[x + t]? with
  | none => exact Nat.zero_lt_succ _
  | some z => exact hb z (List.mem_of_getElem? e)
theorem tk_zeros (n : Nat) : Octs n (zeros n) := ⟨List.length_replicate, fun y m => by rw [List.eq_of_mem_replicate m]; decide⟩
theorem tk_stage : (3 ≤ stage h → h.sum ≠ none) ∧ (4 ≤ stage h → h.ent 1 ≠ none) ∧ (5 ≤ stage h → h.ent 2 ≠ none) := by
  unfold stage
  split
  · omega
  split
  · exact ⟨fun _ => ‹_›, by omega, by omega⟩
  split
  · exact ⟨fun _ => ‹_›, fun _ => ‹_›, by omega⟩
  · exact ⟨fun _ => ‹_›, fun _ => ‹_›, fun _ => ‹_›⟩
theorem tk_rank3 (w : PartySlotWf s D i h) (c : h.ent 2 ≠ none) : rank h = 3 := by
  have a := (w.chain.2.2.2.2 c).1
  unfold rank
  rw [if_neg (w.chain.1 (w.chain.2.2.2.1 a).1), if_neg a, if_neg c]
theorem tk_val (t : True' o s hon V D) (c : D.C k ≠ none) : val D k = V.c s k := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 c
  funext y
  rw [val, e, (t.C k x e).1]; rfl
theorem tk_keep (f : Few s V D i) (e : take o s D i a = D.put i h') (hk : k < 2) (x : h'.said (1 + k) = (D.partySlot i).said (1 + k))
    (y : k = 0 → V.L ≠ none) :
    ((s.peers i).filter fun u => ((take o s D i a).partySlot i).said (1 + k) u = true ∧ etag s (take o s D i a) k u i = V.et k u i).length < 2 * s.f := by
  rw [e, put_self, x, List.filter_congr (q := fun u => (D.partySlot i).said (1 + k) u = true ∧ etag s D k u i = V.et k u i) fun u m => by
    rw [etag, put_ne (mem_peers.1 m).2]; rfl]
  exact f k hk y

/-- What served claims, for the answer a and the state x. -/
def Served (o : Ops) (s : Sheet) (hon : Place → Prop) (V : Tru) (D : PhaseCoord) (i : Place) (r : Bytes × Option SP) : Prop :=
  let h := D.partySlot i; let E := take o s D i r.1
  CalmV o s V E → True' o s hon V E ∧ (h.opn ≠ 6 → r.2 = some (V.st i (rank (E.partySlot i)))) ∧ (E.partySlot i).late = h.late ∧
    (h.opn = 1 → r.1 ≠ []) ∧ (Few s V D i → Few s V E i)
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : V.act i) (ov : D.over = false)
include F w t c ov
theorem tk_one (op : (D.partySlot i).opn = 1) : Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i 1)) := by
  have hi := (F.a.act i c).1
  have sw := w.partySlot i hi
  have m0 := (sw.opn.2.1 op).1
  have e1 : (D.partySlot i).ent 1 = none := Classical.byContradiction fun x => sw.chain.1 (sw.chain.2.2.2.1 x).1 m0
  have oc := (F.a.m1 i c).1
  have ne : V.m1 i ≠ [] := fun x => by have := oc.1; rw [x] at this; cases this
  rw [show rank (D.partySlot i) = 0 from if_pos m0, show callOf s D i 1 = reqB s from rfl, F.a.req i c]
  have e : take o s D i (V.m1 i) = D.put i { D.partySlot i with opn := 0, m1 := some (V.m1 i) } := by
    rw [tk_on ov hi op (by decide) (t.partySlot i c).named, answer, if_neg ne, if_pos rfl, if_pos oc.1]
  intro _
  refine ⟨tk_true F w t e (fun _ x => ⟨x.named, fun _ y => (Option.some.inj y).symm, x.sum, x.ent, x.keys, x.z, x.pass, x.tick, x.deny⟩)
    (fun _ _ x => absurd c x) ⟨oc.2, (t.bytes i).2⟩, fun _ => ?_, ?_, fun _ => ne, fun f _ hk => tk_keep f e hk rfl⟩
  · dsimp only; rw [e, put_self, rank, if_neg nofun, if_pos (by exact e1)]
  · dsimp only; rw [e, put_self]
theorem tk_two (op : (D.partySlot i).opn = 2) : Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i 2)) := by
  have hi := (F.a.act i c).1
  have sw := w.partySlot i hi
  have st := t.partySlot i c
  have l2 : (D.partySlot i).last = 2 := (sw.opn.2.2.2.1 (by omega) (by omega)).trans op
  have m0 := sw.last.2.2.1 l2
  have e1 := sw.opn.2.2.2.2.1 (.inl op)
  obtain ⟨a, r, v, x⟩ := F.a.unseal i c (fun u => if (D.partySlot i).gave u then vtag s D u i else zeros 64) fun u => by
    split
    · simp [vtag, slab, tab]
    · exact List.length_replicate
  rw [show rank (D.partySlot i) = 1 by rw [rank, if_neg m0, if_pos e1], show serveS o U s (some (V.st i 1)) i (callOf s D i 2) = _ from r]
  generalize hh : ({ D.partySlot i with
    opn := 0, said := upd (D.partySlot i).said 0 fun j => (D.partySlot i).said 0 j || ((D.partySlot i).gave j && decide (j ∉ inMask a 0)) } : PartySlot) = h1
  have ln : a.length = 16 ∨ a.length = 80 := by split at x <;> omega
  have m1 : h1.m1 = some (V.m1 i) := by
    obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 m0
    rw [← hh, ← st.m1 y z]; exact z
  have u1 := F.a.opens i c h1 m1
  have e : ∃ h2, take o s D i a = D.put i h2 ∧ (h2 = h1 ∨
      h2 = { h1 with sum := some (V.sk i), ent := upd h1.ent 0 (some (V.ent i 0)), tags := upd h1.tags 0 (V.tags i 0) }) := by
    refine ⟨_, tk_on ov hi op (by decide) st.named, ?_⟩
    rw [answer, if_neg (fun y => by rw [y] at ln; simp at ln), if_neg (by decide), if_pos rfl, unsealed]
    dsimp only
    have wd : a.length = 80 ↔ s.Wide i (· ∈ inMask a 0) := by
      split at x
      · next y => exact ⟨fun _ => y, fun _ => x.1⟩
      · next y => exact ⟨fun _ => by omega, fun z => absurd z y⟩
    have sm : (∀ j ∈ s.bound i, j ∈ inMask a 0 ∧ (D.partySlot i).gave j = true) → V.sk i = sumU s D i := fun y => by
      rw [(F.a.m1 i c).2.1, sumU]
      refine congrArg sumOf (List.map_congr_left fun u m => ?_)
      have := ((v u).1 (y u m).1).2
      rw [if_pos (y u m).2] at this
      exact this.symm
    rw [hh, if_neg (not_not_intro ⟨ln, fun u y => ((v u).1 y).1, wd⟩)]
    split
    · exact .inl rfl
    have d : a.drop 16 = V.sk i := by split at x; exact x.2; omega
    rw [d, if_neg fun y => y.2 (sm y.1)]
    split
    · next y z => rw [if_pos (st.sum y z).symm]; exact .inl rfl
    · rw [u1]; exact .inr rfl
  obtain ⟨h2, e, k2⟩ := e
  have g := (take_wf (i := i) (a := a) w).2
  rw [e] at g
  have s1 : PartySlotTrue s V (D.put i h2) i (D.partySlot i) → PartySlotTrue s V (D.put i h2) i h1 := fun x => by
    subst hh
    refine ⟨x.named, x.m1, x.sum, x.ent, x.keys, x.z, x.pass, fun j u y => x.tick j u ?_, fun u y => ?_⟩
    · dsimp only at y; rwa [tk_ne _ _ (by omega)] at y
    · dsimp only at y
      rw [tk_upd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at y
      refine y.elim (x.deny u) fun y z => y.2 ((v u).2 ⟨(sw.gave u y.1).1, ?_⟩)
      rw [if_pos y.1, ← z, g.vtag ((sw.gave u y.1).2.2.1 l2)]
  have b1 : IsBytes (h1.m1.getD []) ∧ ∀ k, IsBytes (h1.tags k) := hh ▸ t.bytes i
  have f : h2.m1 = (D.partySlot i).m1 ∧ h2.ent 1 = (D.partySlot i).ent 1 ∧ h2.late = (D.partySlot i).late ∧ h2.said = h1.said := by
    subst hh
    rcases k2 with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  intro _
  refine ⟨tk_true F w t e (fun _ x => ?_) (fun _ _ x => absurd c x) ?_, fun _ => ?_, ?_, fun y => by omega,
    fun x k hk => tk_keep x e hk ?_⟩
  · have y := s1 x
    rcases k2 with z | z
    · exact z.symm ▸ (z ▸ y)
    · generalize D.put i h2 = E at y ⊢
      subst z
      refine ⟨y.named, y.m1, fun _ q => (Option.some.inj q).symm, fun k p q => ?_, y.keys, y.z, y.pass, y.tick, y.deny⟩
      dsimp only at q ⊢
      by_cases z : k = 0
      · subst z; rw [tk_upd] at q; exact ⟨(Option.some.inj q).symm, fun _ => tk_upd .., nofun⟩
      · rw [tk_ne _ _ z] at q ⊢; exact y.ent k p q
  · rcases k2 with z | z
    · exact z ▸ b1
    · exact z ▸ unlock_bytes b1 u1
  · dsimp only; rw [e, put_self, rank, f.1, f.2.1, if_neg m0, if_pos e1]
  · dsimp only; rw [e, put_self, f.2.2.1]
  · rw [f.2.2.2, ← hh]; exact tk_ne _ _ (by omega)
end Threshold.Moulin.Out
