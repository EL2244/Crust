import Coordinator.DTake2
/-! An answer keeps what is true. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {j k : Nat} {a : Bytes} {late : Bool}

theorem take_bad (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : ¬ hon i ∧ IsBytes a ∨ a = []) :
    True' o s hon V (take o s D i a) := by
  by_cases z : D.over = true ∨ i ∉ s.S ∨ (D.partySlot i).opn = 0 ∨ (D.partySlot i).named = true
  · rw [take_off z]; exact t
  simp only [not_or, Bool.not_eq_true, Classical.not_not] at z
  have ba : IsBytes a := c.elim (·.2) fun e => e ▸ nofun
  refine tk_true F w t (tk_on z.1 z.2.1 rfl z.2.2.1 z.2.2.2) (fun x y => ?_) (fun hi x y => ?_) (tk_bytes (by exact t.bytes i) ba)
  · obtain rfl := c.resolve_left fun e => e.1 (F.a.act i x).2.1
    exact tk_nil y
  · obtain rfl := c.resolve_left fun e => e.1 x
    rw [answer, if_pos rfl]
    split <;> exact t.idle i hi x y
theorem tk_eleven (u : Place) : ((val D (2 + j) (ptP u)).headD 0 :: if h.gave u then term s D i j u else List.replicate 10 0).length = 11 := by
  split <;> simp [term, tab]
/-- A check changes no process. -/
theorem check_same (F : Face o U s hon P V) (w : Wf o s D) (c : V.act i) (op : (D.partySlot i).opn = 5) :
    (serveS o U s (some (V.st i 3)) i (callOf s D i 5)).2 = some (V.st i 3) := by
  have sw := w.partySlot i (F.a.act i c).1
  obtain ⟨a, r, -⟩ := F.b.check i c _ (w.up.2 _ (sw.last.2.2.2.2.2 ((sw.opn.2.2.2.1 (by omega) (by omega)).trans op)).2).1 _
    (tk_eleven (D := D) (h := D.partySlot i) (i := i) (j := (D.partySlot i).chk))
  exact congrArg (·.2) r
section
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : V.act i) (ov : D.over = false)
include F w t c ov
/-- Too few true tags. -/
theorem tk_few (op : (D.partySlot i).opn = 3 + k) (hk : k < 2) (n : (k = 0 → V.L ≠ none) → ¬ 2 * s.f ≤ ((s.peers i).filter fun u =>
    (if (D.partySlot i).gave u then etag s D k u i else zeros 32) = V.et k u i).length) :
    Served o s hon V D i ([], some (V.st i (rank (D.partySlot i)))) := by
  have hi := (F.a.act i c).1
  have e : take o s D i [] = D.put i { D.partySlot i with opn := 0, said := upd (D.partySlot i).said (3 + k - 2) (D.partySlot i).gave } := by
    rw [tk_on ov hi op (by omega) (t.partySlot i c).named, answer, if_pos rfl, if_pos (by omega)]
  intro _
  refine ⟨take_bad F w t (.inr rfl), fun _ => by rw [take_nil.1], by dsimp only; rw [e, put_self], fun y => by omega, fun x k' hk' => ?_⟩
  by_cases z : k' = k
  case neg => exact tk_keep x e hk' (tk_ne _ _ (by omega))
  subst z
  refine fun v => Nat.lt_of_le_of_lt ?_ (Nat.lt_of_not_le (n v))
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun u m y => ?_
  rw [decide_eq_true_eq] at y ⊢
  dsimp only at y
  rw [e, put_self, etag, put_ne (mem_peers.1 m).2, show 3 + k' - 2 = 1 + k' by omega] at y
  dsimp only at y
  rw [tk_upd] at y
  rw [if_pos y.1]; exact y.2
omit F w c ov in
theorem tk_tags (u : Place) : Octs 32 (if (D.partySlot i).gave u then etag s D k u i else zeros 32) := by
  split
  · exact tk_slab ((t.bytes u).2 k) _ _
  · exact tk_zeros _
theorem tk_three (op : (D.partySlot i).opn = 3) : Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i 3)) := by
  have hi := (F.a.act i c).1
  have sw := w.partySlot i hi
  have st := t.partySlot i c
  have l : (D.partySlot i).last = 3 := (sw.opn.2.2.2.1 (by omega) (by omega)).trans op
  have s0 := tk_stage.1 (l ▸ sw.last.2.1)
  have m0 := sw.chain.1 s0
  have e1 := sw.opn.2.2.2.2.1 (.inr op)
  have e2 : (D.partySlot i).ent 2 = none := Classical.byContradiction fun x => (sw.chain.2.2.2.2 x).1 e1
  have c0 := sw.last.2.2.2.1 l
  obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 s0
  have rk : rank (D.partySlot i) = 1 := by rw [rank, if_neg m0, if_pos e1]
  have r := F.a.one i c _ (tk_tags (i := i) (k := 0) t)
  rw [show callOf s D i 3 = 8 :: phNo s.I :: 1 :: echo s D 0 i ((D.partySlot i).sum.getD (zeros 64)) from rfl, echo_eq, tk_val t c0, z, st.sum y z,
    Option.getD_some, rk, r]
  split
  case isFalse n => exact rk ▸ tk_few (k := 0) F w t c ov op (by decide) fun x y => n ⟨x rfl, y⟩
  obtain ⟨a1, a2⟩ := F.a.m2 i c
  have le : (encP (V.ent i 1)).length = 9 * s.n := by rw [length_encP, a1, lenP]; omega
  have e : take o s D i (encP (V.ent i 1) ++ V.tags i 1) = D.put i { D.partySlot i with
      opn := 0, ent := upd (D.partySlot i).ent 1 (some (V.ent i 1)), tags := upd (D.partySlot i).tags 1 (V.tags i 1) } := by
    rw [tk_on ov hi op (by decide) st.named, answer, if_neg (fun x => by
      have := congrArg List.length x; have := F.sheet.n.1; rw [List.length_append, le] at *; simp at *; omega),
      if_neg (by decide), if_neg (by decide), if_pos rfl, List.take_left' le, List.drop_left' le, Hon.valsRead_enc a1]
    exact congrArg _ (if_pos (by rw [List.length_append, le, a2.1]))
  intro _
  refine ⟨tk_true F w t e (fun _ x => ⟨x.named, x.m1, x.sum, fun k p q => ?_, x.keys, x.z, x.pass, x.tick, x.deny⟩) (fun _ _ x => absurd c x)
    ⟨(t.bytes i).1, fun n => ?_⟩, fun _ => ?_, ?_, fun y => by omega, fun f _ hk => tk_keep f e hk rfl⟩
  · dsimp only at q ⊢
    by_cases z : k = 1
    · subst z; rw [tk_upd] at q; exact ⟨(Option.some.inj q).symm, fun _ => tk_upd .., nofun⟩
    · rw [tk_ne _ _ z] at q ⊢; exact x.ent k p q
  · dsimp only [upd]
    split
    · exact a2.2
    · exact (t.bytes i).2 n
  · dsimp only; rw [e, put_self, rank, if_neg (by exact m0), if_neg nofun, if_pos (by exact e2)]
  · dsimp only; rw [e, put_self]
theorem tk_four (op : (D.partySlot i).opn = 4) : Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i 4)) := by
  have hi := (F.a.act i c).1
  have sw := w.partySlot i hi
  have st := t.partySlot i c
  have l : (D.partySlot i).last = 4 := (sw.opn.2.2.2.1 (by omega) (by omega)).trans op
  have e1 := tk_stage.2.1 (l ▸ sw.last.2.1)
  have m0 := sw.chain.1 (sw.chain.2.2.2.1 e1).1
  have e2 := sw.opn.2.2.2.2.2.1 op
  have rk : rank (D.partySlot i) = 2 := by rw [rank, if_neg m0, if_neg e1, if_pos e2]
  have r := F.a.two i c _ sw.lk _ (tk_tags (i := i) (k := 1) t)
  rw [show callOf s D i 4 = 8 :: phNo s.I :: 2 :: (D.partySlot i).lk :: echo s D 1 i [] from rfl, echo_eq, tk_val t (sw.last.2.2.2.2.1 l).1, rk, r]
  split
  case isFalse n => exact rk ▸ tk_few (k := 1) F w t c ov op (by decide) fun _ => n
  obtain ⟨a1, a2, a3⟩ := F.b.m3 i c (D.partySlot i).lk
  have e : take o s D i (V.m3 i (D.partySlot i).lk) = D.put i { D.partySlot i with
      opn := 0, ent := upd (D.partySlot i).ent 2 (some (V.ent i 2)), m3 := V.m3 i (D.partySlot i).lk } := by
    rw [tk_on ov hi op (by decide) st.named, answer, if_neg a2, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, a3]
    exact congrArg _ (if_pos a1)
  intro _
  refine ⟨tk_true F w t e (fun _ x => ⟨x.named, x.m1, x.sum, fun k p q => ?_, x.keys, x.z, x.pass, x.tick, x.deny⟩) (fun _ _ x => absurd c x)
    (t.bytes i), fun _ => ?_, ?_, fun y => by omega, fun f _ hk => tk_keep f e hk rfl⟩
  · dsimp only at q ⊢
    by_cases z : k = 2
    · subst z; rw [tk_upd] at q; exact ⟨(Option.some.inj q).symm, fun y => by omega, fun _ => rfl⟩
    · rw [tk_ne _ _ z] at q; exact ⟨(x.ent k p q).1, (x.ent k p q).2.1, fun y => absurd y z⟩
  · dsimp only; rw [e, put_self, rank, if_neg (by exact m0), if_neg (by exact e1), if_neg nofun]
  · dsimp only; rw [e, put_self]
theorem tk_five (op : (D.partySlot i).opn = 5) : Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i 5)) := by
  have hi := (F.a.act i c).1
  have sw := w.partySlot i hi
  have st := t.partySlot i c
  have l : (D.partySlot i).last = 5 := (sw.opn.2.2.2.1 (by omega) (by omega)).trans op
  have rk := tk_rank3 sw (tk_stage.2.2 (l ▸ sw.last.2.1))
  have kn := (sw.last.2.2.2.2.2 l).2
  have lt := (w.up.2 _ kn).1
  obtain ⟨a, r, ln, v⟩ := F.b.check i c _ lt _ (tk_eleven (D := D) (h := D.partySlot i) (i := i) (j := (D.partySlot i).chk))
  rw [rk, show serveS o U s (some (V.st i 3)) i (callOf s D i 5) = _ from r]
  have e := tk_on (o := o) (a := a) ov hi op (by decide) st.named
  rw [answer, if_neg (fun x => by have := F.sheet.f; rw [x] at ln; simp at ln; omega), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl] at e
  dsimp only at e
  rw [if_neg (not_not_intro ln)] at e
  have g := (take_wf (i := i) (a := a) w).2
  intro cm
  have key : ∀ u, (D.partySlot i).gave u = true → let y := V.g (2 + (D.partySlot i).chk) 0 (ptP u) :: term s (take o s D i a) i (D.partySlot i).chk u
      cut a (32 * s.slot i u) 32 = (if V.ok i (D.partySlot i).chk u y then zeros 32 else V.tk i (D.partySlot i).chk u y) ∧
      V.tk i (D.partySlot i).chk u y ≠ zeros 32 := fun u x => by
    have ga := sw.gave u x
    have en := (ga.2.2.2.2.2 l).1
    have p := v u ga.1
    have q := (cm i c).2.2 _ lt u ga.1 (by rw [g.C _ kn]; exact kn) (by rw [((g.partySlot u).ent _ en).1]; exact en)
    rw [if_pos x, t.val kn] at p
    rw [g.val kn, t.val kn] at q
    exact ⟨by rw [g.term en]; exact p, q⟩
  refine ⟨tk_true F w t e (fun _ x => ?_) (fun _ _ x => absurd c x) (t.bytes i), fun _ => ?_, ?_, fun y => by omega,
    fun f _ hk => tk_keep f e hk (tk_ne _ _ (by omega))⟩
  · rw [← e] at x ⊢
    refine ⟨x.named, x.m1, x.sum, x.ent, x.keys, x.z, fun j u y => ?_, fun j u y => ?_, fun u y => x.deny u ?_⟩
    · dsimp only at y
      by_cases z : j = (D.partySlot i).chk
      · subst z
        rw [tk_upd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at y
        refine y.elim (x.pass _ u) fun y => Classical.byContradiction fun n => ?_
        exact (key u y.1).2 (((key u y.1).1.trans (if_neg n)).symm.trans y.2)
      · rw [tk_ne _ _ z] at y; exact x.pass j u y
    · dsimp only at y ⊢
      by_cases z : j = (D.partySlot i).chk
      · subst z
        rw [tk_upd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at y
        rw [tk_upd]
        rcases y with y | y
        · rw [if_neg fun q => by rw [((sw.gave u q).2.2.2.2.2 l).2 op] at y; cases y]; exact x.tick _ u y
        · have p := (key u y.1).1
          have n := fun n => y.2 (p.trans (if_pos n))
          exact ⟨n, (if_pos y.1).trans (p.trans (if_neg n))⟩
      · rw [tk_ne _ _ (by omega)] at y; rw [tk_ne _ _ z]; exact x.tick j u y
    · dsimp only at y; rwa [tk_ne _ _ (by omega)] at y
  · dsimp only; rw [e, put_self, ← rk]; rfl
  · dsimp only; rw [e, put_self]
theorem tk_six (op : (D.partySlot i).opn = 6) : Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i 6)) := by
  have hi := (F.a.act i c).1
  have sw := w.partySlot i hi
  have st := t.partySlot i c
  have ky := (sw.opn.2.2.2.2.2.2 op).1
  have e2 : (D.partySlot i).ent 2 ≠ none := (sw.keys 0 (by rw [ky.2]; omega)).1
  obtain ⟨g1, g2, g3⟩ := t.key F c ky
  obtain ⟨x, r, -⟩ := F.b.free i c g2 true
  obtain ⟨a1, -, a3⟩ := F.b.encResp i c g2
  obtain ⟨p, q⟩ := Option.ne_none_iff_exists'.1 e2
  rw [tk_rank3 sw e2, show callOf s D i 6 = 11 :: phNo s.I :: D.chalIx :: true.toNat :: encP (D.partySlot i).key from rfl, g1, g3, r, if_pos rfl]
  have e : take o s D i (V.encResp i) = D.put i { D.partySlot i with opn := 0, z := some (V.z i) } := by
    rw [tk_on ov hi op (by decide) st.named, answer, if_neg (fun y => by rw [y] at a1; cases a1), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos ⟨a1, by dsimp only; rw [(st.ent 2 p q).2.2 rfl, g1, (F.b.head i c g2 _).1]⟩, content,
      show ({ D.partySlot i with opn := 0 } : PartySlot).key = _ from g3, g1, a3]
  intro _
  refine ⟨tk_true F w t e (fun _ y => ⟨y.named, y.m1, y.sum, y.ent, y.keys, fun _ z => (Option.some.inj z).symm, y.pass, y.tick, y.deny⟩)
    (fun _ _ y => absurd c y) (t.bytes i), fun y => absurd op y, by dsimp only; rw [e, put_self], fun y => by omega,
    fun f _ hk => tk_keep f e hk rfl⟩
end
/-- **An active holder takes its open call.** -/
theorem served (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : V.act i) (ov : D.over = false) (op : (D.partySlot i).opn ≠ 0) :
    let h := D.partySlot i; let r := serveS o U s (some (V.st i (rank h))) i (callOf s D i h.opn); let E := take o s D i r.1
    CalmV o s V E → True' o s hon V E ∧ (h.opn ≠ 6 → r.2 = some (V.st i (rank (E.partySlot i)))) ∧ (E.partySlot i).late = h.late ∧
      (h.opn = 1 → r.1 ≠ []) ∧ (Few s V D i → Few s V E i) := by
  show Served o s hon V D i (serveS o U s (some (V.st i (rank (D.partySlot i)))) i (callOf s D i (D.partySlot i).opn))
  have := (w.partySlot i (F.a.act i c).1).opn.1
  obtain e | e | e | e | e | e : (D.partySlot i).opn = 1 ∨ (D.partySlot i).opn = 2 ∨ (D.partySlot i).opn = 3 ∨ (D.partySlot i).opn = 4 ∨ (D.partySlot i).opn = 5 ∨
    (D.partySlot i).opn = 6 := by omega
  all_goals rw [e]
  · exact tk_one F w t c ov e
  · exact tk_two F w t c ov e
  · exact tk_three F w t c ov e
  · exact tk_four F w t c ov e
  · exact tk_five F w t c ov e
  · exact tk_six F w t c ov e
end Threshold.Moulin.Out
