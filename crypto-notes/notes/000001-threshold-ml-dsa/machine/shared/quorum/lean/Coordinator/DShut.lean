import Coordinator.DCount
import Coordinator.DLone
/-! At the end the phase is closed at each good process. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {t t' : Pit} {x : Option SP} {q : List Bytes} {c : Bytes}
variable {Lone : Option SP → Prop}

def ShAt (o : Ops) (U : Setup) (s : Sheet) (Lone : Option SP → Prop) (t : Pit) (i : Place) : Prop :=
  if (t.D.partySlot i).ended = true then PhaseOver s (drain o U s i (t.P i) (t.queue i)) else t.D.over = false ∧ Lone (drain o U s i (t.P i) (t.queue i))
theorem sh_snoc : drain o U s i x (q ++ [c]) = (serveS o U s (drain o U s i x q) i c).2 := List.foldl_append
/-- A holder with its last key stays in its third state until it is freed. -/
theorem sh_three (F : Face o U s hon P V) (w : Wf o s t.D) (L : LinkAt o U s P V X t i) (ov : t.D.over = false) (ai : V.act i)
    (kd : keyed t.D (t.D.partySlot i)) (en : (t.D.partySlot i).ended = false) : drain o U s i (t.P i) (t.queue i) = some (V.st i 3) := by
  have q := w.partySlot i (F.a.act i ai).1
  obtain ⟨l1, l2, l3, -⟩ := L.line ov
  have e2 : (t.D.partySlot i).ent 2 ≠ none := (q.keys 0 (by rw [kd.2]; omega)).1
  rw [l3 ai (.inr en), tk_rank3 q e2]
  by_cases op : (t.D.partySlot i).opn = 0
  · rw [l2 op en]; rfl
  obtain ⟨o1, o2, -, -, o3, o4, o6⟩ := q.opn
  have o5 : (t.D.partySlot i).opn = 5 := Classical.byContradiction fun v => by
    obtain c | c | c | c : (t.D.partySlot i).opn = 1 ∨ ((t.D.partySlot i).opn = 2 ∨ (t.D.partySlot i).opn = 3) ∨ (t.D.partySlot i).opn = 4 ∨ (t.D.partySlot i).opn = 6 := by omega
    · exact q.first (.inl e2) (o2 c).1
    · exact (q.chain.2.2.2.2 e2).1 (o3 c)
    · exact e2 (o4 c)
    · rw [(o6 c).2.1] at en; cases en
  rw [l1 op, o5]
  exact check_same F w ai o5
theorem sh_move (F : Face o U s hon P V) (G : FaceD o U s V Lone) (f : Form o s t) (l : Bond o U s hon P V X t) (mv : Moved o U s hon X t t')
    (cm : CalmV o s V t'.D) (kp : t'.kept = true) (hx : i ∈ X) (ai : V.act i) (J : ShAt o U s Lone t i) : ShAt o U s Lone t' i := by
  obtain ⟨hi, hh, -⟩ := F.a.act i ai
  rcases mv with rfl | ⟨u, a, e, hw⟩ | ⟨late, N, lk, e⟩
  · exact J
  · obtain ⟨h', y, -, z, -⟩ := take_eq (o := o) (s := s) (D := t.D) (i := u) (a := a)
    have ov : t'.D.over = t.D.over := by rw [e.D, y]; rfl
    unfold ShAt
    rw [ov]
    by_cases c : i = u
    case neg => rw [(e.other i c).1, (e.other i c).2, e.D, y, put_ne c]; exact J
    subst c
    obtain ⟨c, hq, hw⟩ := hw.resolve_left fun v => v.1 hh
    obtain ⟨-, hp, hk⟩ := hw.resolve_left fun v => v.2.1 hx
    have en : (t'.D.partySlot i).ended = (t.D.partySlot i).ended := by
      by_cases v : t.D.over = true
      · rw [e.D, take_off (.inl v)]
      rw [e.D, y, put_self]
      rcases z with z | ⟨-, z | z⟩
      · rw [z]
      · exact z
      · have := ((l.2 i hi hh).line (Bool.eq_false_iff.2 v)).1 (by omega)
        rw [hq, z.1] at this
        exact absurd ⟨hx, by rw [(List.cons.inj this).1]; rfl, z.2⟩ (hk kp)
    unfold ShAt at J
    rw [hq, drain, List.foldl_cons, hp] at J
    rw [en]
    exact J
  obtain ⟨y0, y, si, -⟩ := act_dialed (s := s) (D := N) lk i
  rw [← e.D.1] at si
  have hq := (e.queue i).trans (if_pos hi)
  have en : (t'.D.partySlot i).ended = (N.partySlot i).ended := by rw [si]
  have gl : t'.D.chalIx = N.chalIx ∧ t'.D.over = N.over := by rw [e.D.1]; exact ⟨rfl, rfl⟩
  unfold ShAt at J ⊢
  rw [en, gl.2, e.D.2.1]
  rcases e.how with ⟨-, v⟩ | ⟨ov, ac⟩
  · rw [v, f.quiet i] at hq
    rw [v, hq.trans (List.append_nil _)]
    exact J
  obtain ⟨wE, gT, -, qE, oE, -, -, aE⟩ := mid_facts (late := late) f.wf f.quiet
  replace oE := oE.trans ov
  have lm := link_mid F f l e ov (cm.mono (gT.trans ((ac.wf F.sheet wE oE).2.trans (e.mid F.sheet f).2.2.2.1)))
  have three := sh_three F wE (lm.2 i hi hh) oE ai
  have key := fun kd => lm.1.key F ai kd
  have nm := (lm.1.partySlot i ai).named
  have tn := ac.turn i hi
  have q0 := qE i
  replace gl := gl.1.trans ac.done.2.1
  rw [← (aE i).1.2.1] at J
  dsimp only at three key nm
  generalize mark s (think o s t.D) late = E at *
  have fr : keyed E (E.partySlot i) → (E.partySlot i).ended = false → ∀ b : Bool, PhaseOver s
      (drain o U s i (t.P i) (t.queue i ++ [11 :: phNo s.I :: E.chalIx :: b.toNat :: encP (E.partySlot i).key])) := fun kd y b => by
    rw [sh_snoc, three kd y, (key kd).1, (key kd).2.2]
    exact G.key i ai (key kd).2.1 b
  generalize N.partySlot i = h' at tn si hq
  cases tn with
  | stay a =>
    rw [q0] at hq
    rw [hq.trans (List.append_nil _)]
    split
    · next v => rwa [if_pos v] at J
    · next v =>
      rw [if_neg v] at J
      exact ⟨Bool.eq_false_iff.2 fun z => (a z).elim v (by rw [nm]; nofun), J.2⟩
  | ring v d =>
    have st := act_two (E.partySlot i)
    dsimp only at hq ⊢
    rw [wk_some (by omega)] at hq
    rw [if_neg d.2.2.2.1] at J ⊢
    rw [hq, sh_snoc]
    refine ⟨v, G.keeps _ i _ J.2 (.inl ?_)⟩
    rcases act_stage (E.partySlot i) with c | c | c | c <;> rw [c.1] <;> rfl
  | ask _ kd _ _ v =>
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    rw [if_pos rfl, hq, show callOf s t'.D i 6 = 11 :: phNo s.I :: E.chalIx :: true.toNat :: encP (E.partySlot i).key by rw [← gl]; unfold callOf; rw [si]; rfl]
    exact fr kd v true
  | give kd _ v =>
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    rw [if_pos rfl, hq, show callOf s t'.D i 7 = 11 :: phNo s.I :: E.chalIx :: false.toNat :: encP (E.partySlot i).key by rw [← gl]; unfold callOf; rw [si]; rfl]
    exact fr kd v false
  | shut _ _ _ v =>
    dsimp only at hq
    rw [wk_some (by omega)] at hq
    rw [if_neg (by rw [v]; nofun)] at J
    rw [if_pos rfl, hq, sh_snoc]
    exact G.six _ i J.2
theorem shut_run (F : Face o U s hon P V) {Lone : Option SP → Prop} (G : FaceD o U s V Lone) (l : List Move) :
    let t := l.foldl (Pit.move o U s hon X) (.start s P); CalmV o s V t.D → t.kept = true → t.D.over = true →
    ∀ i ∈ X, V.act i → PhaseOver s (drain o U s i (t.P i) (t.queue i)) := by
  intro t c kp ov i hx ai
  have st : ShAt o U s Lone (.start s P) i := by
    obtain ⟨hi, -, p, -⟩ := F.a.act i ai
    unfold ShAt
    rw [if_neg nofun, show (Pit.start s P).queue i = [reqB s] from if_pos hi, show (Pit.start s P).P i = _ from p]
    exact ⟨rfl, G.keeps _ i _ (G.start i ai) (.inr rfl)⟩
  have J : ShAt o U s Lone t i := (ride F (ShAt o U s Lone · i) (·.kept = true) (fun _ _ _ k => k)
    (fun _ _ f b mv cm k => sh_move F G f b mv cm k hx ai) l form_start (link_start F) st c kp).2
  unfold ShAt at J
  split at J
  · exact J
  · rw [ov] at J; cases J.1
end Threshold.Moulin.Out
