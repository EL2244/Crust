import Coordinator.DForm
/-! The records of honest holders follow their processes. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {t t' : Pit} {Q : SP} {x : Option SP} {q : List Bytes} {c : Bytes}

/-- The process after all calls on their way; it lives whichever of them it takes. -/
noncomputable def drain (o : Ops) (U : Setup) (s : Sheet) (i : Place) (x : Option SP) (q : List Bytes) : Option SP :=
  q.foldl (fun x c => (serveS o U s x i c).2) x
def Unhurt (o : Ops) (U : Setup) (s : Sheet) (Q : SP) (i : Place) : List Bytes → Option SP → Prop
  | [], x => Alive U s Q x
  | c :: q, x => Unhurt o U s Q i q x ∧ Unhurt o U s Q i q (serveS o U s x i c).2
structure LinkAt (o : Ops) (U : Setup) (s : Sheet) (P : Place → Option SP) (V : Tru) (X : List Place) (t : Pit) (i : Place) : Prop where
  line : t.D.over = false → ((t.D.partySlot i).opn ≠ 0 → t.queue i = [callOf s t.D i (t.D.partySlot i).opn]) ∧
    ((t.D.partySlot i).opn = 0 → (t.D.partySlot i).ended = false → t.queue i = []) ∧
    (V.act i → (t.D.partySlot i).opn ≠ 0 ∨ (t.D.partySlot i).ended = false → t.P i = some (V.st i (rank (t.D.partySlot i)))) ∧
    (¬ V.act i → (t.D.partySlot i).opn = 1 → t.P i = P i)
  fine : ∀ Q, P i = some Q → UpS U Q → Unhurt o U s Q i (t.queue i) (t.P i)
  crew : t.kept = true → i ∈ X → (t.D.partySlot i).late = false ∧ Few s V t.D i ∧ (V.act i ∨ (t.queue i).head? = some (reqB s) ∧ t.P i = P i)
  back : i ∈ X → (t.D.partySlot i).sent = true → Back s (V.st i 0) V.chalIx (drain o U s i (t.P i) (t.queue i))
def Bond (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop) (P : Place → Option SP) (V : Tru) (X : List Place) (t : Pit) : Prop :=
  True' o s hon V t.D ∧ ∀ i ∈ s.S, hon i → LinkAt o U s P V X t i
theorem Unhurt.alive : ∀ {q : List Bytes}, Unhurt o U s Q i q x → Alive U s Q x
  | [], h => h
  | _ :: _, h => h.1.alive
theorem Unhurt.snoc (e : ∀ x, Alive U s Q x → Alive U s Q (serveS o U s x i c).2) : ∀ {q : List Bytes} {x}, Unhurt o U s Q i q x → Unhurt o U s Q i (q ++ [c]) x
  | [], x, h => ⟨h, e x h⟩
  | _ :: _, _, h => ⟨h.1.snoc e, h.2.snoc e⟩
theorem Few.mono (z : Few s V D i) (w : PartySlotWf s D i (D.partySlot i)) (g : Grow D D') (e : (D'.partySlot i).said = (D.partySlot i).said) : Few s V D' i := fun k hk y => by
  rw [e, List.filter_congr (q := fun u => decide ((D.partySlot i).said (1 + k) u = true ∧ etag s D k u i = V.et k u i)) fun u _ =>
    decide_eq_decide.2 (and_congr_right fun c => by rw [g.etag ((w.said u).2 k hk c).2.1])]
  exact z k hk y
theorem LinkAt.keep (l : LinkAt o U s P V X t u) (hu : u ∈ s.S) (w : Wf o s t.D) (w' : Wf o s t'.D) (g : Grow t.D t'.D)
    (e : let h := t.D.partySlot u; let h' := t'.D.partySlot u; h'.opn = h.opn ∧ h'.ended = h.ended ∧ h'.sent = h.sent ∧ h'.gave = h.gave ∧ h'.lk = h.lk ∧
      h'.chk = h.chk ∧ h'.said = h.said ∧ rank h' = rank h) (p : t'.P u = t.P u ∧ t'.queue u = t.queue u)
    (k : t'.kept = true → t.kept = true ∧ (u ∈ X → (t'.D.partySlot u).late = (t.D.partySlot u).late)) : LinkAt o U s P V X t' u := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  refine ⟨fun v => ?_, ?_, fun a b => ?_, ?_⟩
  · rw [e1, e2, e8, p.1, p.2, text_grow w w' g hu ⟨e4, e5, e6⟩]
    exact l.line (Bool.eq_false_iff.2 fun y => by rw [g.flags.2.1 y] at v; cases v)
  · rw [p.1, p.2]; exact l.fine
  · obtain ⟨x1, x2, x3⟩ := l.crew (k a).1 b
    rw [p.1, p.2, (k a).2 b]
    exact ⟨x1, x2.mono (w.partySlot u hu) g e7, x3⟩
  · rw [e3, p.1, p.2]; exact l.back
theorem opn_act (w : Wf o s D) (tr : True' o s hon V D) (hi : i ∈ s.S) (hh : hon i) (c : 2 ≤ (D.partySlot i).opn) : V.act i := by
  have q := w.partySlot i hi
  by_cases e : (D.partySlot i).opn = 6
  · exact tr.act w hi hh (.inr (.inr (q.opn.2.2.2.2.2.2 e).1))
  have a := q.opn.2.2.2.1 c (by have := q.opn.1; omega)
  refine tr.act w hi hh (.inl ?_)
  by_cases y : (D.partySlot i).last = 2
  · exact q.last.2.2.1 y
  · exact q.chain.1 (db_stage.1 (by have := q.last.2.1; omega))
theorem link_took (F : Face o U s hon P V) (f : Form o s t) (l : Bond o U s hon P V X t) (e : Took o s t t' i a) (hw : How o U s hon X t t' i a)
    (cm : CalmV o s V t'.D) : Bond o U s hon P V X t' := by
  obtain ⟨w, g⟩ := take_wf (i := i) (a := a) f.wf
  obtain ⟨h', y, z, z2, z3⟩ := take_eq (o := o) (s := s) (D := t.D) (i := i) (a := a)
  simp only [Prod.mk.injEq] at z
  have si : t'.D.partySlot i = h' := by rw [e.D, y, put_self]
  have ov : t'.D.over = t.D.over := by rw [e.D, y]; rfl
  rw [← e.D] at w g
  suffices key : True' o s hon V t'.D ∧ (i ∈ s.S → hon i → LinkAt o U s P V X t' i) from ⟨key.1, fun u hu hh => if c : u = i then c ▸ key.2 (c ▸ hu) (c ▸ hh)
    else (l.2 u hu hh).keep hu f.wf w g (by rw [e.D, y, put_ne c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (e.other u c)
      fun k => ⟨e.rest.2.2.2 k, fun _ => by rw [e.D, y, put_ne c]⟩⟩
  rcases hw with hw | ⟨c, hq, hw⟩
  · exact ⟨e.D ▸ take_bad F f.wf l.1 (.inl ⟨hw.1, hw.2.1⟩), fun _ hh => absurd hh hw.1⟩
  have hi : i ∈ s.S := Classical.byContradiction fun v => by rw [f.off i v] at hq; cases hq
  by_cases hh : hon i
  case neg => exact ⟨e.D ▸ take_bad F f.wf l.1 (.inr (hw.resolve_right fun v => hh v.1).1), fun _ v => absurd v hh⟩
  have L := l.2 i hi hh
  have nm := pg_named l.1 hi hh
  have fine : ∀ Q, P i = some Q → UpS U Q → Unhurt o U s Q i (t'.queue i) (t'.P i) := fun Q a1 a2 => by
    have v := L.fine Q a1 a2
    rw [hq] at v
    rcases hw with hw | hw
    · rw [hw.2.2]; exact v.1
    · have := v.2; rw [hw.2.1] at this; exact this
  have back : i ∈ X → (t'.D.partySlot i).sent = true → Back s (V.st i 0) V.chalIx (drain o U s i (t'.P i) (t'.queue i)) := fun a1 a2 => by
    have v := L.back a1 (by rw [← z.2.2.2.2.1, ← si]; exact a2)
    rw [hq, drain, List.foldl_cons, (hw.resolve_left fun v => v.2.1 a1).2.1] at v
    exact v
  have idle : ¬ V.act i → c = reqB s → t.P i = P i → a = [] := fun a1 a2 a3 => hw.elim (·.1) fun v => by
    have := F.a.idle i hi hh a1
    rw [← a2, ← a3, v.2.1] at this
    exact this
  have ac : t'.kept = true → i ∈ X → V.act i := fun a1 a2 => Classical.byContradiction fun v => by
    obtain ⟨b1, b2⟩ := (L.crew (e.rest.2.2.2 a1) a2).2.2.resolve_left v
    rw [hq] at b1
    have b1 : c = reqB s := Option.some.inj b1
    exact (hw.resolve_left fun v => v.2.1 a2).2.2 a1 ⟨a2, by rw [b1]; rfl, idle v b1 b2⟩
  by_cases off : t.D.over = true ∨ (t.D.partySlot i).opn = 0
  · have sm : t'.D = t.D := e.D.trans (take_off (off.imp_right fun v => .inr (.inl v)))
    refine ⟨sm ▸ l.1, fun _ _ => ⟨fun v => ?_, fine, fun a1 a2 => ?_, back⟩⟩
    · rw [sm] at v ⊢
      have op := off.resolve_left (by rw [v]; nofun)
      have en : (t.D.partySlot i).ended ≠ false := fun b => by rw [(L.line v).2.1 op b] at hq; cases hq
      exact ⟨fun b => absurd op b, fun _ b => absurd b en, fun _ b => (b.elim (· op) en).elim, fun _ b => by omega⟩
    · rw [sm]
      exact ⟨(L.crew (e.rest.2.2.2 a1) a2).1, (L.crew (e.rest.2.2.2 a1) a2).2.1, .inl (ac a1 a2)⟩
  have v : t.D.over = false := Bool.eq_false_iff.2 fun v => off (.inl v)
  have op : (t.D.partySlot i).opn ≠ 0 := fun v => off (.inr v)
  obtain ⟨l1, -, l3, l4⟩ := L.line v
  rw [l1 op] at hq
  obtain ⟨hc, hq⟩ := List.cons.inj hq
  have op' : (t'.D.partySlot i).opn = 0 := si ▸ z3 v hi nm
  have line : (V.act i → (t'.D.partySlot i).ended = false → t'.P i = some (V.st i (rank (t'.D.partySlot i)))) →
      (t'.kept = true → i ∈ X → (t'.D.partySlot i).late = false ∧ Few s V t'.D i) → LinkAt o U s P V X t' i := fun b k =>
    ⟨fun _ => ⟨fun y => absurd op' y, fun _ _ => hq.symm, fun y1 y2 => b y1 (y2.resolve_left (· op')), fun _ y => by omega⟩, fine,
      fun a1 a2 => ⟨(k a1 a2).1, (k a1 a2).2, .inl (ac a1 a2)⟩, back⟩
  by_cases ai : V.act i
  case neg =>
    have o1 : (t.D.partySlot i).opn = 1 := Classical.byContradiction fun y => ai (opn_act f.wf l.1 hi hh (by omega))
    exact ⟨e.D ▸ take_bad F f.wf l.1 (.inr (idle ai (by rw [← hc, o1]; rfl) (l4 ai o1))), fun _ _ =>
      line (fun y => absurd y ai) fun a1 a2 => absurd (ac a1 a2) ai⟩
  rcases hw with ⟨rfl, nx, hp⟩ | ⟨-, hp, -⟩
  · exact ⟨e.D ▸ take_bad F f.wf l.1 (.inr rfl), fun _ _ => line (fun _ _ => by rw [hp, e.D, take_nil.1]; exact l3 ai (.inl op)) fun _ y => absurd y nx⟩
  have sv := served F f.wf l.1 ai v op
  dsimp only at sv
  rw [← l3 ai (.inl op), hc, hp, ← e.D] at sv
  obtain ⟨s1, s2, s3, -, s5⟩ := sv cm
  refine ⟨s1, fun _ _ => line (fun _ y => s2 fun o6 => ?_) fun a1 a2 => ?_⟩
  · rw [((g.partySlot i).flags.2.2 ((f.wf.partySlot i hi).opn.2.2.2.2.2.2 o6).2.1).1] at y; cases y
  · exact ⟨s3.trans (L.crew (e.rest.2.2.2 a1) a2).1, s5 (L.crew (e.rest.2.2.2 a1) a2).2.1⟩
theorem link_start (F : Face o U s hon P V) : Bond o U s hon P V X (.start s P) := by
  refine ⟨true_init, fun i hi hh => ?_⟩
  have q : (Pit.start s P).queue i = [reqB s] := if_pos hi
  refine ⟨fun _ => ⟨fun _ => q, nofun, fun a _ => (F.a.act i a).2.2.1, fun _ _ => rfl⟩, fun Q a b => ?_,
    fun _ _ => ⟨rfl, fun k _ _ => ?_, .inr ⟨by rw [q]; rfl, rfl⟩⟩, nofun⟩
  · have v : Alive U s Q ((Pit.start s P).P i) := by show Alive U s Q (P i); rw [a]; exact F.a.up i hi Q hh a b
    rw [q]
    exact ⟨v, F.b.soft Q _ i _ v (.inr (.inl rfl))⟩
  · rw [List.filter_eq_nil_iff.2 fun u _ y => nomatch (of_decide_eq_true y).1]
    have := F.sheet.f.1
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (by omega)
end Threshold.Moulin.Out
