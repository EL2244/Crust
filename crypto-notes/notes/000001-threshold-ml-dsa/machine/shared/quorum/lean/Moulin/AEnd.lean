import Moulin.ASpec
/-! The last calls in the game and in the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {W : Num → Com} {E : Env} {Ω : Pt → Big} {L u : Lim} {U : Setup} {w : World Lang.Store} {s : Shadow}
  {t t₁ : RWorld K} {b b₁ : BK} {gs : List (Option SP)} {fs : List (Id × File)} {R : Option SP → Lang.Store → Prop}

theorem phase_box {P : SP} {h : Nat} {rp : RProc K} (hI : SInv U P) (hS : ¬ Stuck P) (hp : t.procs[h]? = some rp) (hB : Box U b rp P)
    (hG : Good Ω b) (inp msg : Bytes) : let r := call (opsOf Ω E) U P .phase inp msg
    ∃ t' b', Gives Ω (playR codec L U E (give (cmds U (face P) P.p h .phase inp msg)) t b) ((r.1, t'), b') ∧
      Moves U E Ω t b h P .phase inp msg r t' b' := by
  obtain ⟨H, rfl⟩ := hB.eq_lift
  have d := (alive hS).1
  unfold call
  dsimp only
  rw [if_neg (by rw [d]; nofun)]
  exact box_phase hI d hp hB hG trivial inp msg
/-- The result of the last call x, on a process that started as P. -/
noncomputable def lastRes (U : Setup) (E : Env) (Ω : Pt → Big) (Q : Proc Lang.Store) (P : SP) (inp : Octets) : Res :=
  call (opsOf Ω E) U (after U (opsOf Ω E) P Q.calls) .phase inp.nat []
theorem replyOf_ix {x c} (e : replyOf U s x = some c) : ∃ j, s.ix.getD x.1 none = some j ∧ j.1 = c.1 :=
  let ⟨j, a, z⟩ := Option.bind_eq_some_iff.1 e; ⟨j, a, (cmds_one z (0, 0)).1.symm⟩
theorem one_reply (h : Rel U E W Ω R w s t b gs fs u) {x c} (e : replyOf U s x = some c) (g : Ext b b₁) (gd : Good Ω b₁)
    (st : t₁.procs[c.1]? = t.procs[c.1]?) : ∃ Q P t' b' rp, w.procs[x.1]? = some Q ∧ gs.getD x.1 none = some P ∧
      Gives Ω (playR codec L U E (give [.phase c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2]) t₁ b₁) (((lastRes U E Ω Q P x.2.1).1, t'), b') ∧
      Ext b₁ b' ∧ Good Ω b' ∧ (∀ v, (∀ p a, v ≠ .approved p a) → v ∈ t'.log → v ∈ t₁.log) ∧ c.1 < t₁.procs.length ∧
      t'.procs = t₁.procs.set c.1 rp ∧ Box U b' rp (lastRes U E Ω Q P x.2.1).2.1 := by
  obtain ⟨j, a, z⟩ := Option.bind_eq_some_iff.1 e
  have lt : x.1 < w.procs.length := Nat.lt_of_not_le fun c => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.size.2.1]; exact c)] at a; cases a
  have k := (h.procs x.1 _ (List.getElem?_eq_getElem lt)).2
  split at k
  · rw [k.1] at a; cases a
  next P hP =>
  obtain ⟨y, k1, k⟩ := k
  cases k1.symm.trans a
  obtain ⟨rp, p1, bx⟩ := k.box
  obtain ⟨e1, e2⟩ := cmds_one z (after U (opsOf Ω E) P w.procs[x.1].calls).p
  rw [← e2, e1]
  rw [e1, p1] at st
  suffices ∃ t' b', Gives Ω (playR codec L U E (give (cmds U j.2 (after U (opsOf Ω E) P w.procs[x.1].calls).p j.1 .phase x.2.1.nat [])) t₁ b₁)
      (((lastRes U E Ω w.procs[x.1] P x.2.1).1, t'), b') ∧
      Moves U E Ω t₁ b₁ j.1 (after U (opsOf Ω E) P w.procs[x.1].calls) .phase x.2.1.nat [] (lastRes U E Ω w.procs[x.1] P x.2.1) t' b' by
    obtain ⟨t', b', g1, m⟩ := this
    obtain ⟨rq, q1, q2⟩ := m.procs
    refine ⟨_, P, t', b', rq, List.getElem?_eq_getElem lt, hP, g1, m.ext.1, m.good, fun v n q => ((m.log v n).1 q).resolve_left ?_,
      st_lt_of_get st, q1, q2⟩
    rw [lastRes, phase_log k.inv]; nofun
  by_cases sk : Stuck (after U (opsOf Ω E) P w.procs[x.1].calls)
  · rw [lastRes, stuck_call k.inv sk]
    exact stuck_box k.inv sk st (bx.stay g) gd trivial j.2 (k.face.elim (fun z up => by
      have a := k.inv.fresh (by rw [z] at up; simpa [face] using up)
      exact sk.resolve_right fun c => by rw [a.1] at c; exact nomatch c.2) (·.2)) _ _ _
  · rw [show j.2 = _ from k.face.resolve_right fun z => sk z.1]
    exact phase_box k.inv sk st (bx.stay g) gd _ _
theorem replay_gives (h : Rel U E W Ω R w s t b gs fs u) : ∀ (o : List (Nat × Octets × Octets)) {t₁ b₁}, (o.map (·.1)).Nodup → Ext b b₁ → Good Ω b₁ →
    (∀ x ∈ o, ∀ c, replyOf U s x = some c → t₁.procs[c.1]? = t.procs[c.1]?) →
    ∃ es t' b', Gives Ω (playR codec L U E (replay (o.filterMap (replyOf U s))) t₁ b₁) ((es, t'), b') ∧ Ext b₁ b' ∧
      (∀ v, (∀ p a, v ≠ .approved p a) → v ∈ t'.log → v ∈ t₁.log) ∧ (es.map (·.1)).Nodup ∧
      (∀ n, (∀ x ∈ o, ∀ c, replyOf U s x = some c → c.1 ≠ n) → n ∉ es.map (·.1) ∧ t'.procs[n]? = t₁.procs[n]?) ∧
      ∀ x ∈ o, ∀ c Q P, replyOf U s x = some c → w.procs[x.1]? = some Q → gs.getD x.1 none = some P →
        (c.1, c.2.1, (lastRes U E Ω Q P x.2.1).1.ent) ∈ es ∧ ∃ rp, t'.procs[c.1]? = some rp ∧ Box U b' rp (lastRes U E Ω Q P x.2.1).2.1
  | [], t₁, b₁, _, _, _, _ => ⟨[], t₁, b₁, rfl, .refl _, fun _ _ q => q, .nil, fun _ _ => ⟨nofun, rfl⟩, nofun⟩
  | x :: o, t₁, b₁, nd, g, gd, st => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    cases e : replyOf U s x with
    | none =>
      rw [List.filterMap_cons_none e]
      obtain ⟨es, t', b', a1, a2, a3, a4, a5, a6⟩ := replay_gives h o n2 g gd fun y m => st y (List.mem_cons_of_mem _ m)
      exact ⟨es, t', b', a1, a2, a3, a4, fun n q => a5 n fun y m => q y (List.mem_cons_of_mem _ m),
        List.forall_mem_cons.2 ⟨fun c _ _ z => (nomatch e.symm.trans z), a6⟩⟩
    | some c =>
      rw [List.filterMap_cons_some e]
      have far : ∀ y ∈ o, ∀ d, replyOf U s y = some d → d.1 ≠ c.1 := fun y m d z q => by
        obtain ⟨j, j1, j2⟩ := replyOf_ix e
        obtain ⟨i, i1, i2⟩ := replyOf_ix z
        exact n1 (List.mem_map.2 ⟨y, m, h.inj _ _ _ _ i1 j1 (i2.trans (q.trans j2.symm))⟩)
      obtain ⟨Q, P, t₂, b₂, rp, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := one_reply (L := L) h e g gd (st x List.mem_cons_self c e)
      obtain ⟨es, t', b', a1, a2, a3, a4, a5, a6⟩ := replay_gives h o (t₁ := t₂) n2 (g.trans c4) c5 fun y m d z => by
        rw [c8, List.getElem?_set_ne (far y m d z).symm]; exact st y (List.mem_cons_of_mem _ m) d z
      refine ⟨(c.1, c.2.1, (lastRes U E Ω Q P x.2.1).1.ent) :: es, t', b', st_play_bind c3 (st_play_map a1 _), c4.trans a2,
        fun v n q => c6 v n (a3 v n q), List.nodup_cons.2 ⟨(a5 _ far).1, a4⟩, fun n q => ?_,
        List.forall_mem_cons.2 ⟨fun d Q' P' z z1 z2 => ?_, fun y m d Q' P' z z1 z2 => ?_⟩⟩
      · have ne := q x List.mem_cons_self c e
        obtain ⟨k1, k2⟩ := a5 n fun y m => q y (List.mem_cons_of_mem _ m)
        exact ⟨fun m => (List.mem_cons.1 m).elim (fun z => ne z.symm) k1, by rw [k2, c8, List.getElem?_set_ne ne]⟩
      · cases e.symm.trans z; cases c1.symm.trans z1; cases c2.symm.trans z2
        exact ⟨List.mem_cons_self, rp, by rw [(a5 _ far).2, c8, List.getElem?_set_self c7], c9.stay a2⟩
      · exact ⟨List.mem_cons_of_mem _ (a6 y m d Q' P' z z1 z2).1, (a6 y m d Q' P' z z1 z2).2⟩
theorem borne_of_log {t' : RWorld K} (h : Borne U t) (l : ∀ v, (∀ p a, v ≠ .approved p a) → v ∈ t'.log → v ∈ t.log) : Borne U t' :=
  fun hd rid G o k => by
    have l1 := fun a b c d e => l (.tagged a b c d e) fun _ _ z => nomatch z
    have l2 := fun a b c => l (.failed a b c) fun _ _ z => nomatch z
    have l3 := fun a b c d => l (.started a b c d) fun _ _ z => nomatch z
    obtain ⟨i, m, a1, a2, a3⟩ := h hd rid G ⟨o.1, o.2.imp (fun ⟨r, th, z⟩ => ⟨r, th, fun i m => l1 _ _ _ _ _ (z i m)⟩) fun z i m => l2 _ _ _ (z i m)⟩ k
    exact ⟨i, m, fun _ _ _ _ _ x y => a1 _ _ _ _ _ (l1 _ _ _ _ _ x) (l1 _ _ _ _ _ y), fun _ _ _ x y => a2 _ _ _ (l2 _ _ _ x) (l1 _ _ _ _ _ y),
      fun _ _ _ x y => a3 _ _ _ (l3 _ _ _ _ x) (l3 _ _ _ _ y)⟩
/-- Process, input and replies of a last call. -/
noncomputable def heardOf (O : Lang.Oracle) (code : Entry → Lang.Proc) (w : World Lang.Store) (x : Nat × Octets × Octets) :=
  w.procs[x.1]?.map fun Q => let v := Lang.trace O (code .phase) [Q.store.1, Q.store.2, x.2.1.nat, x.2.2.nat, [], []]
    (Q, x.2.1.nat, if v.any (·.isFault) then [] else replies v)
theorem answers_gives (O : Lang.Oracle) (code : Entry → Lang.Proc) : ∀ o, Gives O (answers (codeMachine code) w o) (o.filterMap (heardOf O code w))
  | [] => rfl
  | x :: o => by
    rw [answers, List.filterMap_cons, heardOf]
    cases w.procs[x.1]? with
    | none => exact answers_gives O code o
    | some Q => exact (Lang.events_gives ..).bind ((answers_gives O code o).map _)
theorem answers_budget {Q σ : Type} (m : Machine Q σ) (w : World σ) {C : Nat} (h : ∀ e s x, Prog.Budget (fun _ => 1) (m.exec e s x) C) :
    ∀ o, Prog.Budget (fun _ => 1) (answers m w o) (C * o.length)
  | [] => trivial
  | x :: o => by
    rw [answers, List.length_cons, Nat.mul_succ, Nat.add_comm]
    cases w.procs[x.1]? with
    | none => exact (answers_budget m w h o).mono (Nat.le_add_left ..)
    | some P => exact (h ..).bind fun _ => Orc.budget_map (answers_budget m w h o) _
theorem replay_budget {c : RCmd K → Nat} {m : Nat} (h : ∀ a b x y z, c (.phase a b x y z) = m) :
    ∀ l, Prog.Budget c (replay l) (m * l.length)
  | [] => trivial
  | _ :: l => ⟨by rw [h, List.length_cons, Nat.mul_succ]; omega, fun _ => by
      rw [h, List.length_cons, Nat.mul_succ, Nat.add_sub_cancel]; exact Orc.budget_map (replay_budget h l) _⟩
end Threshold.Moulin
