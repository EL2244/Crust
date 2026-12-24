import Pingo.Game.Wire.Step.RevealEnter
import Pingo.Game.Wire.Step.RevealExpose
import Pingo.Game.Wire.Tables
import Pingo.Game.Wire.Real

/-! # Pingo: an active signer replies -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ}

/-- The cover that the table gives for the gate from place `p` to the signer. -/
def Job.coverOn (J : Job Γ) (g : Table Γ) (T : Tapes Γ) (p : Place Γ) : Sd :=
  g (.other (.cover J.ct (J.Y.S p) (J.Y.S J.j) (T {J.Y.S p, J.Y.S J.j} (.gate J.ct (J.Y.S p) (J.Y.S J.j)))))
/-- The call that sends the reply. -/
@[simp] def Job.replies (J : Job Γ) (t : Touch Γ) : Prop := ∃ x, t = .call (.reply J.ct J.j x)

/-- The covers of gates from corrupt signers are read and hashed. -/
theorem Job.covers_known (hc : Calls) (hu : Unmoved) (H : X.Held h s L) :
    X.Tri ((List.finRange _).mapM fun p => if J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p ∧ J.Y.S p ∈ X.C then do
        M.other X.C X.p.key X.part (.cover J.ct (J.Y.S p) (J.Y.S J.j)
          (← M.inner X.C X.p.key X.part (.read {J.Y.S p, J.Y.S J.j} (.gate J.ct (J.Y.S p) (J.Y.S J.j))))) else pure 0) s L
      fun u s' L' => u.sum = (∑ p, if J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p ∧ J.Y.S p ∈ X.C then
        J.coverOn X.g s.truth.tapes p else 0) ∧ X.Held h s' L' ∧ Quiet X.C s L s' L' := by
  refine Ctx.Tri.mapM (fun l u s' L' => u = l.map (fun p => if J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p ∧ J.Y.S p ∈ X.C then
    J.coverOn X.g s.truth.tapes p else 0) ∧ X.Held h s' L' ∧ Quiet X.C s L s' L') ⟨rfl, H, .refl⟩ ?_ ?_
    fun p => by split; exacts [Steady.seq (Steady.inner ..) fun _ => Steady.other .., Steady.pure _]
  · rintro l p - u s₁ L₁ - - ⟨rfl, H₁, q₁⟩
    split_ifs with c
    · have ok : ¬ Disjoint {J.Y.S p, J.Y.S J.j} X.C := not_disjoint_iff.2 ⟨_, mem_insert_self _ _, c.2.2⟩
      have q := Quiet.tried (C := X.C) (s := s₁) (L := L₁) (x := .read {J.Y.S p, J.Y.S J.j} (.gate J.ct (J.Y.S p) (J.Y.S J.j)))
        (s₁.truth.tapes {J.Y.S p, J.Y.S J.j} (.gate J.ct (J.Y.S p) (J.Y.S J.j))) trivial (fun _ _ e => by cases e; exact ok) s₁.truth.bad
      refine .bind (.inner_sure ok trivial rfl (.other hc hu ⟨H₁.fine, H₁.tabs.quiet q rfl fun _ => .inl,
        (hu Γ X _ _ _ _ h q).1 H₁.names⟩ (.inr ?_) fun s₂ L₂ H₂ q₂ _ => ⟨?_, H₂, q₁.trans (q.trans q₂)⟩)) fun _ => Steady.other ..
      · rintro ⟨_, -, _, _, -, -, n, -⟩; exact n c.2.2
      · rw [List.map_append, List.map_singleton, if_pos c, q₁.tapes]; rfl
    · exact .pure ⟨by rw [List.map_append, List.map_singleton, if_neg c], H₁, q₁⟩
  · rintro u s₁ L₁ - ⟨rfl, H₁, q₁⟩
    exact ⟨by rw [Fin.sum_univ_def], H₁, q₁⟩

/-- The true game adds the covers of gates from honest signers, and mints those that are new. -/
theorem Job.covers_honest (fine : ¬ s.truth.bad) (T : Tabs X.g X.C X.p.key s L) (hj : J.Y.S J.j ∉ X.C)
    (pl : s.ledger.place J.ct = some (J.pid, J.b, J.Y)) (known : Sd) :
    X.Tri (M.truth X.C X.p.key X.part s.ledger (.reply J.ct J.j known)) s L fun v s' L' =>
      v = s.truth.sd J.pid J.b J.j + known + (∑ p, if J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p ∧ J.Y.S p ∉ X.C then
        J.coverOn X.g s.truth.tapes p else 0) ∧ L <:+ L' ∧ Tabs X.g X.C X.p.key s' L' ∧
      ∃ f, s' = { s with truth := { s.truth with cover := f } } ∧
        ∀ c p p', f c p p' = s.truth.cover c p p' ∨ s.truth.cover c p p' = none ∧ c = J.ct ∧ p' = J.j := by
  rw [M.truth, pl]
  refine .get_seq (.foldlM (fun l v s' L' => v = s.truth.sd J.pid J.b J.j + known + (l.map fun p =>
    if J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p ∧ J.Y.S p ∉ X.C then J.coverOn X.g s.truth.tapes p else 0).sum ∧ L <:+ L' ∧
      Tabs X.g X.C X.p.key s' L' ∧ ∃ f, s' = { s with truth := { s.truth with cover := f } } ∧
        ∀ c p p', f c p p' = s.truth.cover c p p' ∨ s.truth.cover c p p' = none ∧ c = J.ct ∧ p' = J.j)
    ⟨by simp, List.suffix_rfl, T, _, rfl, fun _ _ _ => .inl rfl⟩ ?_ ?_)
  · rintro l p - v _ L₁ - ⟨rfl, r, T₁, f, rfl, k⟩
    split_ifs with c
    · obtain ⟨f', L₂, e, r', T₂, -, k'⟩ := covering_run (u := J.coverOn X.g s.truth.tapes p) (by exact fine) T₁ pl c.2.2 hj c.2.1 c.1 rfl
      refine .map (.sure e ⟨?_, r.trans r', T₂, f', rfl, fun a i i' => ?_⟩)
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_pos c, add_assoc _ (List.sum _)]
      · rcases k' a i i' with q | ⟨q, q'⟩
        · exact (k a i i').imp_left q.trans
        · cases q'
          exact .inr ⟨(k _ _ _).elim (fun e => e.symm.trans q) (·.1), rfl, rfl⟩
    · exact .pure ⟨by rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, if_neg c, add_zero], r, T₁, f, rfl, k⟩
  · rintro v s₁ L₁ ⟨rfl, r⟩
    exact ⟨by rw [Fin.sum_univ_def], r⟩

/-- The reply is sent. All states but that of the signer stay shut. -/
theorem Job.sends (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) (active : Γ.Active J.b J.j)
    (B : Bound s J.Y J.j J.pid J.b J.ct) (tw : Twisted s L J.Y J.j J.pid J.tr J.b) (new : ∀ x, ¬ s.ledger.Has (.reply J.ct J.j x))
    {sum} (gs : L.Gave (.sum J.pid J.b sum) J.d) (own : ∀ a, Γ.seat J.j J.b a = J.j → J.cm a = s.book.cm J.pid J.b J.j) (known : Sd) :
    X.Tri (M.inner X.C X.p.key X.part (.reply J.ct J.j known)) s L fun v s' L' =>
      v = s.truth.sd J.pid J.b J.j + known + (∑ p, if J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p ∧ J.Y.S p ∉ X.C then
        J.coverOn X.g s.truth.tapes p else 0) ∧
      ∀ t, t = { s' with book := { s'.book with replied := fun c l => s'.book.replied c l ∨ (c, l) = (J.ct, J.j) } } →
        X.Held h t L' ∧ ShutBut X.C t J.ct J.j ∧ Change X.C J.replies s L h t L' h := by
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.reply J.ct J.j known) :=
    ⟨new, B.2, _, B.1, active, fun k hk => let ⟨_, e, _⟩ := tw.2 k hk; by simp [e], tw.1⟩
  refine .inner ok ((J.covers_honest H.fine H.tabs (K.honest H) B.1 known).mono ?_)
  rintro v _ L' ⟨e, r, T, f, rfl, k⟩
  refine ⟨e, fun t ht => ?_⟩
  have c₁ : Change X.C J.replies s L h { s with ledger := ⟨.reply J.ct J.j known, v⟩ :: s.ledger, truth := { s.truth with cover := f } } L' h :=
    .push v H.lawful ok ⟨rfl, rfl, fun _ _ _ _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl,
      fun c p p' => (k c p p').imp_right fun ⟨a, e, e'⟩ => ⟨a, .inr ⟨known, by rw [e, e']⟩⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl,
      fun _ => .inl⟩ (.inr ⟨_, rfl⟩) r
  have c : Change X.C J.replies s L h t L' h := ht ▸ c₁.trans (.book c₁.lawful
    (replied := fun c l => ⟨.inl, Or.imp_right fun e => ⟨known, known, by cases e; rfl⟩⟩))
  have pl : t.ledger.place J.ct = some (J.pid, J.b, J.Y) := (B.frame c).1
  refine ⟨⟨ht ▸ H.fine, ?_, H.names.frame c (about := ?_) (replied := ?_)⟩, fun a l ne q g => ?_, c⟩
  · exact ((T.on_unread (s' := { s with ledger := ⟨.reply J.ct J.j known, v⟩ :: s.ledger, truth := { s.truth with cover := f } })
      (x := .reply J.ct J.j known) trivial rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl).alike (by rw [ht]) (by rw [ht]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [ht]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [ht]))
  · rintro _ ⟨x, ⟨⟩⟩ - y hy
    simp only [Ledger.about, pl, Option.map_some, Option.mem_def, Option.some.injEq] at hy
    exact hy ▸ K.owner
  · rintro _ _ _ ⟨x, ⟨⟩⟩ -
    refine ⟨iff_of_true (ht ▸ .inr rfl) ⟨known, ht ▸ ⟨v, List.mem_cons_self⟩⟩, fun _ y hy => ?_⟩
    cases pl.symm.trans hy
    exact ⟨_, _, _, _, _, K.content.mono r, gs.mono r, ht ▸ own⟩
  · refine (c.opened a l).1 (S a l (((c.replied a l).2 q).resolve_right ?_) fun y hy kp p hp ac => ?_)
    · rintro ⟨_, _, e⟩; cases e; exact ne rfl
    · exact ((c.gated a p l).2 (g y (c.legal.place_later c.suffix hy) kp p hp ac)).resolve_right (by simp)

/-- **The reply of an active signer**, on both sides. -/
theorem Job.reply (hc : Calls) (hu : Unmoved) (K : J.Known X h s L) (H : X.Held h s L) (S : Shut X.C s) (active : Γ.Active J.b J.j)
    (free : Unbound s J.Y J.j J.pid J.b) (tw : Twisted s L J.Y J.j J.pid J.tr J.b) {sum} (gs : L.Gave (.sum J.pid J.b sum) J.d)
    (own : ∀ a, Γ.seat J.j J.b a = J.j → J.cm a = s.book.cm J.pid J.b J.j) {y} {x : Pool Γ} {m} (hx : x.pid = J.pid)
    {v : Vault Γ} {w : Ideal Γ} (tapes : w.tapes = s.truth.tapes) (sd : v.sd J.b = s.truth.sd J.pid J.b J.j) :
    X.Runs J.Y J.j y (.ready x m J.tr) J.msg (act (.reply J.ct J.b)) v w s L
      fun _ v' w' s' L' => v' = v ∧ w' = w ∧ X.Held h s' L' ∧ Shut X.C s' ∧ Change X.C J.all s L h s' L' h ∧
        Bound s' J.Y J.j J.pid J.b J.ct ∧ s'.book.replied J.ct J.j := by
  refine Ctx.Runs.act_sure (X.real_reply J.Y J.j w _ _ v J.ct J.b) ?_
  rw [M.vault, hx]
  refine .seq (Job.enter K H S) ?_ fun _ => .seq (.maps (fun p => by
    split; exacts [Steady.seq (Steady.inner ..) fun _ => Steady.other .., Steady.pure _]) _) fun _ =>
      .seq (.inner ..) fun _ => .seq (.change _) fun _ => .seq (.expose ..) fun _ => .pure _
  rintro - s₁ L₁ ⟨H₁, S₁, c₁, B₁⟩
  refine .seq (J.covers_known hc hu H₁) ?_ fun _ => .seq (.inner ..) fun _ => .seq (.change _) fun _ => .seq (.expose ..) fun _ => .pure _
  rintro u s₂ L₂ ⟨eu, H₂, q⟩
  have c₂ := c₁.trans (.quiet q H₁.lawful)
  have B₂ := B₁.frame (Change.quiet (V := J.enters) (h := h) q H₁.lawful)
  have K₂ := K.frame c₂ fun _ => .inl
  have new x (e : s₂.ledger.Has (.reply J.ct J.j x)) : False := by
    obtain ⟨b, y, p, -⟩ := H.legal.backed (c₂.old e (by simp))
    cases (c₂.legal.place_later c₂.suffix p).symm.trans B₂.1
    exact free _ p b
  refine .seq (Job.sends K₂ H₂ ((hu Γ X _ _ _ _ h q).2.1 S₁) active B₂ (tw.frame c₂) new (gs.mono c₂.record)
    (fun a e => (own a e).trans ((c₂.cm ..).resolve_right (by simp)).symm) u.sum) ?_
    fun _ => .seq (.change _) fun _ => .seq (.expose ..) fun _ => .pure _
  rintro r s₃ L₃ ⟨er, k⟩
  obtain ⟨H₃, S₃, c₃⟩ := k _ rfl
  have r₃ (t) (e : J.replies t) : J.all t := .inr (.inr (.inl e))
  refine .change_seq (.seq (Job.expose hc hu (K₂.frame c₃ r₃) H₃ (B₂.frame c₃).1 S₃) ?_ fun _ => .pure _)
  rintro - s₄ L₄ ⟨H₄, S₄, c₄⟩
  refine .pure ⟨?_, rfl, rfl, H₄, S₄, ((c₂.mono fun _ => .inl).trans (c₃.mono r₃)).trans (c₄.mono fun _ e => .inr (.inr (.inr ⟨_, e⟩))),
    (B₂.frame c₃).frame c₄, (c₄.replied ..).1 (.inr rfl)⟩
  rw [er, eu, sd, tapes, c₂.tapes, c₁.tapes, (c₂.sd ..).resolve_right fun n => by simpa using c₂.new n, add_assoc, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  by_cases a : J.j ∈ Γ.keepers J.b ∧ ¬ Γ.Active J.b p <;> by_cases b : J.Y.S p ∈ X.C <;>
    simp only [← and_assoc, a, b, and_true, and_false, false_and, not_true, not_false_iff, if_true, if_false, add_zero, zero_add] <;> rfl
end Pingo.Game
