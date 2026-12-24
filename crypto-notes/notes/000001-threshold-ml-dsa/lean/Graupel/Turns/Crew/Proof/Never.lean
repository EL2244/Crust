import Graupel.Turns.Crew.Proof.NeverStep
import Common.Tools.Prog
/-! # Graupel by turns: with the guard, no member goes on with an approval missing -/
noncomputable section
namespace Graupel.Turns.Crew.Guard
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans}

variable (g) in
def muOf (pk : PK) (msg : Bytes) : Bytes :=
  take 64 (g (.inl (.inl (.H (take 64 (g (.inl (.inl (.H pk.encode)))) ++ msg)))))
theorem sure_mu (pk msg) : Sure g (digest (fun y => oraCell (.H y)) pk msg) (· = muOf g pk msg) := rfl
variable (F Z C g) in
/-- What holds of the log w, the parties' states and the side state, where h is the handle of the key. -/
structure Inv (h : Digest) (w : Log (scheme F Z)) (state : Party → State E) (u : Late) : Prop where
  own : ∀ i, (state i).secrets.id = i ∧ (state i).secrets.table = w.pub ∧ (state i).secrets.handle = h
  corrupt : ∀ i ∈ C, w.Corrupt i
  once : ∀ c r x y n x' y' n', .step c r (.inl x) y n ∈ w.events → .step c r (.inl x') y' n' ∈ w.events → x = x' ∧ y = y'
  ties : ∀ c r t rid view μ b kept, (state c).run r = .opened t rid view μ b kept → (∃ a, (kept a).isSome) ∧
    ∃ cmd msg I masked gates, asked cmd = some (u.signers c r, msg, rid, I) ∧ μ = muOf g w.pub.pk msg ∧
      .step c r (.inl cmd) (Output.openers view t.signers masked gates) [] ∈ w.events
  passed : ∀ c r o x earlier, .step c r (.inr (.openers o)) (Output.other (.valueShares x)) [] :: earlier <:+ w.events →
    ∃ cmd S msg rid I view A masked gates, asked cmd = some (S, msg, rid, I) ∧
      .step c r (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events ∧ ∀ j ∈ S \ A, j ∉ C → ∃ r D m v,
        muOf g w.pub.pk msg = muOf g w.pub.pk m ∧
        .step j r (.inl (.sign ⟨holding Z w.pub.pk, S, m, .approval rid D⟩)) (Output.approvals v) [] ∈ earlier
  sent : ∀ x, Piece.approval x ∈ u.sent → ∃ k r D msg v, x.lo = min k x.receiver ∧ x.hi = max k x.receiver ∧
    x.μ = muOf g w.pub.pk msg ∧
    .step k r (.inl (.sign ⟨holding Z w.pub.pk, x.signers, msg, .approval x.rid D⟩)) (Output.approvals v) [] ∈ w.events
variable {h : Digest} {w : Log (scheme F Z)} {state : Party → State E} {u u' : Late} {i : Party} {r : ℕ}
  {x : Command types ⊕ Graupel.Input} {y : Output} {s : State E}
/-- One more step of party i in run r. -/
theorem Inv.next (z : Inv F Z C g h w state u) (new : x.isLeft → ∀ t, ¬ w.Started i r t) (sec : s.secrets = (state i).secrets)
    (grow : ∀ c ∈ u.sent, c ∈ u'.sent) (others : ∀ c r', ¬ (c = i ∧ r' = r) → u'.signers c r' = u.signers c r')
    (runs : ∀ r', r' ≠ r → s.run r' = (state i).run r')
    (tie : ∀ t rid view μ b kept, s.run r = .opened t rid view μ b kept →
      (state i).run r = .opened t rid view μ b kept ∧ u'.signers i r = u.signers i r ∨ (∃ a, (kept a).isSome) ∧
        ∃ cmd msg I masked gates, asked cmd = some (u'.signers i r, msg, rid, I) ∧ μ = muOf g w.pub.pk msg ∧ x = .inl cmd ∧
          y = .openers view t.signers masked gates)
    (pass : ∀ o v, x = .inr (.openers o) → y = .other (.valueShares v) → ∃ t rid view μ b kept,
      (state i).run r = .opened t rid view μ b kept ∧ u.Open C h ⟨view, i, rid, t.signers, u.signers i r, μ⟩)
    (send : ∀ a, Piece.approval a ∈ u'.sent → Piece.approval a ∈ u.sent ∨ ∃ D msg v, a.lo = min i a.receiver ∧
      a.hi = max i a.receiver ∧ a.μ = muOf g w.pub.pk msg ∧
      x = .inl (.sign ⟨holding Z w.pub.pk, a.signers, msg, .approval a.rid D⟩) ∧ y = .approvals v) :
    Inv F Z C g h (w.add (.step i r x y [])) (update state i s) u' := by
  have old {e} (m : e ∈ w.events) : e ∈ (w.add (.step i r x y [])).events := List.mem_cons_of_mem _ m
  refine ⟨fun j => ?_, fun j m => old (z.corrupt j m), fun c r' a b n a' b' n' m m' => ?_, fun c r' t rid view μ b kept e => ?_,
    fun c r' o v earlier m => ?_, fun a m => ?_⟩
  · by_cases e : j = i
    · subst e; rw [update_self, sec]; exact z.own j
    · rw [update_of_ne e]; exact z.own j
  · rcases List.mem_cons.1 m with e | k <;> rcases List.mem_cons.1 m' with e' | k'
    · cases e; cases e'; exact ⟨rfl, rfl⟩
    · cases e; exact (new rfl _ ⟨_, _, k'⟩).elim
    · cases e'; exact (new rfl _ ⟨_, _, k⟩).elim
    · exact z.once _ _ _ _ _ _ _ _ k k'
  · have keep (e : (state c).run r' = .opened t rid view μ b kept) (e' : u'.signers c r' = u.signers c r') :
        (∃ a, (kept a).isSome) ∧
        ∃ cmd msg I masked gates, asked cmd = some (u'.signers c r', msg, rid, I) ∧ μ = muOf g w.pub.pk msg ∧
        .step c r' (.inl cmd) (Output.openers view t.signers masked gates) [] ∈ (w.add (.step i r x y [])).events := by
      obtain ⟨ne, cmd, msg, I, masked, gates, a1, a2, a3⟩ := z.ties c r' _ _ _ _ _ _ e
      exact ⟨ne, cmd, msg, I, masked, gates, e' ▸ a1, a2, old a3⟩
    by_cases ci : c = i
    · subst ci
      rw [update_self] at e
      by_cases rr : r' = r
      · subst rr
        rcases tie _ _ _ _ _ _ e with ⟨a, b⟩ | ⟨ne, cmd, msg, I, masked, gates, a1, a2, rfl, rfl⟩
        exacts [keep a b, ⟨ne, cmd, msg, I, masked, gates, a1, a2, List.mem_cons_self⟩]
      · exact keep (runs _ rr ▸ e) (others _ _ fun q => rr q.2)
    · rw [update_of_ne ci] at e
      exact keep e (others _ _ fun q => ci q.1)
  · rcases List.suffix_cons_iff.1 m with e | m
    · obtain ⟨e, rfl⟩ := List.cons.inj e
      cases e
      obtain ⟨t, rid, view, μ, b, kept, run, opn⟩ := pass _ _ rfl rfl
      obtain ⟨-, cmd, msg, I, masked, gates, a1, rfl, a3⟩ := z.ties _ _ _ _ _ _ _ _ run
      refine ⟨cmd, _, msg, rid, I, view, _, masked, gates, a1, old a3, fun j js honest => ?_⟩
      obtain ⟨k, r, D, m, v, lo, hi, mu, ev⟩ := z.sent _ (opn _ ⟨j, honest, .inr ⟨js, rfl⟩⟩)
      obtain rfl : k = j := by
        have one : (min i j).val + (max i j).val = (min k i).val + (max k i).val := congrArg₂ (·.val + ·.val) lo hi
        rcases le_total i j with q | q <;> rcases le_total k i with q' | q' <;> simp only [min_eq_left, min_eq_right, max_eq_left,
          max_eq_right, q, q'] at one <;> exact Fin.ext (by omega)
      exact ⟨r, D, m, v, (show muOf g w.pub.pk msg = muOf g w.pub.pk m from mu), ev⟩
    · obtain ⟨cmd, S, msg, rid, I, view, A, masked, gates, a1, a2, a3⟩ := z.passed _ _ _ _ _ m
      exact ⟨cmd, S, msg, rid, I, view, A, masked, gates, a1, old a2, a3⟩
  · rcases send a m with m | ⟨D, msg, v, a1, a2, a3, rfl, rfl⟩
    · obtain ⟨k, r', D, msg, v, a1, a2, a3, a4⟩ := z.sent a m
      exact ⟨k, r', D, msg, v, a1, a2, a3, old a4⟩
    · exact ⟨i, r, D, msg, v, a1, a2, a3, List.mem_cons_self⟩
theorem Inv.refuse (z : Inv F Z C g h w state u) (new : x.isLeft → ∀ t, ¬ w.Started i r t) :
    Inv F Z C g h (w.add (.step i r x (Output.other .refused) [])) (update state i (state i)) u :=
  z.next new rfl (fun _ => id) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ e => .inl ⟨e, rfl⟩) nofun fun _ => .inl

/-! ## What an input says of its command -/
theorem input_opening {p : Secrets} {S rid I msg} (e : input Z p x = some (.opening S rid I msg)) :
    ∃ cmd, x = .inl cmd ∧ asked cmd = some (S, msg, rid, I) := by
  unfold input at e
  split at e <;> (try split_ifs at e) <;> cases e <;> exact ⟨_, rfl, rfl⟩
theorem input_approval {p : Secrets} {S rid D msg} (e : input Z p x = some (.approval S rid D msg)) :
    x = .inl (.sign ⟨holding Z p.table.pk, S, msg, .approval rid D⟩) := by
  unfold input at e
  split at e <;> (try split_ifs at e with c) <;> cases e
  rw [c]
theorem input_other {p : Secrets} {a} (e : input Z p x = some (.other a)) :
    (∀ b c d f, a ≠ .sign b c d f) ∧ ∀ o, x = .inr (.openers o) → a = .openers o := by
  unfold input at e
  split at e <;> (try split_ifs at e) <;> cases e
  · exact ⟨nofun, nofun⟩
  · rename_i no
    exact ⟨fun _ _ _ _ q => no _ _ _ _ q, fun _ q => Sum.inr.inj q⟩

/-! ## The steps keep the invariant -/
theorem act_keeps (z : Inv F Z C g h w state u) (new : x.isLeft → ∀ t, ¬ w.Started i r t) {a : Input}
    (e : input Z (state i).secrets x = some a) : Sure g (Late.act F Z C true r a (state i) u) fun v =>
      Inv F Z C g h (w.add (.step i r x v.1.1 [])) (update state i v.1.2) v.2 := by
  obtain ⟨id, tab, han⟩ := z.own i
  rcases a with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | a
  · obtain ⟨cmd, rfl, ask⟩ := input_opening e
    refine sure_map.2 ?_
    unfold Late.opening
    split
    swap; · exact z.refuse new
    rename_i t view b kept run batch
    split_ifs with ok
    swap; · exact z.refuse new
    refine Sure.next (sure_mu ..) (sure_skip fun others => sure_skip fun masked => sure_pure.2 ?_)
    refine z.next new rfl (fun _ m => List.mem_append_right _ m) (fun c r' ne => ?_) (fun _ ne => update_of_ne ne ..)
      (fun t' rid' view' μ b' kept' q => .inr ?_) nofun fun a m => .inl ?_
    · dsimp only
      rw [id]
      by_cases ci : c = i
      · subst ci; rw [update_self, update_of_ne fun q => ne ⟨rfl, q⟩]
      · rw [update_of_ne ci]
    · cases put_run.symm.trans q
      obtain ⟨a, m⟩ := ok.2.2.1
      refine ⟨⟨a, by beta_reduce; rw [if_pos m]; exact ok.2.2.2 a m⟩, cmd, msg, I, _, _, ?_, by rw [tab], rfl, rfl⟩
      dsimp only
      rw [id, update_self, update_self]; exact ask
    · refine (List.mem_append.1 m).resolve_left fun m => ?_
      obtain ⟨_, -, q⟩ := List.mem_map.1 m
      cases q
  · obtain rfl := input_approval e
    refine sure_map.2 ?_
    unfold Late.approval
    split_ifs with ok
    swap; · exact z.refuse new
    refine Sure.next (sure_mu ..) (sure_skip fun v => sure_pure.2 ?_)
    refine z.next new rfl (fun _ m => List.mem_append_right _ m) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ _ _ q => .inl ⟨q, rfl⟩) nofun fun a m => (List.mem_append.1 m).symm.imp_right fun m => ?_
    obtain ⟨j, -, q⟩ := List.mem_map.1 m
    cases q
    exact ⟨D, msg, v, by rw [id], by rw [id], by rw [tab], by rw [tab], rfl⟩
  · obtain ⟨no, same⟩ := input_other e
    have no' (b c d f) : u.guarded C (state i) r a ≠ .sign b c d f := by
      unfold Late.guarded
      split
      · dsimp only; split_ifs <;> nofun
      · exact no b c d f
    refine sure_map.2 (sure_of_leaves (leaves_via ?_ _))
    refine leaves_bind (leaves_via (step_keeps no') _) fun v k => ?_
    refine z.next new k.1 (fun _ m => m) (fun _ _ _ => rfl) k.2.1 (fun _ _ _ _ _ _ q => .inl ⟨k.2.2.1 _ _ _ _ _ _ q, rfl⟩)
      (fun o v' q q' => ?_) fun _ => .inl
    obtain ⟨t, rid, view, μ, b, kept, o', run, inp, fits⟩ := k.2.2.2 v' (Output.other.inj q')
    refine ⟨t, rid, view, μ, b, kept, run, by_contra fun shut => ?_⟩
    obtain rfl := same o q
    obtain ⟨⟨a, some⟩, -⟩ := z.ties _ _ _ _ _ _ _ _ run
    obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 some
    have := fits a k' hk
    simp only [Late.guarded, run, id, han, if_neg shut] at inp
    cases inp
    cases this
theorem answer_keeps (z : Inv F Z C g h w state u) (q : Oracle) :
    Sure g (Late.answer F C q state u) fun v => Inv F Z C g h w state v.2 := by
  rcases q with q | q
  · exact sure_map.2 (sure_all _ fun _ => z)
  · unfold Late.answer
    dsimp only
    split_ifs
    · refine sure_skip fun keys => ?_
      split_ifs
      exacts [sure_map.2 (sure_all _ fun _ => ⟨z.1, z.2, z.3, z.4, z.5, z.6⟩), sure_map.2 (sure_all _ fun _ => z)]
    · exact sure_map.2 (sure_all _ fun _ => z)
theorem move_keeps (m : Move (scheme F Z)) (c : Config (scheme F Z) × Late) (z : Inv F Z C g h c.1.log c.1.state c.2) :
    Sure g (hosting F Z (Late.answer F C) (fun r x s _ => Late.act F Z C true r x s) m c) fun v =>
      Inv F Z C g h v.2.1.log v.2.1.state v.2.2 := by
  obtain ⟨c, u⟩ := c
  rcases m with q | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact sure_map.2 (answer_keeps z q)
  · unfold hosting
    dsimp only
    split_ifs with ok
    swap; · exact z
    refine sure_map.2 ?_
    cases e : input Z (c.state i : State E).secrets x with
    | none => exact z.refuse ok.2.2
    | some a => exact act_keeps z ok.2.2 e
  · exact z
  · exact x.elim

/-! ## The verdict -/
variable (F Z) in
def named (w : Log (scheme F Z)) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) .. => some r.msg | .step _ _ (.inl (.other (.helping _ msg ..))) .. => some msg | _ => none
variable (F Z) in
def Barred (w : Log (scheme F Z)) (μ : List (Bytes × Bytes)) : Prop :=
  ∃ c run cmd S msg rid I view A masked gates o x earlier, asked cmd = some (S, msg, rid, I) ∧
    .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events ∧
    .step c run (.inr (.openers o)) (Output.other (.valueShares x)) [] :: earlier <:+ w.events ∧ ∃ j ∈ S \ A, ¬ w.Corrupt j ∧
    ∀ m d, (msg, d) ∈ μ → (m, d) ∈ μ → ¬ Approved F Z ⟨w.pub, earlier⟩ rid j ⟨holding Z w.pub.pk, S, m, .opening rid I⟩
variable (F Z) in
def aim : Aim F Z Unit := fun _ w => (named F Z w).mapM (fun m => (m, ·) <$> digest call w.pub.pk m) >>= fun μ => pure (Barred F Z w μ)
theorem via_mapM {Q Q' ι α : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R α) (l : List ι) :
    (l.mapM f).via k = l.mapM fun a => (f a).via k := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Common.via_bind, Common.via_pure, ih]
theorem aim_goal : (aim F Z).goal = barred F Z := by
  funext a c
  simp only [Aim.goal, aim, Common.via_bind, Common.via_pure, via_mapM, Common.via_map, via_digest]
  rfl
theorem not_barred (z : Inv F Z C g h w state u) : ¬ Barred F Z w ((named F Z w).map fun m => (m, muOf g w.pub.pk m)) := by
  rintro ⟨c, run, cmd, S, msg, rid, I, view, A, masked, gates, o, x, earlier, a1, a2, a3, j, js, honest, no⟩
  obtain ⟨cmd', S', msg', rid', I', view', A', masked', gates', b1, b2, all⟩ := z.passed _ _ _ _ _ a3
  obtain ⟨rfl, e⟩ := z.once _ _ _ _ _ _ _ _ a2 b2
  cases e
  cases a1.symm.trans b1
  obtain ⟨r, D, m, v, mu, ev⟩ := all j js fun q => honest (z.corrupt j q)
  refine no m (muOf g w.pub.pk msg) (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, a2, ?_⟩, rfl⟩)
    (List.mem_map.2 ⟨m, List.mem_filterMap.2 ⟨_, a3.subset (List.mem_cons_of_mem _ ev), rfl⟩, congrArg (m, ·) mu.symm⟩)
    ⟨r, _, Output.approvals v, nofun, .inr ⟨D, rfl⟩, ev⟩
  unfold asked at a1
  split at a1 <;> cases a1 <;> rfl
theorem countable (c : Cells) : Countable c.Ans := by
  rcases c with (z | ⟨_, x⟩) | z | _
  · cases z <;> infer_instance
  · rcases x with ⟨_, _, _ | _, _⟩ | _ | ⟨_, _, _ | _, _⟩ <;> infer_instance
  · cases z <;> infer_instance
  · infer_instance
end Graupel.Turns.Crew.Guard
namespace Graupel.Turns.Crew
open Classical Guard Common Common.Hop Graupel.Control
theorem never : Never := fun E F Z C => ⟨aim F Z, aim_goal, fun A => by
  have := countable
  rw [late, gameOf, chance_on]
  refine (congrArg ENNReal.toReal (le_antisymm ?_ zero_le)).trans ENNReal.toReal_zero
  have all (g : (c : Cells) → c.Ans) : fixed g (play ((fun y => (y.1, y.2, Late.start)) <$> opening F Z C oraCell) (hosting F Z (Late.answer F C)
      fun r x s _ => Late.act F Z C true r x s) (fun a g => verdict F Z (aim F Z) a g.1.log) A) true = 0 := by
    refine fixed_false (Sure.bind (P := fun y => ∃ h, Guard.Inv F Z C g h y.2.1.log y.2.1.state y.2.2) ?_ fun y ⟨h, z⟩ => ?_)
    · refine sure_map.2 (sure_map.2 (sure_of_leaves (leaves_via (leaves_bind (leaves_true _) fun κ _ =>
        leaves_bind (leaves_true _) fun a _ => leaves_bind (leaves_true _) fun K _ => ?_) _)))
      have none {i r x y n} : Threshold.Event.step (S := scheme F Z) i r x y n ∉ C.toList.map (Threshold.Event.corrupt (S := scheme F Z)) := fun m => by
        obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
      exact ⟨_, fun _ => ⟨rfl, rfl, rfl⟩, fun i m => List.mem_map.2 ⟨i, Finset.mem_toList.2 m, rfl⟩,
        fun _ _ _ _ _ _ _ _ m => (none m).elim, nofun, fun _ _ _ _ _ m => (none (m.subset List.mem_cons_self)).elim, nofun⟩
    · refine (sure_serve (I := fun c => Guard.Inv F Z C g h c.1.log c.1.state c.2) move_keeps _ _ z).bind fun v z => ?_
      refine sure_map.2 (Sure.via (g := fun y => g (.inl (.inl (.H y)))) (fun _ => rfl) ?_)
      refine Sure.next (sure_mapM (g := fun y => g (.inl (.inl (.H y)))) (f := fun m => (m, ·) <$> digest call v.2.1.log.pub.pk m)
        (v := fun m => (m, muOf g v.2.1.log.pub.pk m)) (fun _ => rfl) _) ?_
      exact decide_eq_false (not_barred z)
  simpa [lazy_pure] using lazy_le Cells.dist _ (pure false) (pure false) 0 0 fun g => (all g).le.trans zero_le⟩
end Graupel.Turns.Crew
