import Block.Proof.Second.Rounds
/-! # The core gives the true sums -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said}
variable {sid old : ℕ} {h : Holding τ} {S : Finset ℕ} {z : kit.Pub} {k : Slot} {msg : Bytes} {L₀ L : List In}

theorem Path.tail {t pub D dw y} (p : Path g t pub msg D dw (y :: L)) (n : L ≠ []) : Path g t pub msg D dw L := by
  cases p with
  | one => exact absurd rfl n
  | two => exact .one
  | three c => exact .two c
  | four c => exact .three c
theorem Path.suffix {t pub D dw} (p : Path g t pub msg D dw L₀) (q : L <:+ L₀) (n : L ≠ []) : Path g t pub msg D dw L := by
  induction L₀ with
  | nil => exact absurd (List.suffix_nil.1 q) n
  | cons y L₁ ih =>
    rcases List.suffix_cons_iff.1 q with rfl | q
    · exact p
    · exact ih (p.tail fun e => n (List.suffix_nil.1 (e ▸ q))) q
theorem Going.ready (F : J.Inv g bad Q s) (G : Going g bad s J sid old h S z k msg L₀) : ∃ D dw,
    Path g (.batch old h S z) (J.pub g bad sid (.batch old h S z) k) msg D dw L₀ ∧
    J.p.batch sid = some (old, z, J.pub g bad sid (.batch old h S z), .ready D.1 dw) ∧ J.p.key = some h.key := by
  obtain ⟨t, S', e⟩ := G.sent
  obtain ⟨-, -, d, o, h', S'', z', D, dw, (rfl : t = _), -, q, p⟩ := F.board.sent _ _ e
  cases G.drawn.1.unique d.1
  refine ⟨D, dw, p, ?_, (F.started.old _ _ d _ _ (.inr ⟨_, _, rfl⟩)).2.1⟩
  rcases (F.batched _ _ _ _ _ d).stage with c | ⟨D', dw', c, r⟩
  · exact nomatch c.1.symm.trans q.1.2.2
  · cases F.place_eq q.1.1.1 c.1.1 q.1.2.1 c.2.1 rfl rfl
    exact r q.2
theorem Going.after {J' : Joint} (G : Going g bad s J sid old h S z k msg L₀) (e : Same J J') : Going g bad s J' sid old h S z k msg L₀ :=
  ⟨e.drawn.2 G.drawn, by have := G.sent; unfold Joint.Sent at this ⊢; rwa [e.B], G.all⟩

/-- The run up to the view `L` gives the true value there. -/
def Ran (g : Table) (bad : ℕ → Prop) (Q : Caps) (s : Said) (J : Joint) (q : Cored (Val × Memo)) (a : Place) (k : Slot) : Prop := ∃ n' p',
  srv g Q q (J.p, J.u) = .pure ((truth g bad J.u J.b J.B a, n'), p', J.u) ∧ After g bad Q s J ⟨J.b, n', J.B, p', J.u⟩ ∧
    (n'.round (a.sid, k, a.view.length)).isSome
theorem Going.once (F : J.Inv g bad Q s) (G : Going g bad s J sid old h S z k msg L₀) {y : In} (hL : y :: L <:+ L₀)
    (before : L ≠ [] → (J.n.round (sid, k, L.length)).isSome) (ask : Cored (Option Val)) (own : Val)
    (ev : let c := challenge g bad J.b ⟨sid, .batch old h S z, none, []⟩ k msg
      J.p.tries sid k = (if L = [] then .fresh else stageAt c msg L) → ∃ r signed, (signed = J.p.signed ∨ signed = msg :: J.p.signed ∧ L = []) ∧
      srv g Q ask (J.p, J.u) = .pure (some r, { J.p.setTry sid k (stageAt c msg (y :: L)) with signed := signed }, J.u) ∧
      r - own = truth g bad J.u J.b J.B ⟨sid, .batch old h S z, some (k, msg), y :: L⟩) :
    Ran g bad Q s J ((J.n.round (sid, k, (y :: L).length)).elim
      ((fun r => (r.getD 0 - own, { J.n with round := update J.n.round (sid, k, (y :: L).length) (some (r.getD 0 - own)) })) <$> ask)
      fun x => pure (x, J.n)) ⟨sid, .batch old h S z, some (k, msg), y :: L⟩ k := by
  cases e : J.n.round (sid, k, (y :: L).length) with
  | some x => exact ⟨J.n, J.p, by rw [G.noted F hL (List.cons_ne_nil _ _) e]; rfl, .refl F, by rw [show J.n.round _ = _ from e]; rfl⟩
  | none =>
    obtain ⟨st, af⟩ := G.next F hL before e
    obtain ⟨r, signed, sg, run, val⟩ := ev st
    refine ⟨_, _, ?_, af signed sg, by simp only [List.length_cons, update_self, Option.isSome_some]⟩
    rw [Option.elim, srv_map, run, PMF.pure_map, Option.getD, val]; rfl

attribute [local irreducible] pickAt Core.pickOn in
theorem Going.online (y : In) (L : List In) : ∀ {J : Joint}, J.Inv g bad Q s → Going g bad s J sid old h S z k msg L₀ → y :: L <:+ L₀ →
    Ran g bad Q s J (Memo.online bad J.b J.B sid (.batch old h S z) k msg (y :: L) J.n) ⟨sid, .batch old h S z, some (k, msg), y :: L⟩ k := by
  induction L generalizing y with
  | nil =>
    intro J F G hL
    obtain ⟨D, dw, p, rd, -⟩ := G.ready F
    cases p.suffix hL (List.cons_ne_nil _ _)
    rw [Memo.online]
    refine G.once F hL (fun n => absurd rfl n) _ _ fun st => ⟨_, msg :: J.p.signed, .inr ⟨rfl, rfl⟩, ?_, sub_zero _⟩
    rw [if_pos rfl] at st
    erw [srv_call]
    simp only [Core.answer, rd, st, if_pos (G.room F st)]; rfl
  | cons x L ih =>
    intro J F G hL
    obtain ⟨n', p', run, af, was⟩ := ih x F G ((List.suffix_cons _ _).trans hL)
    let J' : Joint := ⟨J.b, n', J.B, p', J.u⟩
    have G' := G.after af.same
    obtain ⟨D, dw, p, rd, key⟩ := G'.ready af.inv
    have fin {q : Cored (Val × Memo)} (r : Ran g bad Q s J' q ⟨sid, .batch old h S z, some (k, msg), y :: x :: L⟩ k) :
        ∃ n'' p'', srv g Q q (p', J.u) = .pure ((truth g bad J.u J.b J.B ⟨sid, .batch old h S z, some (k, msg), y :: x :: L⟩, n''), p'', J.u) ∧
          After g bad Q s J ⟨J.b, n'', J.B, p'', J.u⟩ ∧ (n''.round (sid, k, (y :: x :: L).length)).isSome :=
      let ⟨a, b, c, d, e⟩ := r; ⟨a, b, c, af.trans d, e⟩
    rw [Memo.online]
    swap; · nofun
    unfold Ran
    simp only [srv_bind, run, PMF.pure_bind]
    cases p.suffix hL (List.cons_ne_nil _ _) with
    | @two W c =>
      refine fin (G'.once af.inv hL (fun _ => was) _ _ fun st => ⟨_, p'.signed, .inl rfl, ?_, sub_zero _⟩)
      rw [if_neg (List.cons_ne_nil _ _), stageAt] at st
      obtain ⟨pk, e⟩ := Option.isSome_iff_exists.1 c
      have e' : pickAt g h.key msg (unpack W + J'.pub g bad sid (.batch old h S z) k) = some pk := e
      have ch : challenge g bad J.b ⟨sid, .batch old h S z, none, []⟩ k msg W = pk.c := congrArg (fun o : Option Pick => (o.map Pick.c).getD 0) e'
      have ch' : challenge g bad J.b ⟨sid, .batch old h S z, some (k, msg), [.W W, .loaded D dw]⟩ k msg W = pk.c := ch
      erw [srv_call]
      simp only [Core.answer, show p'.batch sid = _ from rd, show p'.tries sid k = _ from st, show p'.key = _ from key, Option.getD,
        fix_bind, fix_pickOn, PMF.pure_bind, e', fix_pure, stageAt, truth, J', ch, ch']
      rfl
    | @three W v c =>
      refine fin (G'.once af.inv hL (fun _ => was) _ _ fun st => ⟨_, p'.signed, .inl rfl, ?_, sub_zero _⟩)
      rw [if_neg (List.cons_ne_nil _ _), stageAt] at st
      erw [srv_call]
      simp only [Core.answer, show p'.batch sid = _ from rd, show p'.tries sid k = _ from st, fix_pure, stageAt, truth, J']
      rfl
    | @four W v σ c =>
      refine fin (G'.once af.inv hL (fun _ => was) _ _ fun st => ⟨_, p'.signed, .inl rfl, ?_, rfl⟩)
      rw [if_neg (List.cons_ne_nil _ _), stageAt] at st
      erw [srv_call]
      simp only [Core.answer, show p'.batch sid = _ from rd, show p'.tries sid k = _ from st, fix_pure, J']
      rfl

theorem first_seed (x : KeyingShare) (gen w held) : x.first gen w held .seed = 0 := by
  cases gen <;> simp [KeyingShare.first, Field.of_ne]
theorem strip {x : Val} (y) (e : x .seed = 0) : update (x + Field.seed.of y) .seed 0 = x := by
  funext f
  by_cases c : f = .seed
  · subst c; rw [update_self, e]
  · rw [update_of_ne c, Pi.add_apply, Field.of_ne c, add_zero]
/-- The look at a sum. -/
theorem Joint.Inv.sum (F : J.Inv g bad Q s) (a : rounds.At) : ∃ n' p',
    srv g Q (J.n.sum bad J.b J.B a) (J.p, J.u) = .pure ((sum g bad J.u J.b J.B a, n'), p', J.u) ∧
    After g bad Q s J ⟨J.b, n', J.B, p', J.u⟩ := by
  unfold Memo.sum Middle.sum
  cases e : (J.B.look bad (.sum a)).1 with
  | none => exact ⟨J.n, J.p, rfl, .refl F⟩
  | some v =>
    by_cases kn : Memo.Known J.b a
    swap; · exact ⟨J.n, J.p, by simp only [if_neg kn, Option.map]; rfl, .refl F⟩
    suffices ∃ n' p', srv g Q (Memo.message bad J.b J.B a.1 J.n) (J.p, J.u) = .pure ((truth g bad J.u J.b J.B a.1, n'), p', J.u) ∧
        After g bad Q s J ⟨J.b, n', J.B, p', J.u⟩ by
      obtain ⟨n', p', r, af⟩ := this
      exact ⟨n', p', by simp only [if_pos kn, srv_map, Option.map, r, PMF.pure_map], af⟩
    obtain ⟨⟨sid, t, att, L⟩, S⟩ := a
    obtain rfl : S = t.S := congrArg Prod.snd kn.1
    have all := total_some (bad := bad) (by rw [show Channels.total _ _ _ _ = _ from e]; rfl)
    have m := all _ (Task.Fit.honest (F.started.fit _ _ kn.2))
    obtain ⟨-, -, d, sh⟩ := F.board.sent _ _ m
    cases att with
    | none =>
      refine ⟨J.n, J.p, ?_, .refl F⟩
      rcases sh with (rfl : L = _) | ⟨r, ⟨D, x, db, (rfl : L = _)⟩ | ⟨y, sd, D, x, db, (rfl : L = _), q⟩⟩
      · show PMF.pure ((update (J.n.first sid) .seed 0, _), _) = _
        congr 3
        by_cases r : t.receivers = none
        · obtain ⟨old, x, S, k, rfl⟩ := batch_of r
          rw [(F.batched _ _ _ _ _ d).first]
          exact update_eq_self_iff.2 (by simp [truth, BatchShare.first, Field.of_ne])
        · rw [(F.keyed _ _ d (Option.isSome_iff_ne_none.2 r)).first]
          refine strip _ ?_
          cases t with
          | batch => exact absurd rfl r
          | _ => exact first_seed ..
      · show PMF.pure ((Field.seed.of (J.n.first sid .seed), _), _) = _
        congr 3
        rw [(F.keyed _ _ d r).first, Pi.add_apply, show truth g bad J.u J.b J.B ⟨sid, t, none, []⟩ .seed = 0 by
          cases t with
          | batch => cases r
          | _ => exact first_seed .., zero_add, KeyingShare.seed, Field.of_self]
        rfl
      · show PMF.pure (((J.n.second sid).1, _), _) = _
        congr 3
        rcases (F.keyed _ _ d r).stage with c | ⟨_, _, _, _, c, m⟩
        · exact nomatch c.1.symm.trans q.1.2.2
        · cases F.place_eq q.1.1.1 c.1.1 q.1.2.1 c.2.1 rfl rfl
          rw [(m.resolve_left (not_not.2 q.2)).1]; rfl
    | some o =>
      obtain ⟨k, msg⟩ := o
      obtain ⟨old, h, S, z, D, dw, (rfl : t = _), -, -, p⟩ := sh
      have G : Going g bad s J sid old h S z k msg L := ⟨d, ⟨_, _, m⟩, fun j hj n => by
        obtain ⟨-, -, -, _, _, _, _, _, _, e, st, -⟩ := F.board.sent _ _ (all j (mem_filter.2 ⟨hj, n⟩))
        cases e; exact st⟩
      have l : L.length ≤ 4 ∧ L ≠ [] := by cases p <;> simp
      obtain ⟨y, L, rfl⟩ := List.exists_cons_of_ne_nil l.2
      obtain ⟨n', p', r, af, -⟩ := Going.online y L F G (List.suffix_refl _)
      exact ⟨n', p', by rw [← r, Memo.message]; simp only [if_pos l.1], af⟩
end Block.Middle.OnCore
