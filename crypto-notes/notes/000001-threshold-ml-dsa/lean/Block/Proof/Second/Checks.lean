import Block.Proof.Second.Noted
/-! # The three checks, run on the core -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said} {α β : Type}

theorem fix_bind (p : Prog Oracle Oracle.Answer α) (k : α → Prog Oracle Oracle.Answer β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := fbind p k
theorem fix_pure (a : α) : fixed g (pure a : Prog Oracle Oracle.Answer α) = .pure a := rfl
theorem fix_call (z : Oracle) : fixed g (call z) = .pure (g z) := rfl
theorem fix_sample (p : PMF α) : fixed g (sample p : Prog Oracle Oracle.Answer α) = p := PMF.bind_pure p
theorem fix_map (f : α → β) (p : Prog Oracle Oracle.Answer α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_pure_bind, fix_bind]; rfl
theorem kept_ne {p : Public} {sid gen x} (h : p.keying sid = some (gen, x)) (n : x ≠ .kept) : ¬ p.Kept sid := fun ⟨_, k⟩ => by
  rw [h] at k; cases k; exact n rfl

/-- The answer for the check at `a` is the true value, and the facts last. -/
def Checked (g : Table) (bad : ℕ → Prop) (Q : Caps) (s : Said) (J : Joint) (a : Place) : Prop := ∃ n' p',
  srv g Q (Memo.checkAt a ((J.B.counted a.at (a.task.lead bad)).getD 0 + (J.B.check bad a.at).getD 0) J.n) (J.p, J.u) =
    .pure ((truthCheck g J.u a, n'), p', J.u) ∧ After g bad Q s J ⟨J.b, n', J.B, p', J.u⟩ ∧
    n'.check (a.sid, a.view.length) = some (truthCheck g J.u a)

theorem checked_seed (hQ : Q.names = 1) (F : J.Inv g bad Q s) {sid t sd D x db} (d : J.Drawn sid t) (r : t.receivers.isSome)
    (h : (J.B.check bad (Place.at ⟨sid, t, none, [.seed sd, .sums D x db]⟩)).isSome) (was : J.n.check (sid, 2) = none) :
    Checked g bad Q s J ⟨sid, t, none, [.seed sd, .sums D x db]⟩ := by
  have K := F.keyed _ _ d r
  obtain ⟨-, five, hk⟩ := K.stage.resolve_right fun ⟨_, _, _, _, k, _⟩ => nomatch was.symm.trans k.2.2
  let a : Place := ⟨sid, t, none, [.seed sd, .sums D x db]⟩
  let δ := truthCheck g J.u a
  have asked (n' : Memo) (p') (e : n'.check = update J.n.check (sid, 2) (some δ)) : (⟨J.b, n', J.B, p', J.u⟩ : Joint).Asked g bad a :=
    ⟨d, h, by show n'.check (sid, 2) = _; rw [e, update_self]⟩
  have no old h' S k : t ≠ .batch old h' S k := fun e => by rw [e] at r; cases r
  by_cases c : J.Cancels g bad a
  · refine ⟨{ J.n with second := update J.n.second sid (((J.u.keying sid).total J.u.s).opened t.gen (g (.weights (label sid) sd)) (g (.expandA sd.rho)),
        listing (g (.weights (label sid) sd)) (modq (J.u.keying sid).wide.1, fun l => (J.u.keying sid).wide.2 l))
                       check := update J.n.check (sid, 2) (some δ) },
      J.p.stage sid t.gen (.seeded sd), ?_, F.noted d was rfl rfl rfl (fun y ne => update_of_ne ne ..) ⟨rfl, rfl, rfl, rfl, rfl⟩
        (fun y ne => update_of_ne ne ..) (fun _ => by rw [hk]; rfl) (fun k => absurd k (kept_ne hk nofun)) (fun _ _ => rfl) (.inl rfl)
        (fun _ => ⟨K.first, .inr ⟨sd, D, x, db, asked _ _ rfl, .inr ⟨update_self .., .inl ⟨?_, update_self ..⟩⟩⟩⟩)
        (fun _ _ _ _ e => absurd e (no _ _ _ _)), update_self ..⟩
    · have c' := (cancels_iff hQ _ _).2 c
      simp only [Memo.checkAt, List.length, Nat.zero_add, Nat.reduceAdd, was, Option.elim, srv_bind, srv_pure]
      erw [srv_call]
      simp only [Core.answer, hk]
      erw [if_pos c']
      simp only [fix_bind, fix_pure]
      repeat (first | erw [fix_call] | erw [PMF.pure_bind] | erw [PMF.pure_map])
      rfl
    · exact (update_of_ne (by simp) ..).trans five
  · refine ⟨{ J.n with second := update J.n.second sid 0, check := update J.n.check (sid, 2) (some δ) },
      J.p.stage sid t.gen .ended, ?_, F.noted d was rfl rfl rfl (fun y ne => update_of_ne ne ..) ⟨rfl, rfl, rfl, rfl, rfl⟩
        (fun y ne => update_of_ne ne ..) (fun _ => by rw [hk]; rfl) (fun k => absurd k (kept_ne hk nofun)) (fun _ _ => rfl) (.inl rfl)
        (fun _ => ⟨K.first, .inr ⟨sd, D, x, db, asked _ _ rfl, .inl c⟩⟩)
        (fun _ _ _ _ e => absurd e (no _ _ _ _)), update_self ..⟩
    have c' := mt (cancels_iff hQ _ _).1 c
    simp only [Memo.checkAt, List.length, Nat.zero_add, Nat.reduceAdd, was, Option.elim, srv_bind, srv_pure]
    erw [srv_call]
    simp only [Core.answer, hk]
    erw [if_neg c']
    simp only [fix_pure]
    repeat (first | erw [fix_call] | erw [PMF.pure_bind] | erw [PMF.pure_map])
    rfl

theorem checked_opened (hQ : Q.names = 1) (F : J.Inv g bad Q s) {sid t Xi bits t' y sd D x db} (d : J.Drawn sid t) (r : t.receivers.isSome)
    (h : (J.B.check bad (Place.at ⟨sid, t, none, [.opened Xi bits t', .go, y, .seed sd, .sums D x db]⟩)).isSome)
    (q : J.Passed g bad ⟨sid, t, none, [.seed sd, .sums D x db]⟩) (was : J.n.check (sid, 5) = none) :
    Checked g bad Q s J ⟨sid, t, none, [.opened Xi bits t', .go, y, .seed sd, .sums D x db]⟩ := by
  have K := F.keyed _ _ d r
  obtain ⟨sd', D', x', db', k, m⟩ := K.stage.resolve_left fun k => nomatch k.1.symm.trans q.1.2.2
  have e' := F.place_eq q.1.1.1 k.1.1 q.1.2.1 k.2.1 rfl rfl
  cases e'
  obtain ⟨sec, m⟩ := m.resolve_left (not_not.2 q.2)
  obtain ⟨-, hk⟩ := m.resolve_right fun ⟨_, _, _, _, k, _⟩ => nomatch was.symm.trans k.2.2
  let a : Place := ⟨sid, t, none, [.opened Xi bits t', .go, y, .seed sd, .sums D x db]⟩
  let δ := truthCheck g J.u a
  let τ' := (J.B.counted a.at (t.lead bad)).getD 0 + (J.B.check bad a.at).getD 0
  let n' : Memo := { J.n with check := update J.n.check (sid, 5) (some δ) }
  let p' := J.p.finish sid t.gen (Core.Cancels Q {τ'} δ) sd bits t'
  have no old h' S k : t ≠ .batch old h' S k := fun e => by rw [e] at r; cases r
  have e : Same J ⟨J.b, n', J.B, p', J.u⟩ := ⟨rfl, rfl, rfl, fun c z hz => by
    show update _ _ _ c = _
    rw [update_of_ne (fun e => by rw [e, was] at hz; cases hz)]; exact hz⟩
  refine ⟨n', p', ?_, F.noted d was rfl rfl rfl (fun _ _ => rfl) ?_ (fun y ne => ?_) (fun _ => by rw [hk]; rfl)
    (fun k => absurd k (kept_ne hk nofun)) (fun _ _ => ?_) ?_
    (fun _ => ⟨K.first, .inr ⟨sd, D, x, db, e.asked k, .inr ⟨sec, .inr ⟨Xi, bits, t', y, ⟨d, h, update_self ..⟩, fun c acc => ?_⟩⟩⟩⟩)
    (fun _ _ _ _ e => absurd e (no _ _ _ _)), update_self ..⟩
  · simp only [Memo.checkAt, List.length, Nat.zero_add, Nat.reduceAdd, was, Option.elim, srv_bind, srv_pure]
    erw [srv_oracle, PMF.pure_bind, srv_call]
    simp only [Core.answer, hk, fix_bind, fix_pure]
    repeat (first | erw [fix_call] | erw [PMF.pure_bind] | erw [PMF.pure_map])
    cases t <;> rfl
  · simp only [p', Public.finish]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [p', Public.finish]; split_ifs <;> exact update_of_ne ne ..
  · simp only [p', Public.finish]; split_ifs <;> rfl
  · by_cases gen : t.gen
    · refine .inr ⟨F.unset fun z c n => ?_, gen, rfl⟩
      cases t with
      | keygen c' => rw [F.started.one _ _ _ _ n d.1]; exact was
      | _ => cases gen
    · left; simp only [p', Public.finish]; split_ifs <;> rfl
  · have ok : Core.Cancels Q {τ'} δ ∧ (t.gen → Accepted bits t') := ⟨(cancels_iff hQ _ _).2 c, acc⟩
    show p'.Kept sid ∧ (t.gen → p'.key = _)
    simp only [p', Public.finish, if_pos ok]
    exact ⟨⟨_, update_self ..⟩, fun gen => if_pos gen⟩

theorem checked_loaded (hQ : Q.names = 1) (F : J.Inv g bad Q s) {sid old h' S k D dw} (d : J.Drawn sid (.batch old h' S k))
    (h : (J.B.check bad (Place.at ⟨sid, .batch old h' S k, none, [.loaded D dw]⟩)).isSome) (was : J.n.check (sid, 1) = none) :
    Checked g bad Q s J ⟨sid, .batch old h' S k, none, [.loaded D dw]⟩ := by
  have K := F.batched _ _ _ _ _ d
  obtain ⟨-, hk⟩ := K.stage.resolve_right fun ⟨_, _, k, _⟩ => nomatch was.symm.trans k.2.2
  let t := Task.batch old h' S k
  let a : Place := ⟨sid, t, none, [.loaded D dw]⟩
  let δ := truthCheck g J.u a
  let τ' := (J.B.counted a.at (t.lead bad)).getD 0 + (J.B.check bad a.at).getD 0
  refine ⟨{ J.n with check := update J.n.check (sid, 1) (some δ) },
    J.p.setBatch sid (old, t.coin, J.pub g bad sid t, if Core.Cancels Q {τ'} δ then .ready D.1 dw else .ended), ?_,
    F.noted d was rfl rfl rfl (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) id id (fun y ne => update_of_ne ne ..) (.inl rfl)
      nofun (fun _ _ _ _ e => ?_), update_self ..⟩
  · simp only [Memo.checkAt, List.length, Nat.zero_add, was, Option.elim, srv_bind, srv_map, srv_pure]
    erw [srv_call]
    simp only [Core.answer, hk, fix_pure]
    repeat (first | erw [fix_call] | erw [PMF.pure_bind] | erw [PMF.pure_map])
    simp only [Option.getD, δ, τ', a, t, truthCheck]
  · cases e
    refine ⟨K.first, .inr ⟨D, dw, ⟨d, h, update_self ..⟩, fun c => (update_self ..).trans ?_⟩⟩
    exact congrArg (fun z => some (old, t.coin, J.pub g bad sid t, z)) (if_pos ((cancels_iff hQ τ' δ).2 c))

theorem Joint.Inv.checked (hQ : Q.names = 1) (F : J.Inv g bad Q s) {a : Place} (n : J.Named a.sid a.task)
    (h : (J.B.check bad a.at).isSome) : Checked g bad Q s J a := by
  by_cases c : J.n.check (a.sid, a.view.length) = none
  · obtain ⟨-, ⟨d, att, -, sh⟩, -⟩ := F.board.vowed a.at _ (F.board.vowed_of h (Task.Fit.honest (F.started.fit _ _ n)))
    obtain ⟨sid, t, o, L⟩ := a
    obtain rfl : o = none := att
    rcases sh with ⟨r, ⟨sd, D, x, db, e⟩ | ⟨Xi, bits, t', y, sd, D, x, db, e, q⟩⟩ | ⟨r, D, dw, e⟩ <;> obtain rfl : L = _ := e
    · exact checked_seed hQ F d r h c
    · exact checked_opened hQ F d r h q c
    · obtain ⟨old, x, S, k, rfl⟩ := batch_of (t := t) r
      exact checked_loaded hQ F d h c
  · have k := (F.asked n h c).2.2
    refine ⟨J.n, J.p, ?_, .refl F, k⟩
    rw [Memo.checkAt, k]; rfl
/-- The look at a check. -/
theorem Joint.Inv.checks (hQ : Q.names = 1) (F : J.Inv g bad Q s) (a : rounds.At) : ∃ n' p',
    srv g Q (J.n.checks bad J.b J.B a) (J.p, J.u) = .pure ((check g bad J.u J.b J.B a, n'), p', J.u) ∧
    After g bad Q s J ⟨J.b, n', J.B, p', J.u⟩ ∧
    (Memo.Known J.b a → (J.B.check bad a).isSome → n'.check (a.1.sid, a.1.view.length) = some (truthCheck g J.u a.1)) := by
  unfold Memo.checks check
  cases e : J.B.check bad a with
  | none => exact ⟨J.n, J.p, rfl, .refl F, fun _ => nofun⟩
  | some v =>
    by_cases k : Memo.Known J.b a
    · obtain ⟨a, S⟩ := a
      obtain rfl : S = a.task.S := congrArg Prod.snd k.1
      obtain ⟨n', p', r, af, c⟩ := F.checked hQ (a := a) k.2 (by rw [show J.B.check bad a.at = _ from e]; rfl)
      rw [show J.B.check bad a.at = _ from e] at r
      refine ⟨n', p', ?_, af, fun _ _ => c⟩
      simp only [if_pos k, srv_map, Option.map]
      erw [r, PMF.pure_map]
    · exact ⟨J.n, J.p, by simp only [if_neg k, Option.map]; rfl, .refl F, fun c => absurd c k⟩
end Block.Middle.OnCore
