import Graupel.Adaptive.Keys.Witness.Base
import Graupel.Moves.Witness.SingleLogs
import Graupel.Proof.Top.OutKeys
/-! # The game with one committee inside this game: both games run in step -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Single
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (dealing machines title)
open Graupel.Reshare.Control (raised outOf)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {t : Table} {α : Type}
attribute [local irreducible] rings Tamper.Short

/-! ## One step -/
theorem serve_oracles {τ : Types} {O : Type} {RO : O → Type} (X : Scheme τ O RO) (bad i z) (p : Prog O RO α) :
    (onOracles p).serve (X.link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem answer_ok {τ : Types} {O : Type} {RO : O → Type} {X : Scheme τ O RO} (M : Model X) {g : Config X} {i run x}
    (ok : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ c, ¬ g.log.Started i run c)) : M.answer (.step i run x) g =
    sample X.coins >>= fun c => (fun r => (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩)) <$>
      (X.step i run x c (g.state i)).serve (X.link g.log.Corrupt i) g.shared := if_pos ok
theorem action_raised {c : Core E L} {j : Party} (seat : c.seat = (0, j)) (pk : c.table.pk = t.pk) {x x'} (e : reads L t x = some x') :
    action (CT := kem.CT) c (raised (kem := kem) 0 x) = some (.sign x') := by
  rcases x with (_ | _ | ⟨h, signers, msg, _ | ⟨rid, I⟩⟩ | _ | (_ | _)) | x
  case inr => cases x <;> cases e <;> rfl
  case inl.sign.inr =>
    obtain rfl : h = _ := share_of (q := ⟨h, signers, msg, .inr (rid, I)⟩) (congrArg Option.isSome e)
    obtain rfl := Option.some.inj ((if_pos rfl).symm.trans e)
    unfold action raised
    dsimp only
    rw [seat, pk, if_pos ⟨rfl, fun s z => by obtain ⟨i, -, rfl⟩ := mem_image.1 z; rfl⟩, image_image]
    exact congrArg (fun S => some (Action.sign (.sign S rid I msg))) image_id'
  all_goals cases e <;> rfl
variable (F) in
/-- The signing code on the keys k, with its oracle calls in this game. -/
def coded (k : Party → Key) (p : Code E α) : Prog (Query kem.CT) Query.Ans α := p.via fun x => (Adaptive.answers F.base k x).via lift
theorem serve_signing (ek i) (ρ : Ring kem) (p : Code E α) : (p.via signing).serve (answers F ek i) ρ = (·, ρ) <$> coded F ρ.held p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => cases x; exacts [congrArg (Prog.ask _) (funext ih), ih _, congrArg (Prog.ask _) (funext ih)]
variable (t) in
/-- The party's history h in that game is the history m of the machine in this one. -/
def Beside (i : Party) (h : State E × List (State E)) (m : History E L kem) : Prop := h = (party m.1, m.2.map party) ∧
  m.1.1.seat = (0, i) ∧ m.1.1.table.pk = t.pk ∧ ∃ s, m.1.1.held = some s ∧ s.secrets.table.pk = t.pk ∧ s.secrets.T = L.t 0 ∧ s.secrets.N = L.n 0
theorem one_step {p : Secrets} {runs batch k l i run x x'} (e : input { p with keys := k } x = some x') :
    (One F).step i run x () (⟨{ p with keys := k }, runs, batch⟩, l) = onOracles ((fun y => ((y.1, Graupel.notes y.1),
      { y.2 with secrets := { p with keys := k } }, ⟨{ p with keys := k }, runs, batch⟩ :: l)) <$>
        (step ⟨p, runs, batch⟩ run x').via (Adaptive.answers F.base k)) := by
  unfold One Adaptive.scheme
  dsimp only
  rw [e, Option.elim_some, Out.step_keys, via_map, Functor.map_map]; rfl
theorem two_step {m : History E L kem} {i p runs batch run y x'} (held : m.1.1.held = some ⟨p, runs, batch⟩)
    (act : ∀ ek, action (knowing F ek m.1.1) y = some (.sign x')) (bad z) : ∃ z' ek, ((scheme F).step (0, i) run y () m).serve ((scheme F).link bad (0, i)) z =
    (fun r => (((.inl r.1, notes m.1.1.table.pk (Sum.inl r.1 : _ ⊕ Reply kem.CT)), ({ knowing F ek m.1.1 with held := some { r.2 with secrets := p } }, m.1.2), m.1 :: m.2), z')) <$>
      coded F m.1.2.held (step ⟨p, runs, batch⟩ run x') := by
  refine ⟨Roll.after bad z (.inr (told y)), (Roll.after bad z (.inr (told y))).1, (serve_oracles (scheme F) ..).trans ?_⟩
  rw [Core.step, act]
  show _ <$> _ <$> ((Core.held m.1.1).elim _ _ : Reshare.Steps ..).serve _ _ = _
  rw [held, Option.elim_some, serve_map, serve_signing]
  conv_lhs => rw [show step ⟨p, runs, batch⟩ run x' = _ from Out.step_keys p.keys p runs batch run x', coded, via_map]
  simp only [Functor.map_map]
  exact (congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)
theorem lock_step {w : Config (One F)} {v : Config (scheme F)} {i run x x'} (ok : Falls.Steps F.base _ _ w.log i run x)
    (h : Logs t w.log v.log) (b : Beside t i (w.state i) (v.state (0, i))) (e : reads L t x = some x') :
    Lock (fun r r' => ∃ o, r.1 = some (o, Graupel.notes o) ∧ r'.1 = some (.inl o, notes t.pk (Sum.inl o : _ ⊕ Reply kem.CT)) ∧
        r.2.log = w.log.add (.step i run x o (Graupel.notes o)) ∧ Logs t r.2.log r'.2.log ∧ Beside t i (r.2.state i) (r'.2.state (0, i)) ∧
        ∀ j, j ≠ i → r.2.state j = w.state j ∧ r'.2.state (0, j) = v.state (0, j))
      (((Adaptive.model F.base _ _).answer (.step i run x) w).via lift) ((model F).answer (.step (0, i) run (raised 0 x)) v) := by
  have a : (reads L t x).isSome := congrArg Option.isSome e
  obtain ⟨st, seat, pk, ⟨p, runs, batch⟩, held, pk', eT, eN⟩ := b
  refine .same ((Prog.Same.of_eq (answer_ok _ ok)).trans (.sample_pure () _) |>.via _)
    ((Prog.Same.of_eq (answer_ok _ (h.steps a ok))).trans (.sample_pure () _)) ?_
  have mine : party (v.state (0, i)).1 = ⟨{ p with keys := (v.state (0, i)).1.2.held }, runs, batch⟩ := by rw [party, held]; rfl
  obtain ⟨z', ek, two⟩ := two_step (i := i) (run := run) held (fun ek => action_raised (c := knowing F ek _) seat pk e) v.log.Corrupt v.shared
  have one := one_step (F := F) (p := p) (k := (v.state (0, i)).1.2.held) (runs := runs) (batch := batch) (l := (v.state (0, i)).2.map party)
    (i := i) (run := run) ((input_eq (t := t) pk' eT eN x).trans e)
  rw [← mine, ← st] at one
  refine .same (.of_eq ((congrArg (fun q => Prog.via lift (_ <$> Prog.serve _ q _)) one).trans ?_)) (.of_eq ((congrArg (_ <$> ·) two).trans (Functor.map_map ..)))
    (.both (coded F (v.state (0, i)).1.2.held (step ⟨p, runs, batch⟩ run x')) (u := fun y => (some (y.1, Graupel.notes y.1),
      ⟨w.log.add (.step i run x y.1 (Graupel.notes y.1)), @update _ _ (fun a b => propDecidable (a = b)) w.state i
        ({ y.2 with secrets := { p with keys := (v.state (0, i)).1.2.held } }, party (v.state (0, i)).1 :: (v.state (0, i)).2.map party), w.shared⟩))
      fun y => ⟨y.1, rfl, by rw [← pk], rfl, pk ▸ h.step a, ?_, fun j n => ⟨dif_neg n, dif_neg fun u => n (congrArg Prod.snd u)⟩⟩)
  · refine (congrArg (fun q => Prog.via lift (_ <$> q)) ((serve_oracles (One F) ..).trans (Functor.map_map ..))).trans ?_
    exact (congrArg _ (Functor.map_map ..)).trans ((via_map ..).trans (congrArg _ (via_via ..)))
  · exact (congrArg₂ (Beside t i) (dif_pos rfl) (dif_pos rfl)).mpr ⟨rfl, seat, pk, _, rfl, pk', eT, eN⟩

/-! ## One call -/
/-- The test does not read the stored keys. -/
def Blind (test : Test E) : Prop := ∀ κ (p : Secrets) k, test κ { p with keys := k } = test κ p
def entry (e : Graupel.Release.Entry) : Release.Entry L := ((0, e.1), e.2)
theorem entries_none {test κ w i run x y} (h : y = none ∨ y = some (.refused, [])) :
    Adaptive.After.entries F.base (L.t 0) (L.n 0) test κ w (.step i run x) y = [] := by
  rcases h with rfl | rfl <;> rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
theorem entries_up {test : Test E} (blind : Blind test) {κ} {w : Config (One F)} {v : Config (scheme F)} {i run x o n n'}
    (b : Beside t i (w.state i) (v.state (0, i))) : entries F test κ (fun s => (v.state s).1.1) (.step (0, i) run (raised 0 x)) (some (.inl o, n')) =
    (Adaptive.After.entries F.base _ _ test κ w (.step i run x) (some (o, n))).map entry := by
  obtain ⟨st, -, -, s, held, -⟩ := b
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | v')
  any_goals rfl
  cases o
  any_goals rfl
  unfold entries Adaptive.After.entries raised
  dsimp only
  rw [st, party, held]
  dsimp only [Option.elim]
  cases s.run run
  any_goals rfl
  rw [List.map_filterMap]
  refine List.filterMap_congr fun a _ => ?_
  simp only [Option.map_bind, comp_def]
  refine congrArg _ (funext fun k => congrArg _ (funext fun l => ?_))
  by_cases u : test κ s.secrets a k l
  · exact (if_pos u).trans (Eq.symm ((congrArg (Option.map entry) (if_pos ((blind κ s.secrets _).symm ▸ u :))).trans rfl))
  · exact (if_neg u).trans (Eq.symm ((congrArg (Option.map entry) (if_neg ((blind κ s.secrets _).symm ▸ u :))).trans rfl))
variable (F) in
/-- The parties of that game at the start. -/
def dealtAt (k : AfterKeygen.Rings L kem) (t : Table) (x : Party → RQ) (i : Party) : State E × List (State E) :=
  (⟨⟨i, L.t 0, L.n 0, t, F.base.hash (.sharing t.toPublished (L.t 0) (L.n 0)), x i, (k.2 (0, i)).held⟩, fun _ => .idle, fun _ => none⟩, [])
/-- The state s of that game, and the states of the counterpart and of this game. -/
def Near (k : AfterKeygen.Rings L kem) (t : Table) (x : Party → RQ) (s : Adaptive.After.Play F.base (L.t 0) (L.n 0)) (u : Seen F × Play F) : Prop :=
  ∃ t' v f, u = (⟨s.chosen, s.changed, t', s.g.log.events⟩, ⟨s.chosen, s.changed, s.κ, none, v, s.record.map entry, f⟩) ∧
    (s.κ.table.pk = t.pk ∧ t'.pk = t.pk) ∧ Logs t s.g.log v.log ∧
    if s.changed then ∀ i, Beside t i (s.g.state i) (v.state (0, i)) else s.g.state = dealtAt F k t x ∧ v.state = first F k t 0 x
variable (F S) in
/-- The counterpart and this game as one host. -/
def joint (test : Test E) (xs : Party → RQ) (x : OneCall F S) (u : Seen F × Play F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relaying F S x u.1).serve (answer F S test xs) u.2
variable {test : Test E} {k : AfterKeygen.Rings L kem} {xs : Party → RQ}
variable (S test k t xs) in
/-- Both games answer the call in step. -/
def Locked (x : OneCall F S) : Prop := ∀ s u, Near k t xs s u →
  Lock (fun r r' => r.1 = r'.1 ∧ Near k t xs r.2 r'.2) ((Adaptive.After.answer S F.base _ _ test x s).via lift) (joint F S test xs x u)
theorem serve_ask {β : Type} (x : Call F S) (φ : Replies F S x → β × Seen F) (u : Play F) : (fun r => (r.1.1, r.1.2, r.2)) <$>
    (Prog.ask x fun r => .ret (φ r)).serve (answer F S test xs) u = (fun r => ((φ r.1).1, (φ r.1).2, r.2)) <$> answer F S test xs x u :=
  map_bind ..
theorem locked_step (blind : Blind test) (i run x) : Locked S t test k xs (.inl (.inl (Move.step (S := One F) i run x))) := by
  rintro ⟨a, b, κ, w, l⟩ _ ⟨t', v, f, rfl, pk, logs, state⟩
  have keeps {y} (z : Seen F) (e : y = none ∨ y = some (.refused, [])) : (z, (⟨a, true, κ, none, v, l.map entry, f⟩ : Play F)) = (z, ⟨a, true, κ, none, v,
      (Adaptive.After.entries F.base _ _ test κ w (.step i run x) y ++ l).map entry, f⟩) := by rw [entries_none e]; rfl
  have skip {b u} (no : ¬ (b = true ∧ Falls.Steps F.base _ _ w.log i run x)) : joint F S test xs (.inl (.inl (.step i run x)))
      (⟨a, b, t', w.log.events⟩, u) = pure (none, ⟨a, b, t', w.log.events⟩, u) := congrArg (fun q => _ <$> Prog.serve _ q _) (if_neg no)
  cases b
  · exact .same (.refl _) (.of_eq (skip nofun)) (.pure ⟨rfl, _, _, _, rfl, pk, logs, state⟩)
  by_cases ok : Falls.Steps F.base _ _ w.log i run x
  swap
  · exact .same (.of_eq (congrArg (fun q => Prog.via lift (_ <$> q)) (if_neg ok))) (.of_eq (skip fun u => ok u.2))
      (.pure ⟨rfl, _, _, _, keeps _ (.inl rfl), pk, logs, state⟩)
  refine .same (.refl _) (.of_eq (congrArg (fun q => _ <$> Prog.serve _ q _) (if_pos ⟨rfl, ok⟩))) ?_
  rw [input_eq (L := L) (p := ⟨i, L.t 0, L.n 0, t', 0, 0, 0⟩) pk.2 rfl rfl x]
  cases e : reads L t x with
  | none =>
    obtain ⟨own, -, -, s, held, pk', eT, eN⟩ := state i
    have none : input (w.state i).1.secrets x = none := by rw [own, party, held]; exact (input_eq (t := t) pk' eT eN x).trans e
    have one : (One F).step i run x () (w.state i) = pure ((.refused, []), w.state i) := congrArg (fun q => onOracles (Option.elim q _ _)) none
    refine .same (((Prog.Same.of_eq (answer_ok (g := w) _ ok)).trans ((Prog.Same.sample_pure () _).trans (.of_eq
      (congrArg (fun q => _ <$> Prog.serve _ q _) one)))).map _ |>.via _) (.refl _)
      (.pure ⟨rfl, _, _, _, keeps _ (.inr rfl), pk, logs.skip (by simp [e]), fun j => ?_⟩)
    exact (congrArg (Beside t j · _) (congrFun (@update_eq_self _ _ (fun a b => propDecidable (a = b)) i w.state) j)).mpr (state j)
  | some x' =>
    refine .same (.of_eq (via_map ..)) (.of_eq ((serve_ask (.inl (.inl (.step (0, i) run (raised 0 x)))) _ _).trans (Functor.map_map ..)))
      ((lock_step ok logs (state i) e).bind ?_)
    rintro ⟨_, w'⟩ ⟨_, v'⟩ ⟨o, rfl, rfl, log, logs', own, rest⟩
    refine .pure ⟨rfl, t', v', handles F (fun s => (v.state s).1.1) (.step (0, i) run (raised 0 x))
      (some (.inl o, notes t.pk (Sum.inl o : _ ⊕ Reply kem.CT))) ++ f, ?_, pk, logs', fun j => ?_⟩
    · exact congrArg₂ (fun y z => ((⟨a, true, t', y⟩ : Seen F), (⟨a, true, κ, none, v', z, _⟩ : Play F))) (congrArg (·.events) log.symm)
        ((congrArg (· ++ _) (entries_up blind (state i))).trans (List.map_append ..).symm)
    · by_cases n : j = i
      · exact n ▸ own
      · exact (rest j n).1 ▸ (rest j n).2 ▸ state j
theorem locked_fall (i) : Locked S t test k xs (.inl (.inl (Move.corrupt (S := One F) i))) := by
  rintro ⟨a, b, κ, w, l⟩ _ ⟨t', v, f, rfl, pk, logs, state⟩
  by_cases ok : (Adaptive.model F.base _ _).corruptible w.log i ∧ ¬ w.log.Corrupt i
  swap
  · have one : (Adaptive.model F.base _ _).answer (.corrupt i) w = pure (none, w) := congrArg pure (if_neg ok)
    refine .same (.refl _) (.of_eq (congrArg (fun q => _ <$> Prog.serve _ q _) (if_neg ok))) ?_
    cases b
    exacts [.same (.of_eq (congrArg (fun q => Prog.via lift (_ <$> _ <$> q)) one)) (.refl _) (.pure ⟨rfl, _, _, _, rfl, pk, logs, state⟩),
      .same (.of_eq (congrArg (fun q => Prog.via lift (_ <$> q)) one)) (.refl _) (.pure ⟨rfl, _, _, _, rfl, pk, logs, state⟩)]
  have one : (Adaptive.model F.base _ _).answer (.corrupt i) w = pure (some (w.state i), { w with log := w.log.add (.corrupt i) }) :=
    congrArg pure (if_pos ok)
  have two : (model F).answer (.corrupt (0, i)) v = pure (some (v.state (0, i)), { v with log := v.log.add (.corrupt (0, i)) }) :=
    congrArg pure (if_pos ⟨trivial, fun u => ok.2 (logs.corrupt.1 u).2⟩)
  refine .same (.refl _) (.of_eq ((congrArg (fun q => _ <$> Prog.serve _ q _) (if_pos ok)).trans (serve_ask (.inl (.inl (.corrupt (0, i)))) _ _))) ?_
  cases b
  · refine .same (.of_eq (congrArg (fun q => Prog.via lift (_ <$> _ <$> q)) one)) (.of_eq (congrArg (fun q => _ <$> _ <$> _ <$> q) two)) ?_
    refine .pure ⟨?_, _, _, _, rfl, pk, logs.fall ok.1, state⟩
    exact (congrArg (fun h => some (Adaptive.After.bare h)) (congrFun state.1 i)).trans
      (congrArg (fun m : History E L kem => some (party (bare m).1, (bare m).2.map party)) (congrFun state.2 (0, i)).symm)
  · refine .same (.of_eq (congrArg (fun q => Prog.via lift (_ <$> q)) one)) (.of_eq (congrArg (fun q => _ <$> _ <$> q) two)) ?_
    exact .pure ⟨congrArg some (state i).1, _, _, _, rfl, pk, logs.fall ok.1, state⟩
theorem locked_change {d : Change} (none : d.handle = none) : Locked (F := F) S t test k xs (.inl (.inr d)) := by
  rintro ⟨a, b, κ, w, l⟩ _ ⟨t', v, f, rfl, pk, logs, state⟩
  cases a <;> cases b
  any_goals exact .pure ⟨rfl, _, _, _, rfl, pk, logs, state⟩
  refine .pure ⟨rfl, t', changed F d κ.table xs v, f, by rw [← none]; rfl, pk, ⟨logs.events, logs.noted, logs.few, pk.1, pk.1⟩,
    fun i => ⟨?_, rfl, pk.1, _, rfl, pk.1, rfl, rfl⟩⟩
  unfold Adaptive.After.changed changed
  rw [state.1, state.2]
  refine congrArg₂ (fun y z => ((⟨⟨i, _, _, _, y, _, z⟩, _, _⟩ : State E), [])) (by rw [Adaptive.After.handle, none]; rfl) (funext fun j => ?_)
  show _ = (picked v.log.Corrupt d.keys (0, i) (k.2 (0, i))).held j
  simp only [picked, logs.corrupt, true_and, ite_not]; rfl
theorem locked (blind : Blind test) (x : OneCall F S) (no : picks F S x = false) : Locked S t test k xs x := by
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨_, x⟩) | d) | c
  · rintro ⟨a, b, κ, w, l⟩ _ ⟨t', v, f, rfl, h⟩
    cases b <;> cases z <;> exact .ask _ fun _ => .pure ⟨rfl, _, _, _, rfl, h⟩
  exacts [locked_step blind i run x, locked_fall _, x.elim, locked_change (by simpa [picks] using no), by
    rintro ⟨a, b, κ, w, l⟩ _ ⟨t', v, f, rfl, h⟩
    cases a
    exacts [.draw _ fun _ _ => .pure ⟨rfl, _, _, _, rfl, h⟩, .pure ⟨rfl, _, _, _, rfl, h⟩]]
end Graupel.Reshare.Moves.Control.Single
