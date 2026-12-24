import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Prepare.All
import Refine.Freshet.Proof.Holding
import Refine.Freshet.Proof.Members
import Refine.Freshet.Proof.Card
import Refine.Freshet.Proof.Notarization
/-! # The calls of the crate are the steps of the specification -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

/-- A Rust state keeps its invariant for the group g, on which it began. -/
def Proc.Good (g : Group) : Proc → Prop
  | .greeted x => bytes x.group.val = g.mark ∧ GreetedGood g x
  | .joined x => bytes x.session.group.val = g.mark ∧ (joinedOf x).Ok g
  | .dealt x => bytes x.session.group.val = g.mark ∧ DealtGood g x
  | .checked x => bytes x.session.group.val = g.mark ∧ CheckedGood g x
  | .echoed x => bytes x.session.group.val = g.mark ∧ EchoedGood g x
  | .spared x => bytes x.earlier.session.group.val = g.mark ∧ SparedGood g x
  | .planned x => bytes x.earlier.earlier.session.group.val = g.mark ∧ PlannedGood g x
  | .opened x => bytes x.session.group.val = g.mark ∧ OpenedGood g x
  | .voter T h => TableGood T ∧ (tableOf T).s = g.s ∧ HoldingGood (tableOf T) h ∧ h.tab = T.tab
  | _ => True
namespace Run
open Refine.RangeKeys (Gives)
variable {O : Oracles} {g : Group}

omit [Lock] in
theorem ok_of_bind {ε α β : Type} {r : Except ε α} {f : α → Except ε β} {b : β} (h : (r >>= f) = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
omit [Lock] in
theorem of_map {ε α : Type} {r : Except ε α} {u : Unit} {b : α} (h : ((), ·) <$> r = .ok (u, b)) : r = .ok b := by
  cases r <;> cases h; rfl
omit [Lock] in
theorem value_ok {α : Type} {r : Result α} {x : α} (h : r = .ok x) : value r = some x := by
  have e : ∃ a, r = .ok a := ⟨x, h⟩
  simp only [value, dif_pos e]
  exact congrArg some (by simpa using (h.symm.trans e.choose_spec).symm)
/-- The process is good, and it reads with the reply as y. -/
abbrev Ends (g : Group) (y : Local × Told) (z : Proc × Told) : Prop := z.1.Good g ∧ (z.1.read, z.2) = y
omit [Lock] in
theorem onward_spec {α β : Type} {p : Proc} {r : Result (core.result.Result α freshet.Abort)} {f : α → Result (Proc × Told)}
    {F : α → β} {I : α → Prop} {s : Except Spec.Abort β} {k : β → Local × List Bytes × Option Bytes}
    (hr : r ⦃ y => Gives id F I y s ⦄) (hp : p.Good g)
    (hf : ∀ a, s = .ok (F a) → I a → f a ⦃ z => Ends g ((k (F a)).1, some (.ok (k (F a)).2)) z ⦄) :
    onward p r f ⦃ z => Ends g (next p.read s k) z ⦄ := by
  refine spec_bind hr ?_
  rintro (a | e) h
  · rw [h.1]; exact hf a h.1 h.2
  · rw [show s = _ from h]; exact (spec_ok _).2 ⟨hp, rfl⟩
omit [Lock] in
/-- A call that changes a state in place. -/
theorem steps_spec {α β σ τ : Type} {P : σ → Proc} {x : σ} {r : Result (core.result.Result α freshet.Abort × σ)}
    {f : core.result.Result α freshet.Abort × σ → α → Result (Proc × Told)} {F : α → β} {G : σ → τ} {I : σ → Prop}
    {s : Except Spec.Abort (β × τ)} {k : β × τ → Local × List Bytes × Option Bytes}
    (hr : r ⦃ u y => Steps F G I x u y s ⦄) (hp : (P x).Good g)
    (hf : ∀ a y, s = .ok (F a, G y) → I y → f (.Ok a, y) a ⦃ z => Ends g ((k (F a, G y)).1, some (.ok (k (F a, G y)).2)) z ⦄) :
    (r >>= fun y => onward (P y.2) (.ok y.1) (f y)) ⦃ z => Ends g (next (P x).read s k) z ⦄ := by
  refine spec_bind hr ?_
  rintro ⟨a | e, y⟩ h
  · have h : s = .ok (F a, G y) ∧ I y := h
    rw [h.1, onward, bind_tc_ok]; exact hf a y h.1 h.2
  · have h : s = .error e ∧ y = x := h
    rw [h.1, h.2, onward, bind_tc_ok]; exact (spec_ok _).2 ⟨hp, rfl⟩
omit [Lock] in
theorem tell_spec {p : Proc} (hp : p.Good g) (reply : List Bytes) : tell p reply ⦃ z => Ends g (p.read, some (.ok (reply, none))) z ⦄ :=
  (spec_ok _).2 ⟨hp, rfl⟩
omit [Lock] in
theorem signed_spec [X : Ext] {grp : prepare.shape.Group} (hon : On X O grp g) (me : Usize) {p : Proc} (hp : p.Good g) (reply : List Bytes)
    (body : alloc.vec.Vec U8) (h : (bytes body.val).length < 2 ^ 61) :
    tellSigned grp me p reply body ⦃ z => Ends g (p.read, some (.ok (reply, some (stringOf g me.val (bytes body.val))))) z ⦄ := by
  refine spec_bind (message_spec hon.wide grp.members me body.deref (by rw [deref_val, ← bytes_length]; omega)) fun m hm => ?_
  rw [hm, deref_val, hon.group.members]
  exact (spec_ok _).2 ⟨hp, rfl⟩

/-! ## What the steps keep -/
section Keeps
omit [Lock]
theorem hello_group {me seed lasting y} (e : hello O g me seed lasting = .ok y) : y.1.group = g.mark := by
  unfold hello at e
  split_ifs at e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases e; rfl
theorem join_facts {x : Greeted} {sh lives seed lasting y} (e : x.join O g sh lives seed lasting = .ok y) :
    y.1.session.group = x.group ∧ y.2.2.length = 65 := by
  unfold Greeted.join at e
  split_ifs at e
  cases e; exact ⟨rfl, by simp [joinBody, bytesG, Refine.Nilas.first]⟩
theorem deal_session {x : Joined} {req seed lasting y} (e : x.deal O g req seed lasting = .ok y) : y.1.session = x.session := by
  obtain ⟨d, hd, e⟩ := ok_of_bind e
  obtain ⟨_, -, hd⟩ := ok_of_bind hd
  obtain ⟨_, -, hd⟩ := ok_of_bind hd
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases hd
  split at e <;> cases e
  rfl
theorem take_session {x : Dealt} {i front pc y} (e : x.take O g i front pc = .ok y) : y.2.session = x.session := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  split_ifs at e
  · split at e <;> cases e <;> rfl
  · cases e; rfl
theorem echo_session {x : Checked} {req y} (e : x.echo O g req = .ok y) : y.1.session = x.session := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  dsimp only at e
  split_ifs at e
  cases e; rfl
theorem spares_earlier {x : DealEchoed} {tags y} (e : x.spares O g tags = .ok y) : y.1.earlier = x := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases e; rfl
theorem plan_earlier {x : Spared} {req y} (e : x.echo O g req = .ok y) : y.1.earlier = x := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases e; rfl
theorem open_session {x : PlanEchoed} {tags y} (e : x.open O g tags = .ok y) : y.1.session = x.earlier.earlier.session := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases e; rfl
theorem readTable_s {s x T} (e : readTable O s x = .ok T) : T.s = s := by
  obtain ⟨⟨τ, a⟩, -, e⟩ := ok_of_bind e
  dsimp only at e
  split_ifs at e
  cases e; rfl
theorem load_tab {T x h} (e : load T x = .ok h) : h.tab = T.tab := by
  unfold load at e
  split_ifs at e
  cases e; rfl
theorem pass_tab {h : Holding} {T v y} (final : Bool) (e : (if final then h.passFinal T v else h.pass T v) = .ok y) : y.tab = h.tab := by
  split at e <;> obtain ⟨_, -, e⟩ := ok_of_bind e <;> split at e
  · obtain ⟨_, -, e⟩ := ok_of_bind e; cases e; rfl
  · cases e; rfl
  · obtain ⟨_, -, e⟩ := ok_of_bind e; cases e; rfl
  · cases e; rfl
end Keeps
theorem vouch_facts {x : Prepare.Opened} {req columns seed lasting y} (e : x.vouch O g req columns seed lasting = .ok y) :
    y.table.s = g.s ∧ y.body = vouchBody g.m y.table.tab y.table.terms := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  split at e
  · cases e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨T, hT, e⟩ := ok_of_bind e
  have hs := readTable_s hT
  split_ifs at e <;> obtain ⟨_, -, e⟩ := ok_of_bind e <;> cases e <;> exact ⟨hs, rfl⟩
theorem notarize_tab {h : Holding} {T M y} (e : h.notarize O T M = .ok y) : y.2.tab = h.tab := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases e; rfl
theorem finalize_tab {h : Holding} {T M o y} (e : h.finalize O T M o = .ok y) : y.2.tab = h.tab := by
  obtain ⟨_, -, e⟩ := ok_of_bind e
  split_ifs at e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  obtain ⟨_, -, e⟩ := ok_of_bind e
  cases e; rfl
omit [Lock] in
/-- A voter stays good when its holding keeps the digest. -/
theorem voter_good {T : table.Table} {h y : holding.Holding} (hp : (Proc.voter T h).Good g) (o : Refine.Freshet.Own T y)
    (e : (holdingOf y).tab = (holdingOf h).tab) : (Proc.voter T y).Good g :=
  have e : y.tab = T.tab := (Aeneas.Std.Array.ext _ _ (bytes_inj.1 e)).trans hp.2.2.2
  ⟨hp.1, hp.2.1, o e, e⟩

theorem run_spec [X : Ext] {grp : prepare.shape.Group} (hon : On X O grp g) (sh : prepare.shape.Shape) (me : Usize)
    (seed : A64) (lasting : A32) {p : Proc} (hp : p.Good g) {c : Ask} (hc : c.Fits) :
    run grp sh me seed lasting p c ⦃ z => Ends g (step O g (shapeOf sh) me.val (bytes seed.val) (bytes lasting.val) p.read c) z ⦄ := by
  have D := dealings O g grp hon seed lasting
  have U : Under X O grp.setting g.s := ⟨hon.wide, hon.runs, hon.group.setting⟩
  have big := max_eq hon.wide
  unfold run
  split
  · exact onward_spec (Dealings.hello_spec hon.at seed lasting me) trivial fun y e h => tell_spec (p := .greeted y.1) ⟨hello_group e, h⟩ _
  · next x _ lives =>
    refine onward_spec ((D lives).2.1 x sh fun _ => hp.2) trivial fun y e h => ?_
    have := join_facts e
    exact signed_spec hon me (p := .joined y.1) ⟨this.1.trans hp.1, h⟩ _ _ (by have : (bytes y.2.2.val).length = 65 := this.2; omega)
  · next x req =>
    exact onward_spec ((D req).2.2.2.1 x fun _ => hp.2).2 trivial fun y e h =>
      tell_spec (p := .dealt y.1) ⟨(congrArg Session.group (deal_session e)).trans hp.1, h⟩ _
  · next x i front pc =>
    refine steps_spec (P := .dealt) (f := fun y v => tell (.dealt y.2) [[byte v]]) ((D front).2.2.2.2.2.1 x i pc fun _ => hp.2) hp
      fun v y e h => ?_
    rw [← le_one]
    exact tell_spec (p := .dealt y) ⟨(congrArg Session.group (take_session e)).trans hp.1, h⟩ _
  · next x =>
    refine spec_bind (Dealings.check_spec hon.at x hp.2) ?_
    rintro ⟨y, r⟩ h
    have h : (checkedOf y, bytes r.val) = (dealtOf x).check ∧ CheckedGood g y := h
    refine (spec_ok _).2 ⟨⟨(congrArg (·.1.session.group) h.1).trans hp.1, h.2⟩, ?_⟩
    show (Local.checked (checkedOf y), some (Except.ok ([bytes r.val], none))) = (Local.checked (dealtOf x).check.1, _)
    rw [← h.1]
  · next x req =>
    exact onward_spec ((decisions O g grp hon req hc).1 x fun _ => hp.2) trivial fun y e h =>
      tell_spec (p := .echoed y.1) ⟨(congrArg Session.group (echo_session e)).trans hp.1, h⟩ _
  · next x req =>
    exact onward_spec ((decisions O g grp hon req hc).2.1 x fun _ => hp.2) trivial fun y e h =>
      tell_spec (p := .spared y.1) ⟨(congrArg (·.session.group) (spares_earlier e)).trans hp.1, h⟩ _
  · next x req =>
    exact onward_spec ((decisions O g grp hon req hc).2.2.1 x fun _ => hp.2).1 hp fun y e h => tell_spec hp _
  · next x req =>
    exact onward_spec ((decisions O g grp hon req hc).2.2.1 x fun _ => hp.2).2 trivial fun y e h =>
      tell_spec (p := .planned y.1) ⟨(congrArg (·.earlier.session.group) (plan_earlier e)).trans hp.1, h⟩ _
  · next x req =>
    exact onward_spec ((decisions O g grp hon req hc).2.2.2.1 x fun _ => hp.2) trivial fun y e h =>
      tell_spec (p := .opened y.1) ⟨(congrArg Session.group (open_session e)).trans hp.1, h⟩ _
  · next x req columns =>
    refine spec_bind ((Prepare.vouches O g grp hon req).1 x columns seed lasting (fun _ => hp.2) hc) ?_
    rintro (y | e) h
    · obtain ⟨hs, hb⟩ := vouch_facts h.1
      have good : TableGood y.table := h.2
      refine spec_bind (((votes O).2.2 y.table hon.wide hon.runs good).1 y.holding) ?_
      simp only [Proc.read, step]
      rw [h.1]
      rintro (z | e) l
      · have l1 : load (finishedOf y).table (finishedOf y).holding = _ := l.1
        have tab : z.tab = y.table.tab := Aeneas.Std.Array.ext _ _ (bytes_inj.1 (load_tab l1))
        rw [show (Except.ok (finishedOf y) >>= fun y => (y, ·) <$> load y.table y.holding) = .ok (finishedOf y, holdingOf z) from
          congrArg (Functor.map fun z => (finishedOf y, z)) l1]
        refine signed_spec hon me (p := .voter y.table z) ⟨good, hs, l.2, tab⟩ _ _ ?_
        obtain ⟨-, n, k, kl⟩ := good.ok.1
        have := (keyCount_ok k).2.2.2.2.2.2
        have t : (tableOf y.table).tab.length = 64 := by rw [tableOf, bytes_length]; exact y.table.tab.property
        have m : g.m.hash.length = 64 := by rw [← hon.group.members, membersOf, bytes_length]; exact grp.members.hash.property
        have hb : bytes y.body.val = vouchBody g.m (tableOf y.table).tab (tableOf y.table).terms := hb
        rw [hb]
        simp only [vouchBody, Terms.bytes, be, List.length_append, List.length_reverse, le_length, List.length_singleton, t, m, kl]
        omega
      · have l1 : load (finishedOf y).table (finishedOf y).holding = _ := l
        rw [show (Except.ok (finishedOf y) >>= fun y => (y, ·) <$> load y.table y.holding) = .error e from
          congrArg (Functor.map fun z => (finishedOf y, z)) l1]
        exact (spec_ok _).2 ⟨trivial, rfl⟩
    · simp only [Proc.read, step]
      rw [show Opened.vouch O g _ _ _ _ _ = _ from h]
      exact (spec_ok _).2 ⟨trivial, rfl⟩
  · next T h M =>
    have hM : M.val.length < 2 ^ 60 := hc
    have sM : Short M.val := by unfold Short; omega
    refine steps_spec (P := .voter T) (f := fun y vote => vec ((bytes vote.val).take 32) >>= fun c =>
      notarization.statement T.tab c.deref M >>= tellSigned grp me (.voter T y.2) [bytes vote.val])
      ((((votes O).2.2 T hon.wide hon.runs hp.1).2 h fun _ => hp.2.2.1).2 M sM).1 hp fun v y e o => ?_
    refine spec_bind (vec_spec _ (by rw [List.length_take]; omega)) fun c hc => ?_
    have cl : c.val.length ≤ 32 := by rw [← bytes_length, hc, List.length_take]; omega
    refine spec_bind (((notarizations O g.s grp.setting U).1 M c.deref sM).2.2 T.tab (by unfold Short; rw [deref_val]; omega)) fun b hb => ?_
    rw [deref_val, hc] at hb
    have t : T.tab.val.length = 64 := T.tab.property
    have := signed_spec hon me (voter_good hp o (notarize_tab e)) [bytes v.val] b (by
      rw [hb]; simp only [statement, List.length_append, bytes_length, List.length_singleton, List.length_take, t]; omega)
    rw [hb] at this
    exact this
  · next T h M b =>
    have hM : M.val.length < 2 ^ 60 := hc
    have sM : Short M.val := by unfold Short; omega
    refine spec_bind (((notarizations O g.s grp.setting U).1 M b sM).2.1 grp.members (hon.group.members ▸ hon.fit)) ?_
    simp only [Proc.read, step]
    rw [hon.group.members]
    rintro (o | e) c
    · rw [c.1]
      exact steps_spec (P := .voter T) (f := fun y vote => tell (.voter T y.2) [bytes vote.val])
        (k := fun y => (.voter (tableOf T) y.2, [y.1], none))
        (((((votes O).2.2 T hon.wide hon.runs hp.1).2 h fun _ => hp.2.2.1).2 M sM).2 o
          (c.2.trans (congrArg (·.n) hp.2.1).symm)) hp fun v y e o =>
          tell_spec (voter_good hp o (finalize_tab e)) _
    · rw [show checkClaim O g.s _ _ _ = _ from c]
      exact (spec_ok _).2 ⟨hp, rfl⟩
  · next T h final view =>
    have V := (((votes O).2.2 T hon.wide hon.runs hp.1).2 h fun _ => hp.2.2.1).1 view
    have := steps_spec (g := g) (P := .voter T) (f := fun y _ => tell (.voter T y.2) []) (k := fun y => (.voter (tableOf T) y.2, [], none))
      (r := if final then h.pass_final T view else h.pass T view) (x := h) (F := id) (G := holdingOf) (I := Refine.Freshet.Own T)
      (s := ((), ·) <$> if final then (holdingOf h).passFinal (tableOf T) view.val else (holdingOf h).pass (tableOf T) view.val)
      (by cases final; exact V.1; exact V.2) hp fun v y e o => tell_spec (voter_good hp o (pass_tab final (of_map e))) _
    refine spec_mono this fun z hz => ?_
    simp only [Proc.read, step] at hz ⊢
    revert hz; generalize (if final = true then _ else _ : Except _ _) = r; intro hz; cases r <;> exact hz
  · refine (spec_ok _).2 ⟨hp, ?_⟩
    cases p <;> cases c <;> first | rfl | (exfalso; solve_by_elim)

theorem runs_of (ok : Y.Ok) {O : Oracles} (h1 : O.kemKey = Y.O.kemKey) (h2 : O.encaps = Y.O.encaps) (h3 : O.decaps = Y.O.decaps)
    (h4 : O.keygen = Y.O.keygen) (h5 : O.sign = Y.O.sign) (h6 : O.verify = Y.O.verify) (h7 : O.score = Y.O.score) : Runs (Y.X O) O :=
  have L := ok.lengths
  ok.runs O ⟨h1 ▸ L.kemKey, h2 ▸ L.encaps, h3 ▸ L.decaps, h4 ▸ L.keys, h4 ▸ L.once, h5 ▸ L.made, h5 ▸ L.full, h6 ▸ L.taken⟩ (h7 ▸ ok.score)
end Run

/-- Each call returns, and gives the state and the reply of the specification. -/
theorem run_step [X : Ext] {O : Oracles} {grp : prepare.shape.Group} {g : Group} (hon : On X O grp g) (sh : prepare.shape.Shape) (me : Usize)
    (seed : A64) (lasting : A32) {p : Proc} (hp : p.Good g) {c : Ask} (hc : c.Fits) :
    ∃ p' r, value (run grp sh me seed lasting p c) = some (p', r) ∧ p'.Good g ∧ ((∀ x, p.read = .greeted x → x.me = me.val) →
      (∀ x, p.read = .opened x → x.session.me = me.val) →
      (p'.read, r) = step O g (shapeOf sh) me.val (bytes seed.val) (bytes lasting.val) p.read c) := by
  obtain ⟨⟨p', r⟩, e, h⟩ := spec_imp_exists (Run.run_spec hon sh me seed lasting hp hc)
  exact ⟨p', r, Run.value_ok e, h.1, fun _ _ => h.2⟩
/-- The oracles of each call keep the lengths that Runs asks. -/
theorem runs_for (ok : Y.Ok) (g : Group) (T : Y.Table) (a : Rho × Mat) (s : State Y) (κ l R x c) :
    Runs (Y.X (oraclesFor g T a s κ l R x c)) (oraclesFor g T a s κ l R x c) := by
  unfold oraclesFor
  split <;> exact Run.runs_of ok rfl rfl rfl rfl rfl rfl rfl
theorem runs_based (ok : Y.Ok) (a : Rho × Mat) : Runs (Y.X (based Y a)) (based Y a) := Run.runs_of ok rfl rfl rfl rfl rfl rfl rfl

end Refine.Freshet.Whole
