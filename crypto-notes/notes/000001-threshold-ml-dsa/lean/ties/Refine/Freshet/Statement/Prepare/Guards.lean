import Refine.Freshet.Statement.Prepare.Claims
/-!
# The tests on members, groups and results

The claims on a party's calls and on the coordinator's start take members that fit their setting. Those on the coordinator's later calls
take its states on the group on which their session began. Begins
says that the coordinator keeps this. The other claims say what the calls which test it refuse. The coordinator knows a group by its
seed, its hash of members and N. Two groups with other marks pass for one state only if G gives one value on two inputs. A party tests the
mark and the fit alone. The hash covers N, so a group that passes both tests with another N needs a collision of G or a hash that Members::new did not form.
No claim covers that group, and a call can panic on it. The calls of Untested do not test the members, and their claims hold
on each group. Tabling::nonces and Judging::disputes test no group, and the claim on nonces is for the group of the session.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.RangeKeys (Wide Gives Moves Replies A32 A64 Strings)
open freshet.prepare
variable (O : Oracles) (g : Group)

/-- **A session begins on its group, and stays there**, in the specification. -/
def Begins : Prop := (∀ sh ls rs y, Checking.new O g sh ls rs = .ok y → y.1.Began g O) ∧
  (∀ x : Checking, x.Began g O → (∀ i a b, (x.take O g i a b).2.Began g O ∧ (x.judge O g i a).Began g O ∧ (x.leaveOut i).Began g O) ∧
    ∀ salt y, x.count O g salt = .ok y → y.1.dealt.Began g O) ∧
  (∀ (x : Counted) rs seed y, x.dealt.Began g O → x.spares O g rs seed = .ok y → y.counted.dealt.Began g O) ∧
  (∀ (x : Judging) es, x.counted.dealt.Began g O → (∀ l D w, (x.settle O g es l D w).1.counted.dealt.Began g O) ∧
    ∀ seed y, x.plan O g es seed = .ok y → y.1.counted.dealt.Began g O) ∧
  ∀ (x : Planned) rs seed y, x.counted.dealt.Began g O → x.open O g rs seed = .ok y → y.planned.counted.dealt.Began g O

/-- The state has another number of parties than g, or its session began on another group. -/
def Strange (x : coordinator.Checking) : Prop := Short x.lives.val ∧ x.shape.note.val.length < 2 ^ 60 ∧
  ¬ (x.keys.val.length = g.s.n ∧ (checkingOf x).Began g O)
/-- **Under another group the coordinator refuses** and names nobody. Judge and settle return nothing, and take, fits and entry answer as on
bad input, so a complaint, a showing or a nonce is lost unseen. A refusal of count, spares, plan or open ends the session, by Rust's moves. -/
def Refuses : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g →
  (∀ x, Strange O g x → (∀ i l a b, x.take grp i a b = ok (false, x) ∧ x.fits grp i l a = ok false ∧ x.judge grp i a = ok x) ∧
    ∀ salt, x.count grp salt = ok (.Err .Request)) ∧
  (∀ (x : coordinator.Counted) rs seed, Strange O g x.dealt → x.spares grp rs seed = ok (.Err .Request)) ∧
  (∀ x : coordinator.Judging, Strange O g x.counted.dealt → (∀ j, x.examine grp j = ok ⟨.repeat _ 0#u8, 0#u8, false, false, .new _, .new _⟩) ∧
    (∀ es l D w, x.settle grp es l D w = ok (x, es)) ∧ ∀ es seed, x.plan grp es seed = ok (.Err .Request)) ∧
  (∀ (x : coordinator.Planned) rs seed, Strange O g x.counted.dealt → coordinator.Planned.open x grp rs seed = ok (.Err (.Request, .new _))) ∧
  ∀ x : coordinator.Tabling, Strange O g x.planned.counted.dealt →
    (∀ v count, x.entry grp v count = ok (.new _)) ∧ ∀ rs, x.close grp rs = ok (.Err .Request)
/-- **Results that are not those of this deal, one for each counted dealer in order, change nothing**, name nobody and give no plan. The
test reads the numbers of the dealers and the digest of the deal, which does not cover the replies of round 6. That two deals have two digests
rests on G. That the results come from examine on this state, as the last settle left them, is the host's duty. -/
def Unordered : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g → ∀ x : coordinator.Judging,
  Short x.counted.dealt.lives.val → x.counted.dealt.shape.note.val.length < 2 ^ 60 →
  (∀ es : Slice coordinator.Examined, ¬ Matches x es.val → x.named es = ok x.counted.dealt.named ∧ ∀ l D w, x.settle grp es l D w = ok (x, es)) ∧
  ∀ (es : alloc.vec.Vec coordinator.Examined) seed, ¬ Matches x es.val → x.plan grp es seed = ok (.Err .Request)

/-- **Six calls give nothing on numbers out of range.** No party outside 1 to N joined, has a front, is left out or has a dispute. A place past
the counted dealers gives the result that names no dealer, and a nonce that does not exist or a count of shifts above 16 gives no entry. -/
def Outside : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g →
  (∀ (x : coordinator.Checking) (i : Usize), (checkingOf x).Ok g → i.val ∉ g.s.parties →
    x.joined i = ok false ∧ x.front i ⦃ r => r.val = [] ⦄ ∧ x.leave_out i = ok x) ∧
  (∀ (x : coordinator.Judging) (j : Usize), JudgingGood g x → (j.val ∉ g.s.parties → ∀ es, x.disputes es j = ok (.new _)) ∧
    (x.counted.dealers.val.length ≤ j.val → x.examine grp j = ok ⟨.repeat _ 0#u8, 0#u8, false, false, .new _, .new _⟩)) ∧
  ∀ (x : coordinator.Tabling) (v : Usize) (count : U16), TablingGood g x → (tablingOf x).nonces g ≤ v.val ∨ 16 < count.val →
    x.entry grp v count = ok (.new _)

/-- **Expose keeps the session on its group, and changes nothing under another group or at a place past the counted dealers. Short lists
nobody under another group or on a list that does not match.** -/
def Unheard : Prop := (∀ (x : Judging) j W, x.counted.dealt.Began g O → (x.expose O g j W).counted.dealt.Began g O) ∧
  ∀ [X : Ext] (grp : shape.Group), At X O grp g → ∀ x : coordinator.Judging,
    (∀ (j : Usize) rs, Strange O g x.counted.dealt ∨ JudgingGood g x ∧ x.counted.dealers.val.length ≤ j.val → x.expose grp j rs = ok x) ∧
    ∀ es : Slice coordinator.Examined, Strange O g x.counted.dealt ∨ JudgingGood g x ∧ ¬ Matches x es.val → x.short grp es = ok (.new _)
/-- **A notarization that was read under another number of parties than the table's** gives no challenge, no vote and no finalization. If it names this table
and bears the digest of the shares, the last part takes shares gathered under the table's setting. -/
def Foreign : Prop := ∀ [Lock] [X : Ext] (o : notarization.Opened) (T : table.Table), o.n ≠ T.setting.n →
  o.challenge T = ok (.Err .Table) ∧ (∀ (h : holding.Holding) M, ∃ e, h.finalize T M o = ok (.Err e, h)) ∧
  ∀ O s x y coins order, Under X O x s → SharesGood O s y → TableGood T → (o.dig = y.dig → o.tab = T.tab → (tableOf T).s = s) →
    y.tally.tests.val < 2 ^ 61 → y.assemble T o coins order ⦃ r z => r = none ∧ SharesGood O s z ⦄

/-- **Votes that are gathered under one number of parties refuse a setting or a table with another**, name nobody and stay as they were. -/
def Unfit : Prop := ∀ [X : Ext],
  (∀ O x s, Under X O x s → ∀ (i : Usize) (vote : Slice U8) (order : Slice Usize),
    (∀ y : lock.Tally, y.ballots.val.length ≠ s.n → y.false_rows x = ok (.new _) ∧ lock.Tally.open y x order = ok (none, y)) ∧
    (∀ y : notarization.Rows, y.tally.ballots.val.length ≠ s.n →
      y.add x i vote = ok (.Err .Malformed, y) ∧ notarization.Rows.open y x order = ok (none, y)) ∧
    ∀ y : finalization.Shares, y.tally.ballots.val.length ≠ s.n → y.add x i vote = ok (.Err .Malformed, y)) ∧
  ∀ (y : finalization.Shares) (T : table.Table) o coins order, y.tally.ballots.val.length ≠ T.setting.n.val →
    y.assemble T o coins order = ok (none, y)

/-- **Members that do not fit their setting are refused**: by the tests of a notarization and of a card, by Join and the coordinator's
start, and by each later step of a party that takes the group. -/
def Misfits : Prop :=
  (∀ [X : Ext] x s, Under X O x s → ∀ m : members.Members, m.fit x ⦃ b => b = true ↔ (membersOf m).Fit s ⦄ ∧ (¬ (membersOf m).Fit s →
    ∀ b : Slice U8, (∀ M, notarization.Claim.check x m M b = ok (.Err .Malformed)) ∧ (Short b.val → ∀ count,
      card.Carded.check x m count b ⦃ r => Gives id cardedOf (fun _ => False) r ((readCard s (bytes b.val)).bind fun _ => .error .Signature) ⦄))) ∧
  ∀ [Lock] [X : Ext] (grp : shape.Group), At X O grp g → ¬ g.m.Fit g.s → ∀ (req pc : Slice U8) (seed : A64) (lasting : A32),
    (∀ sh, (∀ x : party.Greeted, x.join grp sh req seed lasting = ok (.Err .Malformed)) ∧
      ∀ rs, coordinator.Checking.new grp sh req rs = ok (.Err .Request)) ∧
    (∀ x : party.Joined, x.draw grp req seed lasting = ok (.Err .Session) ∧ x.deal grp req seed lasting = ok (.Err .Session)) ∧
    (∀ x : party.Drawn, party.Drawn.«seal» x grp = ok (.Err .Session)) ∧ (∀ (x : party.Dealt) i, x.take grp i req pc = ok (.Err .Session, x)) ∧
    (∀ x : party.Checked, x.echo grp req = ok (.Err .Session)) ∧ (∀ x : party.DealEchoed, x.spares grp req = ok (.Err .Session)) ∧
    (∀ x : party.Spared, party.Spared.«show» x grp req = ok (.Err .Session) ∧ x.echo grp req = ok (.Err .Session)) ∧
    (∀ x : party.PlanEchoed, party.PlanEchoed.open x grp req = ok (.Err .Session)) ∧
    ∀ (x : party.Opened) columns, x.vouch grp req columns seed lasting = ok (.Err .Session)

/-- **The calls that do not test the members** compute the specification also on members that do not fit. -/
def Untested : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g → ∀ (req : Slice U8) (rs : Strings),
  (∀ me (seed : A64) (lasting : A32), party.hello grp me seed lasting ⦃ r =>
    Moves id greetedOf (GreetedGood g) r (hello O g me.val (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  (∀ x : party.Dealt, DealtGood g x → x.check ⦃ y r => (checkedOf y, bytes r.val) = (dealtOf x).check ∧ CheckedGood g y ⦄) ∧
  (∀ sh (S : Slice U8), (shapeOf sh).Fits g → party.Plan.decode grp sh S req ⦃ r =>
    Gives id planOf (PlanGood g (shapeOf sh) (nats S.val)) r (readPlan g (shapeOf sh) (nats S.val) (bytes req.val)) ⦄) ∧
  (∀ (π : party.Plan) sh sid (sorted : Slice lot.Sorted), sh.Fits g → PlanGood g sh g.s.parties π →
    SortedFor g (sorted.val.map sortedOf) sh (planOf π).makers → rs.val.length = g.s.n →
    (∀ i ∈ (planOf π).makers, (owned rs.val)[i - 1]!.length = 64 * sh.keyLots) → 51 * sh.keys * (g.s.f + 1) ≤ req.val.length →
    π.keys grp sid sorted rs req ⦃ r => Gives (·.val) (bytes ·.val) (·.val.length = 1952 * sh.keys) r
      ((planOf π).keys O g (bytes sid.val) (sorted.val.map sortedOf) (owned rs.val) (bytes req.val)) ⦄) ∧
  (∀ sh plan (keys : alloc.vec.Vec U8) (base : Slice U32),
    sh.note.val.length + keys.val.length + base.val.length + req.val.length < 2 ^ 60 → party.table grp sh plan keys base req ⦃ r =>
      Gives id tableOf TableGood r (tableFrom O g (shapeOf sh) (bytes plan.val) (bytes keys.val) (nats base.val) (bytes req.val)) ⦄) ∧
  coordinator.lives grp rs ⦃ r => bytes r.val = lives g (owned rs.val) ⦄ ∧ coordinator.relay grp rs ⦃ r => owned r.val = relay g (owned rs.val) ⦄ ∧
  ∀ T count, TableGood T → coordinator.card grp T rs count ⦃ r => Replies faultOf r (card O g (tableOf T) (owned rs.val) count.val) ⦄

/-- **Witness**, given members and a state. From members that it made for one setting the crate makes a group on each other setting, and they do not fit. A state
of one group is strange for each group with another number of parties, and for each group that gives another identifier. A tally of one setting is unfit for each setting with another number. -/
def GuardsMet : Prop := (∀ [X : Ext] O x s x' s' frame keys m domain, Under X O x s → Under X O x' s' → s.n ≠ s'.n →
    members.Members.new x' frame keys = ok (.Ok m) → ∃ grp g, shape.Group.new x m domain = ok grp ∧ At X O grp g ∧ g.s = s ∧ ¬ g.m.Fit g.s) ∧
  (∀ O g₀ g (x : coordinator.Checking), g₀.s.Ok → (checkingOf x).Ok g₀ → (checkingOf x).Began g₀ O → let y := checkingOf x
    g.s.n ≠ g₀.s.n ∨ sessionId O g.mark y.lives y.shape ≠ sessionId O g₀.mark y.lives y.shape → Strange O g x) ∧
  ∀ [Lock] O s₀ (s : Setting) (y : lock.Tally), TallyGood O s₀ y → s.n ≠ s₀.n → y.ballots.val.length ≠ s.n

def Guards : Prop := (Foreign ∧ Unfit) ∧ ∀ O g, Begins O g ∧ Refuses O g ∧ Unordered O g ∧ Misfits O g ∧ Untested O g ∧ Outside O g ∧ Unheard O g

end Refine.Freshet.Prepare
