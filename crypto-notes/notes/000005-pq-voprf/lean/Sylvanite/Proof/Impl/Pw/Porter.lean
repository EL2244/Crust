import Sylvanite.Proof.Impl.Pw.Web
import Sylvanite.Spec.Passwords.PorterCode
/-! porter.rs does what Spec/Passwords/Account says, on hosts, ledgers and stores that fail. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Sylvanite.Pw.Account
open Web (Why Desk Act party lookup swap guarded)
open WebPlay hiding shelf

variable {η K St SK α β ρ : Type}

def visitV : porter.Visit → Web.Ask
  | .Enrol a p => .enrol (bV a) (bV p)
  | .Check a p => .check (bV a) (bV p)
  | .Change a p n => .change (bV a) (bV p) (bV n)
def joinV : Res (porter.Next St) → Except Why (Next St)
  | .Ok a => nextV a
  | .Err e => .error (errV e)

def RenewalWf (n : porter.Renewal) : Prop := Small n.account.val ∧ Small n.password.val ∧ n.secret.length = 32 ∧
  Small n.old.val ∧ (∀ x ∈ n.handle, x.length = 32) ∧ ∀ x ∈ n.stale, Small x.val
def ErrandWf : porter.Errand St → Prop
  | .Check p record _ new _ => WaitingWf p ∧ (∀ x ∈ new, Small x.val) ∧ ∀ x ∈ record, Small x.val
  | .Set p secret old => WaitingWf p ∧ secret.length = 32 ∧ ∀ x ∈ old, Small x.val
def NextWf : porter.Next St → Prop
  | .Send m j => ErrandWf j ∧ m.length < 2 ^ 23
  | .Passed n => RenewalWf n
  | .Done _ | .Retired => True

theorem shl20 : (1#usize <<< 20#i32 : Result Usize) = .ok 1048576#usize := by
  obtain ⟨i, e, h, -⟩ := WP.spec_imp_exists (UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32 _ (by decide)
    (by cases System.Platform.numBits_eq <;> simp_all) rfl)
  rw [e]; congr 1; apply UScalar.eq_of_val_eq
  rw [h]; cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits]
theorem shl23 : (1#usize <<< 23#i32 : Result Usize) = .ok 8388608#usize := by
  obtain ⟨i, e, h, -⟩ := WP.spec_imp_exists (UScalar.ShiftLeft_IScalar_spec 1#usize 23#i32 _ (by decide)
    (by cases System.Platform.numBits_eq <;> simp_all) rfl)
  rw [e]; congr 1; apply UScalar.eq_of_val_eq
  rw [h]; cases System.Platform.numBits_eq <;> simp_all [Usize.size, Usize.numBits]
theorem short_eq (s : Str) : porter.short s = .ok (if s.length < 2 ^ 20 then .Ok () else .Err .Malformed) := by
  have : porter.short s ⦃ r => r = if s.length < 2 ^ 20 then .Ok () else .Err .Malformed ⦄ := by
    unfold porter.short
    simp only [show (1#usize <<< 20#i32 : Result Usize) = .ok 1048576#usize from shl20, bind_tc_ok]
    step as ⟨r, hr⟩
    by_cases c : s.length < 2 ^ 20
    · rw [hr, if_pos c, if_pos (by scalar_tac)]
    · rw [hr, if_neg c, if_neg (by scalar_tac)]
  obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists this; exact e

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I) {w : harden.Web K} {v : Harden.Web K}

theorem set_does (hw : WebIs w v) (s l r) (a pw : Str) (keep old : Option Buf) (ha : Small a.val) (hp : Small pw.val)
    (hk : ∀ x ∈ keep, x.length = 32) (ho : ∀ x ∈ old, Small x.val) : porter.set (flaky I) s w a pw keep old ⦃ x s' =>
      ev H.ans (Account.set H.shape v (sV a) (sV pw) (keep.map bV) (old.map bV)) (desk s.2 l r) s.1 =
        some ((joinV x, desk s'.2 l r), s'.1) ∧ ∀ y, x = .Ok y → NextWf y ⦄ := by
  unfold porter.set Account.set
  rw [ev_map, ev_party]
  refine cuts_bind H (enrol_cuts H hw s a pw keep ha hp hk) (fun ⟨m, p, k⟩ s' e g => ?_) fun x s' e => ?_ <;> erw [e]
  · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨⟨g.1, g.2.1, ho⟩, g.2.2⟩⟩)
  · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun⟩)

theorem known_does (hw : WebIs w v) (s l r) (a pw : Str) (b : Buf) (new : Option Buf) (ha : Small a.val) (hp : Small pw.val)
    (hn : ∀ x ∈ new, Small x.val) (hb : Small b.val) : porter.known (flaky I) s w a pw b new ⦃ x s' =>
      ev H.ans (do
        let .ok q := Harden.Record.read.all (bV b) | throw none
        if ((v.key :: v.older).lookup q.kref).isSome then
          (fun o => Next.send o.1 (.check o.2.1 (some (bV b)) ((new.map bV).or (if o.2.2 then some (sV pw) else none))
              (new.map bV).isNone)) <$>
            party (Harden.verify H.shape v (sV a) (sV pw) (some (bV b)))
        else (fun o => Next.send o.1 (.check o.2.1 none none false)) <$>
          party (Harden.verify H.shape v (sV a) (sV pw) (some (← party (Pw.lift (v.blank q.handle).bytes))))) (desk s.2 l r) s.1 =
        some ((joinV x, desk s'.2 l r), s'.1) ∧ ∀ y, x = .Ok y → NextWf y ⦄ := by
  obtain ⟨q, e, g, k⟩ := WP.spec_imp_exists (record_parse_spec b.deref)
  rw [deref_sV] at g
  unfold porter.known porter.stored
  rcases q with q | x
  swap
  · obtain ⟨y, -, z⟩ := resV_err_eq g
    simp only [z]
    (refine done _ (by simp [e]; rfl) ?_; exact ⟨rfl, nofun⟩)
  obtain ⟨o, e', g', g''⟩ := WP.spec_imp_exists (find_spec w.keys.deref q.kref.deref)
  rw [deref_val, hw.keys, deref_sV] at g'
  have lk : ((v.key :: v.older).lookup (bV q.kref)).isSome = o.isSome := by
    rw [g']
    rcases o with _ | i
    · rfl
    · obtain ⟨hi, -⟩ := g'' i rfl
      have : i.val < w.keys.val.length := by simpa using hi
      simp [this]
  simp only [e, e', bind_tc_ok, branch_ok, ← Option.some.inj g, recordV, lk, core.option.Option.is_some]
  rcases o with _ | i
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    have hk := hw.keys
    rcases hl : w.keys.val with _ | ⟨k₀, l₀⟩ <;> simp [hl, keysV] at hk
    have : 0 < w.keys.val.length := by simp [hl]
    step as ⟨z, hz, hz'⟩
    step as ⟨n, hn'⟩
    step as ⟨c, hc⟩
    have bl : recordV { q with kref := c, stretch := w.stretch, envelope := z } = v.blank (bV q.handle) := by
      simp [recordV, Harden.Web.blank, hc, hn', hl, ← hk.1, namedV, hw.stretch, bV, hz, envelope.ENVELOPE]
    obtain ⟨y, e₂, g₂, -⟩ := WP.spec_imp_exists (record_bytes_spec { q with kref := c, stretch := w.stretch, envelope := z }
      (by have := (k q rfl).2; simp [Small] at *; omega) (by simp [hz', envelope.ENVELOPE]))
    rw [bl] at g₂
    rw [e₂, ev_bind, ev_party, cut_quiet _ (Quiet.lift _)]
    rcases y with y | x
    swap
    · obtain ⟨t, z₁, z₂⟩ := resV_err_eq g₂
      rw [z₂]
      (refine done _ (by simp; rfl) ?_; exact ⟨by simp only [joinV, z₁]; rfl, nofun⟩)
    rw [← Option.some.inj g₂]
    simp only [bind_tc_ok, branch_ok]
    erw [Option.bind_some]
    simp only [Except.mapError, ev_map, ev_party, ← deref_sV y]
    refine cuts_bind H (verify_cuts H hw s a pw (some y.deref) ha hp) (fun ⟨m, p, t⟩ s' e g => ?_) fun x s' e => ?_ <;> erw [e]
    · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨⟨g.1, nofun, nofun⟩, g.2⟩⟩)
    · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun⟩)
  · simp only [Option.isSome_some, if_true, ev_map, ev_party, ← deref_sV b]
    refine cuts_bind H (verify_cuts H hw s a pw (some b.deref) ha hp) (fun ⟨m, p, t⟩ s' e g => ?_) fun x s' e => ?_ <;> erw [e]
    swap; · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun⟩)
    obtain ⟨u, eu, gu⟩ := WP.spec_imp_exists (to_vec_spec pw)
    have hb' : ∀ x ∈ some b, Small x.val := by rintro _ ⟨⟩; exact hb
    have bu : bV u = sV pw := congrArg bytesV gu
    rcases new with _ | n
    · cases t
      · (refine done _ (by simp [porter.again]; rfl) ?_; exact ⟨by simp [joinV, nextV, errandV, Except.map, desk], by rintro _ ⟨⟩; exact ⟨⟨g.1, nofun, hb'⟩, g.2⟩⟩)
      · (refine done _ (by simp [porter.again, eu]; rfl) ?_
         exact ⟨by simp [joinV, nextV, errandV, Except.map, desk, bu], by rintro _ ⟨⟩; exact ⟨⟨g.1, by rintro _ ⟨⟩; exact gu ▸ hp, hb'⟩, g.2⟩⟩)
    · (refine done _ (by simp [porter.again]; rfl) ?_; exact ⟨by simp [joinV, nextV, errandV, Except.map, desk], by rintro _ ⟨⟩; exact ⟨⟨g.1, hn, hb'⟩, g.2⟩⟩)

theorem test_does (hw : WebIs w v) (s l r) (a pw : Str) (new : Option Buf) (ha : Small a.val) (hp : Small pw.val)
    (hn : ∀ x ∈ new, Small x.val) (hr : ShelfWf r) : porter.test (flaky I) shelf s w r a pw new ⦃ x s' r' =>
      ev H.ans (Account.test H.shape v (sV a) (sV pw) (new.map bV)) (desk s.2 l r) s.1 =
        some ((joinV x, desk s'.2 l r'), s'.1) ∧ (∀ y, x = .Ok y → NextWf y) ∧ r' = r ⦄ := by
  obtain ⟨y, e, g, sm⟩ := ev_lookup H.ans s.2 l r s.1 a hr
  unfold porter.test Account.test
  rw [show shelf.get r a = _ from e, ev_bind, g]
  rcases y with (_ | b) | x
  · simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, failV, Option.bind_some, Option.map_none, ev_map, ev_party]
    refine cuts_bind H (verify_cuts H hw s a pw none ha hp) (fun ⟨m, p, t⟩ s' e g => ?_) fun x s' e => ?_ <;> erw [e]
    · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨⟨g.1, nofun, nofun⟩, g.2⟩, rfl⟩)
    · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
  · simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
    exact WP.spec_bind (known_does H hw s l r a pw b new ha hp hn (sm b rfl)) fun ⟨_, _⟩ g => (WP.spec_ok _).2 ⟨g.1, g.2, rfl⟩
  · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)

omit [Hashing 𝒪] in
theorem ended_eq (x : Res (porter.Next St)) (h : ∀ y, x = .Ok y → NextWf y) :
    ∃ y, porter.ended x = .ok y ∧ nextV y = joinV x ∧ NextWf y := by
  rcases x with y | e
  exacts [⟨y, rfl, rfl, h y rfl⟩, ⟨_, rfl, rfl, trivial⟩]

def strings : porter.Visit → List Buf
  | .Enrol a p | .Check a p => [a, p]
  | .Change a p n => [a, p, n]

omit [Hashing 𝒪] in
theorem sized_eq (q) : porter.sized q = .ok (if ∀ x ∈ strings q, Small x.val then .Ok () else .Err .Malformed) := by
  rcases q with ⟨a, p⟩ | ⟨a, p⟩ | ⟨a, p, n⟩ <;> simp only [porter.sized, short_eq, strings, Small, bind_tc_ok] <;>
    by_cases a.val.length < 1048576 <;> by_cases p.val.length < 1048576 <;> simp [*]

theorem begin_spec (hw : WebIs w v) (s l r) (q : porter.Visit) (hr : ShelfWf r) :
    porter.begin (flaky I) ledger shelf s w l r q ⦃ x s' l' r' =>
      ev H.ans (Account.begin H.shape v (visitV q)) (desk s.2 l r) s.1 = some ((nextV x, desk s'.2 l' r'), s'.1) ∧
        NextWf x ∧ r' = r ⦄ := by
  have : porter.first (flaky I) ledger shelf s w l r q ⦃ x s' l' r' =>
      ev H.ans (Account.begin H.shape v (visitV q)) (desk s.2 l r) s.1 = some ((joinV x, desk s'.2 l' r'), s'.1) ∧
        (∀ y, x = .Ok y → NextWf y) ∧ r' = r ⦄ := by
    obtain ⟨⟨y, l'⟩, e, g⟩ := WP.spec_imp_exists (ready_does H.ans l s.2 r s.1)
    have sz : ((strings q).map bV).any (2 ^ 20 ≤ ·.length) = !decide (∀ x ∈ strings q, Small x.val) := by
      rw [Bool.eq_iff_iff]; simp [Small, bV, bytesV]
    have sp : Account.begin (K := K) (St := St) (SK := SK) H.shape v (visitV q) = (do
        if ((strings q).map bV).any (2 ^ 20 ≤ ·.length) then Web.fail .malformed
        Web.ready
        match visitV q with
        | .enrol a pw => if (← lookup a).isSome then Web.fail .conflict else Account.set H.shape v a pw none none
        | .check a pw => Account.test H.shape v a pw none
        | .change a pw new => Account.test H.shape v a pw (some new)) := by cases q <;> rfl
    unfold porter.first
    rw [sized_eq, sp, sz]
    by_cases hq : ∀ x ∈ strings q, Small x.val
    swap; · simp only [hq]; (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
    simp only [if_pos hq, decide_eq_true hq, Bool.not_true, Bool.false_eq_true, if_false, bind_tc_ok, branch_ok]
    rw [e, ev_bind]; erw [g]
    rcases y with _ | x
    swap; · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
    simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, failV, Option.bind_some]
    rcases q with ⟨a, p⟩ | ⟨a, p⟩ | ⟨a, p, n⟩ <;> simp only [visitV, ← deref_sV] <;>
      simp only [strings, List.forall_mem_cons] at hq
    · obtain ⟨y, e, g, -⟩ := ev_lookup H.ans s.2 l' r s.1 a.deref hr
      unfold porter.enrol
      rw [show shelf.get r a.deref = _ from e, ev_bind, g]
      rcases y with (_ | y) | x
      · simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, bind_assoc]
        exact WP.spec_bind (set_does H hw s l' r a.deref p.deref none none (by simpa using hq.1) (by simpa using hq.2.1) nofun nofun)
          fun ⟨_, _⟩ g => by (refine done _ (by simp; rfl) ?_; exact ⟨g.1, g.2, rfl⟩)
      · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
      · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
    · exact WP.spec_bind (test_does H hw s l' r a.deref p.deref none (by simpa using hq.1) (by simpa using hq.2.1) nofun hr)
        fun ⟨_, _, _⟩ g => by (refine done _ (by simp; rfl) ?_; exact g)
    · exact WP.spec_bind (test_does H hw s l' r a.deref p.deref (some n) (by simpa using hq.1) (by simpa using hq.2.1)
        (by rintro _ ⟨⟩; exact hq.2.2.1) hr) fun ⟨_, _, _⟩ g => by (refine done _ (by simp; rfl) ?_; exact (by rw [deref_sV n]; exact g))
  unfold porter.begin
  refine WP.spec_bind this fun ⟨x, _, _, _⟩ ⟨g, k, k'⟩ => ?_
  obtain ⟨y, e, a, b⟩ := ended_eq x k
  simp only [uncurry_apply_pair, e, bind_tc_ok]
  exact (WP.spec_ok _).2 ⟨a ▸ g, b, k'⟩

theorem renew_spec (hw : WebIs w v) (s l r) (n : porter.Renewal) (hn : RenewalWf n) :
    porter.renew (flaky I) ledger s w l n ⦃ x s' l' =>
      ev H.ans (Account.renew H.shape v (renewalV n)) (desk s.2 l r) s.1 = some ((nextV x, desk s'.2 l' r), s'.1) ∧
        NextWf x ⦄ := by
  have : porter.again_ready (flaky I) ledger s w l n ⦃ x s' l' =>
      ev H.ans (Account.renew H.shape v (renewalV n)) (desk s.2 l r) s.1 = some ((joinV x, desk s'.2 l' r), s'.1) ∧
        ∀ y, x = .Ok y → NextWf y ⦄ := by
    obtain ⟨⟨y, l'⟩, e, g⟩ := WP.spec_imp_exists (ready_does H.ans l s.2 r s.1)
    unfold porter.again_ready Account.renew
    rw [e, ev_bind]; erw [g]
    rcases y with _ | x
    swap; · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun⟩)
    obtain ⟨ac, pw, _ | hd, st, se, old⟩ := n
    · simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, failV, Option.bind_some, renewalV, Option.map_none, Option.elim_none, ← deref_sV ac,
        ← deref_sV pw]
      exact WP.spec_bind (set_does H hw s l' r ac.deref pw.deref (some se) (some old)
        (by simpa using hn.1) (by simpa using hn.2.1) (by rintro _ ⟨⟩; exact hn.2.2.1) (by rintro _ ⟨⟩; exact hn.2.2.2.1))
        fun ⟨_, _⟩ g => by (refine done _ (by simp; rfl) ?_; exact g)
    · simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, failV, Option.bind_some, renewalV, Option.map_some, Option.elim_some, Account.move, ev_map, ev_party]
      refine cuts_bind H (rekey_cuts H hw s ⟨se, ac, hd, st⟩ ⟨hn.2.2.1, hn.1, hn.2.2.2.2.1 _ rfl, hn.2.2.2.2.2⟩)
        (fun ⟨m, p, k⟩ s' e g => ?_) fun x s' e => ?_ <;> erw [e]
      · (refine done _ (by simp; rfl) ?_
         exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨⟨g.1, g.2.1, by rintro _ ⟨⟩; exact hn.2.2.2.1⟩, g.2.2⟩⟩)
      · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun⟩)
  unfold porter.renew
  refine WP.spec_bind this fun ⟨x, _, _⟩ ⟨g, k⟩ => ?_
  obtain ⟨y, e, a, b⟩ := ended_eq x k
  simp only [uncurry_apply_pair, e, bind_tc_ok]
  exact (WP.spec_ok _).2 ⟨a ▸ g, b⟩

omit [Hashing 𝒪] in
theorem heard_eq (a : ∀ q : Call K St SK, η → q.Ans × η) (x : Res Buf) : ∃ y, porter.heard x = .ok y ∧
    (∀ d h, ev a (heard (failV bV x)) d h = some ((failV bV y, d), h)) ∧ y ≠ .Err .Denied := by
  rcases x with x | e
  · by_cases c : x.val.length < 8388608
    · exact ⟨.Ok x, by simp [porter.heard, shl23, fail.check, c],
        fun _ _ => by simp [heard, failV, bV, bytesV, c], nofun⟩
    · exact ⟨.Err .Host, by simp [porter.heard, shl23, fail.check, c],
        fun _ _ => by simp [heard, failV, bV, bytesV, c, errV], nofun⟩
  · cases e <;> exact ⟨_, rfl, fun _ _ => rfl, nofun⟩

omit [Hashing 𝒪] in
theorem told_eq (x : Res (porter.Next St)) (t : Bool) :
    porter.told x t = .ok (if t ∧ x matches .Err .Denied then .Ok .Retired else x) := by
  rcases x with _ | e
  · simp [porter.told]
  · cases e <;> cases t <;> simp [porter.told]

omit [Hashing 𝒪] in
theorem cut_account (a : ∀ q : Call K St SK, η → q.Ans × η) {p t x s o s'}
    (e : WebPlay.cut a (Harden.verified p t x) s = some (.ok o, s')) : o.account = p.account := by
  rw [Harden.verified, cut_bind] at e
  obtain ⟨⟨_ | k, _⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  · cases e
  dsimp only at e
  rw [cut_bind] at e
  obtain ⟨⟨_ | k, _⟩, -, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e
  rfl

theorem verified_named (s l r p) (stale : Bool) (resp : Str) (hp : WaitingWf p) :
    limit.verified (flaky I) ledger s l p stale resp ⦃ t s' l' => ∃ y, porter.taken t = .ok y ∧
      ev H.ans (guarded (Harden.verified (waitingV p) stale (sV resp))) (desk s.2 l r) s.1 =
        some ((failV openedV y, desk s'.2 l' r), s'.1) ∧ ∀ a, y = .Ok a → OpenedWf a ∧ bV a.account = bV p.account ⦄ := by
  rw [verified_late (flaky_calm H) fun l => (settle_back l).imp fun _ => And.left]
  exact guarded_does H (ok := fun a => OpenedWf a ∧ bV a.account = bV p.account)
    (WP.spec_mono (verified_cuts H s p stale resp hp) fun ⟨_, _⟩ g =>
      ⟨g.1, fun a e => ⟨g.2 a e, cut_account H.ans (g.1.trans (by rw [e]; rfl))⟩⟩) l r p

theorem checked_does (s l r p record new moves) (z : Str) (hj : ErrandWf (.Check p record false new moves)) (hr : ShelfWf r) :
    porter.checked (flaky I) ledger shelf s l r p record new moves z ⦃ y s' l' r' =>
      ev H.ans (do
        let o ← guarded (Harden.verified (waitingV p) moves (sV z))
        let some old := record.map bV | Web.fail .denied
        if (← lookup (bV p.account)) ≠ some old then Web.fail .conflict
        pure ((new.map bV).elim (Next.done o.secret) fun pw =>
          .passed ⟨o.account, pw, if moves then some o.handle else none, o.stale, o.secret, old⟩)) (desk s.2 l r) s.1 =
        some ((joinV y, desk s'.2 l' r'), s'.1) ∧ (∀ a, y = .Ok a → NextWf a ∧ a ≠ .Retired ∧ ∀ e, a ≠ .Done (.Err e)) ∧ r' = r ⦄ := by
  unfold porter.checked
  rw [ev_bind]
  refine WP.spec_bind (verified_named H s l r p moves z hj.1) fun ⟨t, s', l'⟩ ⟨y, e, g, k⟩ => ?_
  simp only [uncurry_apply_pair, e, bind_tc_ok]
  erw [g]
  rcases y with o | y
  swap; · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
  obtain ⟨ko, ka⟩ := k o rfl
  rcases record with _ | b
  · (refine done _ (by simp [porter.opened, fail.need]; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
  obtain ⟨y, e, g, -⟩ := ev_lookup H.ans s'.2 l' r s'.1 o.account.deref hr
  rw [deref_sV, ka] at g
  simp only [failV, branch_ok, bind_tc_ok, Option.bind_some, Option.map_some, openedV, ev_bind, porter.opened, need_some,
    porter.still, show shelf.get r o.account.deref = _ from e, uncurry_apply_pair]
  erw [g]
  rcases y with (_ | c) | y
  · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
  swap; · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, rfl⟩)
  obtain ⟨_, e', rfl⟩ := WP.spec_imp_exists (same_spec c.deref b.deref)
  simp only [deref_sV] at e'
  by_cases q : bV c = bV b
  swap; · (refine done _ (by simp [e', q, fail.check]; rfl) ?_; exact ⟨by simp [failV, q, joinV, errV], nofun, rfl⟩)
  rcases new with _ | n
  · (refine done _ (by simp [e', q, fail.check]; rfl) ?_
     exact ⟨by simp [failV, q, joinV, nextV], by rintro _ ⟨⟩; exact ⟨trivial, nofun, nofun⟩, rfl⟩)
  cases moves
  · (refine done _ (by simp [e', q, fail.check]; rfl) ?_
     exact ⟨by simp [failV, q, joinV, nextV, renewalV], by
       rintro _ ⟨⟩; exact ⟨⟨ko.account, hj.2.1 n rfl, ko.secret, hj.2.2 b rfl, nofun, ko.stale⟩, nofun, nofun⟩, rfl⟩)
  · (refine done _ (by simp [e', q, fail.check]; rfl) ?_
     exact ⟨by simp [failV, q, joinV, nextV, renewalV], by
       rintro _ ⟨⟩; exact ⟨⟨ko.account, hj.2.1 n rfl, ko.secret, hj.2.2 b rfl, by rintro _ ⟨⟩; exact ko.handle, ko.stale⟩,
         nofun, nofun⟩, rfl⟩)

/-- The check is on a record whose key is retired. -/
def retired : porter.Errand St → Bool | .Check _ _ t .. => t | .Set .. => false

theorem resume_told (s l r) (j : porter.Errand St) (hj : ErrandWf j) (x : Res Buf) (hr : ShelfWf r) :
    porter.resume (flaky I) ledger shelf s l r j x ⦃ y s' l' r' =>
      (ev H.ans (Account.resume (failV bV x) (errandV j)) (desk s.2 l r) s.1 =
        some ((nextV y, desk s'.2 l' r'), s'.1) ∧ NextWf y ∧ ShelfWf r') ∧
      (y = .Retired → retired j) ∧ (retired j → y ≠ .Done (.Err .Denied)) ⦄ := by
  have : porter.last (flaky I) ledger shelf s l r j x ⦃ y s' l' r' =>
      ev H.ans (Account.resume (failV bV x) (errandV j)) (desk s.2 l r) s.1 =
        some ((joinV y, desk s'.2 l' r'), s'.1) ∧ (∀ a, y = .Ok a → NextWf a) ∧ ShelfWf r' ∧
      (y = .Ok .Retired → retired j) ∧ (retired j → y ≠ .Err .Denied ∧ y ≠ .Ok (.Done (.Err .Denied))) ⦄ := by
    obtain ⟨z, e₀, g₀, g₁⟩ := heard_eq H.ans x
    unfold porter.last
    rw [e₀]
    rcases j with ⟨p, record, t, new, moves⟩ | ⟨p, secret, old⟩ <;>
      simp only [errandV, Account.resume] <;> rw [ev_bind, g₀, Option.bind_some] <;> rcases z with z | z
    case Check.Err | Set.Err =>
      (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, hr, nofun, fun _ => ⟨fun e => g₁ (by cases e; rfl), nofun⟩⟩)
    all_goals simp only [failV, branch_ok, bind_tc_ok, ← deref_sV z, buf_clone]
    · refine WP.spec_bind (checked_does H s l r p record new moves z.deref hj hr) fun ⟨y, s', l', r'⟩ ⟨g, k, e⟩ => ?_
      subst e
      simp only [uncurry_apply_pair, told_eq, bind_tc_ok, WP.spec_ok, retired]
      refine ⟨g.trans ?_, ?_, hr, ?_, ?_⟩
      all_goals rcases y with y | y
      all_goals first | (cases y <;> cases t <;> simp [joinV, nextV, errV, NextWf]; done) | simp [k y rfl]
    · simp only [← deref_sV secret, ev_bind]
      refine WP.spec_bind (enrolled_does H s l r p secret.deref z.deref hj.1 (by have := hj.2.1; simp at this; simp [Small, this]))
        fun ⟨t, s', l'⟩ ⟨y, e, g, k⟩ => ?_
      simp only [uncurry_apply_pair, e, bind_tc_ok]
      erw [g]
      rcases y with o | y
      swap; · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, hr, nofun, nofun⟩)
      obtain ⟨y, r', e, g, hr'⟩ := ev_swap H.ans s'.2 l' r s'.1 p.account.deref o.deref old hr
        (by have := k o rfl; have := hj.2.1; simp [Small] at *; omega)
      simp only [deref_sV] at g
      simp only [failV, branch_ok, bind_tc_ok, Option.bind_some, waitingV, deref_sV]
      rw [show shelf.swap r p.account.deref old o.deref = _ from e]
      erw [g]
      rcases y with _ | y
      · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, by rintro _ ⟨⟩; trivial, hr', nofun, nofun⟩)
      · (refine done _ (by simp; rfl) ?_; exact ⟨rfl, nofun, hr', nofun, nofun⟩)
  unfold porter.resume
  refine WP.spec_bind this fun ⟨x, _, _, _⟩ ⟨g, k, k', a, b⟩ => ?_
  rcases x with y | e
  · refine done _ (by simp [porter.ended]; rfl) ?_
    exact ⟨⟨g, k y rfl, k'⟩, fun e => a (congrArg _ e), fun t e => (b t).2 (congrArg _ e)⟩
  · refine done _ (by simp [porter.ended]; rfl) ?_
    exact ⟨⟨g, trivial, k'⟩, nofun, fun t e => (b t).1 (by cases e; rfl)⟩

theorem resume_spec (s l r) (j : porter.Errand St) (hj : ErrandWf j) (x : Res Buf) (hr : ShelfWf r) :
    porter.resume (flaky I) ledger shelf s l r j x ⦃ y s' l' r' =>
      ev H.ans (Account.resume (failV bV x) (errandV j)) (desk s.2 l r) s.1 =
        some ((nextV y, desk s'.2 l' r'), s'.1) ∧ NextWf y ∧ ShelfWf r' ⦄ :=
  WP.spec_mono (resume_told H s l r j hj x hr) fun ⟨_, _, _, _⟩ g => g.1

include H in
/-- `Retired` comes exactly where the check of a retired record is denied, and such a check is never told `Denied`. -/
theorem resume_retired (s l r) (j : porter.Errand St) (hj : ErrandWf j) (x : Res Buf) (hr : ShelfWf r) :
    porter.resume (flaky I) ledger shelf s l r j x ⦃ y _ _ _ =>
      (y = .Retired ↔ retired j ∧ nextV y = .error (some .denied)) ∧ (retired j → y ≠ .Done (.Err .Denied)) ⦄ :=
  WP.spec_mono (resume_told H s l r j hj x hr) fun ⟨y, _, _, _⟩ ⟨_, a, b⟩ => ⟨⟨fun e => ⟨a e, by rw [e]; rfl⟩, fun ⟨t, e⟩ => by
    rcases y with _ | _ | (_ | z) | _
    iterate 3 cases e
    · cases z <;> first | exact (b t rfl).elim | cases e
    · rfl⟩, b⟩

omit [Hashing 𝒪] in
/-- On any host and cell: a stored secret is returned if it has 32 bytes and is never replaced; a new one is returned
only after the cell has taken it. -/
theorem local_spec {C} (J : vault.Cell C) (h c c₁) :
    (∀ e, J.read c = .ok (.Err e, c₁) → porter.local I J h c = .ok (.Err e, h, c₁)) ∧
    (∀ d, J.read c = .ok (.Ok (some d), c₁) →
      porter.local I J h c = .ok (if d.length = 32 then .Ok d else .Err .Host, h, c₁)) ∧
    (J.read c = .ok (.Ok none, c₁) → (∀ e h', I.rand h 32#usize = .ok (.Err e, h') → porter.local I J h c = .ok (.Err e, h', c₁)) ∧
      ∀ d h' r c₂, I.rand h 32#usize = .ok (.Ok d, h') → J.write c₁ (some d) = .ok (r, c₂) →
        porter.local I J h c = .ok (match r with | .Ok _ => .Ok d | .Err e => .Err e, h', c₂)) := by
  unfold porter.local
  refine ⟨fun _ e => by simp [e], fun d e => ?_, fun e => ⟨fun _ _ e' => by simp [e, e'], fun _ _ r _ e' e'' => ?_⟩⟩
  · by_cases g : d.length = 32
    · rw [if_pos g]; simp [e, fail.check, show d.len = 32#usize by scalar_tac]
    · simp [e, fail.check, g, show d.len ≠ 32#usize by scalar_tac]
  · cases r <;> simp [e, e', e'', buf_clone]

theorem secret_agrees {cell : Option Final.Bytes} (hc : ∀ d ∈ cell, d.length = 32) :
    Agrees H.ans (fun a b => a = b ∧ a.length = 32) (secret I cell) (cell.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure) := fun h => by
  rcases cell with _ | x
  · obtain ⟨⟨_, h'⟩, e, v, rfl, a, b⟩ := WP.spec_imp_exists (H.rand h 32#usize (by simp))
    refine ⟨bV v, bV v, h', ?_, congrArg some b.symm, rfl, by simp [bV, bytesV] at a ⊢; omega⟩
    simp [secret, porter.local, mapCell, e, buf_clone, Code.value_ok]
  · have l := hc x rfl
    have b : bV (buf x) = x := bV_buf (by omega)
    have : (buf x).len = 32#usize := by
      have := length_buf (b := x) (by omega); scalar_tac
    exact ⟨x, x, h, by simp [secret, porter.local, mapCell, fail.check, this, b, Code.value_ok], rfl, rfl, l⟩

end Sylvanite.Impl.Pw.AccountPlay
