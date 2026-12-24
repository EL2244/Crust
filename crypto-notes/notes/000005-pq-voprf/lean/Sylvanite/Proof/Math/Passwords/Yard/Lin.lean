import Sylvanite.Proof.Math.Passwords.AccountSteps
import Sylvanite.Proof.Math.Passwords.RaidLin
import Sylvanite.Spec.Passwords.Yard
/-! The raid on the whole web server uses each session once. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Account
variable [Raid.Channel] {K S St SK K' St' SK' : Type} {F : Maps K St SK K' St' SK'} (shape : Bytes → Option Shape)
  (rates : Rate × Rate) (tenant : Bytes)

def State.map (f : K → K') (g : St → St') (h : SK → SK') (s : State K St SK) : State K' St' SK' :=
  ⟨s.book.map f g h, s.records, s.jobs.map (Option.map (Prod.map (Account.Job.map g) id)), s.renewals, s.held, s.past,
    s.first.map (Raid.Site.map f g h)⟩
abbrev State.by (F : Maps K St SK K' St' SK') (s : State K St SK) := s.map F.k F.st F.sk
def waits (j : Option (Account.Job St × Slip)) : List St := j.elim [] (·.1.held)
def State.live (s : State K St SK) : List St := s.jobs.flatMap waits ++ s.book.held

omit [Raid.Channel] in
theorem nat_run (s : State K St SK) (d) {p p'} (h : NatA F (Account.Next.map F.st) p p') {m m'}
    (hm : ∀ j, m' (Account.Job.map F.st j) = m j) (n) :
    Nat' F (Prod.map id (State.by F)) (s.run d p m n) ((s.by F).run d p' m' n) := by
  refine (h _).map ?_
  rintro ⟨_ | ⟨x, j⟩ | _ | _, b⟩ <;> try rfl
  have := hm j
  cases j <;> simp only [Account.Job.map] at this <;>
    simp only [Prod.map_apply, id, Except.map, Account.Next.map, Account.Job.map, State.map, this, List.map_append] <;> rfl

omit [Raid.Channel] in
theorem tr_run (s : State K (S × ℕ) SK) (d) {p pre} (h : TrA pre p Account.Next.held) (m n) :
    Tr (pre ++ s.live) (s.run d p m n) fun o => o.2.live := by
  refine .map s.live (h _) (.refl _) ?_
  rintro ⟨_ | ⟨x, j⟩ | _ | _, b⟩ <;> try exact .refl _
  refine List.Perm.subperm ?_
  simp only [State.live, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  exact List.perm_append_comm_assoc ..

omit [Raid.Channel] in
theorem nat_start (s : State K St SK) (c d) {p p'} (h : ∀ w, NatA F (Account.Next.map F.st) (p w) (p' (w.map F.k))) {m m'}
    (hm : ∀ j, m' (Account.Job.map F.st j) = m j) (n) :
    Nat' F (Prod.map id (State.by F)) (s.start tenant c d p m n) ((s.by F).start tenant c d p' m' n) := by
  refine (Nat'.run (nat_web _ _)).bind ?_
  rintro (_ | w)
  exacts [.pure' rfl, nat_run s d (h w) hm n]

omit [Raid.Channel] in
theorem tr_start (s : State K (S × ℕ) SK) (c d) {p} (h : ∀ w, TrA [] (p w) Account.Next.held) (m n) :
    Tr s.live (s.start tenant c d p m n) fun o => o.2.live := by
  refine .calm_bind (Tr.calm_run (tr_web _ _)) ?_
  rintro (_ | w)
  exacts [.pure' (.refl _), tr_run s d (h w) m n]

omit [Raid.Channel] in
theorem nat_reply (s : State K St SK) (d j job x r g k) : Nat' F (Prod.map id (State.by F))
    (s.reply tenant d j job x r g k) ((s.by F).reply tenant d j (job.map F.st) x r g k) := by
  have a : (waiting (job.map F.st)).account = (waiting job).account := by cases job <;> rfl
  have b : record (job.map F.st) = record job := by cases job <;> rfl
  have e : (s.by F).jobs.set j none = (s.jobs.set j none).map (Option.map (Prod.map (Account.Job.map F.st) id)) := by
    simp only [State.map, List.map_set, Option.map_none]
  unfold State.reply
  simp only [a, b, e]
  refine (nat_run (F := F) { s with records := Function.update s.records _ _, jobs := s.jobs.set j none } d
    (Account.nat_resume r job) (m := fun _ => .other) (m' := fun _ => .other) (fun _ => rfl) _).bind ?_
  rintro ⟨o, t⟩
  refine .pure' (Prod.ext rfl ?_)
  simp only [Prod.map_apply, id, State.map, Raid.Site.map]
  congr 1
  cases s.first
  · simp only [Option.map_none, Option.none_or]; split <;> rfl
  · rfl

omit [Raid.Channel] in
theorem tr_reply (s : State K (S × ℕ) SK) (d) {j job x} (e : s.jobs[j]?.join = some (job, x)) (r g k) :
    Tr s.live (s.reply tenant d j job x r g k) fun o => o.2.live := by
  have := (flatMap_set waits s.jobs (Option.join_eq_some_iff.1 e) none).append_right s.book.held
  exact .bind [] (tr_run { s with records := _, jobs := _ } d (Account.tr_resume r job) ..)
    (by rw [List.append_nil, State.live, ← List.append_assoc]; exact this.subperm)
    fun _ => .pure' (by rw [List.append_nil]; exact .refl _)

theorem nat_raid (s : State K St SK) (q : Raid.Op) (hq : q.plain) :
    Nat' F (Prod.map id (State.by F)) (s.raid shape rates q) ((s.by F).raid shape rates q) :=
  (Raid.nat_step shape rates false q hq s.book).map fun _ => rfl
theorem tr_raid (s : State K (S × ℕ) SK) (q : Raid.Op) (hq : q.plain) :
    Tr s.live (s.raid shape rates q) fun o => o.2.live :=
  .map (s.jobs.flatMap waits) (Raid.tr_step shape rates false q hq s.book) List.perm_append_comm.subperm
    fun _ => List.perm_append_comm.subperm

def Op.plain : Op → Prop | .key | .load .. => False | _ => True

theorem nat_yard (q : Op) (hq : q.plain) (s : State K St SK) :
    Nat' F (Prod.map id (State.by F)) (State.step shape rates tenant q s) (State.step shape rates tenant q (s.by F)) := by
  have t (a pw) (j : Account.Job St) : (s.by F).tries a pw (j.map F.st) = s.tries a pw j := by cases j <;> rfl
  cases q
  case key | load => exact hq.elim
  case corrupt i => exact nat_raid shape rates s (.corrupt i) trivial
  case draw D =>
    simp only [State.step]; split
    exacts [nat_raid shape rates s (.draw D) trivial, .pure' rfl]
  case send x m n => exact nat_raid shape rates s (.send x m n) trivial
  case enrol =>
    exact .elim_id _ (.pure' rfl) fun _ => nat_start tenant s _ _ (fun w => Account.nat_begin shape w _) (by intro; rfl) _
  case check | change =>
    exact .elim_id _ (.pure' rfl) fun _ => nat_start tenant s _ _ (fun w => Account.nat_begin shape w _) (t _ _) _
  case renew =>
    exact .elim_id _ (.pure' rfl) fun _ =>
      nat_start tenant { s with renewals := _ } _ _ (fun w => Account.nat_renew shape w _) (by intro; rfl) _
  case answer d j src k =>
    have e : (s.by F).jobs[j]?.join = s.jobs[j]?.join.map (Prod.map (Account.Job.map F.st) id) := by
      simp only [State.map, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
    simp only [State.step, e]
    rcases s.jobs[j]?.join with _ | ⟨job, x⟩
    · exact .pure' rfl
    have a : (waiting (job.map F.st)).record = (waiting job).record := by cases job <;> rfl
    cases src
    · exact (nat_raid shape rates s _ (by trivial)).bind fun o => (nat_reply ..).map fun _ => rfl
    · simp only [Option.map_some, Option.elim_some, Prod.map_apply, id, a, show (s.by F).book = s.book.by F from rfl,
        Raid.Site.bends, Raid.Site.holds, Raid.Site.refs_map]
      exact .ite (fun _ => (nat_reply ..).map fun _ => rfl) fun _ => .pure' rfl
    · exact (nat_reply ..).map fun _ => rfl
  case steal a =>
    refine .pure' (Prod.ext rfl ?_)
    simp only [Prod.map_apply, show (s.by F).held = s.held from rfl, show (s.by F).records = s.records from rfl]
    cases s.held a <;> cases s.records a <;> rfl
  case plant => exact .pure' rfl
  case restore i =>
    refine .pure' (Prod.ext rfl ?_)
    simp only [Prod.map_apply, show (s.by F).past = s.past from rfl]
    cases s.past[i]? <;> rfl

theorem tr_yard (q : Op) (hq : q.plain) (s : State K (S × ℕ) SK) :
    Tr s.live (State.step shape rates tenant q s) fun o => o.2.live := by
  have nil {l : List (S × ℕ)} : (l ++ []).Subperm l := by rw [List.append_nil]
  have nil' {l : List (S × ℕ)} : l.Subperm (l ++ []) := by rw [List.append_nil]
  cases q
  case key | load => exact hq.elim
  case corrupt | send => exact tr_raid shape rates s _ (by trivial)
  case draw =>
    simp only [State.step]; split
    exacts [tr_raid shape rates s _ (by trivial), .pure' (.refl _)]
  case enrol | check | change =>
    exact Tr.elim _ (.pure' (.refl _)) fun _ => tr_start tenant s _ _ (fun w => Account.tr_begin shape w _) ..
  case renew c d i =>
    exact Tr.elim _ (.pure' (.refl _)) fun n =>
      tr_start tenant { s with renewals := s.renewals.set i none } c d (fun w => Account.tr_renew shape w n.1) _ _
  case answer d j src k =>
    simp only [State.step]
    rcases e : s.jobs[j]?.join with _ | ⟨job, x⟩
    · exact .pure' (.refl _)
    cases src
    · simp only [Option.elim_some, State.raid, bind_map_left]
      exact .bind (s.jobs.flatMap waits) (Raid.tr_step shape rates false _ (by trivial) s.book) List.perm_append_comm.subperm
        fun o => .map [] (tr_reply tenant { s with book := o.2 } d e ..)
          (by rw [List.append_nil]; exact List.perm_append_comm.subperm) fun _ => nil'
    · exact .ite (fun _ => .map [] (tr_reply tenant s d e ..) nil fun _ => nil') fun _ => .pure' (.refl _)
    · exact .map [] (tr_reply tenant s d e ..) nil fun _ => nil'
  case steal =>
    refine .pure' ?_
    dsimp only
    split <;> exact .refl _
  case plant => exact .pure' (.refl _)
  case restore i =>
    refine .pure' ?_
    dsimp only
    cases s.past[i]? <;> exact .refl _

section
variable {α} (win : ∀ {K St SK}, α → State K St SK → Prop)

abbrev yardShaped : Shaped (yard shape rates tenant @win) := ⟨fun F s => s.by F, State.live⟩

theorem yard_init : Lin (K := K) (St := S) (SK := SK) (yardShaped shape rates tenant @win).Rel {}
    (yard shape rates tenant @win).init (yard shape rates tenant @win).init :=
  .pure ⟨{}, rfl, rfl, by simp [Own, State.live, Raid.Site.held]⟩

theorem yard_step (q) (s : State K S SK) (s' T) (h : (yardShaped shape rates tenant @win).Rel s s' T) :
    Lin (fun o o' T' => o.1 = o'.1 ∧ (yardShaped shape rates tenant @win).Rel o.2 o'.2 T') T
      ((yard shape rates tenant @win).step q s) ((yard shape rates tenant @win).step q s') := by
  let Z := yardShaped shape rates tenant @win
  by_cases hq : q.plain
  · exact Z.step _ (fun F s => nat_yard shape rates tenant q hq s) (fun s => tr_yard shape rates tenant q hq s) h
  obtain ⟨s₀, rfl, rfl, o⟩ := h
  have up : ∀ (l : List (Option K)) (l' : List (Option SK)) (a : List (Key _)) (a' : List (Key _)), Z.Rel
      { Z.map (toReal _ _) s₀ with
        book.secrets := (Z.map (toReal _ _) s₀).book.secrets ++ a.map (Prod.map id (toReal (T.ks ++ l) (T.sks ++ l')).sk)
        book.keys := (Z.map (toReal _ _) s₀).book.keys ++ a'.map (Prod.map id (toReal (T.ks ++ l) (T.sks ++ l')).k) }
      { Z.map (toNum _ _) s₀ with
        book.secrets := (Z.map (toNum _ _) s₀).book.secrets ++ a.map (Prod.map id (toNum (T.ks ++ l) (T.sks ++ l')).sk)
        book.keys := (Z.map (toNum _ _) s₀).book.keys ++ a'.map (Prod.map id (toNum (T.ks ++ l) (T.sks ++ l')).k) }
      ⟨T.sks ++ l', T.ks ++ l, T.sts⟩ := fun l l' a a' => by
    let u (x : Raid.Site (In T.ks) (S × ℕ) (In T.sks)) : Raid.Site (In (T.ks ++ l)) (S × ℕ) (In (T.sks ++ l')) :=
      { x with secrets := x.secrets.map (Prod.map id (In.up l')), keys := x.keys.map (Prod.map id (In.up l)) }
    refine ⟨⟨{ u s₀.book with secrets := (u s₀.book).secrets ++ a, keys := (u s₀.book).keys ++ a' },
      s₀.records, s₀.jobs, s₀.renewals, s₀.held, s₀.past, s₀.first.map u⟩, ?_, ?_, o⟩ <;>
    · simp only [Z, u, State.map, Raid.Site.map, List.map_map, List.map_append, Option.map_map]
      congr 1
      refine congrArg (Option.map · s₀.first) (funext fun x => ?_)
      simp only [Function.comp_apply, Raid.Site.map, List.map_map]; rfl
  cases q
  case key =>
    refine .gen fun r => ?_
    rcases r with _ | ⟨sk, pk, kref⟩
    · exact .pure ⟨rfl, by simpa [Tab.addSK] using up [] [none] [] []⟩
    refine .validate _ _ fun r => .pure ⟨rfl, ?_⟩
    rcases r with _ | k
    · exact up [none] [some sk] [(kref, In.new _ sk)] []
    · exact up [some k] [some sk] [(kref, In.new _ sk)] [(kref, In.new _ k)]
  case load pk kref =>
    refine .validate _ _ fun r => .pure ⟨by cases r <;> rfl, ?_⟩
    rcases r with _ | k
    · simpa [Tab.addK] using up [none] [] [] []
    · have := up [some k] [] [] [(kref, In.new _ k)]
      simp only [List.map_nil, List.append_nil] at this
      exact this
  all_goals exact (hq trivial).elim

theorem yard_linear
    (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a s, win a (s.map f g h) ↔ win a s) :
    (yard shape rates tenant @win).Linear :=
  (yardShaped shape rates tenant @win).linear (yard_init shape rates tenant _) (yard_step shape rates tenant _) (fun _ _ _ => rfl)
    (fun _ _ => rfl) fun F a s => by classical exact decide_eq_decide.2 (hw ..)
end

theorem guessing_linear (g p) : (guessing shape rates tenant g p).Linear :=
  yard_linear shape rates tenant _ fun _ _ _ _ _ =>
    and_congr .rfl (and_congr (Raid.Site.fair_map ..) Option.map_eq_none_iff)
theorem forging_linear (g p) : (forging shape rates tenant g p).Linear :=
  yard_linear shape rates tenant _ fun f g h _ s => by
    change (∃ b ∈ s.first.map _, _) ↔ _
    cases s.first <;> simp [Raid.Site.fair_map]

end Sylvanite.Pw.Yard
