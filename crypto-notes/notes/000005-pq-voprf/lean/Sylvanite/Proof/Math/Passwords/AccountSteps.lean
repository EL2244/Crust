import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Spec.Passwords.Account
/-! The steps of the machine use each session once and call no server. -/
namespace Sylvanite.Pw.Account
open Final Harden Web Ind Function
variable {K S St SK K' St' SK' α : Type} {F : Maps K St SK K' St' SK'} (shape : Bytes → Option Shape)

def Job.map (g : St → St') : Job St → Job St'
  | .check p a b m => .check (p.map g) a b m
  | .set p a b => .set (p.map g) a b
def Job.held : Job St → List St
  | .check p .. | .set p .. => p.held
def Next.map (g : St → St') : Next St → Next St'
  | .send m j => .send m (j.map g)
  | .passed n => .passed n
  | .done k => .done k
def Next.held : Next St → List St
  | .send _ j => j.held
  | _ => []

theorem still_heard (r) : Deskly fun _ _ _ => heard r := by
  rcases r with (_ | e) | a
  · exact .mk (.error none)
  · cases e <;> exact .mk (.error _)
  · unfold heard; dsimp only; split_ifs; exacts [.pure' _, .mk (.error none)]
theorem still_lift (x : Except Err α) : Deskly fun _ _ _ => party (lift x) :=
  ⟨fun d => (x.mapError some, d), fun _ _ _ _ => rfl⟩

theorem begin_eq (a) : ∃ c : Prop, ∃ _ : Decidable c, ∀ {K' St' SK'} (w : Web K'),
    (begin shape w a : Act K' St' SK' _) = if c then fail .malformed else ready >>= fun _ => match a with
      | .enrol account pw => lookup account >>= fun x => if x.isSome then fail .conflict else set shape w account pw none none
      | .check account pw => test shape w account pw none
      | .change account pw new => test shape w account pw (some new) := by
  refine ⟨(match a with | .enrol a p | .check a p => [a, p] | .change a p n => [a, p, n]).any (2 ^ 20 ≤ ·.length) = true,
    inferInstance, fun w => ?_⟩
  unfold begin
  cases a <;> dsimp only <;> split_ifs <;> rfl

theorem nat_set (w a pw k o) : NatA F (Next.map F.st) (set shape w a pw k o) (set shape (w.map F.k) a pw k o) :=
  (NatA.party (nat_enrol ..)).map fun _ => rfl
theorem nat_test (w a pw n) : NatA F (Next.map F.st) (test shape w a pw n) (test shape (w.map F.k) a pw n) := by
  have this (k) : (((w.map F.k).key :: (w.map F.k).older).lookup k).isSome = ((w.key :: w.older).lookup k).isSome :=
    (congrArg Option.isSome (NatP.lookup_map F.k (w.key :: w.older) k)).trans (Option.isSome_map ..)
  unfold test
  refine .sbind (.lookup' a) ?_
  rintro (_ | b)
  · exact (NatA.party (nat_verify ..)).map fun _ => rfl
  dsimp only
  cases Record.read.all b
  · exact .throw' _
  dsimp only
  rw [this]
  exact .ite ((NatA.party (nat_verify ..)).map fun _ => rfl)
    (.sbind (still_lift _) fun _ => (NatA.party (nat_verify ..)).map fun _ => rfl)
theorem nat_begin (w a) : NatA F (Next.map F.st) (begin shape w a) (begin shape (w.map F.k) a) := by
  obtain ⟨c, _, e⟩ := begin_eq shape a
  rw [e, e]
  refine .ite (.throw' _) (.sbind .ready' fun _ => ?_)
  cases a
  exacts [.sbind (.lookup' _) fun _ => .ite (.throw' _) (nat_set shape _ _ _ _ _), nat_test shape _ _ _ _, nat_test shape _ _ _ _]
theorem nat_renew (w n) : NatA F (Next.map F.st) (renew shape w n) (renew shape (w.map F.k) n) :=
  .sbind .ready' fun _ => by
    cases n.handle
    exacts [nat_set shape _ _ _ _ _, (NatA.party (nat_rekey ..)).map fun _ => rfl]
theorem nat_resume (r j) : NatA F (Next.map F.st) (resume r j) (resume r (j.map F.st)) := by
  cases j with
  | check p rec new mv =>
    refine .sbind (still_heard r) fun _ => (NatA.guarded (nat_verified ..)).bind fun o => ?_
    cases rec
    · exact .throw' _
    · exact .sbind (.lookup' p.account) fun _ => .ite (.throw' _) (.pure' (by cases new <;> rfl))
  | set p s old =>
    exact .sbind (still_heard r) fun _ => (NatA.guarded (nat_enrolled ..)).bind fun x =>
      .sbind (.swap' p.account old x) fun _ => .pure' rfl

theorem tr_set (w a pw k o) : TrA [] (set shape w a pw k o : Act K (S × ℕ) SK _) Next.held :=
  (TrA.party (tr_enrol ..)).map fun _ => rfl
theorem tr_test (w a pw n) : TrA [] (test shape w a pw n : Act K (S × ℕ) SK _) Next.held := by
  unfold test
  refine .sbind (.lookup' a) ?_
  rintro (_ | b)
  · exact (TrA.party (tr_verify ..)).map fun _ => rfl
  dsimp only
  cases Record.read.all b
  · exact .throw' _
  exact .ite ((TrA.party (tr_verify ..)).map fun _ => rfl)
    (.sbind (still_lift _) fun _ => (TrA.party (tr_verify ..)).map fun _ => rfl)
theorem tr_begin (w a) : TrA [] (begin shape w a : Act K (S × ℕ) SK _) Next.held := by
  obtain ⟨c, _, e⟩ := begin_eq shape a
  rw [e]
  refine .ite (.throw' _) (.sbind .ready' fun _ => ?_)
  cases a
  exacts [.sbind (.lookup' _) fun _ => .ite (.throw' _) (tr_set shape _ _ _ _ _), tr_test shape _ _ _ _, tr_test shape _ _ _ _]
theorem tr_renew (w n) : TrA [] (renew shape w n : Act K (S × ℕ) SK _) Next.held :=
  .sbind .ready' fun _ => by
    cases n.handle
    exacts [tr_set shape _ _ _ _ _, (TrA.party (tr_rekey ..)).map fun _ => rfl]
theorem tr_resume (r j) : TrA j.held (resume r j : Act K (S × ℕ) SK _) Next.held := by
  cases j with
  | check p rec new mv =>
    refine .sbind (still_heard r) fun _ => (TrA.guarded (tr_verified ..)).bind fun o => ?_
    cases rec
    · exact .throw' _
    · exact .sbind (.lookup' p.account) fun _ => .ite (.throw' _) (.pure' (by cases new <;> exact .refl _))
  | set p s old =>
    exact .sbind (still_heard r) fun _ => (TrA.guarded (tr_enrolled ..)).bind fun x =>
      .sbind (.swap' p.account old x) fun _ => .pure' (.refl _)

theorem cl_test (w a pw n) : ClA (test shape w a pw n) := by
  unfold test
  refine (ClA.still (.lookup' a)).bind ?_
  rintro (_ | b)
  · exact .sent (.verify ..)
  dsimp only
  cases Record.read.all b
  · exact fun _ => cl_pure _
  exact .ite (.sent (.verify ..)) ((ClA.still (still_lift _)).bind fun _ => .sent (.verify ..))
theorem cl_begin (w a) : ClA (begin shape w a) := by
  obtain ⟨c, _, e⟩ := begin_eq shape a
  rw [e]
  refine .ite (fun _ => cl_pure _) ((ClA.still .ready').bind fun _ => ?_)
  cases a
  exacts [(ClA.still (.lookup' _)).bind fun _ => .ite (fun _ => cl_pure _) (.sent (.enrol ..)), cl_test shape _ _ _ _,
    cl_test shape _ _ _ _]
theorem cl_renew (w n) : ClA (renew shape w n) := (ClA.still .ready').bind fun _ => by
  cases n.handle
  exacts [.sent (.enrol ..), .sent (.rekey ..)]
theorem cl_resume (r j) : ClA (resume r j) := by
  cases j with
  | check p rec new mv =>
    refine (ClA.still (still_heard r)).bind fun _ => (ClA.guarded (.verified ..)).bind fun o => ?_
    cases rec
    · exact fun _ => cl_pure _
    · exact (ClA.still (.lookup' _)).bind fun _ => .ite (fun _ => cl_pure _) fun _ => cl_pure _
  | set p s old =>
    exact (ClA.still (still_heard r)).bind fun _ => (ClA.guarded (.enrolled ..)).bind fun x =>
      (ClA.still (.swap' p.account old x)).bind fun _ _ => cl_pure _

end Sylvanite.Pw.Account
