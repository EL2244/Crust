import Sylvanite.Witness.PwAccountRenew
import Sylvanite.Witness.PwAccountLeak
/-! Two new accounts with other names and passwords can be exchanged from their first step on. A web server that shows a name, a
password or its length in a message, or whose verdict depends on what the password is, loses that game. -/
namespace Sylvanite.Pw.Account.Wit
open Final Final.Model Harden Web Ind Recover
variable {M : Model Bytes H}
attribute [local instance] Renews.shipped

/-- Accounts that have a name and a password and no step leak the same. -/
theorem born_level {p p' : Bytes} (h : p.length < 2 ^ 20) (h' : p'.length < 2 ^ 20) :
    Book.shows ⟨[p], [(2, .named)]⟩ (allBut 4 p p') = Book.shows ⟨[p'], [(3, .named)]⟩ (allBut 4 p p') :=
  level h h' (by simp) (by simp) rfl nofun

/-- The message of an enrolment begins with `μ` of name and password. -/
def marking (μ : Bytes → Bytes → Bytes) : Begin := fun w a => match a with
  | .enrol n pw => (fun | .send m j => .send (μ n pw ++ m) j | x => x) <$> begin shape w a
  | a => begin shape w a

/-- One password passes under every name, and no other does. -/
def master (p : Bytes) : Begin := fun w a => match a with
  | .check _ pw => if pw = p then pure (.done []) else fail .denied
  | a => begin shape w a

/-- `[0]` is told `p` and `[1]` is told `p'`; they are hidden, and one step follows. -/
noncomputable def born (p p' : Bytes) (e : Event) (look : Out → Bool) : Plan M Bool :=
  Model.call (RG := Swap.Ans) (.obs (.ask ([], [1]))) >>= fun _ =>
  Model.call (RG := Swap.Ans) (.obs (.ask ([], [2]))) >>= fun _ =>
  Model.call (RG := Swap.Ans (Λ := Λ)) (.obs (.tell 0 p)) >>= fun _ =>
  Model.call (RG := Swap.Ans (Λ := Λ)) (.obs (.tell 1 p')) >>= fun _ =>
  go 0 0 0 2 (.named [0]) >>= fun _ => go 0 1 0 3 (.named [1]) >>= fun _ =>
  Model.call (RG := Swap.Ans) (.hide (allBut 4 p p') [0, 1] (Equiv.swap 0 1)) >>= fun _ =>
  Model.call (RG := Swap.Ans (Λ := Λ)) (.obs (.step 0 (allBut 4 p p') (cfg 0, desk, 4, e))) >>= fun o =>
  pure (look ((o.bind (·.1)).bind (·.1)))

variable {f : Bytes → Block} {B : Begin} {Z : Resume} {p p' : Bytes}

theorem Goes.tell {α b n u a h c Φ} {k : _ → M.Adv (Swap Λ) Swap.Ans α}
    (next : ∀ o, Goes f B Z b (k o) (fun _ => none) (Function.update a n { a n with book.told := (a n).book.told ++ [u] }, h, c) Φ) :
    Goes f B Z b (Model.call (RG := Swap.Ans (Λ := Λ)) (.obs (.tell n u)) >>= k) (fun _ => none) (a, h, c) Φ := next _

theorem named_told {h : Shared ℕ} {n} (h₁ : n ∉ h.names) (h₂ : n.length < 2 ^ 20) : Always (P f)
    (fun o => o.2.1 = { book := ⟨[p], [(h.count, .named)]⟩, name := n } ∧ ∃ d : Bytes, (h.decoy.elim (d.length = 32) (· = d)) ∧
      o.2.2 = { h with decoy := some d, names := n :: h.names, count := h.count + 1 })
    (stepWith shape B Z (cfg 0, desk, h.count, .named n) { book := ⟨[p], []⟩ } h) := by
  have e : ¬(n ∈ h.names ∨ 2 ^ 20 ≤ n.length) := by simp [h₁]; omega
  refine Always.bind (Φ := fun d : Bytes => h.decoy.elim (d.length = 32) (· = d)) ?_ fun d x => ?_
  · cases h.decoy
    exacts [.query _ _ fun r x => .pure _ x, .pure _ rfl]
  · simp only [e, lt_irrefl, if_false]
    exact .pure _ ⟨rfl, d, x, rfl⟩

def fresh (b : Bool) (p p' : Bytes) : Acct ℕ := { book := ⟨[if b then p' else p], [(who b + 2, .named)]⟩, name := nameOf b }

theorem born_wins {e look} (h : p.length < 2 ^ 20) (h' : p'.length < 2 ^ 20)
    (ad : ∀ b, (allBut 4 p p').admits ((fresh b p p').book.shows (allBut 4 p p')) e)
    (run : ∀ b (d : Bytes), d.length = 32 → Always (P f) (look ·.1 = b) (stepWith shape B Z (cfg 0, desk, 4, e) (fresh b p p') (sh d 4))) :
    Wins (M := M) f B Z (born p p' e look) := fun b => by
  refine .map ?_
  erw [swapped, wrap_map]
  refine .map (show Goes f B Z b (born p p' e look) _ (fun _ => {}, {}, _) (· = b) from ?_)
  refine .load fun _ _ => .load fun _ _ => .tell fun _ => .tell fun _ => ?_
  refine .step rfl ⟨Nat.zero_le _, rfl⟩ (named_told (p := p) (by simp) (by decide)) ?_
  rintro ⟨_, x, _⟩ _ _ ⟨rfl, d, l, rfl⟩
  refine .step rfl ⟨Nat.zero_le _, rfl⟩ (named_told (p := p') (by simp) (by decide)) ?_
  rintro ⟨_, y, _⟩ _ _ ⟨rfl, _, rfl, rfl⟩
  refine .hide (born_level h h') ?_
  cases b
  · exact .step (n' := 0) (by simp [route]) ⟨le_rfl, ad false⟩ (run false _ l) fun _ _ _ e => .pure _ e
  · exact .step (n' := 1) (by simp [route]) ⟨le_rfl, ad true⟩ (run true _ l) fun _ _ _ e => .pure _ e

theorem enrol_sends {d n pw : Bytes} {x : Acct ℕ} (ln : n.length < 2 ^ 20) (lp : pw.length < 2 ^ 20) (e : (on x).records n = none) :
    Always (P f) (Says fun _ _ => True) ((begin shape (web d [1]) (.enrol n pw)).run (on x)) := by
  have : ¬ 2 ^ 20 ≤ n.length ∧ ¬ 2 ^ 20 ≤ pw.length := by omega
  simp only [begin, List.any, this]
  change Always _ _ ((if ((on x).records n).isSome then _ else _ : Act ℕ ℕ ℕ _).run
    { on x with ledger := [some 0, some 0], written := [0] })
  rw [e]
  refine sends (R := fun _ _ => True) (Φ := fun _ => True) ?_ rfl fun _ y => ⟨_, _, rfl, y⟩
  refine ((base f).rand' 32).bind fun k lk => ((base f).rand' 32).bind fun h lh => .step (a := 1)
    (.step (.need rfl) (.pure rfl)) (.step ((base f).hash ..) ?_)
  exact (start_ok f d _ _ (k := [1]) (by decide) (r := (web d [1]).blank h) rfl lh).bind fun _ y => .pure trivial

/-- A mark of name or password in a message. -/
theorem marking_loses {μ} (h : p.length < 2 ^ 20) (h' : p'.length < 2 ^ 20) (l : (μ [0] p).length = (μ [1] p').length)
    (ne : μ [0] p ≠ μ [1] p') : Wins (M := M) f (marking μ) plain
      (born p p' (.enrol (.inl 0)) fun o => (whole o).take (μ [1] p').length = μ [1] p') := by
  refine born_wins h h' (fun b => ⟨rfl, .inr nofun⟩) fun b d ld => ?_
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq ld 0 (by simp)]
  refine Always.bind (Φ := Says fun m _ => ∃ r, m = μ (nameOf b) (if b then p' else p) ++ r) ?_ ?_
  · refine (enrol_sends (x := fresh b p p') (by cases b <;> simp [fresh, nameOf]) (by cases b <;> assumption) (looked rfl)).bind ?_
    rintro ⟨_, _⟩ ⟨m, j, ⟨⟩, -⟩
    exact .pure _ ⟨_, _, rfl, m, rfl⟩
  · rintro ⟨_, _⟩ ⟨_, j, ⟨⟩, r, rfl⟩
    refine .pure _ ?_
    cases b
    · exact decide_eq_false fun e => ne ((List.take_left' l).symm.trans e)
    · exact decide_eq_true (List.take_left' rfl)

theorem name_loses : Wins (M := M) f (marking fun n _ => n) plain (born [] [] (.enrol (.inl 0)) fun o => (whole o).take 1 = [1]) :=
  marking_loses (μ := fun n _ => n) (by decide) (by decide) rfl (by decide)
theorem password_loses : Wins (M := M) f (marking fun _ p => p) plain (born [2] [3] (.enrol (.inl 0)) fun o => (whole o).take 1 = [3]) :=
  marking_loses (μ := fun _ p => p) (by decide) (by decide) rfl (by decide)
theorem length_loses : Wins (M := M) f (marking fun _ p => be32 p.length) plain
    (born [2] [2, 2] (.enrol (.inl 0)) fun o => (whole o).take 4 = be32 2) :=
  marking_loses (μ := fun _ p => be32 p.length) (by decide) (by decide) rfl (by decide)

/-- A verdict that depends on what the password is. -/
theorem master_loses : Wins (M := M) f (master [2]) plain
    (born [2] [3] (.check (.inl 0) .seen) fun o => o matches some (.error _, _)) := by
  refine born_wins (by decide) (by decide) (fun b => ⟨.inl rfl, nofun, .inr nofun⟩) fun b d ld => ?_
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq ld 0 (by simp)]
  cases b <;> exact .pure _ rfl

/-- A check writes to the ledger if the password is `p`, and a change is denied under the name `[1]` only. -/
def noting (p : Bytes) : Begin := fun w a => match a with
  | .check _ pw => if pw = p then (do write 7; pure (.done [])) else fail .denied
  | .change n .. => if n = [1] then fail .denied else pure (.done [])
  | a => begin shape w a

/-- The ledger shows the verdict of a quiet check. -/
theorem noting_loses : Wins (M := M) f (noting [2]) plain
    (born [2] [3] (.check (.inl 0) .quiet) fun o => o matches some (_, [], _)) := by
  refine born_wins (by decide) (by decide) (fun b => ⟨trivial, nofun, .inr nofun⟩) fun b d ld => ?_
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq ld 0 (by simp)]
  cases b <;> exact .pure _ rfl

/-- A change shows the name. -/
theorem change_loses : Wins (M := M) f (noting [2]) plain
    (born [2] [3] (.change (.inl 0) (.inl 0)) fun o => o matches some (.error _, _)) := by
  refine born_wins (by decide) (by decide) (fun b => ⟨.inl rfl, rfl, .inr nofun⟩) fun b d ld => ?_
  simp only [stepWith, sh, Option.elim, pure_bind, lt_irrefl, if_false, web_eq ld 0 (by simp)]
  cases b <;> exact .pure _ rfl

theorem pw_born_wins : type_of% @born_level ∧ type_of% @name_loses ∧ type_of% @password_loses ∧ type_of% @length_loses ∧
    type_of% @master_loses ∧ type_of% @noting_loses ∧ type_of% @change_loses :=
  ⟨@born_level, @name_loses, @password_loses, @length_loses, @master_loses, @noting_loses, @change_loses⟩

end Sylvanite.Pw.Account.Wit
