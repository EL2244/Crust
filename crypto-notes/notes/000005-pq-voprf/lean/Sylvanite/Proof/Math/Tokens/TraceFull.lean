import Sylvanite.Proof.Math.Tokens.TraceMore
/-! A second invariant: what is sent, finalized and shown comes from the events of the operation. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type}

/-- The results of Blind, oldest first; `ins` and `outsOf` list its inputs and the outputs of Finalize. -/
def results : Past N A W → List Bytes
  | [] => []
  | (.blind .., .bytes b) :: l => results l ++ [b]
  | _ :: l => results l
def ins : Past N A W → List (Inp N)
  | [] => []
  | (.blind xs _, _) :: l => ins l ++ xs
  | _ :: l => ins l
def outsOf : Past N A W → List A
  | [] => []
  | (.finalize _, .outputs ys) :: l => outsOf l ++ ys
  | _ :: l => outsOf l

theorem skip_blind {a : Action N A W} (h : a.isBlind = false) (ev l) :
    results ((a, ev) :: l) = results l ∧ ins ((a, ev) :: l) = ins l := by cases a <;> first | exact ⟨rfl, rfl⟩ | cases h
theorem skip_fin {a : Action N A W} (h : a.isFinalize = false) (ev l) : outsOf ((a, ev) :: l) = outsOf l := by
  cases a <;> first | rfl | cases h

theorem Quiet.nil {l : Past N A W} (h : Quiet l) : results l = [] ∧ ins l = [] := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨a, b⟩ := skip_blind (a := x.1) (by simpa using h.2 x (.head _)) x.2 l
    rw [a, b]; exact ih ⟨fun y hy => h.1 y (.tail _ hy), fun y hy => h.2 y (.tail _ hy)⟩

theorem Unsent.nil {l : Past N A W} (h : Unsent l) : outsOf l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [skip_fin (a := x.1) (by simpa using (h x (.head _)).2) x.2 l]; exact ih fun y hy => h y (.tail _ hy)

theorem mem_ins {l : Past N A W} {xs t ev} (h : (.blind xs t, ev) ∈ l) : ∀ x ∈ xs, x ∈ ins l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    intro x hx
    rcases List.mem_cons.1 h with rfl | g
    · exact List.mem_append_right _ hx
    · obtain ⟨a, e⟩ := y
      cases a <;> first | exact ih g x hx | exact List.mem_append_left _ (ih g x hx)

variable (c : Config L) (o : Obj L N A W)

def Made (p : Plan) (got : List (Cred N A)) : Prop :=
  ∃ e ns, KeyOk c o p e ∧ (o.op = 1 ∧ ∃ x ∈ o.cur, x.1.isPost) ∧ fins o.cur = c.count ∧ ins o.cur = ns.map (inp c p e) ∧ Drawn c o ns ∧
    got = signed c p e ns (outsOf o.cur)

def Took (x : Cred N A) : Prop :=
  ∃ p old w v, (Aim c o p ∧ Walled o.cur) ∧ Quiet o.cur ∧ (.readW, .wallet old (some w)) ∈ o.cur ∧ v ≤ top ∧ (pick c.kind.value p w.held).1 = some x ∧
    (.swapW old ⟨v, (pick c.kind.value p w.held).2⟩, .flag true) ∈ o.cur

def sent (l : List Bytes) : Bytes := if 1 < c.count then encRequests l else l.headD []

def More : At L N A → Action N A W → Prop
  | .idle, a => ∀ x, a = .header x → o.op = 0 ∧ Took c o x
  | .blind p e ns reqs, _ => reqs = (results o.cur).map (request c p e) ∧
      ins o.cur = (ns.take (reqs.length * c.kind.outputs)).map (inp c p e)
  | .post p e ns, a => (∃ l, a = .post p.url c.form (sent c ((results o.cur).map (request c p e))) l) ∧
      ins o.cur = ns.map (inp c p e) ∧ Drawn c o ns
  | .finalize p e ns as parts i, a => a = .finalize (parts.getD i []) ∧ as = outsOf o.cur ∧
      ins o.cur = ns.map (inp c p e) ∧ Drawn c o ns ∧ parts.length = c.count ∧ i < c.count
  | .addRead p got, _ => Made c o p got
  | .addSwap p got, a => Made c o p got ∧ ∃ old w, (.readW, .wallet old (some w)) ∈ o.cur ∧
      w.version + 1 ≤ top ∧ a = .swapW old ⟨w.version + 1, add (others c.kind.value p w.held) got⟩
  | .refundRead _ e _, _ | .refundSwap _ e _, _ => ∀ x, e ≠ .show x
  | .forgetSwap, a => ∃ old w, (.readW, .wallet old w) ∈ o.cur ∧
      a = .swapW old ⟨w.elim 0 fun w => min (w.version + 1) top, []⟩
  | _, _ => True

abbrev Also (x : Next L N A W) : Prop := More c o x.2.1 x.2.2

variable {c o} {m : Memory} {ev : Event N A W}

theorem also_stop (e) : Also c o (stop m e) := nofun
theorem also_ite {p : Prop} [Decidable p] {a b : Next L N A W} (ha : p → Also c o a) (hb : ¬ p → Also c o b) :
    Also c o (if p then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem also_retry {n} {a b : Next L N A W} (ha : Also c o a) (hb : Also c o b) : Also c o (retry n a b) :=
  also_ite (fun _ => ha) fun _ => hb
theorem also_orStop {α} {x : Except Err α} {k} (hk : ∀ a, x = .ok a → Also c o (k a)) : Also c o (orStop m x k) := by
  cases x; exacts [nofun, hk _ rfl]
theorem also_orRefund {α t} {x : Except Err α} {k} (hk : ∀ a, x = .ok a → Also c o (k a)) :
    Also c o (orRefund m t x k) := by cases x; exacts [nofun, hk _ rfl]
theorem also_haveKey (p e) : Also c o (haveKey m p e) := trivial
theorem also_needKey (p) : Also c o (needKey c m p) := by
  unfold needKey; split
  · exact also_stop _
  · exact also_ite (fun _ => also_stop _) fun _ => also_ite (fun _ => also_haveKey ..) fun _ => trivial
theorem also_finish {e : End N A} (h : ∀ x, e ≠ .show x) : Also c o (finish m e) := by
  cases e
  · exact absurd rfl (h _)
  all_goals exact nofun

theorem Drawn.after {ns} (h : Drawn c o ns) : Drawn c (o.after ev) ns := ⟨.tail _ h.1, h.2⟩
theorem ins_after {a} (ha : o.act = a) (h : a.isBlind = false := by rfl) : ins (o.after ev).cur = ins o.cur :=
  (skip_blind (ha ▸ h) _ _).2
theorem Made.after {p got} (h : Made c o p got) {a} (ha : o.act = a) (h1 : a.isBlind = false := by rfl)
    (h2 : a.isFinalize = false := by rfl) : Made c (o.after ev) p got := by
  obtain ⟨e, ns, a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨e, ns, a1.after, ⟨a2.1, a2.2.imp fun _ x => ⟨.tail _ x.1, x.2⟩⟩, by rw [fins_after ha, h2, a3]; rfl, (ins_after ha h1).trans a4, a5.after,
    by rw [a6, after_cur, skip_fin (ha ▸ h2)]⟩

theorem step_also (hb : 1 ≤ c.batch) (hs : ∀ b k n l, L.split b k n = .ok l → l.length = n) {pos}
    (h : Inv c o m pos o.act) (g : More c o pos o.act) : Also c (o.after ev) (step c m pos ev) := by
  have one := one_le_count hb
  cases pos
  case idle => exact also_stop _
  case dueRead => exact also_orStop fun _ _ => also_ite (fun _ => nofun) fun _ => trivial
  case list =>
    refine also_orStop fun _ _ => ?_
    unfold listed; split; · exact also_stop _
    split; exacts [also_stop _, trivial]
  case dueSwap => exact also_orStop fun _ _ => also_ite (fun _ => also_needKey _) fun _ => also_stop _
  case takeRead p =>
    refine also_orStop fun ⟨old, w⟩ _ => ?_
    dsimp only
    cases (pick c.kind.value p w.held).1; exacts [also_stop _, trivial]
  case takeSwap x =>
    obtain ⟨hw, h0, hq, p, old, w, ⟨hp, hr, hv⟩, hf, ha⟩ := h
    refine also_orStop fun ok hk => also_ite (fun hok => ?_) fun _ => also_stop _
    subst hok
    obtain rfl := toFlag_ok hk
    rintro _ ⟨⟩
    exact ⟨h0, p, old, w, _, ⟨hp, walled_after hw ha⟩, quiet_after hq ha, .tail _ hr, hv, hf, head_mem ha⟩
  case keyRead =>
    exact also_orStop fun _ _ => also_ite (fun _ => trivial) fun _ => also_ite (fun _ => trivial) fun _ => trivial
  case keyCheck | keyNew => exact also_orStop fun _ _ => also_ite (fun _ => trivial) fun _ => trivial
  case keyOld => simp only [step]; split; exacts [also_haveKey .., also_haveKey .., trivial]
  case keySwap => exact also_orStop fun _ _ => also_haveKey ..
  case beginRead => exact also_orStop fun _ _ => also_ite (fun _ => also_stop _) fun _ => trivial
  case beginSwap => exact also_orStop fun _ _ => also_ite (fun _ => trivial) fun _ => also_retry trivial (also_stop _)
  case forgetSwap => exact also_orStop fun _ _ => also_ite (fun _ => nofun) fun _ => also_stop _
  case forgetRead => simp only [step]; split; exacts [⟨_, _, head_mem h.1, rfl⟩, also_stop _]
  case nonces p e =>
    obtain ⟨ha, -, -, hq, -⟩ := h
    cases ev
    case nonces ns =>
      have := (quiet_after (ev := .nonces ns) hq ha).nil
      exact also_ite (fun _ => ⟨by rw [this.1]; rfl, by rw [this.2]; simp⟩) fun _ => nofun
    all_goals exact nofun
  case blind p e ns reqs =>
    obtain ⟨ha, -, -, -, -, -, hd, -, hlt, -⟩ := h
    obtain ⟨g1, g2⟩ := g
    refine also_orStop fun b hb' => ?_
    obtain rfl := toBytes_ok hb'
    have e1 : reqs ++ [request c p e b] = (results (o.after (.bytes b)).cur).map (request c p e) := by
      rw [after_cur, ha, results, List.map_append, ← g1]; rfl
    have e2 : ins (o.after (.bytes b)).cur =
        (ns.take ((reqs ++ [request c p e b]).length * c.kind.outputs)).map (inp c p e) := by
      rw [after_cur, ha, ins, g2, inputs, ← List.map_append, List.length_append, List.length_singleton, add_mul, one_mul,
        List.take_add]
    refine also_ite (fun _ => ⟨e1, e2⟩) fun x => ⟨⟨_, by rw [← e1]; rfl⟩, ?_, hd.after⟩
    rw [e2, List.take_of_length_le]
    rw [hd.2, mul_comm]; exact Nat.mul_le_mul_right _ (not_lt.1 x)
  case post p e ns =>
    obtain ⟨⟨b, l, ha⟩, -, -, hu, -⟩ := h
    refine also_orRefund fun parts hr => ⟨by cases parts <;> rfl, ?_, (ins_after ha).trans g.2.1, g.2.2.after, ?_, by omega⟩
    · rw [after_cur, skip_fin (by rw [ha]; rfl), hu.nil]
    · obtain ⟨_, b, -, a1, a2⟩ := responses_ok L N A W hr
      by_cases hc : 1 < c.count
      · obtain ⟨ps, b1, -, b2⟩ := a2 hc; rw [b2, hs _ _ _ _ b1]
      · have := a1 (by omega); omega
  case finalize p e ns as parts i =>
    obtain ⟨-, hk, h2, -, -, hi, -, _, _, _, _, _, hx, -⟩ := h
    obtain ⟨ha, g1, g2, g3, g4, g5⟩ := g
    cases ev
    case outputs out =>
      have e1 : as ++ out = outsOf (o.after (.outputs out)).cur := by rw [after_cur, ha, outsOf, g1]
      exact also_ite (fun _ => also_stop _) fun _ => also_ite
        (fun x => ⟨rfl, e1, (ins_after ha).trans g2, g3.after, g4, g4 ▸ x⟩) fun x =>
        ⟨e, ns, hk.after, ⟨h2, _, .tail _ hx, rfl⟩, by rw [fins_after ha, hi]; simp [Action.isFinalize]; omega, (ins_after ha).trans g2,
          g3.after, by rw [e1]⟩
    all_goals exact also_stop _
  case addRead =>
    exact also_orRefund fun ⟨old, w⟩ hw => ⟨Made.after g h.1, old, w, toWallet_ok hw ▸ head_mem h.1, toWallet_lt hw, rfl⟩
  case addSwap => exact also_orRefund fun ok _ => by cases ok <;> nofun
  case refundRead => simp only [step]; split; exacts [also_finish g, g]
  case refundSwap => simp only [step]; split; exacts [also_retry g (also_finish g), also_finish g]
  all_goals exact also_orStop fun _ _ => trivial

theorem Obj.Reach.more (hb : 1 ≤ c.batch) (hs : ∀ b k n l, L.split b k n = .ok l → l.length = n) (h : o.Reach c) :
    More c o o.pos o.act := by
  induction h with
  | init => exact nofun
  | @move o mv h ih =>
    cases mv with
    | got ev => exact step_also hb hs h.good.2 ih
    | begin op f og now =>
      change Also c _ (start c o.mem op f og now)
      unfold start
      refine also_ite (fun _ => trivial) fun _ => also_ite (fun _ => ?_) fun _ => also_ite (fun _ => trivial) fun _ => also_stop _
      split
      exacts [also_stop _, also_ite (fun _ => also_stop _) fun _ => trivial]

theorem Obj.Reach.swapW (h : o.Reach c) {x y} (ha : o.act = .swapW x y) : Quiet o.cur ∨ ∃ p got, o.pos = .addSwap p got := by
  have g := h.good.2
  dsimp only at g
  rw [ha] at g
  generalize o.pos = pos at g ⊢
  cases pos
  case addSwap => exact .inr ⟨_, _, rfl⟩
  case takeSwap => exact .inl g.2.2.1
  case forgetSwap => exact .inl g.2.1
  case keyOld => rcases g with ⟨-, -, -, e | ⟨e, -⟩⟩ <;> cases e
  case beginSwap => obtain ⟨-, -, -, _, _, -, -, e⟩ := g; cases e
  case dueSwap | keySwap | post | refundSwap => obtain ⟨⟨_, _, e⟩, -⟩ := g; cases e
  case finalize => obtain ⟨⟨_, e⟩, -⟩ := g; cases e
  all_goals cases g.1

/-- The token taken is the first live one that fits, and the other live ones stay in order. -/
theorem pick_split {k} {p : Plan} {l : List (Cred N A)} {x} (h : (pick k p l).1 = some x) :
    ∃ a b, l = a ++ x :: b ∧ (∀ y ∈ a, ¬ (p.Live k y ∧ p.Takes y)) ∧ (pick k p l).2 = (a ++ b).filter (p.Live k ·) := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold pick at h ⊢; split_ifs at h ⊢ with h1 h2
    · cases h; exact ⟨[], ys, rfl, nofun, rfl⟩
    · obtain ⟨a, b, rfl, d, e⟩ := ih h
      exact ⟨y :: a, b, rfl, List.forall_mem_cons.2 ⟨fun q => h2 q.2, d⟩, by simp [e, h1]⟩
    · obtain ⟨a, b, rfl, d, e⟩ := ih h
      exact ⟨y :: a, b, rfl, List.forall_mem_cons.2 ⟨fun q => h1 q.1, d⟩, by simp [e, h1]⟩

end Sylvanite.Tok.Client
