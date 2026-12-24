import Gyre.Async.Quantum.Proof.Hashed.FollowOpen
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Coupling.Tell Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I}

def Off (W : Rec L → Game.Sim (Rec L)) : Prop :=
  ∀ m, Base.Plain (W m) ∧ ∀ σ, W { m with σ := σ } = (W m).bind fun m' => .ret { m' with σ := σ }
theorem bind_bind {α β γ : Type} (p : Game.Sim α) (f : α → Game.Sim β) (g : β → Game.Sim γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := bind_assoc (m := Game.Sim) p f g
theorem off_ret : Off (fun m : Rec L => .ret m) := fun _ => ⟨trivial, fun _ => rfl⟩
theorem off_if {W : Rec L → Game.Sim (Rec L)} (h : Off W) (q : Rec L → Prop) (e : ∀ m σ, q { m with σ := σ } = q m)
    [∀ m, Decidable (q m)] : Off fun m => if q m then W m else .ret m := fun m => by
  by_cases g : q m
  · simpa only [e, if_pos g] using h m
  · simpa only [e, if_neg g] using off_ret m
theorem off_fold {γ : Type} {f : Rec L → γ → Game.Sim (Rec L)} (h : ∀ x, Off (f · x)) : ∀ l : List γ, Off (l.foldlM f)
  | [] => off_ret
  | x :: l => fun m => ⟨plain_fold (fun a x => (h x a).1) _ _, fun σ => by
    simp only [List.foldlM_cons, bind_eq, (h x m).2 σ, bind_bind]
    exact congrArg _ (funext fun m' => (off_fold h l m').2 σ)⟩
section
attribute [local irreducible] Game.steps
theorem off_join (κ i) : Off (joinStep (L := L) κ i) :=
  off_if (W := fun m => (Game.steps κ i 28).bind fun v => .ret { m with pre := Function.update m.pre i v })
    (fun _ => ⟨plain_bind (plain_steps κ i 28) fun _ => trivial, fun _ => by simp only [bind_bind]; rfl⟩) (·.pre i = []) fun _ _ => rfl
theorem off_fin (κ i msg mu) : Off (finStep (L := L) κ i msg mu) := fun m =>
  ⟨Tell.plain_finStep κ i msg mu m, fun _ => by simp only [Tell.finStep, bind_bind]; rfl⟩
theorem off_key (κ) : Off (keyStep (L := L) κ) := fun m => ⟨Tell.plain_keyStep κ m, fun _ => by simp only [Tell.keyStep, bind_bind]; rfl⟩
theorem off_com (s : Sd L) (N κ l x z) : Off (comStep s N κ l x · z) :=
  off_if (W := fun m => (Coin.call (Ask.commit κ z.2 (l z) (x z)) : Game.Sim (Vec 6 Fq)).bind fun w =>
      .ret { m with com := Function.update m.com s (Function.update (m.com s) z w), made := m.made + 1 })
    (fun _ => ⟨plain_bind (eval_call _) fun _ => trivial, fun _ => by simp only [bind_bind]; rfl⟩)
    (fun m => m.com s z = none ∧ m.made < N) fun _ _ => rfl
end
theorem Off.eval {W : Rec L → Game.Sim (Rec L)} (h : Off W) {G : Type} (k : (x : Ask) → G → x.Reply × G) (m σ g) :
    evalQ k { m with σ := σ } (W { m with σ := σ }) g = ({ (evalQ k m (W m) g).1 with σ := σ }, (evalQ k m (W m) g).2) := by
  rw [(h m).2, evalQ_bind _ (h m).1 _ _ m, evalQ_ret]
abbrev aheadT (Z : Pairing I) (m : Rec L) := Z.S.q.ahead Z.S.u Z.S.H Z.τt Z.ω'.τ' Z.S.υN Z.ω'.ς Z.ω'.π m
abbrev aheadR (Z : Pairing I) (m : Rec L) := ahead Z.S.p Z.S.u Z.S.H Z.g Z.g' Z.τ Z.ω'.τ' Z.ω'.ς Z.ω'.π m
abbrev goT (Z : Pairing I) (m : Rec L) := Z.S.q.move Z.τt (Z.S.q.open Z.ω'.ς) (playT Z m)
section
variable (p : Game.Setup L) (u H h h' τ τ' ς π) (m : Rec L) (way : Way (V L))
attribute [local irreducible] Game.steps move play own Setup.circuit attemptNo
  Game.origin List.range Setup.keyAt Setup.kept Setup.lagOut mine Ctx.newChunk Ctx.newVal Ctx.shapeOn Ctx.gate
theorem aheadR_refused {a} (e : (move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ).isNone = true) :
    ahead p u H h h' τ τ' ς π m a way = .ret m := if_pos e
theorem aheadR_join {pid s} (e : ¬ (move p τ (p.open ς) (play p u H h h' τ τ' π m way) (.loc pid (.join s)) m.σ).isNone = true) :
    ahead p u H h h' τ τ' ς π m (.loc pid (.join s)) way = (List.range (if s.hd.kind = .sign then 64 else 0)).foldlM
      (fun m r => joinStep (Game.origin s) (attemptNo s r) m) m := if_neg e
theorem aheadR_start {a pid s st} (ha : Starts a pid s st)
    (e : ¬ (move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ).isNone = true) :
    ahead p u H h h' τ τ' ς π m a way = ((m.σ.running pid).bind fun x => ((own p u h τ τ' π m.σ (p.circuit u H)).gate .none x s st 1).map
      fun pub => before p u H h τ τ' π m x s pub st).getD (.ret m) := by
  rcases ha with rfl | rfl <;> exact if_neg e
attribute [local irreducible] Setup.move Setup.play Setup.own Setup.before in
theorem aheadT_start {υ a pid s st} (ha : Starts a pid s st)
    (e : ¬ (p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ).isNone = true) :
    p.ahead u H τ τ' υ ς π m a = ((m.σ.running pid).bind fun x => ((p.own u τ τ' υ π (p.circuit u H)).gate .none x s st 1).map
      fun pub => p.before u H τ τ' υ π m x s pub st).getD (.ret m) := by
  rcases ha with rfl | rfl <;> exact if_neg e
theorem aheadR_other {a : Act ℕ (V L)} (h1 : ∀ pid s, a ≠ .loc pid (.join s)) (h2 : ∀ pid s st, ¬ Starts a pid s st) :
    ahead p u H h h' τ τ' ς π m a way = .ret m := by
  unfold ahead
  split
  · rfl
  · split
    · exact (h1 _ _ rfl).elim
    · exact (h2 _ _ _ (.inl rfl)).elim
    · exact (h2 _ _ _ (.inr rfl)).elim
    · rfl
theorem beforeR_coms (x s pub) : before p u H h τ τ' π m x s pub .coms =
    (p.kept s pub).foldlM (comStep s p.NC (Game.origin s) (fun z => p.lagOut s pub z.1) (handed p
      (own p u h τ τ' π m.σ (p.circuit u H)) s pub (mine (own p u h τ τ' π m.σ (p.circuit u H)) m.σ x s))) m := rfl
end
theorem handed_pub {O : Opn ℕ (V L)} {c d e : Ctx Fq (V L) ℕ} (R : O.Rel c d) (h : e = withCalls d e) (p q : Game.Setup L)
    {s pub} (h1 : q.sc = p.sc) (h2 : q.lagOut s (O.pub pub) = p.lagOut s pub) (y) :
    handed q e s (O.pub pub) y = handed p c s pub y := by
  have := Keep.inj_of R
  have e1 : e.shapeOn = d.shapeOn := by rw [h]; rfl
  have e2 : e.newChunk = c.newChunk := by rw [h, R.same]; rfl
  have e3 : e.newVal = c.newVal := by rw [h, R.same]; rfl
  funext z i
  simp only [handed, e1, e2, e3, h1, h2, Keep.shapeOn_pub R]
  rfl
variable (B : Z.Base) {k : ℕ} (hk : k ≤ Z.n)
include B hk
theorem before_pair {m : Rec L} (hm : m.σ = Z.σ' k) {x} (hx : x ∈ (Z.σ k).procs) (s pub st) : ∃ W, Off W ∧
    Z.S.q.before Z.S.u Z.S.H Z.τt Z.ω'.τ' Z.S.υN Z.ω'.π { m with σ := Z.O.state m.σ } (Z.O.proc (Z.sh.proc x)) s (Z.O.pub pub) st =
      W { m with σ := Z.O.state m.σ } ∧ before Z.S.p Z.S.u Z.S.H Z.g Z.τ Z.ω'.τ' Z.ω'.π m (Z.sh.proc x) s pub st = W m := by
  have := inj B
  cases st
  case w r => exact ⟨_, off_if (off_fin _ _ _ _) (fun m => m.fin (attemptNo s r) = [] ∧ m.sent < Z.S.p.N) fun _ _ => rfl,
    Tell.before_w .., Tell.before_w Z.S.p Z.S.u Z.τ Z.ω'.τ' 0 Z.ω'.π m (Z.sh.proc x) s pub r⟩
  case rho => exact ⟨_, off_if (off_key _) (fun m => Game.origin s ∉ m.keys ∧ m.keys.length < Z.S.p.NG) fun _ _ => rfl,
    Tell.before_rho ..,
    Tell.before_rho (H := Z.S.H) Z.S.p Z.S.u Z.τ Z.ω'.τ' 0 Z.ω'.π m (Z.sh.proc x) s pub⟩
  case coms =>
    refine ⟨_, off_fold (off_com s _ _ _ _) _, ?_, beforeR_coms ..⟩
    rw [Tell.before_coms, hm, (mine_eq B hk hx s).1, circ_q,
      handed_pub (rel_mid B (σ := Z.σ' k) (circ := circ₀ Z)) (mid_calls ..).2 Z.S.p Z.S.q rfl rfl]
    rfl
  all_goals exact ⟨_, off_ret, rfl, rfl⟩
theorem ahead_pair {m : Rec L} (hm : m.σ = Z.σ' k) {a a' way} (ha : Z.S.lift (Z.σ k) a = some a')
    (h : ((∃ pid s, a = .loc pid (.join s)) ∨ ∃ pid s st, Starts a pid s st) →
      goT Z m a (Z.O.state m.σ) = (Z.go m m.σ (a, way)).map Z.O.state) :
    ∃ W, Off W ∧ aheadT Z { m with σ := Z.O.state m.σ } a' = W { m with σ := Z.O.state m.σ } ∧ aheadR Z m a way = W m := by
  have := inj B
  by_cases hs : (∃ pid s, a = .loc pid (.join s)) ∨ ∃ pid s st, Starts a pid s st
  swap
  · have hs' := not_or.1 hs
    have e (pid b) (e : a' = .loc pid b) (hb : (∃ s, b = .join s) ∨ ∃ d, b = .arith d) : a = a' := by
      subst e
      unfold Scene.lift at ha
      split at ha
      · rw [Digests.named_send] at ha
        obtain ⟨_, -, ha⟩ := Option.bind_eq_some_iff.1 ha
        obtain ⟨_, -, ha⟩ := Option.map_eq_some_iff.1 ha
        cases ha
        simp at hb
      · simp only [show ∀ pid s i H, named Z.S.p Z.S.τ Z.S.ς (Z.σ k) (.loc pid (.deal (.good s i H))) = some _ from
          fun _ _ _ _ => rfl, Option.map_some, Opn.act, Mv.act, Keep.running_state] at ha
        cases e : (Z.σ k).running _ <;> rw [e] at ha <;> cases ha <;> simp [Opn.local, Mv.local] at hb
      · rename_i m; cases m <;> cases ha
      · cases ha
      · exact Option.some.inj ha
    refine ⟨_, off_ret, Tell.ahead_other _ _ _ _ _ _ _ _ (fun pid s g => hs'.1 ⟨pid, s, (e _ _ g (.inl ⟨_, rfl⟩)).trans g⟩)
      (fun pid s st g => hs'.2 ⟨pid, s, st, ?_⟩), aheadR_other _ _ _ _ _ _ _ _ _ _ _ (fun pid s g => hs'.1 ⟨pid, s, g⟩)
      fun pid s st g => hs'.2 ⟨pid, s, st, g⟩⟩
    rcases g with g | g <;> rw [e _ _ g (.inr ⟨_, rfl⟩)]
    exacts [.inl g, .inr g]
  have e := congrArg Option.isNone (h hs)
  rw [Option.isNone_map] at e
  obtain rfl : a = a' := by
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl | rfl⟩ <;> exact Option.some.inj ha
  by_cases hn : (Z.go m m.σ (a, way)).isNone = true
  · exact ⟨_, off_ret, Tell.ahead_refused _ _ _ _ _ _ _ _ (e.trans hn), aheadR_refused _ _ _ _ _ _ _ _ _ _ _ hn⟩
  have hn' := mt e.symm.trans hn
  rcases hs with ⟨pid, s, rfl⟩ | ⟨pid, s, st, hs⟩
  · exact ⟨_, off_fold (fun r => off_join _ _) _, Tell.ahead_join _ _ _ _ _ _ _ _ hn', aheadR_join _ _ _ _ _ _ _ _ _ _ _ hn⟩
  · have g (x) : (Z.tag (circ₀ Z)).gate .none (Z.O.proc x) s st 1 = ((Z.own (Z.σ' k) (circ₀ Z)).gate .none x s st 1).map Z.O.pub :=
      (congrFun (congrFun (congrFun (congrFun (congrFun (Luck.Mul.gate_set.trans Luck.gate_rp) _) _) _) _) _).symm.trans
        (Keep.gate_proc (rel_mid B (σ := Z.σ' k) (circ := circ₀ Z)) s st 1)
    rw [aheadT, aheadR, aheadT_start _ _ _ _ _ _ _ _ hs hn', aheadR_start _ _ _ _ _ _ _ _ _ _ _ hs hn, circ_q]
    simp only [Keep.running_state, hm, Mir.running_state]
    cases hx : (Z.σ k).running pid with
    | none => exact ⟨_, off_ret, rfl, rfl⟩
    | some x =>
      simp only [Option.map_some, Option.bind_some, g]
      cases (Z.own (Z.σ' k) (circ₀ Z)).gate .none (Z.sh.proc x) s st 1 with
      | none => exact ⟨_, off_ret, rfl, rfl⟩
      | some pub => exact hm ▸ before_pair B hk hm (List.mem_of_getElem? (Basic.running_some.1 hx).1) s pub st
end Gyre.Async.Hashed.Follow
