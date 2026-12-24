import Gyre.Async.Proof.Binding.Sum
import Gyre.Async.Proof.Signing.SignsCtlOffset
import Gyre.Async.Witness.Keygen.CtlRun
import Gyre.Async.Witness.Keys.CtlGame
/-! # Control: `Game.Simulates` fails if the adversary may call the offset

The handlers below answer a call of the offset hash with the table's entry. They answer every other call as the key
generation game and its simulator do. The adversary opens a key generation. It knows the offsets of the keys from
position 1 toward positions 2 and 3, so it predicts the last entry of the item of position 3. In the game the
prediction holds. In the simulator that entry carries a stream value of the second table. The control refutes the
claim for this simulator only. It allows no key and no commitment and stops at the first dealing. No control here
tests hidden contributions, encrypted shares, moved commitments, ω or t. -/
open Gyre.Async.Arith Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Game.Ctl
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical
open Gyre.Async.Base.Ctl
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
/-- This server acts as `Game.Setup.reply`, except that it answers a call of the offset hash with the table's entry for
that offset. It passes every other call to `p.reply`, with the counter stepped by `.none`. -/
def replyOpen : Server K48 := fun p H τ υ ς c x σ => match x with
  | .old (.hash (.offset s b i l)) => (τ (.offset s b i l), σ)
  | x => p.reply H τ υ ς (c.step .none) x σ
/-- This answerer acts as `Game.Setup.answer`, except that it answers a call of the offset hash with the table's entry for
that offset and leaves the state unchanged. It passes every other call to `p.answer` unchanged. -/
def answerOpen : Answerer K48 := fun p u H τ τ' υ ς π x m => match x with
  | .old (.hash (.offset s b i l)) => pure (τ (.offset s b i l), m)
  | x => p.answer u H τ τ' υ ς π x m

abbrev Pk := Coin.Prog (Call₂ U) (Call₂.Reply (L := K48))
def lastMask : ℕ := 0
abbrev pt (l : ℕ) (κ : U) : Place U := .stream keygen 1 1 l κ (.point (.mask lastMask))
abbrev pad (κ : U) : Place U := .stream keygen 1 1 3 κ (.point (.mask lastMask))
def probe (ks : List (List U)) (a : U) : Pk Forgery :=
  .ask (.old (.hash (.offset keygen 1 1 2))) fun d2 => .ask (.old (.hash (.offset keygen 1 1 3))) fun d3 =>
  .ask (.old (.hash (pt 4 (head ks 4)))) fun a4 => .ask (.old (.hash (pt 2 (head ks 2 + diag (d2 0))))) fun a2 =>
  .ask (.old (.hash (pad (head ks 3 + diag (d3 0))))) fun a3 => .ret (withBit (a = entry a4 a2 a3))
def foretold (τ : Place U → U) (ks : List (List U)) : U := entry (τ (pt 4 (head ks 4)))
  (τ (pt 2 (head ks 2 + diag (τ (.offset keygen 1 1 2) 0)))) (τ (pad (head ks 3 + diag (τ (.offset keygen 1 1 3) 0))))
def upTo {α : Type} (f : Option (Seen K48) → Pk α) : Pk α :=
  .ask (.old (.act (.start 0 0))) fun _ => .ask (.old (.act (.approve 0 (.committee r4)))) fun _ =>
  .ask (.old (.act (.approve 0 job))) fun _ => .ask (.old (.act (.read 0 0 (.opn keygen)))) fun _ =>
  .ask (.old (.act (.loc 0 (.join keygen)))) fun _ => .ask (.old (.act (.loc 0 (.deal (.deal keygen 1 [] [4]))))) f
def foe : Adv K48 := fun _ => upTo fun v => probe (keysIn (v.map (·.1))) ((itemIn (v.map (·.1))).getLastD 0)
theorem seen {c : Ctx Fq U ℕ} {ks} : keysIn (some (bare0.hide (dealt c ks))) = ks ∧
    itemIn (some (bare0.hide (dealt c ks))) = c.mkItem keygen 1 [] [4] ks [] 3 := by
  have hm := (keygen_four (A := U)).1.2.2
  simp [keysIn, itemIn, Setup.hide, Setup.blank₂, Setup.veilFact, Setup.veilPay, blank, dealt, heard,
    dealFacts, hm]
theorem probe_leaf {Q γ : Type} {R : Q → Type} {h : (x : Call₂ U) → γ → Coin.Prog Q R (x.Reply × γ)} {τ : Place U → U}
    (h0 : ∀ s b i l g, h (.old (.hash (.offset s b i l))) g = .ret (τ (.offset s b i l), g))
    (h1 : ∀ s b i l κ u g, h (.old (.hash (.stream s b i l κ u))) g = .ret (τ (.stream s b i l κ u), g)) {ks a g r}
    (l : Arith.Leaf ((probe ks a).serve h g) r) : r.1.msg = [] ↔ a = foretold τ ks := by
  simp only [probe, serve_ask, h0, h1, ret_bind, serve_ret] at l
  rw [leaf_pure.1 l]
  exact withBit_msg

def Early : Act ℕ U → Prop
  | .start .. | .approve .. | .read .. | .loc _ (.deal (.deal ..)) => True
  | .loc _ (.join s) => s.hd.kind ≠ .sign
  | _ => False
section Serve
variable {Q γ α : Type} {R : Q → Type} (h : (x : Call₂ U) → γ → Coin.Prog Q R (x.Reply × γ)) (st : γ → State ℕ U)
  (X : Ctx Fq U ℕ → Prop) (τ : Place U → U)
def Serves : Prop := ∀ a g r, Early a → Arith.Leaf (h (.old (.act a)) g) r → ∃ c c' F step ς, Engine c c' F step ∧
  (∀ x, X (c' x)) ∧ r.1.map (·.1) = (bare0.move τ ς step a (st g)).map bare0.hide ∧
    st r.2 = (bare0.move τ ς step a (st g)).getD (st g)
variable {h st X τ}
theorem move_of {ς} {step : Act ℕ U → State ℕ U → Option (State ℕ U)} {a a' σ σ'} (h1 : bare0.resolve τ ς σ a = some a')
    (h2 : step a' σ = some σ') (h3 : used σ' = []) : bare0.move τ ς step a σ = some σ' := by
  simp [Setup.move, h1, h2, Setup.Capped, h3]
theorem Serves.ask (hs : Serves h st X τ) {a : Act ℕ U} (ha : Early a) {f : Option (Seen K48) → Pk α} {g r σ}
    (l : Arith.Leaf ((Coin.Prog.ask (Call₂.old (Call.act a)) f : Pk α).serve h g) r) (hg : st g = σ) {Y : State ℕ U → Prop}
    (hY : ∀ c c' F step ς, Engine c c' F step → (∀ x, X (c' x)) → ∃ σ', bare0.move τ ς step a σ = some σ' ∧ Y σ') :
    ∃ v g', Arith.Leaf ((f v).serve h g') r ∧ Y (st g') ∧ v.map (·.1) = some (bare0.hide (st g')) := by
  obtain ⟨z, l1, l⟩ := leaf_bind.1 l
  obtain ⟨c, c', F, step, ς, e, hX, h1, h2⟩ := hs a g z ha l1
  obtain ⟨σ', hm, hy⟩ := hY c c' F step ς e hX
  rw [hg, hm] at h1 h2
  exact ⟨z.1, z.2, l, h2 ▸ hy, h2 ▸ h1⟩
theorem keys_keygen : (keys τ keygen 1 1).length = 4 ∧ ∀ g ∈ keys τ keygen 1 1, g.length = 2 := by
  obtain ⟨⟨hn, hf, -⟩, -⟩ := keygen_four (A := U)
  simp [keys, Sid.positions, hn, hf]
  rintro _ _ _ _ rfl; rfl
theorem upTo_leaf (hs : Serves h st X τ) {f : Option (Seen K48) → Pk α} {g r} (l : Arith.Leaf ((upTo f).serve h g) r)
    (hg : st g = .init) : ∃ v g' c, Arith.Leaf ((f v).serve h g') r ∧ X c ∧
      v.map (·.1) = some (bare0.hide (dealt c (keys τ keygen 1 1))) := by
  obtain ⟨_, g, l, hg, -⟩ := hs.ask (by simp [Early]) l hg (Y := (· = _)) fun _ _ _ _ _ e _ =>
    ⟨_, move_of rfl (on1 e) rfl, rfl⟩
  obtain ⟨_, g, l, hg, -⟩ := hs.ask (by simp [Early]) l hg (Y := (· = _)) fun _ _ _ _ _ e _ =>
    ⟨_, move_of (Wit.resolve_committee rfl r4 (by decide) (by decide) (by decide)) (on2 e) rfl, rfl⟩
  obtain ⟨_, g, l, hg, -⟩ := hs.ask (by simp [Early]) l hg (Y := (· = _)) fun _ _ _ _ _ e _ =>
    ⟨_, move_of rfl (on3 e) rfl, rfl⟩
  obtain ⟨_, g, l, hg, -⟩ := hs.ask (by simp [Early]) l hg (Y := (· = _)) fun _ _ _ _ _ e _ =>
    ⟨_, move_of rfl (on4 e) rfl, rfl⟩
  obtain ⟨_, g, l, hg, -⟩ := hs.ask (by simp [Early, keygen]) l hg (Y := (· = _)) fun _ _ _ _ _ e _ =>
    ⟨_, move_of rfl (on5 e) rfl, rfl⟩
  obtain ⟨v, g, l, ⟨c, hc, hg⟩, hv⟩ := hs.ask (by simp [Early]) l hg
    (Y := fun σ => ∃ c, X c ∧ σ = dealt c (keys τ keygen 1 1)) fun _ _ _ _ _ e hx =>
    ⟨_, move_of (by simp [Setup.resolve, Setup.resolve₂, State.running, heard, positionOf, Proc.joinedAt, Option.filter])
      (on6 e keys_keygen) (by simp [used, dealt, heard, m2, dealFacts]), _, hx _, rfl⟩
  exact ⟨v, g, c, l, hc, hg ▸ hv⟩
end Serve

section Play
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) {u H τ τ' υ π} {m : Rec L}
theorem play_plain {pid} {b : Async.Local ℕ (V L)} (hb : ∀ a, b ≠ .arith a) (σ) : p.play u H τ τ' υ π m (.loc pid b) σ =
    (σ.running pid).bind fun x => ((p.own u τ τ' υ π (p.circuit u H)).act
      (if b matches .join _ then .only .joinAnyShare else .none) ((p.own u τ τ' υ π (p.circuit u H)).auth σ) x b).map
        (σ.add pid x) := by
  cases b
  case arith => exact (hb _ rfl).elim
  all_goals rfl
theorem play_outer {a : Act ℕ (V L)} (ha : ∀ pid b, a ≠ .loc pid b) (σ) :
    p.play u H τ τ' υ π m a σ = (p.own u τ τ' υ π (p.circuit u H)).step .none a σ := by
  cases a
  case loc => exact (ha _ _ rfl).elim
  all_goals rfl
end Play
variable {u : Public} {τ τ' : Place U → U} {H : Bytes → Common.Out} {υ : MulCall U → U} {ς : SaltName U → ℕ}
  {π : PadName K48 → U} {m : Rec K48}
theorem serves_game {c : Ctx Fq U ℕ} (h1 : c.cor = fun q => decide (q = 3)) (h2 : c.I.N = 256) :
    Serves (fun x σ => (pure (replyOpen bare0 H τ υ ς c x σ) : Coin.P _)) id (· = c) τ := fun a g r _ l => by
  rw [leaf_pure.1 l]
  exact ⟨c, _, _, _, ς, engine_real h1 h2, fun _ => rfl, by simp only [replyOpen, Setup.reply, Option.map_map]; rfl, rfl⟩
def early (c : Ctx Fq U ℕ) : Act ℕ U → State ℕ U → Option (State ℕ U)
  | .loc pid b, σ => (σ.running pid).bind fun x =>
    (c.act (if b matches .join _ then .only .joinAnyShare else .none) (c.auth σ) x b).map (σ.add pid x)
  | a, σ => c.step .none a σ
theorem engine_early {c : Ctx Fq U ℕ} (h1 : c.cor = fun q => decide (q = 3)) (h2 : c.I.N = 256) :
    Engine c (fun _ => c) (.only .joinAnyShare) (early c) :=
  ⟨fun a _ h => by cases a <;> first | exact absurd rfl (h _ _) | rfl, fun _ b _ => by cases b <;> rfl, h1, h2, .inr rfl⟩
section Fields
variable (p : Setup K48) (circ : Circ Fq U ℕ) (strm)
theorem params_fields : (p.params u τ υ π circ strm).cor = p.cor ∧ (p.params u τ υ π circ strm).I = nodes ∧
    (p.params u τ υ π circ strm).nmask keygen [] = lastMask ∧
    (p.params u τ υ π circ strm).strm = fun s b i l κ v => p.draw (strm s b i l κ v) v := ⟨rfl, rfl, rfl, rfl⟩
theorem own_fields : (p.own u τ τ' υ π circ).cor = p.cor ∧ (p.own u τ τ' υ π circ).I = nodes ∧
    (p.own u τ τ' υ π circ).nmask keygen [] = lastMask ∧ ∀ l κ v, v ≠ .point (.mask 60) →
      (p.own u τ τ' υ π circ).strm keygen 1 1 l κ v =
        p.draw (if p.pair keygen 1 l then τ' (.stream keygen 1 1 l 0 v) else τ (.stream keygen 1 1 l κ v)) v :=
  ⟨rfl, rfl, rfl, fun _ _ _ h1 => if_neg fun h => h1 h.2⟩
theorem play_early {a : Act ℕ U} (ha : ∀ pid b, a ≠ .loc pid (.arith b)) (σ) :
    p.play u H τ τ' υ π m a σ = early (p.own u τ τ' υ π (p.circuit u H)) a σ := by
  by_cases h : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := h
    rw [play_plain p fun b' e => ha pid b' (congrArg _ e)]
    generalize p.own u τ τ' υ π (p.circuit u H) = c
    cases b <;> rfl
  · have h' : ∀ pid b, a ≠ .loc pid b := fun pid b e => h ⟨pid, b, e⟩
    rw [play_outer p h']
    generalize p.own u τ τ' υ π (p.circuit u H) = c
    cases a <;> first | exact absurd rfl (h' _ _) | rfl
theorem move_early {a : Act ℕ U} (ha : Early a) (σ) : p.move τ ς (p.play u H τ τ' υ π m) a σ =
    p.move τ ς (early (p.own u τ τ' υ π (p.circuit u H))) a σ := by
  have : ∀ a' ∈ p.resolve τ ς σ a, ∀ pid b, a' ≠ .loc pid (.arith b) := by
    rintro _ h pid b rfl
    rcases a with _ | _ | ⟨_, _ | _ | _⟩ | ⟨_, ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ <;>
      first | exact ha.elim | simp [Setup.resolve, Setup.resolve₂, resolve] at h
  unfold Setup.move
  rw [Option.bind_congr fun a' h => play_early p (this a' h) σ]
theorem ahead_early {a : Act ℕ U} (ha : Early a) : p.ahead u H τ τ' υ ς π m a = pure m := by
  unfold Setup.ahead
  split
  · rfl
  · split
    · rw [if_neg ha]; rfl
    · exact ha.elim
    · exact ha.elim
    · rfl
theorem answer_early {a : Act ℕ U} (ha : Early a) : p.answer u H τ τ' υ ς π (.old (.act a)) m =
    let σ' := p.move τ (p.open ς) (early (p.own u τ τ' υ π (p.circuit u H))) a m.σ
    pure (σ'.map fun σ' => (p.hide σ', []), { m with σ := σ'.getD m.σ }) := by
  rw [Setup.answer, ahead_early p ha, ← move_early p ha]; rfl
end Fields
theorem serves_own : Serves (answerOpen bare0 u H τ τ' υ ς π) (·.σ)
    (· = bare0.own u τ τ' υ π (bare0.circuit u H)) τ := fun a g r ha l => by
  have l' : Arith.Leaf (bare0.answer u H τ τ' υ ς π (.old (.act a)) g) r := l
  rw [answer_early bare0 ha] at l'
  rw [leaf_pure.1 l']
  exact ⟨_, _, _, _, _, engine_early (own_fields bare0 _).1 (by rw [(own_fields bare0 _).2.1]; rfl), fun _ => rfl,
    Option.map_map .., rfl⟩
theorem pair_keygen {l : ℕ} : bare0.pair keygen 1 l ↔ l = 1 ∨ l = 2 ∨ l = 3 := by
  have : ∀ j, (keygen : Sid ℕ U).party j = r4.party j := fun _ => rfl
  rcases l with _ | _ | _ | _ | _ | l <;> simp [Setup.pair, this, r4, Committee.party, bare0, Wit.kgSetup]
theorem item_game {ks} : ((bare0.game u H τ υ π).mkItem keygen 1 [] [4] ks [] 3).getLastD 0 = foretold τ ks := by
  unfold Setup.game
  rw [item_end (k := lastMask) (params_fields bare0 _ _).2.2.1, (params_fields bare0 _ _).2.1,
    (params_fields bare0 _ _).2.2.2]
  simp [pair_keygen, Setup.draw, foretold, entry, Nodes.interp, head]
theorem item_own {ks} : ((bare0.own u τ τ' υ π (bare0.circuit u H)).mkItem keygen 1 [] [4] ks [] 3).getLastD 0 =
    entry (τ (pt 4 (head ks 4))) (τ' (pt 2 0)) (τ' (pad 0)) := by
  have h60 : lastMask ≠ 60 := by decide
  obtain ⟨-, hI, hn, hs⟩ := own_fields (u := u) (τ := τ) (τ' := τ') (υ := υ) (π := π) bare0 (bare0.circuit u H)
  rw [item_end (k := lastMask) hn, hI]
  generalize bare0.own u τ τ' υ π (bare0.circuit u H) = c at hs
  simp [hs, h60, pair_keygen, Setup.draw, entry, Nodes.interp, head]

theorem needs_hidden_offset : ¬ SimulatesBy replyOpen answerOpen := by
  have hu : unbound ≤ 1 / 4 := (Bind.unbound_le).trans (by norm_num)
  refine refute replyOpen answerOpen foe (qc := 5) (a := 6) (by norm_num) (by norm_num)
    (fun _ => by simp [foe, upTo, probe, Coin.Prog.Calls]) hu (pad 0) (fun u H τ υ ς π r l => ?_) fun τ => ?_
  · obtain ⟨v, g, c, l', rfl, hv⟩ := upTo_leaf (serves_game (τ := τ) (c := bare0.game u H τ υ π)
      (params_fields bare0 _ _).1 (congrArg Nodes.N (params_fields bare0 _ _).2.1)) l rfl
    rw [probe_leaf (τ := τ) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) l', hv, seen.1, seen.2]
    exact item_game
  · let ks := keys τ keygen 1 1
    refine ⟨fun τ' => (entry (τ (pt 4 (head ks 4))) (τ' (pt 2 0)) 0 - foretold τ ks) 0,
      fun τ' v => by beta_reduce; rw [Function.update_of_ne (by simp)], fun u H τ' υ ς π r l e => ?_⟩
    obtain ⟨v, g, c, l', rfl, hv⟩ := upTo_leaf serves_own l rfl
    rw [probe_leaf (τ := τ) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) l', hv, seen.1, seen.2, item_own] at e
    rw [← e]
    simp [entry, diag, ks]
end Gyre.Async.Game.Ctl
