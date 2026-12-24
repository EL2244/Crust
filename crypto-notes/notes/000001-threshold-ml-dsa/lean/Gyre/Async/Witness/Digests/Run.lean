import Gyre.Async.Witness.Digests.Act
import Gyre.Async.Witness.Digests.Ok
/-! # A run of the game with digests: a dealing, its frame as the corrupt position sees it, and a statement passed on

This module runs the first dealing of a key generation in the game with digests, on any tables and with the setup
`encryptSetup`. The process of party 0 joins at position 1 and deals. The corrupt party 3 greets it, and the dealer sends
its frame to position 4. The view shows that frame with each hidden leaf of its header as a digest. The corrupt party
then gives the dealer a statement that names the header by those digests. The dealer reads that statement as a
statement on the header itself. -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests.Wit
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Gyre.Async.JoinRun Gyre.Async.Base.Ctl Classical
abbrev W := V K48
variable {t : Stmts ℕ W → ℕ} {u : Public} {H : Bytes → Common.Out} {τ : Place W → W} {υ : MulCall W → W}
  {ς : SaltName W → ℕ} {π : PadName K48 → W}
def encryptedMove (p : Game.Setup K48) (τ : Place W → W) (ς : SaltName W → ℕ) (step : Act ℕ W → State ℕ W → Option (State ℕ W))
    (a : Act ℕ W) (σ : State ℕ W) : Option (State ℕ W) :=
  (named p (p.hide σ).procs a).bind (p.move (plain τ) ς step · σ)
theorem engine48 {c : Ctx Fq W ℕ} (h1 : c.cor = fun q => decide (q = 3)) (h2 : c.I.N = 256) :
    Engine c (fun _ => c) .none (c.step .none) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => by simp only [ite_self]; rfl, h1, h2, .inl rfl⟩
variable (t u H τ υ π) in
abbrev gc : Ctx Fq W ℕ := (encryptSetup t).game u H (plain τ) υ π
theorem gc_cor : (gc t u H τ υ π).cor = fun q => decide (q = 3) := rfl
theorem gc_nodes : (gc t u H τ υ π).I = nodes := rfl
theorem engine_gc : Engine (gc t u H τ υ π) (fun _ => gc t u H τ υ π) .none ((gc t u H τ υ π).step .none) :=
  engine48 gc_cor (by rw [gc_nodes]; rfl)
theorem move_of {p : Game.Setup K48} {step : Act ℕ W → State ℕ W → Option (State ℕ W)} {a a' σ σ'}
    (h1 : p.resolve (plain τ) ς σ a = some a') (h2 : step a' σ = some σ') (h3 : used σ' = []) :
    p.move (plain τ) ς step a σ = some σ' := by
  simp [Setup.move, h1, h2, Setup.Capped, h3]
theorem encrypted_of {p : Game.Setup K48} {step : Act ℕ W → State ℕ W → Option (State ℕ W)} {a a' σ r}
    (h1 : named p (p.hide σ).procs a = some a') (h2 : p.move (plain τ) ς step a' σ = r) : encryptedMove p τ ς step a σ = r := by
  rw [encryptedMove, h1, Option.bind_some, h2]
theorem keys48 : (keys (plain τ) keygen 1 1).length = 4 ∧ ∀ g ∈ keys (plain τ) keygen 1 1, g.length = 2 := by
  obtain ⟨⟨hn, hf, -⟩, -⟩ := keygen_four (A := W)
  simp [keys, Sid.positions, hn, hf]
  rintro _ _ _ _ rfl; rfl
theorem degree_r4 : degree r4 = 12 := by decide
theorem eps_four : Luck.epsNum 4 1 3 = 1344 := by decide
variable (c : Ctx Fq W ℕ) (ks : List (List W))
def hd : Header ℕ W := c.mkHeader keygen 1 [] [4] ks []
def fromFour (y : Pay ℕ W) : Msg ℕ W := .frame ⟨keygen, 4, 3, 1, 0, y⟩
def toFour : Pay ℕ W := .deal (hd c ks) (Ctx.keyOf ks 4) (c.mkItem keygen 1 [] [4] ks [] 4)
def m6 : List (Fact ℕ W) := dealFacts c keygen 1 [4] ks [] ++ .joined keygen 1 [] :: m2
def s7 : State ℕ W := ⟨[heard (.got keygen 4 .hello :: m6 c ks)], hails, []⟩
def net8 : List (Ev ℕ (ℕ × Msg ℕ W)) := hails ++ [⟨0, 0, (3, .frame ⟨keygen, 1, 0, 4, 3, toFour c ks⟩)⟩]
def m8 : List (Fact ℕ W) := .sent keygen 4 (toFour c ks) :: .got keygen 4 .hello :: m6 c ks
def s8 : State ℕ W := ⟨[heard (m8 c ks)], net8 c ks, []⟩
def goodBy (G : Header ℕ W) : Stmt ℕ W := ⟨keygen, 1, 4, 3, 1, [some ⟨G, true, false⟩]⟩
def s9 : State ℕ W := ⟨[heard (.got keygen 4 (.stmt (goodBy (hd c ks))) :: m8 c ks)], net8 c ks, []⟩
variable {c ks}
theorem live_heard {m : List (Fact ℕ W)} (h : (heard m).joinedAt keygen = some (1, [])) : c.live (heard m) keygen = some (1, []) := by
  rw [Ctx.live, if_pos (current_heard _), h]
theorem keygen_life : (keygen : Sid ℕ W).life 1 = some 0 ∧ (keygen : Sid ℕ W).life 4 = some 3 ∧ (keygen : Sid ℕ W).party 4 = some 3 :=
  ⟨rfl, rfl, rfl⟩
theorem mem4 : (keygen : Sid ℕ W).members = [1, 2, 3, 4] := (keygen_four (A := W)).1.2.2
theorem on7 (hc : c.cor = fun q => decide (q = 3)) :
    c.step .none (.inject 0 3 (fromFour .hello)) (dealt c ks) = some (s7 c ks) := by
  have r : (dealt c ks).running 0 = some (heard (m6 c ks)) := rfl
  simp only [Ctx.step, r, Option.bind_some]
  simp [hc, Ctx.take, fromFour, Ctx.takeFrame, keygen_life, Pay.name, Pay.dealerHd, State.add, dealt, s7, m6]
  rfl
theorem on8 : c.step .none (.loc 0 (.send keygen 4 (toFour c ks))) (s7 c ks) = some (s8 c ks) := by
  have h : c.live (heard (.got keygen 4 .hello :: m6 c ks)) keygen = some (1, []) :=
    live_heard (by simp [Proc.joinedAt, heard, m6, dealFacts, mem4])
  show Option.map _ (c.actSend .none (heard (.got keygen 4 .hello :: m6 c ks)) keygen 4 _) = _
  rw [Ctx.actSend, h]
  simp [Proc.has, Proc.frames, heard, m6, m2, dealFacts, mem4, toFour, hd, framed, keygen_life, State.add, s7, s8, m8, net8]

theorem pair_keygen {i l : ℕ} : (encryptSetup t).pair (keygen : Sid ℕ W) i l ↔ (i = 1 ∨ i = 2 ∨ i = 3) ∧ (l = 1 ∨ l = 2 ∨ l = 3) := by
  have h (j : ℕ) : (((keygen : Sid ℕ W).party j).any (!(encryptSetup t).cor ·) = true) ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
    have : (keygen : Sid ℕ W).party j = r4.party j := rfl
    rcases j with _ | _ | _ | _ | _ | j <;> simp [this, r4, Committee.party, encryptSetup]
  simp only [Setup.pair, List.forall_mem_cons, h]
  simp
def upTo : List (Act ℕ W) := [.start 0 0, .approve 0 (.committee r4), .approve 0 job, .read 0 0 (.opn keygen),
  .loc 0 (.join keygen), .loc 0 (.deal (.deal keygen 1 [] [4])), .inject 0 3 (fromFour .hello),
  .loc 0 (.send keygen 4 (.deal ⟨[], [], [], [], []⟩ [] []))]
variable (t u H τ υ ς π) in
abbrev mvS : Act ℕ W → State ℕ W → Option (State ℕ W) := encryptedMove (encryptSetup t) τ ς ((gc t u H τ υ π).step .none)
theorem used_dealt : used (dealt c ks) = [] ∧ used (s7 c ks) = [] ∧ used (s8 c ks) = [] ∧ used (s9 c ks) = [] := by
  simp [used, dealt, s7, s8, s9, m8, m6, heard, m2, dealFacts, mem4]
theorem upTo_runs : upTo.foldlM (fun σ a => mvS t u H τ υ ς π a σ) .init =
    some (s8 (gc t u H τ υ π) (keys (plain τ) keygen 1 1)) := by
  have e := engine_gc (t := t) (u := u) (H := H) (τ := τ) (υ := υ) (π := π)
  have hc := gc_cor (t := t) (u := u) (H := H) (τ := τ) (υ := υ) (π := π)
  unfold mvS
  generalize gc t u H τ υ π = c at e hc
  have h1 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.start 0 0) _ = _ := move_of rfl (on1 e) rfl
  have h2 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.approve 0 (.committee r4)) _ = _ :=
    encrypted_of rfl (move_of (by
      rw [Setup.resolve, if_pos]
      rw [degree_r4]; exact (congrArg (· * q ^ 4) eps_four).le) (on2 e) rfl)
  have h3 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.approve 0 job) _ = _ := move_of rfl (on3 e) rfl
  have h4 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.read 0 0 (.opn keygen)) _ = _ := move_of rfl (on4 e) rfl
  have h5 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.loc 0 (.join keygen)) _ = _ := move_of rfl (on5 e) rfl
  have h6 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.loc 0 (.deal (.deal keygen 1 [] [4]))) _ = _ :=
    move_of (by simp [Setup.resolve, Setup.resolve₂, State.running, heard, positionOf, Proc.joinedAt, Option.filter])
      (on6 e (keys48 (τ := τ))) used_dealt.1
  have h7 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.inject 0 3 (fromFour .hello)) _ = _ :=
    move_of rfl (on7 (ks := keys (plain τ) keygen 1 1) hc) used_dealt.2.1
  have h8 : encryptedMove (encryptSetup t) τ ς (c.step .none) (.loc 0 (.send keygen 4 (.deal ⟨[], [], [], [], []⟩ [] [])))
      (s7 c (keys (plain τ) keygen 1 1)) = some (s8 c (keys (plain τ) keygen 1 1)) := by
    generalize keys (plain τ) keygen 1 1 = ks
    have : named (encryptSetup t) ((encryptSetup t).hide (s7 c ks)).procs (.loc 0 (.send keygen 4 (.deal ⟨[], [], [], [], []⟩ [] []))) =
        some (.loc 0 (.send keygen 4 (toFour c ks))) := by
      simp [named, Setup.hide, Setup.blank₂, Setup.veilFact, Setup.veilPay, blank, s7, heard, m6,
        dealFacts, mem4, Pay.name, Header.b, toFour, hd, Ctx.mkHeader]
    rw [encryptedMove, this]
    exact move_of (by simp [Setup.resolve, Setup.resolve₂, State.running, s7, heard, m6, dealFacts, mem4,
      Setup.veilPay, toFour, hd, Option.filter]) on8 used_dealt.2.2.1
  simp -implicitDefEqProofs only [upTo, List.foldlM_cons, List.foldlM_nil, h1, h2, h3, h4, h5, h6, h7, h8, Option.bind_eq_bind, Option.bind_some]
  rfl
theorem root_two : Ctx.rootOf (hd c ks) 2 = c.mkRoot keygen 1 [] [4] 2 (Ctx.keyOf ks 2) (c.mkItem keygen 1 [] [4] ks [] 2) := by
  exact Dealing.rootOf_mkHeader (by simp [mem4]) (by decide)
theorem cover_no_key (p : Game.Setup K48) (v : State ℕ W) {y} (hy : y ∈ (cover p v).1.net) (h : p.cor y.x.1 = false) {fr}
    (e : y.x.2 = .frame fr) : (∀ G k it, fr.pay = .deal G k it → k = []) ∧
      ∀ i b k lf, fr.pay = .help i b k lf → k = 0 ∧ lf.part = 0 := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
  rcases hz : z.x.2 with f | _ | _ <;> simp only [hz] at e h <;> simp only [h, onMsg, Bool.false_eq_true, if_false] at e
  · cases e
    cases f.pay <;> simp [shut, onPay]
    all_goals grind
  all_goals cases e
end Gyre.Async.Digests.Wit
