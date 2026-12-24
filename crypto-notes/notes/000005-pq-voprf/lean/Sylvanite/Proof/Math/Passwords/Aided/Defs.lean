import Sylvanite.Proof.Math.Passwords.Crowd.Cast
import Sylvanite.Proof.Math.Passwords.InstCore
import Sylvanite.Spec.Passwords.CrowdOffline
/-!
The other victims in the ideal world. Their sessions are moved into the simulator, so that the layer that plays them
hashes nothing itself and a Finalize counts as one query.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

variable {Leak G G' K St SK O α β : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

/-! ### The model with aid -/

/-- Work that the simulator does for the layer at the next load. -/
inductive Job
  | hash (s : Bytes)
  | load (pk kref : Bytes)
  | start (k : ℕ) (t x : Bytes)

abbrev Job.Done := Block ⊕ Option ℕ ⊕ Option (Bytes × ℕ)

/-- The whole leakage, the number of the game's calls of the OPRF that leak, the last validation, the last job. -/
structure Peek (Leak : Type) where
  log : List Leak
  count : ℕ
  last : Option ℕ
  done : Job.Done

inductive Aid
  | arm (j : Job)
  | peek
  | fin (j : ℕ) (resp : Bytes)
  | idle (n : ℕ)

abbrev Aid.Ans (Leak : Type) : Aid → Type
  | .peek => Peek Leak
  | .fin .. => Option Bytes
  | _ => Unit

/-- Only the operations and their costs matter; programs of this model are run by a simulator. -/
@[reducible] noncomputable def aided (M : Model Bytes H) (Leak : Type) : Model Bytes H where
  E := M.E ⊕ Aid
  RE := SumR M.RE (Aid.Ans Leak)
  σ := M.σ
  init := M.init
  step
    | .inl (.inl e), s => M.step (.inl e) s
    | .inr q, s => M.step (.inr q) s
    | .inl (.inr .peek), s => .pure (⟨[], 0, none, .inr (.inl none)⟩, s)
    | .inl (.inr (.fin ..)), s => .pure (none, s)
    | .inl (.inr (.arm _)), s => .pure ((), s)
    | .inl (.inr (.idle _)), s => .pure ((), s)
  cost := Sum.elim M.cost fun | .fin .. => 1 | .idle n => n | _ => 0

/-- A session with a flag: the layer started it. -/
abbrev Tagged := ℕ × Bool

/-! ### The layer that pays -/

abbrev Paid (G : Type) (RG : G → Type) (K St SK : Type) :=
  Comp (Act G K St SK ⊕ ℕ) (SumR (Act.Ans RG) fun _ => Unit)

def Act.fins : Act G K St SK → ℕ | .own (.oprf (.finalize ..)) => 1 | _ => 0

/-- A `soft` call pays what is left of its fee at the end, any other call all of it at the start. -/
def Cast.paid (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (q : G') (w : C.ω K St SK) :
    Paid G RG K St SK (RG' q × C.ω K St SK) :=
  let ask := Comp.ask (R := SumR (Act.Ans RG (K := K) (St := St) (SK := SK)) fun _ : ℕ => Unit)
  if soft q then do
    let o ← (C.step q w).sim (fun a n => (·, n + a.fins) <$> ask (.inl a)) 0
    ask (.inr (fee q - o.2))
    pure o.1
  else do
    ask (.inr (fee q))
    (C.step q w).subst fun a => ask (.inl a)

variable (hard : Stretch → Bytes → Bytes → Bytes)

/-- One act in the model with aid. `junk` is a call of the game that loads a key. -/
noncomputable def Act.aid (junk : G) : ∀ a : Act G ℕ Tagged ℕ ⊕ ℕ,
    Adv (aided M Leak) Leak G RG (SumR (Act.Ans RG) (fun _ => Unit) a) :=
  let ask := Comp.ask (R := Adv.R (aided M Leak) Leak RG)
  let op (a : Aid) : Adv (aided M Leak) Leak G RG (a.Ans Leak) := ask (.inl (.inl (.inr a)))
  let job (j : Job) : Adv (aided M Leak) Leak G RG Job.Done := do
    op (.arm j); discard (ask (.inr (.inl junk))); (·.done) <$> op .peek
  fun
  | .inr n => op (.idle n)
  | .inl (.game q) => do
    let p ← op .peek
    let r ← ask (.inr (.inl q))
    (fun p' => (r, p'.count - p.count)) <$> op .peek
  | .inl (.again ..) => (·.last) <$> op .peek
  | .inl (.own (.block s)) => (Sum.elim id fun _ _ => 0) <$> job (.hash s)
  | .inl (.own (.rand n)) => Comp.coin (bytes n)
  | .inl (.own (.hard c s y)) => pure (hard c s y)
  | .inl (.own (.oprf .gen)) => pure none
  | .inl (.own (.oprf (.corrupt _))) => pure []
  | .inl (.own (.oprf (.evaluate ..))) => pure none
  | .inl (.own (.oprf (.validate pk r))) => (Sum.elim (fun _ => none) (Sum.elim id fun _ => none)) <$> job (.load pk r)
  | .inl (.own (.oprf (.blind k t x))) =>
    (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Option.map fun o => (o.1, o.2, true)))) <$> job (.start k t x)
  | .inl (.own (.oprf (.finalize st r))) => op (.fin st.1 r)

/-- The adversary with the layer built in. -/
noncomputable def Cast.helped (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (junk : G)
    (A : Adv M Leak G' RG' α) : Adv (aided M Leak) Leak G RG α :=
  let ask := Comp.ask (R := Adv.R (aided M Leak) Leak RG)
  (Prod.fst <$> A.sim (R' := Adv.R (aided M Leak) Leak RG) (fun
    | .inl (.inl e), w => (·, w) <$> ask (.inl (.inl (.inl e)))
    | .inl (.inr q), w => (·, w) <$> ask (.inl (.inr q))
    | .inr (.inl q), w => (C.paid soft fee q w).subst (Act.aid hard junk)
    | .inr (.inr _), w => (fun p : Peek Leak => (p.log, w)) <$> ask (.inl (.inl (.inr .peek)))) C.init).prune

/-! ### The world between: one functionality for the game and the layer -/
section
variable (S : Scheme Bytes H Leak) {W : World Bytes H O} (X : Simulator M W Leak) (ver : Bool)

/-- The ideal world's state and the sessions that the layer started. -/
abbrev Mid := HS X × List ℕ

def Mid.last (s : Mid X) : Option ℕ :=
  if s.1.2.2.held.getLast?.join.isSome then some (s.1.2.2.held.length - 1) else none

/-- A call of the game (`own = false`) or of the layer. -/
noncomputable def midCall (own : Bool) : ∀ c : Call ℕ Tagged ℕ, Mid X → W.M.Prog (c.Ans × Mid X) :=
  let run (c : Call ℕ ℕ ℕ) (s : Mid X) : W.M.Prog (c.Ans × Mid X) :=
    (fun o => (o.1, o.2, s.2)) <$> hcall hard S X ver c s.1
  fun
  | .block b, s => run (.block b) s
  | .rand n, s => run (.rand n) s
  | .hard c a y, s => run (.hard c a y) s
  | .oprf .gen, s => if own then pure (none, s) else run (.oprf .gen) s
  | .oprf (.corrupt i), s => if own then pure ([], s) else run (.oprf (.corrupt i)) s
  | .oprf (.evaluate i t r), s => if own then pure (none, s) else run (.oprf (.evaluate i t r)) s
  | .oprf (.validate pk r), s => run (.oprf (.validate pk r)) s
  | .oprf (.blind k t x), s => (fun o : Option (Bytes × ℕ) × Mid X => (o.1.map fun y => (y.1, y.2, own), o.2.1,
      if own then s.1.2.2.sessions.length :: s.2 else s.2)) <$> run (.oprf (.blind k t x)) s
  | .oprf (.finalize st r), s => if own ∧ st.1 ∉ s.2 then pure (none, s) else run (.oprf (.finalize st.1 r)) s

noncomputable def midAct (g : Game G RG β) : ∀ a : Act G ℕ Tagged ℕ ⊕ ℕ, g.σ ℕ Tagged ℕ × Mid X →
    W.M.Prog (SumR (Act.Ans RG) (fun _ => Unit) a × g.σ ℕ Tagged ℕ × Mid X)
  | .inr n, s => pure ((), g.tick n s.1, s.2)
  | .inl (.game q), s => (fun o => ((o.1.1.1, o.1.2), o.1.1.2, o.2)) <$>
      ((g.step q s.1).sim tally 0).sim (midCall hard S X ver false) s.2
  | .inl (.again ..), s => pure (s.2.last, s)
  | .inl (.own c), s => (fun o => (o.1, if (Act.own (G := G) c).fins = 0 then s.1 else g.tick 1 s.1, o.2)) <$>
      midCall hard S X ver true c s.2

noncomputable def Cast.mid (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (g : Game G RG β) (f : α → β)
    (A : Adv M Leak G' RG' α) : PMF Bool :=
  W.M.run do
    let s ← g.init.sim (midCall hard S X ver false) (([], X.init, {}), [])
    (fun o => g.judge (f o.1) o.2.2.1) <$> A.sim (R' := SumR W.M.RE _) (fun
      | .inl q, s => (fun o => (o.1, s.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.2.1, (s.2.2.1.1, o.2), s.2.2.2)) <$>
          Uc.sim X (.inl q) s.2.2.1.2
      | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (C.paid soft fee q s.1).sim (midAct hard S X ver g) s.2
      | .inr (.inr _), s => pure (s.2.2.1.1, s))
      ((C.init, s) : C.ω ℕ Tagged ℕ × g.σ ℕ Tagged ℕ × Mid X)

def Job.call : Job → Call ℕ Tagged ℕ
  | .hash s => .block s
  | .load pk r => .oprf (.validate pk r)
  | .start k t x => .oprf (.blind k t x)
def Job.done : ∀ j : Job, j.call.Ans → Job.Done
  | .hash _, b => .inl b
  | .load .., r => .inr (.inl r)
  | .start .., r => .inr (.inr (r.map fun o => (o.1, o.2.1)))

/-- A simulator that keeps a copy of the functionality with the layer's sessions. `Sh T s s'`: no job is waiting, and
`T` gives the game's handles in `s` by their numbers in `s'`. -/
structure Shadow where
  Y : Simulator (aided M Leak) W Leak
  view : Y.σ → Peek Leak
  armed : Job → Y.σ → Y.σ
  arm : ∀ j t, Y.step (.inl (.inl (.inr (.arm j)))) t = pure ((), armed j t)
  peek : ∀ t, Y.step (.inl (.inl (.inr .peek))) t = pure (view t, t)
  idle : ∀ n t, Y.step (.inl (.inl (.inr (.idle n)))) t = pure ((), t)
  Sh : Tab ℕ Tagged ℕ → Mid X → HS Y → Prop
  init : Sh {} (([], X.init, {}), []) ([], Y.init, {})
  log : ∀ {T s s'}, Sh T s s' → (view s'.2.1).log = s.1.1 ∧ (view s'.2.1).last = s.last
  game : ∀ {α β} {Φ : α → β → _ → Prop} {T p p' s s'} (n : ℕ), Lin Φ T p p' → Sh T s s' →
    Bis (fun o o' => ∃ T', Φ o.1.1 o'.1 T' ∧ Sh T' o.2 o'.2 ∧ (view o'.2.2.1).count + n = (view s'.2.1).count + o.1.2)
      ((p.sim tally n).sim (midCall hard S X ver false) s) (p'.sim (hcall hard S Y ver) s')
  op : ∀ {T s s'} (e : M.E), Sh T s s' → Bis (fun o o' => o.1 = o'.1 ∧ Sh T ((s.1.1, o.2), s.2) (s'.1, o'.2))
    (Uc.sim X (.inl (.inl e)) s.1.2) (Uc.sim Y (.inl (.inl (.inl e))) s'.2)
  hash : ∀ {T s s'} (q : Bytes), Sh T s s' → Bis (fun o o' => o.1 = o'.1 ∧ Sh T ((s.1.1, o.2), s.2) (s'.1, o'.2))
    (Uc.sim X (.inl (.inr q)) s.1.2) (Uc.sim Y (.inl (.inr q)) s'.2)
  job : ∀ {T s s'} (j : Job) pk r, Sh T s s' →
    Bis (fun o o' => o'.1 = none ∧ (view o'.2.2.1).done = j.done o.1 ∧ Sh (T.addK none) o.2 o'.2)
      (midCall hard S X ver true j.call s) (hcall hard S Y ver (.oprf (.validate pk r)) (s'.1, armed j s'.2.1, s'.2.2))
  fin : ∀ {T s s'} (st : Tagged) r, Sh T s s' → Bis (fun o o' => o.1 = o'.1 ∧ Sh T o.2 (s'.1, o'.2))
    (midCall hard S X ver true (.oprf (.finalize st r)) s) (Uc.sim Y (.inl (.inl (.inr (.fin st.1 r)))) s'.2)
  steps : ∀ {a c}, 1 ≤ c → Steps X a c → (∀ j r t, (X.step (.inr (.finish j r)) t).Cost
    (Sum.elim (Sum.elim W.M.cost fun _ => 1) fun _ => 1) (a - 1)) → 1 ≤ a → Steps Y a c
  values : Values X → Values Y
end

/-! ### What a protocol supplies -/

/-- `E d s t`: `t` lacks `d` of the queries that `s` has counted. Calls in `mild` run alike all the same. -/
structure Game.Lag (g : Game G RG β) (mild : G → Prop) (r : Bool → Bool → Prop) where
  E : ℕ → g.σ ℕ Tagged ℕ → g.σ ℕ Tagged ℕ → Prop
  init : Sp {} (fun s => E 0 s s) g.init 0
  charge : ∀ {d s t} n, E d s t → E (d + n) (g.tick n s) t
  pay : ∀ {d s t} n, E (d + n) s t → E d s (g.tick n t)
  step : ∀ {d s t} q, d = 0 ∨ mild q → E d s t → Bis (fun o o' => o.1 = o'.1 ∧ E d o.2 o'.2) (g.step q s) (g.step q t)
  judge : ∀ {s t} a, E 0 s t → r (g.judge a s) (g.judge a t)

open Classical in
/-- Calls that the layer may not make. -/
noncomputable def Act.alien (ok : G → Prop) : Act G ℕ Tagged ℕ → ℕ
  | .game q => if ok q then 0 else 1
  | .own (.oprf .gen) | .own (.oprf (.corrupt _)) | .own (.oprf (.evaluate ..)) => 1
  | .own (.oprf (.finalize st _)) => if st.2 then 0 else 1
  | _ => 0

def Act.tagged : ∀ a : Act G ℕ Tagged ℕ, a.Ans RG → Prop
  | .own (.oprf (.blind ..)), r => ∀ o ∈ r, o.2.2 = true
  | a, r => a.fit r

/-- The layer runs clients only, finishes its own sessions only, and no more of them than the fee. -/
structure Cast.Fair (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (mild : G → Prop) where
  I : C.ω ℕ Tagged ℕ → Prop
  init : I C.init
  owns : ∀ q w, I w → SP (Act.alien fun x => soft q → mild x) Act.tagged (fun o => I o.2) (C.step q w) 0
  fins : ∀ q w, I w → SP Act.fins Act.tagged (fun _ => True) (C.step q w) (if soft q then fee q else 0)

/-- The program hashes and loads one key; if that is refused, it ends in the state `s`. The flag: it has loaded. -/
inductive Idle {ρ σ : Type} (s : σ) : Bool → Hon K St SK (ρ × σ) → Prop
  | done (a) : Idle s true (.pure (a, s))
  | block (b x) {k} : (∀ r, Idle s b (k r)) → Idle s b (.query (.block x) k)
  | load (pk r) {k} : Idle s true (k none) → Idle s false (.query (.oprf (.validate pk r)) k)

structure Game.Junk (g : Game G RG β) (junk : G) where
  J : g.σ ℕ Tagged ℕ → Prop
  init : Sp {} J g.init 0
  step : ∀ q s, J s → Sp {} (fun o => J o.2) (g.step q s) 0
  tick : ∀ n s, J s → J (g.tick n s)
  zero : ∀ s, J s → g.tick 0 s = s
  idle : ∀ s, J s → Idle s false (g.step junk s)

/-! ### Goals -/

def AidGoal : Prop := ∀ {Leak O G G' α β RG RG'} {M : Model Bytes H} {W : World Bytes H O} hard (S : Scheme Bytes H Leak)
  (X : Simulator M W Leak) ver (Z : Shadow hard S X ver) (C : Cast G RG G' RG') soft fee (g : Game G RG β) (f : α → β)
  junk {ok}, W.M.Pointwise ok → g.Linear → Nonempty (g.Junk junk) → ∀ A,
    C.mid hard S X ver soft fee g f A = hybrid hard S Z.Y ver g (f <$> C.helped hard soft fee junk A)

end Sylvanite.Pw
