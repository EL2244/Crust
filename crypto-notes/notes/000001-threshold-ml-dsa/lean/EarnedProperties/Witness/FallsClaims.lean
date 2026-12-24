import EarnedProperties.Statement.Falls
import EarnedProperties.Statement.FallsAny
import RimeEarned.Witness.Claims
/-! # Witnesses and controls for falls

The wins can occur, a fall shows what section 3 of proofs/rime-earned-properties.md says, and honest parties finish. Sessions are played in toys that do not
meet the premises of the theorems, with one attempt in a
list. No claim says that the factor of the guess is needed, or how often a run signs. -/
noncomputable section
namespace EarnedProperties.Wit
open Classical Finset Function Common RimeCapped Row RimeEarned
open RimeEarned.Wit (price)

/-- The signature with z = 0 and no hint, under the key t = 0. -/
def blankBy {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (msg : Bytes) : Prog Q R Forgery := do
  pure (msg, ⟨(← challengeOf hash (← digest hash (.of a 0) msg) 0).1, 0, fun _ => false⟩)

/-! ## One signer set -/
namespace One
open Fixed
variable {ρ : Row} {α : Type} (pr : Price) (D : Draws ρ)
abbrev Lead := Prog (Fixed.Move ρ) (Fixed.Move.Reply D)
/-- A request of the base to the party l, from the caller with the empty name. -/
def send (l : Fin ρ.T) (m : RimeCapped.Move ρ) : Lead D (m.Reply D) := call (Fixed.Move.ask l (.base [] m))
/-- The chance that the caller's result and the last state meet E. -/
def sees (B : Rho × Mat → Lead D α) (E : α × Fixed.State ρ → Prop) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) <| show Fixed.Code D Prop from do
    let a ← sample (unif (Rho × Mat))
    (every (← each ρ.T fun _ => sample (D.search 64))).elim (pure False) fun y => E <$> (B a).serve (Fixed.answer pr D a fun l => (y l).1) (Fixed.start ∅)
/-- The parties of W fall and show their pieces, and x stands for each other piece. The caller deals minus all images and signs under the key 0. -/
def forge (o : Fin ρ.T) (W : Finset (Fin ρ.T)) (x : Pair) (a : Rho × Mat) (msg : Bytes) : Lead D Forgery := do
  let y ← each ρ.T fun l => if l ∈ W then (·.1) <$> call (Fixed.Move.corrupt l) else pure x
  discard (call (Fixed.Move.deal (-∑ l, image a.2 (whole (y l))))); blankBy (fun z => send D o (.hash z)) a msg
/-- The party o falls first, and its piece picks the party that stays. -/
def chooser (o : Fin ρ.T) (pick : Pair → Fin ρ.T) (x : Pair) (msg : Bytes) : Fixed.Attacker D := fun (a, _) => do
  forge D o {pick (← call (Fixed.Move.corrupt o)).1}ᶜ x a msg
/-- F under the key of l is asked for before a Commit of l. Then l falls, and F is asked at each token whose call is on the list of l. -/
def peek (l : Fin ρ.T) (gid label : Dig) : Lead D (Option Dig × Seat ρ × List (Option Dig)) := do
  discard (call (Fixed.Move.deal 0)); call (Fixed.Move.name gid)
  let before ← call (Fixed.Move.own l label)
  discard (send D l .commit)
  let v := (← call (Fixed.Move.corrupt l)).2
  pure (before, v, ← v.calls.mapM fun
    | .inr (.inl (.token g i fresh)) => do call (Fixed.Move.own l (← send D l (.ask (.token g i fresh))))
    | _ => pure none)
/-- The coordinator takes one session of all parties through Reveal, with the offset e and all attempts live. It gives the second seeds. -/
def reveals (extra : Vec 6 Fq) (gid : Dig) (msg : Bytes) (e : Fin ρ.J) : Lead D (Fin ρ.T → Seed) := do
  discard (call (Fixed.Move.deal extra)); call (Fixed.Move.name gid)
  let c ← each _ fun l => (·.getD 0) <$> send D l .commit
  let sds ← each _ fun l => (·.getD 0) <$> send D l (.open 0 (fun l => ((c l).1, (c l).2.1)) (∑ l, (c l).2.2))
  let kept ← each _ fun l => send D l (.refine 0 sds fun _ => some e)
  each _ fun l => (·.getD 0) <$> send D l (.reveal 0 msg fun j => some (∑ l, ((kept l).bind (· j)).getD 0))
def session (gid : Dig) (msg : Bytes) (e : Fin ρ.J) (j : Fin ρ.K) : Lead D (Fin ρ.T → Answer (Vec 5 ℤ)) := do
  let sds ← reveals D 0 gid msg e
  discard (each _ fun l => send D l (.sign 0 sds))
  each _ fun l => call (Fixed.Move.ask l (.respond [] 0 [j]))
/-- All pieces are x. All parties approve msg under the key 0, all but i fall, and the caller signs msg. -/
def approver (i : Fin ρ.T) (x : Pair) (gid : Dig) (msg : Bytes) (e : Fin ρ.J) : Fixed.Attacker D := fun (a, _) => do
  discard (reveals D (-∑ _ : Fin ρ.T, image a.2 (whole x)) gid msg e)
  discard (each ρ.T fun l => if l = i then pure () else discard (call (Fixed.Move.corrupt l))); blankBy (fun z => send D i (.hash z)) a msg
end One
open One in
/-- **T - 1 falls and a guess win, and e < T is needed.** Both wins of size T - 1 have at least the chance that there is a key and the piece of the picked party is x. A caller that
makes all fall wins at e = T whenever there is a key, and never at a smaller e. -/
def FallsWin : Prop := ∀ (ρ : Row) pr (D : Draws ρ) cp w o x msg, let keys := each ρ.T fun _ => D.search 64
  (∀ pick, (∀ p, pick p ≠ o) → (mean keys fun v => ind (∃ y ∈ every v, (y (pick (y o).1)).1 = x)).toReal ≤
    Fixed.chance pr D cp w ∅ (ρ.T - 1) (chooser D o pick x msg)) ∧
  (mean keys fun v => ind (every v).isSome).toReal ≤ Fixed.chance pr D cp w ∅ ρ.T (fun y => forge D o univ x y.1 msg) ∧
  ∀ e < ρ.T, Fixed.chance pr D cp w ∅ e (fun y => forge D o univ x y.1 msg) = 0
open One in
/-- **A fall shows fresh bytes and opens F.** Before the fall F is refused. After it the list of calls gives the token of the state, which the party still holds. -/
def FallShows : Prop := ∀ (ρ : Row) pr (D : Draws ρ) k l gid label, RimeCapped.Wit.Steady D k →
  sees pr D (fun _ => peek D l gid label) (fun (r, _) => r.1 = none ∧ ∃ u, r.2.1.state.sessions = [.committed u] ∧ some u.tk ∈ r.2.2) = 1
open One in
/-- **Honest parties finish, and one approval parts the wins.** Let no draw or test fail. If one session earns a response, all parties give one, on one input and challenge, and none
has fallen. If all approved a message and one party stays, a forgery on it is a released win and no approval win of size T - 1. The toy with K = 9 meets the premises. -/
def FallsPlay : Prop := (∀ (ρ : Row) (pr : Price) (D : Draws ρ) k gid msg e, RimeCapped.Wit.Steady D k → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) →
    (∀ j, 1 ≤ pr.cap → pr.D ≤ min pr.C ρ.K → sees pr D (fun _ => session D gid msg e j) (fun (r, s) => s.fallen = ∅ ∧ ∃ input c, ∀ l, (∃ z, r l = .sent [z]) ∧
      ∃ first ready y, (s.seats l).state.sessions = [.flagged first ready] ∧ ready j = some y ∧ y.input = input ∧ y.c = c) = 1) ∧
    ∀ cp i x, D.piece = pure (some x) → ρ.K ≤ ρ.Qa → Fixed.chance pr D cp .released ∅ (ρ.T - 1) (approver D i x gid msg e) = 1 ∧
      Fixed.chance pr D cp .approval ∅ (ρ.T - 1) (approver D i x gid msg e) = 0) ∧
  ∀ x, ∃ D : Draws RimeEarned.Wit.toy, RimeCapped.Wit.Steady D 0 ∧ D.piece = pure (some x) ∧ (∀ A x keys e, (places (ρ := RimeEarned.Wit.toy) A x keys e).isSome) ∧
    2 ≤ RimeEarned.Wit.toy.T ∧ RimeEarned.Wit.toy.K ≤ RimeEarned.Wit.toy.Qa

/-! ## Any signer set -/
namespace Many
open Sets
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
variable {G : Sharing} {α : Type} (pr : Price) (D : Any.Draws G)
abbrev Lead := Prog (Sets.Move G) (Sets.Move.Reply D)
def send (i : Party G) (m : Any.Move G) : Lead D (m.Reply D) := call (Sets.Move.ask (.base (i, []) m))
/-- The chance that the key, the caller's result and the last state meet E. -/
def sees (late : Bool) (B : Lead D α) (E : Key G → α × Sets.State G → Prop) : ℝ :=
  Pr <| aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) <| show Any.Code D Prop from do
    let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
    E key <$> B.serve (Sets.answer pr D late a key checks) (Sets.start ∅)
/-- The parties of W fall and show their stores, and x stands for a piece that none of them holds. -/
def forge (o : Party G) (W : Finset (Party G)) (x : Pair) (a : Rho × Mat) (msg : Bytes) : Lead D Forgery := do
  let y ← each G.N fun l => if l ∈ W then (·.1) <$> call (Sets.Move.corrupt l) else pure ⟨0, 0⟩
  discard (call (Sets.Move.deal (-∑ U : PieceSet G, image a.2 (nearest (if h : ∃ l ∈ W, l ∉ U.1 then (y h.choose).piece U else x)))))
  blankBy (fun z => send D o (.hash z)) a msg
/-- The party o falls first, and its store picks the set of T - 1 parties that fall. -/
def chooser (o : Party G) (pick : Key G → PieceSet G) (x : Pair) (msg : Bytes) : Sets.Attacker D := fun (a, _) => do
  forge D o (pick (← call (Sets.Move.corrupt o)).1).1 x a msg
/-- The checks of all parties outside W pass, if they run at key generation. -/
def Pass (late : Bool) (W : Finset (Party G)) (k : Key G) (s : Checks G) : Prop := ¬ late → ∀ i ∉ W, ∀ S : Signers G, i ∈ S.1 → G.check (k.rest i S) (s i)
def peek (l : Party G) (gid label : Dig) : Lead D (Option Dig × Seat G × List (Option Dig)) := do
  discard (call (Sets.Move.deal 0)); call (Sets.Move.name gid)
  let before ← call (Sets.Move.keyed (.own l label))
  discard (send D l (.commit l))
  let v := (← call (Sets.Move.corrupt l)).2
  pure (before, v, ← v.calls.mapM fun
    | .inr (.inl (.token g i fresh)) => do call (Sets.Move.keyed (.own l (← send D l (.ask (.token g i fresh)))))
    | _ => pure none)
/-- One session of the signers S, none of which has fallen. The coordinator passes the tags on, and adds spoil n l to the tag from l to the signer at the place n. It gives the flags
and the replies to Respond. -/
def session (gid : Dig) (S : Signers G) (msg : Bytes) (e : Fin G.ρ.J) (j : Fin G.ρ.K) (spoil : Fin G.ρ.T → Party G → Tag) :
    Lead D ((Fin G.ρ.T → Option (Fin G.ρ.K → Bool)) × (Fin G.ρ.T → Answer Masked)) := do
  discard (call (Sets.Move.deal 0)); call (Sets.Move.name gid)
  let c ← each _ fun n => (·.getD 0) <$> send D (S.at n) (.commit (S.at n))
  let sds ← each _ fun n => (·.getD 0) <$> send D (S.at n) (.open 0 S (fun n => ((c n).1, (c n).2.1)) (∑ n, (c n).2.2))
  let kept ← each _ fun n => send D (S.at n) (.refine 0 sds fun _ => some e)
  let x ← each _ fun n => (·.getD 0) <$> send D (S.at n) (.reveal 0 msg fun j => some (∑ n, ((kept n).bind (· j)).getD 0))
  let flags ← each _ fun n => send D (S.at n) (.sign 0 (fun n => (x n).1) fun l => ∑ m with S.at m = l, (x m).2 (S.at n) + spoil n l)
  pure (flags, ← each _ fun n => call (Sets.Move.ask (.respond (S.at n, []) 0 [j])))
end Many
open Many in
/-- **The same for any signer set.** The win of size T - 1 has at least the chance that the piece of the picked set is x and the checks pass. If the T parties of a signer set fall, the
caller wins at e = T whenever the checks pass, and never at a smaller e. -/
def FallsWinAny : Prop := ∀ (G : Sharing) pr (D : Any.Draws G) late o x msg,
  (∀ pick, (∀ k, o ∈ (pick k).1) → (mean D.key fun k => mean D.checks fun s => let V := pick (Sets.store k o); ind (k.piece V = x ∧ Pass late V.1 k s)).toReal ≤
    Sets.chance pr D late ∅ (G.ρ.T - 1) (chooser D o pick x msg)) ∧
  ∀ S : Any.Signers G, 1 ≤ G.ρ.T → (mean D.key fun k => mean D.checks fun s => ind (Pass late S.1 k s)).toReal ≤
    Sets.chance pr D late ∅ G.ρ.T (fun y => forge D o S.1 x y.1 msg) ∧ ∀ e < G.ρ.T, Sets.chance pr D late ∅ e (fun y => forge D o S.1 x y.1 msg) = 0
open Many in
/-- **A fall shows fresh bytes and opens F,** for any signer set. -/
def FallShowsAny : Prop := ∀ (G : Sharing) pr (D : Any.Draws G) late k l gid label, Any.Wit.Steady D k →
  sees pr D late (peek D l gid label) (fun _ (r, _) => r.1 = none ∧ ∃ u, r.2.1.state.sessions = [(l, .committed u)] ∧ some u.tk ∈ r.2.2) = 1
open Many in
/-- **Honest signers finish, masks cancel, and tags are tested.** Let no draw or test fail, and let one session earn a response. With the tags as sent all signers give a response, none
has fallen, and the responses sum to the sum with no mask. With a changed tag from another signer, Sign and Respond are refused. The toy for 2 of 3 meets the premises. -/
def FallsPlayAny : Prop := (∀ (G : Sharing) (pr : Price) (D : Any.Draws G) late k gid (S : Any.Signers G) msg e j, Any.Wit.Steady D k → 1 ≤ pr.cap →
    pr.D ≤ min pr.C G.ρ.K →
    sees pr D late (session D gid S msg e j 0) (fun key (r, s) => s.fallen = ∅ ∧ ∃ z y : Fin G.ρ.T → Any.Masked, (∀ n, r.2 n = .sent [z n] ∧
      ((s.seats (S.at n)).state.sessions[0]?).bind (Any.Wit.clear key j) = some (y n)) ∧ ∑ n, z n = ∑ n, y n) = 1 ∧
    ∀ spoil n m, m ≠ n → spoil n (S.at m) ≠ 0 → sees pr D late (session D gid S msg e j spoil) (fun _ (r, _) => r.1 n = none ∧ r.2 n = .refused) = 1) ∧
  ∀ C, Any.Wit.Steady (Any.Wit.toyDraws C) 2 ∧ (Any.Wit.toy C).ρ.T = 2 ∧ Nonempty (Any.Signers (Any.Wit.toy C))

/-! ## The premises at real rows -/
/-- **Three rows at Q_a = 2^44.** At rows 16, 17 and 18 of specs/rime-capped-any.md, with the prices 4, 6 and 12, the premises of the bounds with a key check hold for a caller that picks who
falls and wins at e = T - 1 with positive chance, for any set and for the row read for one set. The path plays no session, so no rate follows. -/
def FallsLive : Prop := ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∃ r ∈ Any.rows, r.number = x.1 ∧ r.Qa = 2 ^ 44 ∧ 2 ≤ r.T ∧ ∀ C,
  let t := Any.Wit.widest r; let G := r.sharing t C; let κ := r.choice (1 / 2 ^ 60) 0
  t.Sound ∧ Earned G.ρ (price x.2) 0 ∧ Any.Fit G κ r.shape.ℓ ∧ Fit G.ρ κ ∧
    (∃ D : Any.Draws G, D.Near κ ∧ ∀ o pick msg, (∀ k, o ∈ (pick k).1) → Sets.Counted D (Many.chooser D o pick 0 msg) 4 (G.N + 2) ∧
      Any.hashes G (Sets.calls G 4 (G.N + 2)) (4 * (G.N + 2)) ≤ 2 ^ 128 ∧ 4 * (G.N + 2) ≤ 2 ^ 64 ∧
      0 < Sets.chance (price x.2) D false ∅ (r.T - 1) (Many.chooser D o pick 0 msg)) ∧
    ∃ (D : Draws G.ρ) (y : Pair), D.Near κ ∧ ∀ o pick msg, (∀ p, pick p ≠ o) → Fixed.Counted D (One.chooser D o pick y msg) 4 (r.T + 2) ∧
      ∀ w, 0 < Fixed.chance (price x.2) D 0 w ∅ (r.T - 1) (One.chooser D o pick y msg)
end EarnedProperties.Wit
