import Nunatak.Engine.Keygen.Proof.Bind.Inv
import Nunatak.Engine.Keygen.Witness.Wire
/-! # Witnesses for key generation with broadcasts that are not bound to their run

The game of `Statement.Bind` can be played to its end on a pair of instances of two runs, which is then clean, and whose shares
agree with that of the corrupt party (`CrossedCompletes`). And as a control, if the digest is one constant, a replay of the
broadcasts of an opened instance passes the check and breaks the key of an instance that was not opened (`ReplayWins`). So the
events of the claims can be met with shares kept, and the term for collisions of the digest is needed.

Both adversaries start two runs first, which only draws their secrets, and play their parties on the honest parties' code. The
control ends at the pieces of the key, before a signature. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind.Witness
open Classical Function Common Nunatak.Protocol Honest
open Keygen.Control (Steps Fine start fine_start result_map result_of_ev ok_of_ev mean_update)
open Wire (pairUp)
open Wire.Witness (ends wired Ready Leads leads result_travel wired_left result_arrive)
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb α : Type} {L : ℕ}

/-! ## The two adversaries -/

section Adversaries
variable (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat)
/-- What each party sent last, with its digest if it sent one. -/
abbrev Last (G : FieldQ) (κ : Kem) := Party → Sent G κ × Option Str64
/-- One ask of the honest parties. -/
def asks (x : Ask G κ Yb) : Adversary G κ Yb x.Reply := outerCall (RX := Ask.Reply) x
/-- Gives party `i` of run `k` what the other two sent it last. In round 2 the other honest party's broadcast is that of the
run `src`, and the corrupt party's digest is the one that `i` itself sent. -/
def give (k : ℕ) (i : Party) (src : ℕ) (z : Last G κ) : Adversary G κ Yb (Sent G κ × Option Str64) :=
  (·.getD (fun _ => none, none)) <$> asks (.deliver k i (((z c).1 i).bind Sum.getLeft?)
    (helloOf (((z (third i c)).1 i).bind Sum.getLeft?)) ((z i).2.getD 0) (some src) fun j => ((z j).1 i).bind Sum.getRight?)
/-- One step of party `p`, which the adversary plays as the protocol says, in the state `st` and on the coins `cs`. -/
def plays (p : Party) (cs : Party → κ.Coins) (st : PState G κ) (z : Last G κ) : Adversary G κ Yb (PState G κ × Sent G κ) :=
  ((fun y => (y.2.elim st.stop (·.2), y.1.getD fun _ => none)) <$>
    ((if st.stage ≤ 2 then
        pure (some (pairUp (p + 1) p (((z (p + 1)).1 p).bind Sum.getLeft?) (((z (p + 2)).1 p).bind Sum.getLeft?)))
      else got (p + 1) C nm Mac F cs st p fun j => ((z j).1 p).bind Sum.getRight?) >>=
      act (p + 1) C nm Mac F expandA cs st p)).via oracle
/-- One round between the instances of the pair `K` and the corrupt party, with all messages carried unchanged. -/
def carry (K : Party → ℕ) (cs : Party → κ.Coins) (u : PState G κ × Last G κ) : Adversary G κ Yb (PState G κ × Last G κ) := do
  let o₁ ← give c (K (c + 1)) (c + 1) (K (c + 2)) u.2
  let o₂ ← give c (K (c + 2)) (c + 2) (K (c + 1)) u.2
  let x ← plays C nm Mac F expandA c cs u.1 u.2
  pure (x.1, fun j => if j = c then (x.2, none) else if j = c + 1 then o₁ else o₂)
/-- The first `n` rounds, with the fresh string `f` and the coins `cs` for the corrupt party. -/
def carried (K : Party → ℕ) (n : ℕ) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Yb (PState G κ × Last G κ) :=
  (List.range n).foldlM (fun u _ => carry c C nm Mac F expandA K cs u) (.init c ρ f, fun _ => (fun _ => none, none))
/-- Draws the corrupt party's fresh string and coins, starts two runs in the roles `ρ` and goes on as `rest`. -/
def twoRuns (ρ : Roles) (rest : Str32 → (Party → κ.Coins) → Adversary G κ Yb α) : Adversary G κ Yb α := do
  let f ← sample (unif Str32)
  let cs ← sample (unif (Party → κ.Coins))
  asks (.start ρ)
  asks (.start ρ)
  rest f cs
/-- Carries ten rounds between party `c + 1` of run 0 and party `c + 2` of run 1, reads their shares, names the first of them
and guesses that the three shares agree. -/
def cross (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Yb ((ℕ × Party) × Prop) := do
  let u ← carried c C nm Mac F expandA (pair c 0 1) 10 ρ f cs
  let s₁ ← asks (.share 0 (c + 1))
  let s₂ ← asks (.share 1 (c + 2))
  pure ((0, c + 1), AgreeShares expandA fun j => if j = c then u.1.kept else if j = c + 1 then s₁ else s₂)
/-- One round against party `i` of run 1 alone. The adversary plays both other parties, and names run 0 in round 2. -/
def against (i : Party) (cs ch : Party → κ.Coins) (u : PState G κ × PState G κ × Last G κ) :
    Adversary G κ Yb (PState G κ × PState G κ × Last G κ) := do
  let o ← give c 1 i 0 u.2.2
  let x ← plays C nm Mac F expandA c cs u.1 u.2.2
  let y ← plays C nm Mac F expandA (third i c) ch u.2.1 u.2.2
  pure (x.1, y.1, fun j => if j = c then (x.2, none) else if j = i then o else (y.2, none))
/-- Carries rounds 0 and 1 of run 0 and opens the instance of the honest party other than `i`. Then it plays that party again
on the draws shown, and the corrupt party on its own earlier draws, against party `i` of run 1. It ends with its two states. -/
def replayed (i : Party) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Yb (PState G κ × PState G κ) := do
  let _ ← carried c C nm Mac F expandA (fun _ => 0) 2 ρ f cs
  let y := (← asks (.opens 0 (third i c))).getD (.init c ρ f, cs)
  let u ← (List.range 10).foldlM (fun u _ => against c C nm Mac F expandA i cs y.2 u)
    (.init c ρ f, .init (third i c) ρ y.1.fresh, fun _ => (fun _ => none, none))
  pure (u.1, u.2.1)
/-- After that it names party `i` of run 1, and guesses that its share agrees with the shares of its own two states. -/
def replay (i : Party) (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Adversary G κ Yb ((ℕ × Party) × Prop) := do
  let u ← replayed c C nm Mac F expandA i ρ f cs
  let s ← asks (.share 1 i)
  pure ((1, i), AgreeShares expandA fun j => if j = c then u.1.kept else if j = i then s else u.2.kept)
end Adversaries

/-! ## One step on fixed answers -/

variable {c : Party} {C : Wire.Code G L} {nm : Str64 → Bytes → Str64} {Mac : Str32 → Bytes → Wire.Tag}
  {w : Setup G κ (Yb × Wire.Link L)} {dg : Digest G κ} {D : Roles → (Party → Hello κ) → Str64}
theorem result_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q') → R' x) (k : (x : Q) → Prog Q' R' (R x))
    (a : (x : Q) → R x) (e : ∀ x, result g (k x) = some (a x)) (p : Prog Q R α) : result g (p.via k) = result a p := by
  induction p with
  | ret b => rfl
  | draw l f ih => rfl
  | ask x f ih =>
    show result g (k x >>= fun r => (f r).via k) = _
    rw [result_seq, e, Option.bind_some, ih]; rfl
theorem result_ans (p : Party) (q : Prog (PCall G κ) PCall.Reply α) :
    result w.g (q.via (ans w.F (w.coins p))) = result (w.ans p) q :=
  result_via _ _ _ (fun x => by cases x <;> rfl) q
theorem result_lans (p : Party) (st : PState G κ) (rd : ℕ) (j v : Party) (q : Wire.LProg G L α) :
    result w.g (q.via (lans Mac w.F (w.coins p) st p rd j v)) = result (ends Mac w p st rd j v) q := by
  refine result_via _ _ _ (fun x => ?_) q
  rcases x with y | y | b
  exacts [rfl, rfl, (result_ans p _).trans (Wire.Calm.result (Wire.Calm.headsFrom ..) _)]
theorem pair_inbox {β : Type} {p q : Party} (hq : p ≠ q) {m : Party → Option β} (h : m p = none) :
    pairUp q p (m q) (m (third p q)) = m := by
  funext j
  unfold pairUp
  split_ifs with a b
  exacts [a ▸ rfl, b ▸ rfl, by rw [by_contra fun x => b (peer_of p j q hq a x), h]]
variable (C nm Mac w) in
/-- What party `p` sends in round `n` of the honest run, as it travels. -/
def sentBy (q : Party) (n : ℕ) (S : Stand G κ) (p : Party) : Sent G κ :=
  pairUp q p (wired C nm Mac w p (S.1 p) n q (S.2 p q)) (wired C nm Mac w p (S.1 p) n (third p q) (S.2 p (third p q)))
theorem sentBy_at {q p j : Party} (hq : p ≠ q) (hj : p ≠ j) (n : ℕ) (S : Stand G κ) :
    sentBy C nm Mac w q n S p j = wired C nm Mac w p (S.1 p) n j (S.2 p j) := by
  unfold sentBy pairUp
  split_ifs with a b
  exacts [a ▸ rfl, b ▸ rfl, absurd (peer_of p j q hq a hj.symm) b]
theorem result_act {S S' : Stand G κ} (e : Steps w S S') (q p : Party) :
    result w.g (act q C nm Mac w.F w.expandA (w.coins p) (S.1 p) p (some fun j => S.2 j p)) =
      some (some (sentBy C nm Mac w q (S.1 p).stage S' p), some (S'.2 p, S'.1 p)) := by
  simp only [act, Option.elim_some, result_seq, result_ans, result_of_ev (e p), Option.bind_some, result_map, sends,
    result_lans, result_travel]
  rfl
variable (C nm Mac w) in
/-- The last messages are those of the honest run. -/
def Wired (n : ℕ) (S : Stand G κ) (z : Last G κ) : Prop :=
  ∀ i j, j ≠ i → (z j).1 i = wired C nm Mac w j (S.1 j) (n - 1) i (S.2 j i)
theorem result_got {n : ℕ} {S : Stand G κ} {z : Last G κ} (wire : Wired C nm Mac w n S z) (rd : Ready w n S) (hn : 3 ≤ n)
    {p q : Party} (hq : p ≠ q) (st : (S.1 p).stage = n) (hself : S.2 p p = none) :
    result w.g (got q C nm Mac w.F (w.coins p) (S.1 p) p fun j => ((z j).1 p).bind Sum.getRight?) =
      some (some fun j => S.2 j p) := by
  have n₂ := (third_facts p q hq).2.1
  simp only [got, result_seq, result_lans, st, wire p q hq.symm, wire p _ n₂, result_arrive (rd.2 hn) hq.symm,
    result_arrive (rd.2 hn) n₂, Option.bind_some, Option.map_some]
  exact congrArg (fun o => some (some o)) (pair_inbox (m := fun j => S.2 j p) hq hself)
variable {new : Runs G κ Yb L → OProg G κ (Draws κ)}
theorem serve_oracle (p : OProg G κ α) (s : Runs G κ Yb L) :
    (p.via (oracle (RX := Ask.Reply))).serve (hostOn c C nm Mac w.F w.expandA dg new) s = (·, s) <$> p := by
  rw [serve_via]
  simp only [oracle, serve_call, hostOn, serve_still, via_self]
theorem result_plays {n : ℕ} {S S' : Stand G κ} {z : Last G κ} (wire : Wired C nm Mac w n S z) (f : Fine w n S)
    (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (p : Party) (s : Runs G κ Yb L) :
    result w.g ((plays C nm Mac w.F w.expandA p (w.coins p) (S.1 p) z).serve (hostOn c C nm Mac w.F w.expandA dg new) s) =
      some ((S'.1 p, sentBy C nm Mac w (p + 1) n S' p), s) := by
  obtain ⟨h1, h2, -⟩ := Control.parties p
  have t3 : third p (p + 1) = p + 2 := (by decide : ∀ c : Party, third c (c + 1) = c + 2) p
  have a := result_act (C := C) (nm := nm) (Mac := Mac) e (p + 1) p
  rw [(f p).1] at a
  rw [plays, serve_oracle, result_map, result_map, result_seq, (f p).1]
  split
  · next l =>
    rw [wire p _ h1, wire p _ h2, wired_left (rd.1 l _ p), wired_left (rd.1 l _ p), ← t3,
      pair_inbox (m := fun j => S.2 j p) h1.symm (hself p)]
    exact congrArg (Option.map _) (congrArg (Option.map _) a)
  · rw [result_got wire rd (by omega) h1.symm (f p).1 (hself p), Option.bind_some, a]; rfl

/-! ## The honest run, and an instance that follows it -/

variable (w) in
/-- The first states of the honest run are known, and the fresh strings stay. -/
def Early (n : ℕ) (S : Stand G κ) : Prop := (∀ i, (S.1 i).fresh = w.fresh i) ∧ (n = 0 → S = start w) ∧
  (n = 1 → Steps w (start w) S ∧ S.2 = w.first) ∧ (n = 2 → S.2 = w.second)
theorem steps_eq {S S' S'' : Stand G κ} (h : Steps w S S') (h' : Steps w S S'') : S' = S'' :=
  Prod.ext (funext fun i => (Prod.mk.inj (Option.some.inj ((h i).symm.trans (h' i)))).2)
    (funext fun i => (Prod.mk.inj (Option.some.inj ((h i).symm.trans (h' i)))).1)
variable (w) in
theorem opening : ∃ S₁ S₂, Steps w (start w) S₁ ∧ Steps w S₁ S₂ ∧ S₁.2 = w.first ∧ S₂.2 = w.second := by
  choose st₀ e₀ me₀ roles₀ stage₀ heard₀ using w.round₀
  choose st₁ e₁ me₁ roles₁ stage₁ heard₁ heard₁' using fun i => w.round₁ (me₀ i) (roles₀ i) (heard₀ i)
  exact ⟨(st₀, w.first), (st₁, w.second), e₀, fun i => by rw [PState.step, stage₀]; exact e₁ i, rfl, rfl⟩
theorem early_start : Early w 0 (start w) := ⟨fun _ => rfl, fun _ => rfl, nofun, nofun⟩
theorem Early.next {n : ℕ} {S S' : Stand G κ} (h : Early w n S) (e : Steps w S S') : Early w (n + 1) S' := by
  obtain ⟨S₁, S₂, a, b, x, y⟩ := opening w
  refine ⟨fun i => (Sound.post_step _ _ _ _ _ _ (ok_of_ev (e i))).1.2.2.1.trans (h.1 i), nofun, fun l => ?_, fun l => ?_⟩
  · obtain rfl := h.2.1 (by omega)
    exact ⟨e, steps_eq a e ▸ x⟩
  · obtain rfl := steps_eq a (h.2.2.1 (by omega)).1
    exact steps_eq b e ▸ y
variable (c w D) in
/-- Party `i` of the run `r` has followed the honest run for `n` rounds, and takes the broadcast of round 1 from the run `src`. -/
structure Inst (src n : ℕ) (S : Stand G κ) (r : Run G κ (Yb × Wire.Link L)) (i : Party) : Prop where
  coins : r.run.coins i = w.coins i
  party : r.run.party i = S.1 i
  roles : r.note.roles = w.roles
  own : 1 ≤ n → r.note.own i = some (w.hello i)
  peer : r.note.peer i = if 2 ≤ n then some (w.hello (third i c)) else none
  heard : 2 ≤ n → r.note.heard i = w.hello ∧ r.note.digest i = some (D w.roles w.hello) ∧ r.run.sent 1 i = w.second i
  passed : r.note.passed i = if 3 ≤ n then some src else none
theorem first_at {i j : Party} (h : j ≠ i) : w.first j i = some (.hello (w.hello j)) := if_neg h.symm
variable [Fintype Yb] [Nonempty Yb]
theorem result_moves {n src : ℕ} {S S' : Stand G κ} {z : Last G κ} (wire : Wired C nm Mac w n S z) (f : Fine w n S)
    (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (ea : Early w n S) {i : Party} (hi : i ≠ c)
    {s : Runs G κ Yb L} {r} (h : Inst c w D src n S r i) {d : Str64} (chk : n = 2 → Checks c s r i d (some src) ∧
      ((named s (some src)).bind fun u => u.run.sent 1 (third i c) i) = w.second (third i c) i) :
    result w.g (moves c C nm Mac w.F w.expandA s r i (((z c).1 i).bind Sum.getLeft?)
      (helloOf (((z (third i c)).1 i).bind Sum.getLeft?)) d (some src) fun j => ((z j).1 i).bind Sum.getRight?) =
      some (some (sentBy C nm Mac w c n S' i), some (S'.2 i, S'.1 i)) := by
  have n₂ := (third_facts i c hi).2.1
  have a := result_act (C := C) (nm := nm) (Mac := Mac) e c i
  have ib := pair_inbox (m := fun j => S.2 j i) hi (hself i)
  rw [(f i).1] at a
  rw [moves, result_seq, given, h.coins, h.party, (f i).1]
  by_cases l : 3 ≤ n
  · rw [if_neg (by omega), if_neg (by omega), result_got wire rd l hi (f i).1 (hself i), Option.bind_some, a]
  rw [wire i c hi.symm, wire i _ n₂, wired_left (rd.1 (by omega) _ i), wired_left (rd.1 (by omega) _ i)]
  rw [← a, ← ib]
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · obtain rfl := ea.2.1 rfl
    rw [if_neg (by omega), if_pos (by omega), inboxOf, if_neg (by simp)]; rfl
  · rw [if_pos (.inl rfl), if_pos rfl, (ea.2.2.1 rfl).2, first_at n₂]; rfl
  · rw [if_pos (.inr rfl), if_neg (by omega), if_pos (chk rfl).1, (chk rfl).2, ea.2.2.2 rfl]; rfl
theorem result_give (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {n src : ℕ} (hn : n < 10) {S S' : Stand G κ}
    {z : Last G κ} (wire : Wired C nm Mac w n S z) (f : Fine w n S) (hself : ∀ i, S.2 i i = none) (rd : Ready w n S)
    (e : Steps w S S') (ea : Early w n S) {i : Party} (hi : i ≠ c) {s : Runs G κ Yb L} {k : ℕ} {r} (hs : s[k]? = some r)
    (h : Inst c w D src n S r i) (chk : n = 2 → (z i).2 = some (D w.roles w.hello) ∧ ∃ u, s[src]? = some u ∧
      u.note.digest (third i c) = some (D w.roles w.hello) ∧ u.run.sent 1 (third i c) i = w.second (third i c) i) :
    ∃ r', result w.g ((give c k i src z).serve (hostOn c C nm Mac w.F w.expandA dg new) s) =
        some ((sentBy C nm Mac w c n S' i, if n = 1 then some (D w.roles w.hello) else none), s.set k r') ∧
      Inst c w D src (n + 1) S' r' i ∧ r'.note.opened = r.note.opened ∧
      ∀ j ≠ i, ∀ a m T, Inst c w D a m T r j → Inst c w D a m T r' j := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  have st : (r.run.party i).stage = n := by rw [h.party, (f i).1]
  have live : ¬ (i = c ∨ (r.run.party i).done) := by
    rw [PState.done, st, h.party, (f i).2.1]; simp [hi]; omega
  have ck : n = 2 → Checks c s r i ((z i).2.getD 0) (some src) ∧
      ((named s (some src)).bind fun u => u.run.sent 1 (third i c) i) = w.second (third i c) i := fun l => by
    obtain ⟨x, u, eu, y, y'⟩ := chk l
    simp only [Checks, named, Option.bind_some, eu, x, Option.getD_some, y, y', (h.heard l.ge).2.1, and_self]
  have m := result_moves wire f hself rd e ea hi h ck
  have pe : n = 1 → ((z c).1 i).bind Sum.getLeft? = some (.hello (w.hello c)) ∧
      helloOf (((z (third i c)).1 i).bind Sum.getLeft?) = some (w.hello (third i c)) := fun l => by
    rw [wire i c hi.symm, wire i _ n₂, wired_left (rd.1 (by omega) _ i), wired_left (rd.1 (by omega) _ i), (ea.2.2.1 l).2,
      first_at n₂, first_at hi.symm]
    exact ⟨rfl, rfl⟩
  have dd : n = 2 → Checks c s r i ((z i).2.getD 0) (some src) := fun l => (ck l).1
  rw [give]
  generalize ((z c).1 i).bind Sum.getLeft? = bad at m pe ⊢
  generalize helloOf (((z (third i c)).1 i).bind Sum.getLeft?) = peer at m pe ⊢
  generalize (z i).2.getD 0 = d at m dd ⊢
  have he : n = 1 → hears c i bad peer r.note = w.hello := fun l => funext fun j => by
    unfold hears
    split_ifs with x y
    · rw [h.own l.ge, x]; rfl
    · rw [(pe l).1, y]; rfl
    · rw [(pe l).2, peer_of i j c hi y x]; rfl
  have dig : result w.g (digestOf c dg i bad peer (some (sentBy C nm Mac w c n S' i)) n r.note) =
      some (if n = 1 then some (D w.roles w.hello) else none) := by
    unfold digestOf
    by_cases l : n = 1
    · rw [if_pos ⟨l, rfl⟩, if_pos l, result_map, hD, he l, h.roles]; rfl
    · rw [if_neg fun x => l x.1, if_neg l]; rfl
  have ea' := ea.next e
  refine ⟨nextRun c s r i bad peer d (some src) (some (sentBy C nm Mac w c n S' i))
    (r.run.after i n (some (S'.2 i, S'.1 i))) (if n = 1 then some (D w.roles w.hello) else none), ?_, ?_, ?_, ?_⟩
  · simp only [serve_map, asks, outerCall, serve_call, hostOn, hs, live, if_false, result_map, result_seq, m, mark_eq, st, dig,
      Option.bind_some, Option.map_some, nextRun]
    rfl
  · have se : 2 ≤ n → (r.run.after i n (some (S'.2 i, S'.1 i))).sent 1 i = w.second i := fun l =>
      (congrFun (update_of_ne (by omega) _ _) i).trans (h.heard l).2.2
    unfold nextRun noteAfter
    rw [st]
    split_ifs with x y v
    · subst x
      refine ⟨h.coins, update_self .., h.roles, fun _ => h.own le_rfl, (update_self ..).trans (pe rfl).2,
        fun _ => ⟨(update_self ..).trans (he rfl), update_self .., ?_⟩, h.passed⟩
      simp only [Run.after, update_self, ea'.2.2.2 rfl]
    · subst y
      refine ⟨h.coins, update_self .., h.roles, fun _ => (update_self ..).trans ?_, h.peer, nofun, h.passed⟩
      rw [Option.bind_some, sentBy_at hi hi, (ea'.2.2.1 rfl).2, first_at hi]; rfl
    · obtain ⟨rfl, -⟩ := v
      exact ⟨h.coins, update_self .., h.roles, fun _ => h.own (by omega), h.peer,
        fun _ => ⟨(h.heard le_rfl).1, (h.heard le_rfl).2.1, se le_rfl⟩, update_self ..⟩
    · have l : 3 ≤ n := by_contra fun l => v ⟨by omega, dd (by omega)⟩
      exact ⟨h.coins, update_self .., h.roles, fun _ => h.own (by omega),
        h.peer.trans (by rw [if_pos (by omega), if_pos (by omega)]),
        fun _ => ⟨(h.heard (by omega)).1, (h.heard (by omega)).2.1, se (by omega)⟩,
        h.passed.trans (by rw [if_pos l, if_pos (by omega)])⟩
  · unfold nextRun noteAfter
    split_ifs <;> rfl
  · intro j hj a m T t
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := noteAfter_ne c bad peer (some src) (some (sentBy C nm Mac w c n S' i)) hj
      (r.run.party i).stage (Checks c s r i d (some src)) r.note (if n = 1 then some (D w.roles w.hello) else none)
    have se : (r.run.after i n (some (S'.2 i, S'.1 i))).sent 1 j = r.run.sent 1 j := by
      simp only [Run.after]
      by_cases l : 1 = n
      · subst l; rw [update_self, update_of_ne hj]
      · rw [update_of_ne l]
    refine ⟨t.coins, (update_of_ne hj _ _).trans t.party, Eq.trans ?_ t.roles, fun l => a₁.trans (t.own l), a₂.trans t.peer,
      fun l => ⟨a₃.trans (t.heard l).1, a₄.trans (t.heard l).2.1, se.trans (t.heard l).2.2⟩, a₅.trans t.passed⟩
    unfold nextRun noteAfter
    split_ifs <;> rfl

/-! ## The rounds -/

omit [Fintype Yb] [Nonempty Yb] in
theorem set_self {β : Type} {s : List β} {k : ℕ} {r : β} (e : s[k]? = some r) (r' : β) : (s.set k r')[k]? = some r' :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
omit [Fintype Yb] [Nonempty Yb] in
theorem set_at {β : Type} {s : List β} {k k' : ℕ} {r r' : β} {P : β → Prop} (e : s[k]? = some r) (fr : P r → P r')
    (h : ∃ u, s[k']? = some u ∧ P u) : ∃ u, (s.set k r')[k']? = some u ∧ P u := by
  obtain ⟨u, eu, hu⟩ := h
  by_cases x : k = k'
  · subst x
    exact ⟨r', set_self e r', fr (Option.some.inj (eu.symm.trans e) ▸ hu)⟩
  · exact ⟨u, (List.getElem?_set_ne x).trans eu, hu⟩
variable (w) in
/-- From `S`, after `n` rounds, `m` more rounds of the honest run lead to states with the property `P`. -/
def Walks (P : Stand G κ → Prop) : ℕ → ℕ → Stand G κ → Prop
  | 0, _, S => P S
  | m + 1, n, S => (∀ i, S.2 i i = none) ∧ Ready w n S ∧ ∃ S', Steps w S S' ∧ Fine w (n + 1) S' ∧ Walks P m (n + 1) S'
omit [Fintype Yb] [Nonempty Yb] in
theorem walks_of_leads {m n : ℕ} {S : Stand G κ} (h : Leads w m n S) : Walks w (fun S => Agree w.expandA S.1) m n S := by
  induction m generalizing n S with
  | zero => exact h
  | succ m ih => exact let ⟨a, b, S', e, f, h⟩ := h; ⟨a, b, S', e, f, ih h⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem Walks.also {P} {J : ℕ → Stand G κ → Prop} (step : ∀ n S S', J n S → Fine w n S → Steps w S S' → J (n + 1) S') {m n : ℕ}
    {S : Stand G κ} (h : Walks w P m n S) (f : Fine w n S) (j : J n S) :
    Walks w (fun S => P S ∧ Fine w (n + m) S ∧ J (n + m) S) m n S := by
  induction m generalizing n S with
  | zero => exact ⟨h, f, j⟩
  | succ m ih =>
    obtain ⟨a, b, S', e, f', h⟩ := h
    exact ⟨a, b, S', e, f', Nat.add_right_comm n 1 m ▸ ih h f' (step n S S' j f e)⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem walks_two : Walks w (fun _ => True) 2 0 (start w) := by
  obtain ⟨S₁, S₂, a, b, x, -⟩ := opening w
  have f := fine_start.next a (by omega)
  refine ⟨fun _ => rfl, ⟨fun _ _ _ => rfl, nofun⟩, S₁, a, f, fun _ => x ▸ if_pos rfl, ⟨fun _ i j => ?_, by omega⟩, S₂, b,
    f.next b (by omega), trivial⟩
  rw [x, Setup.first]; split <;> rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem folds {U : Type} {step : U → Adversary G κ Yb U} {I : ℕ → Stand G κ → Runs G κ Yb L → U → Prop} {P}
    (one : ∀ n S S' s u, n < 10 → Fine w n S → (∀ i, S.2 i i = none) → Ready w n S → Steps w S S' → Early w n S → I n S s u →
      ∃ s' u', result w.g ((step u).serve (hostOn c C nm Mac w.F w.expandA dg new) s) = some (u', s') ∧ I (n + 1) S' s' u')
    (l : List ℕ) {n m : ℕ} {S s u} (hn : n + l.length = m) (hm : m ≤ 10) (f : Fine w n S) (ea : Early w n S)
    (e : Walks w P l.length n S) (h : I n S s u) :
    ∃ S' s' u', result w.g ((l.foldlM (fun u _ => step u) u).serve (hostOn c C nm Mac w.F w.expandA dg new) s) =
      some (u', s') ∧ I m S' s' u' ∧ Early w m S' ∧ P S' := by
  induction l generalizing n S s u with
  | nil => exact ⟨S, s, u, rfl, hn ▸ h, hn ▸ ea, e⟩
  | cons a l ih =>
    obtain ⟨hself, rd, S', e₁, f', e₂⟩ := e
    rw [List.length_cons] at hn
    obtain ⟨s', u', d, h'⟩ := one n S S' s u (by omega) f hself rd e₁ ea h
    rw [List.foldlM_cons, serve_seq, result_seq, d, Option.bind_some]
    exact ih (by omega) f' (ea.next e₁) e₂ h'
variable (c C nm Mac w D) in
/-- After `n` rounds the pair `K` and the corrupt party stand as in the honest run, and the other runs are those of `s₀`. -/
structure At (K : Party → ℕ) (s₀ : Runs G κ Yb L) (n : ℕ) (S : Stand G κ) (s : Runs G κ Yb L) (u : PState G κ × Last G κ) :
    Prop where
  inst : ∀ i ≠ c, ∃ r, s[K i]? = some r ∧ Inst c w D (K (third i c)) n S r i
  shut : ∀ r ∈ s, r.note.opened = fun _ => false
  rest : ∀ k, (∀ i, K i ≠ k) → s[k]? = s₀[k]?
  len : s.length = s₀.length
  own : u.1 = S.1 c
  wire : Wired C nm Mac w n S u.2
  dig : n = 2 → ∀ i ≠ c, (u.2 i).2 = some (D w.roles w.hello)
theorem carry_rounds (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {K : Party → ℕ} {s : Runs G κ Yb L} {P} {m : ℕ}
    (hm : m ≤ 10) (e : Walks w P m 0 (start w))
    (inst : ∀ i ≠ c, ∃ r, s[K i]? = some r ∧ Inst c w D (K (third i c)) 0 (start w) r i)
    (shut : ∀ r ∈ s, r.note.opened = fun _ => false) :
    ∃ S' s' u', result w.g ((carried c C nm Mac w.F w.expandA K m w.roles (w.fresh c) (w.coins c)).serve
      (hostOn c C nm Mac w.F w.expandA dg new) s) = some (u', s') ∧ At c C nm Mac w D K s m S' s' u' ∧ Early w m S' ∧ P S' := by
  refine folds (I := At c C nm Mac w D K s) ?_ _ (by simp) hm fine_start early_start (by simpa using e)
    ⟨inst, shut, fun _ _ => rfl, rfl, rfl, fun _ _ _ => rfl, nofun⟩
  clear e inst shut hm
  rintro n S S' t ⟨st, z⟩ hn f hself rd e ea ⟨inst, shut, rest, len, own, wire, dig⟩
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  obtain rfl : st = S.1 c := own
  obtain ⟨r₁, e₁, i₁⟩ := inst _ h1
  obtain ⟨r₁', d₁, j₁, o₁, f₁⟩ := result_give (new := new) hD hn wire f hself rd e ea h1 e₁ i₁ fun l => ⟨dig l _ h1, by
    obtain ⟨u, eu, x⟩ := inst _ h2
    rw [t1]; exact ⟨u, eu, (x.heard l.ge).2.1, congrFun (x.heard l.ge).2.2 _⟩⟩
  obtain ⟨r₂, e₂, i₂⟩ := set_at e₁ (f₁ _ h21 _ _ _) (inst _ h2)
  obtain ⟨r₂', d₂, j₂, o₂, f₂⟩ := result_give (new := new) hD hn wire f hself rd e ea h2 e₂ i₂ fun l => ⟨dig l _ h2, by
    rw [t2]; exact ⟨r₁', set_self e₁ _, (j₁.heard (by omega)).2.1, congrFun (j₁.heard (by omega)).2.2 _⟩⟩
  rw [t1] at d₁
  rw [t2] at d₂
  let γ := if n = 1 then some (D w.roles w.hello) else none
  refine ⟨(t.set (K (c + 1)) r₁').set (K (c + 2)) r₂', (S'.1 c, fun j => if j = c then (sentBy C nm Mac w (c + 1) n S' c, none)
    else if j = c + 1 then (sentBy C nm Mac w c n S' (c + 1), γ) else (sentBy C nm Mac w c n S' (c + 2), γ)), ?_,
    fun i hi => ?_, fun r hr => ?_, fun k hk => ?_, by simpa using len, rfl, fun i j ne => ?_, fun l i hi => ?_⟩
  · simp only [carry, serve_seq, result_seq, d₁, d₂, Option.bind_some, result_plays wire f hself rd e, serve_pure]
    rfl
  · rcases all i with rfl | rfl | rfl
    exacts [absurd rfl hi, set_at e₂ (f₂ _ h21.symm _ _ _) ⟨_, set_self e₁ _, j₁⟩, ⟨_, set_self e₂ _, j₂⟩]
  · have a : ∀ r ∈ t.set (K (c + 1)) r₁', r.note.opened = fun _ => false := fun r hr =>
      (List.mem_or_eq_of_mem_set hr).elim (shut r) fun x => x ▸ o₁.trans (shut _ (List.mem_of_getElem? e₁))
    exact (List.mem_or_eq_of_mem_set hr).elim (a r) fun x => x ▸ o₂.trans (a _ (List.mem_of_getElem? e₂))
  · rw [List.getElem?_set_ne (hk _), List.getElem?_set_ne (hk _), rest k hk]
  · dsimp only
    split_ifs with a b
    · subst a; exact sentBy_at h1.symm ne _ _
    · subst b; exact sentBy_at h1 ne _ _
    · obtain rfl := ((all j).resolve_left a).resolve_left b
      exact sentBy_at h2 ne _ _
  · simp only [if_neg hi, γ, if_pos (by omega : n = 1)]
    split <;> rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem inst_start {v : Draws κ} {i : Party} (h : v.1 i = w.fresh i ∧ v.2.1 i = w.coins i) (src : ℕ) :
    Inst c w D src 0 (start w) ⟨started w.roles v, blank w.roles⟩ i :=
  ⟨h.2, congrArg (PState.init i w.roles) h.1, rfl, nofun, rfl, nofun, rfl⟩
omit [Fintype Yb] [Nonempty Yb] in
theorem shut_start (ρ : Roles) (v₀ v₁ : Draws κ) : ∀ r ∈ ([⟨started ρ v₀, blank ρ⟩, ⟨started ρ v₁, blank ρ⟩] : Runs G κ Yb L),
    r.note.opened = fun _ => false := by
  simp [blank]
omit [Fintype Yb] [Nonempty Yb] in
theorem result_share {s : Runs G κ Yb L} {k : ℕ} {r} {i : Party} (hi : i ≠ c) (e : s[k]? = some r) :
    result w.g ((asks (.share k i)).serve (hostOn c C nm Mac w.F w.expandA dg new) s) = some ((r.run.party i).kept, s) := by
  simp only [asks, outerCall, serve_call, hostOn, shareOf, if_neg hi, List.getElem?_map, e]
  rfl
theorem cross_wins (hw : w.Good) (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {v₀ v₁ : Draws κ}
    (h₀ : v₀.1 (c + 1) = w.fresh (c + 1) ∧ v₀.2.1 (c + 1) = w.coins (c + 1))
    (h₁ : v₁.1 (c + 2) = w.fresh (c + 2) ∧ v₁.2.1 (c + 2) = w.coins (c + 2)) :
    ∃ y s, result w.g ((cross c C nm Mac w.F w.expandA w.roles (w.fresh c) (w.coins c)).serve
      (hostOn c C nm Mac w.F w.expandA dg new) [⟨started w.roles v₀, blank w.roles⟩, ⟨started w.roles v₁, blank w.roles⟩]) =
      some (y, s) ∧ Wins c y (s.map Run.note) ∧ Clean c (s.map Run.note) (pair c 0 1) := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  have k₁ : pair c 0 1 (c + 1) = 0 := if_pos rfl
  have k₂ : pair c 0 1 (c + 2) = 1 := if_neg h21
  obtain ⟨S, s, u, e, h, -, ha⟩ := carry_rounds (c := c) (C := C) (nm := nm) (Mac := Mac) (new := new) (K := pair c 0 1) hD
    le_rfl (walks_of_leads (leads hw)) (fun i hi => by
      rcases all i with rfl | rfl | rfl
      exacts [absurd rfl hi, ⟨_, by rw [k₁]; rfl, inst_start h₀ _⟩, ⟨_, by rw [k₂]; rfl, inst_start h₁ _⟩])
    (shut_start w.roles v₀ v₁)
  obtain ⟨r₁, e₁, i₁⟩ := h.inst _ h1
  obtain ⟨r₂, e₂, i₂⟩ := h.inst _ h2
  rw [k₁] at e₁
  rw [k₂] at e₂
  have shut {k : ℕ} {n : Note κ} (x : (s.map Run.note)[k]? = some n) (j : Party) : ¬ n.opened j := by
    obtain ⟨r, er, rfl⟩ := note_at x
    simp [h.shut r (List.mem_of_getElem? er)]
  refine ⟨((0, c + 1), Agree w.expandA S.1), s, ?_, ⟨ha, _, at_note e₁, by simp [i₁.passed], shut (at_note e₁) _,
    fun _ _ _ x => shut x _⟩, fun i hi n hn => ?_⟩
  · simp only [cross, serve_seq, result_seq, e, Option.bind_some, result_share h1 e₁, result_share h2 e₂, serve_pure, h.own,
      i₁.party, i₂.party]
    refine congrArg (fun o => some (((0, c + 1), AgreeShares w.expandA o), s)) (funext fun i => ?_)
    rcases all i with rfl | rfl | rfl <;> simp [*]
  · obtain ⟨r, er, x⟩ := h.inst i hi
    obtain ⟨r', er', x'⟩ := h.inst _ (third_facts i c hi).1
    obtain rfl := Option.some.inj ((at_note er).symm.trans hn)
    refine ⟨shut hn i, fun y hy => ⟨_, at_note er', ?_⟩, fun a ha => (Option.some.inj (x.passed.symm.trans ha)).symm,
      fun n' hn' => ?_⟩
    · exact (x'.own (by omega)).trans (x.peer.symm.trans hy)
    · exact Option.some.inj ((at_note er').symm.trans hn') ▸ x'.roles.trans x.roles.symm
variable (c C nm Mac w D) in
/-- After `n` rounds party `i` of run 1 and the adversary's two states stand as in the honest run, and run 0 is `r₀`. -/
structure Against (i : Party) (r₀ : Run G κ (Yb × Wire.Link L)) (n : ℕ) (S : Stand G κ) (s : Runs G κ Yb L)
    (u : PState G κ × PState G κ × Last G κ) : Prop where
  inst : ∃ r, s = [r₀, r] ∧ Inst c w D 0 n S r i ∧ r.note.opened = fun _ => false
  own : u.1 = S.1 c
  other : u.2.1 = S.1 (third i c)
  wire : Wired C nm Mac w n S u.2.2
  dig : n = 2 → (u.2.2 i).2 = some (D w.roles w.hello)
theorem against_rounds (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {i : Party} (hi : i ≠ c) {r₀ r} {P}
    (e : Walks w P 10 0 (start w)) (old : r₀.note.digest (third i c) = some (D w.roles w.hello) ∧
      r₀.run.sent 1 (third i c) = w.second (third i c)) (inst : Inst c w D 0 0 (start w) r i)
    (shut : r.note.opened = fun _ => false) :
    ∃ S s u, result w.g (((List.range 10).foldlM
      (fun u _ => against c C nm Mac w.F w.expandA i (w.coins c) (w.coins (third i c)) u)
      (.init c w.roles (w.fresh c), .init (third i c) w.roles (w.fresh (third i c)), fun _ => (fun _ => none, none))).serve
      (hostOn c C nm Mac w.F w.expandA dg new) [r₀, r]) = some (u, s) ∧
      Against c C nm Mac w D i r₀ 10 S s u ∧ Early w 10 S ∧ P S := by
  refine folds (I := Against c C nm Mac w D i r₀) ?_ _ rfl le_rfl fine_start early_start e
    ⟨⟨r, rfl, inst, shut⟩, rfl, rfl, fun _ _ _ => rfl, nofun⟩
  clear e inst shut
  rintro n S S' t ⟨st, sh, z⟩ hn f hself rd e ea ⟨⟨r, rfl, inst, shut⟩, own, other, wire, dig⟩
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain rfl : st = S.1 c := own
  obtain rfl : sh = S.1 (third i c) := other
  obtain ⟨r', d, j, o, -⟩ := result_give (new := new) (s := [r₀, r]) (k := 1) hD hn wire f hself rd e ea hi rfl inst fun l =>
    ⟨dig l, r₀, rfl, old.1, congrFun old.2 i⟩
  let γ := if n = 1 then some (D w.roles w.hello) else none
  refine ⟨[r₀, r'], (S'.1 c, S'.1 (third i c), fun j => if j = c then (sentBy C nm Mac w (c + 1) n S' c, none) else
    if j = i then (sentBy C nm Mac w c n S' i, γ) else (sentBy C nm Mac w (third i c + 1) n S' (third i c), none)), ?_,
    ⟨r', rfl, j, o.trans shut⟩, rfl, rfl, fun a b ne => ?_, fun l => ?_⟩
  · simp only [against, serve_seq, result_seq, d, Option.bind_some, result_plays wire f hself rd e, serve_pure]
    rfl
  · dsimp only
    split_ifs with x y
    · subst x; exact sentBy_at (Control.parties b).1.symm ne _ _
    · subst y; exact sentBy_at hi ne _ _
    · obtain rfl := peer_of i b c hi x y
      exact sentBy_at (Control.parties _).1.symm ne _ _
  · simp only [if_neg hi, if_true, γ, if_pos (by omega : n = 1)]
variable (w) in
/-- The earlier run: the honest run with other draws for party `i`. -/
def earlier (i : Party) (v : Draws κ) : Setup G κ (Yb × Wire.Link L) :=
  { w with coins := update w.coins i (v.2.1 i), fresh := update w.fresh i (v.1 i) }
omit [Fintype Yb] [Nonempty Yb] in
theorem earlier_second {i h : Party} (lt : h < i) (v : Draws κ) : (earlier w i v).second h = w.second h := by
  have b : (earlier w i v).cts h = w.cts h := by
    unfold Setup.cts
    refine List.map_congr_left fun j hj => ?_
    have : j < h := by simpa using hj
    simp only [Setup.enc, Setup.ek, earlier, update_of_ne lt.ne, update_of_ne (this.trans lt).ne]
  unfold Setup.second; rw [b]
/-- The end of the replay under a constant digest. Party `i` of run 1 and the adversary's two states have followed the honest
run. The other honest party's instance of run 0 was opened after round 1, and heard the broadcasts of the earlier run. -/
theorem replayed_ends {δ : Str64} (hD : ∀ ρ hs, result w.g (dg ρ hs) = some δ) {i : Party} (hi : i ≠ c) (lt : third i c < i)
    {P} (e : Walks w P 10 0 (start w)) {v₀ v₁ : Draws κ}
    (h₀ : v₀.1 (third i c) = w.fresh (third i c) ∧ v₀.2.1 (third i c) = w.coins (third i c))
    (h₁ : v₁.1 i = w.fresh i ∧ v₁.2.1 i = w.coins i) :
    ∃ S S₀ r₀ r, result w.g ((replayed c C nm Mac w.F w.expandA i w.roles (w.fresh c) (w.coins c)).serve
      (hostOn c C nm Mac w.F w.expandA dg new) [⟨started w.roles v₀, blank w.roles⟩, ⟨started w.roles v₁, blank w.roles⟩]) =
      some ((S.1 c, S.1 (third i c)), [openAt r₀ (third i c), r]) ∧ P S ∧ Inst c w (fun _ _ => δ) 0 10 S r i ∧
      (r.note.opened = fun _ => false) ∧ Inst c (earlier w i v₀) (fun _ _ => δ) 0 2 S₀ r₀ (third i c) ∧
      Fine (earlier w i v₀) 2 S₀ ∧ ∀ j, (S₀.1 j).kept = none := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  have a (j : Party) (hj : j ≠ i) : (earlier w i v₀).fresh j = w.fresh j ∧ (earlier w i v₀).coins j = w.coins j :=
    ⟨update_of_ne hj _ _, update_of_ne hj _ _⟩
  obtain ⟨S₀, s, u, d, h, ea, -, f, kp⟩ := carry_rounds (c := c) (C := C) (nm := nm) (Mac := Mac) (new := new)
    (w := earlier w i v₀) (D := fun _ _ => δ) (K := fun _ => 0) hD (by omega : 2 ≤ 10)
    (walks_two.also (J := fun n S => n ≤ 2 → ∀ j, (S.1 j).kept = none) (fun n S S' k f e l j =>
      (post_early _ _ _ (by rw [(f j).1]; omega) _ _ (ok_of_ev (e j))).1.trans (k (by omega) j)) fine_start fun _ _ => rfl)
    (fun j hj => ⟨_, rfl, inst_start (by
      by_cases x : j = i
      · subst x; simp [earlier]
      · rw [(a j x).1, (a j x).2, peer_of i j c hi hj x]; exact h₀) _⟩) (shut_start w.roles v₀ v₁)
  rw [(a c hi.symm).1, (a c hi.symm).2] at d
  obtain ⟨r₀, e₀, i₀⟩ := h.inst _ n₁
  obtain rfl : s = [r₀, ⟨started w.roles v₁, blank w.roles⟩] := by
    have := h.rest 1 (by simp)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h.len
    exact congrArg₂ (fun x y => [x, y]) (Option.some.inj e₀) (Option.some.inj this)
  obtain ⟨S, s, u', d', ⟨⟨r, rfl, j, sh⟩, own, other, -⟩, -, hP⟩ := against_rounds (C := C) (nm := nm) (Mac := Mac) (new := new)
    (D := fun _ _ => δ) (r₀ := openAt r₀ (third i c)) hD hi e
    ⟨(i₀.heard le_rfl).2.1, (i₀.heard le_rfl).2.2.trans (earlier_second lt v₀)⟩ (inst_start h₁ 0) rfl
  refine ⟨S, S₀, r₀, r, ?_, hP, j, sh, i₀, f, kp le_rfl⟩
  have op : result w.g ((asks (.opens 0 (third i c))).serve (hostOn c C nm Mac w.F w.expandA dg new)
      [r₀, ⟨started w.roles v₁, blank w.roles⟩]) = some (some (r₀.run.party (third i c), w.coins (third i c)),
        [openAt r₀ (third i c), ⟨started w.roles v₁, blank w.roles⟩]) := by
    simp only [asks, outerCall, serve_call, hostOn, List.getElem?_cons_zero, if_neg n₁, i₀.coins, (a _ n₂).2]
    rfl
  have fr : (r₀.run.party (third i c)).fresh = w.fresh (third i c) := by rw [i₀.party, ea.1, (a _ n₂).1]
  simp only [replayed, serve_seq, result_seq]
  refine (congrArg (Option.bind · _) d).trans ?_
  simp only [Option.bind_some, op, Option.getD_some, fr, d', serve_pure, own, other]
  rfl
omit [Fintype Yb] [Nonempty Yb] in
/-- The opened instance heard another fresh string of party `i`. -/
theorem apart {i : Party} {v : Draws κ} {S S₀ r₀ r} (j₀ : Inst c (earlier w i v) D 0 2 S₀ r₀ (third i c))
    (j : Inst c w D 0 10 S r i) (ne : w.fresh i ≠ v.1 i) : (openAt r₀ (third i c)).note.heard (third i c) ≠ r.note.heard i :=
  fun x => ne ((congrArg (fun hs => (hs i).1) ((j₀.heard le_rfl).1.symm.trans (x.trans (j.heard (by omega)).1))).symm.trans
    (update_self ..))
theorem replay_wins (hw : w.Good) {δ : Str64} (hD : ∀ ρ hs, result w.g (dg ρ hs) = some δ) {i : Party} (hi : i ≠ c)
    (lt : third i c < i) {v₀ v₁ : Draws κ}
    (h₀ : v₀.1 (third i c) = w.fresh (third i c) ∧ v₀.2.1 (third i c) = w.coins (third i c))
    (h₁ : v₁.1 i = w.fresh i ∧ v₁.2.1 i = w.coins i) (ne : v₁.1 i ≠ v₀.1 i) :
    ∃ y s, result w.g ((replay c C nm Mac w.F w.expandA i w.roles (w.fresh c) (w.coins c)).serve
      (hostOn c C nm Mac w.F w.expandA dg new) [⟨started w.roles v₀, blank w.roles⟩, ⟨started w.roles v₁, blank w.roles⟩]) =
      some (y, s) ∧ Wins c y (s.map Run.note) ∧ Unbound c (s.map Run.note) ∧ Collides (s.map Run.note) := by
  obtain ⟨S, S₀, r₀, r, d, ha, j, sh, j₀, -⟩ := replayed_ends (C := C) (nm := nm) (Mac := Mac) (new := new) hD hi lt
    (walks_of_leads (leads hw)) h₀ h₁
  have apart := apart j₀ j (h₁.1 ▸ ne)
  have np : ¬ Paired c ([openAt r₀ (third i c), r].map Run.note) 1 i 0 := by
    rintro ⟨_, _, ⟨⟩, ⟨⟩, -, -, -, x⟩
    exact apart x
  refine ⟨((1, i), Agree w.expandA S.1), _, ?_, ⟨ha, r.note, rfl, by simp [j.passed], by simp [sh], fun a n' p x => ?_⟩,
    ⟨1, i, r.note, 0, rfl, j.passed, fun x => np ((x 0).2 rfl)⟩, (openAt r₀ (third i c)).note, by simp, r.note, by simp,
    third i c, i, δ, (j₀.heard le_rfl).2.1, (j.heard (by omega)).2.1, fun x => apart (Prod.mk.inj x).2⟩
  · simp only [replay, serve_seq, result_seq, d, Option.bind_some, serve_pure,
      result_share (s := [openAt r₀ (third i c), r]) (k := 1) hi rfl, j.party]
    refine congrArg (fun o => some (((1, i), AgreeShares w.expandA o), _)) (funext fun p => ?_)
    split_ifs with x y
    exacts [x ▸ rfl, y ▸ rfl, peer_of i p c hi x y ▸ rfl]
  · rcases a with _ | _ | _
    · exact absurd p np
    · obtain rfl := Option.some.inj x
      simp [sh]
    · cases x

/-! ## From fixed answers to chances -/

omit [Fintype Yb] [Nonempty Yb] in
/-- A first part with one result on the answers `g`, then a part that leaves `P`. -/
theorem support_then {Q β : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R α} {f : α → Prog Q R β} {a : α} {P : β → Prop}
    (e : result g p = some a) (h : Leaves P (f a)) : ∀ y ∈ (fixed g (p >>= f)).support, P y := by
  rw [fixed_seq, fixed_of_result _ _ e, PMF.pure_bind]
  generalize f a = q at h
  induction q with
  | ret b => exact fun y hy => (PMF.mem_support_pure_iff _ _).1 hy ▸ h
  | draw l k ih => exact fun y hy => let ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; ih b (h b) y hb
  | ask x k ih => exact ih _ (h _)
omit [Fintype Yb] [Nonempty Yb] in
theorem mean_mix {V : Type} [Fintype V] [Nonempty V] (a c : Party) (φ : (Party → V) → ℝ≥0∞) :
    (mean (unif V) fun x => mean (unif (Party → V)) fun v₀ => mean (unif (Party → V)) fun v₁ =>
      φ (update (update v₁ a (v₀ a)) c x)) = mean (unif (Party → V)) φ := by
  rw [← mean_update c φ]
  refine congrArg _ (funext fun x => ?_)
  rw [← mean_update a fun v => φ (update v c x)]
  exact mean_entry a fun y => mean (unif (Party → V)) fun v => φ (update (update v a y) c x)
variable (c C nm Mac dg) in
/-- The event `E` holds but for failures of ML-KEM and a relation `T` of chance at most `ε` between two fresh strings, if it holds
on all answers when the corrupt party's draws, those of party `a` in run 0 and the others of run 1 form an honest run. -/
theorem chance_ge (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (ρ : Roles) (a i : Party)
    (rest : Str32 → (Party → κ.Coins) → Adversary G κ Yb α) (E : α → List (Note κ) → Prop) (T : Str32 → Str32 → Prop) {ε : ℝ≥0∞}
    (hε : ε ≠ ⊤) (hT : ∀ x, mean (unif Str32) (fun y => ind (T y x)) ≤ ε)
    (h : ∀ g f cs (v₀ v₁ : Draws κ), Setup.Good ⟨F, expandA, g, update (update v₁.2.1 a (v₀.2.1 a)) c cs,
        update (update v₁.1 a (v₀.1 a)) c f, ρ⟩ → ¬ T (v₁.1 i) (v₀.1 i) →
      ∀ y ∈ (fixed g ((rest f cs).serve (hostOn c C nm Mac F expandA dg fun _ => draws)
        [⟨started ρ v₀, blank ρ⟩, ⟨started ρ v₁, blank ρ⟩])).support, E y.1 (y.2.map Run.note)) :
    1 - 3 * κ.fails - ε.toReal ≤ chance c C nm Mac F expandA dg E (twoRuns ρ rest) := by
  rw [chance_eq]
  generalize hq : (_ <$> Prog.serve _ (twoRuns ρ rest) [] : OProg G κ Prop) = q
  have bad : (Env.random Call.law).law (Not <$> q) True ≤
      3 * mean (unif (κ.Coins × κ.Coins)) (fun c => ind (Fails κ c)) + ε := by
    refine le_trans ?_ (add_le_add_left (mean_bad κ) _)
    rw [← mean_mix a c, ← mean_ind_true, Env.law_map, mean_map]
    have e : q = sample (unif Str32) >>= fun f => sample (unif (Party → κ.Coins)) >>= fun cs =>
        sample (unif (Party → Str32)) >>= fun f₀ => sample (unif (Party → Party → κ.Coins)) >>= fun c₀ =>
        sample (unif Str32) >>= fun k₀ => sample (unif (Party → Str32)) >>= fun f₁ =>
        sample (unif (Party → Party → κ.Coins)) >>= fun c₁ => sample (unif Str32) >>= fun k₁ =>
          (fun y => E y.1 (y.2.map Run.note)) <$> (rest f cs).serve (hostOn c C nm Mac F expandA dg fun _ => draws)
            [⟨started ρ (f₀, c₀, k₀), blank ρ⟩, ⟨started ρ (f₁, c₁, k₁), blank ρ⟩] := hq.symm
    simp only [e, Env.law_sample_seq, mean_bind, ← mean_add_const]
    refine mean_le _ fun f _ => mean_mono _ fun cs _ => mean_le _ fun f₀ _ => mean_mono _ fun c₀ _ => mean_le _ fun k₀ _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun c₁ _ => le_trans ?_ (add_le_add_right ((mean_entry i _).trans_le (hT (f₀ i))) _)
    rw [← mean_const (unif (Party → Str32)) (ind _), ← mean_add]
    refine mean_mono _ fun f₁ _ => mean_le _ fun k₁ _ => mean_le _ fun P hP => (ind_mono fun hn => ?_).trans (ind_or_le _ _)
    by_contra hg
    rw [Env.law_random] at hP
    obtain ⟨g, -, hP⟩ := lazy_support _ _ _ hP
    rw [← bind_pure_comp, fixed_seq] at hP
    obtain ⟨y, hy, hP⟩ := (PMF.mem_support_bind_iff _ _ _).1 hP
    refine hn (((PMF.mem_support_pure_iff _ _).1 hP).symm ▸ h g f cs (f₀, c₀, k₀) (f₁, c₁, k₁) (fun i j hij => ?_)
      (fun x => hg (.inr x)) y hy)
    exact not_not.1 fun hne => hg (.inl ⟨i, j, hij, hne⟩)
  have b := toReal_le_add (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) hε bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at b
  have b' := (Env.random Call.law).pr_not q
  have : (Env.random Call.law).Pr (Not <$> q) ≤ 3 * κ.fails + ε.toReal := b
  linarith

/-! ## The witness and the control -/

/-- **A crossed pair completes.** Let the digest be a random oracle or any fixed function. The adversary plays the corrupt party
as the protocol says, with the receiver's own digest as the digest that it sends, and pairs party `c + 1` of run 0 with party
`c + 2` of run 1. Then both keep shares that agree with its own, the pair is clean and `Wins` holds for the first instance, but
with a chance of three times ML-KEM's rate of failure. -/
def CrossedCompletes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (ρ : Roles), (dg = byOracle ∨ ∃ f, dg = byFunction f) →
    1 - 3 * κ.fails ≤ chance c C nm Mac F expandA dg (fun y N => Wins c y N ∧ Clean c N (pair c 0 1))
      (twoRuns ρ (cross c C nm Mac F expandA ρ))
/-- **The control: with a constant digest a replay breaks the key.** Let `i` be the higher honest party. The adversary opens the
lower honest party's instance of run 0 after round 1, and replays its two broadcasts to party `i` of run 1. That instance passes
its check, no opened instance is paired with it, and it keeps a share of a key of which the adversary's own two states hold all
three pieces. So `Wins`, `Unbound` and `Collides` all hold, but with a chance of three times ML-KEM's rate of failure and
`2^-256`. -/
def ReplayWins : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c i : Party)
    (δ : Str64) (ρ : Roles), i ≠ c → third i c < i →
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ chance c C nm Mac F expandA (byFunction fun _ _ => δ)
      (fun y N => Wins c y N ∧ Unbound c N ∧ Collides N) (twoRuns (κ := κ) ρ (replay c C nm Mac F expandA i ρ))
theorem crossed : CrossedCompletes := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg ρ hd
  obtain ⟨h1, h2, h21, -⟩ := Control.parties c
  refine le_trans (by simp) (chance_ge c C nm Mac dg F expandA ρ (c + 1) c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ y hy => ?_)
  obtain ⟨D, hD⟩ : ∃ D : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, result g (dg ρ hs) = some (D ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  obtain ⟨y', s, e, h⟩ := cross_wins (c := c) (C := C) (nm := nm) (Mac := Mac) (new := fun _ => draws) hw hD (v₀ := v₀) (v₁ := v₁)
    (by simp [h1]) (by simp [h2, h21])
  simp only [update_self] at e
  rw [fixed_of_result _ _ e] at hy
  exact (PMF.mem_support_pure_iff _ _).1 hy ▸ h
theorem replayWins : ReplayWins := by
  intro G κ Yb _ _ L C nm Mac F expandA c i δ ρ hi lt
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  refine le_trans (by simp) (chance_ge c C nm Mac _ F expandA ρ (third i c) i _ _ Eq (ε := (2 ^ 256)⁻¹) (by simp)
    (fun x => by rw [mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat])
    fun g f cs v₀ v₁ hw ne y hy => ?_)
  obtain ⟨y', s, e, h⟩ := replay_wins (C := C) (nm := nm) (Mac := Mac) (new := fun _ => draws) (dg := byFunction fun _ _ => δ) hw
    (fun _ _ => rfl) hi lt (v₀ := v₀) (v₁ := v₁) (by simp [n₁]) (by simp [hi, n₂.symm]) ne
  simp only [update_self] at e
  rw [fixed_of_result _ _ e] at hy
  exact (PMF.mem_support_pure_iff _ _).1 hy ▸ h
end Nunatak.Engine.Keygen.Bind.Witness
