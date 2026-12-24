import Nilas.Proof.Fits
import Nilas.Witness.Honest
/-! # Nilas's game through its host, and controls on the steps

The witnesses here play the game's own `host`: its guards, its log of approvals and `Corrupt`. The controls are stated on
the steps of `Nilas.Statement.Game`, not on numbers alone. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function FitsProof

/-- **Control:** in the last row a run with an empty ledger and at least six other Reveals with no answer never replies to
an Answer, under any fixed hash functions and any request: the ledger's reserve for open Reveals alone exceeds the
budget. -/
theorem reserve_refuses_answer : ∀ w ∈ rows.getLast?, ∀ (T : ℕ) {IK : Type} (O : Oracles IK (rowParams w T).b)
    (a : Rho × Mat) (r : Run IK (rowParams w T).b) (n : ℕ) (ops : List Seed) (x : Result IK (rowParams w T).b (Vec 5 ℤ)),
    r.ledger = 0 → 6 ≤ r.count - r.answered - 1 → Gives O (answer (rowParams w T) a n ops r) x → ¬ x.1.isOk := by
  intro w hw T IK O a r n ops x hl h6 hx
  have hB : w.B = 13600 := (by unfold rows; decide : ∀ v ∈ rows.getLast?, v.B = 13600) w hw
  refine gives_of (Q := fun x : Result IK (rowParams w T).b (Vec 5 ℤ) => ¬ x.1.isOk) ?_ hx
  unfold answer
  split
  · split_ifs
    all_goals first
      | (refine leaves_pure' ?_; exact not_ok' _ _)
      | (refine leaves_any _ _ fun got => ?_
         split_ifs
         all_goals first
           | (refine leaves_pure' ?_; exact not_ok' _ _)
           | (refine leaves_bind _ _ (challengeOf_ball _ hashH _ _) fun y hy => ?_
              split_ifs with hf
              all_goals first
                | (refine leaves_pure' ?_; exact not_ok' _ _)
                | (exfalso
                   have := hf 0
                   simp only [hl, Pi.zero_apply, zero_add] at this
                   change 2402 * 2 ^ 32 * (r.count - r.answered - 1) + _ ≤ w.B * 2 ^ 32 at this
                   rw [hB] at this
                   omega)))
  · refine leaves_pure' ?_; exact not_ok' _ _

/-! ## Control: the own-digest test at Open -/
section
variable {IK : Type} (P : Params) (a : Rho × Mat)
/-- Open with its test of the party's own digest left out. -/
def openLax (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 6 Fq) (terms : Terms) (r : Run IK P.b) :
    Code IK P.b (Result IK P.b Seed) :=
  if r.opened.isSome then pure (.error .state, r)
  else if ¬ (SignerSet P.T r.L S r.i ∧ ds.length = P.T) then pure (.error .signerSet, r)
  else if ¬ (terms.notBefore ≤ terms.notAfter ∧ terms.notAfter ≤ r.L.last ∧ terms.free.length ≤ 255) then
    pure (.error .terms, r)
  else do
    let kid ← G (.key r.h S ds salt terms)
    let g ← G (.turn kid)
    pure (.ok r.op, { r with opened := some ⟨S, ds, salt, sum, terms, kid, g⟩ })
end
/-- The requests of the attack on a run without the own-digest test: both places take the adversary's own openings (0), and
the sum is chosen so that the key comes out as `t`. They are built from the committee's hash `h` and `t` alone, and read
nothing secret of the run. -/
def laxRequests (P : Params) {IK : Type} (O : Oracles IK P.b) (h : Dig) (t : Vec 6 Fq) :
    List ℕ × List Dig × Salt × Vec 6 Fq × Terms × List Seed :=
  let S : List ℕ := [1, 2]
  let ops : List Seed := [0, 0]
  let got : List (Dig × Vec 6 Fq) := (S.zip ops).map fun x => O (.share h x.1 x.2)
  let ds : List Dig := got.map (·.1)
  let terms : Terms := ⟨0, 0, []⟩
  let g : Fin 128 → ZMod 512 := O (.turn (O (.key h S ds 0 terms)))
  (S, ds, 0, t + turned g (got.map (·.2)), terms, ops)
/-- **Control:** without the test of its own digest at Open, a party's key carries none of its share. For any fixed hash
functions and any vector `t*`, the requests `laxRequests`, built from the committee's hash and `t*` alone, pass Open and
Finish at a fresh run at place 1 of a committee of two with threshold 2, and make its key vector `t*`, one whose secret the
adversary may know. -/
theorem ownDigestNeeded (P : Params) {IK : Type} (O : Oracles IK P.b) (a : Rho × Mat) (h : Dig) (t : Vec 6 Fq) (hT : P.T = 2)
    (r : Run IK P.b) (hh : r.h = h) (hn : r.L.n = 2) (hi : r.i = 1) (ho : r.opened = none) (hk : r.key = none) :
    let x := laxRequests P O h t
    ∃ r₁ m, Gives O (openLax P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 r) (.ok r.op, r₁) ∧
      Gives O (finish P a x.2.2.2.2.2 r₁) (.ok m, { r₁ with key := some t }) := by
  subst hh
  intro x
  let S : List ℕ := [1, 2]
  let ops : List Seed := [0, 0]
  let got : List (Dig × Vec 6 Fq) := (S.zip ops).map fun x => O (.share r.h x.1 x.2)
  let ds : List Dig := got.map (·.1)
  let terms : Terms := ⟨0, 0, []⟩
  let kid : Dig := O (.key r.h S ds 0 terms)
  let g : Fin 128 → ZMod 512 := O (.turn kid)
  let sum : Vec 6 Fq := t + turned g (got.map (·.2))
  let r₁ : Run IK P.b := { r with opened := some ⟨S, ds, 0, sum, terms, kid, g⟩ }
  have hss : SignerSet P.T r.L S r.i := by
    refine ⟨by simp [S, hT], by simp [S], fun j hj => ?_, by simp [S, hi]⟩
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> omega
  have h1 : Gives O (openLax P S ds 0 sum terms r) (.ok r.op, r₁) := by
    rw [Gives, openLax, if_neg (by simp [ho]), if_neg (not_not.2 ⟨hss, by simp [ds, got, S, ops, hT]⟩),
      if_neg (not_not.2 ⟨le_rfl, Nat.zero_le _, by simp [terms]⟩)]
    rfl
  exact ⟨r₁, _, h1, finish_passes P O a (r := r₁) (o := ⟨S, ds, 0, sum, terms, kid, g⟩) (ops := ops) (got := got) (t := t)
    rfl (by simp [r₁, hk]) (by simp [ops, hT]) rfl rfl (by simp only [sum]; abel)⟩
/-- The same requests are refused by the real Open, unless the adversary's digest at place 1 is the run's own. -/
theorem ownDigestRefuses (P : Params) {IK : Type} (O : Oracles IK P.b) (h : Dig) (t : Vec 6 Fq) (r : Run IK P.b)
    (hi : r.i = 1) (ho : r.opened = none) (hs : SignerSet P.T r.L [1, 2] r.i ∧ (laxRequests P O h t).2.1.length = P.T)
    (hd : (O (.share h 1 0)).1 ≠ r.cm) :
    let x := laxRequests P O h t
    Gives O («open» P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 r) (.error .ownCommitment, r) := by
  intro x
  have hs' : ¬¬(SignerSet P.T r.L x.1 r.i ∧ x.2.1.length = P.T) := not_not.2 hs
  have hd' : x.2.1[r.place x.1]? ≠ some r.cm := by simp [x, laxRequests, Run.place, hi, hd]
  rw [Gives, «open», if_neg (by simp [ho]), if_neg hs', if_pos hd']
  rfl

/-! ## Witness: a whole run through the host -/
section HostRun
open Witness
variable (P : Params) (O : Oracles Unit P.b) (a : Rho × Mat)
/-- Two parties' keys under the scheme that takes every vouch. -/
def keys2 : List (lax.PK × lax.SK) := [((), ()), ((), ())]
/-- What a move can lead to from the state `g`, under fixed hash functions, with each identity key signing with its own key. -/
def Reach (g : State P lax) (x : Move P lax) (y : x.Reply × State P lax) : Prop :=
  y ∈ (fixed O ((host P lax a x g).via (signing P lax keys2))).support
theorem lift_signing {α : Type} (c : Code Unit P.b α) : (lift P lax c).via (signing P lax keys2) = c := by
  unfold lift
  rw [via_via]
  exact (congrArg (fun h => c.via h) (funext fun x => via_call _ _)).trans (via_self c)
theorem onRun_fixed {α : Type} (ℓ : ℕ) (g : State P lax) (f : Run Unit P.b → Code Unit P.b (Result Unit P.b α)) (r : Run Unit P.b)
    (y : Result Unit P.b α) (hr : g.runs ℓ = some r) (hc : r.p ∉ g.corrupt) (hg : Gives O (f r) y) :
    fixed O ((onRun P lax ℓ g f).via (signing P lax keys2)) = PMF.pure (y.1, { g with runs := update g.runs ℓ (some y.2) }) := by
  simp only [onRun, hr, if_neg hc, via_bind, fixed_bind, via_pure, fixed_pure]
  rw [lift_signing, show fixed O (f r) = PMF.pure y from hg, PMF.pure_bind]

theorem mem_unif {β : Type} [Fintype β] [Nonempty β] (b : β) : b ∈ (unif β).support := by simp [unif]
theorem reach_offer (g : State P lax) (p : ℕ) (L : Committee Unit) (i : ℕ) (s : Pair) (op : Seed)
    (x : Run Unit P.b × Dig × Vec 6 Fq) (hk : g.keys[p]? = some ((), ())) (hc : p ∉ g.corrupt) (hL : L.Ok) (ht : L.t = P.T)
    (hi : L.key i = some ()) (hs : s ∈ P.share.support) (hx : Gives O (offer P a p L i s op) x) :
    Reach P O a g (.offer p L i) (.ok x.2, { g with runs := update g.runs g.next (some x.1), next := g.next + 1 }) := by
  unfold Reach
  simp only [host, hk]
  rw [if_pos ⟨hc, hL, ht, hi⟩]
  simp only [via_bind, via_sample, via_pure, fixed_bind, fixed_sample, fixed_pure]
  rw [PMF.mem_support_bind_iff]
  refine ⟨s, hs, ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨op, mem_unif op, ?_⟩
  rw [lift_signing, show fixed O (offer P a p L i s op) = PMF.pure x from hx, PMF.pure_bind]
  simp
theorem reach_open (g : State P lax) (ℓ : ℕ) (r : Run Unit P.b) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 6 Fq)
    (terms : Terms) (y : Result Unit P.b Seed) (hr : g.runs ℓ = some r) (hc : r.p ∉ g.corrupt)
    (hg : Gives O («open» P S ds salt sum terms r) y) :
    Reach P O a g (.open ℓ S ds salt sum terms) (y.1, { g with runs := update g.runs ℓ (some y.2) }) := by
  unfold Reach
  simp only [host]
  rw [onRun_fixed P O ℓ g _ r y hr hc hg]
  simp
theorem reach_answer (g : State P lax) (ℓ n : ℕ) (r : Run Unit P.b) (ops : List Seed) (y : Result Unit P.b (Vec 5 ℤ))
    (hr : g.runs ℓ = some r) (hc : r.p ∉ g.corrupt) (hg : Gives O (answer P a n ops r) y) :
    Reach P O a g (.answer ℓ n ops) (y.1, { g with runs := update g.runs ℓ (some y.2) }) := by
  unfold Reach
  simp only [host]
  rw [onRun_fixed P O ℓ g _ r y hr hc hg]
  simp
theorem reach_finish (g : State P lax) (ℓ : ℕ) (r : Run Unit P.b) (ops : List Seed) (m : Bytes) (r' : Run Unit P.b)
    (hr : g.runs ℓ = some r) (hc : r.p ∉ g.corrupt) (hp : r.p < 2) (hg : Gives O (finish P a ops r) (.ok m, r')) :
    Reach P O a g (.finish ℓ ops) (.ok (), { g with runs := update g.runs ℓ (some r') }) := by
  unfold Reach
  simp only [host, via_bind, fixed_bind]
  rw [onRun_fixed P O ℓ g _ r _ hr hc hg, PMF.pure_bind]
  simp only [hr, Option.elim]
  have : (keys2 : List (lax.PK × lax.SK))[r.p]? = some ((), ()) := by
    interval_cases h : r.p <;> rfl
  simp only [signBy, via_bind, via_call, signing, this, onH, fixed_bind]
  simp [fixed_pure]
theorem reach_commit (g : State P lax) (ℓ : ℕ) (r : Run Unit P.b) (y : Pair) (op : Seed) (z : Result Unit P.b (Dig × Pad P.b))
    (hr : g.runs ℓ = some r) (hc : r.p ∉ g.corrupt) (hy : y ∈ P.nonce.support) (hg : Gives O (commit P a y op r) z) :
    Reach P O a g (.commit ℓ) (z.1, { g with runs := update g.runs ℓ (some z.2) }) := by
  unfold Reach
  simp only [host, via_bind, via_sample, fixed_bind, fixed_sample]
  rw [PMF.mem_support_bind_iff]
  refine ⟨y, hy, ?_⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨op, mem_unif op, ?_⟩
  rw [onRun_fixed P O ℓ g _ r z hr hc hg]
  simp
theorem reach_reveal (g : State P lax) (ℓ n : ℕ) (r : Run Unit P.b) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes)
    (op : Seed) (r' : Run Unit P.b) (v : Vouch) (hr : g.runs ℓ = some r) (hc : r.p ∉ g.corrupt)
    (hg : Gives O (reveal P a n salt ds sum ctx M r) (.ok op, r')) (hv : Run.vouch (P := P) (I := lax) a r' = some v) :
    Reach P O a g (.reveal ℓ n salt ds sum ctx M)
      (.ok op, { g with runs := update g.runs ℓ (some r'), log := (r.p, v, formatted ctx M) :: g.log }) := by
  unfold Reach
  simp only [host, via_bind, fixed_bind]
  rw [onRun_fixed P O ℓ g _ r _ hr hc hg, PMF.pure_bind]
  simp only [hv, hr, update_self, Option.bind_eq_bind, Option.bind_some, Option.elim]
  simp [fixed_pure]
theorem reach_corrupt (g : State P lax) (p : ℕ) (hk : g.keys[p]? = some ((), ())) :
    Reach P O a g (.corrupt p) (some ((), (List.range g.next).filterMap fun ℓ => (g.runs ℓ).filter (·.p = p)),
      { g with corrupt := p :: g.corrupt }) := by
  unfold Reach
  simp only [host, hk, via_pure]
  simp [fixed_pure]

theorem commit_keeps (r : Run Unit P.b) (y : Pair) (op : Seed) :
    Leaves (fun x : Result Unit P.b (Dig × Pad P.b) => x.2.opened = r.opened ∧ x.2.key = r.key) (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact leaves_any _ _ fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem reveal_keeps (r : Run Unit P.b) (n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) :
    Leaves (fun x : Result Unit P.b Seed => x.2.opened = r.opened ∧ x.2.key = r.key) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · split_ifs
    all_goals first | exact ⟨rfl, rfl⟩ | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem vouch_some (r : Run Unit P.b) (o : Opened) (t : Vec 6 Fq) (ho : r.opened = some o) (hk : r.key = some t) :
    ∃ v, Run.vouch (P := P) (I := lax) a r = some v := ⟨⟨r.h, o.S, PK.of a t, o.terms⟩, by simp [Run.vouch, ho, hk]⟩

/-- A run of moves from a state: each move leads from the state that the one before it left. -/
def Runs : State P lax → List (Σ x : Move P lax, x.Reply × State P lax) → Prop
  | _, [] => True
  | g, ⟨x, y⟩ :: l => Reach P O a g x y ∧ Runs y.2 l
end HostRun
/-- A reply that counts as a success: a request that went through, or a corruption that showed the party's state. -/
def Move.Passed {P : Params} {I : SigScheme Bytes fun _ => Out} : (x : Move P I) → x.Reply → Prop
  | .point _, _ => True | .offer .., r => r.isOk | .open .., r => r.isOk | .commit _, r => r.isOk
  | .finish .., r => r.isOk | .reveal .., r => r.isOk | .answer .., r => r.isOk | .other .., r => r.isSome
  | .corrupt _, r => r.isSome
/-- The kind of a move, for naming the steps of a run. -/
def Move.kind {P : Params} {I : SigScheme Bytes fun _ => Out} : Move P I → ℕ
  | .point _ => 0 | .offer .. => 1 | .open .. => 2 | .commit _ => 3 | .finish .. => 4 | .reveal .. => 5 | .answer .. => 6
  | .other .. => 7 | .corrupt _ => 8
/-- A committee of two places and threshold 2, and the game's first state with two parties. -/
def twoOfTwo : Committee Unit := ⟨2, 2, 0, [(), ()]⟩
def startTwo (P : Params) : State P Witness.lax := ⟨keys2, [], fun _ => none, 0, []⟩

theorem finish_keeps_p {P : Params} (a : Rho × Mat) (r : Run Unit P.b) (ops : List Seed) :
    Leaves (fun x : Result Unit P.b Bytes => x.2.p = r.p) (finish P a ops r) := by
  unfold finish
  split
  · split_ifs
    · exact rfl
    · exact leaves_any _ _ fun _ => by split_ifs <;> rfl
  · exact rfl
theorem commit_keeps_p {P : Params} (a : Rho × Mat) (r : Run Unit P.b) (y : Pair) (op : Seed) :
    Leaves (fun x : Result Unit P.b (Dig × Pad P.b) => x.2.p = r.p) (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact leaves_any _ _ fun _ => rfl
    · exact rfl
  · exact rfl
set_option maxRecDepth 10000 in
theorem reveal_keeps_p {P : Params} (a : Rho × Mat) (r : Run Unit P.b) (n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b)
    (ctx M : Bytes) : Leaves (fun x : Result Unit P.b Seed => x.2.p = r.p) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · split_ifs
    all_goals first | exact rfl | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => rfl
  · exact rfl
theorem answer_keeps_p {P : Params} (a : Rho × Mat) (r : Run Unit P.b) (n : ℕ) (ops : List Seed) :
    Leaves (fun x : Result Unit P.b (Vec 5 ℤ) => x.2.p = r.p) (answer P a n ops r) := by
  unfold answer
  split
  · split_ifs
    all_goals first
      | exact rfl
      | (refine leaves_any _ _ fun got => ?_
         split_ifs
         all_goals first
           | exact rfl
           | (refine leaves_any _ _ fun x => ?_
              split_ifs <;> rfl))
  · exact rfl

theorem open_keeps_p {P : Params} (r : Run Unit P.b) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 6 Fq) (terms : Terms) :
    Leaves (fun x : Result Unit P.b Seed => x.2.p = r.p) («open» P S ds salt sum terms r) := by
  unfold «open»
  split_ifs
  all_goals first | exact rfl | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => rfl

/-- **Witness: a whole run through the game's host.** Two parties hold the two places of a committee of threshold 2, under
the identity scheme that takes every vouch. Under any fixed hash functions, some requests and draws make both parties' Offers, Opens, Finishes, Commits, Reveals and Answers go through the game's own host, as the
coordinator's steps ask, so every guard passes: party 0 runs run 0 and party 1 runs run 1. The log then holds one approval for
each Reveal, and a corruption of party 0 shows its one run. A row's budget of at least 2,402 units lets each party answer its first session. -/
def HostRun : Prop := ∀ (P : Params) (O : Oracles Unit P.b) (a : Rho × Mat), P.T = 2 → 0 < P.cap → 2402 ≤ P.B →
  ∃ (l : List (Σ x : Move P Witness.lax, x.Reply × State P Witness.lax)) (S : List ℕ) (ds : List Dig) (salt : Salt)
    (sum : Vec 6 Fq) (terms : Terms) (ops : List Seed) (salt' : Salt) (ds' : List Dig) (sum' : Pad P.b) (ops' : List Seed)
    (r : Run Unit P.b) (g : State P Witness.lax),
    Runs P O a (startTwo P) l ∧ (∀ e ∈ l, Move.Passed e.1 e.2.1) ∧
    l.map (·.1) = [.offer 0 twoOfTwo 1, .offer 1 twoOfTwo 2, .open 0 S ds salt sum terms, .open 1 S ds salt sum terms,
      .finish 0 ops, .finish 1 ops, .commit 0, .commit 1, .reveal 0 0 salt' ds' sum' [] [], .reveal 1 0 salt' ds' sum' [] [],
      .answer 0 0 ops', .answer 1 0 ops', .corrupt 0] ∧
    l.getLast? = some ⟨.corrupt 0, (some ((), [r]), g)⟩ ∧ r.p = 0 ∧ g.log.length = 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem hostRun : HostRun := by
  intro P O a hT hcap hB
  obtain ⟨s0, hs0⟩ := P.share.support_nonempty
  obtain ⟨y0, hy0⟩ := P.nonce.support_nonempty
  let L := twoOfTwo
  let S : List ℕ := [1, 2]
  let who : ℕ → ℕ := fun i => i - 1
  let s : ℕ → Pair := fun _ => s0
  let y : ℕ → Pair := fun _ => y0
  let op : ℕ → Seed := fun _ => 0
  let terms : Terms := ⟨0, 0, []⟩
  let X (i : ℕ) : Dig × Vec 6 Fq := O (.share (O (.list L)) i (op i))
  let r₀ (i : ℕ) : Run Unit P.b :=
    ⟨who i, L, O (.list L), i, s i, op i, (X i).1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  let offers (i : ℕ) : Dig × Vec 6 Fq := ((X i).1, Common.image a.2 (s i) + (X i).2)
  have h₀ : ∀ i ∈ S, Gives O (offer P a (who i) L i (s i) (op i)) (r₀ i, offers i) := fun _ _ => rfl
  obtain ⟨o, ds, sum, k, r₁, r₂, h1, h2, h3, h4, hkS, -, hl, -, -⟩ :=
    honestKey _ P O a L S who s op 0 terms r₀ offers (by simp [S, hT]) (by simp [Rising, S, L, twoOfTwo])
      (by simp [Terms.Fit, terms, L, twoOfTwo]) h₀
  obtain ⟨cm, e, ds', sum', q, r₃, r₄, r₅, h5, h6, h7, h8, h9, -, -, -⟩ :=
    honestSession _ P O a k s y op 0 [] [] r₂ (by rw [hkS]; simp [S, hT]) (by rw [hkS]; simp [S]) (by simp) fun i hi => by
      rw [hkS] at hi
      obtain ⟨-, hh, e1, e2, e3, -⟩ := h4 i hi
      exact ⟨hh, e1 ▸ hcap, e2 ▸ hcap, by omega⟩

  have hS1 : (1 : ℕ) ∈ S := by simp [S]
  have hS2 : (2 : ℕ) ∈ S := by simp [S]
  have hk1 : (1 : ℕ) ∈ k.S := hkS ▸ hS1
  have hk2 : (2 : ℕ) ∈ k.S := hkS ▸ hS2
  -- the parties of the runs after Open
  have hp1 : (r₁ 1).p = 0 := (gives_of (open_keeps_p (r₀ 1) S ds 0 sum terms) (h2 1 hS1))
  have hp2 : (r₁ 2).p = 1 := (gives_of (open_keeps_p (r₀ 2) S ds 0 sum terms) (h2 2 hS2))
  -- the runs after Reveal hold their key and opening, so they have a vouch
  have hv : ∀ i ∈ S, ∃ v, Run.vouch (P := P) (I := Witness.lax) a (r₄ i) = some v := fun i hi => by
    obtain ⟨-, -, hkey, o', ho', -⟩ := (h4 i hi).2.1
    have c1 := gives_of (commit_keeps P a (r₂ i) (y i) (op i)) (h5 i (hkS ▸ hi))
    have c2 := gives_of (reveal_keeps P a (r₃ i) _ 0 ds' sum' [] []) (h7 i (hkS ▸ hi))
    exact vouch_some P a (r₄ i) o' k.t (by rw [c2.1, c1.1]; exact ho') (by rw [c2.2, c1.2]; exact hkey)
  obtain ⟨v1, hv1⟩ := hv 1 hS1
  obtain ⟨v2, hv2⟩ := hv 2 hS2
  -- the challenge fits an empty ledger
  have hq : ∃ o, q.c = sampleInBall o := by
    simp only [Session.answer] at h8
    split_ifs at h8
    split at h8
    · cases h8
    · cases h8; exact ⟨_, by dsimp only⟩
  obtain ⟨oq, hoq⟩ := hq
  have hfit : ∀ i ∈ S, ∀ ζ, (r₂ i).ledger ζ + worst * ((r₂ i).count - (r₂ i).answered) + charge q.c ζ ≤ P.B * 2 ^ 32 :=
    fun i hi ζ => by
      obtain ⟨-, -, -, e2, e3, e4⟩ := h4 i hi
      rw [e2, e3, e4, hoq]
      have := (chargeBounds oq ζ).2
      have : worst ≤ P.B * 2 ^ 32 := by unfold worst; exact Nat.mul_le_mul_right _ hB
      simp only [Pi.zero_apply, zero_add, Nat.sub_self, mul_zero]
      omega
  have ha1 := h9 (1, 0) (by rw [hkS]; simp [S])
  have ha2 := h9 (2, 1) (by rw [hkS]; simp [S])
  simp only at ha1 ha2
  rw [if_pos (hfit 1 hS1)] at ha1
  rw [if_pos (hfit 2 hS2)] at ha2
  -- the states
  let g0 := startTwo P
  let g1 : State P Witness.lax := { g0 with runs := update g0.runs g0.next (some (r₀ 1)), next := g0.next + 1 }
  let g2 : State P Witness.lax := { g1 with runs := update g1.runs g1.next (some (r₀ 2)), next := g1.next + 1 }
  let g3 : State P Witness.lax := { g2 with runs := update g2.runs 0 (some (r₁ 1)) }
  let g4 : State P Witness.lax := { g3 with runs := update g3.runs 1 (some (r₁ 2)) }
  let g5 : State P Witness.lax := { g4 with runs := update g4.runs 0 (some (r₂ 1)) }
  let g6 : State P Witness.lax := { g5 with runs := update g5.runs 1 (some (r₂ 2)) }
  let g7 : State P Witness.lax := { g6 with runs := update g6.runs 0 (some (r₃ 1)) }
  let g8 : State P Witness.lax := { g7 with runs := update g7.runs 1 (some (r₃ 2)) }
  let g9 : State P Witness.lax := { g8 with runs := update g8.runs 0 (some (r₄ 1)), log := ((r₃ 1).p, v1, formatted [] []) :: g8.log }
  let g10 : State P Witness.lax := { g9 with runs := update g9.runs 1 (some (r₄ 2)), log := ((r₃ 2).p, v2, formatted [] []) :: g9.log }
  let g11 : State P Witness.lax := { g10 with runs := update g10.runs 0 (some (r₅ 1)) }
  let g12 : State P Witness.lax := { g11 with runs := update g11.runs 1 (some (r₅ 2)) }
  let g13 : State P Witness.lax := { g12 with corrupt := 0 :: g12.corrupt }
  let z1 := response q.g (O (Point.turn k.kid)) q.c (y 1) (s 1) 0
  let z2 := response q.g (O (Point.turn k.kid)) q.c (y 2) (s 2) 1
  let runs0 := (List.range g12.next).filterMap fun ℓ => (g12.runs ℓ).filter (·.p = 0)
  let l : List (Σ x : Move P Witness.lax, x.Reply × State P Witness.lax) := [
    ⟨.offer 0 L 1, (.ok (offers 1), g1)⟩, ⟨.offer 1 L 2, (.ok (offers 2), g2)⟩,
    ⟨.open 0 S ds 0 sum terms, (.ok (op 1), g3)⟩, ⟨.open 1 S ds 0 sum terms, (.ok (op 2), g4)⟩,
    ⟨.finish 0 (S.map op), (.ok (), g5)⟩, ⟨.finish 1 (S.map op), (.ok (), g6)⟩,
    ⟨.commit 0, (.ok (cm 1), g7)⟩, ⟨.commit 1, (.ok (cm 2), g8)⟩,
    ⟨.reveal 0 0 0 ds' sum' [] [], (.ok (op 1), g9)⟩, ⟨.reveal 1 0 0 ds' sum' [] [], (.ok (op 2), g10)⟩,
    ⟨.answer 0 0 (k.S.map op), (.ok z1, g11)⟩, ⟨.answer 1 0 (k.S.map op), (.ok z2, g12)⟩,
    ⟨.corrupt 0, (some ((), runs0), g13)⟩]
  have q1 : (r₅ 1).p = 0 := by
    have e2 := gives_of (finish_keeps_p a (r₁ 1) (S.map op)) (h4 1 hS1).1
    have e3 := gives_of (commit_keeps_p a (r₂ 1) (y 1) (op 1)) (h5 1 hk1)
    have e4 := gives_of (reveal_keeps_p a (r₃ 1) _ 0 ds' sum' [] []) (h7 1 hk1)
    have e5 := gives_of (answer_keeps_p a (r₄ 1) _ (k.S.map op)) ha1.1
    rw [e5, e4, e3, e2, hp1]
  have q2 : (r₅ 2).p = 1 := by
    have e2 := gives_of (finish_keeps_p a (r₁ 2) (S.map op)) (h4 2 hS2).1
    have e3 := gives_of (commit_keeps_p a (r₂ 2) (y 2) (op 2)) (h5 2 hk2)
    have e4 := gives_of (reveal_keeps_p a (r₃ 2) _ 0 ds' sum' [] []) (h7 2 hk2)
    have e5 := gives_of (answer_keeps_p a (r₄ 2) _ (k.S.map op)) ha2.1
    rw [e5, e4, e3, e2, hp2]
  have hruns0 : runs0 = [r₅ 1] := by
    simp [runs0, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0, startTwo, List.range_succ, q1, q2, Option.filter]
  refine ⟨l, S, ds, 0, sum, terms, S.map op, 0, ds', sum', k.S.map op, r₅ 1, g13, ?_, ?_, rfl, by rw [← hruns0]; rfl, q1, ?_⟩
  · have m1 : (r₂ 1).made = 0 := (h4 1 hS1).2.2.1
    have m2 : (r₂ 2).made = 0 := (h4 2 hS2).2.2.1
    have hL : L.Ok := by simp [Committee.Ok, L, twoOfTwo]
    have ht : L.t = P.T := by simp [L, twoOfTwo, hT]
    have hnil : ∀ p : ℕ, p ∉ ([] : List ℕ) := fun _ => List.not_mem_nil
    have cons : ∀ {g : State P Witness.lax} {x : Move P Witness.lax} {y : x.Reply × State P Witness.lax}
        {l' : List (Σ x : Move P Witness.lax, x.Reply × State P Witness.lax)},
        Reach P O a g x y → Runs P O a y.2 l' → Runs P O a g (⟨x, y⟩ :: l') := fun h1 h2 => ⟨h1, h2⟩
    refine cons (reach_offer P O a g0 0 L 1 (s 1) (op 1) (r₀ 1, offers 1) rfl (hnil 0) hL ht
      (by simp [L, twoOfTwo, Committee.key]) hs0 (h₀ 1 hS1)) ?_
    refine cons (reach_offer P O a g1 1 L 2 (s 2) (op 2) (r₀ 2, offers 2) rfl (hnil 1) hL ht
      (by simp [L, twoOfTwo, Committee.key]) hs0 (h₀ 2 hS2)) ?_
    refine cons (reach_open P O a g2 0 (r₀ 1) S ds 0 sum terms _ (by simp [g2, g1, g0, startTwo]) (hnil _) (h2 1 hS1)) ?_
    refine cons (reach_open P O a g3 1 (r₀ 2) S ds 0 sum terms _ (by simp [g3, g2, g1, g0, startTwo]) (hnil _) (h2 2 hS2)) ?_
    refine cons (reach_finish P O a g4 0 (r₁ 1) (S.map op) _ (r₂ 1) (by simp [g4, g3]) (hnil _) (by rw [hp1]; omega)
      (h4 1 hS1).1) ?_
    refine cons (reach_finish P O a g5 1 (r₁ 2) (S.map op) _ (r₂ 2) (by simp [g5, g4]) (hnil _) (by rw [hp2]; omega)
      (h4 2 hS2).1) ?_
    refine cons (reach_commit P O a g6 0 (r₂ 1) (y 1) (op 1) _ (by simp [g6, g5]) (hnil _) hy0 (h5 1 hk1)) ?_
    refine cons (reach_commit P O a g7 1 (r₂ 2) (y 2) (op 2) _ (by simp [g7, g6]) (hnil _) hy0 (h5 2 hk2)) ?_
    refine cons (reach_reveal P O a g8 0 0 (r₃ 1) 0 ds' sum' [] [] (op 1) (r₄ 1) v1 (by simp [g8, g7]) (hnil _)
      (m1 ▸ h7 1 hk1) hv1) ?_
    refine cons (reach_reveal P O a g9 1 0 (r₃ 2) 0 ds' sum' [] [] (op 2) (r₄ 2) v2 (by simp [g9, g8]) (hnil _)
      (m2 ▸ h7 2 hk2) hv2) ?_
    refine cons (reach_answer P O a g10 0 0 (r₄ 1) (k.S.map op) _ (by simp [g10, g9]) (hnil _) (m1 ▸ ha1.1)) ?_
    refine cons (reach_answer P O a g11 1 0 (r₄ 2) (k.S.map op) _ (by simp [g11, g10]) (hnil _) (m2 ▸ ha2.1)) ?_
    exact cons (reach_corrupt P O a g12 0 rfl) trivial
  · intro x hx
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
end Nilas
