import GyreHelped.Witness.Play
import Common.Tools.Calls
import Common.Tools.Encoding
/-! # The signing layer's game reaches a signature

This file plays the game of the signing layer itself (`GyreHelped.Layer.game`), with its key generation, its hand-off and
its forger, to a signature that the stock verifier accepts.

**The forger** (`follower`) follows the protocol. It names any set of at most `T - 1` corrupt holders with their keys, and hands
one nonce off to any `T` signers, with any shares named for the corrupt signers and the coordinator. It plays the coordinator
with true replies, and it computes the corrupt signers' messages from the key shares that the game showed it. After round 3 it
reads each signer's seed from the sum of its lock, removes `G` at the seeds from the sum of the packed mask, and outputs the
signature that it assembles. These choices, the opened value `D` and the message are fixed before the key is drawn (`Plan`).

**The run.** The game's result is one proposition: the verifier accepts the output, and the message is not signed. An honest
run signs its message, so it is no win (`no_win`). To speak of the verifier's verdict alone, `play` repeats the game word for
word and leaves its last line open, and `game_eq_play` shows by unfolding that the game is `play` with that line.

**What is shown**, for every hash, ExpandA, lock field, count `N < q` of holders and threshold `T`:
* `follows`: the game with this forger is one attempt of `GyreHelped.attempt` under a fresh key. Once the hand-off has drawn
  the nonce, the dither and the masks, the outcome is the attempt's on every path, whatever polynomials, keys, shares, pads,
  seeds and values of `G` the game draws (`rounds_sure`).
* `signs_rate` and `signs`: so the verifier accepts the output exactly as often as one attempt passes, which is a positive
  chance. `signs_most_corrupt` meets the premises with `T - 1` of the `T` signers corrupt, for every `1 ≤ T ≤ N`.
* `wins_on_collision`: under a hash that gives two messages one `μ`, such as a constant one (`wins_constant`), the same
  signature beside the other message wins `Layer.game` as it stands, as often as one attempt passes.

**Controls.** The stock verifier rejects the blank signature that the forger outputs after a rejected attempt, under every
hash, key and message (`blank_rejected`), so an accepted output comes from the run. The size of the chance (about 0.18,
measured in the rows accept of `benchmarks/designs/gyre-helped.md` and computed in `code/calc/gyre/helped.py`) is no claim here: the positive chance rests on the one passing draw of
`GyreHelped.Witness.Attempt`. -/
noncomputable section
namespace GyreHelped.Witness.LayerGame
open Classical Function Common
open Finset hiding image
open GyreHelped.Layer
open LowerBounds.Exact (fixedHash)
open Gyre.Online (law_bind law_draw law_pure cOf ctOf muOf passOut_valid accepts_fixed)

/-! ## A forger that follows the protocol -/

/-- What the forger fixes before the run: the corrupt holders with their keys and the seeds of their round 3, the opened
value `D`, the signers, the shares that it names for the corrupt signers and for the coordinator, and the message. -/
structure Plan (L : LockField) (N : ℕ) where
  (C : Finset (Fin N)) (keys : Fin N → Fin L.ℓ → L.F) (seeds : Fin N → L.F)
  (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N) (msg : Bytes)

/-- A program that asks the parties of the signing layer. -/
abbrev Net (L : LockField) (N : ℕ) := Prog (Empty ⊕ Ask L N) (Two (fun _ : Empty => Unit) Ask.Reply)

section Follow
variable {L : LockField} {N : ℕ}
/-- Takes a message from each holder of a list in turn and adds it to `acc`. It gives up at the first holder that sends
nothing. -/
def gather {Γ : Type} [Add Γ] (send : Fin N → Net L N (Option Γ)) : List (Fin N) → Γ → Net L N (Option Γ)
  | [], acc => pure (some acc)
  | j :: l, acc => send j >>= fun r => r.elim (pure none) fun a => gather send l (acc + a)
/-- A call of `G`. -/
def callG (d3 : D3) (j : Fin N) (g : L.F) : Net L N (Fin 640 → Fq) := .ask (.inr (.oracle d3 j g)) .ret

variable (π : Plan L N) (A : Mat) (t : Vec 6 Fq) (held : Fin N → KeyShare L N)
/-- Round 1 of signer `j`: an honest signer is asked, and for a corrupt one the forger sends its named share of `Ē`. -/
def send1 (j : Fin N) : Net L N (Option (Fin 308 → Fq)) :=
  if j ∈ π.C then pure (some (π.named j).2.2.1) else .ask (.inr (.round1 0 j π.msg)) .ret
/-- Round 2 of signer `j` on the reply `e` and its challenge `c`: for a corrupt signer the forger computes the message from
the named shares and the key share that the game showed it. -/
def send2 (c : Fin 256 → ℤ) (e : Fin 308 → Fq) (j : Fin N) : Net L N (Option (Vec 5 Fq × Vec 6 Fq)) :=
  if j ∈ π.C then
    let w := weight π.S j • (held j).1
    pure (some ((π.named j).1 + 8 • scale c w, (π.named j).2.1 + 16 • A.app (scale c w)))
  else .ask (.inr (.round2 0 j e)) .ret
/-- Round 3 of signer `j` on the replies `e`, `psi` and `psi'`: for a corrupt signer the forger runs the public test,
calls `G` at the signer's seed, and forms its locks with the key that it named. -/
def send3 (c : Fin 256 → ℤ) (e : Fin 308 → Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (j : Fin N) :
    Net L N (Option (Third L N)) :=
  if j ∈ π.C then
    if Passes π.d t c (highOfPacked π.d e, psi, psi') then do
      let G ← callG (0, π.msg, e, psi, psi') j (π.seeds j)
      pure (some ((π.named j).2.2.2.1 + G,
        lockOf L π.S j (π.named j) (held j) (π.keys j) (π.seeds j) c t (L.pack (e, psi, psi'))))
    else pure none
  else .ask (.inr (.round3 0 j psi psi')) .ret
/-- The three rounds of an honest coordinator, after the hand-off. It adds each round's messages to its own share and
replies with the true sum. After round 3 it reads each signer's seed from the sum of its lock, calls `G` there, removes
these values from the sum of the packed mask, and forms the signature. -/
def rounds (H : Bytes → Out) (mu : Bytes) : Net L N (Option Sig) := do
  let all := π.S.toList
  (← gather (send1 π) all π.coord.2.2.1).elim (pure none) fun e => do
  let w1 := highOfPacked π.d e
  let c := cOf H mu w1
  (← gather (send2 π A held c e) all (π.coord.1, π.coord.2.1)).elim (pure none) fun p => do
  let psi' := p.2 - 16 • scale c t
  (← gather (send3 π t held c e p.1 psi') all π.coord.2.2.2).elim (pure none) fun th => do
  (← gather (fun i => some <$> callG (0, π.msg, e, p.1, psi') i (th.2 i)) all 0).elim (pure none) fun G =>
  pure (some (signatureOf A t (ctOf H mu w1) c (w1, p.1, psi') (th.1 - G)))
/-- What the forger outputs when the run gives no signature. The stock verifier rejects it (`blank_rejected`). -/
def blank : Sig := ⟨[], 0, fun _ => false⟩
end Follow

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat) {L : LockField} {N : ℕ}
/-- The forger that follows the protocol. It names the corrupt holders of the plan and their keys, hands off one nonce, plays
the coordinator and the corrupt signers as the protocol says on the plan's message, and outputs the signature that the run
gives beside the message `out`. -/
def follower (π : Plan L N) (out : Bytes) : Forger H expandA L N where
  σ := (Rho × Mat) × Vec 6 Fq
  first pk := pure ((π.C, π.keys), pk)
  rest pk held := (.ask (.inr (.handoff π.d π.S π.named π.coord)) fun _ =>
    (fun o => (out, o.getD blank)) <$>
      rounds π pk.1.2 pk.2 (fun j => (held j).getD 0) H (muOf H (.of pk.1 pk.2) π.msg) : Net L N (Bytes × Sig))

/-- The run of `Layer.game`, word for word, with its last line left open: `judge` is given the public key, the forger's
output and the set of signed messages. -/
def play (T : ℕ) (B : Forger H expandA L N) (judge : PK → Bytes × Sig → (Bytes → Prop) → (W H expandA).Prog Prop) :
    (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s
  let ((C, named), x) ← B.first (a, t)
  if T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin N → Fin L.ℓ → L.F))
    let K : Fin N → Fin L.ℓ → L.F := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin N → Fin (T - 1) → Fin 256 → L.F))
    let key : Fin N → KeyShare L N := fun j => (shamir (modq s.1) c1 j, fun i => shamir (sigma L a.2 s (K i)) (cσ i) j)
    let ((m, σ), st) ← (B.rest x fun j => if j ∈ C then some (key j) else none).serve
      (parties (fun y => call y) H L T a.2 s (PK.of a t) C K key) State.empty
    judge (PK.of a t) (m, σ) (st.Signed C)
/-- **The game is its run, judged by its last line**: the verifier accepts the output, and its message is not signed. -/
theorem game_eq_play (T : ℕ) (B : Forger H expandA L N) :
    game H expandA T B = play H expandA T B (fun pk out signed => do
      pure ((← accepts (W H expandA).hash 55 pk out.1 out.2) ∧ ¬ signed out.1)) := rfl
/-- One attempt on `msg` after the opened value `d`, under a fresh key: `judge` is given the public key and the attempt's
signature, if it passes. -/
def single (d : Vec 6 Fq) (msg : Bytes) (judge : PK → Option Sig → (W H expandA).Prog Prop) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  let pk := PK.of a (image a.2 s)
  let r ← attempt (W H expandA).hash a.2 s d (← digest (W H expandA).hash pk msg)
  judge pk r.2
end Game

/-! ## Every path -/

section Paths
variable {α β : Type}
/-- Every path of draws inside their supports ends in `P`. -/
def Sure (P : α → Prop) : Closed α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Sure P (k b)
  | .ask x _ => x.elim
theorem sure_mono {P P' : α → Prop} (h : ∀ a, P a → P' a) (p : Closed α) (hp : Sure P p) : Sure P' p := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact x.elim
theorem sure_bind {P : α → Prop} {P' : β → Prop} {p : Closed α} {f : α → Closed β} (hp : Sure P p)
    (hf : ∀ a, P a → Sure P' (f a)) : Sure P' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact x.elim
/-- If every path of `p` ends where `k` goes on as `m`, then `p` followed by `k` has the law of `m`. -/
theorem law_bind_sure {p : Closed α} {k : α → Closed β} {m : Closed β} (hp : Sure (fun a => k a = m) p) :
    LowerBounds.Exact.law (p.bind k) = LowerBounds.Exact.law m := by
  induction p with
  | ret a => exact congrArg _ hp
  | draw p k' ih =>
    refine (law_draw _ _).trans ?_
    exact (bind_congr_support _ fun b hb => ih b (hp b hb)).trans (PMF.bind_const _ _)
  | ask x k ih => exact x.elim
theorem sure_seq {Q σ : Type} {R : Q → Type} {P : α × σ → Prop} {P' : β × σ → Prop}
    {h : (x : Q) → σ → Closed (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {s : σ} (hp : Sure P (p.serve h s))
    (hf : ∀ a s', P (a, s') → Sure P' ((f a).serve h s')) : Sure P' ((p >>= f).serve h s) := by
  rw [serve_seq]
  exact sure_bind hp fun r hr => hf r.1 r.2 hr
theorem sure_ask {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Closed (R x × σ)) (x : Q) {P : R x × σ → Prop} {s : σ}
    (hp : Sure P (h x s)) : Sure P ((Prog.ask x .ret).serve h s) :=
  sure_bind hp fun _ hr => hr
end Paths

/-! ## Pads and values of `G` -/

section Pads
variable {N : ℕ} {K Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ]
/-- The pads of the signers `D` under the digest `k` sum to `x`: none is drawn yet and no member of `P` is in `D`, or they
are drawn, vanish off `P` and sum to zero over `P`. -/
def Padded (P : Finset (Fin N)) (tab : K → Option (Fin N → Γ)) (k : K) (D : Finset (Fin N)) (x : Γ) : Prop :=
  (tab k = none ∧ x = 0 ∧ ∀ j ∈ D, j ∉ P) ∨ ∃ p, tab k = some p ∧ p ∈ zeroSum Γ P ∧ x = ∑ j ∈ D, p j
omit [Fintype Γ] [Nonempty Γ] in
theorem padded_start (P : Finset (Fin N)) (k : K) : Padded (Γ := Γ) P (fun _ => none) k ∅ 0 :=
  .inl ⟨rfl, rfl, by simp⟩
omit [Fintype Γ] [Nonempty Γ] in
theorem Padded.skip {P D : Finset (Fin N)} {tab : K → Option (Fin N → Γ)} {k : K} {x : Γ} (h : Padded P tab k D x) {j : Fin N}
    (hP : j ∉ P) (hD : j ∉ D) : Padded P tab k (insert j D) x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨p, h1, h2, h3⟩
  · exact .inl ⟨h1, h2, fun i hi => by rcases mem_insert.1 hi with rfl | hi; exacts [hP, h3 i hi]⟩
  · exact .inr ⟨p, h1, h2, by rw [sum_insert hD, h2.1 j hP, zero_add, h3]⟩
omit [Fintype Γ] [Nonempty Γ] in
theorem Padded.zero {P D : Finset (Fin N)} {tab : K → Option (Fin N → Γ)} {k : K} {x : Γ} (h : Padded P tab k D x)
    (hD : P ⊆ D) : x = 0 := by
  rcases h with ⟨-, h2, -⟩ | ⟨p, -, h2, h3⟩
  · exact h2
  · rw [h3, ← sum_subset hD fun j _ hj => h2.1 j hj, h2.2]
theorem Padded.step {P D : Finset (Fin N)} {tab : K → Option (Fin N → Γ)} {k : K} {x : Γ} (h : Padded P tab k D x) {j : Fin N}
    (hP : j ∈ P) (hD : j ∉ D) : Sure (fun r => Padded P r.2 k (insert j D) (x + r.1 j)) (padAt P tab k : Closed _) := by
  unfold padAt
  rcases h with ⟨h1, h2, h3⟩ | ⟨p, h1, h2, h3⟩
  · rw [h1]
    intro p hp
    have hz : p ∈ zeroSum Γ P := (mem_support_fill ⟨j, hP⟩).1 hp
    refine .inr ⟨p, by simp, hz, ?_⟩
    rw [sum_insert hD, h2, sum_eq_zero fun i hi => hz.1 i (h3 i hi), add_comm]
  · rw [h1]
    exact .inr ⟨p, h1, h2, by rw [sum_insert hD, h3, add_comm]⟩
/-- A call of `G` leaves its value in the table and keeps the table's other values. -/
theorem oracle_sure (tab : K → Option (Fin 640 → Fq)) (k : K) :
    Sure (fun r => r.2 k = some r.1 ∧ ∀ k' v, tab k' = some v → r.2 k' = some v) (oracleAt tab k : Closed _) := by
  unfold oracleAt
  cases h : tab k with
  | some v => exact ⟨h, fun _ _ h => h⟩
  | none =>
    intro v _
    refine ⟨by simp, fun k' v' h' => ?_⟩
    have : k' ≠ k := fun e => by rw [e, h] at h'; cases h'
    simpa [this] using h'
end Pads

/-! ## The rounds, on every path -/

section Gather
variable {L : LockField} {N : ℕ} {Γ σ : Type} [Add Γ]
theorem sure_gather_list {h : (x : Empty ⊕ Ask L N) → σ → Closed (Two (fun _ : Empty => Unit) Ask.Reply x × σ)}
    {send : Fin N → Net L N (Option Γ)} {S : Finset (Fin N)} {J : Finset (Fin N) → Γ → σ → Prop}
    (step : ∀ D acc st j, j ∈ S → j ∉ D → J D acc st →
      Sure (fun r => ∃ a, r.1 = some a ∧ J (insert j D) (acc + a) r.2) ((send j).serve h st))
    (l : List (Fin N)) (hl : l.Nodup) (hS : ∀ j ∈ l, j ∈ S) (D : Finset (Fin N)) (acc : Γ) (st : σ) (hD : ∀ j ∈ l, j ∉ D)
    (h0 : J D acc st) : Sure (fun r => ∃ a, r.1 = some a ∧ J (D ∪ l.toFinset) a r.2) ((gather send l acc).serve h st) := by
  induction l generalizing D acc st with
  | nil => exact ⟨acc, rfl, by simpa using h0⟩
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    refine sure_seq (step D acc st j (hS j List.mem_cons_self) (hD j List.mem_cons_self) h0) ?_
    rintro _ st' ⟨a, rfl, ha⟩
    have := ih hl (fun i hi => hS i (List.mem_cons_of_mem _ hi)) (insert j D) (acc + a) st' (fun i hi => by
      rw [mem_insert, not_or]
      exact ⟨fun e => hj (e ▸ hi), hD i (List.mem_cons_of_mem _ hi)⟩) ha
    rwa [insert_union, ← union_insert, ← List.toFinset_cons] at this
/-- A round over all of `S`: if each signer's message keeps `J`, the round ends with `J` for all of `S`. -/
theorem sure_gather {h : (x : Empty ⊕ Ask L N) → σ → Closed (Two (fun _ : Empty => Unit) Ask.Reply x × σ)}
    {send : Fin N → Net L N (Option Γ)} {S : Finset (Fin N)} (J : Finset (Fin N) → Γ → σ → Prop)
    (step : ∀ D acc st j, j ∈ S → j ∉ D → J D acc st →
      Sure (fun r => ∃ a, r.1 = some a ∧ J (insert j D) (acc + a) r.2) ((send j).serve h st))
    {acc : Γ} {st : σ} (h0 : J ∅ acc st) :
    Sure (fun r => ∃ a, r.1 = some a ∧ J S a r.2) ((gather send S.toList acc).serve h st) := by
  have := sure_gather_list step S.toList S.nodup_toList (fun j hj => mem_toList.1 hj) ∅ acc st (by simp) h0
  rwa [toList_toFinset, empty_union] at this
/-- A round in which every signer sends nothing ends with nothing. -/
theorem sure_gather_none {h : (x : Empty ⊕ Ask L N) → σ → Closed (Two (fun _ : Empty => Unit) Ask.Reply x × σ)}
    {send : Fin N → Net L N (Option Γ)} {S : Finset (Fin N)} (hS : S.Nonempty) {P : σ → Prop} {acc : Γ} {st : σ}
    (step : ∀ j ∈ S, Sure (fun r => r.1 = none ∧ P r.2) ((send j).serve h st)) :
    Sure (fun r => r.1 = none ∧ P r.2) ((gather send S.toList acc).serve h st) := by
  have hm : ∀ j ∈ S.toList, j ∈ S := fun j hj => mem_toList.1 hj
  have hn : S.toList ≠ [] := by simpa using hS.ne_empty
  generalize S.toList = l at hm hn
  obtain ⟨j, l, rfl⟩ := List.exists_cons_of_ne_nil hn
  refine sure_seq (step j (hm j List.mem_cons_self)) ?_
  rintro _ st' ⟨rfl, h⟩
  exact ⟨rfl, h⟩
/-- The calls of a round. -/
theorem calls_gather {o : Empty ⊕ Ask L N → Bool} {send : Fin N → Net L N (Option Γ)} {n : ℕ}
    (h : ∀ j, (send j).Calls o n) (l : List (Fin N)) (acc : Γ) : (gather send l acc).Calls o (l.length * n) := by
  induction l generalizing acc with
  | nil => trivial
  | cons j l ih =>
    refine (h j).bind_le (b := l.length * n) (fun r => ?_) (by rw [List.length_cons]; ring_nf; rfl)
    cases r with
    | none => trivial
    | some a => exact ih _
end Gather

/-- The value `x` at the honest holders of `D`, and none elsewhere. -/
def mark {N : ℕ} {α : Type} (C D : Finset (Fin N)) (x : α) : Fin N → Option α := fun j => if j ∈ D \ C then some x else none
section Mark
variable {N : ℕ} {α : Type} {C D : Finset (Fin N)} {x : α} {j : Fin N}
theorem mark_empty : mark C ∅ x = fun _ => none := by funext j; simp [mark]
theorem mark_of_mem (hD : j ∈ D) (hC : j ∉ C) : mark C D x j = some x := by simp [mark, hD, hC]
theorem mark_of_not_mem (hD : j ∉ D) : mark C D x j = none := by simp [mark, hD]
theorem mark_insert_corrupt (hC : j ∈ C) : mark C (insert j D) x = mark C D x := by
  funext i; by_cases e : i = j <;> simp [mark, e, hC]
theorem mark_insert (hC : j ∉ C) : update (mark C D x) j (some x) = mark C (insert j D) x := by
  funext i; by_cases e : i = j <;> simp [mark, e, hC]
end Mark

theorem regroup {Γ : Type} [AddCommGroup Γ] (a b x y p : Γ) : a + b + x + (y + p) = a + (y + b) + (x + p) := by abel

section Rounds
variable {L : LockField} {N : ℕ} (π : Plan L N) (H : Bytes → Out) (T : ℕ) (A : Mat) (s : Pair) (pk : PK)
  (K : Fin N → Fin L.ℓ → L.F) (key held : Fin N → KeyShare L N) (share : Fin N → Share L N)
/-- The parties of the game, in the world of fixed functions. -/
abbrev host := parties (Q₀ := Empty) (R₀ := fun _ => Unit) (Q := Empty) (R := fun _ => Unit) (fun y => call y) H L T A s pk
  π.C K key
/-- The shares of all signers: those that the forger named, and those that the hand-off drew. -/
def shares : Fin N → Share L N := fun j => if j ∈ π.C then π.named j else share j
/-- The record of the nonce once the honest members of `D₁`, `D₂` and `D₃` have taken rounds 1, 2 and 3. -/
def record (D₁ D₂ D₃ : Finset (Fin N)) (e : Fin 308 → Fq) (v : Vec 5 Fq × Vec 6 Fq) : NonceRec L N :=
  ⟨π.d, π.S, share, mark π.C D₁ π.msg, mark π.C D₂ e, mark π.C D₃ v⟩

/-- Round 1 sums to the coordinator's share plus the signers' shares of `Ē`. -/
theorem round1_sure (acc : Fin 308 → Fq) (e v tb) :
    Sure (fun r => r.1 = some (acc + ∑ j ∈ π.S, (shares π share j).2.2.1) ∧ r.2.nonces = [record π share π.S ∅ ∅ e v] ∧
        (r.2.pads2 = fun _ => none) ∧ r.2.pads3 = fun _ => none)
      ((gather (send1 π) π.S.toList acc).serve (host π H T A s pk K key)
        ⟨[record π share ∅ ∅ ∅ e v], fun _ => none, fun _ => none, fun _ => none, tb⟩) := by
  refine sure_mono ?_ _ (sure_gather (S := π.S) (fun D a (st : State L N) => (∃ x, Padded (π.S \ π.C) st.pads1 (0, π.msg) D x ∧
    a = acc + ∑ j ∈ D, (shares π share j).2.2.1 + x) ∧ st.nonces = [record π share D ∅ ∅ e v] ∧
      (st.pads2 = fun _ => none) ∧ st.pads3 = fun _ => none) ?_ ⟨⟨0, padded_start _ _, by simp⟩, rfl, rfl, rfl⟩)
  · rintro r ⟨a, ha, ⟨x, hx, rfl⟩, h⟩
    rw [hx.zero sdiff_subset, add_zero] at ha
    exact ⟨ha, h⟩
  rintro D a st j hj hD ⟨⟨x, hx, rfl⟩, hn, h2, h3⟩
  unfold send1
  by_cases hC : j ∈ π.C
  · rw [if_pos hC]
    refine ⟨_, rfl, ⟨x, hx.skip (by simp [hC]) hD, ?_⟩, ?_, h2, h3⟩
    · rw [sum_insert hD]; simp only [shares, if_pos hC]; abel
    · simp only [hn, record, mark_insert_corrupt hC]
  · rw [if_neg hC]
    refine sure_ask (host π H T A s pk K key) (.inr (.round1 0 j π.msg)) ?_
    simp only [host, parties, hn, List.getElem?_cons_zero, record, hj, hC, mark_of_not_mem hD, not_false_eq_true, and_self,
      if_true]
    refine sure_bind (hx.step (mem_sdiff.2 ⟨hj, hC⟩) hD) fun r hr => ?_
    refine ⟨_, rfl, ⟨_, hr, ?_⟩, ?_, h2, h3⟩
    · rw [sum_insert hD]; simp only [shares, if_neg hC]; abel
    · simp only [List.set_cons_zero, mark_insert hC]

/-- What signer `j` sends in round 2 at the challenge `c`, before its pad. -/
def part2 (c : Fin 256 → ℤ) (j : Fin N) : Vec 5 Fq × Vec 6 Fq :=
  ((shares π share j).1 + 8 • scale c (weight π.S j • (key j).1),
    (shares π share j).2.1 + 16 • A.app (scale c (weight π.S j • (key j).1)))
/-- Round 2 sums to the coordinator's share plus what the signers send before their pads. -/
theorem round2_sure (hh : ∀ j ∈ π.C, held j = key j) (acc : Vec 5 Fq × Vec 6 Fq) (e v) {st : State L N}
    (hn : st.nonces = [record π share π.S ∅ ∅ e v]) (h2 : st.pads2 = fun _ => none) (h3 : st.pads3 = fun _ => none) :
    let c := cOf H (muOf H pk π.msg) (highOfPacked π.d e)
    Sure (fun r => r.1 = some (acc + ∑ j ∈ π.S, part2 π A key share c j) ∧ r.2.nonces = [record π share π.S π.S ∅ e v] ∧
        r.2.pads3 = fun _ => none)
      ((gather (send2 π A held c e) π.S.toList acc).serve (host π H T A s pk K key) st) := by
  intro c
  refine sure_mono ?_ _ (sure_gather (S := π.S) (fun D a (st : State L N) =>
    (∃ x, Padded (π.S \ π.C) st.pads2 (0, π.msg, e) D x ∧ a = acc + ∑ j ∈ D, part2 π A key share c j + x) ∧
      st.nonces = [record π share π.S D ∅ e v] ∧ st.pads3 = fun _ => none) ?_
    ⟨⟨0, h2 ▸ padded_start _ _, by simp⟩, hn, h3⟩)
  · rintro r ⟨a, ha, ⟨x, hx, rfl⟩, h⟩
    rw [hx.zero sdiff_subset, add_zero] at ha
    exact ⟨ha, h⟩
  rintro D a st j hj hD ⟨⟨x, hx, rfl⟩, hn, h3⟩
  unfold send2
  by_cases hC : j ∈ π.C
  · rw [if_pos hC]
    refine ⟨_, rfl, ⟨x, hx.skip (by simp [hC]) hD, ?_⟩, ?_, h3⟩
    · rw [sum_insert hD, hh j hC]; simp only [part2, shares, if_pos hC]; abel
    · simp only [hn, record, mark_insert_corrupt hC]
  · rw [if_neg hC]
    refine sure_ask (host π H T A s pk K key) (.inr (.round2 0 j e)) ?_
    simp only [host, parties, hn, List.getElem?_cons_zero, record, mark_of_mem hj hC, mark_of_not_mem hD, if_true]
    refine sure_bind (P := (· = muOf H pk π.msg)) rfl ?_
    rintro _ rfl
    refine sure_bind (hx.step (mem_sdiff.2 ⟨hj, hC⟩) hD) fun r hr => ?_
    refine ⟨_, rfl, ⟨_, hr, ?_⟩, ?_, h3⟩
    · have e : part2 π A key share c j = ((share j).1 + 8 • scale c (weight π.S j • (key j).1),
          (share j).2.1 + 16 • A.app (scale c (weight π.S j • (key j).1))) := by simp only [part2, shares, if_neg hC]
      rw [sum_insert hD, e]
      exact regroup _ _ _ _ _
    · simp only [List.set_cons_zero, mark_insert hC]

/-- What signer `j` sends in round 3 with the seed `g j` and the value `G j` of `G` there, before its pad. -/
def part3 (c : Fin 256 → ℤ) (v : Fin L.ℓ → L.F) (g : Fin N → L.F) (G : Fin N → Fin 640 → Fq) (j : Fin N) : Third L N :=
  ((shares π share j).2.2.2.1 + G j, lockOf L π.S j (shares π share j) (key j) (K j) (g j) c (image A s) v)
theorem sum_part3_update {D : Finset (Fin N)} {j : Fin N} (hD : j ∉ D) (c v g G) (g' : L.F) (G' : Fin 640 → Fq) :
    ∑ i ∈ insert j D, part3 π A s K key share c v (update g j g') (update G j G') i =
      ((shares π share j).2.2.2.1 + G', lockOf L π.S j (shares π share j) (key j) (K j) g' c (image A s) v) +
        ∑ i ∈ D, part3 π A s K key share c v g G i := by
  rw [sum_insert hD]
  congr 1
  · simp only [part3, update_self]
  · refine sum_congr rfl fun i hi => ?_
    have : i ≠ j := fun e => hD (e ▸ hi)
    simp only [part3, update_of_ne this]
theorem table_update {D : Finset (Fin N)} {j : Fin N} {d3 : D3} {g : Fin N → L.F} {G : Fin N → Fin 640 → Fq}
    {tab tab' : D3 × Fin N × L.F → Option (Fin 640 → Fq)} {g' : L.F} {G' : Fin 640 → Fq}
    (h : ∀ i ∈ D, tab (d3, i, g i) = some (G i)) (h1 : tab' (d3, j, g') = some G')
    (h2 : ∀ k v, tab k = some v → tab' k = some v) :
    ∀ i ∈ insert j D, tab' (d3, i, update g j g' i) = some (update G j G' i) := fun i hi => by
  by_cases e : i = j
  · subst e; simpa using h1
  · simpa [e] using h2 _ _ (h i ((mem_insert.1 hi).resolve_left e))
/-- On replies that pass the public test, round 3 sums to the coordinator's share plus what the signers send before their
pads, for seeds and values of `G` that the table holds. -/
theorem round3_sure (hh : ∀ j ∈ π.C, held j = key j) (hK : ∀ j ∈ π.C, K j = π.keys j) (acc : Third L N) (e psi psi')
    {st : State L N} (hn : st.nonces = [record π share π.S π.S ∅ e (psi, psi')]) (h3 : st.pads3 = fun _ => none) :
    let c := cOf H (muOf H pk π.msg) (highOfPacked π.d e)
    Passes π.d (image A s) c (highOfPacked π.d e, psi, psi') →
    Sure (fun r => ∃ g G, r.1 = some (acc + ∑ j ∈ π.S, part3 π A s K key share c (L.pack (e, psi, psi')) g G j) ∧
        r.2.nonces = [record π share π.S π.S π.S e (psi, psi')] ∧
        ∀ j ∈ π.S, r.2.table ((0, π.msg, e, psi, psi'), j, g j) = some (G j))
      ((gather (send3 π (image A s) held c e psi psi') π.S.toList acc).serve (host π H T A s pk K key) st) := by
  intro c ok
  refine sure_mono ?_ _ (sure_gather (S := π.S) (fun D a (st : State L N) => ∃ g G,
    (∃ x, Padded (π.S \ π.C) st.pads3 (0, π.msg, e, psi, psi') D x ∧
      a = acc + ∑ j ∈ D, part3 π A s K key share c (L.pack (e, psi, psi')) g G j + x) ∧
      st.nonces = [record π share π.S π.S D e (psi, psi')] ∧
      ∀ j ∈ D, st.table ((0, π.msg, e, psi, psi'), j, g j) = some (G j)) ?_
    ⟨0, 0, ⟨0, h3 ▸ padded_start _ _, by simp⟩, hn, by simp⟩)
  · rintro r ⟨a, ha, g, G, ⟨x, hx, rfl⟩, h⟩
    rw [hx.zero sdiff_subset, add_zero] at ha
    exact ⟨g, G, ha, h⟩
  rintro D a st j hj hD ⟨g, G, ⟨x, hx, rfl⟩, hn, ht⟩
  unfold send3
  by_cases hC : j ∈ π.C
  · rw [if_pos hC, if_pos ok]
    refine sure_seq (P := fun r => r.2.nonces = st.nonces ∧ r.2.pads3 = st.pads3 ∧
      r.2.table ((0, π.msg, e, psi, psi'), j, π.seeds j) = some r.1 ∧ ∀ k v, st.table k = some v → r.2.table k = some v)
      (sure_ask (host π H T A s pk K key) (.inr (.oracle (0, π.msg, e, psi, psi') j (π.seeds j))) ?_) ?_
    · exact sure_bind (oracle_sure st.table _) fun r hr => ⟨rfl, rfl, hr⟩
    rintro G' st' ⟨e1, e2, e3, e4⟩
    refine ⟨_, rfl, update g j (π.seeds j), update G j G', ⟨x, e2 ▸ hx.skip (by simp [hC]) hD, ?_⟩, ?_,
      table_update ht e3 e4⟩
    · rw [sum_part3_update π A s K key share hD, hh j hC, hK j hC]; simp only [shares, if_pos hC]; abel
    · rw [show st'.nonces = _ from e1]; simp only [hn, record, mark_insert_corrupt hC]
  · rw [if_neg hC]
    refine sure_ask (host π H T A s pk K key) (.inr (.round3 0 j psi psi')) ?_
    simp only [host, parties, hn, List.getElem?_cons_zero, record, mark_of_mem hj hC, mark_of_not_mem hD, if_true]
    change Sure _ (if Passes π.d (image A s) c (highOfPacked π.d e, psi, psi') then _ else _)
    rw [if_pos ok]
    intro g' _
    change Sure _ (Prog.bind (oracleAt st.table ((0, π.msg, e, psi, psi'), j, g')) _)
    refine sure_bind (oracle_sure st.table _) fun r' hr' => ?_
    refine sure_bind (hx.step (mem_sdiff.2 ⟨hj, hC⟩) hD) fun r hr => ?_
    refine ⟨_, rfl, update g j g', update G j r'.1, ⟨_, hr, ?_⟩, ?_, table_update ht hr'.1 hr'.2⟩
    · rw [sum_part3_update π A s K key share hD]
      simp only [shares, if_neg hC]
      exact regroup _ _ _ _ _
    · simp only [List.set_cons_zero, mark_insert hC]
/-- On replies that fail the public test, no signer sends round 3. -/
theorem round3_fails (hS : π.S.Nonempty) (acc : Third L N) (e psi psi') {st : State L N}
    (hn : st.nonces = [record π share π.S π.S ∅ e (psi, psi')]) :
    let c := cOf H (muOf H pk π.msg) (highOfPacked π.d e)
    ¬ Passes π.d (image A s) c (highOfPacked π.d e, psi, psi') →
    Sure (fun r => r.1 = none ∧ ∃ D, r.2.nonces = [record π share π.S π.S D e (psi, psi')])
      ((gather (send3 π (image A s) held c e psi psi') π.S.toList acc).serve (host π H T A s pk K key) st) := by
  intro c ok
  refine sure_gather_none hS (P := fun st : State L N => ∃ D, st.nonces = [record π share π.S π.S D e (psi, psi')]) fun j hj => ?_
  unfold send3
  by_cases hC : j ∈ π.C
  · rw [if_pos hC, if_neg ok]
    exact ⟨rfl, ∅, hn⟩
  · rw [if_neg hC]
    refine sure_ask (host π H T A s pk K key) (.inr (.round3 0 j psi psi')) ?_
    simp only [host, parties, hn, List.getElem?_cons_zero, record, mark_of_mem hj hC, mark_of_not_mem (notMem_empty j),
      if_true]
    change Sure _ (if Passes π.d (image A s) c (highOfPacked π.d e, psi, psi') then _ else _)
    rw [if_neg ok]
    exact ⟨rfl, insert j ∅, by simp only [List.set_cons_zero, mark_insert hC]⟩
/-- The coordinator's calls of `G` at points that the table holds give their values. -/
theorem calls_sure (d3 : D3) (g : Fin N → L.F) (G : Fin N → Fin 640 → Fq) {st : State L N}
    (ht : ∀ j ∈ π.S, st.table (d3, j, g j) = some (G j)) :
    Sure (fun r => r.1 = some (∑ j ∈ π.S, G j) ∧ r.2 = st)
      ((gather (fun i => some <$> callG d3 i (g i)) π.S.toList 0).serve (host π H T A s pk K key) st) := by
  refine sure_mono ?_ _ (sure_gather (S := π.S) (fun D a (st' : State L N) => a = ∑ j ∈ D, G j ∧ st' = st) ?_ ⟨by simp, rfl⟩)
  · rintro r ⟨a, ha, rfl, h⟩
    exact ⟨ha, h⟩
  rintro D a st' j hj hD ⟨rfl, rfl⟩
  refine sure_bind (P := fun r => r = (G j, st')) ?_ ?_
  · simp only [host, parties, oracleAt, ht j hj]
    rfl
  · rintro _ rfl
    exact ⟨_, rfl, by rw [sum_insert hD, add_comm], rfl⟩
end Rounds

/-! ## The run after the hand-off -/

section Run
variable {L : LockField} {N : ℕ} (π : Plan L N) (H : Bytes → Out) {T : ℕ} (A : Mat) (s : Pair) (pk : PK)
  (K : Fin N → Fin L.ℓ → L.F) (c1 : Fin (T - 1) → Vec 5 Fq) (cσ : Fin N → Fin (T - 1) → Fin 256 → L.F)

/-- Some signer is honest. -/
theorem honest_nonempty (hS : #π.S = T) (hC : #π.C < T) : (π.S \ π.C).Nonempty := by
  rw [sdiff_nonempty]
  exact fun h => by have := card_le_card h; omega
/-- The shares of the signers and of the coordinator sum to the total that the hand-off shares out. -/
theorem sum_shares (hP : (π.S \ π.C).Nonempty) {total : Share L N} {share : Fin N → Share L N}
    (h : share ∈ (fill (π.S \ π.C) (total - (∑ c ∈ π.S ∩ π.C, π.named c) - π.coord)).support) :
    ∑ j ∈ π.S, shares π share j + π.coord = total := by
  have e1 : ∑ j ∈ π.S ∩ π.C, shares π share j = ∑ c ∈ π.S ∩ π.C, π.named c :=
    sum_congr rfl fun j hj => if_pos (mem_inter.1 hj).2
  have e2 : ∑ j ∈ π.S \ π.C, shares π share j = ∑ j ∈ π.S \ π.C, share j :=
    sum_congr rfl fun j hj => if_neg (mem_sdiff.1 hj).2
  rw [← sum_inter_add_sum_sdiff π.S π.C, e1, e2, fill_sum hP h]
  abel
/-- Once every honest signer has taken round 1, the plan's message is signed, and no other. -/
theorem signed_eq (hP : (π.S \ π.C).Nonempty) {st : State L N} {share D₂ D₃ e v}
    (hn : st.nonces = [record π share π.S D₂ D₃ e v]) : st.Signed π.C = (· = π.msg) := by
  funext m
  simp only [State.Signed, hn, List.mem_singleton, exists_eq_left, record, eq_iff_iff]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hP
    have := h j hj
    rw [mark_of_mem (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2] at this
    exact (Option.some.inj this).symm
  · rintro rfl j hj
    exact mark_of_mem (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2

/-- **After the hand-off the outcome is fixed.** Whatever shares, pads, seeds and values of `G` the run draws, the three rounds
end in what the attempt gives on the hand-off's nonce `xi`, dither `u` and masks `e`: its signature if the public test
passes, and nothing otherwise. The plan's message is then signed, and no other. -/
theorem rounds_sure (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) (hK : ∀ j ∈ π.C, K j = π.keys j)
    (held : Fin N → KeyShare L N) (hh : ∀ j ∈ π.C, held j = keyOf L T A s K c1 cσ j) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16))
    {e : Pair} (he : e ∈ maskKey.support) {share : Fin N → Share L N} :
    let x := scaled A xi (image A e) u
    let E := packE (digits π.d (rounded π.d x u))
    let total : Share L N := (xi, x, E, packMask (modq e.1), fun i => dot L (K i) (L.pack (E, xi, x)))
    share ∈ (fill (π.S \ π.C) (total - (∑ c ∈ π.S ∩ π.C, π.named c) - π.coord)).support →
    Sure (fun r => (r.1, r.2.Signed π.C) = ((tryOut H A s π.d (muOf H pk π.msg) e xi u).2, (· = π.msg)))
      ((rounds π A (image A s) held H (muOf H pk π.msg)).serve (host π H T A s pk K (keyOf L T A s K c1 cσ))
        ⟨[⟨π.d, π.S, share, fun _ => none, fun _ => none, fun _ => none⟩], fun _ => none, fun _ => none, fun _ => none,
          fun _ => none⟩) := by
  intro x E total hsh
  have hP := honest_nonempty π hS hC
  have hsum := sum_shares π hP hsh
  have hw : highOfPacked π.d E = rounded π.d x u := highOfPacked_packE _ _
  set c := cOf H (muOf H pk π.msg) (rounded π.d x u) with hc
  set psi := xi + 8 • scale c (modq s.1) with hpsi
  set psi' := x - 16 • scale c (modq s.2) with hpsi'
  have s1 : π.coord.2.2.1 + ∑ j ∈ π.S, (shares π share j).2.2.1 = E := by
    have := congrArg (·.2.2.1) hsum
    simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum] at this
    rw [add_comm]; exact this
  have s2 : (π.coord.1, π.coord.2.1) + ∑ j ∈ π.S, part2 π A (keyOf L T A s K c1 cσ) share c j =
      (psi, psi' + 16 • scale c (image A s)) := by
    have a := congrArg (·.1) hsum
    have b := congrArg (·.2.1) hsum
    simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum] at a b
    have := opens_round2 L T A s K π.S xi x (shares π share) π.coord c1 cσ hN (by omega) hS a b 0 (by simp) c
    simp only [Witness.second, Pi.zero_apply, add_zero] at this
    rw [add_comm]; exact this
  have htag : ∀ i ∈ π.S, ∑ j ∈ π.S, (shares π share j).2.2.2.2 i + π.coord.2.2.2.2 i = dot L (K i) (L.pack (E, xi, x)) :=
    fun i _ => by
      have := congrArg (·.2.2.2.2 i) hsum
      simpa only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] using this
  have hm : ∑ j ∈ π.S, (shares π share j).2.2.2.1 + π.coord.2.2.2.1 = packMask (modq e.1) := by
    have := congrArg (·.2.2.2.1) hsum
    simpa only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum] using this
  have r1 := round1_sure π H T A s pk K (keyOf L T A s K c1 cσ) share π.coord.2.2.1 E (psi, psi') fun _ => none
  rw [s1] at r1
  simp only [record, mark_empty] at r1
  unfold rounds
  refine sure_seq r1 ?_
  rintro _ st ⟨rfl, hn, h2, h3⟩
  have r2 := round2_sure π H T A s pk K (keyOf L T A s K c1 cσ) held share hh (π.coord.1, π.coord.2.1) E (psi, psi')
    (st := st) (by simpa only [record, mark_empty] using hn) h2 h3
  dsimp only [Option.elim] at r2 ⊢
  rw [hw] at r2 ⊢
  rw [← hc, s2] at r2
  refine sure_seq r2 ?_
  rintro _ st ⟨rfl, hn, h3⟩
  dsimp only [Option.elim]
  rw [← hc, add_sub_cancel_right]
  by_cases ok : Passes π.d (image A s) c (rounded π.d x u, psi, psi')
  swap
  · have r3 := round3_fails π H T A s pk K (keyOf L T A s K c1 cσ) held share (hP.mono sdiff_subset) π.coord.2.2.2 E psi psi' hn
    dsimp only at r3
    rw [hw] at r3
    refine sure_seq (r3 ok) ?_
    rintro _ st ⟨rfl, D, hn⟩
    refine Prod.ext ?_ (signed_eq π hP hn)
    have : (tryOut H A s π.d (muOf H pk π.msg) e xi u).2 = none := by
      unfold tryOut; dsimp only; rw [if_neg (by exact ok)]
    exact this.symm
  have r3 := round3_sure π H T A s pk K (keyOf L T A s K c1 cσ) held share hh hK π.coord.2.2.2 E psi psi' hn h3
  dsimp only at r3
  rw [hw] at r3
  refine sure_seq (r3 ok) ?_
  rintro _ st ⟨g, G, rfl, hn, ht⟩
  dsimp only [Option.elim]
  have hl : ∀ i ∈ π.S, (π.coord.2.2.2 +
      ∑ j ∈ π.S, part3 π A s K (keyOf L T A s K c1 cσ) share c (L.pack (E, psi, psi')) g G j).2 i = g i := fun i hi => by
    have := lockSum L N T A s K π.S xi x E (shares π share) π.coord c1 cσ c (L.pack (E, psi, psi')) g hN hS htag i hi
    rw [sub_self, dot_zero, add_zero, add_comm] at this
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    exact this
  refine sure_seq (calls_sure π H T A s pk K (keyOf L T A s K c1 cσ) (0, π.msg, E, psi, psi') _ G (st := st)
    fun j hj => by rw [hl j hj]; exact ht j hj) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Prod.ext ?_ (signed_eq π hP hn)
  have hu : (π.coord.2.2.2 + ∑ j ∈ π.S, part3 π A s K (keyOf L T A s K c1 cσ) share c (L.pack (E, psi, psi')) g G j).1 -
      ∑ j ∈ π.S, G j = packMask (modq e.1) := by
    simp only [Prod.fst_add, Prod.fst_sum, part3, sum_add_distrib]
    rw [← hm]; abel
  have : (tryOut H A s π.d (muOf H pk π.msg) e xi u).2 = some (Gyre.Online.signature A (image A s)
      (ctOf H (muOf H pk π.msg) (rounded π.d x u)) c (rounded π.d x u, psi, psi') e.1) := by
    unfold tryOut; dsimp only; rw [if_pos (by exact ok)]; rfl
  refine Eq.trans ?_ this.symm
  exact congrArg some ((congrArg _ hu).trans (signatureOf_mask _ _ _ _ _ he))
end Run

/-! ## The game -/

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) {L : LockField} {N T : ℕ}

/-- The two games of `follows` have one law. -/
theorem law_play (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) (out : Bytes)
    (judge : PK → Bytes × Sig → (Bytes → Prop) → (W H expandA).Prog Prop) :
    LowerBounds.Exact.law (play H expandA T (follower H expandA π out) judge) =
      LowerBounds.Exact.law (single H expandA π.d π.msg fun pk o => judge pk (out, o.getD blank) (· = π.msg)) := by
  refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (law_bind _ _).symm)
  refine (law_draw Stock.key _).trans ((congrArg _ (funext fun s => ?_)).trans (law_draw Stock.key _).symm)
  change LowerBounds.Exact.law (if T ≤ π.C.card then pure False else _) = _
  refine (congrArg LowerBounds.Exact.law (if_neg (not_le.2 hC))).trans ?_
  refine (law_draw _ _).trans ((congrArg _ (funext fun K₀ => ?_)).trans (PMF.bind_const _ _))
  refine (law_draw _ _).trans ((congrArg _ (funext fun c1 => ?_)).trans (PMF.bind_const _ _))
  refine (law_draw _ _).trans ((congrArg _ (funext fun cσ => ?_)).trans (PMF.bind_const _ _))
  set K : Fin N → Fin L.ℓ → L.F := fun i => if i ∈ π.C then π.keys i else K₀ i with hK
  set pk := PK.of a (image a.2 s) with hpk
  change LowerBounds.Exact.law (((host π H T a.2 s pk K (keyOf L T a.2 s K c1 cσ) (.inr (.handoff π.d π.S π.named π.coord))
      State.empty).bind fun r => Prog.serve (host π H T a.2 s pk K (keyOf L T a.2 s K c1 cσ))
        ((fun o => (out, o.getD blank)) <$> rounds π a.2 (image a.2 s)
          (fun j => (if j ∈ π.C then some (keyOf L T a.2 s K c1 cσ j) else none).getD 0) H (muOf H pk π.msg)) r.2).bind
        fun r => judge pk r.1 (r.2.Signed π.C)) =
    LowerBounds.Exact.law (attempt (fixedHash H) a.2 s π.d (muOf H pk π.msg) >>= fun r =>
      judge pk (out, r.2.getD blank) (· = π.msg))
  refine Eq.trans ?_ (law_bind _ _).symm
  rw [law_attempt]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  simp only [host, parties, hS, ne_eq, not_true_eq_false, if_false]
  refine (law_draw _ _).trans (congrArg _ (funext fun xi => ?_))
  rw [PMF.bind_comm]
  refine (law_draw _ _).trans (congrArg _ (funext fun u => ?_))
  refine (law_draw _ _).trans (bind_congr_support _ fun e he => ?_)
  refine (law_draw _ _).trans ((bind_congr_support _ fun share hsh => ?_).trans (PMF.bind_const _ _))
  refine law_bind_sure ?_
  have h := rounds_sure π H a.2 s pk K c1 cσ hN hS hC (fun j hj => if_pos hj)
    (fun j => (if j ∈ π.C then some (keyOf L T a.2 s K c1 cσ j) else none).getD 0) (fun j hj => by rw [if_pos hj]; rfl)
    xi u he hsh
  refine sure_seq h ?_
  intro o st ho
  obtain ⟨h1, h2⟩ := Prod.mk.inj ho
  change judge pk (out, o.getD blank) (st.Signed π.C) = _
  rw [show o = _ from h1, show st.Signed π.C = _ from h2]

/-- **The game with a forger that follows the protocol is one attempt.** For at most `T - 1` corrupt holders and any `T`
signers, whatever is asked of the public key, the output and the signed messages has the same chance in the game's run as
for one attempt under a fresh key: the output carries the attempt's signature, or the blank one if the attempt is rejected,
and the plan's message alone is signed. -/
theorem follows (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) (out : Bytes)
    (judge : PK → Bytes × Sig → (Bytes → Prop) → (W H expandA).Prog Prop) :
    (W H expandA).Pr (play H expandA T (follower H expandA π out) judge) =
      (W H expandA).Pr (single H expandA π.d π.msg fun pk o => judge pk (out, o.getD blank) (· = π.msg)) :=
  congrArg (fun p : PMF Prop => (p True).toReal) (law_play H expandA π hN hS hC out judge)

/-- The forger makes one hand-off, and at most two calls of `G` for each signer. -/
theorem follower_bounds (π : Plan L N) (out : Bytes) : (follower H expandA π out).Bounds 1 (2 * #π.S) := by
  have key (o : Empty ⊕ Ask L N → Bool) (n : ℕ) (h1 : ∀ j m, o (.inr (.round1 0 j m)) = false)
      (h2 : ∀ j e, o (.inr (.round2 0 j e)) = false) (h3 : ∀ j a b, o (.inr (.round3 0 j a b)) = false)
      (h4 : ∀ d j g, (o (.inr (.oracle d j g))).toNat ≤ n) (A t held mu) :
      (rounds π A t held H mu).Calls o (2 * #π.S * n) := by
    have hG (d j g) : (callG d j g : Net L N _).Calls o n := ⟨h4 d j g, fun _ => trivial⟩
    have e1 (j) : (send1 π j).Calls o 0 := Prog.Calls.ite trivial ⟨by rw [h1]; rfl, fun _ => trivial⟩
    have e2 (c e j) : (send2 π A held c e j).Calls o 0 := Prog.Calls.ite trivial ⟨by rw [h2]; rfl, fun _ => trivial⟩
    have e3 (c e a b j) : (send3 π t held c e a b j).Calls o n :=
      Prog.Calls.ite (Prog.Calls.ite ((hG _ _ _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial)
        ⟨by rw [h3]; exact Nat.zero_le _, fun _ => trivial⟩
    refine (calls_gather e1 _ _).bind_le (b := 2 * #π.S * n) (fun r => ?_) (by simp)
    rcases r with _ | e
    · trivial
    refine (calls_gather (e2 _ e) _ _).bind_le (b := 2 * #π.S * n) (fun r => ?_) (by simp)
    rcases r with _ | p
    · trivial
    refine (calls_gather (e3 _ e _ _) _ _).bind_le (b := #π.S * n) (fun r => ?_) (by rw [length_toList]; ring_nf; rfl)
    rcases r with _ | th
    · trivial
    refine (calls_gather (fun i => (hG _ i _).map) _ _).bind_le (b := 0) (fun r => ?_) (by rw [length_toList]; rfl)
    cases r <;> trivial
  intro pk held
  exact ⟨⟨le_rfl, fun _ => (key _ 0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl) _ _ _ _).map⟩,
    ⟨Nat.zero_le _, fun _ => ((key _ 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
      _ _ _ _).mono (mul_one _).le).map⟩⟩

/-- **Control.** The stock verifier rejects the blank signature, since its commitment hash is empty. So an accepted output of
the forger is a signature that the run gave. -/
theorem blank_rejected (pk : PK) (m : Bytes) : accepts (fixedHash H) 55 pk m blank = pure False := by
  rw [accepts_fixed]
  refine congrArg pure (eq_false fun h => ?_)
  have := congrArg List.length h.1.2
  rw [ctOf, length_take48] at this
  cases this

/-- The verifier's verdict on the outcome of an attempt, on any message with the same `μ`: it accepts exactly when the attempt
passes. -/
theorem law_verdict (d : Vec 6 Fq) (msg out : Bytes) (hmu : ∀ pk, muOf H pk out = muOf H pk msg) (p : Prop) :
    LowerBounds.Exact.law (single H expandA d msg fun pk o => do
        pure ((← accepts (W H expandA).hash 55 pk out (o.getD blank)) ∧ p)) =
      LowerBounds.Exact.law (single H expandA d msg fun _ o => pure (o.isSome ∧ p)) := by
  refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (law_bind _ _).symm)
  refine (law_draw Stock.key _).trans ((bind_congr_support _ fun s hs => ?_).trans (law_draw Stock.key _).symm)
  refine (law_bind (attempt (fixedHash H) a.2 s d (muOf H (.of a (image a.2 s)) msg)) _).trans
    (Eq.trans ?_ (law_bind (attempt (fixedHash H) a.2 s d (muOf H (.of a (image a.2 s)) msg)) _).symm)
  rw [law_attempt]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine bind_congr_support _ fun e he => congrArg _ (funext fun xi => congrArg _ (funext fun u => congrArg _ ?_))
  change (accepts (fixedHash H) 55 _ out _ >>= fun v => pure (v ∧ p)) = _
  rcases h : tryOut H a.2 s d (muOf H (.of a (image a.2 s)) msg) e xi u with ⟨x, _ | σ⟩
  · rw [Option.getD_none, blank_rejected]; simp; rfl
  · have := passOut_valid (Stock.key_short hs) (forward (Stock.key_short hs) (inRange_of_mem he) h).1
    rw [Option.getD_some, accepts_fixed, hmu, ← accepts_fixed, this]; simp; rfl
/-- The same for chances. -/
theorem pr_verdict (d : Vec 6 Fq) (msg out : Bytes) (hmu : ∀ pk, muOf H pk out = muOf H pk msg) (p : Prop) :
    (W H expandA).Pr (single H expandA d msg fun pk o => do
        pure ((← accepts (W H expandA).hash 55 pk out (o.getD blank)) ∧ p)) =
      (W H expandA).Pr (single H expandA d msg fun _ o => pure (o.isSome ∧ p)) :=
  congrArg (fun p : PMF Prop => (p True).toReal) (law_verdict H expandA d msg out hmu p)

/-- One attempt under a fresh key passes with a positive chance. -/
theorem single_pos (d : Vec 6 Fq) (msg : Bytes) :
    0 < (W H expandA).Pr (single H expandA d msg fun _ o => pure (o.isSome = true)) := by
  obtain ⟨s, hs⟩ := (Stock.key).support_nonempty
  let a : Rho × Mat := (Classical.arbitrary Rho, expandA (Classical.arbitrary Rho))
  obtain ⟨x, σ, h⟩ := attempt_accepted H a.2 s d (muOf H (.of a (image a.2 s)) msg) (Stock.key_short hs).1
    (Stock.key_short hs).2
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  change True ∈ (LowerBounds.Exact.law _).support
  erw [law_draw, PMF.mem_support_bind_iff]
  refine ⟨a.1, PMF.mem_support_uniformOfFintype _, ?_⟩
  erw [law_draw, PMF.mem_support_bind_iff]
  refine ⟨s, hs, ?_⟩
  erw [law_bind (attempt (fixedHash H) a.2 s d (muOf H (.of a (image a.2 s)) msg)), PMF.mem_support_bind_iff]
  refine ⟨_, h, ?_⟩
  erw [law_pure]
  simp

/-- **The run signs exactly as often as one attempt passes.** In the game's run, with any `T` signers and at most `T - 1`
corrupt holders, the chance that the stock verifier accepts the forger's output and that its message is signed equals the
chance that one attempt passes under a fresh key. -/
theorem signs_rate (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) :
    (W H expandA).Pr (play H expandA T (follower H expandA π π.msg) fun pk out signed => do
        pure ((← accepts (W H expandA).hash 55 pk out.1 out.2) ∧ out.1 = π.msg ∧ signed out.1)) =
      (W H expandA).Pr (single H expandA π.d π.msg fun _ o => pure (o.isSome = true)) := by
  refine (follows H expandA π hN hS hC _ _).trans ?_
  refine (pr_verdict H expandA π.d π.msg π.msg (fun _ => rfl) (π.msg = π.msg ∧ π.msg = π.msg)).trans ?_
  simp only [and_self, and_true]

/-- **The signing layer's game reaches a signature.** For every hash, ExpandA, lock field, set of `T` signers, set of at
most `T - 1` corrupt holders, named keys and shares, opened value `D` and message, the forger that follows the protocol makes
one hand-off, and the game's run ends with a positive chance in an output on the message that the stock verifier accepts. -/
theorem signs (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) :
    (follower H expandA π π.msg).Bounds 1 (2 * T) ∧
    0 < (W H expandA).Pr (play H expandA T (follower H expandA π π.msg) fun pk out signed => do
        pure ((← accepts (W H expandA).hash 55 pk out.1 out.2) ∧ out.1 = π.msg ∧ signed out.1)) :=
  ⟨hS ▸ follower_bounds H expandA π π.msg, (single_pos H expandA π.d π.msg).trans_eq (signs_rate H expandA π hN hS hC).symm⟩

/-- **Control: it is no win.** The message of the run is signed, so the forger that outputs the signature on it never wins. -/
theorem no_win (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) :
    (W H expandA).Pr (game H expandA T (follower H expandA π π.msg)) = 0 := by
  rw [game_eq_play]
  refine (follows H expandA π hN hS hC _ _).trans ?_
  refine (pr_verdict H expandA π.d π.msg π.msg (fun _ => rfl) (¬ π.msg = π.msg)).trans ?_
  have e : LowerBounds.Exact.law (single H expandA π.d π.msg fun _ o => pure (o.isSome ∧ ¬ π.msg = π.msg)) = PMF.pure False := by
    refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw Stock.key _).trans ((congrArg _ (funext fun s => ?_)).trans (PMF.bind_const _ _))
    refine (law_bind (attempt (fixedHash H) a.2 s π.d (muOf H (.of a (image a.2 s)) π.msg)) _).trans
      ((congrArg _ (funext fun r => ?_)).trans (PMF.bind_const _ _))
    exact (law_pure _).trans (by simp)
  exact (congrArg (fun p : PMF Prop => (p True).toReal) e).trans (by simp)

/-- **The same signature wins the game itself under a hash that collides.** If another message `out` has the same `μ` as the
plan's message under every public key, the forger that outputs the run's signature beside `out` wins `Layer.game` exactly as
often as one attempt passes, which is a positive chance. -/
theorem wins_on_collision (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) {out : Bytes} (hne : out ≠ π.msg)
    (hmu : ∀ pk, muOf H pk out = muOf H pk π.msg) :
    (W H expandA).Pr (game H expandA T (follower H expandA π out)) =
      (W H expandA).Pr (single H expandA π.d π.msg fun _ o => pure (o.isSome = true)) ∧
    0 < (W H expandA).Pr (game H expandA T (follower H expandA π out)) := by
  have e : (W H expandA).Pr (game H expandA T (follower H expandA π out)) =
      (W H expandA).Pr (single H expandA π.d π.msg fun _ o => pure (o.isSome = true)) := by
    rw [game_eq_play]
    refine (follows H expandA π hN hS hC _ _).trans ?_
    refine (pr_verdict H expandA π.d π.msg out hmu (¬ out = π.msg)).trans ?_
    simp only [hne, not_false_eq_true, and_true]
  exact ⟨e, (single_pos H expandA π.d π.msg).trans_eq e.symm⟩

/-- **The premises can be met with the most corrupt signers.** For every threshold `1 ≤ T ≤ N < q` and message, some plan has `T`
signers of which `T - 1` are corrupt, and the game's run with it ends with a positive chance in an output on the message that
the stock verifier accepts. -/
theorem signs_most_corrupt (L : LockField) (hN : N < q) (hT : 1 ≤ T) (hTN : T ≤ N) (msg : Bytes) :
    ∃ π : Plan L N, #π.S = T ∧ π.C ⊆ π.S ∧ #π.C = T - 1 ∧
      0 < (W H expandA).Pr (play H expandA T (follower H expandA π msg) fun pk out signed => do
        pure ((← accepts (W H expandA).hash 55 pk out.1 out.2) ∧ out.1 = msg ∧ signed out.1)) := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa using hTN)
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (s := S) (n := T - 1) (by omega)
  exact ⟨⟨C, 0, 0, 0, S, 0, 0, msg⟩, hS, hC, hc, (signs H expandA ⟨C, 0, 0, 0, S, 0, 0, msg⟩ hN hS (by dsimp only; omega)).2⟩

/-- Under a constant hash every message has the same `μ`, so the run's signature beside any other message wins the game with a
positive chance. -/
theorem wins_constant (o : Out) (π : Plan L N) (hN : N < q) (hS : #π.S = T) (hC : #π.C < T) {out : Bytes}
    (hne : out ≠ π.msg) :
    0 < (W (fun _ => o) expandA).Pr (game (fun _ => o) expandA T (follower (fun _ => o) expandA π out)) :=
  (wins_on_collision (fun _ => o) expandA π hN hS hC hne fun _ => by simp only [muOf]).2
end Top

end GyreHelped.Witness.LayerGame
