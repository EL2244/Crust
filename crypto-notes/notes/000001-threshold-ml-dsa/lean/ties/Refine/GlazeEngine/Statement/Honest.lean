import Refine.GlazeEngine.Statement.Met
import Refine.MoulinUnaided.Statement.HonestPrep
import Refine.Glaze.Statement.Honest
/-! # An honest pool

Honest members and an honest coordinator run a pool of the text. It stops at a test of the engine or of the program, or all end with one name.
If the engine gave true products, the coins sum to true coins, and they meet what Refine.Glaze.honest asks of coins. That the tests pass, that
the lattice engine gives true products and that the draws of pads end is not claimed. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin Finset
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open _root_.Glaze.Game (Score Four Ext)
open _root_.Glaze.Game.OnEngine (Request Sign Fresh signs)
open _root_.Moulin.Engine (Setup Spot Var)

variable (r : Request)
/-- The shares of m members sum to the values τ of all slots and to their products, but at the opened squares, which all read alike and truly. -/
def Exact (G : Setup) (m : ℕ) (given : ℕ → Given) (τ : Spot → Fp) : Prop := let val := (r.layout True G).exact τ
  (∃ o, (∀ j < m, (given j).2 = o) ∧ ∀ x ∈ shownSlots r, cells r o x.1 x.2 = val (.inr x)) ∧
  ∀ v, Inside r v → v ∉ (shownSlots r).map .inr → ∑ j ∈ range m, (holder r (given j).1).share (Moulin.Engine.one v) = val v
/-- The coin of attempt k on the values τ. A bit is 1 if its source lies below P/2. K counts the leading ones of the chain, and J has the
seven other bits. E is that of Row.coin. -/
def trueCoin (τ : Spot → Fp) (k : ℕ) : Glaze.Game.Coin :=
  let at' (x : Fresh) : Score := (τ (r.spot k x)).val; let bit (s : Sign) : Bool := 2 * (τ (r.spot k (.source s))).val < Moulin.P
  let K := ((List.range r.n).takeWhile fun i => bit (.bit i)).length; let J := ∑ i ∈ range 7 with bit (.index i), 2 ^ i
  let E : Score := (if K < r.n then (K : Score) * (3 * 2 ^ 37) else (r.far.val : Score)) + (Glaze.combIntegers.getD J 0 : ℤ)
  let μ : Four := fun j => at' (.mask (1 + j)); let Δ : Ext := fun l => at' (.key false l)
  (E, μ, Δ, E • Δ, fun j => μ j • Δ)
/-- The sum of the members' shares of a coin. -/
def total (S : List ℕ) (c : ℕ → Glaze.Coin) : Glaze.Coin :=
  ⟨(S.map fun i => (c i).e).sum, (S.map fun i => (c i).mu).sum, (S.map fun i => (c i).key).sum, (S.map fun i => (c i).macs).sum⟩

variable {ε : Type} (H : Glaze.Hash) (O : Calls) (G : Setup) {ω : Type} (read : List (Moulin.Engine.Form × Fp) → ω)
/-- The members of the set hold keys with one key for each pair, and start on the coordinator's task. A j is the engine at place j, and C
the coordinator's. The network relays for n rounds. -/
structure Network (ε ω : Type) where
  (a : Ask) (key : ℕ → Glaze.Key) (seed : ℕ → Bytes) (A : ℕ → Engine ε ω) (C : Engine ε ω)
  (p : ℕ → Party (Pooling ε ω)) (y : ℕ → Bytes) (c : Coordinator (Pooling ε ω)) (task : Bytes)
namespace Network
variable (N : Network ε ω)
structure Starts : Prop where
  engines : N.C.Shaped N.c.ch.parties ∧ ∀ j < N.a.set.length, (N.A j).Formed N.C N.a.set.length
  pairs : Glaze.Shared (fun i => (N.key i).pairs) N.a.set.toFinset
  opens : Pooling.coordinator H N.a = .ok (N.c, N.task)
  joins : ∀ j < N.a.set.length, let i := N.a.set[j]!
    (N.key i).id = i ∧ Pooling.party H O True (N.key i) N.a N.task (N.seed i) = .ok (N.p j, N.y j)
def relay (n : ℕ) := let run := run N.a.model G read
  relayAll O (fun j => pooling H O (N.A j) run) (pooling H O N.C run) n (fun j => some (N.p j)) N.y N.c
/-- The member at place j ends with coins j and given j. All coins have the name id, and on true products they sum to true coins. -/
def Ended (id : Bytes) (coins : ℕ → Option Glaze.Coins) (given : ℕ → Given) : Prop := let a := N.a; let m := a.set.length
  (∀ j < m, (given j).1.map (·.2.2) = some (decide (j = 0)) ∧ ∀ c ∈ coins j, ∃ shares,
    c = ⟨id, a.set, a.set[j]!, a.group, a.chain, a.far, a.tag, shares⟩ ∧ shares.length = a.attempts) ∧
  ∀ τ (c : ℕ → Glaze.Coins), Exact a.model G m given τ → (∀ j < m, coins j = some (c j)) → ∀ k < a.attempts,
    (∀ s ∈ signs a.chain, τ (a.model.spot k (.source s)) ≠ 0) ∧
    total (List.range m) (fun j => (c j).shares[k]!) = Glaze.Play.coin (trueCoin a.model τ k)
end Network
/-- **An honest pool stops at a test, or all end.** -/
def PoolEnds : Prop := ∀ (ε ω : Type) H O G read (N : Network ε ω), N.Starts H O → ∃ n, Passes (N.relay H O G read n) fun x =>
  x.1.length = 32 ∧ ∃ coins given, (∀ j < N.a.set.length, x.2 j = .ok (.done (coins j, given j))) ∧ N.Ended G x.1 coins given
/-- **The coins meet the premises of an honest run of Glaze**: those on names and counts, and with true products the one on MACs. -/
def Deals : Prop := ∀ (ε ω : Type) G (N : Network ε ω) (O : Glaze.Outside) Γ (S : Glaze.Session) coins given τ,
  N.a = .of O.H Γ S.set S.blocks → N.a.Placed → N.Ended G S.id coins given → (∀ j < S.set.length, coins j = some (S.coins S.set[j]!)) →
  (∀ i ∈ S.set, (S.key i).Fits O Γ) →
  (∀ i ∈ S.set, ∃ shares, S.coins i = ⟨S.id, S.set, i, (S.key i).group, Γ.chain, Γ.far, Γ.tag, shares⟩ ∧ shares.length = S.blocks * Γ.perBlock) ∧
  (Exact N.a.model G S.set.length given τ → ∀ k < S.blocks * Γ.perBlock, let coin i := (S.coins i).shares[k]!
    ∃ Δ, Glaze.Macs S.set.toFinset coin (∑ i ∈ S.set.toFinset, (coin i).e) (∑ i ∈ S.set.toFinset, (coin i).mu) Δ)
/-- The law of an ideal coin, for a chain of n bits and the value far. -/
def ideal (n : ℕ) (far : Score) : PMF Glaze.Game.Coin := do
  let bits ← Common.unif (Fin n → Bool); let J ← Common.unif (Fin 128); let μ ← Common.unif Four; let Δ ← Common.unif Ext
  let K := ((List.ofFn bits).takeWhile id).length
  let E : Score := (if K < n then (K : Score) * (3 * 2 ^ 37) else far) + (Glaze.combIntegers.getD J 0 : ℤ)
  pure (E, μ, Δ, E • Δ, fun j => μ j • Δ)
/-- **True coins have the law of ideal coins.** On uniform values τ whose sources are not 0, the coins of a pool are independent ideal coins, and
on a row of the game their law is Row.values. -/
def Law : Prop := (∀ r : Request, Fits r →
  (given (Common.unif (Spot → Fp)) fun τ => ∀ k < r.A, ∀ s ∈ signs r.n, τ (r.spot k (.source s)) ≠ 0).map (fun τ (k : Fin r.A) => trueCoin r τ k) =
    each _ fun _ => ideal r.n r.far.val) ∧ ∀ ρ : Glaze.Game.Row, ideal ρ.chain (ρ.far : Fp).val = ρ.values
/-- **The lattice engine serves an honest pool.** At each seat it has fields for the signers, sends messages in their form and refuses only at tests. -/
def Forms : Prop := ∀ r (G : Setup) (D : Moulin.Engine.Scene G) j σ (ps : Parties) H, Fits r → Sits r D j σ → ps.signers = σ.signers →
  let E i := Engine.lattice H i D (shown r) (held r)
  (E j).Shaped ps ∧ ∀ i, (E i).Formed (E j) ps.signers.length

/-! ## Witnesses -/
/-- Under some hashes, two members on an engine written in Lean, which makes no test, end with coins on true products. -/
def Reaches : Prop := ∃ (ε : Type) (H : _) (O : _) (G : _) (N : Network ε Unit) (n : ℕ) (id : Bytes) (x : _) (c : ℕ → Glaze.Coins) (given : ℕ → Given) (τ : _),
  N.Starts H O ∧ N.a.set.length = 2 ∧ N.relay H O G (fun _ => ()) n = .ok (id, x) ∧ (∀ j < 2, x j = .ok (.done (some (c j), given j))) ∧
    Exact N.a.model G 2 given τ
/-- Control: on a false product such a run ends as well, with a MAC that is not true. -/
def FalseProduct : Prop := ∃ (ε : Type) (H : _) (O : _) (G : _) (N : Network ε Unit) (n : ℕ) (id : Bytes) (x : _) (c : ℕ → Glaze.Coins) (given : ℕ → Given),
  N.Starts H O ∧ N.a.set.length = 2 ∧ N.relay H O G (fun _ => ()) n = .ok (id, x) ∧ (∀ j < 2, x j = .ok (.done (some (c j), given j))) ∧
    let t := total [0, 1] fun j => (c j).shares[0]!; t.macs 0 ≠ t.e • t.key
end Refine.GlazeEngine
