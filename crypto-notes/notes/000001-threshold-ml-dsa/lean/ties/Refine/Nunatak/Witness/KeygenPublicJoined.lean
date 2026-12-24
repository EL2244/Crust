import Refine.Nunatak.Witness.KeygenPublicPlay
import Refine.Nunatak.Witness.JoinedPlay
/-! # An honest run on the public calls reaches the hand-over of Statement.JoinedPublic -/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (Str32 PState)
open Refine.Nunatak.Keygen (kem)
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Witness

variable {B : Keygen.Hashes}
/-- The first m rounds of a first stage that follows key generation on the public calls, by calls of the oracles. -/
def publicRun (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins) (m : ℕ) : Prog (Run B) Run.Reply Bytes := do
  call (R := Run.Reply) (.start ρ)
  bears (fun r i x last => call (R := Run.Reply) (.deliver 0 i (if r ≤ 2 then last else x) true))
    (thinks cs fun z => call (R := Run.Reply) (.oracle z)) c ρ m 0 (.init c ρ n) [[], [], []] []
/-- **An honest run reaches the hand-over.** If ML-KEM never fails, both honest parties keep shares of one key of ML-DSA-65, on
every draw. -/
def PublicHands : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Keygen.Linked.Outside B) (T : Keygen.Game.Tables B × Whole.Tables)
  (c : Party) (keys : Keygen.Linked.Identity) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Keygen.Game.Points B T.1 → Takes B → Correct B → Keygen.Linked.Keyed keys →
  Leaves (fun r => r.2.broke = false ∧ ∃ u ∈ kept r.2.plain 0 (c + 1), ∃ v ∈ kept r.2.plain 0 (c + 2), ∃ K, Joined.OneKey c u v K)
    ((publicRun c ρ n cs 10).serve (Public.runs C T c keys fun _ => False) ⟨[], false⟩)
theorem public_run (b : Keygen.Bound) (W : Words64) {C : Keygen.Linked.Outside B} {T : Keygen.Game.Tables B × Whole.Tables} {c keys ρ n cs}
    (P : Keygen.Game.Points B T.1) (t : Takes B) (k : Correct B) (Y : Keygen.Linked.Keyed keys) (m : ℕ) (hm : m ≤ 10) :
    Leaves (fun r => ∃ fresh coins sg u, r.2 = ⟨[u], false⟩ ∧ Keygen.Witness.Reached C T.1 c ρ keys fresh coins n cs sg u ∧ ∀ i ≠ c, sg i = m)
      ((publicRun c ρ n cs m).serve (Public.runs C T c keys fun _ => False) ⟨[], false⟩) := by
  obtain ⟨u, e, h⟩ := Keygen.Witness.begins (keys := keys) (n := n) (cs := cs) (ρ := ρ) (c := c) (C := C) (Classical.arbitrary (Prf B)) W P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  unfold publicRun
  rw [serve_seq, serve_call, Public.runs, Keygen.Linked.host, e]
  intro fresh coins
  obtain ⟨sg, w, last, r, ⟨u', g⟩, s, -⟩ := bears_run (Keygen.Witness.agrees k) (unrefused cs C.toOutside T.1 c n P t fresh coins)
    (Public.runs C T c keys fun _ => False) (fun z => call (R := Run.Reply) (.oracle z)) (fun _ _ => serve_call ..)
    (fun r i x last => call (R := Run.Reply) (.deliver 0 i (if r ≤ 2 then last else x) true))
    (fun sg w => ∃ u, w = ⟨[u], false⟩ ∧ Keygen.Witness.Reached C T.1 c ρ keys fresh coins n cs sg u) (fun sg w i hi h l m => by
      obtain ⟨o, w', e, x⟩ := linked_send (Classical.arbitrary (Prf B)) b W P t k Y sg w i hi h l m
      exact ⟨o, w', (serve_call ..).trans ((serve_call ..).symm.trans e), x⟩) m 0 (by omega)
    (fun _ => 0) ⟨[⟨u fresh coins, fun _ => none⟩], false⟩ (.init c ρ n) ⟨_, rfl, h fresh coins⟩ (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (Keygen.fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  rw [Nat.zero_add] at s
  exact (congrArg (Leaves _) r).mpr ⟨fresh, coins, sg, u', g.1, g.2, s⟩
theorem publicHands_of (b : Keygen.Bound) : PublicHands := fun W B C T c keys ρ n cs P t k Y => by
  refine Keygen.Game.leaves_mono (public_run b W P t k Y 10 le_rfl) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, sg, u, rfl, h, s⟩
  have A := Keygen.Witness.agrees (C := C) (T := T.1) (c := c) (coins := coins) (n := n) (cs := cs) k
  obtain ⟨st, a⟩ := Keygen.Honest.reached (ρ := ρ) (fresh := update fresh c n) A le_rfl c
  obtain ⟨st', -, a'⟩ := a.step A le_rfl _ fun r e => by rw [show r = 8 by omega]
  obtain ⟨-, x, hx, y, hy, one, -⟩ := ended_at (C := C.toOutside) (z := u.toTable) a' fun i hi => s i hi ▸ h.phase i hi
  exact ⟨rfl, x, hx, y, hy, _, one⟩

end Refine.Nunatak.Joined.Witness
