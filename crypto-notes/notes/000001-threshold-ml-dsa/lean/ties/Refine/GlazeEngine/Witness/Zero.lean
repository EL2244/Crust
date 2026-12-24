import Refine.GlazeEngine.Proof.Relay
import Refine.Glaze.Witness.Hashes
import Refine.GlazeProof.Proof.Runs
/-! # Under a hash of zeros, sid and digest are known, and the pads of one pair end -/
noncomputable section
namespace Refine.GlazeEngine.Witness
open Classical Common _root_.Moulin
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Relay (bound)
variable {ε ω : Type} {H : Glaze.Hash} {O : Calls} {E : Engine ε ω} {run : Run ω} {a : Ask} {me : ℕ × List Bytes}

abbrev nought : Bytes := .replicate 64 0
theorem step_keeps {s s' : Pooling ε ω} {ch l nx ch'} (h : s.step O E run ch l = .ok (nx, ch', s')) :
    ch' = ch ∧ s'.ask = s.ask ∧ s'.own = s.own ∧ (nx = .done → ∃ k, s'.phase = .done k ch.sid ch.dg) := by
  have final {t : Pooling ε ω} {r k w} (h : t.final O E ch l r k w = .ok (nx, ch', s')) :
      ch' = ch ∧ s'.ask = t.ask ∧ s'.own = t.own ∧ (nx = .done → ∃ k, s'.phase = .done k ch.sid ch.dg) := by
    obtain ⟨_, -, h⟩ := bound h
    cases h; exact ⟨rfl, rfl, rfl, nofun⟩
  have proceed {t : Pooling ε ω} {x} (h : t.proceed O E ch l x = .ok (nx, ch', s')) :
      ch' = ch ∧ s'.ask = t.ask ∧ s'.own = t.own ∧ (nx = .done → ∃ k, s'.phase = .done k ch.sid ch.dg) := by
    cases x with
    | round => cases h; exact ⟨rfl, rfl, rfl, nofun⟩
    | done => obtain ⟨_, -, h⟩ := bound h; exact final h
  unfold Pooling.step at h
  dsimp only at h
  split at h
  iterate 3 split_ifs at h <;> (repeat obtain ⟨_, -, h⟩ := bound h) <;> cases h <;> exact ⟨rfl, rfl, rfl, nofun⟩
  · obtain ⟨_, -, h⟩ := bound h; have := proceed h; exact this
  · exact proceed h
  · split_ifs at h
    · cases h; exact ⟨rfl, rfl, rfl, fun _ => ⟨_, rfl⟩⟩
    · exact final h
  · cases h
variable (a me) in
def Still (p : Option (Party (Pooling ε ω))) : Prop := ∀ q ∈ p, (q.ch.task = none → q.ch.sid = nought) ∧ q.state.ask = a ∧ q.state.own = some me
variable (zero : ∀ s x, O.digest s x = nought)
include zero
theorem round_still {p y} (h : Still a me p) : Still a me (Party.round O (pooling H O E run) p y).2 ∧
    ∀ z, (Party.round O (pooling H O E run) p y).1 = .ok (.done z) → ∃ k, z.1 = padded H a me.1 me.2 k nought nought := by
  rcases p with _ | p
  · simp [Party.round, Still]
  obtain ⟨sid, ask, own⟩ := h p rfl
  have kept {nx ch s} (e : (p.ch.receive O p.waiting y >>= fun (l, ch) => (pooling H O E run).step ch p.state l) = .ok (nx, ch, s)) :
      ch.sid = nought ∧ s.ask = a ∧ s.own = some me ∧ (nx = .done → ∃ k, s.phase = .done k nought nought) := by
    obtain ⟨⟨l, c⟩, e₁, e₂⟩ := bound e
    have got : c = p.ch.absorb O l := by
      unfold Chan.receive at e₁
      split at e₁
      · obtain ⟨_, -, e₁⟩ := bound e₁; obtain ⟨_, -, e₁⟩ := bound e₁; cases e₁; rfl
      · cases e₁
    have both : c.sid = nought ∧ c.dg = nought := by
      rw [got, Chan.absorb]
      split
      exacts [⟨zero .., zero ..⟩, ⟨sid ‹_›, zero ..⟩]
    obtain ⟨rfl, e3, e4, e5⟩ := step_keeps e₂
    rw [both.1, both.2] at e5
    exact ⟨both.1, e3.trans ask, e4.trans own, e5⟩
  have dead : Still (ε := ε) (ω := ω) a me none := fun _ h => by cases h
  have live {ch : Chan} {s r} {Q} (e : ch.sid = nought ∧ s.ask = a ∧ s.own = some me ∧ Q) : Still (ε := ε) (ω := ω) a me (some ⟨ch.sent, s, r⟩) :=
    fun q hq => by cases hq; exact ⟨fun _ => e.1, e.2.1, e.2.2.1⟩
  simp only [Party.round]
  split <;> rename_i e
  · exact ⟨dead, fun _ h => by cases h⟩
  · exact ⟨live (kept e), fun z h => by split_ifs at h <;> cases h⟩
  · split_ifs
    exacts [⟨live (kept e), fun _ h => by cases h⟩, ⟨dead, fun _ h => by cases h⟩]
  · exact ⟨dead, fun _ h => by cases h⟩
  · obtain ⟨-, e1, e2, e3⟩ := kept e
    obtain ⟨k, e3⟩ := e3 rfl
    refine ⟨dead, fun z h => ⟨k, ?_⟩⟩
    simp only [pooling, e1, e2, e3] at h
    cases h; rfl
theorem relay_still {A : ℕ → Engine ε ω} {T x j z} : ∀ n ps ys c, Still a me (ps j) →
    relayAll O (fun j => pooling H O (A j) run) T n ps ys c = .ok x → x.2 j = .ok (.done z) → ∃ k, z.1 = padded H a me.1 me.2 k nought nought
  | 0, _, _, _, _, h, _ => nomatch h
  | n + 1, ps, ys, c, s, h, e => by
    rw [relayAll] at h
    obtain ⟨c', -, h⟩ := bound h
    obtain ⟨t, -, h⟩ := bound h
    dsimp only at h
    split at h
    · cases h; exact (round_still zero s).2 z e
    · split at h
      · cases h
      · exact relay_still n _ _ _ (round_still zero s).1 h e

/-! ## The pads -/
open Glaze Glaze.Witness in
omit zero in
theorem draws_end {f : Flow} : ∀ n, (∀ k < n, Rust.number (Mldsa.read f (8 * k) 8) < 2 ^ 64 - 2 ^ 64 % Moulin.P) → ∃ x, drawF f n 0 = some (x, 8 * n)
  | 0, _ => ⟨[], rfl⟩
  | n + 1, h => by
    obtain ⟨x, e⟩ := draws_end n fun k hk => h k (by omega)
    have one : below Moulin.P f (8 * n) = some (_, 8 * n + 8) := firstKept_first (if_pos (h n (by omega)))
    rw [drawF] at e ⊢
    exact ⟨_, by simp only [draws, e, one, Option.bind_eq_bind, Option.bind_some, Option.map_some]; rfl⟩
def poolNo : ℕ := 53431641983189628207480557236073547273687562149733781557575530086013293375761
def flow : ℕ := 40456645858038941811379419724190285253103453059954747700130393552818931503831616995127573870212102801175208997307267311558233234812348196862725627427187400701033929233772149372748204289430429365395986163689854532028349908835492857610564959989393764833142475123310992573456016828651795189831601924671387734634219178673553697830888109922127685661970049412017927216453344999911173615211516307203294479641949071599848972040315030975084132114956595
omit zero in
set_option maxRecDepth 100000 in
theorem pads_end : ∃ x, Glaze.drawF (Glaze.stream Glaze.cshake "glaze/pads"
    [.replicate 32 1, poolId Glaze.cshake nought, nought, Glaze.two 0, Glaze.two 1]) 23 0 = some x := by
  have id : poolId Glaze.cshake nought = Rust.le 32 poolNo := Glaze.Witness.read_val 1 (by
    rewrite [Glaze.Witness.headOf, Glaze.strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)
  have all : Fips204.Twin.stream 136 4 (Glaze.Witness.headOf "glaze/pads" ++
      Glaze.strings [.replicate 32 1, Rust.le 32 poolNo, nought, Glaze.two 0, Glaze.two 1]) 2 % 256 ^ 184 = flow := by
    rewrite [Glaze.Witness.headOf, Glaze.strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
  have kept : ∀ k < 23, flow / 256 ^ (8 * k) % 256 ^ 8 < 2 ^ 64 - 2 ^ 64 % Moulin.P := by decide +kernel
  obtain ⟨x, e⟩ := draws_end (f := Glaze.stream Glaze.cshake "glaze/pads" [.replicate 32 1, Rust.le 32 poolNo, nought, Glaze.two 0, Glaze.two 1]) 23 fun k hk => by
    rw [Glaze.stream, Glaze.Witness.read_eq _ (by decide +kernel) _ 2 _ 8 (by omega), Rust.number_le]
    refine lt_of_eq_of_lt ?_ (kept k hk)
    rw [← all, show 184 = 8 * k + (8 + (176 - 8 * k)) by omega, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]
  exact ⟨_, id ▸ e⟩
end Refine.GlazeEngine.Witness
