import Refine.Yedoma.Witness.Builds
/-! # The engine of nets meets the laws on runs and relays -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Result Rust Rust.Scalar yedoma Classical Function
open Refine.SeedEngine (bit)
attribute [local instance] engine

theorem words_zero {n : ℕ} (h : n < lanes) : (returns (zeros64 n)).bind someWords = some (.replicate n 0#u64) := by
  simp [zeros64, someWords, slice_val (show (List.replicate n 0#u64).length ≤ _ by simpa using h.le.trans lanes_le), h]
theorem residues_zero {n m : ℕ} (h : n < lanes) (hm : 0 < m) : (returns (zeros32 n)).bind (someUnder m) = some (.replicate n 0) := by
  simp [zeros32, someUnder, slice_val (show (List.replicate n 0#u32).length ≤ _ by simpa using h.le.trans lanes_le), h, hm, nats]
theorem filled (c : ℕ) : Filled c (.replicate ((c + 63) / 64) 0#u64) := by
  refine ⟨by simp, fun i _ => ?_⟩
  have : ∀ n, SeedEngine.wide (.replicate n 0#u64) = 0 := fun n => by simp [SeedEngine.wide, nats, Nat.ofDigits_replicate_zero]
  simp [bit, this]
theorem modulus_pos (r) : 0 < modulus r := by unfold modulus; split <;> simp [Common.q]
theorem part {c : ℕ} (h : c < lanes) : (c + 63) / 64 < lanes := by simp only [lanes] at *; omega
theorem stand (n : Net) (r : ℕ) : (Replies.of (fun u => zeros64 ((shownCount n u + 63) / 64)) fun u => zeros32 (shownCount n u)).Stand n r := by
  intro p x hx _ _ hc
  have e : shownCount n p = x.count := by simp [shownCount, Option.mem_def.1 hx]
  exact ⟨fun _ => ⟨_, by simp only [Replies.of, e]; exact words_zero (part hc), filled _⟩,
    fun _ => ⟨_, by simp only [Replies.of, e]; exact residues_zero hc (modulus_pos _), by simp⟩⟩
theorem keeps {x : Seen} {s : Play.Plays Unit} (h : s x = some ((), x)) : sight.Plays x s fun _ r => sight.Runs r x := by
  rintro r hr; obtain rfl := hr.1; exact ⟨_, _, h, hr⟩
theorem fit32 {l : List ℕ} {c m : ℕ} (hc : c < lanes) (hl : l.length = c) (h : ∀ a ∈ l, a < m) (hm : m ≤ 2 ^ 32) : Play.Fit32 l :=
  ⟨hl ▸ hc, fun a ha => (h a ha).trans_le hm⟩
theorem modulus_le (r) : modulus r ≤ 2 ^ 32 := by unfold modulus; split <;> simp [Common.q]

open Play in
theorem serves : Starts sight where
  plan P n R h := ⟨h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, h.2.2.2.2⟩
  start k s q held P n R _ _ hl h _ _ := by
    obtain ⟨rfl, b⟩ := h
    simp only [start, Engine.run_start, if_pos hl, returns_ok, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · rintro a ⟨⟩; exact ⟨rfl, b, ‹(_ ∧ _) ∧ _›.1.1, Nat.zero_le _, by simp, by simp⟩
    · rintro a ⟨⟩
  admits k s q held P n R a _ h e := by
    obtain ⟨rfl, -⟩ := h
    simp only [start, Engine.run_start, returns_ok, Option.map_some] at e
    split at e
    · split at e
      · exact ‹_ ∧ _›.2
      · cases e
    · cases e
  «open» k g names P n R _ hl h _ := by
    obtain ⟨rfl, b⟩ := h
    simp only [Play.open, Engine.run_open, if_pos hl, returns_ok, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · rintro a ⟨⟩; exact ⟨rfl, b, ‹_ ∧ _›.1, Nat.zero_le _, by simp, by simp⟩
    · rintro a ⟨⟩
  guarded k s q held P n R a h e g := by
    obtain ⟨rfl, -⟩ := h
    simp only [start, Engine.run_start, returns_ok, Option.map_some] at e
    split at e
    · split at e
      · exact ‹(_ ∧ _) ∧ _›.1.2 ▸ g
      · cases e
    · cases e
  state r x h := by
    obtain ⟨rfl, b, m, d, -, v⟩ := h
    have s : r.done < 2 ^ 32 := by have := b.2.2.1; omega
    have s' : (word r.done).val = r.done := word_val (by have := usize_big; omega)
    refine ⟨d, b.2.1, by have := b.2.2.1; omega, b.2.2.2, fun e => v (.inr e), b.1, m.1, m.2,
      ⟨_, by simp [done, Engine.run_done, reads, under, s']; omega, rfl⟩, ⟨_, by simp [rid, Engine.run_rid, reads]; rfl, trivial⟩,
      ⟨_, by simp [waits, Engine.run_waits_for_verdict, reads], rfl⟩, 
      ⟨_, by simp only [terms, reads, show (Engine.run_plan r >>= Engine.plan_terms) = ok r.net.terms from bind_tc_ok _ _]; simp, rfl⟩,
      ⟨_, by simp only [preparers, reads, show (Engine.run_plan r >>= Engine.plan_parties) = ok r.net.parties from bind_tc_ok _ _]; simp, rfl⟩,
      fun _ => stand _ _⟩
  take x k reply _ := by
    rintro r ⟨rfl, b, m, d, s, v⟩
    by_cases j : r.stage = .joined
    · exact ⟨.ok (), { r with stage := .ready }, by simp [take, Engine.run_take, answers, j, outcome], fun _ => .inl ⟨j, rfl, b, m, d, by simp, by simp⟩⟩
    by_cases t : r.stage = .sent
    · exact ⟨.ok (), { r with stage := .ready, done := r.done + 1 }, by simp [take, Engine.run_take, answers, t, outcome], fun _ => .inr ⟨t, rfl, b, m, s t, by simp, by simp⟩⟩
    · exact ⟨.error .Order, r, by simp [take, Engine.run_take, answers, j, t, outcome], nofun⟩
  send x k _ := by
    rintro r ⟨rfl, b, m, d, s, v⟩
    by_cases j : r.stage = .ready ∧ (r.net.run → r.done < r.rounds)
    · refine ⟨.ok [], _, by simp only [send, Engine.run_send, run_map, answers, if_pos j]; exact ⟨_, _, by simp; exact ⟨rfl, rfl⟩, rfl⟩,
        fun _ => ⟨j.1, rfl, b, m, d, ?_, ?_⟩⟩ <;> dsimp only <;> split <;> simp <;> omega
    · exact ⟨.error .Order, r, by simp only [send, Engine.run_send, run_map, answers, if_neg j]; exact ⟨_, _, by simp; exact ⟨rfl, rfl⟩, rfl⟩, by simp [Except.toOption]⟩
  grow x k P n R _ h := by
    obtain ⟨rfl, c⟩ := h
    rintro r ⟨rfl, b, m, d, s, v⟩
    by_cases j : r.stage = .ready ∧ r.done ≤ R ∧ Member n r.me
    · exact ⟨.ok (), _, by simp only [grow, Engine.run_grow, run_map, answers, if_pos j]; exact ⟨_, _, by simp; exact ⟨rfl, rfl⟩, rfl⟩,
        fun _ => ⟨j.1, rfl, c, j.2.2, j.2.1, by simp [j.1], by simp [j.1]⟩⟩
    · exact ⟨.error .Order, r, by simp only [grow, Engine.run_grow, run_map, answers, if_neg j]; exact ⟨_, _, by simp; exact ⟨rfl, rfl⟩, rfl⟩, nofun⟩
  finish x reply := by
    rintro r ⟨rfl, b, m, d, s, v⟩
    by_cases j : r.stage = .verdict
    · exact ⟨.ok (Array.repeat 64#usize 0#u8), { r with stage := .passed }, by simp [finish, Engine.run_finish, answers, j, outcome],
        fun _ => ⟨j, rfl, b, m, d, by simp, fun _ => v (.inl j)⟩⟩
    · exact ⟨.error .Order, r, by simp [finish, Engine.run_finish, answers, j, outcome], by simp [Except.toOption]⟩
  points r x w y h e c := by
    obtain ⟨rfl, -⟩ := h
    have k : r.net.count w = y.count := by simp [Net.count, e]
    exact ⟨⟨_, by simp [count, Engine.run_plan, Engine.plan_count, reads, under, k, lanes_val c, c], rfl⟩, fun _ =>
      ⟨fun _ => ⟨_, by simp only [residues, Engine.run_residues, reads, k, residues_zero c (modulus_pos _)]; rfl, by simp⟩,
        fun _ _ l => ⟨_, by simp only [bits, Engine.run_bits, reads, k, words_zero l]; rfl, by simp⟩⟩⟩
  values r x w y h e c _ _ := by
    obtain ⟨rfl, -⟩ := h
    have k : knownCount r w = if r.Knows y then y.count else 0 := by simp [knownCount, e]
    have c' : knownCount r w < lanes := by rw [k]; split; exacts [c, by simp [lanes]]
    refine ⟨fun _ => ⟨_, by simp only [knownResidues, Engine.run_known_residues, reads, residues_zero c' (modulus_pos _)]; rfl, by simp [k]⟩,
      fun _ => ⟨_, by simp only [knownBits, Engine.run_known_bits, reads, words_zero (part c')]; rfl, ?_⟩⟩
    rw [k]; split
    exacts [filled _, rfl]
  gives x w y _ c := ⟨fun l _ _ _ _ h => keeps (by simp [giveBits, Engine.run_give_bits, changes, h]),
    fun l _ _ _ h a => keeps (by simp [giveResidues, Engine.run_give_residues, changes, fit32 c h a (modulus_le _)]),
    fun l _ _ _ h => keeps (by simp [enterBits, Engine.run_enter_bits, changes, h, part c])⟩
  shows x p y _ _ c _ := ⟨fun l _ h => keeps (by simp [givePublic, Engine.run_give_public, changes, h, part c]), fun l _ _ h => keeps (by simp [givePicks, Engine.run_give_picks, changes, h])⟩
  hands x p c k l _ hc _ _ h a := keeps (by simp [handResidues, Engine.run_hand_residues, changes, fit32 hc h a (by simp [Common.q])])

theorem answered {n : Net} {R k : ℕ} (m) (j : k ≤ R + 1 ∧ (n.run → k ≤ R)) :
    Pass.round m (n, R, k) = some (.ok (.replicate m.val.length []), n, R, k + 1) := by
  simp [Pass.round, Engine.relay_round, answers, if_pos j, outcome, owned, Except.toOption, bytes,
    vec_val (show (List.replicate m.val.length (alloc.vec.Vec.new U8)).length ≤ _ by simp)]

open Pass in
theorem passes : Passes sight where
  new P n R g h := by obtain ⟨rfl, -⟩ := h; exact ⟨⟨_, returns_ok _, rfl⟩, _, returns_ok _, rfl⟩
  state c n R k h := by
    obtain rfl : c = (n, R, k) := h
    exact ⟨⟨_, by simp [ended, Engine.relay_ended, reads], rfl⟩, ⟨_, by simp [digest, Engine.relay_digest, reads]; rfl, trivial⟩, fun _ => stand _ _⟩
  round c n R k m h := by
    obtain rfl : c = (n, R, k) := h
    by_cases j : k ≤ R + 1 ∧ (n.run → k ≤ R)
    · exact ⟨_, _, answered m j, fun _ _ => ⟨j.1, j.2, rfl⟩⟩
    · exact ⟨.error .Order, (n, R, k), by simp [Pass.round, Engine.relay_round, answers, if_neg j, outcome, Except.toOption], by simp [Except.toOption]⟩
  grow c n R k P n' R' h e := by
    obtain rfl : c = (n, R, k) := h
    obtain ⟨rfl, -⟩ := e
    exact ⟨.ok (), (n', R', k), by simp [grow, Engine.relay_grow, answers, outcome], fun _ => rfl⟩

end Refine.Yedoma.Witness
