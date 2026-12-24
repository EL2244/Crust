import Refine.RimeEarned.Statement.KeyRuns
import Refine.RimeEarned.Proof.Pieces.Records
import Refine.RimeEarned.Proof.Pieces.Runs
import Refine.RimeEarned.Witness.Keys.Pieces.Run
/-! # Key generation on replicated pieces runs to a key

All parties make a key at row 5. Pieces, noises and nearly all hashes are zero, signatures always verify, and ExpandA runs on
SHAKE128 at the zero seed. -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Toy
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces Witness Witness.Keys
open Aeneas.Std.alloc.vec (Vec)
open Fips204 (Bytes)
local instance : rime_earned.Ext := outside toy

theorem owned_party {v : List (Vec U8)} {f : ℕ → Bytes} (h : owned v = all f) {l : ℕ} (hl : l < 10) : Same v[l]! (f (l + 1)) := by
  have := owned_at h (a := l) (by simpa)
  rwa [show (all f)[l]! = f (l + 1) from all_at f (j := l + 1) (by omega) (by omega)] at this
theorem sent_short (k j : ℕ) : (sent k j).length ≤ 2 ^ 31 := by
  have a := held_le' j
  have b : deals j ≤ 840 := (List.sum_le_card_nsmul _ 84 fun x hx => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact dealt_le.trans (held_le' l)).trans (by simp)
  have : len k j ≤ 30000 := by unfold len; split <;> omega
  rw [sent, Z_length]; omega
/-- The messages of round k. -/
def messages (k : ℕ) : Vec (Vec U8) := vecs (all (sent k))
theorem messages_owned (k : ℕ) : owned (messages k).val = all (sent k) :=
  vecs_owned (by simp) fun b hb => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; exact sent_short k j
/-- A chain of n steps from a start, each of which keeps P. -/
theorem chain {α : Type} {P : ℕ → α → Prop} {S : ℕ → α → α → Prop} (n : ℕ) {a : α} (h : P 0 a)
    (step : ∀ k < n, ∀ x, P k x → ∃ y, S k x y ∧ P (k + 1) y) :
    ∃ f : ℕ → α, f 0 = a ∧ (∀ k < n, S k (f k) (f (k + 1))) ∧ ∀ k ≤ n, P k (f k) := by
  induction n with
  | zero => exact ⟨fun _ => a, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun k hk => by rwa [Nat.le_zero.1 hk]⟩
  | succ n ih =>
    obtain ⟨f, f0, fs, fp⟩ := ih fun k hk => step k (by omega)
    obtain ⟨y, sy, py⟩ := step n (by omega) _ (fp n le_rfl)
    refine ⟨fun k => if k ≤ n then f k else y, f0, fun k hk => ?_, fun k hk => ?_⟩
    · dsimp only
      rw [if_pos (by omega)]
      by_cases c : k < n
      · rw [if_pos (by omega)]; exact fs k c
      · rw [if_neg (by omega), show k = n by omega]; exact sy
    · dsimp only
      by_cases c : k ≤ n
      · rw [if_pos c]; exact fp k c
      · rw [if_neg c, show k = n + 1 by omega]; exact py

theorem founds {R : Runs} (C : RunClaims toy R) {d : Slice U8} (hd : bytes d.val = desc) {q m : ℕ → Vec U8} {sg pk : Vec U8}
    (hg : Same sg (reply 8)) (hp : Same pk grp.pk) {i : ℕ} (a : 1 ≤ i) (b : i ≤ 10) (hq : ∀ k < 7, Same (q k) (reply (k + 1)))
    (hm : ∀ k, Same (m k) (sent (k + 1) i)) : Founds i (toArray 64#usize (seed i)) (toArray 32#usize (List.replicate 32 1)) d q m sg pk := by
  have K := computes sized
  have hs : bytes (toArray 64#usize (seed i)).val = seed i := toArray_bytes List.length_replicate
  have out {p : keygen.Pending} {k v} (h : R.pending toy p (v, sent (k + 1) i)) : ∃ u, p.release = ok (u, m k) ∧ R.run u v := by
    obtain ⟨⟨u, w⟩, e, hu, hw⟩ := spec_imp_exists h.2
    exact ⟨u, by rw [e, same_vec hw (hm k)], hu⟩
  have hf : bytes (toArray 32#usize (List.replicate 32 1)).val = List.replicate 32 1 := toArray_bytes List.length_replicate
  obtain ⟨v₀, ev, hv⟩ := started a b (f := bytes (toArray 32#usize (List.replicate 32 1)).val) (by rw [hf]; decide +kernel)
  obtain ⟨p₀, e₀, h₀⟩ := ok_of (C.start _ d _) (by rw [hs, hd]; exact ev)
  obtain ⟨u₀, r₀, g₀⟩ := out h₀
  obtain ⟨f, f0, fs, fp⟩ := chain (α := keygen.Pending × keygen.KeyGen) (a := (p₀, u₀))
    (P := fun k x => x.1.release = ok (x.2, m k) ∧ ∃ v, R.run x.2 v ∧ At (k + 1) i v)
    (S := fun k x y => x.2.reply (q k).deref = ok (.Ok (.Round y.1))) 6 ⟨r₀, v₀, g₀, hv⟩ (by
      rintro k hk ⟨p, u⟩ ⟨-, v, hu, hv⟩
      obtain ⟨w, ew, hw⟩ := stepped (k := k + 1) (by omega) a b hv
      obtain ⟨n, en, hn⟩ := ok_of (C.reply u v (q k).deref hu) (by rw [deref_val, hq k (by omega), ew])
      cases n with
      | Check _ | Back _ _ => exact hn.elim
      | Certified _ => exact hn.elim
      | Round p' =>
        obtain ⟨u', r', g'⟩ := out hn
        exact ⟨(p', u'), en, r', w, g', hw⟩)
  obtain ⟨-, v₆, g₆, hv₆⟩ := fp 6 le_rfl
  obtain ⟨z, ez, o, zg, zs⟩ := searched a b hv₆
  obtain ⟨n, e₃, r₃⟩ := ok_of (C.reply _ _ (q 6).deref g₆) (by rw [deref_val, hq 6 (by omega), ez])
  cases n with
  | Round _ | Back _ _ => exact r₃.elim
  | Certified _ => exact r₃.elim
  | Check s =>
  obtain ⟨nc, e₄, h₄⟩ := spec_imp_exists (C.samples s _ r₃)
  obtain ⟨w, e₅, h₅⟩ := spec_imp_exists (C.part s _ 0#u64 nc r₃)
  rw [h₄] at h₅
  obtain ⟨c, ec, cs, cm⟩ := certified o zg zs
  have v1 : (vecOf [w]).val = [w] := vecOf_val (by simp)
  obtain ⟨y, e₆, -, -, y₁, y₃⟩ := ok_of (C.finish s _ (vecOf [w]) [z.part 0 z.g.ρ.nc] r₃
    (by rw [v1]; exact .cons h₅ .nil) (fun _ h _ => by rw [List.mem_singleton.1 h]; rfl)) ec
  obtain ⟨st, e₇, h₇⟩ := spec_imp_exists y₁
  obtain ⟨m₇, e₉, h₉⟩ := spec_imp_exists y₃
  obtain ⟨sh, el⟩ := loaded a b
  obtain ⟨x, e₁₀, hx⟩ := ok_of ((loads_all toy K).load _ d st sg.deref) (by rw [hs, hd, h₇, cs, deref_val, hg]; exact el)
  exact ⟨fun k => (f k).1, fun k => (f k).2, s, nc, w, _, y, st, x, by simp only [f0]; exact e₀, fun k hk => (fp k (by omega)).1, fs, e₃,
    e₄, e₅, v1, e₆, by rw [e₉, same_vec h₉ ((hm 7).trans cm.symm)], e₇, e₁₀, hx.party.1, same_eq hx.group.names.2.2.1 hp, taken_up hx⟩
theorem keys_run : KeysRun := by
  have K := computes sized
  obtain ⟨R, C⟩ := generates_all toy K
  have hd : bytes (toSlice desc).val = desc := toSlice_bytes (big (by rw [desc_facts.1]; norm_num))
  obtain ⟨y₀, e₀, r₀⟩ := ok_of (C.new (toSlice desc)) (b := board 1) (by rw [hd, described, ← board_start]; rfl)
  obtain ⟨f, f0, fs, fp⟩ := chain (α := keygen.Relay × Vec U8) (a := (y₀, Vec.new U8)) (P := fun k x => R.relay x.1 (board (k + 1)))
    (S := fun k x y => x.1.round (messages (k + 1)).deref = ok (.Ok y.2, y.1) ∧ Same y.2 (reply (k + 1))) 7 r₀ (by
      rintro k hk ⟨y, _⟩ h
      obtain ⟨⟨r, y'⟩, e, g, -⟩ := spec_imp_exists (C.round y _ (messages (k + 1)).deref h)
      rw [deref_val, messages_owned, relayed (by omega)] at g
      cases r with
      | Ok q => exact ⟨(y', q), ⟨e, g.1⟩, g.2⟩
      | Err _ => exact g.elim)
  obtain ⟨p, e₈, hp⟩ := ok_of (C.published _ _ (messages 8).deref (fp 7 le_rfl)) (by rw [deref_val, messages_owned, finished])
  obtain ⟨p₁, p₂, p₃⟩ : bytes p.record.val = record ∧ bytes p.first.val = Z 64 ∧ bytes p.signatures.val = reply 8 := by
    simpa only [Prod.mk.injEq] using hp
  obtain ⟨g, eg, hg⟩ := ok_of ((loads_all toy K).check (toSlice desc) p.record.deref p.first p.signatures.deref) (b := grp) (by
    rw [hd, described, deref_val, deref_val, p₁, p₃]; exact checked _)
  have n : (messages 1).length = 10 := by simpa [owned] using congrArg List.length (messages_owned 1)
  exact ⟨outside toy, toy, K, toSlice desc, fun k => (f k).1, fun k => (f (k + 1)).2, fun k => messages (k + 1), p, g,
    by simp only [f0]; exact e₀, fun k hk => (fs k hk).1, e₈, eg, hg.row.number.trans (by rw [grouped.2]; exact five_facts.1), n,
    fun l hl => ⟨_, _, founds C hd p₃ hg.names.2.2.1 (i := l + 1) (by omega) hl (fun k hk => (fs k hk).2)
      fun k => owned_party (messages_owned _) hl⟩⟩
end Refine.RimeEarned.Pieces.Toy
