import Refine.Frazil.Proof.Party.Rules
import Refine.Frazil.Proof.Keys
import Refine.Frazil.Proof.Profile.Rows
import Refine.Mldsa.Proof.Hash
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party Approval)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

theorem FitMemory.empty (p : Profile) (j : ℕ) : FitMemory p j ⟨[], []⟩ :=
  ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp, by simp⟩⟩

namespace Counting
/-- The sums of the counts of the first batches. -/
def sums (l : List Held) (i : ℕ) : ℕ := (l.map fun h => (counts h)[i]!).sum
theorem count_le {p : Profile} {h : Held} (f : FitHeld p h) (i : ℕ) : (counts h)[i]! ≤ 512 := by
  have a := (List.countP_le_length (p := (·.isSome)) (l := h.attempts.val)).trans f.attempts.1
  have b := (List.countP_le_length (p := (·.isSome)) (l := h.kits.val)).trans f.kits.1
  have c := (List.count_le_length (a := true) (l := h.coins.val)).trans f.coins
  match i with
  | 0 => simp [counts]; omega
  | 1 => simp [counts]; split at b <;> omega
  | 2 => simp [counts]; omega
  | n + 3 => simp [counts]
theorem sums_le {p : Profile} {l : List Held} (f : ∀ h ∈ l, FitHeld p h) (i : ℕ) : sums l i ≤ 512 * l.length := by
  induction l with
  | nil => simp [sums]
  | cons a l ih =>
    have := ih fun h hh => f h (List.mem_cons_of_mem _ hh)
    have := count_le (f a List.mem_cons_self) i
    simp only [sums, List.map_cons, List.sum_cons, List.length_cons] at *; omega

theorem inner (v : alloc.vec.Vec Held) (b : Usize) (hb : b.val < v.val.length) (out : Array Usize 4#usize) (x : ℕ → ℕ) (n : ℕ)
    (ho : nats out.val = [x 0, x 1, x 2, n]) (hx : ∀ i, x i + (counts v.val[b.val])[i]! < 2 ^ 20) :
    Party.held_loop0_loop0 ⟨0#usize, 3#usize⟩ v out b ⦃ r => nats r.val =
      [x 0 + (counts v.val[b.val])[0]!, x 1 + (counts v.val[b.val])[1]!, x 2 + (counts v.val[b.val])[2]!, n] ⦄ := by
  unfold Party.held_loop0_loop0
  generalize hc : counts v.val[b.val] = z at *
  refine index_loop _ (fun k (a : Array Usize 4#usize) => nats a.val =
    (List.range 3).map (fun i => if i < k then x i + z[i]! else x i) ++ [n]) _ _ _ _ (by simp) (by simpa [List.range_succ] using ho) ?_ ?_
  · intro i it it' a hi e ha
    have hi : i.val < 3 := by simpa using hi
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (count_spec v b hb)
    have hy : nats y.val = z := hy.trans hc
    simp only [Party.held_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ey]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e1 : i1.val = z[i.val]! := by rw [h1, ← hy]; simp [nats, hi]
    have e2 : i2.val = x i.val := by
      have := congrArg (·[i.val]!) ha
      simp only [nats] at this
      rw [h2]
      have hi4 : i.val < 4 := by omega
      rw [getElem!_pos _ _ (by simpa using hi4), getElem!_pos _ _ (by simpa using hi4), List.getElem_append_left (by simpa using hi)] at this
      simpa [hi4] using this
    have := hx i.val
    have := usize_big
    step as ⟨i3, h3⟩
    step as ⟨a', h4⟩
    refine ⟨_, rfl, ?_⟩
    rw [h4]
    simp only [nats, Array.set_val_eq, List.map_set] at ha ⊢
    rw [ha, h3, e1, e2]
    obtain h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    all_goals simp [h, List.range_succ]
  · intro it it' a e ha
    simpa [Party.held_loop0_loop0.body, e, List.range_succ] using ha

theorem held_spec {P : Party} (h : FitParty P) : Party.held P ⦃ r =>
    nats r.val = (List.range 3).map (fun i => (P.stock.val.map fun h => (counts h)[i]!).sum) ++ [P.lists.val.length] ⦄ := by
  obtain ⟨hl, hf⟩ : FitStock _ P.stock.val := h.memory.store
  unfold Party.held Party.held_loop0
  refine index_loop _ (fun k (a : Array Usize 4#usize) => nats a.val =
    [sums (P.stock.val.take k) 0, sums (P.stock.val.take k) 1, sums (P.stock.val.take k) 2, P.lists.val.length]) _ _ _ _ (by simp)
    (by simp [nats, sums]) ?_ ?_
  · intro i it it' a hi e ha
    have hi : i.val < P.stock.val.length := by simpa using hi
    simp only [Party.held_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (inner P.stock i hi a (sums (P.stock.val.take i.val)) _ ha fun k => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := sums_le (l := P.stock.val.take i.val) (fun h hh => hf h (List.mem_of_mem_take hh)) k
      have := count_le (hf _ (List.getElem_mem hi)) k
      simp only [List.length_take] at *; omega
    · rw [hr, List.take_succ_eq_append_getElem hi]
      simp only [sums, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  · intro it it' a e ha
    simpa [Party.held_loop0.body, e, List.range_succ, sums] using ha
end Counting

variable [X : Ext]
theorem starts_of (hS : Signers) : Starts := by
  refine fun aes hX => ⟨fun g S ctx M => ?_, fun on sh k hs hk hd => ?_, fun P h => ⟨by simp [Party.group], by simp [Party.impl.used],
    fun sets => ?_, Counting.held_spec h⟩⟩
  · unfold Approval.new
    refine spec_bind (Mldsa.mu_spec g.tr ctx M) ?_
    rintro (_ | mu) ⟨h1, h2⟩
    · simpa using h1
    simp only [branch_some, bind_tc_ok]
    refine (spec_ok _).2 ⟨by simpa using h1, ?_⟩
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, h2 mu rfl⟩
  · unfold Party.new
    split
    · exact (spec_ok _).2 ⟨rfl, fun c => by simp_all⟩
    refine spec_bind (Proof.valid_spec _) fun b hb => ?_
    rw [if_pos (hb.2 hs.group.row.toTabled), Proof.fixed_loose hs.group.row]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (((Proof.shares_holds hX.words).2.1 sh (hs.mono hs.group.row.toTabled)).2.2.1 on k hk) fun b1 hb1 => ?_
    split
    · unfold Party.of
      simp only [bind_assoc_eq, bind_assoc]
      refine spec_bind (hS.2 aes hX Frazil.Loose Seeded on sh k none (fun _ h => h.served) hs hk hd (hb1.1 ‹_›).2 hs.group.row.loose).1
        fun s ⟨f, e1, e2, _, e3⟩ => ?_
      simp only [stock.Stock.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨⟨f.share.mono f.share.group.row.served, f.keys, f.layer, f.table, f.turns, f.second, f.own⟩, FitMemory.empty _ _, nofun,
        by dsimp only; split; exacts [nofun, rfl]⟩, e1, e2, e3, rfl, rfl, rfl, rfl, (hb1.1 ‹_›).1, Bool.eq_false_iff.2 ‹_›, rfl, rfl, rfl⟩
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ b1 = true› (hb1.2 ⟨c.1, c.2.1⟩)⟩
  · unfold Party.admit
    step as ⟨v, hv⟩
    exact ⟨by simp [hv], h.signer, h.memory, h.room, h.named⟩
/-- The same under the eleven rows and on keys on all sets. -/
theorem Starts.listed (h : Starts) {aes} (hX : Real X aes) (sh k) (hs : FitShare sh) (hk : Fit k) : Party.new sh k ⦃ r => match r with
    | .Ok P => FitParty P ∧ P.signer.share = sh ∧ P.signer.keys = k ∧ P.signer.without = (0#u64, 0#u64) ∧ P.salt = none ∧ P.work = none ∧
        memory P = ⟨[], []⟩ ∧ P.used.val = 0
    | .Err e => e = .Order ∧ ¬ MadeOn sh k ⦄ := by
  refine spec_mono ((h aes hX).2.1 none sh k (hs.mono hs.group.row.toLoose) (.inl hk.by) hk.seeded) ?_
  rintro (P | e) t
  · exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1⟩
  · exact ⟨t.1, fun m => t.2 ⟨((Proof.shares_holds hX.words).2.2.1 _ k hk.either).2 ⟨hs.group.row.all, m.1⟩, m, hs.group.row.bare.1⟩⟩

end Refine.Frazil.Holder
