import Aggregate.Proof.Lazy
import Refine.Aggregate.Proof.Check.ModGet
import Refine.Aggregate.Proof.Check.ModMathOpen
import Refine.Aggregate.Proof.Check.Open
import Refine.Aggregate.Proof.Check.Repeat
import Refine.Digest.Proof.Decode
import Refine.Digest.Proof.Matrix
import Refine.Digest.Proof.Stream
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Verify
open aggregate_verify.api.public_key aggregate_verify.key_list

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

def Good (W : PublicKey → Prop) (E : Prop) (l : KeySlice) : Prop := (∀ x ∈ l.val, W x.1) ∧ E

def OrShortAt {α : Type} (p : Prop) (S : ℕ → Prop) (r : core.result.Result α ListError) (R : α → Prop) : Prop :=
  match r with
  | .Ok x => p ∧ R x
  | .Err e => ¬ p ∧ ∃ i, e = .Short i ∧ S i.val

def ShortAt (W : PublicKey → Prop) (E : Prop) (l : KeySlice) (k : ℕ) : Prop :=
  k ≤ l.val.length ∧ (∀ x ∈ l.val.take k, W x.1) ∧ ((∃ x ∈ (l.val.drop k).head?, ¬ W x.1) ∨ ¬ E)

theorem shards_spec [aggregate_verify.Ext] {R : Type} (inst : register.fast.Runner R) (runner : R) (p σ) (l : KeySlice) (per : Usize)
    {W E} (D : ℕ → alloc.vec.Vec U64 → Prop) (hne : l.val ≠ []) (hn : l.val.length ≤ 16128) (h1 : 1 ≤ per.val)
    (hs : ∀ t (l' : KeySlice) (first : Usize), first.val = per.val * t → per.val * t < l.val.length →
      l'.val = (l.val.drop (per.val * t)).take per.val →
      shard inst .Module p σ l' first runner ⦃ r =>
        OrShortAt (Good W E l') (fun i => ∃ k, i = first.val + k ∧ ShortAt W E l' k) r (D t) ⦄) :
    shards inst .Module p σ l per runner ⦃ r => OrShortAt (Good W E l) (ShortAt W E l) r fun ds =>
      l.val.length ≤ per.val * ds.val.length ∧ per.val * ds.val.length < l.val.length + per.val ∧
        ∀ t < ds.val.length, D t ds.val[t]! ⦄ := by
  unfold shards shards_loop
  refine loop.spec_decr_nat (fun x => l.val.length - x.2.val)
    (fun x => x.2.val = min l.val.length (per.val * x.1.val.length) ∧ per.val * x.1.val.length < l.val.length + per.val ∧
      (∀ y ∈ l.val.take x.2.val, W y.1) ∧ (0 < x.2.val → E) ∧ ∀ t < x.1.val.length, D t x.1.val[t]!) _ _ _ ?_
    ⟨by simp, by have := List.length_pos_iff.2 hne; show per.val * 0 < _; omega, by simp, fun h => absurd h (by simp), by simp⟩
  rintro ⟨ds, a⟩ ⟨ha, hb, hW, hE, hD⟩
  simp only [shards_loop.body]
  dsimp only at ha hb hW hE hD
  split
  · rename_i hlt
    have hlt' : a.val < l.val.length := by simpa using hlt
    have ea : a.val = per.val * ds.val.length := by omega
    have hds : ds.val.length ≤ a.val := by rw [ea]; exact Nat.le_mul_of_pos_left _ h1
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have h3 : i3.val = min per.val (l.val.length - a.val) := by
      rw [hi3, core.cmp.impls.OrdUsize.min, ← show i2.val = l.val.length - a.val by simpa using hi2]
      split <;> rename_i q <;> simp only [UScalar.lt_equiv, UScalar.le_equiv] at q <;> omega
    step as ⟨b, hb'⟩
    step as ⟨s, hs1, hs2⟩
    have es : s.val = (l.val.drop a.val).take per.val := by
      rw [hs1, List.slice, show b.val - a.val = min per.val (l.val.drop a.val).length by rw [List.length_drop]; omega,
        ← List.take_eq_take_min]
    have et : l.val.take b.val = l.val.take a.val ++ s.val := by
      rw [hs1, List.slice, show b.val = a.val + (b.val - a.val) by omega, List.take_add, Nat.add_sub_cancel_left]
    step with hs ds.val.length s a ea (ea ▸ hlt') (ea ▸ es) as ⟨r, hr⟩
    cases r with
    | Ok v =>
      obtain ⟨⟨g1, g2⟩, hv⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨ds', hds'⟩
      have hl : ds'.val.length = ds.val.length + 1 := by simp [hds']
      refine ⟨by rw [hl, Nat.mul_succ]; omega, by rw [hl, Nat.mul_succ]; omega, fun y hy => ?_, fun _ => g2, fun t ht => ?_,
        by omega⟩
      · rw [et] at hy
        exact (List.mem_append.1 hy).elim (hW y) (g1 y)
      · rw [hds']
        by_cases c : t < ds.val.length
        · rw [getElem!_pos _ t (by simp; omega), List.getElem_append_left c, ← getElem!_pos ds.val t c]; exact hD t c
        · obtain rfl : t = ds.val.length := by omega
          simpa using hv
    | Err e =>
      obtain ⟨g, i, rfl, k, hik, hk1, hk2, hk3⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
      have sl : s.val.length ≤ l.val.length - a.val := by rw [es]; simp
      have sp : s.val.length ≤ per.val := by rw [es]; simp
      have kp : k ≤ per.val := by omega
      refine ⟨fun h => g ⟨fun x hx => h.1 x (List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ hx))), h.2⟩, i, rfl, ?_, ?_, ?_⟩
      · omega
      · intro x hx
        rw [hik, List.take_add] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hW x hx
        · refine hk2 x ?_
          rwa [es, List.take_take, min_eq_left kp]
      · rcases hk3 with ⟨x, hx, nx⟩ | ne
        · refine .inl ⟨x, ?_, nx⟩
          have hks : k < s.val.length := by
            by_contra c
            rw [List.drop_eq_nil_of_le (by omega)] at hx
            simp at hx
          rw [List.head?_drop] at hx ⊢
          rw [es, List.getElem?_take, if_pos (by omega), List.getElem?_drop] at hx
          rwa [hik]
        · exact .inr ne
  · rename_i hge
    have e : a.val = l.val.length := by have : ¬ a.val < l.val.length := by simpa using hge
                                        omega
    have := List.length_pos_iff.2 hne
    rw [e, List.take_length] at hW
    exact (spec_ok _).2 ⟨⟨hW, hE (by omega)⟩, by omega, hb, hD⟩

theorem list_class {n : ℕ} (lc ln : U8) (h : lc.val = (classOf n).lc ∧ ln.val = (classOf n).ln) :
    (lc = 8#u8 ∧ ln = 8#u8) ∨ (lc = 10#u8 ∧ ln = 10#u8) ∨ (lc = 14#u8 ∧ ln = 12#u8) := by
  rcases class_cases n with ⟨_, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at h <;> dsimp only at h
  · exact .inl ⟨by scalar_tac, by scalar_tac⟩
  · exact .inr (.inl ⟨by scalar_tac, by scalar_tac⟩)
  · exact .inr (.inr ⟨by scalar_tac, by scalar_tac⟩)

end Refine.Aggregate.Check.Mod
