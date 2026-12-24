import Aggregate.Decoder.Proof.Routine
import Aggregate.More.Proof.Core
import Aggregate.More.Proof.Free
import Aggregate.More.Statement.Outer
import Aggregate.Outer.Witness.Accepts
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fields Aggregate.Iop.Mod.Compiled Aggregate.More.Proof

/-! # The outer verifier of the other forms extracts -/

set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.More
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Outer Aggregate.Bridge
open Aggregate.Iop.CompileOuter (Words wordGame stmtOf)
open Aggregate.Iop.Mod.Compiled (kindOf pinOf wordBuild checkOf)

variable {Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4} {len : Cls → ℕ}

theorem costs_all : ∀ x ∈ mine, classCost 1 x.1.ly x.2 ≤ 1701 ∧ x.2.sl ≤ 10 := by decide +kernel

theorem check_calls (x : Claim) (π) : (check Ms len x π).Costs (wt 1) (fun _ => True) 1700 := by
  unfold check
  split
  · cases e : Mod.Compiled.kindOf pinned x.cls with
    | none => trivial
    | some kd =>
      have := (costs_all _ (pin_mem (fun _ h => h) e)).1
      rw [Option.elim_some]
      refine Calls.Costs.last (fun _ => trivial) (Calls.Costs.mono (P := fun _ => True) ?_
        (Nat.le_sub_of_add_le (b := 1) (c := 1701) ((Nat.add_comm _ _).le.trans this)) fun _ x => x)
      unfold Reader.outerCheck
      dsimp only
      split
      · exact Calls.Costs.last (fun _ => trivial) (spends_afterStatement 1 _ kd _ _)
      · trivial
  · trivial

theorem priced {b : Cls} {kd : Kind} (hk : Mod.Compiled.kindOf pinned b = some kd) {lv : Lv} (hl : kd.levels.head? = some lv) :
    Decode.Priced kd.mu lv (countsAt lv) 95 := by
  obtain ⟨c, hc, e⟩ := List.mem_map.1 (pin_mem (fun _ h => h) hk)
  obtain rfl : c.kind = kd := congrArg Prod.snd e
  exact (by simp only [Decode.Priced]; decide +kernel :
    ∀ c ∈ systems, ∀ l ∈ c.kind.levels.head?, Decode.Priced c.kind.mu l (countsAt l) 95) c hc lv hl
theorem decodes {b : Cls} {kd : Kind} (hk : Mod.Compiled.kindOf pinned b = some kd) {lv : Lv} (hl : kd.levels.head? = some lv)
    (Wit : (ℕ → K) → Prop) (f) (h : ∃ W ∈ Candidates Fields.cm kd.mu lv f, Wit W) :
    Wit (Decode.listDecode kd.mu lv (countsAt lv) 95 Wit f) := Decode.listDecode_ok (priced hk hl) h

theorem bounds (hlen : Fits len) : (keyed Ms len).Bounds { nums 241 with nb := 201326590 } 1701 := by
  refine compile_free (G := Mod.Compiled.game pinned (wordGame Nw e2 e4 Ms len) (Mod.Compiled.wordBuild pinned Nw e2 e4 Ms len)) _ (cut [])
    (compiles.1 _ _ _ _ (compiles.2 Nw e2 e4 Ms len hlen).1 (compiles.2 Nw e2 e4 Ms len hlen).2)
    (nums_ok 241) ⟨fun x π => ⟨by simp, fun w => calls_via _ ?_⟩, fun x π R D ⟨w, hw, hacc⟩ _ hno => ?_⟩
  · simpa using Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) (calls_prog (check_calls x π))
      fun _ => trivial
  obtain ⟨a, ha, hb⟩ := ends_bind (p := prog (check Ms len x π)) (f := fun a => .ret (a ≠ none)) (ends_via _ hacc)
  obtain ⟨ch, rfl⟩ : ∃ r, a = some r := Option.ne_none_iff_exists'.1 (of_eq_true hb)
  have he := ends_prog ha
  have hon : (check Ms len x π).on (fun c => (R (some (cv w), c)).getD 0) = some ch := on_of_ends he
  unfold check at he
  split at he
  swap
  · cases he
  rename_i hc
  cases hk : Mod.Compiled.kindOf pinned x.cls with
  | none => rw [hk] at he; cases he
  | some kd =>
    rw [hk] at he
    obtain ⟨t, h', e⟩ := Calls.ends_bind.1 he
    obtain ⟨T, rfl, hp⟩ := Option.bind_eq_some_iff.1 (show t.bind _ = some ch from e)
    have small : len x.cls + 13 ≤ Nw := by
      have := (hlen _ kd hk).trans (Nat.pow_le_pow_right (by norm_num) (costs_all _ (pin_mem (fun _ h => h) hk)).2)
      unfold Nw; omega
    let u : Val := fun j => if h : j.val < 8 then x.id ⟨j, h⟩ else 0
    let R₁ : Log := fun c => if c.label = .keys then some u else R (some (cv w), c)
    have off : ∀ c : Cell Srt, c.label ≠ .keys → R (some (cv w), c) = R₁ c := fun c h => (if_neg h).symm
    have hu : cv u = x.id := funext fun j => dif_pos j.2
    obtain ⟨a1, a2, a3⟩ := core5_sound (D := R₁) (com := cut []) (u := u) pinned (fun _ h => h) Ms len hk (if_pos rfl)
      hc.1 hc.2 small (hu ▸ (core5_noList _ _ _ _ _ _ _).ends off h') hp
    refine ⟨cv w, _, R₁, rfl, off, a3, fun hf => hno ⟨kd, hk, ?_⟩⟩
    unfold Game.Finds at hf
    dsimp only at hf
    rw [a1, Mod.Compiled.game_some _ _ _ hk, finds_iff] at hf
    obtain ⟨W, ⟨lv, hlv, hW⟩, hwit⟩ := hf
    show (x.sys Ms kd).Witness ((R x.name).elim 0 _)
    rw [hw, Option.elim_some, extract, hon, Option.elim_some, hk]
    simp only [Option.bind_some, show kd.levels.head? = some lv from hlv, Option.map_some, Option.getD_some]
    refine decodes hk hlv _ _ ⟨W, hW, ?_⟩
    have : sysOf pinned (Mod.Compiled.wordBuild pinned Nw e2 e4 Ms len) x.cls (cut []) ch.start.msg = x.sys Ms kd := by
      rw [sysOf, hk, Claim.sys, ← a2]; rfl
    rw [← this]
    cases ch <;> exact hwit

theorem Proof.extracts : Extracts := fun _ _ hlen n P hP =>
  ((bounds hlen).1 n P hP).trans (le_of_eq (by simp [nums]; ring))

theorem Proof.extractsQuantum : ExtractsQuantum := by
  intro Ms len hlen i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell Srt)) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@(bounds hlen).2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [nums, div_eq_mul_inv]

end Aggregate.More

set_option maxRecDepth 4000
namespace Aggregate.Reader.Wit
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

def lvWords (cols : ℕ) : ℕ → ℕ → List Lv → ℕ
  | _, _, [] => 0
  | _, before, [lv] => (8 + (lv.k - 1) * 28 + (2 ^ (before - lv.k) + 2 ^ (before - lv.k) + lv.k * 2 + (2 * 2 ^ lv.k - 2 +
      ((before - lv.k + lv.rate) * 4 + (before - lv.k) * 4))))
  | i, before, lv :: lv' :: more => (8 + (lv.k - 1) * 28 + (4 + lv.k * 2 + (20 + ((if i = 0 then cols else 2 * 2 ^ lv.k) +
      (before - lv.k + lv.rate) * 4)))) + lvWords cols (i + 1) (before - lv.k) (lv' :: more)
def lvBits : ℕ → List Lv → ℕ
  | _, [] => 0
  | before, [lv] => foldBits (lv.k - 1) + (width lv.gq + (before - lv.k) * width (powG 2))
  | before, lv :: lv' :: more => (foldBits (lv.k - 1) + width lv.gq) + lvBits (before - lv.k) (lv' :: more)
def fineB (n : ℕ) (lv : Lv) : Bool := decide (0 < lv.t) && decide (lv.t ≤ 36) && decide (lv.gq / 64 < 8) && decide (n + lv.rate ≤ 28)
theorem fine_of {n lv} (h : fineB n lv = true) : Fine n lv := by
  simp only [fineB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def lvOk : ℕ → List Lv → Bool
  | _, [] => false
  | before, [lv] => fineB (before - lv.k) lv
  | before, lv :: lv' :: more => fineB (before - lv.k) lv && lvOk (before - lv.k) (lv' :: more)

theorem z_levels (cols : ℕ) (om0 : (ℕ → E2) → E2) : ∀ (ls : List Lv) (i before : ℕ) (st : St E2 5),
    lvOk before ls = true → st.claim = 0 → st.hv = 0 →
    Z (Ref.levels cols om0 i before ls 0 st) (lvWords cols i before ls) (lvBits before ls) fun _ => True
  | [], _, _, _, h, _, _ => by simp [lvOk] at h
  | [lv], i, before, st, h, h1, h2 => by
    rw [Ref.levels]; exact z_lastLevel cols om0 i before lv st (fine_of h) h1 h2
  | lv :: lv' :: more, i, before, st, h, h1, h2 => by
    rw [Ref.levels]
    rw [lvOk, Bool.and_eq_true] at h
    exact Z.bind _ _ (z_nextLevel cols i before lv st (fine_of h.1) h1 h2)
      (fun x hx => hx.1 ▸ z_levels cols om0 (lv' :: more) (i + 1) (before - lv.k) x.2 h.2 hx.2.1 hx.2.2) rfl rfl

def allWords (ly : Layout) (kd : Kind) (cols : ℕ) : ℕ :=
  1 + (4 + (20 + (words3 ly + (words6 ly + lvWords cols 0 kd.mu kd.levels))))
def Good (ly : Layout) (kd : Kind) : Prop :=
  powG (13 + ly.fv) / 64 < 8 ∧ ly.fv ≤ 32 ∧ powG (ly.m + 7) / 64 < 8 ∧ ly.m ≤ 35 ∧ kd.gm / 64 < 8 ∧ ly.sl ≤ 37 ∧ 8 ≤ ly.sl ∧
    lvOk kd.mu kd.levels = true ∧ nonceBits ly kd = bits3 ly + (bits6 ly kd.gm + lvBits kd.mu kd.levels) ∧ nonceBits ly kd ≠ 0
instance (ly kd) : Decidable (Good ly kd) := by unfold Good; infer_instance
theorem good_all : ∀ x ∈ Aggregate.More.mine, Good x.1.ly x.2 := by decide +kernel

theorem endsAll (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) (h2 : S.gm = kd.gm) (g : Good S.ly kd) :
    Ends (nonceBits S.ly kd) (Ref.afterStatement S kd cols) (allWords S.ly kd cols) (nonceBits S.ly kd) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := g
  unfold Ref.afterStatement allWords
  refine Ends.bind _ _ (z_recv _) (fun _ _ => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun root hr => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ z_points (fun pt _ => ?_) (Nat.zero_add _).symm (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun hv hh => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ (bits6 S.ly kd.gm + lvBits kd.mu kd.levels) (z_step3 S.ly g1 g2) (fun o ho => ?_) rfl g9
  rw [show o.2 = 0 from ho]
  have h6 := z_steps456 S o.1 g3 g4 (by rw [h2]; exact g5) g6 g7
  rw [h2] at h6
  refine Ends.bind _ (lvBits kd.mu kd.levels) h6 (fun c hc => ?_) rfl rfl
  rw [hr, hh, points_zero]
  refine Ends.bind (P := fun _ => True) 0 0 ?_ (fun _ _ => ends_finish _) (Nat.add_zero _).symm (Nat.add_zero _).symm
  exact z_levels cols c.2 kd.levels 0 kd.mu _ g8 hc rfl

theorem coreAll (b : Cls) (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) (hS : S.Ok) (hmu : S.ly.mu = kd.mu) (h2 : S.gm = kd.gm)
    (g : Good S.ly kd) (id st : List Word) :
    ∃ t, (outerCheck b S kd cols id st (List.replicate ((nonceBits S.ly kd + 63) / 64 + allWords S.ly kd cols) 0)).on g0 = some t ∧
      t.link.past.isSome := by
  have hb : nonceBits S.ly kd ≠ 0 := g.2.2.2.2.2.2.2.2.2
  obtain ⟨t, h, h'⟩ := endsAll S kd cols h2 g ⟨⟨b, none, 0, 0, id ++ 0 :: st.tail⟩, List.replicate ((nonceBits S.ly kd + 63) / 64) 0, 0,
    List.replicate (allWords S.ly kd cols) 0, fun _ _ => none, fun _ => none⟩ rfl (Nat.zero_add _)
    (by simp only [List.length_replicate]; omega)
  refine ⟨t, ?_, h'.2.2 (.inr hb)⟩
  rw [← afterStatement_eq S kd cols hS hmu h2] at h
  unfold outerCheck
  simp only [List.take_replicate, List.drop_replicate, Nat.add_sub_cancel_left, Nat.le_add_right, inf_of_le_left]
  rw [if_pos ⟨by simp, by simp⟩, Calls.on_bind]
  exact congrArg (Option.map Prod.snd) h
end Aggregate.Reader.Wit

namespace Aggregate.More
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Outer Aggregate.Bridge Aggregate.Reader.Wit

theorem Proof.accepts : Accepts := by
  refine ⟨fun _ _ _ => Nat.one_le_two_pow, fun Ms len hlen x kd hk h1 h0 => ⟨fun _ => some u0, ?_⟩⟩
  have hm := pin_mem (cs := pinned) (fun _ h => h) hk
  obtain ⟨p1, p2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := all_pin _ hm
  obtain ⟨t, e, ht⟩ := coreAll x.cls (x.sys Ms kd) kd (Mod.Compiled.pinOf pinned x.cls).cols
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, by
      show (x.stmt.map _).length ≤ 2 ^ (Mod.Compiled.pinOf pinned x.cls).ly.sl
      rw [List.length_map, h1, p2]; exact hlen _ kd hk, Nat.two_pow_pos _, h9, h10⟩ p1 rfl (good_all _ hm)
    (List.ofFn x.id) x.stmt
  refine ⟨List.replicate ((nonceBits (x.sys Ms kd).ly kd + 63) / 64 + allWords (x.sys Ms kd).ly kd (Mod.Compiled.pinOf pinned x.cls).cols) 0, u0, rfl, ?_⟩
  have h : (check Ms len x (List.replicate ((nonceBits (x.sys Ms kd).ly kd + 63) / 64 + allWords (x.sys Ms kd).ly kd (Mod.Compiled.pinOf pinned x.cls).cols) 0)).on g0 ≠ none := by
    rw [check, if_pos ⟨h1, h0⟩, hk, Option.elim_some, Calls.on_bind, e]
    simpa [Calls.on, Option.isSome_iff_ne_none] using ht
  rw [← eq_true h]
  exact ends_const _ (· ≠ none) _ _

end Aggregate.More
