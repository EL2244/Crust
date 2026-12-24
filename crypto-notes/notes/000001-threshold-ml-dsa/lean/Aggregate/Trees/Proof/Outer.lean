import Aggregate.More.Proof.Outer
import Aggregate.Trees.Statement.Form
open Aggregate.Iop.CompileOuter Aggregate.Iop.Fidelity Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Aggregate.More.Proof Aggregate.Reader

/-! # The outer proof of the tree extracts, and its check can accept -/

set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Outer Aggregate.Bridge Aggregate.Tree.Rec
open Aggregate.Iop.CompileOuter (Words wordGame stmtOf)
open Aggregate.Iop.Mod.Compiled (kindOf pinOf wordBuild checkOf)
open Aggregate.Iop.KeyLists (saltOf bitWords)

theorem length_fits : More.Fits length := by
  have : ∀ b : Cls, ((Mod.Compiled.kindOf More.pinned b).all fun kd => decide (length b ≤ 2 ^ kd.sl)) = true := by decide +kernel
  intro b kd hk
  have := this b
  rw [show Mod.Compiled.kindOf More.pinned b = some kd from hk] at this
  exact of_decide_eq_true this

variable {F : Fixed} {J : ℕ}

theorem fails : (check F J).plain.Fails 1702 fun R D =>
    (Mod.Compiled.game More.pinned (wordGame Nw e2 e4 F.Ms length) (Mod.Compiled.wordBuild More.pinned Nw e2 e4 F.Ms length)).Err R D ∨
    (Mod.Compiled.game More.pinned (wordGame Nw e2 e4 F.Ms length)
      (Mod.Compiled.wordBuild More.pinned Nw e2 e4 F.Ms length)).system.sys.ST D := by
  refine ⟨fun x π => ⟨by simp, fun id => ⟨by simp, fun u => ?_⟩⟩, fun x π R D ⟨id, hid, u, hu, hacc⟩ hD hno => ?_⟩
  · dsimp only
    split_ifs
    · simpa using Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
        (calls_prog (More.check_calls (x.core F id) (x.words.drop 184))) fun _ => trivial
    · trivial
  dsimp only at hacc
  split_ifs at hacc with hx
  swap
  · exact (of_eq_true hacc).elim
  by_cases hc : x.shown = x.com
  swap
  · exact .inr ⟨.keys x.shown, .keys x.com, u, id, fun e => hc (Cell.keys.inj e), hD _ _ hu, hD _ _ hid, rfl,
      congrArg Sum.inr hx.1⟩
  obtain ⟨a, ha, hb⟩ := ends_bind (p := prog (More.check F.Ms length (x.core F id) (x.words.drop 184)))
    (f := fun a => .ret (a ≠ none)) hacc
  obtain ⟨ch, rfl⟩ : ∃ r, a = some r := Option.ne_none_iff_exists'.1 (of_eq_true hb)
  have he := ends_prog ha
  have hon : (More.check F.Ms length (x.core F id) (x.words.drop 184)).on (fun c => (R c).getD 0) = some ch :=
    on_of_ends he
  unfold More.check at he
  split at he
  swap
  · cases he
  rename_i hs
  cases hk : Mod.Compiled.kindOf More.pinned x.cls with
  | none => rw [show (x.core F id).cls = x.cls from rfl, hk] at he; cases he
  | some kd =>
    rw [show (x.core F id).cls = x.cls from rfl, hk] at he
    obtain ⟨t, h', e⟩ := Calls.ends_bind.1 he
    obtain ⟨T, rfl, hp⟩ := Option.bind_eq_some_iff.1 (show t.bind _ = some ch from e)
    have small : length x.cls + 13 ≤ Nw := by
      have := (length_fits _ kd hk).trans (Nat.pow_le_pow_right (by norm_num)
        (More.costs_all _ (More.pin_mem (fun _ h => h) hk)).2)
      unfold Nw; omega
    obtain ⟨a1, a2, a3⟩ := More.core5_sound (D := R) (com := x.com) (u := id) More.pinned (fun _ h => h) F.Ms length hk hid
      hs.1 hs.2 small h' hp
    refine .inl ⟨_, a3, fun hf => hno ⟨hc, hx.2, kd, hk, ?_⟩⟩
    unfold Game.Finds at hf
    dsimp only at hf
    rw [a1, Mod.Compiled.game_some _ _ _ hk, finds_iff] at hf
    obtain ⟨W, ⟨lv, hlv, hW⟩, hwit⟩ := hf
    show ((x.core F id).sys F.Ms kd).Witness (More.extract F.Ms length R D (x.core F ((R (.keys x.com)).getD 0)) _)
    rw [show R (.keys x.com) = some id from hid, Option.getD_some, More.extract, hon, Option.elim_some,
      show (x.core F id).cls = x.cls from rfl, hk]
    simp only [Option.bind_some, show kd.levels.head? = some lv from hlv, Option.map_some, Option.getD_some]
    refine More.decodes hk hlv _ _ ⟨W, hW, ?_⟩
    have : Mod.Compiled.sysOf More.pinned (Mod.Compiled.wordBuild More.pinned Nw e2 e4 F.Ms length) x.cls x.com ch.start.msg =
        (x.core F id).sys F.Ms kd := by
      rw [Mod.Compiled.sysOf, hk, More.Claim.sys, ← a2]; rfl
    rw [← this]
    cases ch <;> exact hwit

theorem bounds : ((check F J).keyed cv).Bounds { nums 241 with nb := 201326590 } 1703 :=
  Proof.compile Srt _ _ _ _ (check F J) cv 1702 (compiles.1 _ _ _ _ (compiles.2 Nw e2 e4 F.Ms length length_fits).1
    (compiles.2 Nw e2 e4 F.Ms length length_fits).2) (nums_ok 241) fails

theorem Proof.extracts : Extracts := fun F J => by
  have h := bounds (F := F) (J := J)
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [error, nums]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell Srt)) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [quantumError, nums, div_eq_mul_inv]

/-! ## A control at system 157: zero matrices, zero words and a constant hash -/
section Control
open Aggregate.Reader.Wit Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

def ly157 : Layout := ⟨18, 6, 0, 46, 1, 12, 8, 36864⟩
def kd157 : Kind := ⟨18, 8, 401, [⟨6, 13, 218, 18, 390907, 853⟩, ⟨4, 17, 87, 14, 93260, 469738⟩]⟩
def words157 : ℕ := 1 + (4 + (20 + (words3 ly157 + (words6 ly157 + 1113))))
def block157 : ℕ := (nonceBits ly157 kd157 + 63) / 64

theorem ends157 (S : Sys K E2 E4) (h1 : S.ly = ly157) (h2 : S.gm = 401) :
    Wit.Ends (nonceBits ly157 kd157) (Ref.afterStatement S kd157 55) words157 (nonceBits ly157 kd157) := by
  unfold Ref.afterStatement
  rw [h1]
  refine Ends.bind _ _ (z_recv _) (fun _ _ => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun root hr => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ z_points (fun pt _ => ?_) (Nat.zero_add _).symm (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun hv hh => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ (nonceBits ly157 kd157 - bits3 ly157) (z_step3 ly157 (by decide +kernel) (by decide +kernel))
    (fun o ho => ?_) rfl (by decide +kernel)
  rw [show o.2 = 0 from ho]
  have h6 := z_steps456 S o.1 (by rw [h1]; decide +kernel) (by rw [h1]; decide) (by rw [h2]; decide)
    (by rw [h1]; decide) (by rw [h1]; decide)
  rw [h1, h2] at h6
  refine Ends.bind 1113 (nonceBits ly157 kd157 - bits3 ly157 - bits6 ly157 401) h6 (fun c hc => ?_) rfl (by decide +kernel)
  rw [hr, hh, points_zero]
  refine Ends.bind (P := fun _ => True) 0 0 ?_ (fun _ _ => ends_finish _) (Nat.add_zero _).symm
    (Nat.add_zero _).symm
  exact Z.bind _ _ (z_nextLevel 55 0 18 ⟨6, 13, 218, 18, 390907, 853⟩ _ (by unfold Fine; decide) hc rfl)
    (fun x hx => hx.1 ▸ z_lastLevel 55 c.2 1 12 ⟨4, 17, 87, 14, 93260, 469738⟩ x.2 (by unfold Fine; decide)
      hx.2.1 hx.2.2) (by decide +kernel) (by decide +kernel)

theorem core157 (S : Sys K E2 E4) (hS : S.Ok) (h1 : S.ly = ly157) (h2 : S.gm = 401) (id st : List Word) :
    ∃ t, (Reader.outerCheck 157 S kd157 55 id st (List.replicate (block157 + words157) 0)).on g0 = some t ∧ t.link.past.isSome := by
  have hb : nonceBits ly157 kd157 ≠ 0 := by decide +kernel
  have hm : (nonceBits ly157 kd157 + 63) / 64 = block157 := rfl
  obtain ⟨t, h, h'⟩ := ends157 S h1 h2 ⟨⟨157, none, 0, 0, id ++ 0 :: st.tail⟩, List.replicate block157 0, 0,
    List.replicate words157 0, fun _ _ => none, fun _ => none⟩ rfl (Nat.zero_add _)
    (by simp only [List.length_replicate, ← hm]; omega)
  refine ⟨t, ?_, h'.2.2 (.inr hb)⟩
  rw [← afterStatement_eq S kd157 55 hS (by rw [h1]; rfl) h2] at h
  unfold Reader.outerCheck
  simp only [h1, hm, List.take_replicate, List.drop_replicate, Nat.add_sub_cancel_left, Nat.le_add_right,
    inf_of_le_left]
  rw [if_pos ⟨by simp, by simp⟩, Calls.on_bind]
  exact congrArg (Option.map Prod.snd) h

/-- The statement for one key that signed the empty message at depth 1. -/
def st157 : List Word :=
  [1, 65535] ++ List.replicate 214 0 ++ [1, 0, 0, 0] ++ (selWords []).map BitVec.toFin ++ List.replicate 7 0 ++ [66]

theorem accepts_of {F : Fixed} {x : Claim} (hb : x.cls = 157) (len : (x.statement F).length = 255)
    (hw : x.words.drop 184 = List.replicate (block157 + words157) 0) (hfit : x.Fits F 1) :
    Outer.Ends (fun _ => some u0) ((system F 1).verify x ()) True := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := More.pins_ok More.tree[0] (by simp [More.systems])
  have e0 : x.core F u0 = ⟨cv u0, 157, x.statement F⟩ := by rw [Claim.core, hb]
  have h0 : (x.statement F).head? = some 1 := rfl
  generalize hst : x.statement F = st at len e0 h0
  obtain ⟨t, e, ht⟩ := core157 (More.Claim.sys F.Ms ⟨cv u0, 157, st⟩ kd157)
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, (List.length_map _).trans_le (len.trans_le (show 255 ≤ 2 ^ 8 by decide)),
      Nat.two_pow_pos _, h9, h10⟩ rfl rfl (List.ofFn (cv u0)) st
  refine ⟨u0, rfl, u0, rfl, u0, rfl, ?_⟩
  have h : (More.check F.Ms length (x.core F u0) (x.words.drop 184)).on g0 ≠ none := by
    rw [e0, More.check, if_pos ⟨len, h0⟩, show Mod.Compiled.kindOf More.pinned 157 = some kd157 from rfl, Option.elim_some, on_bind, hw]
    show Option.bind ((Reader.outerCheck 157 _ kd157 55 (List.ofFn (cv u0)) st _).on g0) _ ≠ none
    rw [e]
    simpa [Option.isSome_iff_ne_none] using ht
  rw [← eq_true h]
  show Outer.Ends _ (Common.Prog.via _ (if cv u0 = cv u0 ∧ x.Fits F 1 then _ else _)) _
  rw [if_pos ⟨rfl, hfit⟩]
  exact ends_const _ (· ≠ none) _ _

theorem Proof.accepts : Accepts := by
  obtain ⟨n, hN⟩ : ∃ n, n = block157 + words157 := ⟨_, rfl⟩
  let F : Fixed := ⟨0, 0, fun _ => [], 0, 0, onRequest⟩
  let com : Words Nw := ⟨[Fin.ofNat _ (0x6f + 2 ^ 8 + 2 ^ 32)], by decide⟩
  let x : Claim := ⟨com, com, [], 157 :: 1 :: 1 :: List.replicate (8 * (184 + n)) 0⟩
  have hn : listSize x.shown = 1 := (by decide +kernel : listSize com = 1)
  have hw : x.words = List.replicate (184 + n) 0 := by
    rw [Claim.words, hn]; exact wordsOf_zeros _
  have hsig : x.signers = {0} := by
    rw [Claim.signers, hn]
    exact (filter_congr (q := fun j => (1 : ℕ).testBit j) fun j hj => by
      rw [show 2 + j / 8 = 2 by have := mem_range.1 hj; omega, Nat.mod_eq_of_lt (mem_range.1 hj)]; rfl).trans (by decide)
  have hst : x.statement F = st157 := by
    rw [Claim.statement, hn, hw, List.take_replicate, min_eq_left (Nat.le_add_right _ _), hsig]
    show [1, 65535] ++ List.ofFn (0 : Fin 7 → Word) ++ (List.range 7).map (fun i => com.at (1 + i)) ++ saltOf com ++
      List.replicate 9 0 ++ List.replicate 184 0 ++ bitWords {0} 4 ++ (selWords []).map BitVec.toFin ++
      List.ofFn (0 : Fin 7 → Word) ++ [KeyLists.wd 66] = _
    decide +kernel
  have len : st157.length = 255 := by decide +kernel
  have hfit : x.Fits F 1 := by
    refine ⟨hn.ge, by rw [hn]; norm_num, ⟨_, rfl, by rw [hn]; rfl⟩, by rw [hsig]; simp, by rw [hsig, hn]; simp,
      Nat.zero_le _, le_rfl, by rw [hw, List.length_replicate]; omega, ?_⟩
    show (0 : E4) = Fold.el _ _ _
    have z : ∀ l ∈ List.range 4, st157.getD (32 + 4 * 45 + l) 0 = 0 := by decide +kernel
    rw [hst, List.map_congr_left (g := fun _ => 0) fun l hl => by simp only [z l hl]; simp [Fields.word]]
    simp [Fold.el, Transcript.elem, List.range_succ, sum_range_succ, ← embAlg_apply]
  exact ⟨F, 1, x, _, accepts_of rfl ((congrArg List.length hst).trans len)
    (by rw [hw, List.drop_replicate, Nat.add_sub_cancel_left, hN]) hfit⟩
end Control

theorem fits_of {F J} {p : Prop} {x : Claim} {w} (h : Relation F J (if p then x else { x with bytes := [] }) w) :
    p ∧ Relation F J x w := by
  split_ifs at h with hp
  · exact ⟨hp, h⟩
  · obtain ⟨o, ho, -⟩ := h.2.1.2.2.1
    cases (show circuitOf 0 = none by decide).symm.trans ho

end Aggregate.Tree
