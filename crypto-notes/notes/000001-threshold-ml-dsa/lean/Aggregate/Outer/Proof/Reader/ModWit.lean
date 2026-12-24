import Aggregate.Outer.Proof.Reader.ModWitLevels
import Aggregate.Outer.Proof.Reader.Wit
import Aggregate.Outer.Proof.Systems.Top
import Aggregate.Outer.Statement.Reader
open Aggregate.Iop.ClaimFold Aggregate.Iop.KeyLists

namespace Aggregate.Reader.Mod.Wit
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader.Wit
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes Entry Call)
open Aggregate.Iop.KeyLists (saltOf bitWords)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aggregate.Iop.Fields (K E2 E4)

noncomputable def F0 : Mod.Scheme.Fixed Nw where
  gen _ := ([], [])
  sign _ _ _ := none
  eA _ _ _ := 0
  absent := []
  root _ _ _ := 0
  dig _ _ := 0
  key _ := 0
  Ms _ _ _ _ _ := 0
  e := e2
  e4 := e4
  low2 := e2_apply
  low4 := e4_apply
  rows _ _ := True
  clear _ _ _ := 0
  ext _ _ _ _ := none

def com0 : Words Nw := ⟨Fin.ofNat _ (0x7d + 2 ^ 8 + 2 ^ 32) :: List.replicate 14 0, by decide⟩

def block16 : ℕ := (nonceBits ly16 kd17 + 63) / 64
def tail16 : ℕ := 172 + (block16 + words16)

def object0 : Bytes := 16 :: 0 :: 1 :: List.replicate (8 * tail16) 0

theorem pin16 : (pinOf own 16).ly = ly16 ∧ (pinOf own 16).cols = 42 := ⟨rfl, rfl⟩
theorem kind16 : kindOf own 16 = some kd17 := rfl

theorem sys16_ok (F : Mod.Scheme.Fixed Nw) (st : List Word) (hst : st.length ≤ 2 ^ kd17.sl) :
    (Mod.Scheme.sysOf F 16 st).Ok ∧ (Mod.Scheme.sysOf F 16 st).ly = ly16 ∧ (Mod.Scheme.sysOf F 16 st).gm = 401 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    Mod.Systems.pins_ok _ List.mem_cons_self
  refine ⟨⟨Fields.partsL_eq_zero, h3, h4, h5, h6, h7, h8, ?_, Nat.two_pow_pos _, h9, h10⟩, rfl, rfl⟩
  show (st.map _).length ≤ 2 ^ ly16.sl
  rw [List.length_map]
  exact hst

theorem core16 (S : Sys K E2 E4) (hS : S.Ok) (h1 : S.ly = ly16) (h2 : S.gm = 401) (id st : List Word) :
    ∃ t, (outerCheck 16 S kd17 42 id st (List.replicate (block16 + words16) 0)).on g0 = some t ∧ t.link.past.isSome := by
  have hb : nonceBits ly16 kd17 ≠ 0 := by decide +kernel
  have hm : (nonceBits ly16 kd17 + 63) / 64 = block16 := rfl
  obtain ⟨t, h, h'⟩ := ends16 S h1 h2 ⟨⟨16, none, 0, 0, id ++ 0 :: st.tail⟩, List.replicate block16 0, 0,
    List.replicate words16 0, fun _ _ => none, fun _ => none⟩ rfl (Nat.zero_add _)
    (by simp only [List.length_replicate, ← hm]; omega)
  refine ⟨t, ?_, h'.2.2 (.inr hb)⟩
  rw [← afterStatement_eq S kd17 42 hS (by rw [h1]; rfl) h2] at h
  unfold outerCheck
  simp only [h1, hm, List.take_replicate, List.drop_replicate, Nat.add_sub_cancel_left, Nat.le_add_right,
    inf_of_le_left]
  rw [if_pos ⟨by simp, by simp⟩, Calls.on_bind]
  exact congrArg (Option.map Prod.snd) h

theorem acc16 : Mod.Scheme.accWords 16 (fun _ => 0) = 1 :: List.replicate 183 0 := by decide +kernel

theorem opens0 : Opens com0 := by
  have hn : listSize com0 = 1 := by decide +kernel
  have hu : unitOf com0 := by unfold unitOf; decide +kernel
  unfold Opens totalOf weightOf
  simp only [hn, hu, if_true]
  refine ⟨by decide +kernel, by decide +kernel, le_rfl, by omega, rfl, by simp, by simp, by simp⟩

theorem steps0 {M : Bytes} (hM : M.length ≤ 207) (es : ℕ → Entries.Entry) (h : es 0 = entryOf [0, 1]) :
    Steps ⟨8, 8⟩ 1 1 (.one M) es := by
  have hb : (entryOf [0, 1]).bm = {0} := by decide
  refine ⟨trivial, hM, fun c hc => ?_, fun c hc => ?_⟩ <;> obtain rfl : c = 0 := by omega
  · rw [h, Mod.Indices.Class.Step4, hb]
    decide
  · rw [h]
    rfl

theorem stmt_length (F : Mod.Scheme.Fixed Nw) (nm : Names) : (Mod.Scheme.statement F com0 16 nm fun _ => 0).length ≤ 2 ^ kd17.sl := by
  unfold Mod.Scheme.statement
  rw [acc16]
  simp [payload, innerCount, shape, table, saltOf, bitWords, kd17, -List.reduceReplicate]

theorem e4_eq (F : Mod.Scheme.Fixed Nw) : F.e4 = e4 := Equiv.ext fun v => (F.low4 v).trans (e4_apply v).symm

variable {F : Mod.Scheme.Fixed Nw}

theorem accTrue (h : ∀ b t j x y, F.Ms b t j x y = 0) (nm : Names) :
    Mod.Scheme.AccTrue F 16 (Mod.Scheme.statement F com0 16 nm fun _ => 0) nm := by
  have hel : ∀ i, 1 ≤ i → i ≤ 45 → (F.e4 fun l : Fin 4 =>
      (Mod.Scheme.statement F com0 16 nm fun _ => 0).getD (32 + 4 * i + l) 0) = 0 := fun i h1 h2 => by
    rw [e4_eq]
    refine (congrArg e4 (funext fun l => ?_)).trans e4_zero
    have hl := l.2
    unfold Mod.Scheme.statement
    rw [acc16, List.getD_append _ _ _ _ (by simp [saltOf, -List.reduceReplicate]; omega),
      List.getD_append_right _ _ _ _ (by simp [saltOf, -List.reduceReplicate]; omega)]
    have : 32 + 4 * i + l - ([1, 65535] ++ List.ofFn (F.key 16) ++ (List.range 7).map (fun i => com0.at (1 + i)) ++
        saltOf com0 ++ List.replicate 9 0).length = (4 * i + l - 1) + 1 := by simp [saltOf, -List.reduceReplicate]; omega
    rw [this, List.getD_cons_succ, getD_zeros]
    rfl
  have hnv : Mod.Scheme.nv 16 = 45 := by decide +kernel
  have hMU : (pinOf own 16).MU + (pinOf own 16).M + 3 = 42 := by decide +kernel
  unfold Mod.Scheme.AccTrue
  simp only
  rw [hel (Mod.Scheme.nv 16) (by omega) (by omega)]
  have h1 : ∀ st P, (Mod.Scheme.sysOf F 16 st).tab P = 0 := fun st P => by simp [Sys.tab, Mod.Scheme.sysOf, Pin.sys, h 16]
  rw [h1, zero_add, entrySum]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have hty : a.ty = 14 := by
    simp only [MessageClaim.mtEntries, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ha
    rfl
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ ⟨(pinOf own 16).MU + (pinOf own 16).M + 3, by omega⟩) ?_) _
  have hp : place (pinOf own 16).MU (pinOf own 16).M a ⟨(pinOf own 16).MU + (pinOf own 16).M + 3, by omega⟩ =
      true := by
    simp [place, hty, show ¬ (pinOf own 16).MU + (pinOf own 16).M + 3 < (pinOf own 16).MU by omega]
    rfl
  beta_reduce
  rw [hp, hel _ (by simp only [hMU, hnv]; omega) (by simp only [hMU, hnv]; omega), add_zero]
  exact CharTwo.add_self_eq_zero (1 : E4)

theorem accepts (h : ∀ b t j x y, F.Ms b t j x y = 0) {M : Bytes} (hM : M.length ≤ 207) :
    ((parse F u0 ⟨com0, .one M, object0⟩).on g0).isSome := by
  have hn : listSize com0 = 1 := by decide +kernel
  have hs : classOf 1 = ⟨8, 8⟩ := rfl
  have hk : innerCount 16 = 1 := rfl
  have he : entryLen 1 = 2 := rfl
  have hz : Mod.Scheme.cz 16 = 19 := rfl
  have hT : tail16 ≤ 172 + 7379 := by decide +kernel
  have hd : ∀ l : Bytes, (16 :: 0 :: 1 :: l).drop (1 + 1 * 2) = l := fun _ => rfl
  have first (l : Bytes) : (16 :: l).headD 0 = 16 := List.headD_cons
  have pick {α β : Type} (x : α) (y : β) (f) : (some x).elim y f = f x := Option.elim_some ..
  obtain ⟨c, ec⟩ : ∃ c, c = com0 := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = object0 := ⟨_, rfl⟩
  rw [← ec, ← ey, parse]
  simp only [Calls.on]
  rw [ec, ey, object0]
  simp only [hn, hs, first, hk, he, hz, kind16, pin16.2, hd, wordsOf_zeros, pt_zeros, pick]
  have hm : 1 + 1 * 2 + 8 * (4 * (19 + 24) + 7379) ≤ maxLen 1 := by
    simp [maxLen, hs, he, maxWords, List.lookup, table, Mod.Scheme.cz, shape]
  have h0 : 172 ≤ tail16 := Nat.le_add_right _ _
  rw [if_pos ⟨rfl, opens0, ⟨by simp [table], rfl, le_rfl, by omega⟩, by simp,
    by (simp only [List.length_cons, List.length_replicate]; omega), by simp, by (rw [List.length_replicate]; omega),
    steps0 hM _ rfl, accTrue h _⟩,
    Calls.on_bind, List.drop_replicate, show tail16 - 4 * (19 + 24) = block16 + words16 from
      by unfold tail16; omega]
  have key : ∀ nm id {β : Type} (f : Tx → Chain Srt → β), ((Calls.on g0 (outerCheck 16
      (Mod.Scheme.sysOf F 16 (Mod.Scheme.statement F com0 16 nm fun _ => 0)) kd17 42 id
      (Mod.Scheme.statement F com0 16 nm fun _ => 0) (List.replicate (block16 + words16) 0))).bind
        fun a => a.link.past.map (f a)).isSome := fun nm id _ f => by
    have hS := sys16_ok F _ (stmt_length F nm)
    obtain ⟨t, h1, h2⟩ := core16 _ hS.1 hS.2.1 hS.2.2 id (Mod.Scheme.statement F com0 16 nm fun _ => 0)
    rw [h1]
    simpa using h2
  exact key _ _ _

end Aggregate.Reader.Mod.Wit
