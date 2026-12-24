import Aggregate.Outer.Proof.Reader.WitLevels
import Aggregate.Outer.Statement.Bytes
open Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

namespace Aggregate.Reader.Wit
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists
open Aggregate.Iop.Fields (K E2 E4)

noncomputable def F0 : Fixed Nw where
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
  clear _ _ _ _ := 0
  digit _ _ _ := 0
  bm _ _ _ := 0
  ext _ _ _ _ := none

def com0 : Words Nw := ⟨Fin.ofNat _ (0x77 + 2 ^ 8 + 2 ^ 32) :: List.replicate 14 0, by decide⟩

def block17 : ℕ := (nonceBits ly17 kd17 + 63) / 64
def tail17 : ℕ := 172 + (block17 + words17)

noncomputable def o0 : Given (each F0) := ⟨com0, .one [], 17 :: 0 :: 1 :: List.replicate (8 * tail17) 0⟩

theorem wordsOf_zeros : ∀ n, wordsOf (List.replicate (8 * n) 0) = List.replicate n 0
  | 0 => by simp [wordsOf, chunks8]
  | n + 1 => by
    have h : List.replicate (8 * (n + 1)) (0 : Fin 256) = 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 ::
        List.replicate (8 * n) 0 := rfl
    have := wordsOf_zeros n
    unfold wordsOf at this ⊢
    rw [h, chunks8, List.map_cons, List.replicate_succ]
    exact congrArg₂ _ (show (leWord [0, 0, 0, 0, 0, 0, 0, 0]).toFin = 0 by decide) this

theorem pt_zeros (n : ℕ) : pt (List.replicate n (0 : Word)) = fun _ => 0 := funext fun i => getD_zeros n i

theorem core17 (S : Sys K E2 E4) (hS : S.Ok) (h1 : S.ly = ly17) (h2 : S.gm = 401) (id st : List Word) :
    ∃ t, (outerCheck 17 S kd17 40 id st (List.replicate (block17 + words17) 0)).on g0 = some t ∧ t.link.past.isSome := by
  have hb : nonceBits ly17 kd17 ≠ 0 := by decide +kernel
  have hm : (nonceBits ly17 kd17 + 63) / 64 = block17 := rfl
  obtain ⟨t, h, h'⟩ := ends17 S h1 h2 ⟨⟨17, none, 0, 0, id ++ 0 :: st.tail⟩, List.replicate block17 0, 0,
    List.replicate words17 0, fun _ _ => none, fun _ => none⟩ rfl (Nat.zero_add _)
    (by simp only [List.length_replicate, ← hm]; omega)
  refine ⟨t, ?_, h'.2.2 (.inr hb)⟩
  rw [← afterStatement_eq S kd17 40 hS (by rw [h1]; rfl) h2] at h
  unfold outerCheck
  simp only [h1, hm, List.take_replicate, List.drop_replicate, Nat.add_sub_cancel_left, Nat.le_add_right,
    inf_of_le_left]
  rw [if_pos ⟨by simp, by simp⟩, Calls.on_bind]
  exact congrArg (Option.map Prod.snd) h

theorem acc17 : accWords 17 ⟨8, 8⟩ (fun _ => 0) = 1 :: List.replicate 179 0 := by decide +kernel

theorem accTrue (nm : ℕ → Entries.Entry × MsgList) :
    AccTrue F0 17 (stmtFor F0 (each F0) com0 17 nm fun _ => 0) ((each F0).mt ⟨8, 8⟩ 1 nm) := by
  have hs : (each F0).shape 17 = ⟨8, 8⟩ := rfl
  have hel : ∀ i, 1 ≤ i → i ≤ 44 → (F0.e4 fun l : Fin 4 =>
      (stmtFor F0 (each F0) com0 17 nm fun _ => 0).getD (32 + 4 * i + l) 0) = 0 := fun i h1 h2 => by
    refine (congrArg e4 (funext fun l => ?_)).trans e4_zero
    have hl := l.2
    unfold stmtFor statement
    rw [hs, acc17, List.getD_append _ _ _ _ (by simp [saltOf, -List.reduceReplicate]; omega),
      List.getD_append_right _ _ _ _ (by simp [saltOf, -List.reduceReplicate]; omega)]
    have : 32 + 4 * i + l - ([1, 65535] ++ List.ofFn (F0.key 17) ++ (List.range 7).map (fun i => com0.at (1 + i)) ++
        saltOf com0 ++ List.replicate 9 0).length = (4 * i + l - 1) + 1 := by simp [saltOf, -List.reduceReplicate]; omega
    rw [this, List.getD_cons_succ, getD_zeros]
    rfl
  have hnv : nv 17 = 44 := by decide +kernel
  have hMU : (pinOf 17).MU + (pinOf 17).M + 3 = 41 := by decide +kernel
  unfold AccTrue
  simp only
  rw [hel (nv 17) (by omega) (by omega)]
  have h1 : ∀ st P, (sysOf F0 17 st).tab P = 0 := fun st P => by simp [Sys.tab, sysOf, Pin.sys, F0]
  rw [h1, zero_add, entrySum]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have hty : a.ty = 14 := by
    simp only [each, mtEntries, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ha
    rfl
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ ⟨(pinOf 17).MU + (pinOf 17).M + 3, by omega⟩) ?_) _
  have hp : place (pinOf 17).MU (pinOf 17).M a ⟨(pinOf 17).MU + (pinOf 17).M + 3, by omega⟩ = true := by
    simp [place, hty, show ¬ (pinOf 17).MU + (pinOf 17).M + 3 < (pinOf 17).MU by omega]
    rfl
  beta_reduce
  rw [hp, hel _ (by simp only [hMU, hnv]; omega) (by simp only [hMU, hnv]; omega), add_zero]
  exact CharTwo.add_self_eq_zero (1 : E4)

theorem stmt_length (nm : ℕ → Entries.Entry × MsgList) :
    (stmtFor F0 (each F0) com0 17 nm fun _ => 0).length ≤ 2 ^ kd17.sl := by
  have hs : (each F0).shape 17 = ⟨8, 8⟩ := rfl
  have hk : (each F0).k 17 = 1 := rfl
  unfold stmtFor statement
  rw [hs, hk, acc17]
  simp [each, saltOf, bitWords, kd17, -List.reduceReplicate]

theorem opens0 : Opens com0 := by
  have hn : listSize com0 = 1 := by decide +kernel
  have hu : unitOf com0 := by unfold unitOf; decide +kernel
  unfold Opens totalOf weightOf
  simp only [hn, hu, if_true]
  refine ⟨by decide +kernel, by decide +kernel, le_rfl, by omega, rfl, by simp, by simp, by simp⟩

theorem steps0 (es : ℕ → Entries.Entry) (h : es 0 = entryOf [0, 1]) : (each F0).steps ⟨8, 8⟩ 1 1 (.one []) es := by
  have hb : (entryOf [0, 1]).bm = {0} := by decide
  refine ⟨trivial, Nat.zero_le _, fun c hc => ?_, fun c hc => ?_⟩ <;> obtain rfl : c = 0 := by omega
  · rw [h, Entry.Step4, hb]
    decide
  · rw [h]
    rfl

theorem accepts : ((parse F0 u0 o0).on g0).isSome := by
  have hn : listSize com0 = 1 := by decide +kernel
  have hs : classOf 1 = ⟨8, 8⟩ := rfl
  have hk : (each F0).k 17 = 1 := rfl
  have he : entryLen 1 = 2 := rfl
  have hz : cz ⟨8, 8⟩ = 19 := rfl
  have hkd : kindOf 17 = some kd17 := rfl
  have hT : tail17 ≤ 172 + 7333 := by decide +kernel
  have hd : ∀ l : Bytes, (17 :: 0 :: 1 :: l).drop (1 + 1 * 2) = l := fun _ => rfl
  unfold parse
  simp only [Calls.on, o0, hn, hs, List.headD_cons, hk, he, hz, hkd, hd, wordsOf_zeros, pt_zeros, Option.elim]
  have hm : 1 + 1 * 2 + 8 * (4 * (19 + 24) + 7333) ≤ maxLen F0 1 := by
    simp [maxLen, each, hs, he, hz, maxWords, List.lookup]
  have h0 : 172 ≤ tail17 := Nat.le_add_right _ _
  rw [if_pos ⟨rfl, opens0, ⟨by decide, rfl, le_rfl, by omega⟩, by simp,
    by (simp only [List.length_cons, List.length_replicate]; omega), by simp, by (rw [List.length_replicate]; omega),
    steps0 _ rfl, accTrue _⟩,
    Calls.on_bind, List.drop_replicate, show tail17 - 4 * (19 + 24) = block17 + words17 from
      by unfold tail17; omega]
  have key : ∀ nm id {β : Type} (f : Tx → Chain Srt → β), ((Calls.on g0 (outerCheck 17
      (sysOf F0 17 (stmtFor F0 (each F0) com0 17 nm fun _ => 0)) kd17 40 id
      (stmtFor F0 (each F0) com0 17 nm fun _ => 0) (List.replicate (block17 + words17) 0))).bind
        fun a => a.link.past.map (f a)).isSome := fun nm id _ f => by
    obtain ⟨t, h1, h2⟩ := core17 _ (sysOf_ok F0 hkd _ (stmt_length nm)).1 rfl rfl id
      (stmtFor F0 (each F0) com0 17 nm fun _ => 0)
    rw [h1]
    simpa using h2
  exact key _ _ _

end Aggregate.Reader.Wit
