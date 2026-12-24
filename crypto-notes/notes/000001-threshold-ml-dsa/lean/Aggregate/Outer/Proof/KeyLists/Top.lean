import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.MessageClaim.Top
import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Outer.Statement.KeyLists
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Classical Finset Aggregate.Iop.Chains Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Decode

namespace Aggregate.Iop.KeyLists

variable {Nw : ℕ} (F : Fixed Nw) (X : Form Nw)

theorem indicesOf_build (hN : 1 ≤ Nw) {suite : ℕ} (hs : suite < 2 ^ 8) {l : Lst}
    (hl : l.length ≤ 16320) (ps : List Vals) (σ : Salt) :
    listSize (build F suite l ps σ) = l.length := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [listSize, build, Words.at, List.cons_append, List.take_succ_cons, List.getD_cons_zero,
    wd, Fin.val_ofNat]
  split_ifs <;> omega

theorem getD_word (st : List Word) (i : ℕ) :
    (st.map fun w => Fields.word w.val).getD i 0 = Fields.word (st.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases st[i]? <;> simp [Fields.word]

variable [Fintype (Cell (sorts (wordSorts Nw) Fields.K))]

theorem extOk_pinned {Nw : ℕ} (F : Fixed Nw) (X : Form Nw) {sol : Solver} (hs : sol.Ok) :
    ExtOk (pinned F X sol) X := by
  intro b l m f kd hk lv hl _ hw
  obtain ⟨m', B, M, h1, h2⟩ := hs b kd hk lv hl
  obtain ⟨rest, hr⟩ : ∃ rest, kd.levels = lv :: rest := by
    cases h : kd.levels with
    | nil => rw [h] at hl; cases hl
    | cons a rest => rw [h] at hl; cases hl; exact ⟨rest, rfl⟩
  have hc : levelsOk _ _ _ kd.mu kd.levels := (Levels.classes_ok _ (List.of_mem_zip (pin_mem hk)).2).2
  rw [hr] at hc
  obtain ⟨c1, ⟨-, c2, c3, -, -, c4, c5, -⟩, -⟩ := hc
  refine ⟨_, ?_, (ext_gs _ _ kd.mu m' B M lv _ _ f cm_injOn_rows c1 c2 c3 c4
    (le_trans (by omega) c5) h1 h2).2.1 hw⟩
  show (kindOf b).bind _ = _
  rw [show kindOf b = some kd from hk, Option.bind_some, show kd.levels.head? = some lv from hl]
  rfl

theorem solver_exists : ∃ sol : Solver, sol.Ok := by
  have h : ∀ (mu : ℕ) (l : Lv), ∃ s, (∃ s m B M, M ≤ m * (l.A - 1) ∧
      Solves (fun x : Fin (rowsOf mu l) => cm x) (degOf mu l) m B M s) →
      ∃ m B M, M ≤ m * (l.A - 1) ∧
        Solves (fun x : Fin (rowsOf mu l) => cm x) (degOf mu l) m B M s :=
    fun mu l => by
      by_cases h : ∃ s m B M, M ≤ m * (l.A - 1) ∧
        Solves (fun x : Fin (rowsOf mu l) => cm x) (degOf mu l) m B M s
      · exact ⟨_, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using h
  refine ⟨fun _ => s, fun b kd hk lv hl => hs _ _ ?_⟩
  obtain ⟨l, rest, m, B, M, low, h1, -, -, h2, ⟨sol, h3⟩, -⟩ := ext_pins _ (pin_mem hk)
  have e : kd.levels = l :: rest := h1
  rw [e] at hl
  cases hl
  exact ⟨sol, m, B, M, h2.2, h3⟩

theorem build_reads : BuildStmt := by
  intro Nw F suite l ps σ hN hs hl com
  have hlen : l.length ≤ 16320 := by_contra fun hn => hl (.inr (.inl (not_le.1 hn)))
  have h6 : ((chunks8 (List.ofFn σ)).map BitVec.toFin).length = 7 := by
    rw [List.length_map, chunks8_length 56 _ List.length_ofFn]
  obtain ⟨w₀, ws, hws, e⟩ : ∃ w₀ ws, ws.length = (if ∀ x ∈ l, x.2 = 1 then 0 else l.length) ∧
      com.1 = (w₀ :: List.ofFn (F.root (l.map Prod.fst) ps σ) ++
        (chunks8 (List.ofFn σ)).map BitVec.toFin ++ ws).take Nw :=
    ⟨_, _, by split_ifs <;> simp_all, rfl⟩
  generalize (chunks8 (List.ofFn σ)).map BitVec.toFin = sg at h6 e
  generalize F.root (l.map Prod.fst) ps σ = rt at e
  have hw : ws.length ≤ 16320 := by rw [hws]; split_ifs <;> omega
  rw [List.take_of_length_le (by simp [h6]; omega)] at e
  refine ⟨indicesOf_build F (by omega) hs hlen _ _, fun i => ?_, ?_, ?_⟩
  · have := i.2
    rw [Words.at, e, List.append_assoc, List.getD_append _ _ _ _ (by simp; omega), add_comm,
      List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp)]
    exact List.getElem_ofFn _
  · refine List.ext_getElem (by simp [saltOf, h6]) fun i h1 h2 => ?_
    have hi : i < 7 := by simpa [saltOf] using h1
    simp only [saltOf, List.getElem_map, List.getElem_range, List.getElem_mapIdx]
    rw [Words.at, e, List.getD_append _ _ _ _ (by simp [h6]; omega),
      List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [e, ← hws]
    simp [h6]
    omega

end Aggregate.Iop.KeyLists
