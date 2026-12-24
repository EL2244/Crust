import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Outer.Proof.Compiled.Top
import Aggregate.Outer.Proof.KeyLists.Err
import Aggregate.Outer.Proof.KeyLists.Form
import Aggregate.Outer.Proof.MessageClaim.Top
import Aggregate.Outer.Statement.Scheme
open Aggregate.Iop.Compile Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Systems


open Classical Finset Aggregate.Iop.Oracle Aggregate.Iop.Chains Aggregate.Iop.Compile
open Aggregate.Iop.CompileOuter (sorts wordSorts Words stmtOf wordGame nums)
open Aggregate.Iop.Entries (Bytes Expand Entry Call gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr SName sName wd saltOf bitWords bitsOfK Short207 Solver flat_tree1 length_four)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

namespace Aggregate.Iop.Mod.Scheme

variable {Nw : ℕ} (F : Fixed Nw)

theorem own_sub : ∀ x ∈ own, x ∈ all := fun _ h => List.mem_append_left _ h

theorem fits : ∀ b, ∀ kd ∈ kindOf own b, len b ≤ 2 ^ kd.sl := by decide +kernel

theorem free_count : ∀ b : Cls, table.lookup b.val ≠ none →
    #{k | ClaimFold.zOf (pinOf own b).MU (pinOf own b).M (cz b) k = none} = cz b + 23 := by
  decide +kernel

theorem listSize_build (hN : 1 ≤ Nw) {l : Lst} (hl : l.length ≤ 16128) (ms : List (Mat pinned))
    (σ : Salt) : listSize (build F l ms σ) = l.length ∧ ((build F l ms σ).at 0).val % 2 ^ 8 = 0x7d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [listSize, build, Words.at, List.cons_append, List.take_succ_cons, List.getD_cons_zero,
    wd, Fin.val_ofNat]
  split_ifs <;> omega

variable {W : Type}

theorem sys_eq {id : Fin 110 → Word} {a : Seen Nw} (h : Tested F id a) (l : Words Nw) :
    Compiled.sysOf own (reading F) a.cls l a.run.chain.start.msg = sysOf F a.cls (a.stmt F) := by
  have e := h.2.2.2.2.1
  simp only [Compiled.sysOf, wordBuild, CompileOuter.wordBuild, sysOf, e]

theorem miss_lost (hE : ExtOk F) {id : Fin 110 → Word} {a : Seen Nw} (h : Tested F id a)
    {R D L : Compressed.DB (Compile.Cell (sorts (wordSorts Nw) Fields.K)) (Fin 110 → Word)} {com : Words Nw}
    (hlog : a.log.Within R) (hid : R (.keys com) = some id) (hD : R.Within D)
    (hL : ∀ c p, c.label = .pos p → p.tree = 1 → L c = D c)
    (hno : ¬ (a.com = com ∧ ∃ w ∈ F.ext a.cls a.com a.run.chain.start.msg (firstWord F a L),
      (sysOf F a.cls (a.stmt F)).Witness w)) :
    Lost own (wordGame Nw F.e F.e4 F.Ms len) (reading F) R D ∨ (oracle F).system.sys.ST D := by
  by_cases hc : a.com = com
  · left
    refine ⟨a.run, Game.Accepted.mono_acc hlog h.2.2.2.2.2.1, fun kd hkd W hH => hno ⟨hc, ?_⟩⟩
    obtain ⟨⟨lv, hlv, hW⟩, hw⟩ := hH
    rw [← sys_eq F h a.com]
    refine hE a.cls a.com _ _ kd hkd lv hlv (fun x t ht => if_neg (not_lt.2 ht)) ⟨W, ?_, ?_⟩
    · unfold firstWord
      rw [flat_tree1 _ hL]
      exact hW
    · exact hw
  · right
    obtain ⟨u, hu, hcv⟩ := h.1
    exact ⟨.keys a.com, .keys com, u, id, fun e => hc (Cell.keys.inj e), hD _ _ (hlog _ _ hu),
      hD _ _ hid, rfl, congrArg Sum.inr hcv⟩

variable [Fintype W] [Fintype (Compile.Cell (sorts (wordSorts Nw) Fields.K))]

theorem kind_class {b : Cls} {kd : Kind} (hk : kindOf own b = some kd) :
    ∃ c ∈ systems, c.kind = kd := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
  exact ⟨c, hc, rfl⟩

theorem extOk_closed {Nw : ℕ} (F : Fixed Nw) {sol : Solver} (hs : SolverOk sol) :
    ExtOk (closedForm F sol) := by
  intro b l m f kd hk lv hl _ hw
  obtain ⟨m', B, M, h1, h2⟩ := hs b kd hk lv hl
  obtain ⟨rest, hr⟩ : ∃ rest, kd.levels = lv :: rest := by
    cases h : kd.levels with
    | nil => rw [h] at hl; cases hl
    | cons a rest => rw [h] at hl; cases hl; exact ⟨rest, rfl⟩
  have hc : levelsOk _ _ _ kd.mu kd.levels := (all_class (pin_mem own_sub hk)).2
  rw [hr] at hc
  obtain ⟨c1, ⟨-, c2, c3, -, -, c4, c5, -⟩, -⟩ := hc
  refine ⟨_, ?_, (ext_gs _ _ kd.mu m' B M lv _ _ f cm_injOn_rows c1 c2 c3 c4
    (le_trans (by omega) c5) h1 h2).2.1 hw⟩
  show (kindOf own b).bind _ = _
  rw [show kindOf own b = some kd from hk, Option.bind_some, show kd.levels.head? = some lv from hl]
  rfl

theorem solver_exists : ∃ sol, SolverOk sol := by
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
  obtain ⟨c, hc, rfl⟩ := kind_class hk
  obtain ⟨l, rest, m, B, M, low, h1, -, -, h2, ⟨sol, h3⟩, -⟩ := systems_all.2.2.2.1 c hc
  rw [h1] at hl
  cases hl
  exact ⟨sol, m, B, M, h2.2, h3⟩

theorem length_accWords (b : Cls) (free : ℕ → Word) : (accWords b free).length = 4 * nv b + 4 := by
  refine List.length_append.trans (congrArg₂ (· + ·)
    ((length_four _ _ fun k => ?_).trans ?_) (by simp))
  · split <;> simp
  · exact congrArg (4 * ·) (List.length_reverse.trans List.length_finRange)

theorem layout : LayoutStmt := by
  refine ⟨by decide +kernel, by decide +kernel, fun Nw F => ⟨fun b hb => ⟨fun com x acc => ?_,
    free_count b hb⟩, fun l ms σ hN hl => ?_⟩⟩
  · rw [len, if_neg hb]
    simp [statement, payload, length_accWords, saltOf, List.length_flatMap, bitWords, add_assoc]
    omega
  · intro com
    have hlen : l.length ≤ 16128 := by_contra fun hn => hl (.inr (not_le.1 hn))
    have h6 : ((chunks8 (List.ofFn σ)).map BitVec.toFin).length = 7 := by
      rw [List.length_map, chunks8_length 56 _ List.length_ofFn]
    obtain ⟨w₀, ws, hws, e⟩ : ∃ w₀ ws, ws.length = (if ∀ x ∈ l, x.2 = 1 then 0 else l.length) ∧
        com.1 = (w₀ :: List.ofFn (F.root (l.map Prod.fst) ms σ) ++
          (chunks8 (List.ofFn σ)).map BitVec.toFin ++ ws).take Nw :=
      ⟨_, _, by split_ifs <;> simp_all, rfl⟩
    generalize (chunks8 (List.ofFn σ)).map BitVec.toFin = sg at h6 e
    generalize F.root (l.map Prod.fst) ms σ = rt at e
    have hw : ws.length ≤ 16128 := by rw [hws]; split_ifs <;> omega
    rw [List.take_of_length_le (by simp [h6]; omega)] at e
    refine ⟨(listSize_build F (by omega) hlen _ _).1, (listSize_build F (by omega) hlen _ _).2,
      fun i => ?_, ?_⟩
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

end Aggregate.Iop.Mod.Scheme
