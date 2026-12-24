import Aggregate.Outer.Proof.KeyLists.Seen
import Aggregate.Outer.Proof.KeyLists.Win
import Aggregate.Outer.Proof.Scheme.Run
import Aggregate.Outer.Proof.Scheme.Top
/-! # The security theorem at fixed parameters: an accepted run and a simple model

This module holds parts of witnesses for the security statement for aggregates at system 16 (one inner proof, size class nu = 8), and its result on runs assumes
that `Nw` is at least 16,143. For a system `b` whose matrices are the stand-in
`stack` of its layout, with `kindOf own b` not none and a statement of length `len b` at most 1,024, it builds a run
that the outer verifier accepts, together with a witness of the outer constraint system. It also shows that some accumulator words meet `AccTrue` and some do
not, and that system 16 serves a list of one key. The model `toy` takes these matrices. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Compiled


open Classical Finset Aggregate.Iop.Oracle Aggregate.Iop.Chains Aggregate.Iop.Compile
open Aggregate.Iop.CompileOuter (sorts wordSorts Words stmtOf wordGame nums)
open Aggregate.Iop.Entries (Bytes Expand Entry Call gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr saltOf bitWords Short207 Solver tableFor tableFor_witness tableFor_zero word_one)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.CoreWit

namespace Aggregate.Iop.Mod.Scheme

variable {Nw : ℕ} (F : Fixed Nw)

def namesOf (b : Cls) (call : Call) (es : ℕ → Entries.Entry) : Names :=
  fun c => (es c, (shape b).msgList call (es c))

def Almost (id : Fin 110 → Word) (a : Seen Nw) : Prop :=
  (∃ u, a.log (.keys a.com) = some u ∧ (oracle F).cv u = (oracle F).cv id) ∧ a.run.list = a.com ∧
    stmtOf Nw (len a.cls) a.run.chain.start.msg = (a.stmt F).map (fun w => Fields.word w.val) ∧
    (oracle F).Accepted a.log a.run

theorem seen_exists (hN : 16143 ≤ Nw) {b : Cls} {kd : Kind}
    (hk : kindOf own b = some kd) (hM : F.Ms b = stack (pinOf own b).ly) (o : Given Nw) (es : ℕ → Entries.Entry)
    (acc : ℕ → Word) (hb : len b ≤ 1024)
    (hl : (statement F o.com b (namesOf b o.call es) acc).length = len b) :
    ∃ run D id w, run.chain.cls = b ∧ Almost F id ⟨o, es, acc, run, D⟩ ∧ D (.keys o.com) = some id ∧
      (sysOf F b (statement F o.com b (namesOf b o.call es) acc)).Witness w := by
  have h0 : (statement F o.com b (namesOf b o.call es) acc).head? = some 1 := rfl
  generalize hst : statement F o.com b (namesOf b o.call es) acc = st at hl h0
  obtain ⟨tl, rfl⟩ : ∃ tl, st = 1 :: tl := by
    cases st with
    | nil => cases h0
    | cons a tl => cases h0; exact ⟨tl, rfl⟩
  let M0 : Words Nw := Words.mk' (len b + 9) (by omega) fun j => tl.getD (j - 9) 0
  have hs : stmtOf Nw (len b) M0 = ((1 : Word) :: tl).map fun w => Fields.word w.val := by
    rw [List.map_cons, word_one, stmtOf]
    rw [List.length_cons] at hl
    refine congrArg _ (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_)
    have hi : i < tl.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [Words.at_mk' _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi]
  have hm := pin_mem own_sub hk
  have hR := all_room _ hm
  have ht : 2 ^ (pinOf own b).ly.sl ≤ (pinOf own b).ly.top := (all_pin _ hm).2.2.2.2.2.1
  have hw := tableFor_witness (st := stmtOf Nw (len b) M0) hR ht kd.gm rfl
  obtain ⟨D, r, k1, k2, k3, k4⟩ := run_for own_sub Nw F.e F.e4 F.Ms len fits (by omega) b kd hk o.com M0
    _ (hM ▸ hw) fun y hy => tableFor_zero hR ht hy
  obtain ⟨-, u, -, hu, -⟩ := k4.1.2.2 (.keys r.list) rfl
  rw [k3] at hu
  subst k1
  refine ⟨r, D, u, tableFor (pinOf own r.chain.cls).ly (stmtOf Nw (len r.chain.cls) M0), rfl, ⟨⟨u, hu, rfl⟩, k3, ?_, k4⟩, hu, ?_⟩
  · show stmtOf Nw (len r.chain.cls) r.chain.start.msg = _
    rw [k2]
    exact hs.trans (congrArg _ hst.symm)
  · rw [sysOf, hk, hM, ← hs]
    exact hw

theorem acc_value (b : Cls) (com : Words Nw) (x : Names)
    (hz : #{k | zOf (pinOf own b).MU (pinOf own b).M (cz b) k = none} = cz b + 23) (v : Fin 4 → Word) :
    let free : ℕ → Word := fun j => if 4 * (cz b + 23) ≤ j then v (Fin.ofNat 4 j) else 0
    (∀ i < nv b, ∀ l : Fin 4, (statement F com b x free).getD (32 + 4 * i + l) 0 =
      (statement F com b x 0).getD (32 + 4 * i + l) 0) ∧
    ∀ l : Fin 4, (statement F com b x free).getD (32 + 4 * nv b + l) 0 = v l := by
  intro free
  obtain ⟨hd, hl, he⟩ : ∃ hd : List Word, hd.length = 32 ∧
      ∀ f, statement F com b x f = hd ++ (accWords b f ++ payload F b com x) :=
    ⟨_, by simp [saltOf], fun _ => List.append_assoc _ _ _⟩
  obtain ⟨A, hA, e1, e0⟩ : ∃ A : List Word, A.length = 4 * nv b ∧
      accWords b free = A ++ (List.range 4).map (fun l => free (4 * (cz b + 23) + l)) ∧
      ∃ B, accWords b 0 = A ++ B := by
    refine ⟨_, ?_, rfl, _, congrArg₂ (· ++ ·) (List.flatMap_congr fun k _ => ?_) rfl⟩
    · have := length_accWords b free
      have h2 : (accWords b free).length = _ := List.length_append
      simp only [List.length_map, List.length_range] at h2
      omega
    · split
      · rfl
      · rename_i hk
        refine List.map_congr_left fun l hl => (if_neg (not_le.2 ?_)).symm
        have : #{k' | k < k' ∧ zOf (pinOf own b).MU (pinOf own b).M (cz b) k' = none} < cz b + 23 := by
          rw [← hz]
          exact card_lt_card ⟨fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩,
            fun h => lt_irrefl k (mem_filter.1 (h (mem_filter.2 ⟨mem_univ _, hk⟩))).2.1⟩
        have := List.mem_range.1 hl
        omega
  obtain ⟨B, e0⟩ := e0
  refine ⟨fun i hi l => ?_, fun l => ?_⟩
  · have := l.2
    rw [he, he, e1, e0, List.append_assoc, List.append_assoc,
      List.getD_append_right hd _ _ _ (by omega), List.getD_append_right hd _ _ _ (by omega),
      List.getD_append A _ _ _ (by omega), List.getD_append A _ _ _ (by omega)]
  · have := l.2
    rw [he, e1, List.getD_append_right _ _ _ _ (by omega), List.append_assoc,
      List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by simp; omega),
      show 32 + 4 * nv b + l - hd.length - A.length = l by omega, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, free, if_pos (Nat.le_add_right _ _)]
    exact congrArg v (Fin.ext (by simp only [Fin.val_ofNat]; omega))

theorem acc_either (b : Cls) (com : Words Nw) (nm : Names)
    (hz : #{k | zOf (pinOf own b).MU (pinOf own b).M (cz b) k = none} = cz b + 23) :
    (∃ f, AccTrue F b (statement F com b nm f) nm) ∧
      ∃ f, ¬ AccTrue F b (statement F com b nm f) nm := by
  let el := fun i => F.e4 fun l => (statement F com b nm 0).getD (32 + 4 * i + l) 0
  let x := (sysOf F b []).tab (fun k => el (nv b - 1 - k)) +
    entrySum (pinOf own b).MU (pinOf own b).M
      (MessageClaim.mtEntries (shape b).ln (innerCount b) fun c => word (nm c).2) fun k => el (nv b - 1 - k)
  have key : ∀ y, ∃ f, (AccTrue F b (statement F com b nm f) nm ↔ x = y) := fun y => by
    obtain ⟨h1, h2⟩ := acc_value F b com nm hz (F.e4.symm y)
    refine ⟨fun j => if 4 * (cz b + 23) ≤ j then F.e4.symm y (Fin.ofNat 4 j) else 0, ?_⟩
    have hn : ∀ k, nv b - 1 - k < nv b := fun k => by unfold nv; omega
    unfold AccTrue
    dsimp only
    rw [funext h2, Equiv.apply_symm_apply]
    simp only [h1 _ (hn _)]
    rfl
  obtain ⟨f, hf⟩ := key x
  obtain ⟨g, hg⟩ := key (x + 1)
  exact ⟨⟨f, hf.2 rfl⟩, g, fun h => by simpa using hg.1 h⟩

theorem ready : kindOf own 16 ≠ none ∧ table.lookup (16 : Cls).val ≠ none ∧ len 16 ≤ 1024 ∧
    Serves 16 1 ∧ shape 16 = ⟨8, 8⟩ ∧ innerCount 16 = 1 :=
  ⟨by decide +kernel, by decide, by decide +kernel, ⟨by decide, rfl, le_rfl, by norm_num⟩, rfl, rfl⟩

/-- `toy Nw` is a simple model: `gen` returns 1,952 zero bytes as public key and an empty secret key, `sign` returns the
empty signature, `absent` is empty, `rows` always holds, `ext` returns none, and `eA`, `root`, `dig`, `key` and
`clear` return zero. The matrices `Ms b` are `stack (pinOf own b).ly`, under which `seen_exists` gives a witness for a
statement built by `statement` of length `len b`, when `Nw` is at least 16,143, `kindOf own b` is not none and `len b`
is at most 1,024. The maps `e`, `e4`, `low2` and `low4` are those of `KeyLists.toy Nw`. -/
noncomputable def toy (Nw : ℕ) : Fixed Nw where
  gen _ := (List.replicate 1952 0, [])
  sign _ _ _ := some []
  eA _ _ _ := 0
  absent := []
  root _ _ _ := 0
  dig _ _ := 0
  key _ := 0
  Ms b := stack (pinOf own b).ly
  e := (KeyLists.toy Nw).e
  e4 := (KeyLists.toy Nw).e4
  low2 := (KeyLists.toy Nw).low2
  low4 := (KeyLists.toy Nw).low4
  rows _ _ := True
  clear _ _ _ := 0
  ext _ _ _ _ := none

end Aggregate.Iop.Mod.Scheme
