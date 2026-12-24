import Aggregate.Outer.Proof.Compiled.Top
import Aggregate.Outer.Proof.KeyLists.Run
import Aggregate.Outer.Proof.PinnedReading.Run
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.WordReading

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Mod.Compiled

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild wordGame game_some game_none pinned_of_accepted lost_eq unsound_eq rounds_check5 check_ok pinned_rules word_q word_ok pin_mem

variable {cs : List (Pin × Kind)}

theorem run_for (hcs : ∀ x ∈ cs, x ∈ all) (N : ℕ) (e : Word × Word ≃ E2) (e4 : (Fin 4 → Word) ≃ E4)
    (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ)
    (hlen : ∀ b, ∀ kd ∈ kindOf cs b, len b ≤ 2 ^ kd.sl) (hN : 1280 ≤ N) (b : Cls) (kd : Kind)
    (hk : kindOf cs b = some kd) (l₀ M0 : Words N) (Wt : ℕ → K)
    (hwit : ((pinOf cs b).sys kd.gm (Ms b) (stmtOf N (len b) M0)).Witness Wt)
    (hz : ∀ y, (pinOf cs b).ly.top ≤ y → Wt y = 0) :
    let g := game cs (CompileOuter.wordGame N e e4 Ms len) (wordBuild cs N e e4 Ms len)
    ∃ D r, r.chain.cls = b ∧ r.chain.start = .first b M0 ∧ r.list = l₀ ∧ g.Accepted D r := by
  intro g
  let B := wordBuild cs N e e4 Ms len
  let cmE := fun x => algebraMap K E2 (cm x)
  have hm := pin_mem hcs hk
  have hV : g.V b = ((checkOf cs B b).reading 5 cm kd).V ⟨[], Nat.zero_le N⟩ := game_some cs _ _ hk
  obtain ⟨hne, hnl⟩ : kd.levels ≠ [] ∧ kd.levels.length ≤ 241 :=
    ⟨(all_counts _ hm).2.1, (all_counts _ hm).2.2.1⟩
  obtain ⟨l, rest, hl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := all_pin _ hm
  let S := (pinOf cs b).sys kd.gm (Ms b) (stmtOf N (len b) M0)
  have hS : S.Ok := ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8,
    (word_ok N e e4 Ms len hcs hlen b kd hk l₀ M0).1.trans_eq (congrArg (2 ^ ·) h2.symm),
    Nat.two_pow_pos _, h9, h10⟩
  have hRoom := all_room _ hm
  have hc := (all_class hm).2
  rw [hl, ← h1, ← fintypeCard_E2] at hc
  rw [hl] at h12
  have hhon : Honest cm (pinOf cs b).ly.mu l Wt (CoreWit.treeOf (pinOf cs b).ly.mu l Wt) :=
    ⟨fun y hy => hz y (hRoom.2.2.2.1.trans hy), fun _ _ _ _ => rfl⟩
  have hzero : ∀ x t, (pinOf cs b).cols ≤ t → CoreWit.treeOf (pinOf cs b).ly.mu l Wt x t = 0 :=
    fun x t ht => OpWit.enc_zero _ (fun j => hz _ (by
      have e' : (pinOf cs b).cols * 2 ^ ((pinOf cs b).ly.mu - l.k) = (pinOf cs b).ly.top := h12.1
      rw [← e']
      exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_add_right _ _))) _
  have hnd := core_complete K E2 E4 S 5 Levels.target (1 / 2 ^ 28) cm l rest
    _ _ hS h11 hc hhon hwit (by positivity) hRoom.2.2.2.2.1 hRoom.2.2.2.2.2.1 hRoom.2.2.2.2.2.2.1
    (by rw [fintypeCard_E2]; exact CoreWit.fold_room)
    fun l' hl' => (hRoom.2.2.2.2.2.2.2 l' (hl ▸ hl')).elim (·.1) (·.2)
  let q := codeQ e e4 5 1280 102 S cmE kd
  have hq : B.q b l₀ M0 = q := by
    show (kindOf cs b).elim _ _ = _
    rw [hk]
    rfl
  obtain ⟨hfair, hcov, hiop⟩ : q.Fair ∧ q.Covers ∧
      q.iop = outerCheckQ 5 cmE kd (S.front (step3 S.ly)) :=
    code_ok hm e e4 cmE S rfl
  let f := CoreWit.treeOf (pinOf cs b).ly.mu l Wt
  have hkd : (⟨S.ly.mu, S.ly.sl, S.gm, l :: rest⟩ : Kind) = kd := by
    have e1 : S.ly.mu = kd.mu := h1
    have e2 : S.ly.sl = kd.sl := h2
    have e3 : kd.levels = l :: rest := hl
    rw [e1, e2, ← e3]
    rfl
  obtain ⟨ws, tr, m, hws, hacc⟩ := flatQ_accepts _ _ _ q 1
    (fun _ x t => algebraMap K E2 (f x t)) _ hfair hcov
    (by rw [hiop]; exact (open_tree _ 5 _ kd _).2) (by
      rw [hiop, (open_tree _ 5 _ kd _).1, ← hkd]
      rw [Front.check_eq _ hS] at hnd
      exact hnd)
  have hws0 : ws 0 = fun x t => algebraMap K E2 (f x t) := hws 0 Nat.one_pos
  have hR : (g.V b).rounds = tr.length := by
    have := length_of_accepts ws m tr q _ hfair (by
      rw [hiop, (open_tree _ 5 _ kd _).1]
      exact rounds_outerCheck _ kd (core_front_rounds S) _) hacc
    rw [this]
    exact (rounds_check hcs _ B hk).trans (by rw [frontRounds_eq]; rfl)
  have hR1 : (g.V b).rounds ≤ 241 :=
    (check_ok hcs _ (word_ok N e e4 Ms _ hcs hlen) b kd hk).2
  have hR0 : 0 < (g.V b).rounds := by rw [rounds_check hcs _ B hk]; omega
  choose wK hwK using fun k : K => word_bijOn.surjOn (Set.mem_univ k)
  have hsz : ∀ j < kd.levels.length, depthAt kd j ≤ 27 ∧ wordsAt (pinOf cs b).cols kd j ≤ 64 :=
    fun j hj => (sizes_ok _ hm j (List.mem_range.2 (lt_of_lt_of_le hj
      (sizes_ok _ hm 0 (by simp)).1))).2
  let enc : ℕ → ℕ → Words N := fun j x => Words.mk' (min (wordsAt (pinOf cs b).cols kd j) 64)
    (by omega) fun c => if j = 0 then ⟨wK (f x c), (hwK _).1⟩
      else if c % 2 = 0 then (e.symm (ws j x (c / 2))).1 else (e.symm (ws j x (c / 2))).2
  let rows : Compile.Tree → Index → Option (Words N) := fun t x => (levelOf kd.levels.length t).bind fun j =>
    if x.val < 2 ^ depthAt kd j then some (enc j x.val) else none
  obtain ⟨cut, hcut'⟩ := exists_cut hN
  have hcut : ∀ a, B.items b (cut a) = fun _ => a := fun a =>
    funext fun _ => funext fun j => hcut' a j
  let M : ℕ → Words N := fun r => if r = 0 then M0 else cut (tr[r]?.elim 0 fun a => a.1 0)
  let Y : ℕ → Fin 102 → Word := fun r => tr[r]?.elim 0 Prod.snd
  have hrow : ∀ j < kd.levels.length, ∀ x < 2 ^ depthAt kd j,
      rows (treeOf j) (leaf x) = some (enc j x) := fun j hj x hx => by
    have hx' : (leaf x).val = x := Nat.mod_eq_of_lt (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (le_trans (hsz j hj).1 (by norm_num))))
    simp only [rows, levelOf_treeOf hnl hj, Option.bind_some, hx', hx, if_true]
  have hfirst : ∀ x t, (checkOf cs B b).first (enc 0 x) t = f x t := fun x t => by
    have hw := (hsz 0 (List.length_pos_iff.2 hne)).2
    show (if t < (pinOf cs b).cols then Fields.word ((enc 0 x).at t) else 0) = _
    have hw' : wordsAt (pinOf cs b).cols kd 0 = (pinOf cs b).cols := rfl
    split
    · rw [Words.at_mk' _ _ (by omega), if_pos rfl]
      exact (hwK _).2
    · exact (hzero x t (Nat.le_of_not_lt ‹_›)).symm
  let c := (checkOf cs B b).reading 5 cm kd
  let n : ℕ → ℕ := fun j => if j < kd.levels.length then 2 ^ depthAt kd j else 0
  let w : ℕ → ℕ := fun j => (kd.levels[j]?).elim 0 fun l => 2 ^ l.k
  have hagree : ∀ j, ∀ x < n j, ∀ t < w j,
      c.hashed ⟨[], Nat.zero_le N⟩ rows j x t = ws j x t := fun j x hx t ht => by
    have hj : j < kd.levels.length := by
      by_contra hn
      simp [n, hn] at hx
    have hx' : x < 2 ^ depthAt kd j := by simpa [n, hj] using hx
    have hw := (hsz j hj).2
    show (if j = 0 then fun t => algebraMap K E2 ((checkOf cs B b).first
      ((rows (treeOf j) (leaf x)).getD ⟨[], Nat.zero_le N⟩) t) else
      B.rowE ((rows (treeOf j) (leaf x)).getD ⟨[], Nat.zero_le N⟩)) t = _
    rw [hrow j hj x hx', Option.getD_some]
    by_cases h0 : j = 0
    · subst h0
      rw [if_pos rfl, hws0]
      exact congrArg _ (hfirst x t)
    · rw [if_neg h0]
      have hw' : wordsAt (pinOf cs b).cols kd j = 2 * w j := by
        simp only [wordsAt, w, if_neg h0, List.getElem?_eq_getElem hj, Option.elim_some]
      show e ((enc j x).at (2 * t), (enc j x).at (2 * t + 1)) = _
      rw [Words.at_mk' _ _ (by omega), Words.at_mk' _ _ (by omega), if_neg h0, if_neg h0,
        if_pos (by omega), if_neg (by omega), show 2 * t / 2 = t by omega,
        show (2 * t + 1) / 2 = t by omega]
      exact e.apply_symm_apply _
  obtain ⟨hone, hnar⟩ := readQ_local (L := 1280) (W := 102) (w := w) (n := n)
    (outerCheckQ 5 cmE kd (S.front (step3 S.ly))) _ true
    ((front_read _ _ _ e e4 S).2.2.2 5 kd) nofun
    (narrow_outerCheckQ _ kd _ fun j l hj => by
      have hj' : j < kd.levels.length := (List.getElem?_eq_some_iff.1 hj).1
      simp only [w, n, hj, hj', Option.elim_some, if_true, and_self])
  obtain ⟨hacc', hplaces⟩ := run_local hagree m tr q hone hnar hacc
  obtain ⟨a₀, tl, rfl⟩ := List.exists_cons_of_length_pos (hR ▸ hR0 : 0 < tr.length)
  obtain ⟨hacc', hplaces⟩ := head_free (a' := B.items b M0) (by rw [hiop]; trivial) hacc' hplaces
  have hparsed : c.parsed ((List.range (a₀ :: tl).length).map fun r => (M r, Y r)) =
      (B.items b M0, a₀.2) :: tl.map fun a => (fun _ => a.1 0, a.2) := by
    refine List.ext_getElem (by simp [Reading.parsed]) fun i hi hi' => ?_
    cases i with
    | zero => simp only [Reading.parsed, List.getElem_map, List.getElem_range]; rfl
    | succ i =>
      have hi2 : i < tl.length := by simpa using hi'
      simp only [Reading.parsed, List.getElem_map, List.getElem_range, M, Y, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hi2, Option.elim_some, List.getElem_cons_succ,
        if_neg (Nat.succ_ne_zero i)]
      exact Prod.ext (hcut _) rfl
  generalize htr : a₀ :: tl = tr at hR hparsed
  have hdep : ∀ j < kd.levels.length, ((g.V b).depth (treeOf j)).val = depthAt kd j := fun j hj => by
    rw [hV]
    show ((levelOf kd.levels.length (treeOf j)).elim (0 : Fin 256) fun i =>
      Fin.ofNat 256 (depthAt kd i)).val = _
    rw [levelOf_treeOf hnl hj]
    exact Nat.mod_eq_of_lt (by have := (hsz j hj).1; omega)
  have hpos : 0 < kd.levels.length := List.length_pos_iff.2 hne
  have hc1 : (g.V b).commits 1 = some 0 := by
    rw [hV]
    exact commits_treeOf (checkOf cs B b) 5 cm hnl hpos
  suffices h : ∃ D r, r.chain.cls = b ∧ g.Accepted D r ∧ ¬ g.system.sys.ST D ∧
      g.Ready D r.chain l₀ ∧ r.chain.start = .first b (M 0) ∧
      ∀ t x row, (g.V b).commits t = some 0 →
        (g.Reads D (.first b (M 0)) (.leaf t x row) ↔ rows t x = some row) by
    obtain ⟨D, r, k1, k2, k3, k4, k5, -⟩ := h
    exact ⟨D, r, k1, k5, list_eq k2 k3 k4, k2⟩
  refine accepted_of b M g Y (tr.length - 1) rows l₀ (cut (m 0)) 0 (fun k y => ?_)
    (fun d => ?_) (by omega) (by omega) (fun t i hi => ?_) (fun t x row hr => ?_) ?_
  · refine ⟨Fin.append k y, funext fun j => ?_, funext fun j => ?_⟩
    · exact Fin.append_left k y j
    · exact Fin.append_right k y j
  · exact ⟨Fin.append d (0 : Fin 106 → Word), funext fun j => Fin.append_left d 0 j⟩
  · rw [hV] at hi hR hR1
    obtain ⟨j, hj, -, he⟩ := commits_val (checkOf cs B b) 5 cm hne (le_trans hR1 (by norm_num)) hi
    have := commitAt_lt (q := Fintype.card E2) 5 hne (checkOf cs B b).fl hj
    have hR2 : (linesCheck (Fintype.card E2) 5 kd (checkOf cs B b).fl).length = tr.length := hR
    omega
  · obtain ⟨j, hj, hr'⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨hj', rfl⟩ := levelOf_spec hj
    have hx : x.val < 2 ^ depthAt kd j ∧ enc j x.val = row := by simpa using hr'
    obtain ⟨hd, hw⟩ := hsz j hj'
    rw [hV]
    refine ⟨⟨?_, Fin.zero_le _, ?_⟩, ?_⟩
    · exact (commits_treeOf (checkOf cs B b) 5 cm hnl hj').trans_ne (Option.some_ne_none _)
    · show x.val < 2 ^ (((levelOf kd.levels.length (treeOf j)).elim (0 : Fin 256) fun i =>
        Fin.ofNat 256 (depthAt kd i)).val - 0)
      rw [hj, Option.elim_some, Nat.sub_zero]
      show x.val < 2 ^ (depthAt kd j % 256)
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hx.1
    · show row.1.length = (levelOf kd.levels.length (treeOf j)).elim 0 (wordsAt (pinOf cs b).cols kd)
      rw [hj, Option.elim_some, ← hx.2]
      simp only [enc, Words.mk', List.length_ofFn]
      omega
  · rw [hV, show tr.length - 1 + 1 = tr.length by omega]
    refine ⟨(M 0, Y 0), ?_, ?_⟩
    · obtain ⟨k, hk'⟩ : ∃ k, tr.length = k + 1 := ⟨tr.length - 1, by omega⟩
      rw [hk', List.range_succ_eq_map]
      rfl
    · show (B.q b l₀ M0).Accepts _ (c.parsed _) (B.items b _) ∧
        ∀ p ∈ (B.q b l₀ M0).places _ (c.parsed _) (B.items b _), _
      rw [hq, hparsed, hcut]
      refine ⟨hacc', fun p hp => ?_⟩
      have hp' := hplaces p hp
      have hj : p.1 < kd.levels.length := by
        by_contra hn
        simp [n, hn] at hp'
      exact (hrow p.1 hj p.2 (by simpa [n, hj] using hp')).trans_ne (Option.some_ne_none _)

end Aggregate.Iop.Mod.Compiled
