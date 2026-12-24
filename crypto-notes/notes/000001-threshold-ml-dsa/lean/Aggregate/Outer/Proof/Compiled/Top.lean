import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Outer.Proof.Systems.Top
import Aggregate.Outer.Statement.Compiled
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.Levels Aggregate.Iop.WordReading


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Mod.Compiled

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild wordGame game_some game_none pinned_of_accepted lost_eq unsound_eq rounds_check5 check_ok pinned_rules word_q word_ok pin_mem

theorem all_class {x : Pin × Kind} (hx : x ∈ all) : ClassOk (2 ^ 128) 5 target x.2 := by
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact Systems.class_ok hc
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.of_mem_zip h).2
    exact e ▸ classes_ok y hy

theorem all_pin : ∀ x ∈ all, PinOk target x.1 x.2 := by decide +kernel

theorem all_room : ∀ x ∈ all, CoreWit.Room x.1 x.2 := by decide +kernel

theorem all_counts : ∀ x ∈ all, placesAt x.2 ≤ 167772157 ∧ x.2.levels ≠ [] ∧
    x.2.levels.length ≤ 241 ∧ frontRounds x.1.ly + runsFrom x.2.mu x.2.levels + 1 ≤ 241 := by
  decide +kernel

theorem all_fit : ∀ x ∈ all, levelsFit x.2.mu x.2.levels = true ∧ x.1.ly.fv ≤ 32 ∧
    x.1.ly.m ≤ 35 ∧ x.1.ly.sl ≤ 37 := by decide +kernel

theorem sizes_ok : ∀ x ∈ all, ∀ j ∈ List.range 3,
    x.2.levels.length ≤ 3 ∧ depthAt x.2 j ≤ 27 ∧ wordsAt x.1.cols x.2 j ≤ 64 := by decide +kernel

theorem lookup_all : LookupStmt := by
  have h : ∀ cs ∈ [own, all], ∀ x ∈ cs, x.1.byte < 256 ∧
      (cs.map fun y => y.1.byte).Nodup := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun cs hcs x hx => ?_⟩
  obtain ⟨hb, hn⟩ := h cs hcs x hx
  have e : (cs.find? fun y => y.1.byte = x.1.byte) = some x := by
    cases hf : cs.find? fun y => y.1.byte = x.1.byte with
    | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp)
    | some y =>
      have h1 := List.find?_some hf
      exact congrArg some (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) hx
        (by simpa using h1))
  exact ⟨⟨x.1.byte, hb⟩, rfl, congrArg (Option.map Prod.snd) e,
    congrArg (fun o : Option (Pin × Kind) => (o.map Prod.fst).getD _) e⟩

variable {cs : List (Pin × Kind)}

theorem pin_mem (hcs : ∀ x ∈ cs, x ∈ all) {b : Cls} {kd : Kind} (hk : kindOf cs b = some kd) :
    (pinOf cs b, kd) ∈ all := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
  have : pinOf cs b = x.1 := by rw [pinOf, hx]; rfl
  rw [this]
  exact hcs x (List.mem_of_find?_eq_some hx)

theorem code_ok {x : Pin × Kind} (hx : x ∈ all) (e : Word × Word ≃ E2)
    (e4 : (Fin 4 → Word) ≃ E4) (cm : ℕ → E2) (S : Sys K E2 E4)
    (hS : S.ly = x.1.ly) : let q := codeQ e e4 5 1280 102 S cm x.2
    q.Fair ∧ q.Covers ∧ q.iop = outerCheckQ 5 cm x.2 (S.front (step3 S.ly)) := by
  obtain ⟨h1, h2, h3, h4⟩ := all_fit x hx
  rw [← hS] at h2 h3 h4
  obtain ⟨hs, hl⟩ := fit_levels e _ _ h1
  exact open_read _ e 5 1280 102 cm x.2 _ _ (follows_front e e4 S) hs
    (allFit_append.2 ⟨allFit_append.2 ⟨allFit_cons.2 ⟨(show 20 ≤ 102 by omega),
      allFit_one (show 20 ≤ 1280 by omega)⟩, fit_front e e4 _ h2 h3 h4⟩, hl⟩)

section All
variable (cs) {T : Sorts} {U : Type} (G : Game (sorts T K)) (B : Build T U)

theorem game_some {b : Cls} {kd : Kind} (h : kindOf cs b = some kd) :
    (game cs G B).V b = ((checkOf cs B b).reading 5 Fields.cm kd).V G.fill := by
  show (kindOf cs b).elim _ _ = _
  rw [h]
  rfl

theorem game_none {b : Cls} (h : kindOf cs b = none) : (game cs G B).V b = idle (G.V b) := by
  show (kindOf cs b).elim _ _ = _
  rw [h]
  rfl

theorem pinned_of_accepted {R : DB (Cell (sorts T K)) T.Val} {r : Run (sorts T K)}
    (h : (game cs G B).Accepted R r) : ∃ kd, kindOf cs r.chain.cls = some kd := by
  cases hk : kindOf cs r.chain.cls with
  | some kd => exact ⟨kd, rfl⟩
  | none =>
      obtain ⟨-, u, -, hu⟩ := h
      rw [game_none cs G B hk] at hu
      exact hu.elim

theorem lost_eq : Lost cs G B = (game cs G B).Err := by
  funext R D
  refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
  obtain ⟨kd, hk⟩ := pinned_of_accepted cs G B hr
  unfold Game.Finds
  rw [game_some cs G B hk, finds_iff]
  simp only [hk, Option.mem_def, Option.some.injEq, forall_eq', not_exists]
  cases r.chain <;> rfl

end All

variable {T : Sorts} {U : Type} [Fintype T.Y] [Nonempty T.Y]

omit [Fintype T.Y] [Nonempty T.Y] in
theorem rounds_check (hcs : ∀ x ∈ cs, x ∈ all) (G : Game (sorts T K)) (B : Build T U) {b : Cls} {kd : Kind}
    (hk : kindOf cs b = some kd) : ((game cs G B).V b).rounds =
      frontRounds (pinOf cs b).ly + runsFrom kd.mu kd.levels + 1 := by
  rw [game_some cs G _ hk]
  show (linesCheck _ 5 kd (List.replicate _ _)).length = _
  rw [length_linesCheck _ 5 (all_counts _ (pin_mem hcs hk)).2.1, List.length_replicate]

theorem check_ok (hcs : ∀ x ∈ cs, x ∈ all) (G : Game (sorts T K)) {B : Build T U} (hB : Fair cs B) (b : Cls) (kd : Kind)
    (hk : kindOf cs b = some kd) : (checkOf cs B b).Ok 5 Fields.cm kd (1 / 2 ^ 142) ∧
      ((game cs G B).V b).rounds ≤ 241 := by
  have hm := pin_mem hcs hk
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hr⟩ :
    PinOk target (pinOf cs b) kd ∧ frontRounds (pinOf cs b).ly + runsFrom kd.mu kd.levels + 1 ≤ 241 :=
    ⟨all_pin _ hm, (all_counts _ hm).2.2.2⟩
  refine ⟨⟨fun x hx => ?_, fun l m => ?_⟩, by rw [rounds_check hcs G B hk]; exact hr⟩
  · rw [List.eq_of_mem_replicate hx]
    exact ⟨by positivity, le_rfl⟩
  · obtain ⟨hs, hf, hi⟩ := hB b kd hk l m
    have hrun : Rounds ((checkOf cs B b).front l m) (frontRounds (pinOf cs b).ly) := by
      rw [frontRounds_eq]
      exact core_front_rounds (sysOf cs B b l m)
    refine ⟨hf, hi, by simpa [checkOf] using hrun, fun lv hlv W h0 hW => ?_⟩
    refine (open_each_bridge _ _ _ (1 / 2 ^ 142) _ []).1 ?_ hrun
    have hgm : (sysOf cs B b l m).gm = kd.gm := by
      show (kindOf cs b).elim 0 Kind.gm = _
      rw [hk]
      rfl
    have hS : (sysOf cs B b l m).Ok :=
      ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, by rw [← h2] at hs; exact hs,
        Nat.two_pow_pos _, by rw [hgm]; exact h9, h10⟩
    have hL : (sysOf cs B b l m).Lines (Fintype.card E2) (1 / 2 ^ 142) := by
      rw [fintypeCard_E2]
      unfold Sys.Lines
      rw [hgm]
      exact h13
    obtain ⟨rest, hl⟩ : ∃ rest, kd.levels = lv :: rest := by
      cases hkl : kd.levels with
      | nil => rw [hkl] at hlv; cases hlv
      | cons a rest => rw [hkl] at hlv; cases hlv; exact ⟨rest, rfl⟩
    have hc : levelsOk _ _ _ kd.mu kd.levels := (all_class hm).2
    rw [hl, ← fintypeCard_E2] at hc
    rw [hl] at h12
    rw [← h1] at h0 ⊢
    refine front_front _ _ _ (sysOf cs B b l m) (1 / 2 ^ 142) (Item5 β (pinOf cs b).ly) _ W hS hL
      (layers_sound _ _ β (pinOf cs b).ly _ W h11
        (hc.2.1.2.2.2.2.2.2.2.2.2 _ (by simp [Lv.lines]))) fun h => hW ⟨?_, h⟩
    exact fun y hy => h0 _ (h12.1.le.trans (Front.top_le_phys h7 h12.2 hy))

theorem pinned_rules (hcs : ∀ x ∈ cs, x ∈ all) [Fintype T.Val] {G : Game (sorts T K)}
    {B : Build T U} (hG : Uniform G) (hB : Fair cs B) : Rules (game cs G B) (nums 241) := by
  have hc := check_ok hcs G hB
  have one : ∀ b kd, kindOf cs b = some kd → placesAt kd ≤ 167772157 ∧ _ := fun b kd hk => by
    have hm := pin_mem hcs hk
    obtain ⟨h2, h4, h5, -⟩ := all_counts _ hm
    have hr := (hc b kd hk).2
    rw [game_some cs G B hk] at hr
    exact ⟨h2, joint_rb T U _ _ (checkOf cs B b) 5 Fields.cm kd (1 / 2 ^ 142) G.fill h4 h5 (by norm_num)
      (by rw [fintypeCard_E2]; exact (all_class hm).2) cm_injOn_rows (hc b kd hk).1
      (le_trans hr (by norm_num))⟩
  refine ⟨hG.1, hG.2.1, hG.2.2, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_⟩ <;> rcases hk : kindOf cs b with _ | kd
  · rw [game_none cs G B hk]
    exact ⟨fun _ => trivial, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ h => h⟩
  · rw [game_some cs G B hk]
    exact (one b kd hk).2.1
  · rw [game_none cs G B hk]
    exact fun _ _ _ _ h => h.elim
  · rw [game_some cs G B hk]
    exact (one b kd hk).2.2.1
  · rw [game_none cs G B hk]
    intro i
    simp [idle]
  · rw [game_some cs G B hk]
    exact (one b kd hk).2.2.2.2.1
  · rw [game_none cs G B hk]
    exact fun i hi => absurd hi (Nat.not_lt_zero _)
  · rw [game_some cs G B hk]
    exact (one b kd hk).2.2.2.1
  · rw [game_none cs G B hk]
    exact Nat.zero_le _
  · exact (hc b kd hk).2
  · rw [game_none cs G B hk]
    simp [idle, Verifier.Placed]
  · rw [game_some cs G B hk]
    exact le_trans (one b kd hk).2.2.2.2.2.1 (Nat.cast_le.2 (one b kd hk).1)

section Words
variable (N : ℕ) (e : Word × Word ≃ E2) (e4 : (Fin 4 → Word) ≃ E4)
  (Ms : Cls → ℕ → Fin 4 → ℕ → ℕ → E4) (len : Cls → ℕ)

theorem word_q {b : Cls} {kd : Kind} (hk : kindOf cs b = some kd) (l m : Words N) :
    (wordBuild cs N e e4 Ms len).q b l m = codeQ e e4 5 1280 102
      (sysOf cs (wordBuild cs N e e4 Ms len) b l m) (fun x => algebraMap K E2 (Fields.cm x)) kd := by
  show (kindOf cs b).elim _ _ = codeQ e e4 5 1280 102 ((pinOf cs b).sys ((kindOf cs b).elim 0 Kind.gm) _ _) _ _
  rw [hk]
  rfl

theorem word_ok (hcs : ∀ x ∈ cs, x ∈ all) (hlen : ∀ b, ∀ kd ∈ kindOf cs b, len b ≤ 2 ^ kd.sl) : Fair cs (wordBuild cs N e e4 Ms len) := by
  intro b kd hk l m
  have h := code_ok (pin_mem hcs hk) e e4 (fun x => algebraMap K E2 (Fields.cm x))
    (sysOf cs (wordBuild cs N e e4 Ms len) b l m) rfl
  rw [word_q N e e4 Ms len hk]
  refine ⟨?_, h.1, h.2.2⟩
  have h1 := hlen b kd hk
  have h2 : 0 < 2 ^ kd.sl := Nat.two_pow_pos _
  show (stmtOf N (len b) m).length ≤ _
  simp only [stmtOf, List.length_cons, List.length_map, List.length_range]
  omega

end Words

end Aggregate.Iop.Mod.Compiled
