import Aggregate.More.Statement
import Aggregate.Outer.Proof.ClaimFold.Tree
import Aggregate.Outer.Proof.Compiled.Top
import Aggregate.Outer.Proof.Decoder.KoetterRun
import Aggregate.Outer.Statement.Transcript
open Aggregate.Iop.ClaimFold Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.Levels Aggregate.Iop.WordReading

/-! # The outer proof of the other forms: proofs, a witness and controls -/


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.More
open Aggregate.Iop

theorem classes_b : systems.all (fun c => classB (2 ^ 128) 5 target 16 c.kind) = true := by decide +kernel
theorem class_ok {c : OuterSystem} (hc : c ∈ systems) : ClassOk (2 ^ 128) 5 target c.kind :=
  (class_iff _ _ _ _).2 (List.all_eq_true.1 classes_b c hc)
theorem pins_ok : ∀ c ∈ systems, PinOk target c.pin c.kind := by decide +kernel

theorem Proof.rounds : RoundErrors := by
  intro c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := pins_ok c hc
  refine ⟨h1, h2, fun Ms stmt l rest f hl hs hf hLam => ?_⟩
  have hk := (class_ok hc).2
  rw [hl, ← h1, ← fintypeCard_E2] at hk
  rw [hl] at h12
  rw [← fintypeCard_E2] at h13
  exact core_sound _ _ _ (c.pin.sys c.kind.gm Ms stmt) 5 c.pin.cols target cm l rest f
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, hs, Nat.two_pow_pos _, h9, h10⟩ h11 h12 h13
    (by norm_num) hk cm_injOn_rows hf hLam

theorem Proof.counts : Counts := by unfold Counts; decide +kernel

open Aggregate.Iop.Decoder in
def RowOk (cols mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  c.1 = l.A ∧ Ledger (rowsOf mu l) (degOf mu l) (l.A - 1) c.2.1 c.2.2.1 c.2.2.2.1 ∧
  Serves (rowsOf mu l) (degOf mu l) (l.A - 1) c.2.1 c.2.2.1 c.2.2.2.1 ∧
  (1 ≤ c.2.2.2.2 ∧ c.2.2.2.2 < c.2.1 ∧ 0 < degOf mu l ∧
    unknowns (degOf mu l) (c.2.2.2.2 * (l.A - 1) / degOf mu l) (c.2.2.2.2 * (l.A - 1)) ≤
      conditions (rowsOf mu l) c.2.2.2.2) ∧
  cols ≤ 64 ∧ gates 64 (rowsOf mu l) (degOf mu l) (l.A - 1) c.2.1 c.2.2.1 c.2.2.2.1 ^ 100 < 2 ^ 9494
instance (cols mu : ℕ) (l : Lv) (c : ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (RowOk cols mu l c) := by
  unfold RowOk; infer_instance

theorem rows_ok : ∀ c ∈ systems, ∃ l ∈ c.kind.levels.take 1, ∃ x ∈ choices,
    RowOk c.pin.cols c.kind.mu l x := by decide +kernel

theorem Proof.decoder : Decoder := by
  intro c hc
  obtain ⟨l, hl, ⟨A, m, B, M, low⟩, hx, hA, hL, hS, ⟨h1, h2, hD, hlow⟩, hcols, hg⟩ := rows_ok c hc
  dsimp only at hA hL hS h1 h2 hlow hg
  obtain ⟨rest, hrest⟩ : ∃ rest, c.kind.levels = l :: rest := by
    cases h : c.kind.levels with
    | nil => simp [h] at hl
    | cons l' rest =>
      simp only [h, List.take_succ_cons, List.take_zero, List.mem_singleton] at hl
      exact ⟨rest, by rw [hl]⟩
  refine ⟨l, rest, m, B, M, low, hrest, hA ▸ hx, hL, hS, Koetter.koetter_of interp _ _ _ _ _ _ _ hS.1,
    ⟨h1, h2, fun B' M' h => ?_⟩, hcols, hg⟩
  exact absurd (h.1.trans_le ((unknowns_le hD B' h.2).trans hlow)) (lt_irrefl _)

theorem fold_shape : ∀ d ∈ foldings, 42 ≤ d.order.length ∧ d.order.length ≤ 45 ∧ d.J ≤ 24 ∧ d.order.Nodup ∧
    ∀ k, k ∈ d.order ↔ d.fix k = none := by decide +kernel

theorem Proof.folds : Folds := fun d hd => by
  obtain ⟨h1, h2, hJ, h3, h4⟩ := fold_shape d hd
  refine ⟨h1, h2, fun E _ _ _ f P v hE hP hv => ?_⟩
  refine (many_fold _ _ _ f _ _ _ P v ⟨h3, h4, fun k hk => List.mem_toFinset.2 ((h4 k).2 hk)⟩ hP hv).2.mono
    (max_le ?_ ?_) fun _ h => h
  all_goals
    rw [line, hE, ENNReal.div_le_iff (by simp) (by simp), one_div, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ENNReal) ^ 256 = 2 ^ 218 * 2 ^ 38 by rw [← pow_add], ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    exact_mod_cast (by omega)

section Compile
open Aggregate.Iop.Compile Aggregate.Iop.Chains Aggregate.Iop.Mod.Compiled
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild wordGame game_some game_none pinned_of_accepted lost_eq unsound_eq rounds_check5 check_ok pinned_rules word_q word_ok pin_mem

def mine : List (Pin × Kind) := systems.map fun c => (c.pin, c.kind)
theorem all_class {x : Pin × Kind} (hx : x ∈ mine) : ClassOk (2 ^ 128) 5 target x.2 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact class_ok hc
theorem all_pin : ∀ x ∈ mine, PinOk target x.1 x.2 := by decide +kernel
theorem all_counts : ∀ x ∈ mine, placesAt x.2 ≤ 201326590 ∧ x.2.levels ≠ [] ∧
    x.2.levels.length ≤ 241 ∧ frontRounds x.1.ly + runsFrom x.2.mu x.2.levels + 1 ≤ 241 := by
  decide +kernel
theorem all_fit : ∀ x ∈ mine, levelsFit x.2.mu x.2.levels = true ∧ x.1.ly.fv ≤ 32 ∧
    x.1.ly.m ≤ 35 ∧ x.1.ly.sl ≤ 37 := by decide +kernel

variable {cs : List (Pin × Kind)}

theorem pin_mem (hcs : ∀ x ∈ cs, x ∈ mine) {b : Cls} {kd : Kind} (hk : Mod.Compiled.kindOf cs b = some kd) :
    (pinOf cs b, kd) ∈ mine := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
  have : pinOf cs b = x.1 := by rw [pinOf, hx]; rfl
  rw [this]
  exact hcs x (List.mem_of_find?_eq_some hx)

/-- codeQ is a fair reading of Core5 at each class. -/
theorem code_ok {x : Pin × Kind} (hx : x ∈ mine) (e : Word × Word ≃ E2)
    (e4 : (Fin 4 → Word) ≃ E4) (cm : ℕ → E2) (S : Sys K E2 E4)
    (hS : S.ly = x.1.ly) : let q := codeQ e e4 5 1280 102 S cm x.2
    q.Fair ∧ q.Covers ∧ q.iop = outerCheckQ 5 cm x.2 (S.front (step3 S.ly)) := by
  obtain ⟨h1, h2, h3, h4⟩ := all_fit x hx
  rw [← hS] at h2 h3 h4
  obtain ⟨hs, hl⟩ := fit_levels e _ _ h1
  exact open_read _ e 5 1280 102 cm x.2 _ _ (follows_front e e4 S) hs
    (allFit_append.2 ⟨allFit_append.2 ⟨allFit_cons.2 ⟨(show 20 ≤ 102 by omega),
      allFit_one (show 20 ≤ 1280 by omega)⟩, fit_front e e4 _ h2 h3 h4⟩, hl⟩)

variable {T : Sorts} {U : Type} [Fintype T.Y] [Nonempty T.Y]

omit [Fintype T.Y] [Nonempty T.Y] in
theorem rounds_check5 (hcs : ∀ x ∈ cs, x ∈ mine) (G : Game (sorts T K)) (B : Build T U) {b : Cls} {kd : Kind}
    (hk : Mod.Compiled.kindOf cs b = some kd) : ((game cs G B).V b).rounds =
      frontRounds (pinOf cs b).ly + runsFrom kd.mu kd.levels + 1 := by
  rw [game_some cs G _ hk]
  show (linesCheck _ 5 kd (List.replicate _ _)).length = _
  rw [length_linesCheck _ 5 (all_counts _ (pin_mem hcs hk)).2.1, List.length_replicate]

/-- Each pinned class meets premise Front. -/
theorem check_ok (hcs : ∀ x ∈ cs, x ∈ mine) (G : Game (sorts T K)) {B : Build T U} (hB : Fair cs B) (b : Cls) (kd : Kind)
    (hk : Mod.Compiled.kindOf cs b = some kd) : (checkOf cs B b).Ok 5 cm kd (1 / 2 ^ 142) ∧
      ((game cs G B).V b).rounds ≤ 241 := by
  have hm := pin_mem hcs hk
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hr⟩ :
    PinOk target (pinOf cs b) kd ∧ frontRounds (pinOf cs b).ly + runsFrom kd.mu kd.levels + 1 ≤ 241 :=
    ⟨all_pin _ hm, (all_counts _ hm).2.2.2⟩
  refine ⟨⟨fun x hx => ?_, fun l m => ?_⟩, by rw [rounds_check5 hcs G B hk]; exact hr⟩
  · rw [List.eq_of_mem_replicate hx]
    exact ⟨by positivity, le_rfl⟩
  · obtain ⟨hs, hf, hi⟩ := hB b kd hk l m
    have hrun : Rounds ((checkOf cs B b).front l m) (frontRounds (pinOf cs b).ly) := by
      rw [frontRounds_eq]
      exact core_front_rounds (sysOf cs B b l m)
    refine ⟨hf, hi, by simpa [checkOf] using hrun, fun lv hlv W h0 hW => ?_⟩
    refine (open_each_bridge _ _ _ (1 / 2 ^ 142) _ []).1 ?_ hrun
    have hgm : (sysOf cs B b l m).gm = kd.gm := by
      show (Mod.Compiled.kindOf cs b).elim 0 Kind.gm = _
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

theorem pinned_rules (hcs : ∀ x ∈ cs, x ∈ mine) [Fintype T.Val] {G : Game (sorts T K)}
    {B : Build T U} (hG : Uniform G) (hB : Fair cs B) : Rules (game cs G B) { nums 241 with nb := 201326590 } := by
  have hc := check_ok hcs G hB
  have one : ∀ b kd, Mod.Compiled.kindOf cs b = some kd → placesAt kd ≤ 201326590 ∧ _ := fun b kd hk => by
    have hm := pin_mem hcs hk
    obtain ⟨h2, h4, h5, -⟩ := all_counts _ hm
    have hr := (hc b kd hk).2
    rw [game_some cs G B hk] at hr
    exact ⟨h2, joint_rb T U _ _ (checkOf cs B b) 5 cm kd (1 / 2 ^ 142) G.fill h4 h5 (by norm_num)
      (by rw [fintypeCard_E2]; exact (all_class hm).2) cm_injOn_rows (hc b kd hk).1
      (le_trans hr (by norm_num))⟩
  refine ⟨hG.1, hG.2.1, hG.2.2, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_⟩ <;> rcases hk : Mod.Compiled.kindOf cs b with _ | kd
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

theorem word_ok (N e e4 Ms len) (hcs : ∀ x ∈ cs, x ∈ mine) (hlen : ∀ b, ∀ kd ∈ Mod.Compiled.kindOf cs b, len b ≤ 2 ^ kd.sl) : Fair cs (wordBuild cs N e e4 Ms len) := by
  intro b kd hk l m
  have h := code_ok (pin_mem hcs hk) e e4 (fun x => algebraMap K E2 (cm x))
    (sysOf cs (wordBuild cs N e e4 Ms len) b l m) rfl
  rw [word_q N e e4 Ms len hk]
  refine ⟨?_, h.1, h.2.2⟩
  have h1 := hlen b kd hk
  have h2 : 0 < 2 ^ kd.sl := Nat.two_pow_pos _
  show (stmtOf N (len b) m).length ≤ _
  simp only [stmtOf, List.length_cons, List.length_map, List.length_range]
  omega

theorem Proof.compiles : Compiles :=
  ⟨fun _ _ _ _ _ _ _ hG hB => pinned_rules (fun _ h => h) hG hB,
    fun N e e4 Ms len h => ⟨word_uniform N e e4 Ms len, word_ok N e e4 Ms len (fun _ h => h) h⟩⟩
end Compile

/-! ## A witness and controls -/

open Aggregate.Iop.CoreWit Aggregate.Iop.Front Aggregate.Iop.Fields

theorem pins_room : ∀ c ∈ systems, Room c.pin c.kind := by decide +kernel

theorem have_levels : ∀ c ∈ systems, c.kind.levels ≠ [] := by decide +kernel

/-- At each class the check parts a witness from a table that is none, at the toy matrices `stack`. The columns of tree 1 end at
top. A witness exists, and its honest tree is zero past the columns and not doomed at 2^-28. The
honest tree of the zero table has the list {0}, which holds no witness. So all hypotheses of
`RoundErrors` hold there, and that tree is doomed at 2^-142. -/
theorem parts : ∀ c ∈ systems, ∃ l rest, c.kind.levels = l :: rest ∧
    let S := c.pin.sys c.kind.gm (stack c.pin.ly) [1]
    S.Commits c.pin.cols l.k ∧ S.Witness (table c.pin.ly) ∧
    Honest cm c.pin.ly.mu l (table c.pin.ly) (treeOf c.pin.ly.mu l (table c.pin.ly)) ∧
    (∀ x t, c.pin.cols ≤ t → treeOf c.pin.ly.mu l (table c.pin.ly) x t = 0) ∧
    ¬ Doomed (ENNReal.ofReal ((1 / 2 ^ 28 : ℚ) : ℝ)) (fun _ => True)
      (S.check 5 cm (l :: rest) (treeOf c.pin.ly.mu l (table c.pin.ly))) ∧
    ([1] : List K).length ≤ 2 ^ c.pin.ly.sl ∧
    (∀ x t, c.pin.cols ≤ t → treeOf c.pin.ly.mu l 0 x t = 0) ∧
    Candidates cm c.pin.ly.mu l (treeOf c.pin.ly.mu l 0) = {0} ∧ ¬ S.Witness 0 ∧
    Doomed (ENNReal.ofReal ((1 / 2 ^ 142 : ℚ) : ℝ)) (fun _ => True)
      (S.check 5 cm (l :: rest) (treeOf c.pin.ly.mu l 0)) := by
  intro c hc
  obtain ⟨l, rest, hl⟩ := List.exists_cons_of_ne_nil (have_levels c hc)
  refine ⟨l, rest, hl, ?_⟩
  intro S
  have hR := pins_room c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := pins_ok c hc
  have hk := (class_ok hc).2
  rw [hl, ← h1, ← fintypeCard_E2] at hk
  rw [hl] at h12
  have hS : S.Ok :=
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, Nat.one_le_two_pow, Nat.two_pow_pos _, h9, h10⟩
  have hH : Honest cm c.pin.ly.mu l (table c.pin.ly) (treeOf c.pin.ly.mu l (table c.pin.ly)) :=
    ⟨fun y hy => table_zero hR (hR.2.2.2.1.trans hy), fun _ _ _ _ => rfl⟩
  have hgq : ∀ l' ∈ l :: rest, (1 : ℚ) / 2 ^ 28 < Iop.pass l'.gq := fun l' hl' =>
    (hR.2.2.2.2.2.2.2 l' (hl ▸ hl')).elim (·.1) (·.2)
  have hdeg : 2 ^ (c.pin.ly.mu - l.k) - 1 + l.k < l.A - 1 :=
    (hR.2.2.2.2.2.2.2 l (hl ▸ List.mem_cons_self)).elim (·.2) fun h => absurd (by simp [hl]) h.1
  have hLam : Candidates cm c.pin.ly.mu l (treeOf c.pin.ly.mu l 0) = {0} :=
    lam_honest hk.1 hk.2.1.2.1 hdeg hk.2.1.2.2.1 hk.2.1.2.2.2.2.2.2.1 cm_injOn_rows
      ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hno : ¬ S.Witness 0 := fun h =>
    zero_ne_one (show (0 : K) = 1 from h.2.1.2.2 0 (Nat.two_pow_pos _))
  have hz : ∀ x t, c.pin.cols ≤ t → treeOf c.pin.ly.mu l 0 x t = 0 :=
    fun x t _ => OpWit.enc_zero _ (fun _ => rfl) _
  refine ⟨h12, table_witness hR _, hH, fun x t ht => OpWit.enc_zero _ (fun j => table_zero hR ?_) _,
    ?_, Nat.one_le_two_pow, hz, hLam, hno, ?_⟩
  · have e : c.pin.cols * 2 ^ (c.pin.ly.mu - l.k) = c.pin.ly.top := h12.1
    rw [← e]
    exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_add_right _ _)
  · exact core_complete K E2 E4 S 5 target (1 / 2 ^ 28) cm l rest _ _ hS h11 hk hH
      (table_witness hR _) (by positivity) hR.2.2.2.2.1 hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1
      (by rw [fintypeCard_E2]; exact fold_room) hgq
  · exact (Proof.rounds c hc).2.2 _ _ l rest _ hl Nat.one_le_two_pow hz fun W hW => by
      rw [hLam] at hW
      rw [show W = 0 from hW]
      exact hno

/-! ## Controls -/

/-- No system meets a smaller target, and each fails with one bit less in gm or with one column
less. -/
theorem tight : ∀ c ∈ systems, ¬ PinOk (target - 1 / 2 ^ 300) c.pin c.kind ∧
    ¬ PinOk target c.pin { c.kind with gm := c.kind.gm - 1 } ∧
    ¬ PinOk target { c.pin with cols := c.pin.cols - 1 } c.kind := by decide +kernel

/-- One query less at any level fails. -/
theorem query_less : ∀ c ∈ systems, ∀ i < c.kind.levels.length,
    ¬ ClassOk (2 ^ 128) 5 target (modLevel c.kind i lessQuery) := by decide +kernel

/-- A test against the build: the listing's nonces have the bits that the build's files give for each system. -/
theorem nonce_bits : systems.map (fun c => Reader.nonceBits c.pin.ly c.kind) =
    [4441, 4432, 4756, 4751, 4462, 4453, 4894, 4887, 4457, 4457, 4897, 4892, 4462, 4453,
     4462, 4453, 4894, 4887, 4457, 4457, 4889, 4890, 4078, 4074, 4277, 4268, 4457, 4457,
     4099, 4095, 4298, 4289, 4457, 4457, 4099, 4095, 4280, 4250, 4457, 4457] := by decide +kernel

end Aggregate.More
