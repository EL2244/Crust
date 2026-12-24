import Aggregate.Outer.Proof.Cells.All
import Aggregate.Outer.Proof.Reading.Count
import Aggregate.Outer.Proof.Reading.Walk
open Aggregate.Iop.Levels

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Aggregate.Iop.Compile Aggregate.Iop.Chains

section One
variable {T : Sorts} {U K E : Type} [Field K] [Field E] [Algebra K E] [Fintype E]
  (c : OuterCheck T U K E) (nz : ℕ) (cm : ℕ → K) (kd : Kind) (fill : T.Row)

theorem finds_iff (l : T.Keys) (m : Flat (sorts T K)) :
    ((c.reading nz cm kd).V fill).Finds l m ↔ ∃ W, c.Holds cm kd l m.msg (m.words 1) W := by
  show (∃ W ∈ (if h : ∃ W, c.Holds cm kd l m.msg (m.words 1) W then some h.choose else none),
    c.wit l m.msg W) ↔ _
  by_cases h : ∃ W, c.Holds cm kd l m.msg (m.words 1) W
  · rw [dif_pos h]
    exact ⟨fun _ => h, fun _ => ⟨_, rfl, h.choose_spec.2⟩⟩
  · rw [dif_neg h]
    exact ⟨fun ⟨_, hw, _⟩ => by simp at hw, fun h' => absurd h' h⟩

variable {kd}

theorem commitAt_lt {q : ℕ} (hne : kd.levels ≠ []) (fl : List ℚ) {i : ℕ} (hi : i < kd.levels.length) :
    commitAt fl.length kd.levels i < (linesCheck q nz kd fl).length := by
  have := inner_le kd.levels kd.mu i hi
  rw [length_linesCheck q nz hne, commitAt]
  unfold inner at this
  split <;> omega

theorem commits_val (hne : kd.levels ≠ [])
    (hR : (linesCheck (Fintype.card E) nz kd c.fl).length ≤ 2 ^ 16) {t : Compile.Tree} {n : RoundNumber}
    (h : (c.reading nz cm kd).commits t = some n) :
    ∃ i < kd.levels.length, treeOf i = t ∧ n.val = commitAt c.fl.length kd.levels i := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := levelOf_spec hi
  have := commitAt_lt (q := Fintype.card E) nz hne c.fl h1
  exact ⟨i, h1, h2, Nat.mod_eq_of_lt (by omega)⟩

theorem commits_treeOf (hnl : kd.levels.length ≤ 241) {j : ℕ} (hj : j < kd.levels.length) :
    (c.reading nz cm kd).commits (treeOf j) =
      some (Fin.ofNat (2 ^ 16) (commitAt c.fl.length kd.levels j)) := by
  show (levelOf kd.levels.length (treeOf j)).map _ = _
  rw [levelOf_treeOf hnl hj]
  rfl

end One

theorem joint_rb : JointRbStmt := by
  intro T U K E _ _ _ _ _ _ _ c nz cm kd κ fill hne hnl hnz hok hcm hc V hR
  have hR' : (linesCheck (Fintype.card E) nz kd c.fl).length ≤ 2 ^ 16 := hR
  have hpos : 0 < kd.levels.length := List.length_pos_iff.2 hne
  have hnn := linesCheck_nonneg (fl := c.fl) hok fun x hx => (hc.1 x hx).1
  have hle := Each.linesCheck_le (fl := c.fl) hok fun x hx => (hc.1 x hx).2
  have htimed : ∀ l m, (c.reading nz cm kd).Timed (c.q l m).iop 0 := fun l m => by
    rw [(hc.2 l m).2.1]
    refine timed_outerCheckQ _ _ kd (hc.2 l m).2.2.1 (one_le_k _ _ hok) fun j hj hj' => ?_
    refine ⟨_, commits_treeOf c nz cm hnl hj', ?_⟩
    have h1 := commitAt_lt (q := Fintype.card E) nz hne c.fl hj'
    have h2 := inner_lt kd.levels 0 j hj hj'.le
    show commitAt c.fl.length kd.levels j % 2 ^ 16 + 1 = _
    rw [Nat.mod_eq_of_lt (by omega), commitAt, if_neg (by omega)]
    unfold inner at h2 ⊢
    omega
  have hwalk := walk_rb (sorts T K) U (ℕ → E) (c.reading nz cm kd) fill rfl
    (commits_treeOf c nz cm hnl hpos) hnn
    (fun l m => ⟨(hc.2 l m).1, by
      show (c.q l m).iop.Ordered 1
      rw [(hc.2 l m).2.1]
      exact (open_tree E nz _ kd _).2, htimed l m⟩)
    fun l m ws hws hf => by
      obtain ⟨lv, rest, hl⟩ := List.exists_cons_of_ne_nil hne
      have hlv : lv ∈ kd.levels.head? := by rw [hl]; rfl
      show DoomedBy _ (linesCheck (Fintype.card E) nz kd c.fl) ((c.q l m.msg).iop.tree ws)
      have e : ws 0 = fun x t => algebraMap K E (c.first (m.words 1 (leaf x)) t) := funext hws
      rw [(hc.2 l m.msg).2.1, (open_tree E nz _ kd _).1, e]
      refine open_each K E nz c.cols κ cm kd lv rest (c.wit l m.msg) _ c.fl
        (fun x => c.first (m.words 1 (leaf x))) hl hnz hok hcm
        (fun x t ht => if_neg (by omega)) (hc.2 l m.msg).2.2.1 ((hc.2 l m.msg).2.2.2 lv hlv)
        fun W hW hw => hf ((finds_iff c nz cm kd fill l m).2 ⟨W, ⟨lv, hlv, hW⟩, hw⟩)
  refine ⟨hwalk.1, hwalk.2, fun i hi => ?_, fun n => ?_, ?_, finds_iff c nz cm kd fill, htimed, ?_⟩
  · have hi' : i < (linesCheck (Fintype.card E) nz kd c.fl).length := hi
    have e : V.line i = (linesCheck (Fintype.card E) nz kd c.fl)[i] := List.getD_eq_getElem _ _ hi'
    rw [e]
    exact ⟨hnn _ (List.getElem_mem hi'), hle _ (List.getElem_mem hi')⟩
  · by_cases h : ∃ j, 0 < j ∧ j < kd.levels.length ∧ n.val = commitAt c.fl.length kd.levels j
    · obtain ⟨j, hj0, hj, hn⟩ := h
      refine le_trans (Set.encard_le_encard (t := {treeOf 0, treeOf j}) fun t ht => ?_)
        (le_trans (Set.encard_insert_le _ _) (by rw [Set.encard_singleton]; rfl))
      obtain ⟨i, hi, rfl, hi'⟩ := commits_val c nz cm hne hR' ht
      by_cases h0 : i = 0
      · exact Or.inl (by rw [h0])
      · refine Or.inr (congrArg treeOf ?_)
        have h1 := inner_lt kd.levels 0 j hj0 hj.le
        have h2 := inner_lt kd.levels 0 i (by omega) hi.le
        have h3 := inner_lt kd.levels i j
        have h4 := inner_lt kd.levels j i
        rw [hi', commitAt, commitAt, if_neg h0, if_neg (by omega)] at hn
        unfold inner at h1 h2 h3 h4
        omega
    · refine le_trans (Set.encard_le_encard (t := {treeOf 0}) fun t ht => ?_)
        (by rw [Set.encard_singleton]; exact one_le_two)
      obtain ⟨i, hi, rfl, hi'⟩ := commits_val c nz cm hne hR' ht
      by_cases h0 : i = 0
      · exact congrArg treeOf h0
      · exact absurd ⟨i, by omega, hi, hi'⟩ h
  · refine encard_places kd.levels.length (depthAt kd) _ fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨i, hi, ht, -⟩ := commits_val c nz cm hne hR' hn
    have hd : (V.depth p.tree).val ≤ depthAt kd i := by
      show ((levelOf kd.levels.length p.tree).elim 0 fun i => Fin.ofNat 256 (depthAt kd i)).val ≤ _
      rw [← ht, levelOf_treeOf hnl hi]
      exact Nat.mod_le _ _
    have h2' : p.height.val ≤ (V.depth p.tree).val := h2
    exact ⟨i, hi, ht.symm, by omega,
      lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  · rintro l tr m rows ⟨a, -, hacc, -⟩
    have h := length_of_accepts _ _ _ _ _ (hc.2 l a.1).1 (by
      rw [(hc.2 l a.1).2.1, (open_tree E nz _ kd _).1]
      exact rounds_outerCheck _ kd (hc.2 l a.1).2.2.1 _) hacc
    show tr.length = (linesCheck (Fintype.card E) nz kd c.fl).length
    rw [length_linesCheck _ nz hne, ← h]
    simp [Reading.parsed]

theorem classes_facts : ∀ x ∈ classes, x.1 < 256 ∧ placesAt x.2 ≤ 167772157 ∧
    runsFrom x.2.mu x.2.levels + 1 ∈ [33, 39] ∧ x.2.levels ≠ [] ∧ x.2.levels.length ≤ 241 := by
  decide +kernel

theorem mem_of_lookup {β : Type} {b : ℕ} {v : β} : ∀ {l : List (ℕ × β)},
    l.lookup b = some v → (b, v) ∈ l
  | [], h => by simp at h
  | (a, w) :: l, h => by
      by_cases e : b = a
      · subst e
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        rw [h]
        exact List.mem_cons_self
      · have e' : (b == a) = false := by simpa using e
        simp only [List.lookup_cons, e'] at h
        exact List.mem_cons_of_mem _ (mem_of_lookup h)

section All
variable {T : Sorts} {U K E : Type} [Field K] [Field E] [Algebra K E] [Fintype E]
  (G : Game (sorts T K)) (c : Cls → OuterCheck T U K E) (cm : ℕ → K)

theorem game_some {b : Cls} {kd : Kind} (h : kindOf b = some kd) :
    (game G c cm).V b = ((c b).reading 5 cm kd).V G.fill := by
  show (kindOf b).elim _ _ = _
  rw [h]
  rfl

theorem game_none {b : Cls} (h : kindOf b = none) : (game G c cm).V b = idle (G.V b) := by
  show (kindOf b).elim _ _ = _
  rw [h]
  rfl

theorem pinned_of_accepted {R : DB (Cell (sorts T K)) T.Val} {r : Run (sorts T K)}
    (h : (game G c cm).Accepted R r) : ∃ kd, kindOf r.chain.cls = some kd := by
  cases hk : kindOf r.chain.cls with
  | some kd => exact ⟨kd, rfl⟩
  | none =>
      obtain ⟨-, u, -, hu⟩ := h
      rw [game_none G c cm hk] at hu
      exact hu.elim

theorem lost_eq : Lost G c cm = (game G c cm).Err := by
  funext R D
  refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
  obtain ⟨kd, hk⟩ := pinned_of_accepted G c cm hr
  unfold Game.Finds
  rw [game_some G c cm hk, finds_iff]
  simp only [hk, Option.mem_def, Option.some.injEq, forall_eq', not_exists]
  cases r.chain <;> rfl

theorem unsound_eq : Unsound G c cm = (game G c cm).Unsound := by
  funext R
  refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
  obtain ⟨kd, hk⟩ := pinned_of_accepted G c cm hr
  rw [game_some G c cm hk]
  exact ⟨fun h w ⟨W, _, hW⟩ => h W hW, fun h W hW => h (some W) ⟨W, rfl, hW⟩⟩

end All

theorem joint_end : JointEndStmt := by
  intro T U K E W _ _ _ _ _ _ _ _ _ _ _ G c cm R n luck P ψ q d h hE hcm hdig hcv hstream hR hc
  have one : ∀ b kd, kindOf b = some kd → placesAt kd ≤ 167772157 ∧ _ := fun b kd hk => by
    have hm := mem_of_lookup hk
    obtain ⟨-, h2, -, h4, h5⟩ := classes_facts _ hm
    have hr := (hc b kd hk).2
    rw [game_some G c cm hk] at hr
    exact ⟨h2, joint_rb T U K E (c b) 5 cm kd (1 / 2 ^ 142) G.fill h4 h5 (by norm_num)
      (by rw [hE]; exact (classes_ok _ hm).2) hcm (hc b kd hk).1 (le_trans hr hR)⟩
  have hrules : Rules (game G c cm) (nums R) := by
    refine ⟨hdig, hcv, hstream, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_⟩ <;> rcases hk : kindOf b with _ | kd
    · rw [game_none G c cm hk]
      exact ⟨fun _ => trivial, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ h => h⟩
    · rw [game_some G c cm hk]
      exact (one b kd hk).2.1
    · rw [game_none G c cm hk]
      exact fun _ _ _ _ h => h.elim
    · rw [game_some G c cm hk]
      exact (one b kd hk).2.2.1
    · rw [game_none G c cm hk]
      intro i
      simp [idle]
    · rw [game_some G c cm hk]
      exact (one b kd hk).2.2.2.2.1
    · rw [game_none G c cm hk]
      exact fun i hi => absurd hi (Nat.not_lt_zero _)
    · rw [game_some G c cm hk]
      exact (one b kd hk).2.2.2.1
    · rw [game_none G c cm hk]
      exact Nat.zero_le _
    · exact (hc b kd hk).2
    · rw [game_none G c cm hk]
      simp [idle, Verifier.Placed]
    · rw [game_some G c cm hk]
      exact le_trans (one b kd hk).2.2.2.2.2.1 (Nat.cast_le.2 (one b kd hk).1)
  refine ⟨hrules, fun hluck hP hψ => ?_⟩
  have hN : (nums R).Ok := by
    refine ⟨?_, ?_, ?_, le_rfl⟩ <;> simp only [nums]
    · positivity
    · positivity
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  obtain ⟨h1, h2⟩ := root_ob (sorts T K) W n (game G c cm) (nums R) luck P ψ q d h hrules hN hluck hP hψ
  rw [lost_eq, unsound_eq]
  refine ⟨h1, fun hq => le_trans (h2 hq) (le_of_eq ?_)⟩
  have e : ((nums R).r2 : ℝ) = 1 / 2 ^ 256 := by
    simp only [nums, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  rw [e, pow_succ (2 : ℝ) 256, mul_one_div, div_div]

end Aggregate.Iop.CompileOuter
