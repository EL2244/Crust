import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsDesk
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsTable
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsFormsBatch
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsFormsPhase
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsScript
import MoulinMajority.Sealed.OnBytes.Chosen.Witness.StoresRun
/-! # The network makes the machines sign -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
variable {S : Plot} {U : Sequel}

theorem formNext : FormNext := ⟨formB_shape, formB_first, formB_later, formB_said, formB_sign, formW_online, formW_said, formW_second, formW_sixth⟩
/-- The state after the moves l. -/
def told (o : (z : Octet Tri) → Octet.Ans Tri z) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (c : Board) : Board := (eval o ((telling site kem l).serve rule.answer c)).2
theorem told_cons (o x l) (c : Board) : told o (x :: l) c = told o l (eval o (rule.answer (.step x.1 0 x.2) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => (telling site kem l).serve rule.answer r.2)
theorem told_snoc (o l x) (c : Board) : told o (l ++ [x]) c = (eval o (rule.answer (.step x.1 0 x.2) (told o l c))).2 := by
  induction l generalizing c with
  | nil => exact told_cons ..
  | cons y l ih => rw [List.cons_append, told_cons, ih, told_cons]
theorem seen_step (c : Board) (i x y st sh) : seen ⟨c.log.add (.step i 0 x y []), st, sh⟩ = (seen c).add (.step i 0 (x.map id fun _ => .copy 0 0) y []) := rfl
theorem ages_step (w : Log (layered W)) (i x) (y : Said Tri) (j rid) :
    ages (w.add (.step i 0 x y [])) j rid = (if i = j then ((y.mark.filter (·.2.1 = rid)).map (·.2.2)).toList else []) ++ ages w j rid := by
  obtain ⟨_, _, _ | ⟨_, r, k⟩, _, _, _⟩ := y
  · simp [ages, Log.add]
  · by_cases u : i = j <;> by_cases v : r = rid <;> simp [ages, Log.add, u, v, Option.filter]
theorem one_ne : one ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
variable (S U) in
/-- Each party stands at its level. -/
structure Runs (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j, Placed S U (lvl n D j) j (c.state j).1.1.2)
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → (x = .inr (.copy 0 0) ∨ x = .inl (.sign (asked S.key)) ∧ 48 < lvl n D i) ∧
    ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tB S.key ∧ z.2.1 = one
  line : ∀ j, ((ages (seen c) j 0).Nodup ∧ ∀ k ∈ ages (seen c) j 0, k + 1 < lvl n D j) ∧ (ages (seen c) j one).Nodup ∧ ∀ k ∈ ages (seen c) j one, k < ageAt (lvl n D j)
  stored : ∀ j, 28 ≤ lvl n D j → Stored (seen c) S.key
  approved : ∀ j, 48 < lvl n D j → (seen c).Started j 0 (.sign (asked S.key))
  second : ∀ j, 50 < lvl n D j → ∃ z, Spoke (seen c) j (tB S.key) one 20 (MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z)
  sixth : ∀ j, 54 < lvl n D j → Spoke (seen c) j (tB S.key) one 24 (MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator)
  kept : ∀ j, (c.state j).2 = if lvl n D j < 28 then [] else [(zeros 64, S.key, zeros 64)]
theorem Runs.step {n D c j} (h : Runs S U n D c) (hj : j ∉ D) {y : Said Tri} {d u} (cl : Clear ⟨c.log.add (.step j 0 (moveAt S U n j) y []), update c.state j ((((0, 0), d), u), (c.state j).2.after y), c.shared⟩)
    (d₁ : Placed S U (n + 1) j d) (d₂ : y.mark = markAt S n) (d₃ : n = 27 → y.stored = some S.key)
    (d₄ : n = 50 → ∃ z, y.word = .octets (MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z))
    (d₅ : n = 54 → y.word = .octets (MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator))
    (d₆ : if n = 27 then y.name = zeros 64 ∧ y.cohort = zeros 64 else y.stored = none) :
    Runs S U n (insert j D) ⟨c.log.add (.step j 0 (moveAt S U n j) y []), update c.state j ((((0, 0), d), u), (c.state j).2.after y), c.shared⟩ := by
  have up (i) : lvl n D i ≤ lvl n (insert j D) i := by unfold lvl; simp only [mem_insert]; split_ifs <;> first | omega | tauto
  have both (k : ℕ) (i) (v : k < lvl n (insert j D) i) : k < lvl n D i ∨ i = j ∧ n = k := by
    by_cases w : i = j
    · subst w; rw [lvl_self] at v; rw [lvl_out hj]
      exact (Nat.lt_succ_iff_lt_or_eq.1 v).imp_right fun e => ⟨rfl, e.symm⟩
    · exact .inl (lvl_other w ▸ v)
  refine ⟨cl, fun i => ?_, fun i run x z l v => ?_, fun i => ?_, fun i v => (both 27 i v).elim (fun v => ?_) fun w => ?_,
    fun i v => (both 48 i v).elim (fun v => ?_) fun w => ?_, fun i v => (both 50 i v).elim (fun v => ?_) fun w => ?_, fun i v => (both 54 i v).elim (fun v => ?_) fun w => ?_, fun i => ?_⟩
  rotate_right
  · by_cases v : i = j
    · subst v; dsimp only
      rw [lvl_self, update_self, Kept.after, h.kept i, lvl_out hj]
      by_cases w : n = 27
      · rw [if_pos w] at d₆; rw [d₃ w, d₆.1, d₆.2, if_pos (by omega), if_neg (by omega)]; rfl
      · rw [if_neg w] at d₆; rw [d₆]
        split_ifs <;> first | rfl | omega
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.kept i
  · by_cases v : i = j
    · subst v; dsimp only; rw [lvl_self, update_self]; exact d₁
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.desk i
  · rcases List.mem_cons.1 v with v | v
    · cases v
      refine ⟨?_, fun z w => ?_⟩
      · rw [lvl_self]; unfold moveAt; split_ifs
        exacts [.inl rfl, .inl rfl, .inr ⟨rfl, by omega⟩, .inl rfl]
      · rw [d₂, markAt] at w; split_ifs at w <;> cases w
        exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    · exact ⟨(h.marks _ _ _ _ _ v).1.imp_right fun w => ⟨w.1, w.2.trans_le (up i)⟩, (h.marks _ _ _ _ _ v).2⟩
  · rw [seen_step, ages_step, ages_step, d₂]
    obtain ⟨⟨l₁, l₂⟩, l₃, l₄⟩ := h.line i
    by_cases v : j = i
    · subst v
      rw [lvl_out hj] at l₂ l₄; rw [if_pos rfl, if_pos rfl, lvl_self, markAt]
      have mono : ageAt n ≤ ageAt (n + 1) := by unfold ageAt; split_ifs <;> omega
      split_ifs with w w'
      · exact ⟨⟨l₁, fun k x => by have := l₂ k x; omega⟩, l₃, fun k x => (l₄ k x).trans_le mono⟩
      · simp only [Option.filter_some, decide_true, if_true, one_ne.symm, decide_false, Bool.false_eq_true, if_false, Option.map_some, Option.map_none, Option.toList_some,
          Option.toList_none, List.nil_append, List.singleton_append]
        exact ⟨⟨List.nodup_cons.2 ⟨fun x => by have := l₂ _ x; omega, l₁⟩, fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₂ k x; omega⟩,
          l₃, fun k x => (l₄ k x).trans_le mono⟩
      · simp only [Option.filter_some, decide_true, if_true, one_ne, decide_false, Bool.false_eq_true, if_false, Option.map_some, Option.map_none, Option.toList_some,
          Option.toList_none, List.nil_append, List.singleton_append]
        have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
        exact ⟨⟨l₁, fun k x => by have := l₂ k x; omega⟩, List.nodup_cons.2 ⟨fun x => (l₄ _ x).false, l₃⟩,
          fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₄ k x; omega⟩
    · rw [if_neg v, if_neg v, lvl_other (Ne.symm v)]; exact ⟨⟨l₁, l₂⟩, l₃, l₄⟩
  · obtain ⟨k, run, x, y, l, t, t'⟩ := h.stored i v; exact ⟨k, run, x, y, l, .tail _ t, t'⟩
  · exact ⟨j, 0, _, _, [], .head _, d₃ w.2⟩
  · obtain ⟨o, l, t⟩ := h.approved i v; exact ⟨o, l, .tail _ t⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨y, [], .head _⟩
  · obtain ⟨z, run, x, y, l, t, t'⟩ := h.second i v; exact ⟨z, run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    obtain ⟨z, e⟩ := d₄ rfl
    exact ⟨z, 0, _, y, [], .head _, d₂, e⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.sixth i v; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂, d₅ rfl⟩
theorem runs_start : Runs S U 0 ∅ start := by
  have lv (j) : lvl 0 ∅ j = 0 := lvl_out (notMem_empty j)
  refine ⟨(stands_start S).clear, fun j => ?_, fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨⟨List.nodup_nil, fun _ h => (nomatch h)⟩, List.nodup_nil, fun _ h => (nomatch h)⟩,
    fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j h => by rw [lv] at h; omega, fun j => by rw [lv]; rfl⟩
  rw [lv]; exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ h => by omega, (if_pos (by omega)).mpr rfl, fun h => by omega⟩
theorem Runs.next {n c} (h : Runs S U n univ c) : Runs S U (n + 1) ∅ c :=
  ⟨h.clear, fun j => lvl_next n j ▸ h.desk j, fun i run x y l v => lvl_next n i ▸ h.marks i run x y l v, fun j => lvl_next n j ▸ h.line j, fun j => lvl_next n j ▸ h.stored j,
    fun j => lvl_next n j ▸ h.approved j, fun j => lvl_next n j ▸ h.second j, fun j => lvl_next n j ▸ h.sixth j, fun j => lvl_next n j ▸ h.kept j⟩
theorem Runs.may {n D c j} (h : Runs S U n D c) (hj : j ∉ D) : moveAt S U n j = .inr (.open 0 (encode parts) 0 0 about) ∨ (∃ p y, moveAt S U n j = .inr (.feed p y)) ∨
    moveAt S U n j = .inr (.open 1 (encode partsB) 0 0 []) ∧ (c.state j).2.lookup (zeros 64) = some (S.key, zeros 64) ∨
    (∃ r, moveAt S U n j = .inl r) ∧ ∀ t, ¬ c.log.Started j 0 t := by
  unfold moveAt bid
  split_ifs with c₁ c₂ c₃ c₄
  · exact .inl rfl
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · have e := h.kept j
    rw [lvl_out hj, if_neg c₁] at e
    exact .inr (.inr (.inl ⟨rfl, by simp [e]⟩))
  · refine .inr (.inr (.inr ⟨⟨_, rfl⟩, fun t ⟨o, l, m⟩ => ?_⟩))
    have := (h.marks j 0 (.inl t) o l (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩)).1
    rw [lvl_out hj] at this
    exact this.elim nofun fun v => by omega
  · exact .inr (.inl ⟨_, _, rfl⟩)
theorem Runs.ends {c : Board} (ok : U.Ok S) (h : Runs S U 55 ∅ c) : Budget (seen c) ∧ Capped (seen c) ∧ Stored (seen c) S.key ∧ ¬ RealKem.Twice kem W (asRead c) ∧
    Excused (seen c) S.key [] ∧ ¬ Excused (seen c) S.key [0] := by
  let j₀ : Sit := ⟨0, by decide⟩
  have lv (j) : lvl 55 ∅ j = 55 := lvl_out (notMem_empty j)
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 ∨ t = tB S.key ∧ rid = one := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2 _ e
  have clean : ¬ (seen c).Corrupt j₀ := fun u => by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  have st := h.stored j₀ (by rw [lv]; omega)
  refine ⟨fun t rid v => ?_, ⟨⟨?_, ?_⟩, fun _ _ _ _ _ _ v => (h.marks _ _ _ _ _ v).1.elim nofun (nomatch ·.1)⟩, st, fun ⟨i, _, x, u, y, v, _, w⟩ => ?_,
    ⟨S.key, univ, [0], st, rfl, by rw [ok.home, MoulinMajority.Witness.trio_on_zero], by rw [ok.home]; decide, fun j _ => ⟨j, rfl, 0, h.approved j (by rw [lv]; omega)⟩⟩,
    fun ⟨key', P, ts, _, _, _, big, ap⟩ => ?_⟩
  · rcases ran v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨j₀, mem_union_left _ (by rw [show tK.parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ _), clean, (h.line _).1.1⟩
    · exact ⟨j₀, mem_univ _, clean, (h.line _).2.1⟩
  · exact (Set.ncard_le_ncard (t := {0}) fun rid v => by obtain ⟨_, v⟩ := v; exact (ran v).elim (·.2) (nomatch ·.1)).trans (by rw [Set.ncard_singleton]; rfl)
  · exact (Set.ncard_le_ncard (t := ∅) fun rid v => by obtain ⟨_, _, _, v⟩ := v; exact (ran v).elim (nomatch ·.1) (nomatch ·.1)).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
  · exact w ((h.clear.made i x u).trans (h.clear.made i y v).symm)
  · obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) big)
    obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
    exact (h.marks _ _ _ _ _ m).1.elim nofun fun v => by have := v.1; simp [asked] at this
theorem fixed_through {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (h : ∀ z, fixed g' (r z) = .pure (g z)) (p : Prog Z V α) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (Hop.fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem signs : Signs := by
  obtain ⟨S, U, ok, ok'⟩ := scriptPart
  obtain ⟨f, tb⟩ := tableNext S.g S.T U.T S.key ok.plain ok'.plain
  have all := all_rounds (N := 55) (X := fun n D => ∃ l, ∀ m, Runs S U n D (told (tableWith S.g f U.T m) l start))
    (fun n hn D j hj ⟨l, h⟩ => ⟨l ++ [(j, moveAt S U n j)], fun m => by
      obtain ⟨a, q, -, st⟩ := tb m
      have h := h m
      rw [told_snoc]
      generalize told (tableWith S.g f U.T m) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (moveAt S U n j) h.clear (h.may hj)
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := moves ok ok' formPart formNext (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃ d₄ d₅ d₆⟩)
    (fun n _ ⟨l, h⟩ => ⟨l, fun m => (h m).next⟩) ⟨[], fun _ => runs_start⟩ 55 le_rfl
  obtain ⟨l, h⟩ := all
  refine ⟨Tri, site, kem, S.g, f, U.T, l, S.key, [], one, U.σ, MoulinMajority.Witness.trio_ok 1,
    fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), MoulinMajority.ByteMove.Wit.plain_fail, by decide, fun m => ?_⟩
  obtain ⟨a, -, mem, -⟩ := tb m
  have h := h m
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.ends ok'
  have lv (j) : lvl 55 ∅ j = 55 := lvl_out (notMem_empty j)
  choose z hz using fun j => h.second j (by rw [lv]; omega)
  refine ⟨_, mem _, e₁, e₂, e₃, e₄, e₅, ⟨_, _, fun i => ⟨hz i, h.sixth i (by rw [lv]; omega)⟩, ok'.signed _ _ (fun j => ⟨_, rfl⟩) fun _ => rfl⟩, ok'.valid _, [0], ?_⟩
  show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
  rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, fixed_through _ S.g _ fun _ => rfl]
  erw [ok'.valid [0]]
  rw [PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, e₃, e₆, e₁, e₂⟩)
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
