import LargeTables.Proof.Join.Bad.Step

/-! # Key generation ends sound -/
noncomputable section
namespace LargeTables.Run
namespace Over
namespace Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c l : ℕ} {s : Mid F} {T : Tb F}

/-- A pass before any first batch has passed. -/
theorem first_cost (ok : Setup F X C C') (h : Inv C C' X key c s.1 s.2.1 T) (no : ¬ ∃ g, Passed s.2.1 .first g) (i n e a y) (hx : e.length ≤ l)
    (few : used T + (l + 1 : ℕ) ≤ c) : mean (lawWith (ro law) (late C C' N X ν key (.engine (.pass i n e a y)) s) T)
      (fun r => ind (¬ After C C' X key c r) + owed c r.1.2.2.1) ≤ c * (1 / 2 ^ 297) := by
  rw [late, mean_lawWith_sample_seq]
  have step (w : Cells F) : mean (lawWith (ro law) (mid C C' N X ν key (.engine (.pass i n e a y)) (fill C' w s)) T)
      (fun r => ind (¬ After C C' X key c r) + owed c r.1.2.2.1) ≤
      mean (lawWith (ro law) (engineM C C' X key (.inr (.pass i n e a y)) (fillF C' w s.2.1, s.2.2)) T) fun r => worth c r.1.2.1 r.2 := by
    refine (mean_mono _ (g' := fun r => worth c r.1.2.2.1 r.2) fun r hr => ?_).trans (by rw [mid_engine, mean_lawWith_map]; rfl)
    have keeps := pass_keeps ok (h.fill w) i n e a y r hr (fun g k => (no ⟨g, (passed_fill w).1 k⟩).elim)
      (((priced_mid (c := c) (l := l) (.engine (.pass i n e a y)) hx _).uses T r hr).trans few)
    unfold owed worth
    split_ifs with b
    · rw [add_zero]; exact ind_mono fun na => by_contra fun ne => na (keeps fun g k _ g' x => by_contra fun m => ne ⟨g, k, g', x, m⟩)
    · rw [ind_neg (not_not.2 (keeps fun g k => (b ⟨g, k⟩).elim)), zero_add]
  refine (mean_mono _ fun w _ => step w).trans ?_
  have md {w : Cells F} : ∀ rid B g, (fillF C' w s.2.1).records rid = some B → B.first = some g → ((fillF C' w s.2.1).made g).isSome := fun rid B g k m => by
    obtain ⟨⟨x, hx, -⟩, -⟩ := (h.fill w).reach.1.record rid B k
    exact made_of_passed (h.fill w).reach ok (rewrites_setKey key) ⟨rid, B, x.2, k, hx, m⟩
  have stay (w : Cells F) : worth c (fillF C' w s.2.1) T = c * (1 / 2 ^ 297) := if_neg fun ⟨g, k⟩ => no ⟨g, (passed_fill w).1 k⟩
  have form (w : Cells F) := eng_pass (C := C) (C' := C') (X := X) (key := key) (fillF C' w s.2.1, s.2.2) i n e a y T
    (fun g k => let ⟨rid, R, _, m, o⟩ := (h.fill w).reach.1.passed i n g k; md rid R g m o) md
  simp only [form]
  have jn (w : Cells F) : (fillF C' w s.2.1).joined = s.2.1.joined := rfl
  have pd (w : Cells F) : (fillF C' w s.2.1).passed = s.2.1.passed := rfl
  simp only [jn, pd]
  cases hj : s.2.1.joined i n with
  | none => exact mean_le _ fun w _ => by rw [mean_pure]; exact (stay w).le
  | some rid =>
    cases hB : s.2.1.records rid with
    | none =>
      refine mean_le _ fun w _ => ?_
      have : (fillF C' w s.2.1).records rid = none := by simp only [fillF, hB, Option.map_none]
      simp only [Option.bind_some, this, mean_pure]; exact (stay w).le
    | some B =>
      have rc (w : Cells F) : (fillF C' w s.2.1).records rid = some (((fillF C' w s.2.1).records rid).getD B) := by simp only [fillF, hB, Option.map_some, Option.getD_some]
      have al (w : Cells F) (j) : ((((fillF C' w s.2.1).records rid).getD B).priv j).isSome = (B.priv j).isSome := by
        simp only [fillF, hB, Option.map_some, Option.getD_some]; split_ifs
        · dsimp only; split_ifs <;> simp
        · rfl
      by_cases go : s.2.1.passed i n = none ∧ ∀ j ∉ C, (B.priv j).isSome
      · refine le_trans (mean_mono _ (g' := fun w => mean (lawWith (ro law) (onPrime (descend e 0 rid)) T) fun u =>
            mean (afterPass C' key (fillF C' w s.2.1) i n rid (((fillF C' w s.2.1).records rid).getD B) a y u.1) fun f' => worth c f' u.2) fun w _ => ?_) ?_
        · rw [Option.bind_some, rc w]; dsimp only
          rw [if_pos ⟨go.1, fun j k => (al w j).trans (go.2 j k)⟩, mean_bind]
          simp only [mean_map]; rfl
        · rw [mean_comm]
          refine mean_le _ fun u hu => worth_after ok h no hj hB go.2 ((descend_adds e 0 rid u hu).2.2.trans (le_trans ?_ few))
          gcongr; exact hx.trans (Nat.le_succ l)
      · refine mean_le _ fun w _ => ?_
        rw [Option.bind_some, rc w]; dsimp only
        rw [if_neg fun k => go ⟨k.1, fun j m => (al w j).symm.trans (k.2 j m)⟩, mean_pure]; exact (stay w).le

theorem late_cost (ok : Setup F X C C') (short : Short key) (h : Inv C C' X key c s.1 s.2.1 T) (x : Move' F) (hx : Brief l x) (few : used T + weight l x ≤ c) :
    mean (lawWith (ro law) (late C C' N X ν key x s) T) (fun r => ind (¬ After C C' X key c r) + owed c r.1.2.2.1) ≤
      weight l x * price F c + tests x * (1 / Fintype.card F.Mac) + owed c s.2.1 := by
  by_cases k : (∃ i n e a y, x = .engine (.pass i n e a y)) → ∃ g, Passed s.2.1 .first g
  · rw [late, mean_lawWith_sample_seq]
    refine mean_le _ fun w _ => (mid_cost (s := fill C' w s) ok short (h.fill w) x hx few fun p => ?_).trans_eq (congrArg _ (owed_fill w _))
    obtain ⟨g, b⟩ := k p; exact ⟨g, (passed_fill w).2 b⟩
  · obtain ⟨⟨i, n, e, a, y, rfl⟩, no⟩ := Classical.not_imp.1 k
    exact le_add_left ((first_cost ok h no i n e a y hx few).trans_eq (if_neg no).symm)
theorem late_uses (x : Move' F) (hx : Brief l x) : ∀ r ∈ (lawWith (ro law) (late C C' N X ν key x s) T).support, used r.2 ≤ used T + weight l x := by
  have := ((Priced.sample (key := key) (c := 0) (unif (Cells F))).bind fun w => priced_mid (C := C) (C' := C') (N := N) (X := X) (ν := ν) x hx (fill C' w s)).uses T
  rwa [zero_add] at this

/-- The marks of the counts. -/
def isEngine : Bytes ⊕ Move' F → Bool | .inr (.engine (.hash _)) | .inr (.engine (.pass ..)) => true | _ => false
def isLong (l : ℕ) : Bytes ⊕ Move' F → Bool | .inr (.engine (.pass _ _ r ..)) => decide (l < r.length) | _ => false
def isCollect : Bytes ⊕ Move' F → Bool | .inr (.collect ..) => true | _ => false
def isOther : Bytes ⊕ Move' F → Bool | .inl _ | .inr (.move (.hash _)) | .inr (.collect ..) | .inr (.engine _) => false | _ => true
theorem marks (x : Move' F) : weight l x ≤ (isEngine (.inr x)).toNat * (l + 1) + (isCollect (.inr x)).toNat + (isOther (.inr x)).toNat ∧
    tests x ≤ (isOther (.inr x)).toNat := by
  cases x with
  | engine z => cases z <;> simp [weight, tests, isEngine, isCollect, isOther]
  | move z => simp [weight, tests]
  | _ => simp [weight, tests, isEngine, isCollect, isOther]
theorem brief {x : Move' F} (h : (isLong l (.inr x)).toNat ≤ 0) : Brief l x := by
  cases x with
  | engine z => cases z <;> simp_all [Brief, isLong]
  | _ => trivial

theorem run_cost (ok : Setup F X C C') (short : Short key) {α : Type} (P : Acts F α) : ∀ (e n m : ℕ) (s : Mid F) (T : Tb F),
    Law.Calls isEngine P e → Law.Calls (isLong l) P 0 → Law.Calls isCollect P n → Law.Calls isOther P m → Inv C C' X key c s.1 s.2.1 T →
    used T + (e * (l + 1) + n + m : ℕ) ≤ c → mean (lawWith (ro law) (P.serve (hostOf (late C C' N X ν key)) s) T) (fun r => ind ¬ Sound key false r.1.2.2.1 r.1.2.1) ≤
      (e * (l + 1) + n + m : ℕ) * price F c + m * (1 / Fintype.card F.Mac) + owed c s.2.1 := by
  induction P with
  | ret a => intro e n m s T _ _ _ _ h _; exact (mean_pure _ _).le.trans ((ind_neg (not_not.2 h.sound)).le.trans zero_le)
  | draw μ k ih =>
    intro e n m s T he hl hn hm h few
    exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b e n m s T (he b hb) (hl b hb) (hn b hb) (hm b hb) h few)
  | ask x k ih =>
    intro e n m s T he hl hn hm h few
    have cut : (Prog.ask x k).serve (hostOf (late C C' N X ν key)) s = hostOf (late C C' N X ν key) x s >>= fun r => (k r.1).serve (hostOf (late C C' N X ν key)) r.2 := rfl
    rw [cut, mean_lawWith_seq]
    rcases x with z | x
    · refine mean_le _ fun r hr => ?_
      obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hr
      have u := (Priced.hash (F := F) (key := key) (c := c) z).uses T d hd
      rw [onHash, lawWith_call] at hd
      have ad := (call_adds (.inl (.inl (.inl (.inr z)))) d hd).1
      exact ih d.1 e n m s d.2 (he.2 _) (hl.2 _) (hn.2 _) (hm.2 _) (h.quiet ad h.reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ e => by cases e)
        (h.still ad fun _ e => e ▸ id)) (le_trans (add_le_add (by simpa using u) le_rfl) few)
    · obtain ⟨w, t⟩ := marks (l := l) x
      have bx := brief hl.1
      set e' := e - (isEngine (.inr x)).toNat; set n' := n - (isCollect (.inr x)).toNat; set m' := m - (isOther (.inr x)).toNat
      have ee : e = e' + (isEngine (.inr x)).toNat := (Nat.sub_add_cancel he.1).symm
      have W : weight l x + (e' * (l + 1) + n' + m') ≤ e * (l + 1) + n + m := by
        have := hn.1; have := hm.1; rw [ee, add_mul]; omega
      have M : tests x + m' ≤ m := by have := hm.1; omega
      have few' : used T + (weight l x + (e' * (l + 1) + n' + m') : ℕ) ≤ c := le_trans (add_le_add le_rfl (Nat.cast_le.2 W)) few
      rw [Nat.cast_add, ← add_assoc] at few'
      calc _ ≤ mean (lawWith (ro law) (late C C' N X ν key x s) T) fun r => ind (¬ After C C' X key c r) + owed c r.1.2.2.1 +
            ((e' * (l + 1) + n' + m' : ℕ) * price F c + m' * (1 / Fintype.card F.Mac)) := by
            refine mean_mono _ fun r hr => ?_
            by_cases a : After C C' X key c r
            · refine (ih r.1.1 e' n' m' r.1.2 r.2 (he.2 _) (by simpa using hl.2 _) (hn.2 _) (hm.2 _) a (le_trans (add_le_add (late_uses x bx r hr) le_rfl) few')).trans ?_
              rw [add_comm]; exact add_le_add le_add_self le_rfl
            · rw [ind_pos a]; exact le_add_right (le_add_right (mean_le_one _ fun _ => ind_le_one _))
        _ ≤ weight l x * price F c + tests x * (1 / Fintype.card F.Mac) + owed c s.2.1 +
            ((e' * (l + 1) + n' + m' : ℕ) * price F c + m' * (1 / Fintype.card F.Mac)) := by
            rw [mean_add_const]; exact add_le_add (late_cost ok short h x bx (le_self_add.trans few')) le_rfl
        _ = (weight l x + (e' * (l + 1) + n' + m') : ℕ) * price F c + (tests x + m' : ℕ) * (1 / Fintype.card F.Mac) + owed c s.2.1 := by push_cast; ring
        _ ≤ _ := add_le_add (add_le_add (mul_le_mul_left (Nat.cast_le.2 W) _) (mul_le_mul_left (Nat.cast_le.2 M) _)) le_rfl

theorem inv_first : Inv C C' X key c ({} : F.Home) {} fun _ => none :=
  ⟨reach_first, nofun, nofun, fun _ _ _ _ h => (h rfl).elim, nofun, nofun, nofun, nofun, fun _ ⟨_, _, _, h, _⟩ => (by cases h), .inr ⟨nofun, False.elim, nofun⟩⟩

theorem total (c m : ℕ) : (c : ℝ≥0∞) * price F c + m * (1 / Fintype.card F.Mac) + c * (1 / 2 ^ 297) ≤ .ofReal (F.keyTerm c m) := by
  have d : (0 : ℝ) < Fintype.card F.Dg := by exact_mod_cast Fintype.card_pos
  have a : (0 : ℝ) < Fintype.card F.Mac := by exact_mod_cast Fintype.card_pos
  have b : (0 : ℝ) ≤ MoulinCores.bits 263 := (Real.rpow_pos_of_pos two_pos _).le
  rw [keyTerm, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos a, ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  calc _ = c * ((2 / Common.q) ^ 12 + 1 / 2 ^ 297) + m / Fintype.card F.Mac + 1 * (c : ℝ≥0∞) ^ 2 / Fintype.card F.Dg := by
        simp only [price, div_eq_mul_inv]; ring
    _ ≤ _ := by gcongr; exacts [sizes, by norm_num]
end Bad
end Over
open Common Frame Over Over.Bad

theorem stepBad : StepBad := fun p F X C C' N ν key α P h h' n m e l ok short calls counts => by
  have s := ((late_same (C := C) (C' := C') (N := N) (X := X) (ν := ν) (key := key) P).map fun r => ¬ Sound key false r.2.2.1 r.2.1).lazy_eq law fun _ => none
  have r := run_cost (N := N) (ν := ν) (c := e * (l + 1) + n + m) (l := l) ok short P e n m ({}, {}, fun _ => none) (fun _ => none)
    (by convert counts.1 using 1; funext x; rcases x with _ | x <;> [rfl; cases x <;> first | rfl | (rename_i z; cases z <;> rfl)])
    (by convert counts.2 using 1; funext x; rcases x with _ | x <;> [rfl; cases x <;> first | rfl | (rename_i z; cases z <;> rfl)])
    (by convert calls.2.2.1 using 1; funext x; rcases x with _ | x <;> [rfl; cases x <;> rfl])
    (by convert calls.2.2.2 using 1; funext x; rcases x with _ | x <;> [rfl; cases x <;> first | rfl | (rename_i z; cases z <;> rfl)])
    inv_first (by simp [used])
  refine le_trans ?_ (r.trans (le_trans ?_ (total _ m)))
  · rw [Over.odds, s, ← mean_ind_true, lazy_eq_lawWith, mean_map, whole_host]
    erw [mean_lawWith_map, mean_lawWith_seq]
    refine mean_mono _ fun r _ => ?_
    erw [mean_lawWith_sample_seq]
    exact mean_le _ fun w _ => (mean_lawWith_pure ..).le.trans (ind_congr (not_congr (sound_fill w))).le
  · refine add_le_add le_rfl ?_; unfold owed; split_ifs; exacts [zero_le, le_rfl]

end LargeTables.Run
