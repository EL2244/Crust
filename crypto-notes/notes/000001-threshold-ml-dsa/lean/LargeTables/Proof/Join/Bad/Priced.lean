import LargeTables.Proof.Join.Bad.Next

/-! # What a turn costs in counted calls -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c : ℕ} {α β : Type}

/-- The price of one counted call. -/
def price (F : Frame p) (c : ℕ) : ℝ≥0∞ := c / Fintype.card F.Dg + (2 / Common.q) ^ 12
/-- The program makes at most w counted calls, and pays for each. -/
structure Priced (key : KeyOnly.Key) (c : ℕ) (x : O F α) (w : ℕ) : Prop where
  uses : ∀ T : Tb F, ∀ r ∈ (lawWith (ro law) x T).support, used r.2 ≤ used T + w
  pays : ∀ (T : Tb F) f g Old, #Old ≤ c → Clear key f T g Old → mean (lawWith (ro law) x T) (fun r => ind ¬ Clear key f r.2 g Old) ≤ w * price F c
namespace Priced
theorem of_adds {x : O F α} (h : ∀ T, ∀ r ∈ (lawWith (ro law) x T).support, Adds (fun z => ¬ Counted z) T r.2) : Priced key c x 0 :=
  ⟨fun T r hr => by simpa using (h T r hr).used_le fun _ i => i,
    fun T f g Old _ k => (mean_le _ fun r hr => (ind_neg (not_not.2 (k.adds (h T r hr) fun _ i => i))).le).trans zero_le⟩
theorem mono {x : O F α} {w w'} (h : Priced key c x w) (l : w ≤ w') : Priced key c x w' :=
  ⟨fun T r hr => (h.uses T r hr).trans (by gcongr), fun T f g Old n k => (h.pays T f g Old n k).trans (by gcongr)⟩
theorem pure (a : α) : Priced key c (Pure.pure a : O F α) 0 := of_adds fun T r hr => by rw [mem_lawWith_pure.1 hr]; exact .refl ..
theorem sample (l : PMF α) : Priced key c (Common.sample l : O F α) 0 := of_adds fun T r hr => by rw [(mem_lawWith_sample.1 hr).2]; exact .refl ..
theorem bind {x : O F α} {k : α → O F β} {w w'} (h : Priced key c x w) (h' : ∀ a, Priced key c (k a) w') : Priced key c (x >>= k) (w + w') := by
  refine ⟨fun T r hr => ?_, fun T f g Old n cl => ?_⟩
  · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    refine ((h' y.1).uses y.2 r hr).trans ?_
    rw [Nat.cast_add, ← add_assoc]; gcongr; exact h.uses T y hy
  · rw [mean_lawWith_seq, Nat.cast_add, add_mul]
    refine le_trans (mean_mono _ fun y _ => ?_) ((mean_add_const _ _ _).le.trans (add_le_add (h.pays T f g Old n cl) le_rfl))
    by_cases k : Clear key f y.2 g Old
    · exact le_add_left ((h' y.1).pays y.2 f g Old n k)
    · rw [ind_pos k]; exact le_add_right (mean_le_one _ fun _ => ind_le_one _)
theorem map {x : O F α} {w} (h : Priced key c x w) (k : α → β) : Priced key c (k <$> x) w := by
  rw [map_eq_pure_bind]; exact h.bind (w' := 0) fun _ => pure _
theorem call (z : Z F) : Priced key c (Common.call z : O F _) 1 :=
  ⟨fun T r hr => (call_adds z r (by rwa [lawWith_call] at hr)).2.2,
    fun T f g Old n k => by rw [lawWith_call]; simpa [price] using clear_call k n (lucky_mass f g) z⟩
theorem descend (l : List F.setting.Pub) (k d) : Priced key c (onPrime (Setting.descend l k d)) l.length :=
  ⟨fun _ r hr => (descend_adds l k d r hr).2.2, fun _ _ _ _ n cl => (clear_descend cl n l k d).trans (by gcongr; exact le_self_add)⟩
theorem ite {x y : O F α} {w} (q : Prop) [Decidable q] (h : Priced key c x w) (h' : Priced key c y w) : Priced key c (if q then x else y) w := by
  split_ifs; exacts [h, h']
theorem hash (z : Bytes) : Priced key c (onHash (F := F) z) 0 := of_adds fun T r hr => by
  rw [onHash, lawWith_call] at hr; exact (call_adds (.inl (.inl (.inl (.inr z)))) r hr).1.mono fun _ e => e ▸ id
theorem tags (l j y) : Priced key c (tagsO (F := F) C l j y) 0 := of_adds fun _ r hr => (tags_adds r hr).mono fun _ ⟨_, e⟩ => e ▸ id
theorem send (s j l o₁ o₂ y) : Priced key c (sendO (F := F) C s j l o₁ o₂ y) 0 := of_adds fun _ r hr => (send_adds r hr).2.mono fun _ ⟨_, e⟩ => e ▸ id
theorem move (W x) : Priced key c (moveO (F := F) C N ν W x) 0 := of_adds fun _ r hr => (move_adds r hr).mono fun z h k => by
  rcases z with (((z | z) | z) | z) | z
  exacts [h.1 z rfl, k, h.2 z rfl, k, k]
theorem passes (s j l o₁ o₂ v) : Priced key c (passO (F := F) C key s j l o₁ o₂ v) 0 :=
  .ite _ (pure _) (.ite _ (.ite _ (send ..) (pure _)) (.ite _ (send ..) (pure _)))
end Priced

/-! ## The calls of the functionality, written out -/
variable (t : F.setting.Func × (F.Dg → Option (Items F)))
theorem eng_hash (z) : engineM C C' X key (.inr (.hash z)) t = (·, t) <$> call (R := ZV F) (primed z) := by
  simp only [engineM, copyBy, engineL, adversary, onPrime, via_map, via_call, Functor.map_map]
theorem eng_draw (j) : engineM C C' X key (.inl (.draw j)) t = if j ∉ C ∧ t.1.ready then
    (fun a => (some a, { t.1 with salts := t.1.salts.draw j a }, t.2)) <$> sample (unif F.Dg) else pure (none, t) := by
  simp only [engineM, copyBy, engineL, user, onPrime]
  split_ifs
  · simp only [via_map, via_sample, Functor.map_map]
  · rfl
theorem eng_start (j x a) : engineM C C' X key (.inl (.start j x a)) t = match X.profile x with
    | none => pure (none, t)
    | some y => if t.1.salts.newest j = some (y.salt j) ∧ ∀ ρ x, (y.prog.given j t.1.store (t.1.held j) ρ x).isSome then (fun rid : F.Dg =>
        let B := (t.1.records rid).getD { x, prog := y.prog }
        if B.x = x ∧ B.priv j = none then (some (rid, t.1.salts.count j), joinedAt t.1 j rid B a, t.2)
        else (none, { t.1 with salts := t.1.salts.spend j }, t.2)) <$> call (R := ZV F) (primed (.name x))
      else pure (none, t) := by
  simp only [engineM, copyBy, engineL, user, onPrime]
  cases X.profile x with
  | none => rfl
  | some y =>
    dsimp only
    split_ifs
    · simp only [via_map, via_call, Functor.map_map]
      congr 1; funext rid; split_ifs <;> rfl
    · rfl
/-- The state after a pass whose chain ends in g. -/
def afterPass (C' : Finset p.Party) (key : KeyOnly.Key) (f : F.setting.Func) (i : p.Party) (n : ℕ) (rid : F.Dg) (B : F.setting.Record) (shift : F.setting.Vals)
    (y : F.setting.Vectors) (g : F.Dg) : PMF F.setting.Func :=
  if B.first = some g then .pure { f with passed := put f.passed i n (some g) }
  else if B.first = none ∧ f.made g = none ∧ B.prog.Within shift then B.prog.pieces.map fun piece =>
    let f' := firstAt f i n rid g B (B.prog.outs C' (valuesOf C' f B piece shift) y)
    if orderOf f i n = some .first then setKey C' key f' g else f'
  else .pure f
theorem eng_pass (i n e a y) (T : Tb F) (hp : ∀ g, t.1.passed i n = some g → (t.1.made g).isSome)
    (hb : ∀ rid B g, t.1.records rid = some B → B.first = some g → (t.1.made g).isSome) :
    lawWith (ro law) (engineM C C' X key (.inr (.pass i n e a y)) t) T = match t.1.joined i n, (t.1.joined i n).bind t.1.records with
      | some rid, some R => if t.1.passed i n = none ∧ ∀ j ∉ C, (R.priv j).isSome then (lawWith (ro law) (onPrime (descend e 0 rid)) T).bind fun r =>
          (afterPass C' key t.1 i n rid R a y r.1).map fun f' => (((), f', t.2), r.2) else .pure (((), t), T)
      | _, _ => .pure (((), t), T) := by
  have stay (U : Tb F) : lawWith (ro law) ((fun r : Unit × F.setting.Func => (r.1, r.2, t.2)) <$> (fun r : Unit × F.setting.Func => match r.2.passed i n with
      | some g => if t.1.made g = none ∧ orderOf t.1 i n = some Order.first then ((), setKey C' key r.2 g) else r
      | none => r) <$> (pure ((), t.1) : O F _)) U = .pure (((), t), U) := by
    simp only [map_pure, lawWith_pure]
    split
    · rename_i g hg; rw [if_neg fun h => by simpa [h.1] using hp g hg]
    · rfl
  simp only [engineM, copyBy, adversary]
  cases h₁ : t.1.joined i n with
  | none => exact stay T
  | some rid =>
    cases hB : t.1.records rid with
    | none => simp only [Option.bind_some, hB]; exact stay T
    | some R =>
      simp only [Option.bind_some, hB]
      split_ifs with h
      · simp only [onPrime, via_bind, map_bind, lawWith_seq]
        congr 1; funext r
        simp only [afterPass]
        split_ifs with k₁ k₂ k₃
        · simp only [via_pure, map_pure, lawWith_pure, PMF.pure_map, Setting.put, update_self]
          rw [if_neg fun h => by simpa [h.1] using hb rid R _ hB k₁]
        · simp only [via_map, via_sample, Functor.map_map, lawWith_map, lawWith_sample, PMF.map_comp]
          congr 1; funext piece
          simp only [comp, Setting.put, update_self, k₂.2.1, k₃, and_self, if_true]; rfl
        · simp only [via_map, via_sample, Functor.map_map, lawWith_map, lawWith_sample, PMF.map_comp]
          congr 1; funext piece
          simp only [comp, Setting.put, update_self, k₃, and_false, if_false]; rfl
        · rw [PMF.pure_map]; exact stay r.2
      · exact stay T
theorem priced_pass (i n e a y) : Priced key c (engineM C C' X key (.inr (.pass i n e a y)) t) e.length := by
  simp only [engineM, copyBy, adversary]
  refine .map (.map ?_ _) _
  split
  · split_ifs
    · simp only [onPrime, via_bind]
      refine (Priced.descend e 0 _).bind (w' := 0) fun g => ?_
      split_ifs
      · exact .pure _
      · simp only [via_map, via_sample]; exact (Priced.sample _).map _
      · exact .pure _
    · exact (Priced.pure _).mono zero_le
  · exact (Priced.pure _).mono zero_le
theorem priced_result (j n) : Priced key c (engineM C C' X key (.inl (.result j n)) t) 0 := by
  simp only [engineM]
  split
  · exact (Priced.sample _).map _
  · exact .pure _

/-- Passes name at most l replies. -/
def Brief (l : ℕ) : Move' F → Prop | .engine (.pass _ _ r ..) => r.length ≤ l | _ => True
theorem priced_mid {l : ℕ} (x : Move' F) (hx : Brief l x) (s : Mid F) : Priced key c (mid C C' N X ν key x s) (weight l x) := by
  cases x with
  | key | share | matrix => exact .pure _
  | draw j => rw [mid_draw, eng_draw]; exact .map (.ite _ ((Priced.sample _).map _) (.pure _)) _
  | start j x =>
    rw [mid_start]; split
    · refine (Priced.bind (w := 0) (w' := 1) (.ite (x.1 = .first) (.sample _) (.pure _)) fun a => .map ?_ _ :)
      rw [eng_start]; split
      · exact (Priced.pure _).mono zero_le
      · exact .ite _ ((Priced.call _).map _) ((Priced.pure _).mono zero_le)
    · exact (Priced.pure _).mono zero_le
  | collect j n =>
    rw [mid_collect]; cases s.1.runs j n with
    | none => exact (Priced.pure _).mono zero_le
    | some o =>
      simp only [Option.elim]
      refine (Priced.bind (w := 0) (w' := 1) (priced_result ..) fun a => .map ?_ _ :)
      split
      · exact (Priced.send ..).mono zero_le
      · exact (Priced.call _).bind (w' := 0) fun _ => .send ..
      · exact (Priced.pure _).mono zero_le
      · exact (Priced.pure _).mono zero_le
  | take j sum y =>
    rw [mid_take]; split
    · exact (Priced.tags ..).bind (w' := 0) fun _ => .map (.ite _ (.pure _) (.passes ..)) _
    · exact .pure _
  | weights g => rw [mid_weights]; exact (Priced.call _).map _
  | move x =>
    by_cases h : ∃ κ l i, x = .late (.plus κ l i)
    · obtain ⟨κ, l, i, rfl⟩ := h; rw [mid_plus]; exact (Priced.sample _).map _
    · rw [mid_move _ _ _ _ _ _ _ _ fun κ l i e => h ⟨κ, l, i, e⟩]; exact (Priced.move ..).map _
  | engine z =>
    rw [mid_engine]; refine .map ?_ _
    cases z with
    | hash z => rw [eng_hash]; exact ((Priced.call _).map _).mono (Nat.le_add_left ..)
    | pass i n e a y => exact (priced_pass ..).mono (hx.trans (Nat.le_succ _))
    | _ => exact .pure _

end LargeTables.Run.Over.Bad
