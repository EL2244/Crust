import Sylvanite.Witness.Quantum.Omu
import Sylvanite.Solution.Traces
/-!
The second bound of `qomu`: its assumption term is zero for forgers that miss the winning length under key 0 and without
honest sessions, the bound is then small on the code, and it is false when the game counts wrongly. The first bound with
traces: at one key its assumption term is zero for forgers that miss the winning length.
-/
open ENNReal Function
namespace Sylvanite.Witness.QOmu
open Final Final.Model Final.Scheme Bridge Suites Witness.Live Counts Quantum Cost Claim QZero
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
set_option exponentiation.threshold 500

section lone
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak : Type} {n : ℕ}

/-- No honest session. -/
def NoSession : (M.E ⊕ Q) ⊕ Srv → (Bytes → ℕ) → Prop
  | .inr q, _ => q.wSession = 0
  | _, _ => True

/-- `Misses`, under key 0 and without honest sessions. -/
def Lone (n : ℕ) (A : M.Adv Srv (Srv.Ans Leak) Forgery) : Prop :=
  Tr NoSession (countStep fun _ => True) (fun f g => f.1 = 0 ∧ f.2.2.length ≠ g f.2.1 * n + 1) A 0

theorem lone_of {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Misses (fun _ => True) n A) (h₀ : Always (·.1 = 0) A)
    (hs : Calls A Srv.wSession 0) : Lone n A := by
  unfold Misses at h; unfold Lone Calls at *
  generalize (0 : Bytes → ℕ) = g at h ⊢
  induction A generalizing g with
  | pure a => exact ⟨h₀, h⟩
  | sample p k ih => exact fun b m => ih b (h₀ b m) (hs.of_sample b) _ (h b m)
  | query q k ih =>
    obtain ⟨a, b⟩ := hs.of_query
    refine ⟨?_, fun r g' e => ih r (h₀ r) ((b r).mono (by omega)) _ (h.2 r g' e)⟩
    rcases q with q | q; exacts [trivial, Nat.le_zero.1 a]

theorem still {α} (c : M.Prog α) (g) : Tr NoSession (countStep (Leak := Leak) fun _ => True) (fun _ g' => g' = g) (alone c) g := by
  unfold alone; exact Tr.still (fun _ => by exact And.intro trivial fun _ _ e => e) _

theorem Lone.seeing {Leak'} (f : Leak → Leak') {A : M.Adv Srv (Srv.Ans Leak') Forgery} (h : Lone n A) :
    Lone n (seeing (Srv.relabel f) A) := by
  refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro (q | q) g _ p rfl
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · cases q <;> exact And.intro p fun _ _ e => Exists.intro _ ⟨e, rfl⟩

theorem Lone.upA {Q'} {R' : Q' → Type} (ι : ∀ q, Comp Q R (R' q)) (j : ∀ q, Comp Q' R' (R q))
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Lone n A) : Lone n (upA ι j A) := by
  refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro ((q | q) | q) g g₁ p e <;> subst g₁
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · exact (still _ g).mono fun _ _ e => ⟨_, rfl, e⟩
  · cases q <;> exact And.intro p fun _ _ e => Exists.intro _ ⟨e, rfl⟩

theorem Lone.focusS (u i) {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Lone n A) : Lone n (focusS u i A) := by
  have keys : ∀ u, Tr NoSession (countStep (M := M) (Leak := Leak) fun _ => True) (fun _ g => g = 0) (keysBy srv u) 0 := fun u => by
    induction u with
    | zero => rfl
    | succ u ih => exact ih.bind fun _ _ e => e ▸ And.intro rfl fun _ _ e => e
  have cor : ∀ l : List ℕ, Tr NoSession (countStep (M := M) (Leak := Leak) fun _ => True) (fun _ g => g = 0)
      (l.mapM fun j => srv (.corrupt j)) 0 := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons]
      refine And.intro rfl fun _ g (e : g = 0) => ?_
      subst e
      exact ih.bind fun _ _ e => by exact e
  refine (keys u).bind ?_
  rintro made _ rfl
  refine (cor _).bind ?_
  rintro secs _ rfl
  refine (Tr.sim (I := fun _ g g' => g' = g) ?_ h rfl).map fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro (q | q) s g g₁ p e <;> subst g₁
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  cases q with
  | key => exact ⟨g, rfl, rfl⟩
  | corrupt => exact ⟨g, rfl, rfl⟩
  | session => cases p
  | start => cases p
  | finish => exact And.intro rfl fun _ _ e => Exists.intro _ ⟨e, rfl⟩
  | _ =>
    simp only [focusSrv, Focus.on]; split
    · exact And.intro rfl fun _ _ e => Exists.intro _ ⟨e, rfl⟩
    · exact ⟨g, by simp [countStep], rfl⟩

/-- A forger that meets `Lone` loses on every path, whatever the servers answer. -/
theorem Lone.omu (S : Scheme Q R Leak) {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Lone S.nOut A) :
    Always (· = false) (S.omu A) := by
  have : ∀ {α} {P : α → (Bytes → ℕ) → Prop} (A : M.Adv Srv (Srv.Ans Leak) α) (b : Book),
      Tr NoSession (countStep fun _ => True) P A (b.cnt 0) → (∀ r ∈ b.seen, 0 < b.cnt r.1 r.2.1) →
      Always (fun o => P o.1 (o.2.cnt 0)) (wrap S.noted A b) := fun A b h hb => by
    induction A generalizing b with
    | pure a => exact h
    | sample p k ih => exact fun x m => ih x b (h x m) hb
    | query q k ih =>
      rcases q with q | q
      · exact fun r => ih r b (h.2 r _ rfl) hb
      have p := h.1
      intro r
      suffices e : countStep (M := M) (fun _ => True) (.inr q) r (b.cnt 0) ((S.note b q r).cnt 0) ∧
          ∀ x ∈ (S.note b q r).seen, 0 < (S.note b q r).cnt x.1 x.2.1 from ih r (S.note b q r) (h.2 r _ e.1) e.2
      cases q with
      | session => cases p
      | start => cases p
      | corrupt => simp only [note]; split_ifs <;> exact ⟨rfl, hb⟩
      | eval i t req =>
        simp only [countStep, note, Book.answer]
        by_cases a : r.2.isSome; swap
        · simpa [a] using hb
        by_cases e : (i, t, S.reqId req) ∈ b.seen
        · refine ⟨?_, by simpa [a, e] using hb⟩
          by_cases z : i = 0
          · subst z; simpa [a, e] using hb _ e
          · simp [a, e, z]
        simp only [a, e, if_true, if_false, true_and]
        refine ⟨?_, ?_⟩
        · by_cases z : i = 0
          · simp [z, Pi.le_def]
          · simp [z, Ne.symm z]
        · rintro x (_ | ⟨_, m⟩)
          · simp
          · exact (hb x m).trans_le (Nat.le_add_right ..)
      | _ => exact ⟨rfl, hb⟩
  refine (this A {} h nofun).bind fun ⟨f, b⟩ ⟨z, e⟩ => ?_
  dsimp only at z e ⊢
  rw [if_neg fun m => e (z ▸ m.2.1)]; rfl
end lone

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (s : SuiteId) (M : Reg Bytes) (pk : s.row.cl.Picks)
  (κ₁ : (Seeding.carve (s.q.thin pk).β (s.q.thin pk).E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) (π : s.row.Z.pk.Proof)

theorem seek_false {P C N} (T : Setting (P := P) C N) (d E ρ J) {u} {A : Fin (u + 1) → QPrf.RestS T M Bool}
    (h : ∀ i ks, Always (· = false) (A i ks)) (k) : Always (· = false) (QPrf.seekG T d E ρ J A (· = true) k) := by
  refine (any _).bind fun _ _ => (any _).bind fun i _ => (any _).bind fun ks _ => ?_
  dsimp only; split; swap; · exact rfl
  refine (always_simE (P := (· = false)) ((any _).bind fun _ _ => (h ..).subst _) _ _).map fun o e => ?_
  rcases o with _ | ⟨b, _⟩; · rfl
  obtain rfl : b = false := e _ rfl
  simp

/-- **The assumption term of the second bound is zero** for a forger that meets `Lone`, at any number of keys. -/
theorem zero_all {Leak} (f : ℕ → Leak) (u T) {A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery} (h : Lone s.P.nMain A) :
    (s.q.thin pk).assumed κ₁ κ₂ T ((s.q.thin pk).seekOmu s.q.T π f u A) = 0 :=
  assumed_zero _ _ _ _ (seek_false M _ _ _ _ _ fun _ _ =>
    (always_sim (Lone.omu s.q.T.sch (((h.seeing f).upA _ _).focusS _ _)) _ _).map fun _ e => e)

set_option exponentiation.threshold 700 in
/-- The second bound at one key, no session, no test and `2 ^ 72` queries, with the assumption term at zero. -/
theorem all_le {k : Numbers} (hK : k.K ≤ 16) {n : Count} (h1 : n.key = 1) (h0 : n.session = 0) (hc : n.check = 0)
    (hf : n.few ≤ 2 ^ 72) (hs : n.heard ≤ 2 ^ 72) :
    k.qfind 0 ((n.check + 1) / 2 ^ num(digestBits)) n.key n.few n.heard (2 ^ 72) +
      n.key * (k.qseen n (2 ^ 72) + derived n.key (2 ^ 72)) + derived n.key (2 ^ 72) ≤ 1 / 2 ^ 40 := by
  have hf' : (n.few : ℝ≥0∞) ≤ 2 ^ 72 := by exact_mod_cast hf
  have hs' : (n.heard : ℝ≥0∞) ≤ 2 ^ 72 := by exact_mod_cast hs
  have hr : ((n.few + 2 ^ 43 * 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 73 := by exact_mod_cast (by omega : n.few + 2 ^ 43 * 1 ≤ 2 ^ 73)
  have p : rt ((((0 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 448) ≤ 1 / 2 ^ 224 := rt_le_of_le_sq (by rw [Nat.cast_zero, zero_add]; (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num))
  have g : guessed ((((0 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 448) n.few ≤ (1 / 2 ^ 27) ^ 2 := by
    unfold guessed; gcongr ?_ ^ 2
    exact le_trans (b := 1 / 2 ^ 224 + 3 * 2 ^ 72 / 2 ^ 101 + (2 ^ 72) ^ 3 / 2 ^ 315) (by gcongr) (by (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num))
  have r₁ := rt_le_of_le_sq g
  have r₂ : rt (k.K * (0 + (guessed ((((0 : ℕ) : ℝ≥0∞) + 1) / 2 ^ 448) n.few + 1 / 2 ^ 202))) ≤ 1 / 2 ^ 24 :=
    rt_le_of_le_sq (le_trans (b := 16 * (0 + ((1 / 2 ^ 27) ^ 2 + 1 / 2 ^ 202))) (by gcongr) (by rw [zero_add]; (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num)))
  have r₃ : rt ((2 ^ 72 : ℕ) : ℝ≥0∞) ≤ 2 ^ 36 := rt_le_of_le_sq (by norm_num)
  simp only [Numbers.qfind, Numbers.qseen, Numbers.qmade, derived, rekeying, extracting, h1, h0, hc, Nat.cast_one, one_mul,
    mul_one] at *
  simp only [Nat.cast_zero, zero_mul, ENNReal.zero_div, zero_add] at *
  set T : ℝ≥0∞ := ((2 ^ 72 : ℕ) : ℝ≥0∞) with hT
  refine le_trans (b := (1 / 2 ^ 24 + (1 / 2 ^ 103 + 2 ^ 73 / 2 ^ 212 + (2 ^ 73) ^ 2 / 2 ^ 318) + 1 / 2 ^ 27 +
    (8 * 2 ^ 72 / 2 ^ 101 + T * 2 ^ 36 / 2 ^ 217)) ^ 2 + (T ^ 3 / 2 ^ 432 + 8 * T / 2 ^ 224 + 8 * T / 2 ^ 224) + 8 * T / 2 ^ 224)
    (by gcongr) ?_
  rw [hT, Nat.cast_pow, Nat.cast_ofNat]; (rw [← toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num)

/-- **On the code**: the second bound applies at `T = 2 ^ 72`, and its right side is at most `2 ^ -40`, for such a forger with one
key, `2 ^ 22` requests and `2 ^ 71` queries. The first clause reads the right side off `UnforgeableAll`, for any games. -/
theorem all_small (twice hO) {A x e} (h : Lone s.P.nMain A) (a : AtServers A (few x e 0 0)) (hx : x ≤ 2 ^ 71) (he : e ≤ 2 ^ 22) :
    let n := few x e 0 0; let k := s.row.plain; let U := s.q.thin pk; let red := U.seekOmu s.q.T π Impl.Code.noAttempt
    let b := k.qfind (U.assumed κ₁ κ₂ n.hash (red 0 A)) ((n.check + 1) / 2 ^ num(digestBits))
      n.key n.few n.heard (2 ^ 72) + n.key * (k.qseen n (2 ^ 72) + derived n.key (2 ^ 72)) + derived n.key (2 ^ 72)
    (∀ Γ S, U.UnforgeableAll κ₁ κ₂ Γ S k red → Γ.servers (S.omu A) ≤ b) ∧
      (s.row.qgame twice hO M).servers (s.row.qspec.omu A) ≤ b ∧ b ≤ 1 / 2 ^ 40 := by
  have c := fun Γ S (w : (s.q.thin pk).UnforgeableAll κ₁ κ₂ Γ S s.row.plain ((s.q.thin pk).seekOmu s.q.T π Impl.Code.noAttempt)) =>
    (w A _ 0 (2 ^ 72) a rfl (by simp only [Count.work]; omega)).1
  refine ⟨c, c _ _ (qomu s twice hO M pk π κ₁ κ₂).2, ?_⟩
  rw [zero_all s M pk κ₁ κ₂ π _ 0 _ h]
  exact all_le (Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide +kernel)) rfl rfl rfl
    (by simp only [Count.few]; omega) (Nat.sqrt_lt'.2 (lt_of_lt_of_le (Nat.mul_lt_mul'' (c := 2 ^ 72) (d := 2 ^ 72)
      (by simp only [Count.loud]; omega) (by simp only [Count.proved, Count.few]; omega)) (by norm_num)))

/-- The adversary of Premises.lean (key, superposition query, request, measurement) meets the premises of `all_small` if it
names no pair. -/
theorem lone_premises (ψ I) (t : Fin I.n → Bytes) : let A := QPremises.A ψ I fun i => ((0, t i, []) : Forgery)
    Lone s.P.nMain A ∧ AtServers A (few 1 1 0 0) :=
  ⟨⟨rfl, fun _ _ _ => ⟨trivial, fun _ _ _ => ⟨rfl, fun _ _ _ => ⟨trivial, fun _ _ _ => by simp [Tr]⟩⟩⟩⟩, QPremises.within ..⟩

/-- A request is credited with one output less than it gives: the second bound is false too. -/
theorem not_lessOne_all (good) : let S := Omu.lessOne (spec s.setting); let U := s.q.thin pk
    ¬ U.UnforgeableAll κ₁ κ₂ (S.play good (Qrom M)) S s.row.plain (U.seekOmu s.q.T π id) := by
  intro S U b
  have c := s.ready.client
  let A₀ := Omu.client S Rom [] [] [manyInputs s.P.nMain] s.P.nMain
  have w : 1 / 2 ≤ S.omuAdv A₀ := (Counts.half_le (by omega)).trans
    (s.lessOne_won (t := []) (allowed_many [] (by simp)) (manyInputs_nodup (by cases s <;> decide)))
  have a := within_ofRomAdv M ((does_client S [] [] [manyInputs s.P.nMain] s.P.nMain).atServers
    (Omu.client_hashes (S := S) c.validate c.blind c.finalize ..) (h' := 2 ^ 71) (by simp))
  have z : Always (·.1 = 0) A₀ := (any _).bind fun ⟨_, o⟩ _ => by
    rcases o with _ | ⟨_, _⟩; · exact rfl
    refine (any _).bind fun ⟨_, o⟩ _ => ?_
    cases o; exacts [rfl, (any _).bind fun _ _ => rfl]
  have l := (b _ _ 0 (2 ^ 72) a rfl (by simp [Count.work])).1
  rw [zero_all s M pk κ₁ κ₂ π id 0 _ (lone_of (misses_ofRomAdv M (misses_client le_rfl _)) (z.subst _)
    (a.session.mono (by simp)))] at l
  have l := l.trans (all_le (Nat.cast_le (α := ℝ≥0∞) (n := 16).2 (by cases s <;> decide +kernel)) rfl rfl rfl
    (by simp [Count.few]) (Nat.sqrt_lt'.2 (by simp [Count.loud, Count.proved, Count.few])))
  exact absurd ((w.trans_eq (omuAdv_ofRomAdv M S A₀).symm).trans l)
    (by rw [not_le, ← toReal_lt_toReal (by finiteness) (by finiteness)]; simp; norm_num)

/-! ### With traces -/

theorem misses_told {Q R} {M : Model Q R} {Leak Leak' ok n} (E : View → Comp Q R (Leak → Leak'))
    {A : M.Adv Srv (Srv.Ans Leak') Forgery} (h : Misses ok n A) : Misses ok n (Tell.srv.told E A) := by
  refine (Tr.sim (I := fun _ g g' => g' = g) ?_ h rfl).map fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro (q | q) s g g₁ - e <;> subst g₁
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  refine And.intro trivial fun r g' e => ?_
  refine Tr.bind (c := alone (Model.hon ((Tell.srv.views q r s).mapM E))) (P := fun _ g₂ => g₂ = g') ?_ ?_
  · unfold alone; exact Tr.still (fun _ => by exact And.intro trivial fun _ _ e => e) _
  · rintro _ _ rfl
    exact ⟨_, by cases q <;> exact e, rfl⟩

/-- **The assumption term of the first bound of `traced` in the QROM is zero** at one key, for a forger that misses the winning
length. -/
theorem zero_traced (T) {L} (E : View → Comp Bytes (RB Bytes Block) (Leak.Shown → L))
    {A : (Qrom M).Adv Srv (Srv.Ans L) Forgery} (h : Misses (Parses s.D) s.P.nMain A) :
    hardSum s.row.P ((s.q.thin pk).play κ₁ κ₂ T (s.row.D.forgerL 1 (Tell.srv.told E A))) = 0 := by
  refine play_zero _ _ _ _ fun key => ?_
  refine (always_serveS _ _ _ _ (P := fun f g => ¬ s.row.Z.OneMore g f) _ ?_).bind fun o e => ?_
  · refine (still_alone (M := (Qrom M).via s.D.β.lower) _ _).bind ?_
    rintro ck _ rfl
    refine (tr_cached s.D s.codec_ok.tag (P' := fun f g => f.2.length ≠ g f.1 * s.P.nMain + 1) ?_ _ _).map
      fun o _ ⟨_, a, b⟩ => not_oneMore s.D a b _ fun y => (partialInv encD y).getD (default : Digest)
    unfold Leak.redKey Leak.told
    split; swap; · exact Nat.zero_ne_add_one _
    refine (still_alone _ _).bind ?_
    rintro g _ rfl
    refine (still_alone _ _).bind ?_
    rintro ld _ rfl
    refine (Tr.sim (I := fun _ g g' => g' = g) (pre := fun _ _ => True)
      (step := stepR fun q : One => countStep (M := (Qrom M).via s.D.β.lower) (Parses s.D) (.inr q.srv))
      (P := fun (f : Bytes × List (Bytes × Bytes)) g => f.2.length ≠ g f.1 * s.P.nMain + 1) ?_ ?_ rfl).map
      fun _ _ ⟨_, a, e⟩ => e ▸ a
    · rintro (q | q) u g g₁ - e <;> subst g₁
      · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
      cases q with
      | check =>
        refine And.intro trivial fun _ g' (e : g' = g) => ?_
        subst e
        exact (still_alone _ _).map fun _ _ e => ⟨_, rfl, e⟩
      | _ => exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩
    · refine fun i _ => ?_
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (tr_others _ (misses_upA _ _ (misses_told E h)) _).map fun _ _ a => a
  · rcases o with _ | ⟨fg, s⟩
    · exact rfl
    · dsimp only; rw [if_neg (e _ rfl)]; exact rfl

end Sylvanite.Witness.QOmu
