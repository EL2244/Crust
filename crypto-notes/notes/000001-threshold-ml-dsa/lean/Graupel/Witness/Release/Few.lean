import Graupel.Witness.Release.Inside
open Graupel.Live.Sums Graupel.Proof
/-! # Graupel: with at most four signers the sums on v and on z decode under each PRF -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live
open Graupel.Release (Entry entries padInputs Released)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {s : Scene E} {g : (z : Oracle) → z.Ans}

theorem flood_four {S : Finset Party} (small : #S ≤ 4) (m : ℕ) (x : Party → ZQ) (u : Party → NoiseBytes) :
    |∑ j ∈ S, added E .flood m (x j) (u j)| ≤ ((2 ^ 7 : ℤ) : ℝ) - 1 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 29 fun j _ => Builds.Value.added_le ..).trans ?_)
  have : (#S : ℝ) ≤ 4 := by exact_mod_cast small
  rw [nsmul_eq_mul]; push_cast; linarith
theorem value_four (h : s.Formed F T N) (k : s.Sound T N C) (small : #s.S ≤ 4) :
    Fin.ofNat P4 (((∑ j ∈ s.S, s.valueShare F j).val + 2 ^ 7) / 2 ^ 8) = s.value := by
  obtain ⟨e, tiny, aim⟩ := (phases_fit h k).1
  obtain ⟨D, near, sum⟩ := smudge_sum s.S .flood (2 ^ 8 * P4) _
    (fun j => s.coins F j .valueNoise s.view (F.hash (.ciphertext s.ctv)) 0) (R := (2 ^ 8 : ℕ) * (s.value.val : ℤ)) (B := 2 ^ 7) aim
    (Sums.whole _ _ _ (by decide)) tiny (flood_four small ..)
  have all : ∑ j ∈ s.S, s.valueShare F j = _ := (sum_add_distrib.trans (by rw [pads_cancel h, add_zero])).trans sum
  exact Fin.ext (mod_of (rounds (h := 2 ^ 7) rfl all (by clear * - near; push_cast; linarith [abs_lt.1 near])
    (by clear * - near; push_cast; linarith [abs_lt.1 near])) s.value.2)
theorem response_four (h : s.Formed F T N) (k : s.Sound T N C) (small : #s.S ≤ 4) :
    (fun i => (((((∑ j ∈ s.S, s.responseShare F j) i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) =
      ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) := by
  funext i
  obtain ⟨e, tiny, aim⟩ := (phases_fit h k).2.2 i
  obtain ⟨D, near, sum⟩ := smudge_sum s.S .flood (2 ^ 8 * q) _
    (fun j => s.coins F j .responseNoise s.view' (F.hash (.ciphertext s.ctz)) i) (R := (2 ^ 8 : ℕ) * scale s.c s.κ.s.1 i)
    (B := 2 ^ 7) aim (Sums.whole _ _ _ (by decide)) tiny (flood_four small ..)
  have pads := congrFun (pads_cancel h .response ⟨s.view', s.a, F.hash (.ciphertext s.ctz)⟩) i
  have all : (∑ j ∈ s.S, s.responseShare F j) i =
      ((2 ^ 8 : ℕ) * (∑ j ∈ s.S, (((s.kept j).y i).val : ℤ) + scale s.c s.κ.s.1 i) + D : ℤ) := by
    rw [Finset.sum_apply] at pads ⊢
    simp only [Scene.responseShare, sum_add_distrib]
    rw [pads, sum]
    push_cast
    rw [← mul_sum, Pi.zero_apply]; ring
  have := (ZMod.intCast_eq_intCast_iff _ _ q).2 (rounds (h := 2 ^ 7) rfl all (by push_cast; linarith [abs_lt.1 near])
    (by push_cast; linarith [abs_lt.1 near]))
  rw [Int.cast_natCast] at this
  rw [this, ← modq_scale]
  simp [modq]
theorem room_of {t : Task} (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) : T ≤ N :=
  many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {w : Conf F T N}
/-- On exact keys the two ciphertexts of each build hold the value and the bit of the test in the clear. -/
theorem reads_clear {F' : Primitives E} (held : Kept' (dealtBy F' T N κ a₀ K) w) {S : Finset Party} (few : #C < T) (many : T ≤ #S) (room : T ≤ N)
    (most : N ≤ 128) (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) {α a} {k : Kept E × Pick}
    (block : k.1.block = E.eval κ.table α) (passes : E.passes k.1.block) (good : GoodChallenge k.2.2) (j) :
    let r := rejectionTest (generate (seedOf κ.sk) α) (Attempt.position a) k.2.2 κ.s κ.Γ
    let p := ((dealtBy F' T N κ a₀ K).state E T N j).secrets
    Release.plaintext w.state S P4 (E.valueAt p.id p.table k.1.block (Attempt.position a) k.2.2) = r.1 ∧
      ∀ v, Release.Opens w.state S p a k v ↔ v = r.1 ∧ r.2 (rangeOf v) := by
  have sum := Release.phase_sum (state := w.state) (c := a₀) (ok := κ.ok) (by omega) many fun i _ => (held i).secrets ▸ ⟨rfl, rfl⟩
  obtain ⟨one, two⟩ := exact.const α (Attempt.position a) k.2.2 j (block ▸ passes : E.passes (E.eval κ.table α)) good
  have unit := (Two.Actual.fits _ _ _ E.host T N C room most few).unit
  unfold Release.Opens Release.plaintext
  simp only [sum, block]
  refine ⟨?_, fun v => Release.reads_both (S := setup E T N C) (κ := κ.below) unit one (two _)⟩
  have Q0 : 0 ≤ 1 / realQ := by norm_num [realQ]
  have s1 := Flood.two_small (k := 101.49) 100 (by norm_num); have s2 := Flood.two_small (k := 122.55) 100 (by norm_num)
  exact Release.const_nearest (S := setup E T N C) (κ := κ.below) unit (Fin.is_lt _) one Two.Up.Sums.room (by positivity)
    ⟨by linarith, s2⟩ (by decide)
/-- A valid signature wins if no request on its message that was sent is released at all its honest signers. -/
theorem sure_left {n cmd pub msg l σ} (h : Shape pub C n cmd w.log) (few : #C < T)
    (valid : Sure g (accepts (fun x => call (Oracle.H x)) 55 pub.pk msg σ) id) (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux))
    (left : ∀ r y z, r.msg = msg → (∃ i run, cmd i run (.sign r)) → ¬ ∀ c ∈ r.signers, c ∉ C → Released F T N l w.log y z c r) :
    Sure g (Release.goal F T N l ⟨⟨pub.pk, committee T N⟩, msg, σ⟩ w) id := by
  refine sure_map.2 (sure_map.2 (valid.mono fun _ v => ⟨⟨v, .inl (h.pub ▸ rfl), fun k l => ?_⟩, fun y z k l => ?_⟩))
  · rw [reach_eq h few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  rw [line_eq h no l]
  rintro ⟨r, ⟨-, named⟩, enough, all, -⟩
  by_cases some : ∃ i run, w.log.Started i run (.sign r)
  · obtain ⟨i, run, s⟩ := some
    exact left r y z named ⟨i, run, h.started _ _ _ s⟩ fun c m u => all c m ((honest_iff h ..).2 u)
  · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
    rcases (mem_filter.1 m).2 with ⟨-, run, s, -⟩ | bad
    exacts [(some ⟨c, run, s⟩).elim, not_not.1 ((honest_iff h ..).not.1 bad)]
/-- The keys that are not exact have chance ε + 2 ^ (-193) at most, in any program that begins with the dealer's keys. -/
theorem bad_le {β : Type} {ε : ℝ} (room : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
    (p : Keys → Prog Oracle Oracle.Ans β) (key : β → Keys) (h : ∀ g κ, Sure g (p κ) (key · = κ)) :
    (Env.random Oracle.dist).Pr ((keyGen >>= p) >>= fun y => pure (¬ Two.Up.Setup.Exact (setup E T N C) (key y).below)) ≤
      ε + 2 ^ (-193 : ℝ) := by
  let bad (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  refine le_trans (Reuse.random_mono (p' := keyGen >>= fun κ => pure (bad κ)) fun g => ?_) ?_
  · rw [LawfulMonad.bind_assoc]
    refine Reuse.fixed_mono (sure_all _ fun κ => ?_)
    by_cases e : bad κ
    · rw [fixed_one (p := pure (bad κ)) e]; exact PMF.coe_le_one ..
    · exact (fixed_zero ((h g κ).bind (f := fun y => pure (bad (key y))) (P' := Not) fun y u => (u ▸ e : ¬ bad (key y)))).trans_le zero_le
  rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _)) (inexact_le room most few pos right)
variable {t : Task} {I : Finset Attempt} {msg : Bytes} {r : Record} {view : Digest} {kept : Party → ByAttempt (Kept E)}
theorem play_dealt {α : Type} (A : Table → Player F T N α) : Release.play F T N C (fun i => A i.1) = keyGen >>= fun κ =>
    sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
      (A κ.table).serve (Release.answer F T N) ((dealtBy F T N κ a K).start F C, []) := by
  simp only [Release.play, show (scheme F T N).setup = (fun d => (d.1, d.2, ())) <$> deal F T N from rfl, deal,
    LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  exact (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
    (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => pure_bind ..)))
theorem serve_noted {α β : Type} (p : Player F T N α) (f : α → Player F T N β) (w) : (p >>= f).serve (Release.answer F T N) w =
    p.serve (Release.answer F T N) w >>= fun r => (f r.1).serve (Release.answer F T N) r.2 := Law.serve_bind ..
theorem forge_first (k : PK → Record → Player F T N (Forgery types)) :
    Release.forge F T N C (fun i => firstRounds F T N i.1.pk t I msg >>= k i.1.pk) = (Env.random Oracle.dist).Pr
      (openingNoted F T N C t I msg >>= fun y => (k y.1.table.pk y.2.1).serve (Release.answer F T N) y.2.2 >>= fun r =>
        Release.goal F T N r.2.2 r.1 r.2.1) := by
  rw [Release.forge, play_dealt fun tb => firstRounds F T N tb.pk t I msg >>= k tb.pk]
  simp only [openingNoted, serve_noted, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
theorem opening_noted (f : Keys × Record × Conf F T N → Prog Oracle Oracle.Ans Prop) :
    Live.opening F T N C t I msg >>= f = openingNoted F T N C t I msg >>= fun y => f (y.1, y.2.1, y.2.2.1) := by
  simp only [Live.opening, openingNoted, ← drop (l := []), LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
theorem noted_bad {ε : ℝ} (room : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) :
    (Env.random Oracle.dist).Pr (openingNoted F T N C t I msg >>= fun y =>
      pure (¬ Two.Up.Setup.Exact (setup E T N C) y.1.below)) ≤ ε + 2 ^ (-193 : ℝ) := by
  unfold openingNoted
  with_reducible refine bad_le room most few pos right _ (fun y : Keys × Record × Conf F T N × List Entry => y.1) fun _ _ => ?_
  exact sure_skip fun _ => sure_skip fun _ => sure_map.2 (sure_all _ fun _ => rfl)
theorem opening_bad {ε : ℝ} (room : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) :
    (Env.random Oracle.dist).Pr (Live.opening F T N C t I msg >>= fun y => pure (¬ Two.Up.Setup.Exact (setup E T N C) y.1.below)) ≤
      ε + 2 ^ (-193 : ℝ) := by
  rw [opening_noted]; exact noted_bad room most few pos right
/-- Each last round after the first rounds leaves a log of the known shape. -/
theorem plays_lied (lie) (D : Dealt) (passes : ∀ b, E.passes b) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    Plays g (firstRounds F T N D.table.pk t I msg) (D.start F C) fun y =>
      Plays g (round F T N 1 (.inr (.values fun a => (y.1.values a).map lie)) t.signers.toList) y.2 fun z =>
        ∃ rid view o vs, Shape D.table C 1024 (Asked T N D.table.pk t rid I msg t.signers) z.2.log ∧ ((∃ a, (y.1.picks a).isSome) →
          ∀ j ∈ t.signers, Finished F T N z.2.log (view, o, vs) j (request T N D.table.pk t rid I msg) ∧
            z.2.log.Started j 1 (.sign (request T N D.table.pk t rid I msg))) := by
  have logs := (plays_stopped (F := F) (g := g) (lie := lie) (msg := msg) D (fun _ => passes _) few many good any has _
    (Subset.refl _)).and (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)
  rw [stopped_lie] at logs
  refine Sure.mono (sure_serve_bind.1 logs) fun y logs => Sure.mono (sure_serve_bind.1 logs) ?_
  rintro z ⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩
  refine ⟨rid, view, o, vs, sh, fun ⟨b, pick⟩ i n => ?_⟩
  obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
  obtain rfl : run = 1 := placed _ s
  exact ⟨⟨⟨b, picks b (by simpa using pick)⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, _, _, s⟩
/-- After the first rounds the record is empty. -/
theorem noted_first (D : Dealt) {P} (h : Plays g (firstRounds F T N D.table.pk t I msg) (D.start F C) P) (passes : ∀ b, E.passes b)
    (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a) :
    Noted g (firstRounds F T N D.table.pk t I msg) (D.start F C) [] fun y => y.2.2 = [] ∧ Kept' D y.2.1 ∧
      (∃ view kept, Live.Told F T N g (C := C) D t I msg y.1 y.2.1 view kept) ∧ P (y.1, y.2.1) := by
  refine Sure.mono (Plays.noted (c := Causes Inside.NoValues) (K := fun _ => False) (fun _ x _ u _ e m => ?_) (Inside.none_first _)
    (Sure.and h (plays_first (msg := msg) D few many good any has)) .start nofun) ?_
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := mem_entries m
    exact u Output.refused []
  rintro ⟨r, w, l⟩ ⟨⟨u, h⟩, held, -, none⟩
  exact ⟨List.eq_nil_iff_forall_not_mem.2 none, held, h.resolve_left fun ⟨⟨_, fails⟩, _⟩ => fails (passes _), u⟩
/-- A request that all signers finished excuses its message. -/
theorem trivial_of {did : Party → Request types → Prop} {pub n rid} (sh : Shape pub C n (Asked T N pub.pk t rid I msg t.signers) w.log)
    (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (h : ∀ j ∈ t.signers, did j (request T N pub.pk t rid I msg)) (σ) :
    ¬ (model F T N).New w.log did true 4 ⟨⟨pub.pk, committee T N⟩, msg, σ⟩ := fun u => by
  refine u _ .first ⟨request T N pub.pk t rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (h i n)⟩),
    fun i n _ => h i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
  rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
  · cases u
  · exact e ▸ m
theorem listed_map (h : Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (lie : Fin P4 → Fin P4) {j}
    (m : j ∈ t.signers) : On (fun a => ((kept j a).bind fun k => (r.picks a).map (k, ·.2.2)).isSome) fun a => (r.values a).map lie :=
  fun b => by
  dsimp only
  rw [h.values b]
  by_cases n : b ∈ I
  · obtain ⟨_, _, -, -, made, -⟩ := h.made b n
    rw [made j m]; cases r.picks b <;> simp
  · simp [h.out b n]
/-- With at most four signers the coordinator's values are the true ones. -/
theorem told_true (h : Live.Told F T N g (C := C) (dealtBy F T N κ a₀ K) t I msg r w view kept) (few : #C < T) (many : T ≤ #t.signers)
    (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (small : #t.signers ≤ 4) (most : N ≤ 128)
    (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) {a y} (pick : r.picks a = some y) :
    ∃ b id, b = E.eval κ.table (g (.streams id)) ∧ E.passes b ∧ GoodChallenge y.2.2.2 ∧ (∀ j ∈ t.signers, ∃ k ∈ kept j a, k.block = b) ∧
      r.values a = some (rejectionTest (generate (seedOf κ.sk) (g (.streams id))) a.position y.2.2.2 κ.s κ.Γ).1 := by
  obtain ⟨b, u, ok, ⟨id, eb⟩, made, -⟩ := h.made a (by_contra fun n => by rw [h.out a n] at pick; cases pick)
  obtain ⟨formed, -, found, values⟩ := h.scene (v' := 0) (α := g (.streams id)) many good pick fun j m => ⟨made j m, eb⟩
  exact ⟨b, id, eb, ok, (offsetOf_spec found).1, fun j m => ⟨_, made j m, rfl⟩, (values alike.value).trans (congrArg some
    (value_four formed ⟨few, most, exact, (eb ▸ ok : E.passes (E.eval κ.table _)), (offsetOf_spec found).1, alike⟩ small))⟩
theorem next_ne (v : Fin P4) : v + 1 ≠ v := fun e => absurd (add_eq_left.1 e) (by decide)
end Graupel.Control
