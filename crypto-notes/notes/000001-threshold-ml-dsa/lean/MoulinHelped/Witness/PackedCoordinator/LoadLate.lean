import MoulinHelped.Witness.PackedCoordinator.LoadAlg
import MoulinHelped.Witness.PackedCoordinator.LoadHub
import MoulinHelped.Witness.PackedCoordinator.LoadLine
import MoulinHelped.Witness.PackedCoordinator.LoadRun
import MoulinHelped.Witness.PackedCoordinator.LoadWalk
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}
  {P : List (SessionId G × (Party G → OutputShares))} {s₀ : State G}

theorem late_loads (htA : t.afterCommit = ta t key) (ht : Ok t) (hC : G.corrupt = ∅) (hfta : (ta t key).f = t.f)
    (hg : Goes t (γH t (rF g t key L T δ) T δ) 17)
    (htrue : TrueUpTo t (γH t (rF g t key L T δ) T δ) (oH t (rF g t key L T δ) T δ) 17)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hkh : ∀ j ∈ t.holders, j ∈ hon t)
    (hhon : hon (ta t key) = t.holders) (hinj : Set.InjOn G.point (t.holders : Set (Party G)))
    (hle : ∀ a ∈ t.holders, G.point a ≤ 128) (hcard : (ta t key).f + 1 ≤ #t.holders) (hkeep : t.holders ⊆ (ta t key).signers)
    {i : Party G} (hi : i ∈ t.holders)
    (hPn : P.lookup (ridK t (hvF g t key L T δ)) = none) (cr : ℕ → Vals)
    (hin : ∀ j ∈ t.holders, (j, key, curve (ta t key).f cr (G.point j)) ∈ s₀.stored)
    (hall : ∀ x ∈ s₀.stored, x.2.2 = curve (ta t key).f cr (G.point x.1))
    {w₀ : World G} (hw : HalfK t T δ (hvF g t key L T δ) c 17 ∅ w₀) (hP : w₀.committed = P)
    (xs : List (Move G)) (e : ℕ) (v : View G) (hv : v.broadcast = (hvF g t key L T δ 17).broadcast ∧ v.priv = (hvF g t key L T δ 17).priv)
    (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) (S : Finset (Party G)) (m : CoordRuns G) :
    ∃ p c' m' w' s', More.Goes g (More.listed xs fun _ => quietAct key)
      (coordAfterCommit (ta t key) i S (openMaskedKey (ta t key) i key word told) v (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none) m
      ((e + 1 : ℕ), (w₀, s₀)) (.inr (some p, c')) m' ((e + 1 + 1 + 2 : ℕ), (w', s')) ∧
      HalfK t T δ (hvF g t key L T δ) c 17 t.holders w' ∧
      LHalf g (ta t key) t.holders (ldOwn g t key L T δ P s₀) (ldNo g t key L T δ P) (ldD₀ g t key L T δ)
        (ldQ' g t key L T δ) (ldIdx t key s₀) 2 ∅ s' ∧ (∀ j ∈ t.holders, ∃ p, lqH g t key L T δ P s₀ 2 j = .done (some p)) ∧
      ∀ x ∈ s₀.reports, x ∈ s'.reports := by
  obtain ⟨w1, at1, m1, z1, hgo1, hQ1, hq1, hw1, -, hs1⟩ := gather_passH (s₀ := s₀) htA ht hg hδ c hci hkh hhon hw hP xs
    (fun _ => quietAct key) e rfl v hv m
  have hb : More.below (ta t key) G.n = t.holders := by rw [More.below_all, hhon]
  have hh0 := ldHalf0 g t key L T δ P s₀ hs1 hb
  have hK : t.holders ⊆ (ldD₀ g t key L T δ).task.signers := by
    rw [show (ldD₀ g t key L T δ).task = ta t key by rw [← htA]; exact Transcript.after_t _]; exact hkeep
  obtain ⟨A, hA⟩ := keep_lineH (P := P) (s₀ := s₀) ht hC hfta hg htrue hPn cr hin hall
  have hfail : ∀ n, ∀ j ∉ t.holders, lqH g t key L T δ P s₀ n j = .fail := by
    intro n j hj
    induction n with
    | zero => show (servedLog g (ldQ' g t key L T δ j)).2 = _; simp [ldQ', hj, servedLog]
    | succ n ih =>
      show (lateAt g (ta t key) t.holders (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) (n + 1) j).2 = _
      have ih' : (lateAt g (ta t key) t.holders (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) n j).2 = .fail := ih
      simp only [lateAt, ih']
  have hq0 : ∀ j ∈ t.holders, ∃ f k, lqH g t key L T δ P s₀ 0 j = .send f k ∧ w1 j = .sent (f.body (ldOwn g t key L T δ P s₀ j)) := by
    intro j hj
    obtain ⟨f, k, hfk, hwj, -⟩ := hQ1 j hj
    exact ⟨f, k, by
      show lq g (ta t key) t.holders (ldOwn g t key L T δ P s₀) (ldQ' g t key L T δ) 0 j = _
      rw [lq_zero' g t key L T δ P s₀ hj, hfk], hwj⟩
  have hnS0 : ∀ j ∉ t.holders, w1 j = .quiet ∧ ∀ f k, lqH g t key L T δ P s₀ 0 j ≠ .send f k :=
    fun j hj => ⟨hq1 j hj (by simp [hC]), by rw [hfail 0 j hj]; intro f k h; cases h⟩
  have hsp0 : lateSpread t.holders (lqH g t key L T δ P s₀ 0) := by
    obtain ⟨F, k, hFk, hFs, -⟩ := lq_zeroH (g := g) (key := key) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) hi
    exact ⟨i, hi, F, k, hFk, hFs⟩
  have hv1 := formed_lateView hC (ta t key) t.holders (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 0) w1 hq0 hnS0
    (quietAct key) (sp := true) (by rw [decide_eq_true hsp0])
  obtain ⟨F1, k1, hsim, hF1s, hF1l, hF1e, -, hk1⟩ := loading_shape (ta t key) i key word told
  have htold : ∀ j ∈ t.holders, (w1 j).body.toCoordinator = curve (ta t key).f (fun k => cut (2816, 0) (A k)) (G.point j) := by
    intro j hj
    obtain ⟨F, k, hFk, -, hFb, -⟩ := lq_zeroH (g := g) (key := key) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) hj
    obtain ⟨f, k', hf', hw'⟩ := hq0 j hj
    rw [hFk] at hf'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf'
    rw [hw']; simp only [Response.body, hFb]; rw [hA j hj]; exact map_curve (cutL (2816, 0)) _ A _
  have hpts : ∀ j ∈ (ta t key).parties, (fun j => if F1.spread ∨ F1.echo = ∅ then (w1 j).body.toCoordinator else (w1 j).body.entry j) j =
      curve (ta t key).f (fun k => cut (2816, 0) (A k)) (G.point j) := by
    intro j hj; simp only [hF1s, true_or, if_true]; exact htold j hj
  obtain ⟨f, hf⟩ := fit_of_curve hpts
  have hf0 : f 0 = cut (2816, 0) (A 0) := fit_agree hinj hle hf subset_rfl hcard hpts 0 (Nat.zero_le _)
  have hone := ldOne (g := g) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) A hA
  choose! cc kk hcc hL h1 hk' using hone
  have hc0 : ∀ j ∈ t.holders, cc j 0 = codeword (ta t key).f (cut (2816, 0) (A 0)) (G.point j) := fun j hj =>
    spread_own (x := G.point) (s := t.holders) hinj hle (hcc j hj) (K := t.holders) subset_rfl hcard (2816, 0) A (G.point j)
      (fun j' hj' => hL j hj j' hj')
  have hcalm := ldCalm g t key L T δ P s₀ (fun n hn j hj => by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · obtain ⟨F, k, hFk, -⟩ := lq_zeroH (g := g) (key := key) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) hj
      show lqH g t key L T δ P s₀ 0 j ≠ _; rw [hFk]; intro h; cases h
    · show lqH g t key L T δ P s₀ 1 j ≠ _; rw [h1 j hj]; intro h; cases h)
  have hinjI : Set.InjOn (ldIdx t key s₀) (t.holders : Set (Party G)) := hhon ▸ ldIdx_inj t key s₀
  have hc1 : ∀ j ∈ t.holders, (fun j => (at1 j).2) j = ldIdx t key s₀ j := fun j hj => (hQ1 j hj).choose_spec.choose_spec.2.2
  obtain ⟨w2, at2, m2, s2, hgo2, hh1, hQ2, hq2, hr2⟩ := gather_lateH (g := g) (ta t key) t.holders (ldOwn g t key L T δ P s₀)
    (ldNo g t key L T δ P) (ldD₀ g t key L T δ) (ldQ' g t key L T δ) (ldIdx t key s₀) hC hhon hinjI (n := 0) (by omega) hcalm hK hh0
    xs (fun _ => quietAct key) (e + 1) rfl (formReply (ta t key) true (quietAct key) (fun j => (w1 j).body) {}) ⟨hv1.1, hv1.2⟩
    (fun j => (at1 j).2) hc1 z1.1 m1
  have hq1L : ∀ j ∈ t.holders, ∃ f k, lqH g t key L T δ P s₀ 1 j = .send f k ∧ w2 j = .sent (f.body (ldOwn g t key L T δ P s₀ j)) :=
    fun j hj => ⟨_, _, h1 j hj, (hQ2 j hj).1 _ _ (h1 j hj)⟩
  have hnS1 : ∀ j ∉ t.holders, w2 j = .quiet ∧ ∀ f k, lqH g t key L T δ P s₀ 1 j ≠ .send f k :=
    fun j hj => ⟨hq2 j hj (by simp [hC]), by rw [hfail 1 j hj]; intro f k h; cases h⟩
  have hnsp1 : ¬ lateSpread t.holders (lqH g t key L T δ P s₀ 1) := by
    rintro ⟨j, hj, m', k'', hm, hs⟩
    rw [h1 j hj] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hv2 := formed_lateView hC (ta t key) t.holders (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 1) w2 hq1L hnS1
    (quietAct key) (sp := false) (by rw [decide_eq_false hnsp1])
  obtain ⟨w3, at3, m3, s3, hgo3, hh2, hQ3, -, hr3⟩ := gather_lateH (g := g) (ta t key) t.holders (ldOwn g t key L T δ P s₀)
    (ldNo g t key L T δ P) (ldD₀ g t key L T δ) (ldQ' g t key L T δ) (ldIdx t key s₀) hC hhon hinjI (n := 1) (by omega) hcalm hK hh1
    xs (fun _ => quietAct key) (e + 2) rfl (formReply (ta t key) false (quietAct key) (fun j => (w2 j).body) {}) ⟨hv2.1, hv2.2⟩
    (fun j => (at1 j).2) hc1 z1.1 m2
  have hpool := fun j (hj : j ∈ t.holders) => ldPool (g := g) (L := L) (T := T) (δ := δ) (P := P) (s₀ := s₀) hinj hle hcard A hA hj
  have hent : ∀ j ∈ t.holders, (w2 j).body.entry j = codeword (ta t key).f (cut (2816, 0) (A 0)) (G.point j) := by
    intro j hj
    rw [(hQ2 j hj).1 _ _ (h1 j hj)]
    simp only [Response.body, Witness.listSent, show j ∈ (ta t key).parties from hj, if_true, hc0 j hj]
    exact cat_symbols _ _ _
  have hlist : ∀ j ∈ (ta t key).parties, (formReply (ta t key) false (quietAct key) (fun j => (w2 j).body) {}).broadcast.list j =
      curve (ta t key).f (groups (ta t key).f (cut (2816, 0) (A 0))) (G.point j) := by
    intro j hj
    simp only [formReply, show j ∈ (ta t key).parties from hj, Bool.false_eq_true, not_false_eq_true, and_self, if_true]
    rw [hent j hj]; rfl
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hlist
  have hgot0 : ((formReply (ta t key) true (quietAct key) (fun j => (w1 j).body) {}).priv i).received false =
      lateGot (ta t key) t.holders (ldOwn g t key L T δ P s₀) (lqH g t key L T δ P s₀ 0) i := by
    rw [hv1.2 i]; simp only [lateGot, if_pos hsp0]
  obtain ⟨k2, hk2, hk2'⟩ := spreadRest_fly (ta t key) i (2816, 0) (cc i) (loadTail (ta t key) key word told)
  have hsim1 : k1 (formReply (ta t key) true (quietAct key) (fun j => (w1 j).body) {}).broadcast
      (((formReply (ta t key) true (quietAct key) (fun j => (w1 j).body) {}).priv i).received false) =
      PartySteps.send (Witness.listSent (ta t key) i (2816, 0) (cc i)) k2 := by
    rw [hk1, hgot0, show (ta t key).parties = t.holders from rfl, fitted_some (hcc i hi)]
    exact hk2
  obtain ⟨kA, hkA, hkA'⟩ : ∃ kA, k2 (formReply (ta t key) false (quietAct key) (fun j => (w2 j).body) {}).broadcast
      (formReply (ta t key) false (quietAct key) (fun j => (w2 j).body) {}).broadcast.list = .ask (.matrix key.rho) kA ∧
      ∀ y, ∃ p, kA y = .done p := by
    rw [hk2', fitted_some hc₂]
    exact ⟨_, rfl, fun y => ⟨_, rfl⟩⟩
  obtain ⟨pool, hpl⟩ := hkA' (g (Ora.a key.rho))
  have hw1' : ∀ j ∈ (ta t key).parties, ∃ b, w1 j = .sent b := fun j hj => let ⟨_, _, _, hwj⟩ := hq0 j hj; ⟨_, hwj⟩
  have hw2' : ∀ j ∈ (ta t key).parties, ∃ b, w2 j = .sent b := fun j hj => let ⟨_, _, _, hwj⟩ := hq1L j hj; ⟨_, hwj⟩
  have hpts2 : ∀ j ∈ (ta t key).parties, (fun j => if (Witness.listSent (ta t key) i (2816, 0) (cc i)).spread ∨
      (Witness.listSent (ta t key) i (2816, 0) (cc i)).echo = ∅ then (w2 j).body.toCoordinator else (w2 j).body.entry j) j =
      curve (ta t key).f (groups (ta t key).f (cut (2816, 0) (A 0))) (G.point j) := by
    intro j hj
    have hne : (ta t key).parties ≠ ∅ := Finset.ne_empty_of_mem hi
    simp only [Witness.listSent, Bool.false_eq_true, false_or, hne, if_false]
    rw [hent j hj]; rfl
  obtain ⟨f2, hf2⟩ := fit_of_curve hpts2
  refine ⟨pool, fun j => (at1 j).2, m3, z1.1, s3, ?_, hw1, hh2, hpool, fun x hx => hr3 x (hr2 x (by rw [hs1.reports]; exact hx))⟩
  rw [hsim]
  refine late_fly (ta t key) i (s := F1) (k := k1) (due := none) hgo1 hw1' (fun j _ d hd => by simp at hd) (f := f)
    (by rw [if_pos (by simp [hF1l])]; exact hf) (by rw [hF1e]; exact Finset.ne_empty_of_mem hi) ?_
  rw [hF1s]
  simp only [↓reduceIte]
  rw [hsim1]
  refine late_fly (ta t key) i (s := Witness.listSent (ta t key) i (2816, 0) (cc i)) (k := k2) (due := some (f 0)) hgo2 hw2' ?_
    (f := f2) (by rw [if_pos (Or.inl (by simp only [Witness.listSent, decide_eq_true_eq]; exact hi))]; exact hf2)
    (by simp only [Witness.listSent]; exact Finset.ne_empty_of_mem hi) ?_
  · intro j hj d hd
    simp only [Option.mem_def, Option.some.injEq] at hd; subst hd
    have hjk : j ∈ t.holders := (mem_sort _).1 hj
    have hne : (ta t key).parties ≠ ∅ := Finset.ne_empty_of_mem hi
    simp only [Witness.listSent, Bool.false_eq_true, false_or, hne, if_false]
    rw [hent j hjk, hf0]
  · simp only [Witness.listSent, Bool.false_eq_true, ↓reduceIte]
    rw [hkA]
    refine late_ask (ta t key) i key.rho ?_
    rw [hpl]
    refine late_done (ta t key) i pool hgo3 (fun j hj i' => ?_) fun j hj => absurd (hkeep (mem_sdiff.1 hj).1) (mem_sdiff.1 hj).2
    obtain ⟨p, hp⟩ := hpool j hj
    rw [(hQ3 j hj).2 _ hp]; intro h; cases h
end MoulinHelped.Packed.CoordinatorWitness.Run
