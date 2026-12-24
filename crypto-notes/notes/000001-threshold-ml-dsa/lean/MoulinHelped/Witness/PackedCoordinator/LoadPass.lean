import MoulinHelped.Witness.PackedCoordinator.LoadBase
import MoulinHelped.Witness.PackedCoordinator.LoadGather
open Moulin.Engine MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}
  {P : List (SessionId G × (Party G → OutputShares))} {s₀ : State G}

theorem pass_step (htA : t.afterCommit = ta t key) (ht : Ok t) (hg : Goes t (γH t (rF g t key L T δ) T δ) 17)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {j : Party G} (hj : j ∈ t.holders) (hjh : j ∈ hon t)
    {D' : Finset (Party G)} (hjD : j ∉ D') {w : World G} (hw : HalfK t T δ (hvF g t key L T δ) c 17 D' w)
    (hP : passedAfter w.committed (ridK t (hvF g t key L T δ)) = ldP g t key L T δ P) (s : State G) :
    ∃ f k w', ldQ g t key L T δ j = .send f k ∧
      Walk g (host (μR (G := G)) (.reply (c j) (hvF g t key L T δ 17).broadcast ((hvF g t key L T δ 17).priv j)) (w, s))
        (.sent (f.body (update (ldE g t key L T δ P j).out .key (MoulinMajority.cut (2944, 1280) ((s.share (ta t key) j).getD 0)))),
          (w', ldEnter g t key L T δ P j s)) ∧
      HalfK t T δ (hvF g t key L T δ) c 17 (insert j D') w' ∧ w'.runs.length = w.runs.length ∧
      passedAfter w'.committed (ridK t (hvF g t key L T δ)) = ldP g t key L T δ P := by
  have hh := fieldsH_ok t L T δ (g (Ora.a key.rho))
  have hf : Witness.after t j (LK (hvF g t key L T δ) 18) = .done (κF g t key L T δ) := by
    rw [afterA hv_alike, after_lock ht hh hg j, if_pos hj, ← Alike.dk hv_alike]
  have he : entryAtK t T δ (hvF g t key L T δ) w.committed 17 j (κF g t key L T δ) = ldE g t key L T δ P j := by
    rw [← entryAtK_idem, hP]; rfl
  obtain ⟨f, k, hfk, hmem⟩ := enter_batchE g (ldE g t key L T δ P j) t.holders key ⟨4, 0, 0, keptOf t⟩ (ldE_dg g t key L T δ P htA j) s
  obtain ⟨w', hst, hw', hl, hpa, -, -⟩ := step_passK g t T δ (hvF g t key L T δ) (s, false) hv_alike.honest c hci (N := 18)
    (n := 17) (by omega) (calmA hv_alike ht hh hg) hw hjh hjD (fun h => absurd h (by omega)) hf _ (by rw [he]; exact hmem)
  exact ⟨f, k, w', hfk, More.walk_of_mem g T δ hδ hst, hw', hl, by rw [hpa, passedAfter_idem, hP]⟩

variable (g t key L T δ P s₀) in
structure LdAt (k : ℕ) (s : State G) : Prop where
  len : s.runs.length = s₀.runs.length + #(More.below (ta t key) k)
  runs : ∀ j ∈ More.below (ta t key) k, s.runs[ldIdx t key s₀ j]? = some (ldRun g t key L T δ P s₀ j)
  recs : s.stored = s₀.stored
  reports : s.reports = s₀.reports
  waves : s.sessions = s₀.sessions
  tags : ∀ j ∈ More.below (ta t key) k, ∀ x ∈ batchTags (ta t key) key (ldD₀ g t key L T δ) (κF g t key L T δ).revealed
    (ldOwn g t key L T δ P s₀ j) j [], x ∈ s.tags

theorem ldAt_zero : LdAt g t key L T δ P s₀ 0 s₀ :=
  ⟨by simp [More.below_zero], fun j hj => by simp [More.below_zero] at hj, rfl, rfl, rfl,
    fun j hj => by simp [More.below_zero] at hj⟩

theorem LdAt.skip {k : ℕ} {s : State G} (h : LdAt g t key L T δ P s₀ k s) {j : Party G} (hj : j ∉ hon (ta t key))
    (hk : j.val = k) : LdAt g t key L T δ P s₀ (k + 1) s := by
  subst hk
  have e := More.below_out (ta t key) hj
  exact ⟨by rw [e]; exact h.len, by rw [e]; exact h.runs, h.recs, h.reports, h.waves, by rw [e]; exact h.tags⟩

theorem below_card_lt {u : Task G} {i j : Party G} (hi : i ∈ More.below u j) : #(More.below u i) < #(More.below u j) := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => More.not_below u i (h hi)⟩
  simp only [More.below, mem_filter] at hx hi ⊢
  exact ⟨hx.1, by omega⟩

theorem LdAt.enter {k : ℕ} {s : State G} (h : LdAt g t key L T δ P s₀ k s) {j : Party G} (hj : j ∈ hon (ta t key))
    (hk : j.val = k) : LdAt g t key L T δ P s₀ (k + 1) (ldEnter g t key L T δ P j s) := by
  subst hk
  rw [ldEnter_eq g t key L T δ P s₀ h.recs]
  have hb := More.below_in (ta t key) hj
  have hnb := More.not_below (ta t key) j
  have hidx : ldIdx t key s₀ j = s.runs.length := by rw [h.len]; rfl
  refine ⟨?_, fun i hi => ?_, h.recs, h.reports, h.waves, fun i hi x hx => ?_⟩
  · rw [hb, card_insert_of_notMem hnb, List.length_append, h.len]; rfl
  · rw [hb, mem_insert] at hi
    rcases hi with rfl | hi
    · rw [hidx, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    · have hlt : ldIdx t key s₀ i < s.runs.length := by
        rw [h.len]; unfold ldIdx; have := below_card_lt hi; omega
      rw [List.getElem?_append_left hlt]; exact h.runs i hi
  · rw [hb, mem_insert] at hi
    rcases hi with rfl | hi
    · exact (batchTags_sup _ _ _ _ _ _ s.tags).2 x hx
    · exact (batchTags_sup (ta t key) key (ldD₀ g t key L T δ) (κF g t key L T δ).revealed (ldOwn g t key L T δ P s₀ j) j
        s.tags).1 x (h.tags i hi x hx)

theorem gather_passH (htA : t.afterCommit = ta t key) (ht : Ok t) (hg : Goes t (γH t (rF g t key L T δ) T δ) 17)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hkh : ∀ j ∈ t.holders, j ∈ hon t)
    (hhon : hon (ta t key) = t.holders) {w₀ : World G} (hw : HalfK t T δ (hvF g t key L T δ) c 17 ∅ w₀) (hP : w₀.committed = P)
    (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅) (v : View G)
    (hv : v.broadcast = (hvF g t key L T δ 17).broadcast ∧ v.priv = (hvF g t key L T δ 17).priv) (m : CoordRuns G) :
    ∃ w at' m' z', More.Goes g (More.listed xs A) (gather (ta t key) v false fun j => move (.reply (c j) v.broadcast (v.priv j))) m
      ((e + 1 : ℕ), (w₀, s₀)) (A (e + 1), w, at') m' ((e + 2 : ℕ), z') ∧
      (∀ j ∈ t.holders, ∃ f k, ldQ g t key L T δ j = .send f k ∧ w j = .sent (f.body (ldOwn g t key L T δ P s₀ j)) ∧
        (at' j).2 = ldIdx t key s₀ j) ∧ (∀ j ∉ t.holders, j ∉ G.corrupt → w j = .quiet) ∧
      HalfK t T δ (hvF g t key L T δ) c 17 t.holders z'.1 ∧ z'.1.runs.length = w₀.runs.length ∧
      LdAt g t key L T δ P s₀ G.n z'.2 := by
  obtain ⟨w, a, m', z', hgo, -, hQ, hq, hI⟩ := More.Goes.gather2 (g := g) xs A e hA (ta t key) v false
    (fun j => move (.reply (c j) v.broadcast (v.priv j)))
    (fun k z => HalfK t T δ (hvF g t key L T δ) c 17 (More.below (ta t key) k) z.1 ∧
      passedAfter z.1.committed (ridK t (hvF g t key L T δ)) = ldP g t key L T δ P ∧ z.1.runs.length = w₀.runs.length ∧
      LdAt g t key L T δ P s₀ k z.2)
    (fun j w c => ∃ f k, ldQ g t key L T δ j = .send f k ∧ w = .sent (f.body (ldOwn g t key L T δ P s₀ j)) ∧ c.2 = ldIdx t key s₀ j)
    (fun j hj z ⟨hw₁, hp₁, hl₁, hs₁⟩ => by
      have hjk : j ∈ t.holders := hhon ▸ hj
      obtain ⟨f, k, w', hfk, hwalk, hw', hl, hp⟩ := pass_step (P := P) htA ht hg hδ c hci hjk (hkh j hjk)
        (More.not_below (ta t key) j) hw₁ hp₁ z.2
      have hsh : z.2.share (ta t key) j = s₀.share (ta t key) j := by unfold State.share; rw [hs₁.recs]
      refine ⟨.sent (f.body (update (ldE g t key L T δ P j).out .key (MoulinMajority.cut (2944, 1280) ((z.2.share (ta t key) j).getD 0)))),
        (w', ldEnter g t key L T δ P j z.2),
        fun m σ => More.Goes.move _ m σ ?_, ⟨f, k, hfk, by rw [hsh]; rfl, hs₁.len⟩,
        by rwa [More.below_in _ hj], hp, hl.trans hl₁, hs₁.enter hj rfl⟩
      rw [hv.1, hv.2]; exact hwalk)
    (fun j hj z ⟨hw₁, hp₁, hl₁, hs₁⟩ => ⟨by rwa [More.below_out _ hj], hp₁, hl₁, hs₁.skip hj rfl⟩) m (w₀, s₀)
    ⟨by rwa [More.below_zero], by rw [hP]; rfl, rfl, ldAt_zero⟩
  obtain ⟨hw', -, hl', hs'⟩ := hI
  rw [More.below_all, hhon] at hw'
  exact ⟨w, a, m', z', hgo, fun j hj => hQ j (hhon ▸ hj), fun j hj hjC => hq j (by rw [hhon]; exact hj) hjC, hw', hl', hs'⟩
end MoulinHelped.Packed.CoordinatorWitness.Run
