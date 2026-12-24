import MoulinMajority.Sessions.Witness
/-! # A short path to a key beside a corrupt party

The paths of `Witness/Runs` with their lengths. -/
noncomputable section
namespace MoulinMajority.Witness.Short
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open MoulinMajority.Sessions (isStart startsBatch drive)
open Moulin.Engine (nth)
open Common.Hop MoulinMajority.Linking.Mch MoulinMajority.Approvals.Core
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

/-- At most n moves, of which none starts a run. -/
def Few (xs : List (Move G)) (n : ℕ) : Prop := xs.length ≤ n ∧ ∀ x ∈ xs, isStart x = false
theorem Few.nil : Few ([] : List (Move G)) 0 := ⟨le_rfl, nofun⟩
theorem Few.append {xs ys : List (Move G)} {m n k : ℕ} (h : Few xs m) (h' : Few ys n) (e : m + n ≤ k) : Few (xs ++ ys) k :=
  ⟨by rw [List.length_append]; have := h.1; have := h'.1; omega, fun x u => (List.mem_append.1 u).elim (h.2 x) (h'.2 x)⟩
theorem Few.one {x : Move G} (h : isStart x = false) : Few [x] 1 := ⟨le_rfl, fun _ u => List.mem_singleton.1 u ▸ h⟩

theorem rounds (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfC t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ hon t, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', Few xs (#(hon t) * k) ∧ Path Task.plan g (w, s) xs (w', s) ∧ HalfC t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil, .nil _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listC g t T δ r hP hδ c hci (N := N) (n := n) (by omega) hcalm s
      ((hon t).sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfC t T δ r c (n + 1) ∅ w₁ := HalfC.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', few, hp, hw', hl', hq'⟩ := rounds hP hδ c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    refine ⟨_ ++ xs, w', .append (m := #(hon t)) ⟨by simp, fun x u => ?_⟩ few (by rw [Nat.mul_succ]; omega), Path.append g hp₁ hp,
      by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; rfl

theorem round_pass (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w → n ≠ 0 →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', Few xs l.length ∧ Path Task.plan g (w, (s, b)) xs (w', (s', b))
  | [], D', w, s, s', _, _, _, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, .nil, .nil _⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, -, hpass, -⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD
      (fun h => absurd h h0) (hf j List.mem_cons_self) y hy
    have hp₁ : Path Task.plan g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      Path.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', few, hp⟩ := round_pass hP hδ c hci hn hcalm κ b l (insert j D') w₁ y.2 s' (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁ h0 (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    exact ⟨_ ++ xs, w', .append (.one rfl) few (by rw [List.length_cons]; omega), Path.append g hp₁ hp⟩

theorem early_path (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #(hon t) ≤ G.maxRuns)
    (hcap : ∀ j ∈ hon t, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #(hon t))
    (he : Enters g t T δ r w₀.committed (N - 1) κ ((hon t).sort (· ≤ ·)) s₀ s') :
    ∃ xs w', Few xs (#(hon t) * N) ∧ Path Task.plan g (w₀, (s₀, b)) (((hon t).sort (· ≤ ·)).map (.start · t) ++ xs) (w', (s', b)) := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, -, htb₁, hpa₁⟩ := startsC g t T δ r hP hδ ht (s₀, b) hs ((hon t).sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #(hon t) := by rw [hr₁]; simp
  have hw₁ : HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w₁ := first_halfC t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, f₂, hp₂, hw₂, -, hq₂⟩ := rounds g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _) hne
    hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, f₃, hp₃⟩ := round_pass g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b ((hon t).sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (by omega) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨xs₂ ++ xs₃, w₃, f₂.append f₃ (le_of_eq ?_), Path.append g hp₁ (Path.append g hp₂ hp₃)⟩
  rw [length_sort, ← Nat.mul_succ]; congr 1; omega

section
variable (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))
theorem late_list (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', Few xs l.length ∧ Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, .nil, .nil _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', few, hp, hs'⟩ := late_list d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', .append (.one rfl) few (by rw [List.length_cons]; omega), Path.append g hp₁ hp, ?_⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'
theorem late_rounds (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N) (w : World G) (b : Bool) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', Few xs (#S * k) ∧ Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s'
  | 0, n, s, _, hs => ⟨[], s, .nil, .nil _, hs⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, f₁, hp₁, hs₁⟩ := late_list g t S own no D₀ q₀ d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', few, hp, hs'⟩ := late_rounds d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', f₁.append few (by rw [length_sort, Nat.mul_succ]; omega), Path.append g hp₁ hp,
      by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end

theorem drive_path {u v : Play G} {xs} (h : Path Task.plan g u xs v) :
    ((), v.1, v.2.1) ∈ (fixed g ((drive xs).serve Sessions.core (u.1, u.2.1))).support := by
  induction h with
  | nil => exact (PMF.mem_support_pure_iff ..).2 rfl
  | cons x u r y xs v m _ ih =>
    have d : Approvals.Does g x (u.1, u.2.1) r (y.1, y.2.1) := by
      obtain ⟨r₁, m₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      rw [← answer_φ] at m₁
      obtain ⟨r₀, m₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m₁
      cases e
      unfold Approvals.Does host; rw [fixed_map]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, m₀, rfl⟩
    exact (fixed_bind ..).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, d, ih⟩

/-- Some path of at most 108 moves, at most three of them starts of a key generation, ends where each honest party has stored the key. -/
theorem keys : ∃ (g : Oracles) (key : KeyInfo) (xs : List (Move quad)) (z : GameState quad), key.committee = 0 ∧ xs.length ≤ 108 ∧
    xs.countP startsBatch = 0 ∧ xs.countP isStart ≤ 3 ∧ ((), z) ∈ (fixed g ((drive xs).serve Sessions.core GameState.init)).support ∧
    ∀ j ∈ quad.members 0 \ quad.corrupt, ∃ v, (j, key, v) ∈ z.2.stored := by
  obtain ⟨T, δ, r, hT, hδ, hnonce, haud, hv, hlate⟩ := quadAlgebra_of (quadAlgebra2_of quad_algebra3')
  obtain ⟨N, κ₀, he⟩ : ∃ N κ, KeyEarlyC T δ r N fun _ => κ := by
    obtain ⟨t, htm⟩ : ∃ t : Task quad, t = .keygen 0 := ⟨_, rfl⟩
    exact key_earlyC_of planned t htm T δ r hT hδ hnonce haud (hv t htm).1 (hv t htm).2
  obtain ⟨g, wd, key, -, hwd, hnf, hst, hrep, hh⟩ := hlate N κ₀ he
  have hl := key_late_ofX g hwd hnf hst hrep hh
  generalize (fun _ => κ₀ : Party quad → PrepResult quad) = κ at he hl
  have hne : (hon (Task.keygen 0 : Task quad)).Nonempty := by rw [← card_pos, quad_hon_card]; norm_num
  have short : N ≤ 30 := by
    by_contra c
    obtain ⟨j, hj⟩ := hne
    obtain ⟨m, k, h, -⟩ := he.calm.fly 30 (by omega) j hj
    exact (depth_member _ j _ (planned quad quad_ok _ quad_make_ok rfl)).after_not_fly _ (by rw [List.length_map, L_length]) m k h
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_listG g 0 T δ r (N - 1) κ wd hl.wide ((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', f₁, hp⟩ := early_path g (.keygen 0) T δ r pins he.dith quad_make_ok hne he.long he.calm κ
    he.done World.empty GameState.init.2 false _ (fun j _ => rfl) (by rw [quad_hon_card]; simp [quad, World.empty])
    (fun j _ _ => by simp [World.empty, Task.cap, quad]) (by simp [World.empty]) (by simp [World.empty])
    (fun j hj => by
      refine ⟨by simpa [World.empty] using (he.nonce j hj).1, fun j' i h => ?_⟩
      have := (he.nonce j hj).2 j' i h; rw [quad_hon_card]; simp [World.empty]; omega)
    hen
  have hs0 := lhalf_zeroG g 0 (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (D (.keygen 0) T δ r N)
    { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen 0) (D (.keygen 0) T δ r N) ((entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepC])
  obtain ⟨ys, sM, f₂, hp', hsM⟩ := late_rounds g (.keygen 0) (hon (Task.keygen 0 : Task quad)) (keepC T δ r N κ wd) (fun _ => 0)
    (D (.keygen 0) T δ r N) (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) (fun j => ((hon (Task.keygen 0 : Task quad)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hl.calm w' false 5 0 _ (by omega) hs0
  have f := f₁.append f₂ (k := 105) (by rw [quad_hon_card]; omega)
  have none (c : Move quad → Bool) (h : ∀ x, isStart x = false → c x = false) : (xs ++ ys).countP c = 0 :=
    List.countP_eq_zero.2 fun x u => by simp [h x (f.2 x u)]
  refine ⟨g, key, _ ++ (xs ++ ys), (w', sM), hl.home, ?_, ?_, ?_, drive_path g (List.append_assoc .. ▸ Path.append g hp hp'), fun j hj => ?_⟩
  · have := f.1; rw [List.length_append, List.length_map, length_sort, quad_hon_card]; omega
  · rw [List.countP_append, none _ (fun x u => by cases x <;> first | rfl | cases u), add_zero]
    refine List.countP_eq_zero.2 fun x u => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 u; exact Bool.false_ne_true
  · rw [List.countP_append, none _ fun _ u => u]
    exact List.countP_le_length.trans (by rw [List.length_map, length_sort, quad_hon_card])
  · have hj' : j ∈ hon (Task.keygen 0 : Task quad) := mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, (mem_sdiff.1 hj).2⟩
    obtain ⟨m, hm, sh, hst⟩ := hl.store j hj'
    exact ⟨_, hsM.recs j hj' m (by simpa using hm) key sh hst⟩
end MoulinMajority.Witness.Short
