import MoulinHelped.Witness.Runs.MoreKeyAll
/-! # A key generation of the static game takes at most 40 moves for each honest party -/
open Moulin.Engine
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Short
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

/-- Each move meets P. -/
def All (P : Move G → Prop) (xs : List (Move G)) : Prop := ∀ x ∈ xs, P x
variable {P : Move G → Prop}
theorem All.append {xs ys : List (Move G)} (h : All P xs) (h' : All P ys) : All P (xs ++ ys) := fun x m => (List.mem_append.1 m).elim (h x) (h' x)
theorem All.map {α : Type} {l : List α} {f : α → Move G} (h : ∀ a, P (f a)) : All P (l.map f) := fun x m => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 m; exact h a
theorem All.one {x : Move G} (h : P x) : All P [x] := fun _ m => List.mem_singleton.1 m ▸ h
/-- The replies before the commit point meet P. -/
abbrev Early (P : Move G → Prop) (c : Party G → ℕ) : Prop := ∀ n j, P (.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j))
theorem rounds_calm (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hP : Early t T δ r P c) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfC t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ hon t, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', Path Task.plan g (w, s) xs (w', s) ∧ xs.length = k * #(hon t) ∧ HalfC t T δ r c (n + k) ∅ w' ∧
      w'.runs.length = w.runs.length ∧ w'.committed = w.committed ∧ All P xs
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil _, by simp, hw, rfl, rfl, nofun⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listC g t T δ r pins hδ c hci (N := N) (n := n) (by omega) hcalm s
      ((hon t).sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfC t T δ r c (n + 1) ∅ w₁ := HalfC.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hx, hw', hl', hq', sh⟩ := rounds_calm hδ c hP hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', Path.append g hp₁ hp, by rw [List.length_append, List.length_map, length_sort, hx]; ring,
      by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁, (All.map (hP n)).append sh⟩

theorem passes (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hP : Early t T δ r P c) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (h0 : n ≠ 0) (hcalm : CalmC t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', Path Task.plan g (w, (s, b)) xs (w', (s', b)) ∧ xs.length = l.length ∧ w'.runs.length = w.runs.length ∧ All P xs
  | [], D', w, s, s', _, _, hw, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, .nil _, rfl, rfl, nofun⟩
  | j :: l, D', w, s, s', hnd, hl, hw, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hl₁, hpass, -⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD
      (fun h => absurd h h0) (hf j List.mem_cons_self) y hy
    have hp₁ : Path Task.plan g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      Path.single g (pins G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hx, hl', sh⟩ := passes hδ c hP hci hn h0 hcalm κ b l (insert j D') w₁ y.2 s' (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁ (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    exact ⟨_ ++ xs, w', Path.append g hp₁ hp, by simp [hx], hl'.trans hl₁, (All.one (hP n j)).append sh⟩

theorem early (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hS : ∀ j, P (.start j t)) (hP : Early t T δ r P (numberedC t 0)) (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, after t j (L t T δ r N) = .done (κ j)) (s' : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (GameState.init.2, false) = true) (hnb : #(hon t) ≤ G.maxRuns) (hcap : 0 < t.cap.2)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t 0 j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(hon t))
    (he : Enters g t T δ r [] (N - 1) κ ((hon t).sort (· ≤ ·)) GameState.init.2 s') :
    ∃ xs w', Path Task.plan g Play.init xs (w', (s', false)) ∧ xs.length = (N + 1) * #(hon t) ∧ w'.runs.length = #(hon t) ∧ All P xs := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, -, htb₁, hpa₁⟩ := startsC g t T δ r pins hδ ht (GameState.init.2, false) hs ((hon t).sort (· ≤ ·))
    World.empty (sort_nodup _ _) hsort (by rw [length_sort]; simpa [World.empty] using hnb)
    (fun j _ _ => by simpa [World.empty] using hcap)
  have hlen₁ : w₁.runs.length = #(hon t) := by rw [hr₁]; simp [World.empty]
  have hw₁ : HalfC t T δ r (numberedC t 0) 0 ∅ w₁ :=
    first_halfC t T δ r World.empty w₁ hr₁ (by simp [World.empty]) (by rw [htb₁]; simp [World.empty])
  obtain ⟨xs₂, w₂, hp₂, hx₂, hw₂, hl₂, hq₂, sh₂⟩ := rounds_calm g t T δ r hδ (numberedC t 0) hP (numberedC_inj t _) hne
    hcalm (GameState.init.2, false) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, hp₃, hx₃, hl₃, sh₃⟩ := passes g t T δ r hδ (numberedC t 0) hP (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) (by omega) hcalm κ false ((hon t).sort (· ≤ ·)) ∅ w₂ GameState.init.2 s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj)) (by rw [hq₂, hpa₁]; exact he)
  refine ⟨_ ++ (xs₂ ++ xs₃), w₃, Path.append g hp₁ (Path.append g hp₂ hp₃), ?_, hl₃.trans (hl₂.trans hlen₁), (All.map hS).append (sh₂.append sh₃)⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [List.length_append, List.length_map, length_sort, hx₂, hx₃, Nat.add_sub_cancel]; ring

section
variable (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch))
/-- The replies after the commit point meet P. -/
abbrev Late (P : Move G → Prop) (d : Party G → ℕ) : Prop :=
  ∀ n j, P (.online (.next (d j) (lateView t S own (lq g t S own q₀ n)).broadcast ((lateView t S own (lq g t S own q₀ n)).priv j)))
theorem lateList (d : Party G → ℕ) (hP : Late g t S own q₀ P d) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ xs.length = l.length ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ All P xs
  | [], D', s, _, _, hs => ⟨[], s, .nil _, rfl, by simpa using hs, nofun⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hx, hs', sh⟩ := lateList d hP hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, by simp [hx], ?_, (All.one (hP n j)).append sh⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rwa [e]
theorem lateRounds (d : Party G → ℕ) (hP : Late g t S own q₀ P d) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ xs.length = k * #S ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ All P xs
  | 0, n, s, _, hs => ⟨[], s, .nil _, by simp, hs, nofun⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hx₁, hs₁, sh₁⟩ := lateList g t S own no D₀ q₀ d hP hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    obtain ⟨xs, s', hp, hx, hs', sh⟩ := lateRounds d hP hdi hcalm w b k (n + 1) s₁ (by omega)
      (LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁))
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rw [List.length_append, hx₁, length_sort, hx]; ring,
      by rwa [show n + (k + 1) = n + 1 + k by omega], sh₁.append sh⟩
end

/-- At the table with the matrix 0, an honest party stores a share after at most 40 moves for each honest party. The moves are starts and true replies. -/
theorem key_short (hG : G.Ok) {ρ : ℕ} (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (hS : ∀ j, P (.start j t)) (hP : ∀ T δ, Early t T δ (firstReplies t) P (numberedC t 0))
    (hL : ∀ g l i κ D (o : Party G → PartyState G), after t i l = .done κ → Late g t (hon t)
      (fun j => κ.out j (o j) + Pi.single .pad (padOver j (t.padSet j) (o j).streams .online)) (keyQ t D) P (((hon t).sort (· ≤ ·)).idxOf ·)) :
    ∃ (xs : List (Move G)) (w : World G) (s : State G), Path Task.plan Chain.table Play.init xs (w, (s, false)) ∧
      xs.length ≤ 40 * #(hon t) ∧ w.runs.length = #(hon t) ∧ s.stored ≠ [] ∧ All P xs := by
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hF⟩ := key_table hG t ht hn δ
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [hF.signs n (by omega), if_pos hn]; exact sg0_ne n) fun c hc => by rw [hF.signs _ (by omega), if_neg (by omega)]
  have hsg := hF.seen hsig (by omega)
  have hT := hF.apart
  have hA : ∀ rho c j k, Chain.table (Ora.a rho) c j k = 0 := fun _ _ _ _ => rfl
  generalize Chain.table = g at hA ⊢
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, h30, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb
    (program_sure_make t ρ htm _ fun n h1 h2 => (hsg n h2).trans (sg0_gate n h1))
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : ZeroKeep t own := zero_out G t ρ _ _ i κ _ own hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r fun _ => haud) (hd i (mem_sdiff.1 hi).1) hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hF.late j i, hF.late i j⟩) fun j _ => hown j
  have hnf := (late_goes G g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk ⟨i, hi⟩ hA hz).nofail
  obtain ⟨key, -, -, -, hst, -⟩ := store_T g t (hon t) own (D t T δ r (n + 1)) hG ht hn ⟨i, hi⟩ hA hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 9
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨xs, w, hp₁, hx, hl, sh₁⟩ := early g (.keygen ρ) T δ r hδ hS (hP T δ) ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) _ (fun j _ => rfl) hnb hR (firstReplies_nonce _) hen
  obtain ⟨zs, s, hp, hz, hs, sh₂⟩ := lateRounds g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (funext hown ▸ hL g _ i κ _ _ (hd i (mem_sdiff.1 hi).1))
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
  refine ⟨xs ++ zs, w, s, Path.append g hp₁ hp, ?_, hl, List.ne_nil_of_mem (hs.recs i hi 8 (by simp) key _ (hst i)), sh₁.append sh₂⟩
  rw [List.length_append, hx, hz, ← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
end MoulinHelped.Witness.Short
