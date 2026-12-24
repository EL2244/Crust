import MoulinHelped.Threshold.Proof.Unnamed.Path
/-! # The rounds before the commit point, and the opening of an online phase -/
open Common Moulin.Proof Moulin.Engine MoulinMajority MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Witness.More.Bare
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval)
open MoulinHelped.Threshold (Plays Unnamed)
variable {G : Setup} (g : Oracles)

section Early
variable (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (plain : ∀ n, (r n).request.1 = [])
include plain
theorem roundsN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) (hne : t.parties.Nonempty) {N : ℕ} (hcalm : Calm t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → Half t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ t.parties, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ t.parties, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', PathN g (w, s) xs (w', s) ∧ Half t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, PathN.nil g _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₀, hw₁, hl₁, hq₁⟩ := round_listN g t T δ r hP hδ hC c hci (N := N) (n := n) (by omega) hcalm s
      (t.parties.sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hp₁ := PathN.of g hp₀ fun x m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact plain n
    have hw₁' : Half t T δ r c (n + 1) ∅ w₁ := Half.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq'⟩ := roundsN hP hδ hC c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
theorem round_passN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (c : Party G → ℕ) (hci : Set.InjOn c t.parties) {N n : ℕ} (hn : n < N) (hcalm : Calm t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ t.parties ∧ j ∉ D') → Half t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', PathN g (w, (s, b)) xs (w', (s', b)) ∧ Half t T δ r c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (rid₀ t T δ r)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, PathN.nil g _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags⟩ := step_pass g t T δ r (s, b) hC c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : PathN g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      PathN.single g (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst) (plain n)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass', hnil', htags'⟩ := round_passN hP hδ hC c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', PathN.append g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]
theorem early_pathN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (ht : t.Ok) {N : ℕ} (hN : 1 < N) (hcalm : Calm t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ t.parties, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ t.parties, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #t.parties ≤ G.maxRuns)
    (hcap : ∀ j ∈ t.parties, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, b.own.1.named = fun _ => none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ t.parties, (r 0).nonces j = .inl (numbered t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #t.parties)
    (he : Enters g t T δ r w₀.committed (N - 1) κ (t.parties.sort (· ≤ ·)) s₀ s') :
    ∃ xs w', PathN g (w₀, (s₀, b)) xs (w', (s', b)) ∧
      Half t T δ r (numbered t w₀.runs.length) (N - 1) t.parties w' ∧ w'.runs.length = w₀.runs.length + #t.parties ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) := by
  have hsort : ∀ j ∈ t.parties.sort (· ≤ ·), j ∈ t.parties := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₀, hr₁, htg₁, htb₁, hpa₁⟩ := startsN g t T δ r hP hδ hC ht (s₀, b) hs (t.parties.sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hp₁ := PathN.of g hp₀ fun x m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; trivial
  have hlen₁ : w₁.runs.length = w₀.runs.length + #t.parties := by rw [hr₁]; simp
  have hw₁ : Half t T δ r (numbered t w₀.runs.length) 0 ∅ w₁ := first_half t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := roundsN g t T δ r plain hP hδ hC (numbered t w₀.runs.length) (numbered_inj t _) ⟨_, ht.2.1.choose_spec⟩
    hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, hp₃, hw₃, hl₃, hq₃, -, ht₃⟩ := round_passN g t T δ r plain hP hδ hC (numbered t w₀.runs.length) (numbered_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b (t.parties.sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨_ ++ (xs₂ ++ xs₃), w₃, PathN.append g hp₁ (PathN.append g hp₂ hp₃), by simpa using hw₃, by rw [hl₃, hl₂, hlen₁], ?_⟩
  have hne : (t.parties.sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact ht.2.1.card_pos.ne' this
  rw [hq₃ hne, hq₂, hpa₁]
end Early

variable (D₀ : Transcript G) in
theorem waves_only (d : Party G → ℕ) (hd : Function.Injective d) (own : Party G → ℕ × OutputShares) (p : Party G → ReadyBatch)
    (ts : List ℕ) (m : Bytes) (hts : ts ≠ [] ∧ ts.Pairwise (· < ·)) (hp : ∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (s : State G), l.Nodup → (∀ j ∈ l, LoadsAt s d own p D₀ j) →
    s.attemptsSpent + l.length * ts.length ≤ G.maxAttempts →
    ∃ xs s', (Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ Carries g (w, (s, b)) (w, (s', b))) ∧ s'.runs.length = s.runs.length + l.length ∧
      (∀ x ∈ s.tags, x ∈ s'.tags) ∧ s'.stored = s.stored ∧
      (∀ j ∈ l, j ∈ D₀.task.parties → (j, waveDg D₀ ts m, (0 : Party G → MoulinMajority.Vals)) ∈ s'.tags) ∧
      s'.sessions = (l.reverse.map fun j => ((p j).key.keyNo, waveDg D₀ ts m, m, muAt g (p j) m)) ++ s.sessions ∧
      (∀ i, i < s.runs.length → (∀ j ∈ l, i ≠ d j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ k (hk : k < l.length), ∃ a, a.party = l[k] ∧ a.transcript = D₀ ∧ a.own = own l[k] ∧
        s'.runs[s.runs.length + k]? = some (waveRun a (p l[k]) ts m (muAt g (p l[k]) m)))
  | [], s, _, _, _ => ⟨[], s, ⟨.nil _, id⟩, by simp, fun _ h => h, rfl, by simp, by simp, fun _ _ _ => rfl,
      fun k hk => absurd hk (by simp)⟩
  | j :: l, s, hnd, hl, hmet => by
    obtain ⟨a, ha, hseat, hdg, hown, hkept⟩ := hl j List.mem_cons_self
    have hts' : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, (p j).image τ ≠ none) ∧
        s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts := by
      refine ⟨hts.1, hts.2, hp j, ?_⟩
      simp only [List.length_cons] at hmet
      split_ifs <;> nlinarith
    obtain ⟨y, s₁, hfix, hlen, htg, -, hrec, -, -, htag, hmet1, hother, hnew⟩ := wave_step g s (d j) a ha (p j) hkept ts m hts'
    have hadd := wave_adds ha hkept hts' hfix
    have hp₁ := Path.single g (after_mem g w s b _ y s₁ hfix)
    have hl₁ : ∀ i ∈ l, LoadsAt s₁ d own p D₀ i := by
      intro i hi
      obtain ⟨a', ha', h1, h2, h3, h4⟩ := hl i (List.mem_cons_of_mem _ hi)
      have hij : d i ≠ d j := fun h => (List.nodup_cons.1 hnd).1 (hd h ▸ hi)
      have hlt : d i < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
      exact ⟨a', by rw [hother _ hij hlt, ha'], h1, h2, h3, h4⟩
    obtain ⟨xs, s', hp, hlen', htg', hrec', htag', hwv', hother', hruns'⟩ :=
      waves_only d hd own p ts m hts hp w b l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by rw [hmet1]; simp only [List.length_cons] at hmet; split_ifs <;> nlinarith)
    refine ⟨_ ++ xs, s', ⟨Path.append g hp₁ hp.1, hp.2 ∘ carries g hp₁ fun x m => by rw [List.mem_singleton.1 m]; trivial⟩, by rw [hlen', hlen]; simp; omega, fun x hx => htg' x (htg x hx),
      hrec'.trans hrec, fun i hi ho => ?_, by rw [hwv', hadd, hdg]; simp, fun i hi hne => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · have := htg' _ (htag (by rw [hseat, hdg]; exact ho))
        rw [hseat, hdg] at this; exact this
      · exact htag' i hi ho
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · cases k with
      | zero =>
        refine ⟨a, hseat, hdg, hown, ?_⟩
        have hne : ∀ j' ∈ l, s.runs.length ≠ d j' := by
          intro j' hj' h
          obtain ⟨a', ha', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
          have : d j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
          omega
        rw [Nat.add_zero, hother' s.runs.length (by omega) hne, hnew]
        rfl
      | succ k =>
        obtain ⟨a', h1, h2, h3, h4⟩ := hruns' k (by simpa using hk)
        refine ⟨a', h1, h2, h3, ?_⟩
        rw [show s.runs.length + (k + 1) = s₁.runs.length + k by rw [hlen]; omega]
        exact h4
end MoulinHelped.Witness.More.Bare
