import MoulinHelped.Witness.Runs.MoreHandAll
import MoulinHelped.Witness.Runs.RestFitsLate
/-! # The rounds of a resharing open no signing session -/
noncomputable section
open MoulinMajority Moulin.Engine
namespace MoulinHelped.Witness.Handover
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (S : Finset (Party G))

theorem quiet_map {α : Type} {l : List α} {f : α → Move G} (h : ∀ a, NoWave (f a) := by exact fun _ _ _ _ => ⟨nofun, nofun⟩) : ∀ x ∈ l.map f, NoWave x := fun x m => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 m; exact h a
theorem rounds (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hSC : ∀ j ∈ S, j ∉ G.corrupt) (c : Party G → ℕ) (hci : Set.InjOn c S) (hne : S.Nonempty) {N : ℕ} (hcalm : CalmS t T δ r S N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfS t T δ r S c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ S, ∃ m' k', after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ S, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', PathN g (w, s) xs (w', s) ∧ HalfS t T δ r S c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, .nil g _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listS g t T δ r S pins hδ hSC c hci (N := N) (n := n) (by omega) hcalm s
      (S.sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfS t T δ r S c (n + 1) ∅ w₁ := HalfS.next t T δ r S hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq'⟩ := rounds hδ hSC c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', PathN.append g ⟨hp₁, quiet_map⟩ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
theorem passes (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hSC : ∀ j ∈ S, j ∉ G.corrupt) (c : Party G → ℕ) (hci : Set.InjOn c S) {N n : ℕ} (hn : n < N) (h0 : n ≠ 0) (hcalm : CalmS t T δ r S N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ S ∧ j ∉ D') → HalfS t T δ r S c n D' w →
    (∀ j ∈ l, after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ xs w', PathN g (w, (s, b)) xs (w', (s', b)) ∧ HalfS t T δ r S c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ w'.committed = if l = [] then w.committed else passedAfter w.committed (rid₀ t T δ r)
  | [], D', w, s, s', _, _, hw, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨[], w, .nil g _, by simpa using hw, rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, -⟩ := step_passS g t T δ r S (s, b) hSC c hci hn hcalm hw hj hjD
      (fun h => absurd h h0) (hf j List.mem_cons_self) y hy
    have hp₁ : PathN g (w, (s, b)) [.reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)] (w₁, (y.2, b)) :=
      PathN.single g (pins G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨xs, w', hp, hw', hlen', hpass'⟩ := passes hδ hSC c hci hn h0 hcalm κ b l (insert j D') w₁ y.2 s' (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁ (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨_ ++ xs, w', PathN.append g hp₁ hp, ?_, hlen'.trans hlen, ?_⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · rw [hpass', hpass, if_neg (List.cons_ne_nil _ _)]
      split_ifs
      exacts [rfl, passedAfter_idem ..]

variable (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))
theorem late_list (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmS g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalfS g t S own no D₀ q₀ d n D' s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfS g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧
      (∀ c, (∀ j ∈ l, c ≠ d j) → s'.runs[c]? = s.runs[c]?) ∧ ((∀ j ∈ S, (lateAtS g t S own q₀ (n + 1) j).1 = []) → s'.stored = s.stored)
  | [], D', s, _, _, hs => ⟨[], s, .nil g _, by simpa using hs, fun _ _ => rfl, fun _ => rfl⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁, hk₁⟩ := late_halfS g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs', hk', hst⟩ := late_list d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_, fun c hc => ?_, fun h => (hst h).trans ?_⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hs'
    · rw [hk' c fun i hi => hc i (List.mem_cons_of_mem _ hi), hk₁ c (hc j List.mem_cons_self)]
    · have hc := hs.runs j hj; rw [if_neg hjD] at hc
      obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
      have hla : lateAtS g t S own q₀ (n + 1) j = servedLog g (k (lateViewS t S own (lqS g t S own q₀ n)).broadcast
          (lateGotS t S own (lqS g t S own q₀ n) j)) := by
        simp only [lateAtS]; rw [show (lateAtS g t S own q₀ n j).2 = .send f k from hf]; rfl
      rw [late_one g s (d j) _ hc _ _ (late_takeS g t S own no D₀ q₀ hn hcalm d hs hj hf), ← hla, h j hj] at hfix
      exact settle_same_recs g _ (d j) _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1) _ (hcalm.noask (n + 1) hn j hj) hfix
theorem late_rounds (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmS g t S own q₀ N) (w : World G) (b : Bool) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalfS g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfS g t S own no D₀ q₀ d (n + k) ∅ s' ∧
      (∀ c, (∀ j ∈ S, c ≠ d j) → s'.runs[c]? = s.runs[c]?) ∧ ((∀ m ≤ n + k, ∀ j ∈ S, (lateAtS g t S own q₀ m j).1 = []) → s'.stored = s.stored)
  | 0, n, s, _, hs => ⟨[], s, .nil g _, hs, fun _ _ => rfl, fun _ => rfl⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁, hk₁, st₁⟩ := late_list g t S own no D₀ q₀ d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    obtain ⟨xs, s', hp, hs', hk', st⟩ := late_rounds d hdi hcalm w b k (n + 1) s₁ (by omega) (LHalfS.next g t S own no D₀ q₀ (by simpa using hs₁))
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], fun c hc => ?_,
      fun h => (st fun m hm => h m (by omega)).trans (st₁ (h _ (by omega)))⟩
    rw [hk' c hc, hk₁ c fun j hj => hc j ((mem_sort _).1 hj)]
theorem calm_hand (Sh : Finset (Party G)) (key : KeyInfo) (ρ no : ℕ) (hne : G.members ρ ≠ ∅) {M : ℕ} (hM : M ≤ 6)
    (hnf : ∀ n < M, ∀ j ∈ G.members ρ, lqS g (.reshare Sh key ρ) (G.members ρ) own
      (fun j => (fun _ => none) <$> resharing (.reshare Sh key ρ) j key ρ no) n j ≠ .fail) :
    LCalmS g (.reshare Sh key ρ) (G.members ρ) own (fun j => (fun _ => none) <$> resharing (.reshare Sh key ρ) j key ρ no) M := by
  have htS : (Task.reshare Sh key ρ : Task G).testers = G.members ρ := by unfold Task.testers; exact if_neg hne
  refine lcalmS_of _ g (G.members ρ) _ _ (handKinds (.reshare Sh key ρ : Task G)) (fun j => Kinds.map _ (kinds_handing _ j key ρ _))
    (fun j => EveryL.map _ (everyH_handing _ j key ρ _)) hM (fun e he => ?_) hnf
  simp only [handKinds, htS, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact empty_subset _ | exact subset_rfl
theorem lrun_len {j : Party G} : ∀ {n : ℕ} {f k}, lqS g t S own q₀ n j = .send f k →
    (lrunS g t S own no D₀ q₀ n j).log.length = n + 1 ∧ (lrunS g t S own no D₀ q₀ n j).result = none
  | 0, _, _, h => by simp [lrunS, h, settleRunS, settleRun]
  | n + 1, _, _, h => by
    obtain ⟨f', k', h'⟩ := lqS_fly_le g t S own q₀ h (Nat.le_succ n)
    simp [lrunS, h, settleRunS, settleRun, lrun_len h']
theorem served_stop {β : Type} {p : PostCommit G β} (h : servedLog g p = ([], .fail)) : p = .fail := by
  cases p with
  | ask x k => cases x <;> simp [servedLog] at h
  | _ => exact congrArg Prod.snd h
theorem served_store {β : Type} {p : PostCommit G β} {key sh f k} (h : servedLog g p = ([.store key sh], .send f k)) :
    p = .ask (.store key sh) fun _ => .send f k := by
  cases p with
  | ask x u =>
    cases x <;> simp only [servedLog, Prod.mk.injEq, List.cons.injEq, reduceCtorEq, false_and, List.nil_eq, List.cons_ne_self] at h
    obtain ⟨⟨e, n⟩, v⟩ := h
    cases e
    refine congrArg _ (funext fun _ => ?_)
    generalize u () = p at n v
    cases p with
    | ask x k => cases x <;> simp [servedLog] at n v
    | _ => exact v
  | _ => simp [servedLog] at h
end MoulinHelped.Witness.Handover
