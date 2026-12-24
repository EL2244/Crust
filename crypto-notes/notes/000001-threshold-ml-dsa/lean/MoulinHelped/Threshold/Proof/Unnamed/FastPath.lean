import MoulinHelped.Threshold.Converse
import MoulinHelped.Witness.Fast.DuoPathN
import MoulinHelped.Witness.Packed.KeyNLate
import MoulinHelped.Witness.Runs.LiarsHost2
/-! # Paths of the game whose replies name no message -/
open Moulin.Engine MoulinHelped.Packed MoulinHelped.Witness
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness.Walks
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC L D V rid₀ passedAfter Enters PathN NoWave LHalf LCalmX)
open MoulinHelped.Threshold (Unnamed Plays)
variable {G : Setup} (g : Oracles)

theorem plays_path {u v : Play G} {xs} (h : Witness.Path Task.plan g u xs v) (q : ∀ x ∈ xs, Unnamed x) (p : Plays g (u.1, u.2.1)) :
    Plays g (v.1, v.2.1) := by
  induction h with
  | nil => exact p
  | cons x u r y xs v m _ ih =>
    refine ih (fun x' m' => q x' (List.mem_cons_of_mem _ m')) (.step (y := r) p (q x List.mem_cons_self) ?_)
    obtain ⟨r₁, m₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    rw [← answer_φ] at m₁
    obtain ⟨r₀, m₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m₁
    cases e
    unfold Threshold.core host; rw [Hop.fixed_map]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, m₀, rfl⟩
/-- Moves that open no online phase, and whose replies name no message, can lead from z to z'. -/
def Walk (z z' : Play G) : Prop := ∃ xs, PathN g z xs z' ∧ ∀ x ∈ xs, Unnamed x
theorem Walk.refl (z : Play G) : Walk g z z := ⟨[], PathN.nil g z, nofun⟩
theorem Walk.trans {z z' z'' : Play G} : Walk g z z' → Walk g z' z'' → Walk g z z'' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, PathN.append g a c, fun x m => (List.mem_append.1 m).elim (b x) (d x)⟩
theorem Walk.single {x : Move G} {z : Play G} {r : x.Reply} {y : Play G} (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support)
    (a : NoWave x) (b : Unnamed x) : Walk g z y := ⟨_, PathN.single g h a, fun _ m => List.mem_singleton.1 m ▸ b⟩

section Early
variable (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
theorem rounds_walk (hr : ∀ n, (r n).request.1 = []) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfC t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', Witness.after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ hon t, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ w', Walk g (w, s) (w', s) ∧ HalfC t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨w, .refl g _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := Wit.round_listCN g t T δ r hP hδ c hci (N := N) (n := n) (by omega) hcalm s
      ((hon t).sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfC t T δ r c (n + 1) ∅ w₁ := HalfC.next t T δ r hne (by simpa using hw₁)
    obtain ⟨w', hp, hw', hl', hq'⟩ := rounds_walk hr hP hδ c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨w', .trans g ⟨_, hp₁, fun x m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact hr n⟩ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
theorem pass_walk (hr : ∀ n, (r n).request.1 = []) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    (κ : Party G → PrepResult G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G) (s s' : State G),
    l.Nodup → (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, Witness.after t j (L t T δ r (n + 1)) = .done (κ j)) → Enters g t T δ r w.committed n κ l s s' →
    ∃ w', Walk g (w, (s, b)) (w', (s', b)) ∧ HalfC t T δ r c n (D' ∪ l.toFinset) w' ∧
      w'.runs.length = w.runs.length ∧ (l ≠ [] → w'.committed = passedAfter w.committed (rid₀ t T δ r)) ∧
      (l = [] → w'.committed = w.committed) ∧ w'.tags = w.tags
  | [], D', w, s, s', _, _, hw, _, _, he => by
    simp only [Enters] at he; subst he
    exact ⟨w, .refl g _, by simpa using hw, rfl, fun h => absurd rfl h, fun _ => rfl, rfl⟩
  | j :: l, D', w, s, s', hnd, hl, hw, h0, hf, he => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨y, hy, he'⟩ := he
    obtain ⟨w₁, hst, hw₁, hlen, hpass, htags⟩ := step_passC g t T δ r (s, b) c hci hn hcalm hw hj hjD
      (fun h => h0 h j List.mem_cons_self) (hf j List.mem_cons_self) y hy
    have hp₁ : Walk g (w, (s, b)) (w₁, (y.2, b)) := .single g (x := .reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j))
      (hP G Task.plan (later G g) false World.ideal 0 T δ _ _ hδ hst) (fun _ _ _ => ⟨nofun, fun _ => nofun⟩) (hr n)
    have he₁ : Enters g t T δ r w₁.committed n κ l y.2 s' := by
      rw [hpass]; exact enters_congr g t T δ r (fun j κ => (entryAt_idem t T δ r _ n j κ).symm) l _ _ he'
    obtain ⟨w', hp, hw', hlen', hpass', hnil', htags'⟩ := pass_walk hr hP hδ c hci hn hcalm κ b l (insert j D') w₁ y.2 s'
      (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi)) he₁
    refine ⟨w', .trans g hp₁ hp, ?_, hlen'.trans hlen, fun _ => ?_, fun h => absurd h (by simp), htags'.trans htags⟩
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'
    · by_cases hl' : l = []
      · rw [hnil' hl', hpass]
      · rw [hpass' hl', hpass, passedAfter_idem]
theorem early_walk (hr : ∀ n, (r n).request.1 = []) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, Witness.after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool)
    (s' : State G) (hs : ∀ j ∈ hon t, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #(hon t) ≤ G.maxRuns)
    (hcap : ∀ j ∈ hon t, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #(hon t))
    (he : Enters g t T δ r w₀.committed (N - 1) κ ((hon t).sort (· ≤ ·)) s₀ s') :
    ∃ w', Walk g (w₀, (s₀, b)) (w', (s', b)) ∧
      HalfC t T δ r (numberedC t w₀.runs.length) (N - 1) (hon t) w' ∧ w'.runs.length = w₀.runs.length + #(hon t) ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := Wit.startsCN g t T δ r hP hδ ht (s₀, b) hs ((hon t).sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #(hon t) := by rw [hr₁]; simp
  have hw₁ : HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w₁ :=
    first_halfC t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨w₂, hp₂, hw₂, hl₂, hq₂⟩ := rounds_walk g t T δ r hr hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _)
    hne hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨w₃, hp₃, hw₃, hl₃, hq₃, -, -⟩ := pass_walk g t T δ r hr hP hδ (numberedC t w₀.runs.length)
    (numberedC_inj t _) (N := N) (n := N - 1) (by omega) hcalm κ b ((hon t).sort (· ≤ ·)) ∅ w₂ s₀ s'
    (sort_nodup _ _) (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨w₃, .trans g ⟨_, hp₁, fun x m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; trivial⟩ (.trans g hp₂ hp₃), by simpa using hw₃,
    by rw [hl₃, hl₂, hlen₁], ?_⟩
  have hne' : ((hon t).sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact hne.card_pos.ne' this
  rw [hq₃ hne', hq₂, hpa₁]
end Early
variable (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch)) (old : List (Party G × KeyInfo × Vals))
theorem late_walk (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s → More.OldOrStored g t S own q₀ old s →
    ∃ s', Walk g (w, (s, b)) (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧
      More.OldOrStored g t S own q₀ old s'
  | [], D', s, _, _, hs, hf => ⟨s, .refl g _, by simpa using hs, hf⟩
  | j :: l, D', s, hnd, hl, hs, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hf₁ := More.half_stored g t S own no D₀ q₀ old d hn hcalm hs hj hjD hfix hf
    have hp₁ := Walk.single g (after_mem g w s b _ _ s₁ hfix) (noWave_next _ _ _) rfl
    obtain ⟨s', hp, hs', hf'⟩ := late_walk d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁ hf₁
    refine ⟨s', .trans g hp₁ hp, ?_, hf'⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rwa [e]
theorem late_rounds_walk (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    More.OldOrStored g t S own q₀ old s →
    ∃ s', Walk g (w, (s, b)) (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧
      More.OldOrStored g t S own q₀ old s'
  | 0, n, s, _, hs, hf => ⟨s, .refl g _, hs, hf⟩
  | k + 1, n, s, hk, hs, hf => by
    obtain ⟨s₁, hp₁, hs₁, hf₁⟩ := late_walk g t S own no D₀ q₀ old d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs hf
    have hs₁' := LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨s', hp, hs', hf'⟩ := late_rounds_walk d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁' hf₁
    exact ⟨s', .trans g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hf'⟩
end MoulinHelped.Fast.Witness.Walks
