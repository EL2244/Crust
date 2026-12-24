import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.CorruptRounds
import MoulinHelped.Witness.Runs.SignsMet
import MoulinHelped.Witness.Runs.Starts
open Moulin.Engine MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (Pins hon CalmC HalfC V L runAt Enters entryAt passedAfter rid₀ NoWave)

section
variable {G : Setup} (g : Oracles)

def PathW (z : Play G) (xs : List (Move G)) (z' : Play G) : Prop :=
  Witness.Path Task.plan g z xs z' ∧ ∀ x ∈ xs, NoWave x

theorem PathW.nil (z : Play G) : PathW g z [] z := ⟨.nil z, fun _ h => absurd h List.not_mem_nil⟩
theorem PathW.append {z z' z'' : Play G} {xs ys : List (Move G)} (h : PathW g z xs z') (h' : PathW g z' ys z'') :
    PathW g z (xs ++ ys) z'' :=
  ⟨Path.append g h.1 h'.1, fun x hx => (List.mem_append.1 hx).elim (h.2 x) (h'.2 x)⟩
theorem PathW.single {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) (hx : NoWave x := by intro c ts m; refine ⟨fun h => ?_, fun v h => ?_⟩ <;> cases h) :
    PathW g z [x] y :=
  ⟨Path.single g h, fun x' h' => by rw [List.mem_singleton] at h'; subst h'; exact hx⟩
theorem PathW.pinned (T : Table G) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hP : Pins) {x : Move G} {z : Play G} {r : x.Reply} {y : Play G} (h : step Task.plan (pin g T δ) x z = PMF.pure (r, y))
    (hx : NoWave x := by intro c ts m; refine ⟨fun h => ?_, fun v h => ?_⟩ <;> cases h) : PathW g z [x] y :=
  ⟨Path.pinned g T δ hδ hP h, fun x' h' => by rw [List.mem_singleton] at h'; subst h'; exact hx⟩
theorem PathW.met {xs : List (Move G)} {z z' : Play G} (h : PathW g z xs z') : z'.2.1.attemptsSpent = z.2.1.attemptsSpent :=
  met_path h.1 h.2
end

variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem startsCN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (s : State G × Bool) (hs : ∀ j ∈ hon t, (later G g).takes t j s = true) :
    ∀ (l : List (Party G)) (w : World G), l.Nodup → (∀ j ∈ l, j ∈ hon t) → w.runs.length + l.length ≤ G.maxRuns →
    (∀ j ∈ l, t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) →
    ∃ w', PathW g (w, s) (l.map (.start · t)) (w', s) ∧ w'.runs = w.runs ++ l.map (runAt t T δ r 0) ∧
      w'.tags = w.tags ∧ w'.tables = w.tables ∧ w'.committed = w.committed
  | [], w, _, _, _, _ => ⟨w, PathW.nil g _, by simp, rfl, rfl, rfl⟩
  | j :: l, w, hnd, hl, hn, hc => by
    obtain ⟨k, hk, hr⟩ := runAt_zero t T δ r j
    have hj := hl j List.mem_cons_self
    have hst := start_eq T δ (ρ := Task.plan) (U := later G g) false World.ideal 0 w s j t ht
      (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)
      (by simp at hn; omega) (hs j hj) (hc j List.mem_cons_self) hk
    have hp₁ := PathW.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hr', htg, htb, hpa⟩ := startsCN hP hδ ht s hs l { w with runs := w.runs ++ [fresh t j k] }
      (List.nodup_cons.1 hnd).2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (by simp at hn ⊢; omega)
      (fun i hi hL => by
        have hij : i ≠ j := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hi)
        have hjL : ¬ t.IsLeader j := fun h => hij (Leads_unique t hL h)
        simp only [List.countP_append]
        have : List.countP (fun a : PrepRun G => decide (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1)) [fresh t j k] = 0 := by
          simp [fresh, hjL]
        rw [this, add_zero]; exact hc i (List.mem_cons_of_mem _ hi) hL)
    refine ⟨w', PathW.append g hp₁ hp, ?_, htg, htb, hpa⟩
    rw [hr']; simp [hr]

theorem round_listCN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) {N n : ℕ} (hn : n < N) (hcalm : CalmC t T δ r N)
    (s : State G × Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (w : World G), l.Nodup →
    (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → HalfC t T δ r c n D' w →
    (n = 0 → ∀ j ∈ l, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    (∀ j ∈ l, ∃ m k, Witness.after t j (L t T δ r (n + 1)) = .send m k) →
    ∃ w', PathW g (w, s) (l.map fun j => .reply (c j) (V t T δ r n).broadcast ((V t T δ r n).priv j)) (w', s) ∧
      HalfC t T δ r c n (D' ∪ l.toFinset) w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed
  | [], D', w, _, _, hw, _, _ => ⟨w, PathW.nil g _, by simpa using hw, rfl, rfl⟩
  | j :: l, D', w, hnd, hl, hw, h0, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨m, k, hmk⟩ := hf j List.mem_cons_self
    obtain ⟨b, w₁, hst, hw₁, hlen, hpass⟩ := step_halfC t T δ r (ρ := Task.plan) (U := later G g) false World.ideal 0 s c hci
      hn hcalm hw hj hjD (fun h => h0 h j List.mem_cons_self) hmk
    have hp₁ := PathW.pinned g T δ hδ hP hst
    obtain ⟨w', hp, hw', hlen', hpass'⟩ := round_listCN hP hδ c hci hn hcalm s l (insert j D') w₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hw₁
      (fun h i hi => by rw [hlen]; exact h0 h i (List.mem_cons_of_mem _ hi)) (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    refine ⟨w', ?_, ?_, hlen'.trans hlen, hpass'.trans hpass⟩
    · exact PathW.append g hp₁ hp
    · have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
      rw [e]; exact hw'

theorem roundsCN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) {N : ℕ} (hcalm : CalmC t T δ r N)
    (s : State G × Bool) : ∀ (k n : ℕ) (w : World G), n + k ≤ N → HalfC t T δ r c n ∅ w →
    (∀ m, n ≤ m → m < n + k → ∀ j ∈ hon t, ∃ m' k', Witness.after t j (L t T δ r (m + 1)) = .send m' k') →
    (n = 0 → 0 < k → ∀ j ∈ hon t, (r 0).nonces j = .inl (c j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < w.runs.length) →
    ∃ xs w', PathW g (w, s) xs (w', s) ∧ HalfC t T δ r c (n + k) ∅ w' ∧ w'.runs.length = w.runs.length ∧
      w'.committed = w.committed
  | 0, n, w, _, hw, _, _ => ⟨[], w, PathW.nil g _, hw, rfl, rfl⟩
  | k + 1, n, w, hk, hw, hf, h0 => by
    obtain ⟨w₁, hp₁, hw₁, hl₁, hq₁⟩ := round_listCN g t T δ r hP hδ c hci (N := N) (n := n) (by omega) hcalm s
      ((hon t).sort (· ≤ ·)) ∅ w (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hw
      (fun h j hj => h0 h (by omega) j ((mem_sort _).1 hj)) (fun j hj => hf n le_rfl (by omega) j ((mem_sort _).1 hj))
    have hw₁' : HalfC t T δ r c (n + 1) ∅ w₁ := HalfC.next t T δ r hne (by simpa using hw₁)
    obtain ⟨xs, w', hp, hw', hl', hq'⟩ := roundsCN hP hδ c hci hne hcalm s k (n + 1) w₁ (by omega) hw₁'
      (fun m h1 h2 => hf m (by omega) (by omega)) (fun h => absurd h (by omega))
    exact ⟨_ ++ xs, w', PathW.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega], hl'.trans hl₁, hq'.trans hq₁⟩
end MoulinHelped.Packed.Wit
