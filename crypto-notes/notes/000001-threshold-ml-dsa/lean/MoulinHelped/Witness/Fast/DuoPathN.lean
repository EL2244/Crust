import MoulinHelped.Witness.Packed.KeyNPass
import MoulinHelped.Witness.Runs.Find2LateX
import MoulinHelped.Witness.Runs.SignsBPath
open MoulinHelped.Packed MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC L D V rid₀ passedAfter Enters PathN NoWave LHalf LCalmX lq lateView lateGot)
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem noWave_next (c : ℕ) (r : Broadcast G) (p : Private G) : NoWave (.online (.next c r p) : Move G) :=
  fun _ _ _ => ⟨nofun, fun _ => nofun⟩

theorem early_pathCN (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, Witness.after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool)
    (s' : State G) (hs : ∀ j ∈ hon t, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #(hon t) ≤ G.maxRuns)
    (hcap : ∀ j ∈ hon t, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #(hon t))
    (he : Enters g t T δ r w₀.committed (N - 1) κ ((hon t).sort (· ≤ ·)) s₀ s') :
    ∃ xs w', PathN g (w₀, (s₀, b)) xs (w', (s', b)) ∧
      HalfC t T δ r (numberedC t w₀.runs.length) (N - 1) (hon t) w' ∧ w'.runs.length = w₀.runs.length + #(hon t) ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := Wit.startsCN g t T δ r hP hδ ht (s₀, b) hs ((hon t).sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #(hon t) := by rw [hr₁]; simp
  have hw₁ : HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w₁ :=
    first_halfC t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := Wit.roundsCN g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _)
    hne hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, hp₃, hw₃, hl₃, hq₃, -, -⟩ := Wit.round_passCN g t T δ r hP hδ (numberedC t w₀.runs.length)
    (numberedC_inj t _) (N := N) (n := N - 1) (by omega) hcalm κ b ((hon t).sort (· ≤ ·)) ∅ w₂ s₀ s'
    (sort_nodup _ _) (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  have hp := Wit.PathW.append g hp₁ (Wit.PathW.append g hp₂ hp₃)
  refine ⟨_ ++ (xs₂ ++ xs₃), w₃, ⟨hp.1, hp.2⟩, by simpa using hw₃,
    by rw [hl₃, hl₂, hlen₁], ?_⟩
  have hne' : ((hon t).sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact hne.card_pos.ne' this
  rw [hq₃ hne', hq₂, hpa₁]

section Late
variable (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem late_listXN (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, PathN.nil g _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs'⟩ := late_listXN d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

end Late
end MoulinHelped.Fast.Witness
