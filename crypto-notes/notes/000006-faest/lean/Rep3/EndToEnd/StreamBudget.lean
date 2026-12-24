import Rep3.Spec.StreamBudget
import Rep3.EndToEnd.Streams
import Rep3.EndToEnd.Oracle
/-! The theorems of `Rep3/Spec/StreamBudget.lean`. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

theorem sum_le_of_subset {α : Type} [DecidableEq α] (v : α → Nat) {a : List α} (n : a.Nodup) : ∀ {b}, a ⊆ b → (a.map v).sum ≤ (b.map v).sum := by
  induction a with
  | nil => exact fun _ => Nat.zero_le _
  | cons x a ih =>
    intro b s
    have ⟨n1, n2⟩ := List.nodup_cons.1 n
    have ⟨s1, s2⟩ := List.cons_subset.1 s
    have := ih n2 (b := b.erase x) fun y hy => (List.mem_erase_of_ne fun e : y = x => n1 (e ▸ hy)).2 (s2 hy)
    have := ((List.perm_cons_erase s1).map v).sum_nat
    simp only [List.map_cons, List.sum_cons] at this ⊢; omega

/-- Each entry costs at most `c` times its size, if that is within the budget. -/
theorem sum_priced {α : Type} {v size : α → Nat} {c q : Nat} {l : List α} (h : ∀ x ∈ l, size x ≤ q → v x ≤ c * size x)
    (le : (l.map size).sum ≤ q) : (l.map v).sum ≤ c * q := by
  suffices (l.map v).sum ≤ c * (l.map size).sum from Nat.le_trans this (Nat.mul_le_mul_left _ le)
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add] at le ⊢
    exact Nat.add_le_add (h a (.head _) (by omega)) (ih (fun x m => h x (.tail _ m)) (by omega))

namespace Hybrid
variable {D : Scenario} (M : Simulation D.C) {w : Nat → Nat} {α : Type}

abbrev cost (w : Nat → Nat) (L : List Job) : Nat := (L.map fun job => w (M.length job)).sum

theorem streams_spends {N} (X : Prog (Boxes D.C) α) {s L full} (h : InvOf D (cost M w · ≤ N) s L full)
    (few : FewOf (Starts D) (cost M w · ≤ N) X L) : (X.simulate (D.givenStreams M) s).Spends (S := Streams) w (N - cost M w full) := by
  induction X generalizing s L full with
  | pure => trivial
  | unif n k ih => exact fun i => ih i h (few i)
  | query m k ih =>
    obtain ⟨L', sub, len, st, few⟩ := few
    obtain ⟨p, all, quiet, e⟩ := record_eq D M (ask (S := Streams)) m (s m.job)
    have step := h.step sub len st
    simp only [simulate_query, Scenario.givenStreams, bind_eq, pure_eq, bind_assoc', pure_bind']
    rw [e, ← Nat.zero_add (N - _)]
    split <;> rename_i l <;> simp only [l, ite_true, ite_false] at step
    · rw [bind_assoc']
      refine (quiet _).spends.bind_on all fun J hJ => ?_
      have i := step J hJ.1
      have := Nat.le_trans (sum_le_of_subset _ i.nodup i.sub) i.len
      simp only [List.map_cons, List.sum_cons] at this
      refine ⟨by simp only [cost]; omega, fun σ => (ih _ (step { J with stream := some σ.getLsbD } hJ.1) (few _)).mono ?_⟩
      simp only [cost, List.map_cons, List.sum_cons]; omega
    · exact (quiet _).spends.bind_on all fun J hJ => ih _ (step J hJ.1) (few _)

end Hybrid

theorem distinguisher_spends {D : Scenario} {M w c₀ c} (h : D.Priced M w c₀ c) (strong A) :
    (D.distinguisher M strong A).Spends w (c₀ + c * D.qp) := by
  have ok : Hybrid.Allows D (Hybrid.cost M w · ≤ c₀ + c * D.qp) := fun l sz le => by
    simp only [Hybrid.cost, Hybrid.jobs, List.map_cons, List.sum_cons, List.map_map]
    exact Nat.add_le_add h.1 (sum_priced (fun x m => h.2 x.1 x.2 (sz x m)) le)
  exact (Hybrid.streams_spends M _ (.start (ok [] nofun (Nat.zero_le _))) (Hybrid.fewOf_experiment D ok strong A)).map _

open Oracle BlackBox in
theorem Oracle.Samples.spends {S : Sig} {m α} {H₀ : Hash m} {F : Hash m → Prog S α} {p} (a : Samples H₀ F p) {w n}
    (h : ∀ H, (F H).Spends w n) : p.Spends w n := by
  obtain ⟨P, e, rfl⟩ := a
  refine Spends.map ?_ _
  simp only [e] at h
  suffices ∀ t : Cache m, (∀ H : Hash m, (fixing (merge H₀ fun q => (t.lookup q).getD (H q)) P).Spends w n) →
      (P.simulate (sampling H₀) t).Spends w n from this [] h
  clear h e
  induction P generalizing n with
  | pure a => exact fun _ _ => trivial
  | unif j k ih => exact fun t h i => ih i t fun H => h H i
  | query q k ih =>
    intro t h
    cases q with
    | inl q => exact ⟨(h fun _ => 0).1, fun r => ih r t fun H => (h H).2 r⟩
    | inr q =>
      have h' (H : Hash m) : (fixing (merge H₀ fun q => (t.lookup q).getD (H q)) (k (merge H₀ (fun q => (t.lookup q).getD (H q)) q))).Spends w n := h H
      simp only [simulate_query, sampling]
      split
      next r =>
        unfold lazyRO
        split
        next a l => exact ih a t fun H => by simpa only [merge, r, l, ite_true, Option.getD_some] using h' H
        next l =>
          refine fun i => ih _ _ fun H => ?_
          generalize BitVec.ofNat m i.val = a
          have := h' fun x => if x = q then a else H x
          have e : (fun x => (t.lookup x).getD (if x = q then a else H x)) = fun x => (List.lookup x ((q, a) :: t)).getD (H x) := by
            funext x
            by_cases e : x = q
            · simp [e, l]
            · rw [lookup_cons_ne e, ite_eq_right e]
          rw [e] at this
          simpa [merge, r] using this
      next r => exact ih _ t fun H => by simpa only [merge, r, Bool.false_eq_true, ite_false] using h' H

theorem streamBudget : StreamBudget := fun D M _ _ _ strong h =>
  ⟨distinguisher_spends h strong, fun A => QLift.shadow_spends.1 (QLift.shadow_distinguisher D M A strong ▸ distinguisher_spends h strong _),
    fun A => (Oracle.samples_distinguisher D M strong A).spends fun H => distinguisher_spends (D := Oracle.world D H) h strong _⟩

open Faest.Quantum.Lift (dequantise) in
theorem slackSuffices : SlackSuffices := fun D M c₀ c strong inj h => by
  have short {D' : Prog Streams Bool} (k : ∀ w, D.Priced M w c₀ c → D'.Spends w (c₀ + c * D.qp)) :
      D'.Spends squared (2 ^ 116) ∨ D'.Spends blocks (2 ^ 58) := h.imp (fun h => (k _ h.1).mono h.2) fun h => (k _ h.1).mono h.2
  refine ⟨fun A => slackAbsorbs _ _ inj (short fun _ h => distinguisher_spends h strong A), fun A => ?_,
    fun A => slackAbsorbs _ _ inj (short fun w h => (streamBudget D M w c₀ c strong h).2.2 A)⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => dequantise D.H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
  simp only [quantumAdvCtr, quantumAdvPerm, QLift.distinguisher_eq D M fun s => (hB s).1]
  exact absorb (qnorm_nonneg _) (prob_nonneg' _) (perm_le inj (short fun _ h => distinguisher_spends h strong B))

theorem ourStreamsArePriced : OurStreamsArePriced := fun D M s masked hq h => by
  refine ⟨⟨by rw [h]; exact (by decide : blocks (2 ^ 26) ≤ 2 ^ 19), fun b nonce _ _ => ?_⟩, by omega⟩
  rw [h]
  generalize masked _ = m
  cases s <;> cases m <;> simp only [streamBits, sessionBits, blocks, ite_true, Bool.false_eq_true, ite_false] <;> omega

end Faest.Rep3.E2E
