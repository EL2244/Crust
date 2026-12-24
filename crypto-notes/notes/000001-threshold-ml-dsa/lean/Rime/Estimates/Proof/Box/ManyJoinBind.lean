import Rime.Estimates.Proof.Box.ManyJoinRel
open Common Rime.Estimates.Rest.Core.Join
noncomputable section
namespace Rime.Estimates.Rest.Core.Many
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Rest.Core.Join Finset
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {tries : ℕ} (G : Bytes → Out)
abbrev fr (W : World ρ.n) (tries : ℕ) : Frame := ⟨ρ.t, ρ.hidden, W.qS * ρ.K, tries, ρ.dist, ρ.family, {ρ.V}, rowM ρ⟩
def Keeps (C' : PieceSet (Masked.setting ρ W)) (tries : ℕ) (G : Bytes → Out) (x : Sums.Call ρ W) : Prop :=
  ∀ (s : State ρ W (Content ρ W)) (k : Relay ρ W) (t : Core.State) (F : x.Reply × State ρ W (Content ρ W) → ℝ≥0∞)
    (F' : x.Reply × Relay ρ W × Core.State → ℝ≥0∞), Rel C' s (k, t) → (∀ r s', s'.lost = true → F (r, s') = 0) →
    (∀ r s' t', Rel C' s' t' → F (r, s') ≤ F' (r, t')) → mean (fixed (V := fun _ => Out) G (staged C' .peeled x s)) F ≤
      mean (lawWith (Join.ext (Join.box (fr W tries) G)) ((toIdeal C').host x k) t) fun r => F' (r.1.1, r.1.2, r.2)
theorem keeps_bind (ht : 1 ≤ ρ.t) (hC : W.C ⊆ C'.1) {φ : Figures} {y top} (H : φ.HoldsFlags ρ y top) (m i off) :
    Keeps C' tries G (.bind m i off) := by
  intro s k t F F' h dead le
  simp only [toIdeal, staged]
  rcases e : s.contents[m]? with _ | c
  · have : k.contents[m]? = none := by
      have hn : k.contents.length = _ := h.len
      rw [List.getElem?_eq_none_iff] at e ⊢; omega
    rcases s.img with _ | img <;> simp only [this, fixed_pure, lawWith_pure, mean_pure'] <;> exact le _ _ _ h
  obtain ⟨c', n, e', same, -⟩ := h.each m c e
  have e'' : k.contents[m]? = some (c', n) := e'
  have wi : c'.w i = none ↔ c.w i = none := by rw [← Option.not_isSome_iff_eq_none, same.bound, Option.not_isSome_iff_eq_none]
  simp only [e'', same.honest, wi, h.live]
  by_cases hi : i ∈ c.honest ∧ c.w i = none
  swap
  · rcases s.img with _ | img <;> simp only [hi, and_false, if_false, fixed_pure, lawWith_pure, mean_pure'] <;> exact le _ _ _ h
  have hm := (List.getElem?_eq_some_iff.1 e).1
  have full := h.full (List.ne_nil_of_length_pos (by omega))
  rcases hg : s.img with _ | img
  · have := full i (mem_sdiff.1 hi.1).2; rw [h.had hg] at this; cases this
  have np : c.plan = none := by
    rw [← Option.not_isSome_iff_eq_none]; intro z; have := same.full z i hi.1; rw [hi.2] at this; cases this
  have np' : c'.plan = none := by rw [← Option.not_isSome_iff_eq_none, same.plan, np]; simp
  have yes (w : Fin ρ.K → Vec 6 Fq) : (∀ j ∈ Content.honest { c with w := update c.w i (some w) }, (update c.w i (some w) j).isSome) ↔
      ∀ j ∈ c.honest.erase i, (c.w j).isSome := by
    refine ⟨fun a j hj => by simpa [update_of_ne (ne_of_mem_erase hj)] using a j (mem_of_mem_erase hj), fun a j hj => ?_⟩
    by_cases z : j = i
    · simp [z]
    · rw [update_of_ne z]; exact a j (mem_erase.2 ⟨z, hj⟩)
  have bound (w w' : Fin ρ.K → Vec 6 Fq) (j) : (update c.w i (some w') j).isSome = (update c.w i (some w) j).isSome := by
    by_cases z : j = i <;> simp [z]
  have member (w : Fin ρ.K → Vec 6 Fq) (j) (a : (update c.w i (some w) j).isSome) : j ∈ c.honest := by
    by_cases z : j = i
    · exact z ▸ hi.1
    · rw [update_of_ne z] at a; exact same.member j a
  simp only [hi, Bool.false_eq_true, not_false_eq_true, and_self, if_true, reduceCtorEq, if_false, fixed_bind, fixed_sample, mean_bind,
    yes, same.spoilt]
  rw [same.mu, same.honest, same.rest, same.early np, same.S, same.signed]
  by_cases z : ¬ c.spoilt ∧ ∀ j ∈ c.honest.erase i, (c.w j).isSome
  · have hA : t.A = s.k.A := h.A
    have hs : t.set = s.set := h.set
    have hV : ρ.V ≠ 0 := fun v => by have := H.above.1; simp [rowM, Row.Z, v] at this
    have hh : 1 ≤ #c.honest := card_pos.2 ⟨i, hi.1⟩
    simp only [if_pos z, fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure', Join.lawWith_bind, lawWith_pure]
    rw [draws_plain (F := fr W tries) G _ (fun m => by exact ⟨rfl, hh, le_rfl⟩) h.g (h.dealt.trans (by rw [hg]; rfl)) h.lost (by
      have : t.atts.length = _ := h.count
      have lt : s.contents.countP (·.plan.isSome) < s.contents.length :=
        (List.countP_le_length.lt_or_eq).resolve_right fun a => by
          have := List.countP_eq_length.1 a c (List.mem_of_getElem? e); simp [np] at this
      change t.atts.length + ρ.K ≤ W.qS * ρ.K
      rw [this, ← add_one_mul]; exact Nat.mul_le_mul_right _ (lt.trans_le h.cap)), mean_map, hA, hs]
    refine le_of_eq_of_le (Eq.trans (congrArg _ (funext fun w => congrArg _ (funext fun o => congrArg (mean · _) (congrArg _ (funext fun k => ?_)))))
      (mean_completion (F := fr W tries) (g := s.k.g) (A := s.k.A) (star := Common.image s.k.A s.k.s) (key := ∑ C, img C) (fun j => ⟨c.mu, off j, #c.honest, ρ.V, ρ.L, rowM ρ, rest C' c k.shares, 0,
        ∑ j' ∈ c.honest.erase i, (c.w j').elim 0 (· j)⟩) _)) (mean_mono _ fun d hd => le _ _ _ ?_)
    · change (pickOn _ _ _ _ _ _).elim _ _ = planOf _ _ _ _ _ (pickOn _ _ _ _ (cellsAt _ _ _ _ _) _)
      generalize pickOn _ _ _ _ _ _ = p
      rcases p with _ | p
      · rfl
      refine planLaw_peeled (F := fr W tries) hV H.weights.2 s.k.s p hh _ _ _ _ _ _ _ ?_ ?_
      · rw [h.shares]; exact sum_shares ht hC H.weights.1 s.k.s c fun j hj => full j (mem_sdiff.1 hj).2
      · refine (sum_member c fun j => (update c.w i (some w) j).elim 0 (· k)).trans ?_
        rw [← add_sum_erase _ _ hi.1, update_self]
        exact congrArg _ (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
    · have none : c.signed = ∅ := same.clean (by simpa using z.1) np
      have b := h.change (set := s.set.puts (fun j => points c.mu (cellsAt s.k.A ρ.t ρ.hidden (off j) (d j).w)) fun j => (d j).o)
        (d := { c with w := update c.w i (some fun j => (d j).w), plan := some fun j => (d j).plan ρ.L (rest C' c k.shares) })
        (d' := ⟨c.S, c.mu, update c.w i (some 0), some fun j => ((d j).pick, [], Option.none), c.spoilt, c.signed⟩) (n' := k.next)
        (l := t.atts ++ List.ofFn fun j => (d j).att c.mu) e e'
        ⟨rfl, rfl, rfl, rfl, bound _ _, nofun, rfl, member _, same.signers, fun _ => (yes _).2 z.2, nofun⟩ (by simp [np])
        (by simp [np]) (fun _ _ => h.next) (fun j hj _ => List.getElem?_append_left hj) fun p hp j => by
          obtain rfl := Option.some.inj hp
          have q := drawLaw_support (each_support hd j)
          refine ⟨(d j).att c.mu, ?_, rfl, rfl, q.1, q.2, rfl, rfl, fun _ => by simp [Drawn.att, none]⟩
          rw [show k.next = t.atts.length from h.next, List.getElem?_append_right (by omega)]; simp
      exact { b with
        live := rfl, A := rfl, dealt := hg ▸ h.dealt, dealt' := hg ▸ h.dealt', had := nofun, next := by simpa using h.next }
  · simp only [if_neg z, fixed_pure, mean_pure', Join.lawWith_map, lawWith_sample, mean_map, each_unif]
    refine mean_mono _ fun w _ => le _ _ _ ?_
    have b := h.change (set := s.set) (d := { c with w := update c.w i (some w) })
      (d' := ⟨c.S, c.mu, update c.w i (some w), c'.plan, c.spoilt, c.signed⟩) (n' := 0) (l := t.atts) e e'
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, same.picks, member _, same.signers, by simp [np], same.clean⟩ (by simp [np])
      (by simp [np]) (by simp [np]) (fun _ _ _ => rfl) (by simp [np])
    exact { b with
      live := rfl, dealt := hg ▸ h.dealt, dealt' := hg ▸ h.dealt', had := nofun, next := h.next, set := h.set }
end Rime.Estimates.Rest.Core.Many
