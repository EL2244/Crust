import MoulinHelped.Proof.Packed.FindAny
import MoulinHelped.Proof.Packed.FindClean
open Moulin.Engine MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
variable {G : Setup} {t : Task G} {h : RoundLog G} {w : Party G → Response G}

theorem batch_plain (hb : t.Batch) (hk : t.slots = 0) : ∃ S key K v T, t = .batch S key ⟨K, 0, v, T⟩ := by
  obtain ⟨-, S, key, ⟨K, k, v, T⟩, rfl⟩ := hb
  obtain rfl : k = 0 := hk
  exact ⟨S, key, K, v, T, rfl⟩
theorem batch_tries (hb : t.Batch) : 0 < t.attempts := by
  obtain ⟨ok, S, key, ⟨K, k, v, T⟩, rfl⟩ := hb
  exact lt_of_lt_of_le (by norm_num) ok.2.2.2.1

theorem clean_badOf (planned : Planned) (hG : G.Ok) (hb : t.Batch) (hc : h.Clean t w) (hf : Made t h) (haud : Drawn' t h)
    (hl : 3 ≤ h.rounds.length) {i : Party G} (hi : i ∈ t.holders) (hfail : (t.plan.party t i).after h.gots = .fail ∨
      ∃ l y, h.rounds = l ++ [y] ∧ l.length = 2 ∧ ¬ RoundLog.SquaresOk t { h with rounds := l } y.1) :
    BadOf t (totalsOf t (h.shownOwn t w)) := by
  by_cases hk : t.slots = 0
  · simp only [BadOf, totalsOf, hk, if_true]
    rcases hfail with e | ⟨l, y, -, -, bad⟩
    · refine clean_bad planned hG hb.1 (batch_tries hb) hk hc hf (fun y hy => ?_) (by omega) (t.holders_subset hi) e
      rw [← Task.cands_plain hk, ← Task.audits_plain hk]
      exact haud y hy
    · exact absurd (fun g _ s hs => absurd hs (by omega)) bad
  · simp only [BadOf, totalsOf, hk, if_false]
    exact clean_unlucky ⟨hG, hb.1, hk⟩ hc hf haud (by omega) hi hfail

theorem clean_audit (hG : G.Ok) (hb : t.Batch) (h : RoundLog G) (b : Party G → Message G) (v' : View G)
    (hc : RoundLog.Clean t { h with rounds := h.rounds ++ [(b, v')] } w) (hf : Made t { h with rounds := h.rounds ++ [(b, v')] })
    (haud : Drawn' t h) (hlen : h.rounds.length = 3) (hfail : ¬ (h.audit t (h.rounds[2]?.elim {} (·.2.broadcast)) b).2) :
    ∃ g < 40, ¬ RowOk t (rowSum t (h.rounds[2]?.elim {} (·.2.broadcast))
      (residues t (RoundLog.shownOwn t { h with rounds := h.rounds ++ [(b, v')] } w)) g) := by
  by_cases hk : t.slots = 0
  · obtain ⟨S, key, K, v, T₀, rfl⟩ := batch_plain hb hk
    refine clean_audit_plain hG S key K v hb.1 h b v' hc hf (fun y hy => ?_) hlen hfail
    have := haud y hy
    rwa [Task.cands_plain hk, Task.audits_plain hk] at this
  have ok : Ok t := ⟨hG, hb.1, hk⟩
  set h' : RoundLog G := { h with rounds := h.rounds ++ [(b, v')] } with hh'
  obtain ⟨y, hy⟩ : ∃ y, h.rounds[2]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have e2 : h'.rounds[2]? = some y := (List.getElem?_append_left (by omega)).trans hy
  have e3 : h'.rounds[3]? = some (b, v') := by rw [hh', ← hlen]; exact List.getElem?_concat_length
  have T := clean_true ok hc hf (N := 2) le_rfl (by simp [hh', hlen]) fun a => absurd a (by omega)
  rw [hy] at hfail ⊢
  refine auditAny G t _ h y.2.broadcast b hG hb.1 (batch_tries hb) (fun i hi j hj => T.keys i (mem_old_of_rounder hi) j (mem_old_of_rounder hj))
    (cx_fit ok T le_rfl) (haud y hy).1 (haud y hy).2 ⟨y, hy, fun i hi => ?_⟩ (fun i hi => ?_) hfail
  · rw [clean_said ok hc (by omega) e2 (mem_old_of_rounder hi)]; rfl
  · have := clean_said ok hc (by omega) e3 (t.holders_subset hi)
    rw [show b i = _ from this, ← replyAt_eq e2]
    exact ⟨rfl, rfl⟩

theorem share_sameDeal (hG : G.Ok) (hb : t.Batch) {j : Party G} (hj : j ∈ t.rounders) {o o' : PartyState G}
    (hk : ∀ j' ∈ t.parties.erase j, o.streams j' = o'.streams j') (hh : t.receives 1 0 o.received = t.receives 1 0 o'.received) :
    ∀ n < 2816 * t.candidates, t.plan.additiveShare t j o n = t.plan.additiveShare t j o' n := by
  intro n hn
  have hnew : t.receivers = ∅ := by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
  have hpad : padOver j t.rounders o.streams .rounding = padOver j t.rounders o'.streams .rounding := by
    unfold padOver
    rw [if_pos hj, if_pos hj]
    exact Finset.sum_congr rfl fun j' hj' => by
      rw [hk j' (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj').1, mem_old_of_rounder (Finset.mem_erase.1 hj').2⟩)]
  have hcx : (t.plan.nonceMask t j o n).1 = (t.plan.nonceMask t j o' n).1 := by
    by_cases h0 : t.slots = 0
    · have hD : j ∈ t.dealers := List.mem_toFinset.1 ((rounders_facts hG hb.1 hnew).1 hj)
      have hcurve : o.curve t j true = o'.curve t j true := by
        funext x
        unfold PartyState.curve through
        refine Finset.sum_congr rfl fun j' hj' => ?_
        have h1 : j' ∈ t.dealtTo true := List.mem_toFinset.1 (seeded_subset hG hb.1 true hD hj')
        have h2 : j' ≠ j := fun e => not_mem_seeded hG hb.1 true (.inl rfl) hD (List.mem_toFinset.1 (e ▸ hj'))
        simp only [hk j' (Finset.mem_erase.2 ⟨h2, ((seats_facts hG hb.1 hnew).2.2.2.2 true).2.2.2.1 j' h1⟩)]
      simp only [Task.hands_plain h0, if_true] at hh
      rw [Plan.cx_plain h0, Plan.cx_plain h0, Plan.points, Plan.points]
      split_ifs
      · unfold Plan.outputs
        congr 2
        funext x
        refine Finset.sum_congr rfl fun j' hj' => ?_
        by_cases e : j' = j
        · simp only [if_pos e, hcurve]
        · simp only [if_neg e, hh, hk j' (Finset.mem_erase.2 ⟨e, dealers_old t j' (List.mem_toFinset.1 hj')⟩)]
      · rfl
    · have ok : Ok t := ⟨hG, hb.1, h0⟩
      have F := ok.facts
      have hc : 0 < polysPerUnit t := by have := F.c_pos; omega
      have a : polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t < polysPerUnit t * (11 * t.candidates) := split_lt (Nat.mod_lt _ hc) (by omega)
      have b : n % 256 / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul hc).2 (by have := F.c_k.1; rw [mul_comm]; omega)
      have lt := F.tieAt_lt (n := polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) (by linarith) b
      rw [Plan.cx_packed h0, Plan.cx_packed h0]
      simp only [nonceMask]
      generalize tieAt t _ _ = x at lt
      have lt' : x < (count t true).1 := by simp only [count, if_true]; omega
      have e2 := congrFun (congrFun (congrFun hh true) j) x
      rw [hands_one h0 _ _ _ _ lt', hands_one h0 _ _ _ _ lt'] at e2
      have poly : Packed.poly t j o true = Packed.poly t j o' true := by
        funext y g
        unfold Packed.poly through
        refine Finset.sum_congr rfl fun i hi => ?_
        have m := Finset.mem_erase.1 (Finset.mem_sdiff.1 hi).1
        simp only [hk i (Finset.mem_erase.2 ⟨m.1, seats_sub true m.2⟩)]
      have out : (outputs t fun i => if i = j then Packed.poly t j o true (G.point j) else nth ((o.streams i).2 (.point true))) =
          outputs t fun i => if i = j then Packed.poly t j o' true (G.point j) else nth ((o'.streams i).2 (.point true)) := by
        funext y
        unfold outputs
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases e : i = j
        · simp only [if_pos e, poly]
        · simp only [if_neg e, hk i (Finset.mem_erase.2 ⟨e, hi⟩)]
      unfold points
      split_ifs
      · simp only [MoulinMajority.cut, Pi.add_apply, e2, out]
      · rfl
  simp only [Plan.additiveShare, Plan.weightedMask, hpad, Prod.fst_add, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, hcx]

end MoulinHelped.Find
