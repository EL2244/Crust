import IncrementalProofs.LaggingCover
/-! Honest micro-states, Pi_t is never a waiver, first differing record. -/
open Classical
set_option linter.deprecated false
namespace IncrementalProofs
namespace Sch
variable {Cf Z In Rec : Type} (S : Sch Cf Z In Rec)

/-- what the stack needs of Prove (discharged from the combination rule for answers, the query form and tightness) -/
structure Hon (Wf : ℕ → ℕ → In → Prop) : Prop where
  closed : ∀ J, (S.job J).WfClosed (Wf J)
  top : ∀ J c, Wf J J (S.top J c)
  acc : ∀ J k y, Wf J k y → (S.job J).acc k y ((S.job J).prove k y)
  fin : ∀ J c, S.fin ((S.job J).prove J (S.top J c)) = S.F^[S.L ^ J] c

def ct (z0 : Z) (n : ℕ) : Cf := S.F^[n] (S.ini z0)
/-- the honest record of the job of level j on the steps [k L^j, (k+1) L^j) -/
def hk (z0 : Z) (j k : ℕ) : Rec := (S.job j).prove j (S.top j (S.ct z0 (k * S.L ^ j)))
/-- the honest micro-state: level j tiles [b_(j+1), b_j); job j started at b_j -/
noncomputable def H (z0 : Z) (t i : ℕ) : MS Rec where
  tiles j := (List.range' (S.lo t j) (S.hi t i j - S.lo t j)).map (S.hk z0 j)
  jobs j := if S.act t j then
    (S.job j).honS j (S.top j (S.ct z0 (S.hi t i j * S.L ^ j))) (S.N t i j) else .inl []

variable {S} {Wf : ℕ → ℕ → In → Prop}
theorem out_ct (z0 : Z) : ∀ n, S.out (S.ct z0 n) = S.f^[n] z0
  | 0 => S.out_ini z0
  | n+1 => by
      rw [ct, Function.iterate_succ_apply', S.out_F, Function.iterate_succ_apply', ← out_ct z0 n, ct]

theorem chain (h : S.Hon Wf) (z0 J a) : ∀ n,
    kids ((S.job J).prove J) (fun l => S.top J (S.lastc (S.ct z0 (a * S.L ^ J)) l)) n
      = (List.range' a n).map (S.hk z0 J) ∧
    S.lastc (S.ct z0 (a * S.L ^ J)) ((List.range' a n).map (S.hk z0 J)) = S.ct z0 ((a+n) * S.L ^ J)
  | 0 => ⟨rfl, rfl⟩
  | n+1 => by
      obtain ⟨h1, h2⟩ := chain h z0 J a n
      rw [kids, h1, h2, List.range'_concat, List.map_append]
      refine ⟨by simp [hk], ?_⟩
      simp only [List.map, lastc_snoc, hk, h.fin, ct, one_mul]
      rw [← Function.iterate_add_apply]; congr 1; ring

theorem lo_pw (t i j) : S.lo t j * S.L ^ j = S.hi t i (j+1) * S.L ^ (j+1) := by
  rw [S.lo_eq t i]; ring

theorem cfg_of (h : S.Hon Wf) (z0 t i) (tl : ℕ → List Rec) (j : ℕ)
    (e : ∀ k, j ≤ k → tl k = (S.H z0 t i).tiles k) :
    S.cfg z0 t tl j = S.ct z0 (S.hi t i j * S.L ^ j) := by
  have : ∀ d j, (∀ k, j ≤ k → tl k = (S.H z0 t i).tiles k) → t + 1 - j = d →
      S.above z0 tl j d = S.ct z0 (S.hi t i j * S.L ^ j) := by
    intro d
    induction d with
    | zero => intro j _ hj; rw [S.hi_zero (by omega)]; simp [above, ct]
    | succ d ih =>
      intro j e hj
      rw [above, ih (j+1) (fun k hk => e k (by omega)) (by omega), e j le_rfl, ← lo_pw]
      simp only [H]
      rw [(chain h z0 j _ _).2, Nat.add_sub_cancel' (S.lo_le_hi t i j)]
  exact this _ j e rfl

theorem cnt_le {t j} (i) (ha : S.act t j) : ((S.mid t).take i).count j ≤ S.om j := by
  have := (List.take_sublist i (S.mid t)).count_le j
  rwa [S.count_mid, if_pos ha] at this
theorem N_aux {t j} (ha : S.act t j) : (t % S.L ^ j) * S.om j + S.om j ≤ (S.job j).W j := by
  rw [S.hW j ha.1, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (S.pw_pos j))

/-- honest micro-states are accepted -/
theorem V0_H (h : S.Hon Wf) (z0 t i) : S.V0 z0 t i (S.H z0 t i) := by
  refine ⟨fun j => ⟨by simp [H], fun ha => ?_, fun ha => by simp [H, ha]⟩, ?_⟩
  · simp only [H, if_pos ha]
    apply Job.shapeS_honS
    have := cnt_le (i-1) ha; have := N_aux ha; unfold N; omega
  · rintro J k y r (⟨rfl, hr⟩ | ⟨ha, hr⟩)
    · rw [cfg_of h z0 t i _ _ (fun _ _ => rfl), ← lo_pw] at hr
      simp only [H] at hr
      rw [← (chain h z0 k _ _).1] at hr
      obtain ⟨_, _, rfl, rfl⟩ := reads_kids hr
      exact h.acc _ _ _ (h.top _ _)
    · rw [cfg_of h z0 t i _ _ (fun _ _ => rfl)] at hr
      simp only [H, if_pos ha] at hr
      obtain ⟨h1, rfl⟩ := (S.job J).jrs_honS (h.closed J) (h.top _ _) hr
      exact h.acc _ _ _ h1

/-- the successor of an honest micro-state is the honest micro-state -/
theorem Next_H (h : S.Hon Wf) (z0 t) : ∀ i, i ≤ (S.mid t).length + 1 →
    S.Next z0 t i (S.H z0 t i) = S.H z0 (S.nxt t i).1 (S.nxt t i).2
  | 0, _ => by
      have e : S.nxt t 0 = (t, 1) := by simp [nxt]
      rw [e, Next, cfg_of h z0 t 0 _ _ (fun _ _ => rfl)]
      apply MS.ext <;> funext j
      · by_cases hj : j = 0
        · subst hj
          have := S.lo_le_hi t 0 0
          have e1 : S.hi t 1 0 - S.lo t 0 = (S.hi t 0 0 - S.lo t 0) + 1 := by
            simp [hi] at this ⊢; omega
          simp only [Function.update_self, H, e1, List.range'_concat, List.map_append]
          simp [hk, Nat.add_sub_cancel' this, Job.prove]
        · simp [H, hj, hi]
      · by_cases ha : S.act t j
        · have := ha.1.ne'
          simp [H, ha, hi, this, N]
        · simp [H, ha]
  | i+1, hi' => by
      have hh : ∀ j, S.hi t (i+1+1) j = S.hi t (i+1) j := by intro j; simp [hi]
      by_cases hl : i < (S.mid t).length
      · have e : S.nxt t (i+1) = (t, i+1+1) := by simp [nxt]; omega
        rw [e, Next, List.getElem?_eq_getElem hl]
        have ht := List.take_succ_eq_append_getElem hl
        have hm : (S.mid t)[i] ∈ S.mid t := List.getElem_mem hl
        generalize (S.mid t)[i] = j at *
        have ha : S.act t j := by
          by_contra ha
          have := List.count_pos_iff.2 hm
          rw [S.count_mid, if_neg ha] at this; omega
        simp only
        rw [cfg_of h z0 t (i+1) _ _ (fun _ _ => rfl)]
        apply MS.ext <;> funext k
        · simp [H, hh]
        · by_cases hk : k = j
          · subst hk
            have e1 : S.N t (i+1+1) k = S.N t (i+1) k + 1 := by
              simp only [N, Nat.add_sub_cancel, ht]; simp; omega
            simp only [Function.update_self, H, if_pos ha, hh, e1]
            apply Job.stepS_honS
            have := cnt_le (i+1+1-1) ha; have := N_aux ha
            unfold N at *; omega
          · have e1 : S.N t (i+1+1) k = S.N t (i+1) k := by
              simp only [N, Nat.add_sub_cancel, ht]; simp [List.count_singleton, Ne.symm hk]
            simp [H, hk, hh, e1]
      · have e : S.nxt t (i+1) = (t+1, 0) := by simp [nxt]; omega
        rw [e, Next, List.getElem?_eq_none (by omega)]
        have hN : ∀ j, S.act t j → S.N t (i+1) j = (t % S.L ^ j + 1) * S.om j := by
          intro j ha
          simp only [N, Nat.add_sub_cancel]
          rw [List.take_of_length_le (by omega), S.count_mid, if_pos ha]; ring
        have hmod : ∀ j, (S.L ^ j ∣ t+1 → t % S.L ^ j + 1 = S.L ^ j) ∧
            (¬ S.L ^ j ∣ t+1 → (t+1) % S.L ^ j = t % S.L ^ j + 1) := by
          intro j
          have h1 := Nat.div_add_mod t (S.L ^ j)
          have h2 := Nat.div_add_mod (t+1) (S.L ^ j)
          rw [Nat.succ_div] at h2
          constructor <;> intro hd
          · rw [if_pos hd, Nat.mod_eq_zero_of_dvd hd, mul_add] at h2; omega
          · rw [if_neg hd, add_zero] at h2; omega
        apply MS.ext <;> funext j
        · have h1 := S.hi_move t i j
          have h2 := S.lo_move t j
          have h3 := S.lo_le_hi t (i+1) j
          have e1 : ((S.H z0 t (i+1)).tiles j ++ if S.act t j ∧ S.L ^ j ∣ t+1 then
              done ((S.H z0 t (i+1)).jobs j) else []) =
              (List.range' (S.lo t j) (S.hi (t+1) 0 j - S.lo t j)).map (S.hk z0 j) := by
            by_cases hc : S.act t j ∧ S.L ^ j ∣ t+1
            · rw [if_pos hc] at h1 ⊢
              rw [show S.hi (t+1) 0 j - S.lo t j = (S.hi t (i+1) j - S.lo t j) + 1 by omega]
              simp only [H, if_pos hc.1, hN j hc.1, (hmod j).1 hc.2, Job.honS, S.hW j hc.1.1,
                lt_irrefl, if_false, done, List.range'_concat, List.map_append]
              simp [hk, Nat.add_sub_cancel' h3]
            · rw [if_neg hc] at h1 ⊢
              simp [H, h1]
          simp only [move, e1]
          simp only [H, ← List.map_drop, List.drop_range', h2]
          congr 2
          · simp
          · omega
        · have h1 := S.hi_move t i j
          simp only [move]
          by_cases hc : 0 < j ∧ S.L ^ j ∣ t+1
          · have ha : S.act (t+1) j := ⟨hc.1, Nat.le_of_dvd (by omega) hc.2⟩
            simp [H, hc, ha, N, Nat.mod_eq_zero_of_dvd hc.2, Job.honS, Job.W_pos, Job.hon_zero]
          · rw [if_neg hc]
            by_cases ha : S.act t j
            · have hd : ¬ S.L ^ j ∣ t+1 := fun x => hc ⟨ha.1, x⟩
              have ha' : S.act (t+1) j := ⟨ha.1, ha.2.trans (by omega)⟩
              rw [if_neg (fun x => hd x.2)] at h1
              simp only [H, if_pos ha, if_pos ha', hN j ha, h1]
              simp [N, (hmod j).2 hd]
            · have ha' : ¬ S.act (t+1) j := by
                rintro ⟨a1, a2⟩
                rcases a2.lt_or_eq with a3 | a3
                · exact ha ⟨a1, by omega⟩
                · exact hc ⟨a1, a3 ▸ dvd_rfl⟩
              simp [H, ha, ha']

theorem loop_H (h : S.Hon Wf) (z0 t) : ∀ d i, i + d = (S.mid t).length + 1 →
    S.loop z0 t i (d+1) (S.H z0 t i) = .st (S.H z0 (t+1) 0)
  | 0, i, e => by
      rw [loop, Next_H h z0 t i (by omega), if_pos (V0_H h _ _ _), loop, nxt, if_neg (by omega)]
  | d+1, i, e => by
      rw [loop, Next_H h z0 t i (by omega), if_pos (V0_H h _ _ _), nxt, if_pos (by omega)]
      exact loop_H h z0 t d (i+1) (by omega)

/-- Pi_t is the honest micro-state at index 0 (never a waiver) -/
theorem Pi_eq (h : S.Hon Wf) (z0) : ∀ t, S.Pi z0 t = .st (S.H z0 t 0)
  | 0 => by
      have ha : ∀ j, ¬ S.act 0 j := fun j h => by have := S.pw_pos j; have := h.2; omega
      rw [Pi]; congr 1
      apply MS.ext <;> funext j <;> simp [empty, H, hi, ha]
  | t+1 => by rw [Pi, Pi_eq h z0 t, U]; exact loop_H h z0 t _ 0 (by omega)

theorem tiles_diff (h : S.Hon Wf) {z0 t i} {tl : ℕ → List Rec}
    (hs : ∀ j, (tl j).length = S.hi t i j - S.lo t j)
    (hc : ∀ J c r, Reads (fun l => S.top J (S.lastc (S.cfg z0 t tl (J+1)) l)) (tl J) (S.top J c) r →
      r = (S.job J).prove J (S.top J c)) : tl = (S.H z0 t i).tiles := by
  have : ∀ d k, t + 1 - d ≤ k → tl k = (S.H z0 t i).tiles k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have := hs k
      rw [S.hi_zero (by omega)] at this
      simp only [H]; rw [S.hi_zero (by omega)]
      simpa using this
    | succ d ih =>
      intro k hk
      have e := cfg_of h z0 t i tl (k+1) (fun k' hk' => ih k' (by omega))
      rcases first_diff ((S.job k).prove k)
        (fun l => S.top k (S.lastc (S.cfg z0 t tl (k+1)) l)) (tl k) with e1 | ⟨n, _, r, h1, h2⟩
      · rw [e1, e, ← lo_pw, (chain h z0 k _ _).1, hs k]; rfl
      · exact absurd (hc k _ r h1) h2
  funext k; exact this (t+1) k (by omega)

theorem shape_diff (h : S.Hon Wf) {z0 t i σ} (hs : S.Shape t i σ) : σ = S.H z0 t i ∨
    ∃ J k y r, S.Rd z0 t σ J k y r ∧ Wf J k y ∧ r ≠ (S.job J).prove k y := by
  by_contra hc
  push Not at hc
  have e := tiles_diff (z0 := z0) h (fun j => (hs j).1)
    (fun J c r hr => hc.2 J J _ r (Or.inl ⟨rfl, hr⟩) (h.top _ _))
  refine hc.1 (MS.ext e (funext fun j => ?_))
  by_cases ha : S.act t j
  · rcases (S.job j).diffS (h.closed j) (h.top j (S.cfg z0 t σ.tiles j)) _ ((hs j).2.1 ha)
      with e1 | ⟨k, y, r, h1, h2, h3⟩
    · rw [e1, cfg_of h z0 t i _ _ (fun k _ => congrFun e k)]; simp [H, ha]
    · exact absurd (hc.2 j k y r (Or.inr ⟨ha, h1⟩) h2) h3
  · rw [(hs j).2.2 ha]; simp [H, ha]

/-- the records that V verifies in the micro-state held by π -/
def VRd (S : Sch Cf Z In Rec) (z0 : Z) (t : ℕ) : Pf Rec → ℕ → ℕ → In → Rec → Prop
  | .st σ => S.Rd z0 t σ
  | .waiver t' _ σ => S.Rd z0 t' σ

/-- uniqueness, deterministic core: an accepted (z,π) other than (f^t z0, Pi_t) holds a record that V
verifies on a well-formed input, accepts, and that is not the honest record -/
theorem ivc_unique_core (h : S.Hon Wf) {z0 z t} : ∀ π, S.V z0 z t π → (z, π) ≠ (S.f^[t] z0, S.Pi z0 t) →
    ∃ J k y r, S.VRd z0 t π J k y r ∧ Wf J k y ∧ (S.job J).acc k y r ∧ r ≠ (S.job J).prove k y
  | .st σ, ⟨hv, hz⟩, hne => by
      rcases shape_diff (z0 := z0) h hv.1 with e | ⟨J, k, y, r, h1, h2, h3⟩
      · refine absurd ?_ hne
        rw [Pi_eq h, hz, e, cfg_of h z0 t 0 _ _ (fun _ _ => rfl), out_ct]; simp [hi]
      · exact ⟨J, k, y, r, h1, h2, hv.2 _ _ _ _ h1, h3⟩
  | .waiver t' i σ, ⟨_, hi', hv, hn⟩, _ => by
      rcases shape_diff (z0 := z0) h hv.1 with e | ⟨J, k, y, r, h1, h2, h3⟩
      · rw [e, Next_H h z0 t' i hi'] at hn; exact absurd (V0_H h _ _ _) hn
      · exact ⟨J, k, y, r, h1, h2, hv.2 _ _ _ _ h1, h3⟩

theorem V_Pi (S : Sch Cf Z In Rec) (z0) : ∀ t, S.V z0 (S.f^[t] z0) t (S.Pi z0 t)
  | 0 => S.V_zero z0
  | t+1 => by rw [Function.iterate_succ_apply']; exact S.ivc_complete _ _ _ _ (V_Pi S z0 t)
end Sch
#print axioms Sch.Pi_eq
#print axioms Sch.ivc_unique_core
end IncrementalProofs
