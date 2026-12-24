import Sylvanite.Proof.Math.Final.Basic
/-! A simulated client accepts a deviation at most once in `1/ε` rejections. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model _root_.Sylvanite.Comp Privacy
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim}
  {M : Model Q R}

/-- The hash oracle of a model. -/
noncomputable abbrev _root_.Sylvanite.Final.Model.hash (M : Model Q R) :
    ∀ q, M.σ → PMF (R q × M.σ) := fun q => M.step (.inr q)

variable (X M) in
/-- While the oracle's state is `ok`, a call of the simulated Finalize shows no deviation, or
accepts with probability at most `ε`. `J` holds of all sessions. -/
structure DevHyp (ok : M.σ → Prop) (J : X.St → Prop) (ε : ℝ≥0∞) : Prop where
  back : ∀ q t, ∀ o ∈ (M.step q t).support, ok o.2 → ok t
  start : ∀ k tag l t, ∀ o ∈ ((X.start k tag l).run M.hash t).support, ∀ r ∈ o.1.2, J r.2
  keep : ∀ st r t, ∀ o ∈ ((X.finish st r).run M.hash t).support, J o.1.2
  fin : ∀ st r t, J st → ok t →
    (∀ o ∈ ((X.finish st r).run M.hash t).support, ¬ ∃ d, o.1.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one) ∨
    Pr ((X.finish st r).run M.hash t) (fun o => o.1.1.2.isSome) ≤ ε

abbrev DevClients (X : S.ClientSim) (exact : Bool) := (S.simulated X.marked exact).Clients

def DevFlag {exact} (s : DevClients X exact) : Prop := ∃ a, some a ∈ s.sessions ∧ a.2.2.2 = true

open Classical in
noncomputable def devPot (ok : M.σ → Prop) (ε : ℝ≥0∞) (lim : ℕ) {exact} (s : DevClients X exact × M.σ) :
    ℝ≥0∞ :=
  if ok s.2 then if DevFlag s.1 then 1 else min 1 ((lim - s.1.rejected : ℕ) * ε) else 0

variable {ok : M.σ → Prop} {J : X.St → Prop} {ε : ℝ≥0∞} {lim : ℕ} {exact : Bool}

theorem devPot_le_one (s : DevClients X exact × M.σ) : devPot ok ε lim s ≤ 1 := by
  unfold devPot; split_ifs <;> simp

theorem devPot_mono {s s' : DevClients X exact × M.σ} (h : ok s'.2 → ok s.2) (f : DevFlag s'.1 → DevFlag s.1)
    (r : s.1.rejected ≤ s'.1.rejected) : devPot ok ε lim s' ≤ devPot ok ε lim s := by
  by_cases o' : ok s'.2
  swap; · simp [devPot, o']
  by_cases f0 : DevFlag s.1
  · exact (devPot_le_one _).trans (by simp [devPot, h o', f0])
  · simp only [devPot, o', h o', f0, mt f f0, if_true, if_false]
    gcongr

theorem DevHyp.back_run (h : DevHyp X M ok J ε) {α} (c : Comp Q R α) (t) :
    ∀ o ∈ (c.run M.hash t).support, ok o.2 → ok t :=
  run_inv M.hash (fun u => ok u → ok t) (fun q s i o ho k => i (h.back (.inr q) s o ho k)) c t id

open Classical in
theorem finish_eq {s : DevClients X exact} {j a b st fl} (e : s.sessions[j]? = some (some (a, b, st, fl)))
    (hl : ¬ (lim : ℕ∞) ≤ s.rejected) (resp) :
    ∃ k, (S.simulated X.marked exact).clients lim (.finish j resp) s = X.finish st resp >>= k ∧
      ∀ u σ (h : ∀ q, σ → PMF (R q × σ)) t, ∀ o ∈ ((k u).run h t).support,
        o.1.2.sessions = s.sessions.set j (some (a, b, u.2,
          fl || decide (∃ d, u.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one))) ∧
        o.1.2.rejected = s.rejected + if u.1.2.isSome then 0 else 1 := by
  rw [clients]
  erw [e]
  dsimp only
  rw [if_neg hl]
  refine ⟨_, (bind_assoc _ _ _).trans (bind_map_left ..), ?_⟩
  rintro ⟨⟨l, _ | d⟩, st'⟩ σ h t o ho
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
  · dsimp only at ho
    erw [bind_assoc, run_bind] at ho
    obtain ⟨v, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩

/-- What one call does to the sessions. -/
theorem DevHyp.call (h : DevHyp X M ok J ε) (q) (s : DevClients X exact) (t)
    (hJ : ∀ a, some a ∈ s.sessions → J a.2.2.1) :
    (∀ o ∈ (((S.simulated X.marked exact).clients lim q s).run M.hash t).support,
      ∀ a, some a ∈ o.1.2.sessions → J a.2.2.1) ∧
    Ex (((S.simulated X.marked exact).clients lim q s).run M.hash t)
      (fun o => devPot ok ε lim (o.1.2, o.2)) ≤ devPot ok ε lim (s, t) := by
  have easy : ∀ {q}, (∀ o ∈ (((S.simulated X.marked exact).clients lim q s).run M.hash t).support,
      (∀ a, some a ∈ o.1.2.sessions → some a ∈ s.sessions ∨ (J a.2.2.1 ∧ a.2.2.2 = false)) ∧
      s.rejected ≤ o.1.2.rejected) →
      (∀ o ∈ (((S.simulated X.marked exact).clients lim q s).run M.hash t).support,
        ∀ a, some a ∈ o.1.2.sessions → J a.2.2.1) ∧
      Ex (((S.simulated X.marked exact).clients lim q s).run M.hash t)
        (fun o => devPot ok ε lim (o.1.2, o.2)) ≤ devPot ok ε lim (s, t) := fun e =>
    ⟨fun o ho a ha => ((e o ho).1 a ha).elim (hJ a) And.left,
      ex_le_of_le _ fun o ho => devPot_mono (h.back_run _ t o ho) (fun ⟨a, ha, f⟩ =>
        ⟨a, ((e o ho).1 a ha).resolve_right (by simp [f]), f⟩) (e o ho).2⟩
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩
  · refine easy fun o ho => ?_
    simp only [clients, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨u, -, ho⟩ := ho
    simp at ho; subst ho; exact ⟨fun a ha => .inl ha, le_rfl⟩
  · refine easy fun o ho => ?_
    simp only [clients] at ho
    split_ifs at ho
    · simp only [run_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨u, -, ho⟩ := ho
      simp at ho; subst ho; exact ⟨fun a ha => .inl ha, le_rfl⟩
    · simp at ho; subst ho; exact ⟨fun a ha => .inl ha, le_rfl⟩
  · refine easy fun o ho => ?_
    simp only [clients] at ho
    split at ho
    · simp only [simulated, ClientSim.marked, run_bind, run_map] at ho
      obtain ⟨_, h1, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      obtain ⟨_, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      refine ⟨fun a ha => ?_, le_rfl⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact .inl ha
      · obtain ⟨⟨l, _ | r⟩, t'⟩ := u
        · cases List.mem_singleton.1 ha
        · cases List.mem_singleton.1 ha; exact .inr ⟨h.start _ _ _ _ _ hu r rfl, rfl⟩
    · simp at ho; subst ho
      exact ⟨fun a ha => .inl (by simpa using ha), le_rfl⟩
  · rcases e : s.sessions[j]? with _ | _ | ⟨a, b, st, fl⟩
    · exact easy fun o ho => by
        simp [clients, e] at ho; subst ho; exact ⟨fun a ha => .inl ha, le_rfl⟩
    · exact easy fun o ho => by
        simp [clients, e] at ho; subst ho; exact ⟨fun a ha => .inl ha, le_rfl⟩
    by_cases hl : (lim : ℕ∞) ≤ s.rejected
    · exact easy fun o ho => by
        simp only [clients, e, if_pos hl] at ho
        simp at ho; subst ho; exact ⟨fun a ha => .inl ha, le_rfl⟩
    have mem := List.mem_of_getElem? e
    have lt : s.rejected < lim := by simpa using hl
    classical
    -- the call, after the simulator's verdict `u`
    obtain ⟨K, hK, sK⟩ : ∃ K : ((Leak × Option (List X.Dev)) × X.St) × M.σ → PMF _,
        ((S.simulated X.marked exact).clients lim (.finish j resp) s).run M.hash t
          = ((X.finish st resp).run M.hash t).bind K ∧
        ∀ u, ∀ o ∈ (K u).support, (ok o.2 → ok u.2) ∧
          o.1.2.sessions = s.sessions.set j (some (a, b, u.1.2,
            fl || decide (∃ d, u.1.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one))) ∧
          o.1.2.rejected = s.rejected + if u.1.1.2.isSome then 0 else 1 := by
      obtain ⟨k, hk, sk⟩ := finish_eq (exact := exact) e hl resp
      refine ⟨fun u => (k u.1).run M.hash u.2, by rw [hk, run_bind], fun u o ho =>
        ⟨h.back_run _ _ o ho, sk _ _ _ _ o ho⟩⟩
    have sess : ∀ u ∈ ((X.finish st resp).run M.hash t).support, ∀ o ∈ (K u).support, ∀ c,
        some c ∈ o.1.2.sessions → some c ∈ s.sessions ∨ c = (a, b, u.1.2,
          fl || decide (∃ d, u.1.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one)) := fun u _ o ho c hc => by
      rw [(sK u o ho).2.1] at hc
      exact (List.mem_or_eq_of_mem_set hc).imp id Option.some.inj
    have flag : ∀ u ∈ ((X.finish st resp).run M.hash t).support, ∀ o ∈ (K u).support,
        (¬ ∃ d, u.1.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one) → DevFlag o.1.2 → DevFlag s :=
      fun u hu o ho n ⟨c, hc, f⟩ => by
        rcases sess u hu o ho c hc with m | rfl
        · exact ⟨c, m, f⟩
        · exact ⟨_, mem, by simpa [n] using f⟩
    rw [hK]
    refine ⟨fun o ho c hc => ?_, ?_⟩
    · obtain ⟨u, hu, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      rcases sess u hu o ho c hc with m | rfl
      exacts [hJ c m, h.keep _ _ _ u hu]
    rw [ex_bind]
    by_cases o0 : ok t
    swap
    · refine ex_le_of_le _ fun u hu => ex_le_of_le _ fun o ho => ?_
      simp [devPot, mt (fun k => h.back_run _ _ u hu ((sK u o ho).1 k)) o0]
    by_cases f0 : DevFlag s
    · exact ex_le_of_le _ fun u hu => ex_le_of_le _ fun o ho =>
        (devPot_le_one _).trans (by simp [devPot, o0, f0])
    rcases h.fin st resp t (hJ _ mem) o0 with n | p
    · exact ex_le_of_le _ fun u hu => ex_le_of_le _ fun o ho => devPot_mono (fun _ => o0)
        (flag u hu o ho (n u hu)) (by rw [(sK u o ho).2.2]; exact Nat.le_add_right _ _)
    simp only [devPot, o0, f0, if_true, if_false]
    refine le_min (ex_le_of_le _ fun u hu => ex_le_of_le _ fun o ho => devPot_le_one (o.1.2, o.2)) ?_
    rw [pr_eq_ex] at p
    calc _ ≤ Ex ((X.finish st resp).run M.hash t) fun u =>
          (if u.1.1.2.isSome then 1 else 0) + (lim - s.rejected - 1 : ℕ) * ε :=
          ex_mono _ fun u hu => ex_le_of_le _ fun o ho => by
            by_cases acc : u.1.1.2.isSome
            · rw [if_pos acc]; exact (devPot_le_one (o.1.2, o.2)).trans le_self_add
            · have nf := mt (flag u hu o ho (by rintro ⟨d, e, -⟩; simp [e] at acc)) f0
              rw [if_neg acc, zero_add, if_neg nf, (sK u o ho).2.2, if_neg acc, Nat.sub_add_eq]
              split_ifs <;> simp
      _ ≤ ε + (lim - s.rejected - 1 : ℕ) * ε := by
          rw [ex_add, ex_const]; gcongr
          exact (ex_congr _ fun _ _ => by congr).le.trans p
      _ = _ := by
          obtain ⟨m, hm⟩ : ∃ m, lim - s.rejected = m + 1 := ⟨lim - s.rejected - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel]; push_cast; ring

/-- One `ε` for each rejection allowed, unless the oracle's state goes bad. -/
theorem DevHyp.le (h : DevHyp X M ok J ε) {α} (A : Env M Leak α) {δ : ℝ≥0∞}
    (hδ : ∀ t ∈ M.init.support, Pr ((serve ((S.simulated X.marked exact).clients lim) A {}).run
      M.step t) (fun o => ¬ ok o.2) ≤ δ) : S.devAdv X exact lim A ≤ lim * ε + δ := by
  classical
  refine Pr_bind_le _ _ _ fun t ht => ?_
  rw [Pr_map]
  refine (Pr_mono _ (F := fun o => (DevFlag o.1.2 ∧ ok o.2) ∨ ¬ ok o.2) fun o _ f => by
    by_cases k : ok o.2
    exacts [.inl ⟨f, k⟩, .inr k]).trans ((Pr_or ..).trans (add_le_add ?_ (hδ t ht)))
  rw [serve_eq_drive, run_drive, Pr_map, pr_eq_ex]
  have := run_potential (w := fun _ => 0) (ε := 0) (h := exec fun q s =>
      (hon ((S.simulated X.marked exact).clients lim q s) : M.Prog _)) (devPot ok ε lim)
    (fun s => ∀ a, some a ∈ s.1.sessions → J a.2.2.1) ?_ ?_ (Cost.zero A) ({}, t) (by simp)
  · refine (ex_mono _ fun o _ => ?_).trans (this.trans ?_)
    · split_ifs with c
      · simp [devPot, c.1, c.2]
      · exact zero_le
    · simp only [devPot, mul_zero, add_zero]
      split_ifs with a b
      · obtain ⟨_, b, -⟩ := b; simp at b
      · exact min_le_right _ _
      · exact zero_le
  · rintro (q | q) s i o ho <;> simp only [exec, PMF.mem_support_map_iff] at ho <;>
      obtain ⟨o, ho, rfl⟩ := ho
    · exact i
    · rw [run_hon] at ho; exact (h.call q s.1 s.2 i).1 o ho
  · rintro (q | q) s i <;> simp only [exec, ex_map, mul_zero, add_zero]
    · exact ex_le_of_le _ fun o ho => devPot_mono (h.back _ _ o ho) id le_rfl
    · rw [run_hon]; exact (h.call q s.1 s.2 i).2

end Sylvanite.Final.Scheme
