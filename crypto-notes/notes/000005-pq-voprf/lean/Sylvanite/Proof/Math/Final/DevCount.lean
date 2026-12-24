import Sylvanite.Proof.Math.Final.DevGeneric
/-! The expected number of sessions in which a simulated client accepts a deviation. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model _root_.Sylvanite.Comp Privacy
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim}
  {M : Model Q R}

/-- The simulator that keeps the deviations of the first response that it accepts. -/
@[reducible] def ClientSim.kept (X : S.ClientSim) : S.ClientSim :=
  { X with
    St := X.St × Option (List X.Dev)
    start := fun k t l => Prod.map id (Option.map (Prod.map id (·, none))) <$> X.start k t l
    finish := fun st r => (fun o => (o.1, o.2, st.2.or o.1.2)) <$> X.finish st.1 r }

def OffOne (X : S.ClientSim) (k : Option (List X.Dev)) : Prop := ∃ d, k = some d ∧ ∃ a ∈ d, a ≠ X.one

open Classical in
/-- The number of sessions that accepted a deviation. -/
noncomputable def devMarks (l : List (Option (X.St × Option (List X.Dev)))) : ℕ :=
  l.countP fun x => decide (∃ a, x = some a ∧ OffOne X a.2)

abbrev KeptClients (X : S.ClientSim) := (S.simulated X.kept false).Clients
def kepts {A : Type} (l : List (Option (A × (S.CK × Bytes × List Bytes) × X.St × Option (List X.Dev)))) :=
  l.map (Option.map (·.2.2))

section
variable {A : Type} (l : List (Option (A × (S.CK × Bytes × List Bytes) × X.St × Option (List X.Dev))))
theorem kepts_snoc (y) : kepts (l ++ [y]) = kepts l ++ [y.map (·.2.2)] := by simp [kepts]
theorem kepts_set (j y) : kepts (l.set j (some y)) = (kepts l).set j (some y.2.2) := by
  simp [kepts, List.map_set]
theorem kepts_get {l : List (Option (A × (S.CK × Bytes × List Bytes) × X.St × Option (List X.Dev)))}
    {j : ℕ} {y} (e : l[j]? = some (some y)) : (kepts l)[j]? = some (some y.2.2) := by simp [kepts, e]
end

variable (S X M) in
/-- Marked sessions are rare: for every `a`, the mean of `a` times their number, capped at 1, is at most `ε * a`
for each error allowed, plus `δ`. -/
def CountCore (ε : ℝ≥0∞) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (α : Type) (A : Env M Leak α) (lim : ℕ) qH qL qS qF (a : ℝ≥0∞), EnvBound A qH qL qS qF →
    Ex (M.run (serve ((S.simulated X.kept false).clients lim) A {}))
      (fun o => min 1 (devMarks (kepts o.2.sessions) * a)) ≤ lim * ε * a + δ qH qF

theorem OffOne.or {k d} (h : OffOne X (k.or d)) : OffOne X k ∨ OffOne X d := by
  cases k
  exacts [.inr h, .inl h]

theorem marks_set {l : List (Option (X.St × Option (List X.Dev)))} {j x} (e : l[j]? = some (some x)) (y) :
    devMarks (l.set j (some y)) ≤ devMarks l + 1 ∧ ((OffOne X y.2 → OffOne X x.2) → devMarks (l.set j (some y)) ≤ devMarks l) ∧
      ((OffOne X x.2 → OffOne X y.2) → devMarks l ≤ devMarks (l.set j (some y))) := by
  classical
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 e
  have p : OffOne X x.2 → 0 < devMarks l := fun c =>
    List.countP_pos_iff.2 ⟨_, e ▸ List.getElem_mem h, by simpa using c⟩
  simp only [devMarks, List.countP_set h, e] at p ⊢
  have q : ∀ z : X.St × Option (List X.Dev), (∃ a, some z = some a ∧ OffOne X a.2) ↔ OffOne X z.2 :=
    fun z => ⟨fun ⟨_, e, c⟩ => by cases e; exact c, fun c => ⟨z, rfl, c⟩⟩
  simp only [q]
  generalize List.countP _ l = n at p ⊢
  by_cases a : OffOne X x.2 <;> by_cases b : OffOne X y.2 <;>
    simp only [a, b, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, forall_const,
      false_imp_iff, true_and, and_true] at p ⊢ <;> omega

theorem marks_snoc (l : List (Option (X.St × Option (List X.Dev)))) {y} (h : ∀ a, y = some a → a.2 = none) :
    devMarks (l ++ [y]) = devMarks l := by
  have : ¬ ∃ a, y = some a ∧ OffOne X a.2 := fun ⟨a, e, _, c, _⟩ => by simp [h a e] at c
  simp only [devMarks, List.countP_append, List.countP_singleton, this]; simp

open Classical in
noncomputable def cntPot (ok : M.σ → Prop) (ε : ℝ≥0∞) (lim : ℕ) (s : KeptClients X × M.σ) : ℝ≥0∞ :=
  if ok s.2 then devMarks (kepts s.1.sessions) + (lim - s.1.rejected : ℕ) * ε else 0

variable {ok : M.σ → Prop} {J : X.St → Prop} {ε ε' : ℝ≥0∞} {lim : ℕ}

theorem cntPot_mono {s s' : KeptClients X × M.σ} (h : ok s'.2 → ok s.2)
    (f : devMarks (kepts s'.1.sessions) ≤ devMarks (kepts s.1.sessions)) (r : s.1.rejected ≤ s'.1.rejected) :
    cntPot ok ε lim s' ≤ cntPot ok ε lim s := by
  by_cases o' : ok s'.2
  · simp only [cntPot, o', h o', if_true]; gcongr
  · simp [cntPot, o']

theorem finish_kept {s : KeptClients X} {j a b st k} (e : s.sessions[j]? = some (some (a, b, st, k)))
    (hl : ¬ (lim : ℕ∞) ≤ s.rejected) (resp) :
    ∃ c, (S.simulated X.kept false).clients lim (.finish j resp) s = X.finish st resp >>= c ∧
      ∀ u σ (h : ∀ q, σ → PMF (R q × σ)) t, ∀ o ∈ ((c u).run h t).support,
        o.1.2.sessions = s.sessions.set j (some (a, b, u.2, k.or u.1.2)) ∧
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

theorem DevHyp.callK (h : DevHyp X M ok J ε) (hε : ε * (1 + ε') ≤ ε') (q) (s : KeptClients X) (t)
    (hJ : ∀ a, some a ∈ s.sessions → J a.2.2.1) :
    (∀ o ∈ (((S.simulated X.kept false).clients lim q s).run M.hash t).support,
      ∀ a, some a ∈ o.1.2.sessions → J a.2.2.1) ∧
    Ex (((S.simulated X.kept false).clients lim q s).run M.hash t)
      (fun o => cntPot ok ε' lim (o.1.2, o.2)) ≤ cntPot ok ε' lim (s, t) := by
  have easy : ∀ {q}, (∀ o ∈ (((S.simulated X.kept false).clients lim q s).run M.hash t).support,
      (o.1.2.sessions = s.sessions ∨ ∃ y, o.1.2.sessions = s.sessions ++ [y] ∧
        ∀ a, y = some a → J a.2.2.1 ∧ a.2.2.2 = none) ∧ s.rejected ≤ o.1.2.rejected) →
      (∀ o ∈ (((S.simulated X.kept false).clients lim q s).run M.hash t).support,
        ∀ a, some a ∈ o.1.2.sessions → J a.2.2.1) ∧
      Ex (((S.simulated X.kept false).clients lim q s).run M.hash t)
        (fun o => cntPot ok ε' lim (o.1.2, o.2)) ≤ cntPot ok ε' lim (s, t) := fun e =>
    ⟨fun o ho a ha => by
      rcases (e o ho).1 with x | ⟨y, x, z⟩ <;> rw [x] at ha
      · exact hJ a ha
      · exact (List.mem_append.1 ha).elim (hJ a) fun m => (z a (List.mem_singleton.1 m).symm).1,
    ex_le_of_le _ fun o ho => cntPot_mono (h.back_run _ t o ho) (by
      rcases (e o ho).1 with x | ⟨y, x, z⟩ <;> dsimp only <;> rw [x]
      refine (congrArg devMarks (kepts_snoc _ y)).trans_le (marks_snoc _ fun a ha => ?_).le
      obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact (z b rfl).2) (e o ho).2⟩
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩
  · refine easy fun o ho => ?_
    simp only [clients, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨u, -, ho⟩ := ho
    simp at ho; subst ho; exact ⟨.inl rfl, le_rfl⟩
  · refine easy fun o ho => ?_
    simp only [clients] at ho
    split_ifs at ho
    · simp only [run_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨u, -, ho⟩ := ho
      simp at ho; subst ho; exact ⟨.inl rfl, le_rfl⟩
    · simp at ho; subst ho; exact ⟨.inl rfl, le_rfl⟩
  · refine easy fun o ho => ?_
    simp only [clients] at ho
    split at ho
    · simp only [simulated, ClientSim.kept, run_bind, run_map] at ho
      obtain ⟨_, h1, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      obtain ⟨_, h2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      refine ⟨.inr ⟨_, rfl, fun a ha => ?_⟩, le_rfl⟩
      obtain ⟨⟨l, _ | r⟩, t'⟩ := u
      · cases ha
      · cases ha; exact ⟨h.start _ _ _ _ _ hu r rfl, rfl⟩
    · simp at ho; subst ho
      exact ⟨.inr ⟨none, rfl, by simp⟩, le_rfl⟩
  · rcases e : s.sessions[j]? with _ | _ | ⟨a, b, st, k⟩
    · exact easy fun o ho => by simp [clients, e] at ho; subst ho; exact ⟨.inl rfl, le_rfl⟩
    · exact easy fun o ho => by simp [clients, e] at ho; subst ho; exact ⟨.inl rfl, le_rfl⟩
    by_cases hl : (lim : ℕ∞) ≤ s.rejected
    · exact easy fun o ho => by
        simp only [clients, e, if_pos hl] at ho
        simp at ho; subst ho; exact ⟨.inl rfl, le_rfl⟩
    have mem := List.mem_of_getElem? e
    have lt : s.rejected < lim := by simpa using hl
    classical
    obtain ⟨c, hc, sc⟩ := finish_kept e hl resp
    rw [hc, run_bind]
    have ms : ∀ u : ((Leak × Option (List X.Dev)) × X.St) × M.σ, ∀ o ∈ ((c u.1).run M.hash u.2).support,
        devMarks (kepts o.1.2.sessions) ≤ devMarks (kepts s.sessions) + 1 ∧
        (¬ OffOne X u.1.1.2 → devMarks (kepts o.1.2.sessions) ≤ devMarks (kepts s.sessions)) := fun u o ho => by
      have := marks_set (l := kepts s.sessions) (j := j) (x := (st, k)) (kepts_get e)
        (u.1.2, k.or u.1.1.2)
      rw [(sc _ _ _ _ o ho).1]
      erw [kepts_set]
      exact ⟨this.1, fun n => this.2.1 fun x => x.or.resolve_right n⟩
    refine ⟨fun o ho x hx => ?_, ?_⟩
    · obtain ⟨u, hu, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      rw [(sc _ _ _ _ o ho).1] at hx
      rcases List.mem_or_eq_of_mem_set hx with m | m
      · exact hJ x m
      · cases m; exact h.keep _ _ _ u hu
    rw [ex_bind]
    by_cases o0 : ok t
    swap
    · refine ex_le_of_le _ fun u hu => ex_le_of_le _ fun o ho => ?_
      simp [cntPot, mt (fun k => h.back_run _ _ u hu (h.back_run _ _ o ho k)) o0]
    rcases h.fin st resp t (hJ _ mem) o0 with n | p
    · exact ex_le_of_le _ fun u hu => ex_le_of_le _ fun o ho => cntPot_mono (fun _ => o0)
        ((ms u o ho).2 (n u hu)) (by rw [(sc _ _ _ _ o ho).2]; exact Nat.le_add_right _ _)
    obtain ⟨n, hn⟩ : ∃ n, lim - s.rejected = n + 1 := ⟨lim - s.rejected - 1, by omega⟩
    rw [pr_eq_ex] at p
    calc _ ≤ Ex ((X.finish st resp).run M.hash t) fun u =>
          (if u.1.1.2.isSome then 1 else 0) * (1 + ε') + (devMarks (kepts s.sessions) + n * ε') :=
          ex_mono _ fun u hu => ex_le_of_le _ fun o ho => by
            have r := (sc _ _ _ _ o ho).2
            unfold cntPot
            split_ifs with _ acc
            · rw [if_pos acc] at r
              dsimp only
              rw [r, add_zero, hn]
              refine (add_le_add (Nat.cast_le.2 (ms u o ho).1) le_rfl).trans (le_of_eq ?_)
              push_cast; ring
            · rw [if_neg acc] at r
              dsimp only
              rw [r, zero_mul, zero_add, show lim - (s.rejected + 1) = n by omega]
              gcongr
              exact (ms u o ho).2 (by rintro ⟨d, e, -⟩; simp [e] at acc)
            all_goals exact zero_le
      _ ≤ ε * (1 + ε') + (devMarks (kepts s.sessions) + n * ε') := by
          rw [ex_add, ex_const, ex_mul_const]; gcongr
          exact (ex_congr _ fun _ _ => by congr).le.trans p
      _ ≤ _ := by
          simp only [cntPot, o0, if_true, hn]
          refine (add_le_add hε le_rfl).trans (le_of_eq ?_)
          push_cast; ring

theorem DevHyp.count (h : DevHyp X M ok J ε) (hε : ε * (1 + ε') ≤ ε') {α} (A : Env M Leak α) {δ : ℝ≥0∞}
    (hδ : ∀ t ∈ M.init.support, Pr ((serve ((S.simulated X.kept false).clients lim) A {}).run
      M.step t) (fun o => ¬ ok o.2) ≤ δ) (a : ℝ≥0∞) :
    Ex (M.run (serve ((S.simulated X.kept false).clients lim) A {}))
      (fun o => min 1 (devMarks (kepts o.2.sessions) * a)) ≤ lim * ε' * a + δ := by
  classical
  rw [Model.run, ex_bind]
  refine ex_le_of_le _ fun t ht => ?_
  rw [ex_map]
  refine (ex_mono _ (g := fun o => cntPot ok ε' lim (o.1.2, o.2) * a + if ¬ ok o.2 then 1 else 0)
    fun o _ => ?_).trans ?_
  · by_cases k : ok o.2 <;> simp only [cntPot, k, if_true, if_false, not_true, not_false_iff, add_zero]
    · exact (min_le_right ..).trans (by gcongr; exact le_self_add)
    · exact (min_le_left ..).trans le_add_self
  rw [ex_add, ex_mul_const]
  refine add_le_add (mul_le_mul_left ?_ _) (le_trans (le_of_eq ?_) (hδ t ht))
  swap; · rw [pr_eq_ex]; exact ex_congr _ fun _ _ => by congr
  rw [serve_eq_drive, run_drive, ex_map]
  have := run_potential (w := fun _ => 0) (ε := 0) (h := exec fun q s =>
      (hon ((S.simulated X.kept false).clients lim q s) : M.Prog _)) (cntPot ok ε' lim)
    (fun s => ∀ a, some a ∈ s.1.sessions → J a.2.2.1) ?_ ?_ (Cost.zero A) ({}, t) (by simp)
  · refine this.trans ?_
    simp only [cntPot, mul_zero, add_zero]
    split_ifs
    · exact le_of_eq (by erw [show devMarks (kepts (X := X) (A := Bytes × Bytes × List Bytes) []) = 0 from rfl]; simp)
    · exact zero_le
  · rintro (q | q) s i o ho <;> simp only [exec, PMF.mem_support_map_iff] at ho <;>
      obtain ⟨o, ho, rfl⟩ := ho
    · exact i
    · rw [run_hon] at ho; exact (h.callK hε q s.1 s.2 i).1 o ho
  · rintro (q | q) s i <;> simp only [exec, ex_map, mul_zero, add_zero]
    · exact ex_le_of_le _ fun o ho => cntPot_mono (h.back _ _ o ho) le_rfl le_rfl
    · rw [run_hon]; exact (h.callK hε q s.1 s.2 i).2

end Sylvanite.Final.Scheme
