import Sylvanite.Proof.Math.Quantum.ExpSrv
/-! Classical reads in the two searches. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type}
  (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (g : (C.suite N).SymQ → (C.suite N).P.F)
  (τ : ∀ x, EntR (C.suite N) u x) (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q)
  (Hr : ∀ q, T.β.SideR q) (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (i : Fin u) (two : Bool)

variable {La : Log E.T E.TD} {Lb : Log (HC (C.suite N) u) (RC (C.suite N) u)}
  {L : Log (In E u) (InR E u)}

noncomputable abbrev fx (s : St (C.suite N) u) := fixd (RR := RR C N) K (outsOf τ) (etaOf τ) (Shown G s)

theorem krel_eask (s q) (h : Quantum.Both La Lb L) :
    KRel (un T E K) (fun o o' => o.1 = o'.1.getD (H (.inl q)) ∧ (o'.1 ≠ none → ∀ x, q ≠ .expA x) ∧
      Quantum.Both La o.2 o'.2.1) ((eask K (fx K G τ s) (.inl q)).sim (eT (M := M) T E K g H) Lb)
      ((givenM T E K G s q).sim (kS T E g τ Hc H Hr) (L, ())) := by
  have p : ∀ q, (∀ a b c d e, q ≠ .hc a b c d e) → ¬ isH2 q →
      eask (M := regX T E M) K (fx K G τ s) (.inl q) =
        (fx K G τ s (.inl q)).elim (ecall K (.inr (.inl (.inl q)))) pure →
      given K G s τ (fun _ => Classical.arbitrary _) q = fx K G τ s (.inl q) →
      KRel (un T E K) (fun o o' => o.1 = o'.1.getD (H (.inl q)) ∧ (o'.1 ≠ none → ∀ x, q ≠ .expA x) ∧
      Quantum.Both La o.2 o'.2.1) ((eask K (fx K G τ s) (.inl q)).sim (eT (M := M) T E K g H) Lb)
      ((givenM T E K G s q).sim (kS T E g τ Hc H Hr) (L, ())) := fun q a b c d => by
    refine (KRel.pure (a := ((fx K G τ s (.inl q)).getD (H (.inl q)), Lb))
      (a' := (given K G s τ (fun _ => Classical.arbitrary _) q, L, ()))
      ⟨by rw [d], given_expA K G s _, h⟩).congr (fun _ _ => ?_) fun _ _ => ?_
    · rw [c]; cases fx K G τ s (.inl q) <;> rfl
    · rw [wp_givenM K G s a, if_neg b]; rfl
  cases q
  case hc kid t ct y z =>
    simp only [eask, givenM, hcOf]
    cases K.idx kid with
    | none => exact KRel.pure ⟨rfl, nofun, h⟩
    | some j =>
      exact ((krel_askC T E K g τ Hc H Hr _ h).map (f := id) (f' := fun o => (some o.1, o.2))
        fun _ _ h => ⟨h.1, fun _ _ => nofun, h.2⟩).congr
        (fun _ _ => (congrArg (wp · _ _) (sim_ask ..)).trans (wp_map ..).symm)
        fun _ _ => (wp_sim_map ..).trans (wp_map ..).symm
  case h2 kid t x v =>
    refine ((krel_askC T E K g τ Hc H Hr none h).map
      (f := fun o => ((fx K G τ s (.inl (.h2 kid t x v))).getD (H (.inl (.h2 kid t x v))), o.2))
      (f' := fun o => (given K G s τ (fun _ => Classical.arbitrary _) (.h2 kid t x v), o.2))
      fun _ _ h => ⟨rfl, fun _ _ => nofun, h.2⟩).congr (fun _ _ => ?_) fun _ _ => ?_
    · refine Eq.trans ?_ (wp_map ..).symm
      exact wp_bind (cread (M := regB T E K M) none Lb) _ _ _
    · rw [wp_givenM K G s (fun _ _ _ _ _ h => by cases h)]; exact (wp_sim_map ..).trans (wp_map ..).symm
  all_goals exact p _ (fun _ _ _ _ _ h => by cases h) (by simp [isH2]) rfl rfl

theorem wp_κV_hash (c t st a F ψ) :
    wp ((vcall T (u := u) (.inr (.inl (.inr c)))).sim (κV (M := M) T E K G g τ Hc H ctx i two) (t, st, a)) F ψ =
      wp (haltT T E K G g τ H i two (.ask st c) a) (fun o => F (o.1, t, st, o.2)) ψ := by
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_map ..).trans ((wp_sim_map ..).trans ?_))
  refine (congrArg (wp · _ ψ) (sim_ask ..)).trans ?_
  refine (wp_κT (hx := fun _ h => by cases h) ..).trans ((wp_sim_map ..).trans ?_)
  exact congrArg (wp · _ ψ) (sim_ask ..)

theorem wp_κS_own (x st a F ψ) : wp (κS (M := M) T E K G g τ Hc H Hr ctx i two (.inl x) (st, a)) F ψ =
    wp (haltS T E K G g τ Hc H Hr ctx i two (.inl (st, .inl x)) a) (fun o => F (o.1, st, o.2)) ψ :=
  (wp_bind ..).trans ((wp_sim_map ..).trans (congrArg (wp · _ ψ) (sim_ask ..)))

theorem wp_κS_ver (v st a F ψ) :
    wp (κS (M := M) T E K G g τ Hc H Hr ctx i two (.inr (.inl v)) (st, a)) F ψ =
    wp (haltS T E K G g τ Hc H Hr ctx i two (.inl (st, .inr v)) a) (fun o => F (o.1, st, o.2)) ψ :=
  (wp_bind ..).trans ((wp_sim_map ..).trans (congrArg (wp · _ ψ) (sim_ask ..)))

/-- The relation of `step_rel`. -/
abbrev XF {γ} (m : KProg (BT T E K M) (γ × _)) (m' : KProg (BE T E u M) (γ × _)) :=
  XRel (·.2.2.getRight?) (un T E K) (·.2.getRight?) (RelF (u := u) E) m m'

theorem wp_haltS_go {x n} (e : wStop T two x = 0 ∨ n ≠ 0) (V L F ψ) :
    wp (haltS (M := M) T E K G g τ Hc H Hr ctx i two x (.inl (n, V, L))) F ψ =
      wp ((execF T E K G T.β.read ctx i x V).sim (kS T E g τ Hc H Hr) L)
        (fun o => F (o.1.1, .inl (n - min 1 (wStop T two x), o.1.2, o.2))) ψ := by
  rw [haltS, halt_go e]; exact (wp_map ..).trans (wp_map ..)

/-- A read that stands for a hash outside the client's proof. -/
theorem read_out {q : TQ C N} {c} (ho : outside T q = some c) (j : R₂ C N c → TR C N q) (ok st n V)
    (k : KRel (un T E K) (fun o o' => j o.1 = o'.1 ∧ Quantum.Both La o.2 o'.2.1)
      ((eask K (fx K G τ st) c).sim (eT (M := M) T E K g H) Lb)
      ((readE T E K G T.β.read st q).sim (kS T E g τ Hc H Hr) (L, ()))) :
    XF (M := M) T E K ((j <$> vcall T (.inr (.inl (.inr c)))).sim (κV T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb)))
      (κS T E K G g τ Hc H Hr ctx i two (.inl (.inr q)) (st, .inl (n, V, L, ()))) := by
  intro F F' hF hF' e ψ
  rw [wp_sim_map, wp_κV_hash, wp_κS_own]
  have hw : wT (M := M) T E two (.ask st c) = wStop (M := M) T two (.inl (st, .inl (.inr q))) := by
    cases two
    · simp only [wStop, ho]; rcases c with (_ | _ | _ | _ | _ | _) | _ <;> rfl
    · rfl
  by_cases go : wT (M := M) T E two (.ask st c) = 0 ∨ n ≠ 0
  · rw [wp_haltS_go (e := hw ▸ go), haltT, halt_go go, hw]
    refine (wp_map ..).trans ((wp_map ..).trans ((wp_sim_map ..).trans (Eq.trans ?_ (wp_sim_map ..).symm)))
    refine k _ _ ?_ ψ
    rintro ⟨a, Lb⟩ ⟨_, L, _⟩ φ ⟨rfl, h⟩
    exact e _ _ _ φ ⟨rfl, _, V, Lb, L, rfl, rfl, h⟩
  obtain ⟨g₁, rfl⟩ : wT (M := M) T E two (.ask st c) ≠ 0 ∧ n = 0 := by simpa [not_or] using go
  rw [haltT, haltS, wp_halt_stop _ _ _ (keeps_idleT T E K) g₁ _ fun a s b φ e => hF _ _ b φ e,
    wp_halt_stop _ _ _ (keeps_idleS T E) (hw ▸ g₁) _ fun a s b φ e => hF' _ _ b φ e]
  cases two
  swap; · exact absurd rfl g₁
  rw [wp_fin₁, finS, finalE, ho]
  exact (wsq_const (Ex ((testHit K (etaOf τ) i st c).eval g) ind) ψ).trans
    ((wp_out_testE T E K g τ Hc H Hr i st c (L, ()) _).trans (congrArg _ nsq_unn)).symm

/-- A call at which neither run stops and that only the extractor answers. -/
theorem own_rel {γ δ} (c : Comp E.TQ E.TR δ) (j : δ → γ) (ok : δ → Bool) (st n V)
    {m : KProg (BT T E K M) _} {m' : KProg (BE T E u M) _} {p : KProg (BE T E u M) (γ × LE E u)}
    (e : ∀ F ψ, wp m F ψ = wp (liftK (M := M) (c.sim (E.tK Hc) La))
      (fun o => F (j o.1, (o.2, ok o.1), st, .inl (n, V, Lb))) ψ)
    (e' : ∀ F ψ, wp m' F ψ = wp p (fun o => F (o.1, st, .inl (n, V, o.2))) ψ)
    (k : KRel (un T E K) (fun o o' => j o.1 = o'.1 ∧ Quantum.Both o.2 Lb o'.2.1)
      (liftK (M := M) (c.sim (E.tK Hc) La)) p) : XF T E K m m' := by
  intro F F' _ _ h ψ
  rw [e, e']
  refine k _ _ ?_ ψ
  rintro ⟨a, La⟩ ⟨_, L, _⟩ φ ⟨rfl, b⟩
  exact h _ _ _ φ ⟨rfl, _, V, Lb, L, rfl, rfl, b⟩

theorem wp_κV_own (q La ok st n V F ψ) :
    wp ((vcall T (u := u) (.inr (.inl (.inl q)))).sim (κV (M := M) T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb))) F ψ = wp (liftK (M := M) ((E.own q).sim (E.tK Hc) La))
      (fun o => F (o.1.1, (o.2, ok && o.1.2), st, .inl (n, V, Lb))) ψ :=
  (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_map ..).trans ((wp_sim_map ..).trans
    (wp_tAt_κT T E K G g τ Hc H i two _ La st n V _ ψ)))

theorem wp_κV_ver (v La ok st n V F ψ) :
    wp ((vcall T (u := u) (.inr (.inr (.inl v)))).sim (κV (M := M) T E K G g τ Hc H ctx i two)
      ((La, ok), st, .inl (n, V, Lb))) F ψ =
      wp (liftK (M := M) ((E.chk v.1 (ctx v.1) v.2).sim (E.tK Hc) La))
      (fun o => F (o.1.join, (o.2, ok && o.1.isSome), st, .inl (n, V, Lb))) ψ :=
  (congrArg (wp · _ ψ) (sim_ask ..)).trans ((wp_map ..).trans ((wp_sim_map ..).trans
    (wp_tAt_κT T E K G g τ Hc H i two _ La st n V _ ψ)))

theorem own_subst (q) : (E.own q).subst (ownS (u := u) (M := M) T E) =
    E.tryOwn (fun q => strs T E (T.β.read (.inl (.inr (.inl q))))) (peekT T E) q := by
  simp only [ProofSys.Thin.tryOwn]
  cases E.src q <;> exact (subst_map ..).trans (congrArg _ (subst_ask ..))

theorem chk_subst (st c π) : (E.chk st c π).subst (ownS (u := u) (M := M) T E) =
    E.tryCheck (fun q => strs T E (T.β.read (.inl (.inr (.inl q))))) (peekT T E) (measT T E) st c π := by
  simp only [ProofSys.Thin.tryCheck, subst_bind, Nizk.subst_simE]
  congr 1
  · congr 1; funext q _
    simp only [ProofSys.Thin.tryRead, subst_map]
    cases E.src q <;> exact congrArg _ ((subst_map ..).trans (congrArg _ (subst_ask ..)))
  · funext o
    rcases o with _ | ⟨_ | _, _⟩
    exacts [rfl, rfl, by
      simp only [subst_bind, subst_subst, subst_map, ProofSys.Thin.tcall, subst_ask]; rfl]

end Sylvanite.Final.QPrf
