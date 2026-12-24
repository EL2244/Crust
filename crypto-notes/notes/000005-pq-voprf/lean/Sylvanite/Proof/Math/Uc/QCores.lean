import Sylvanite.Proof.Math.Uc.QDefs
import Sylvanite.Spec.Uc.QAuth
import Sylvanite.Proof.Math.Uc.ClientInst
import Sylvanite.Proof.Math.Final.TransferRefine
/-! The cores for a scheme on strings in any model, from the cores on typed queries. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model Scheme Bridge
open Sylvanite.Comp hiding pure

section
variable {Q Q' G σ α β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {M : Model Q R} {ok}
  (hM : M.Pointwise ok) {ι ι' : ∀ q, Comp Q R (R' q)} {j : ∀ q, Comp Q' R' (R q)}
  (hj : ∀ q, (j q).subst ι' = ask q)
include hM hj

theorem run_judged {h : ∀ q, σ → Comp Q' R' (RG q × σ)} {f : α × σ → Comp Q' R' β}
    (hh : ∀ H q s, ((h q s).subst ι).eval H = ((h q s).subst ι').eval H)
    (hf : ∀ H o, ((f o).subst ι).eval H = ((f o).subst ι').eval H) (A : M.Adv G RG α) (s : σ) :
    M.run (serve (fun q s => (h q s).subst ι) A s >>= fun o => hon ((f o).subst ι)) =
      (M.via ι').run (serve h (upA ι' j A) s >>= fun o => hon (f o)) := by
  rw [← run_down, down_bind, down_serve, downA_upA hj]
  simp only [down_hon]
  refine hM.run_eq fun H _ τ e t => ?_
  have F : (M.at H e t).Fixed H := .at e t
  refine (F.run_bind_hon _ _).trans (Eq.trans ?_ (F.run_bind_hon _ _).symm)
  simp only [hf]
  congr 1
  have := Lift.eq_of (run_lift_of (Ψ := Eq) fun t => (F.serve_lift (h := fun q s => (h q s).subst ι)
    (h' := fun q s => (h q s).subst ι') Eq (fun q s _ e => e ▸ by
      rw [hh]; exact Lift.refl _ fun _ _ => ⟨rfl, rfl⟩) A (s := s) rfl t).mono
    (fun _ _ x => Prod.ext x.1 x.2.1) le_rfl) (u := id) (v := id) fun _ _ x => x
  rw [Cl.serve_at H e t, Cl.serve_at H e t fun q s => (h q s).subst ι']
  exact (PMF.map_id _).symm.trans (this.trans (PMF.map_id _))
end

section
variable {Q Q' Q₀ Leak α : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} (S : Scheme Q' R' Leak)
  (ι ι' : ∀ q, Comp Q R (R' q)) {M : Model Q R}

theorem uc_lowered {O} {W : World Q R O} (X : Simulator M W Leak) {free} (v lim) (Z : Env M free Leak α) :
    ideal (S.lower ι) X v lim Z = ideal (S.lower ι') X v lim Z := rfl

end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Final.Setting C N} {Leak : Type}
  {Y : Parties C N Leak} {Good : P.PkWit → Prop} {X : (typed T.W Y Good).ClientSim}
  {L : (typed T.W Y Good).Last} {Ec : (typed T.W Y Good).Echo X}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}

section
variable {O H} {α β : Type}
theorem _root_.Sylvanite.Final.Uc.Lowers.pure (a : α) : Lowers ι O H (Pure.pure a) := rfl
theorem _root_.Sylvanite.Final.Uc.Lowers.bind {c : Comp (TQ C N) (TR C N) α} {k : α → Comp _ _ β}
    (h : Lowers ι O H c) (hk : ∀ a, Lowers ι O H (k a)) : Lowers ι O H (c >>= k) := by
  unfold Lowers at *; simp only [subst_bind, eval_bind, h, hk]
theorem _root_.Sylvanite.Final.Uc.Lowers.map {c : Comp (TQ C N) (TR C N) α} (h : Lowers ι O H c) (f : α → β) :
    Lowers ι O H (f <$> c) := h.bind fun _ => rfl
theorem lowers_every {l : List (Comp (TQ C N) (TR C N) Bool)} (h : ∀ c ∈ l, Lowers ι O H c) :
    Lowers ι O H (every l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [every_cons]
    exact (h a (by simp)).bind fun _ => (ih fun c m => h c (by simp [m])).map _

theorem lowers_coin (p : PMF α) : Lowers ι O H (coin p) := (eval_coin ..).trans (eval_coin ..).symm

/-- The programs of the scheme `S` other than `shorten`, `stored` and `fn` lower under `ι`. -/
structure Serves (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)) (O H) (S : Scheme (TQ C N) (TR C N) Leak) :
    Prop where
  derive : ∀ m l, Lowers ι O H (S.derive m l)
  keyGen : ∀ s, Lowers ι O H (S.keyGen s)
  blindEval : ∀ k t r, Lowers ι O H (S.blindEval k t r)
  evaluate : ∀ k t x, Lowers ι O H (S.evaluate k t x)
  verify : ∀ k t x y, Lowers ι O H (S.verify k t x y)
  upkeep : ∀ k, Lowers ι O H (S.upkeep k)
  validate : ∀ pk r, Lowers ι O H (S.validate pk r)
  blind : ∀ k t xs, Lowers ι O H (S.blind k t xs)
  finalize : ∀ st r, Lowers ι O H (S.finalize st r)

theorem Serves.servers {S : Scheme (TQ C N) (TR C N) Leak} (a : Serves ι O H S) (q s) :
    Lowers ι O H (S.servers q s) := by
  have on : ∀ {β} s i (x : β) c, (∀ k pk, Lowers ι O H (c k pk)) → Lowers ι O H (S.onKey s i x c) := by
    intro β s i x c h; unfold onKey; split
    exacts [(h _ _).map _, rfl]
  have rq : ∀ k pk t xs, Lowers ι O H (S.request k pk t xs) :=
    fun k pk t xs => (a.validate _ _).bind fun ⟨_, o⟩ => by cases o; exacts [rfl, (a.blind ..).map _]
  cases q <;> dsimp only [Scheme.servers]
  case key src =>
    refine Lowers.bind ?_ fun ⟨o, _⟩ => by cases o; exacts [rfl, (a.keyGen _).bind fun _ => rfl]
    rcases src with _ | ⟨j, l⟩
    · exact (lowers_coin _).map _
    · dsimp only [newSeed]; split
      · rfl
      · exact (lowers_coin _).bind fun _ => (a.derive ..).bind fun _ => rfl
  case corrupt => exact on _ _ _ _ fun _ _ => .pure _
  case upkeep => exact on _ _ _ _ fun _ _ => (a.upkeep _).map _
  case eval => exact on _ _ _ _ fun _ _ => (a.blindEval ..).map _
  case value => exact on _ _ _ _ fun _ _ => (a.evaluate ..).map _
  case check => exact on _ _ _ _ fun _ _ => (a.verify ..).map _
  case session =>
    refine on _ _ _ _ fun _ _ => Lowers.map ((rq ..).bind fun ⟨_, o⟩ => ?_) _
    rcases o with _ | ⟨_, _⟩
    · rfl
    · refine (a.blindEval ..).bind fun ⟨_, o⟩ => ?_
      cases o; exacts [rfl, (a.finalize ..).bind fun _ => rfl]
  case start => exact (on _ _ _ _ fun _ _ => rq ..).bind fun _ => rfl
  case finish => split; exacts [(a.finalize ..).map _, rfl]
end

variable {M : Model Bytes (RB Bytes Block)} {ok} (hM : M.Pointwise ok)
  (hι : ∀ O, Agrees L Ec ι O (T.ext O))
include hM hι

theorem kdfCore_lower {ε} (h : (typed T.W Y Good).KdfCore (M.via T.β.lower) ε) :
    ((typed T.W Y Good).lower ι).KdfCore M ε := by
  intro α A qH u a b
  have e : ∀ S : Scheme (TQ C N) (TR C N) Leak, (∀ O, Serves ι O (T.ext O) S) →
      (S.lower ι).real A = S.real (upA T.β.lower askStr A) := fun S hd => by
    have := run_judged hM (askStr_lower T.β) (ι := ι) (f := fun o => .pure o.1)
      (fun O q s => ((hd O).servers q s).trans (T.eval_subst_lower ..).symm) (fun _ _ => rfl) A {}
    simp only [lower_servers] at this
    exact this
  have g := fun O => hι O
  rw [fresh_lower, e _ fun O => ⟨(g O).derive, (g O).keyGen, (g O).blindEval, (g O).evaluate, (g O).verify,
    (g O).upkeep, (g O).validate, (g O).blind, (g O).finalize⟩,
    e (typed T.W Y Good).fresh fun O => ⟨fun _ _ => lowers_coin _, (g O).keyGen, (g O).blindEval,
      (g O).evaluate, (g O).verify, (g O).upkeep, (g O).validate, (g O).blind, (g O).finalize⟩]
  exact h _ _ _ (a.upA askStr_qbound) b.upA

theorem freshCore_lower {ε} (h : (typed T.W Y Good).FreshCore (M.via T.β.lower) ε) :
    ((typed T.W Y Good).lower ι).FreshCore M ε := by
  have k := fun O => (lowers_coin (typed T.W Y Good).seed).bind (hι O).keyGen
  have := run_judged hM (askStr_lower T.β) (ι := ι) (G := Empty) (RG := Empty.elim) (σ := Unit)
    (h := fun q => q.elim) (fun _ q => q.elim) (fun O _ => ((k O).bind fun a => (k O).bind fun b =>
      Lowers.pure (a.2, b.2)).trans (T.eval_subst_lower ..).symm) (.pure ()) ()
  simp only [subst_bind] at this
  exact (congrArg (Pr · _) this).trans_le h

theorem keyCore_lower {ε} (h : (typed T.W Y Good).KeyCore (M.via T.β.lower) (fun _ _ => pure true) ε) :
    ((typed T.W Y Good).lower ι).KeyCore M (fun _ _ => pure true) ε := by
  intro α A qH qL b
  have s := fun O => (hι O).same T
  have := run_judged hM (askStr_lower T.β) (ι := ι) (h := (typed T.W Y Good).clients ⊤)
    (f := fun o => (typed T.W Y Good).keyJudge (fun _ _ => pure true) o.2)
    (fun O => clients_same (s O).validate (s O).stored (s O).blind (s O).finalize ⊤)
    (fun O o => Eq.trans (lowers_every (H := T.ext O) ?_) (T.eval_subst_lower ..).symm) A {}
  · refine le_of_eq_of_le ?_ (h _ _ _ (Closed.envUp askStr_qbound b))
    refine Eq.trans ?_ (congrArg (· false) this)
    simp only [lower_clients, keyJudge, every_subst, List.map_append, List.map_map, Function.comp_def]
    refine congrArg (fun c : M.Prog Bool => M.run c false) (congrArg _ (funext fun ⟨_, o⟩ => ?_))
    dsimp only
    congr 4; funext v; cases o.valid.lookup v.1 <;> simp
  · simp only [List.mem_append, List.mem_map]
    rintro _ ((⟨v, -, rfl⟩ | ⟨v, -, rfl⟩) | ⟨v, -, rfl⟩)
    exacts [rfl, rfl, by cases o.2.valid.lookup v.1; exacts [rfl, ((hι O).shorten _).map _]]

theorem zeroCore_lower {ε} (h : (typed T.W Y Good).ZeroCore (M.via T.β.lower) L ε) :
    ((typed T.W Y Good).lower ι).ZeroCore M (L.left ι) ε := by
  intro A qH u n a
  have := run_judged hM (askStr_lower T.β) (ι := ι) (G := Empty) (RG := Empty.elim) (σ := Unit)
    (h := fun q => q.elim) (f := fun o => if o.1.length ≤ u ∧ (o.1.map (·.2.length)).sum ≤ n then
      every (o.1.map fun c => (!·) <$> (typed T.W Y Good).undefined L c) else pure true) (fun _ q => q.elim)
    (fun O o => Eq.trans (?_ : Lowers ι O (T.ext O) _) (T.eval_subst_lower ..).symm) A ()
  · refine le_of_eq_of_le ?_ (h _ _ u n (a.upA askStr_qbound))
    refine (congrArg (Pr · _) (Eq.trans ?_ (this.trans ?_)))
    · congr 2
      · congr 1; funext q; exact q.elim
      funext ⟨cs, _⟩
      dsimp only
      split_ifs
      · simp only [every_subst, List.map_map, Function.comp_def, subst_map, undefined, subst_bind]
        congr 3; funext c; congr 2; funext ⟨_, k⟩
        cases k
        · rfl
        · simp [every_subst, Function.comp_def, Last.left]
      · rfl
    · congr 2; funext ⟨cs, _⟩; dsimp only; split_ifs <;> rfl
  · split_ifs
    swap; · rfl
    refine lowers_every ?_
    simp only [List.mem_map]
    rintro _ ⟨c, -, rfl⟩
    refine Lowers.map (((hι O).validate ..).bind fun ⟨_, k⟩ => ?_) _
    cases k
    · rfl
    refine Lowers.map (lowers_every ?_) _
    simp only [List.mem_map]
    rintro _ ⟨c, -, rfl⟩
    exact ((hι O).permit ..).bind fun _ => ((hι O).fn ..).map _

theorem simFull_lower {good l s f v ρ fs fk} (c : Closed M T.β.lower (typed T.W Y Good) X good l s f v ρ fs fk) :
    SimFull ((typed T.W Y Good).lower ι) (X.lower ι) M fun qH qL qS qF =>
      qS * ρ + fs (tCli l s f qH qL qS qF) + 2 * fk (tCli l s f qH qL qS qF) := by
  obtain ⟨j, e, e1, ok, cL, cB, cF, cV, εs, εk, H, -, -, k⟩ := c.unpack
  intro α Z lim qH qL qS qF b
  have h := fun O => (hι O).same T
  rw [simulated_lower]
  unfold withClients
  rw [run_map', run_map', run_clients hM e lim (fun H _ => clients_same (h H).validate
    (h H).stored (h H).blind (h H).finalize lim), run_clients hM e lim
    fun H _ => (h H).simulated false lim, ← run_map', ← run_map']
  refine (H.sim_close (Closed.envUp e1 b) lim).mono ?_
  obtain ⟨k1, k2⟩ := k qH qL qS qF _ le_rfl
  dsimp only; unfold tCli; gcongr

end Sylvanite.Final.Uc.Wrap
