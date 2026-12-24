import Sylvanite.Proof.Math.Sponge.Prices
import Sylvanite.Proof.Math.Sponge.EmulPlay
import Sylvanite.Proof.Math.Sponge.Indiff
import Sylvanite.Proof.Math.Sponge.SimCost
import Sylvanite.Spec.Sponge.Lift
import Sylvanite.Proof.Math.Final.TransferFamily
/-! From code over a random permutation to the specification over a random oracle. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} {S S' : Scheme Q R Leak} {H : ∀ q, R q}

theorem Coupled.refl {β} {r : β → β → Prop} (h : ∀ a, r a a) (p : PMF β) : Coupled r p p :=
  ⟨p.map fun a => (a, a), (PMF.map_comp ..).trans (PMF.map_id _),
    (PMF.map_comp ..).trans (PMF.map_id _), fun x hx => by
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact h a⟩

def Scheme.Refines.self (ρ : S.Refines S' H) : S.Refines S H where
  sk := Eq
  ck := Eq
  st := Eq
  consts := ⟨rfl, rfl, rfl, rfl, rfl⟩
  derive m hm l := (ρ.derive m hm l).imp fun _ h => ⟨h.1, h.2.1, h.2.1⟩
  keyGen _ _ := .refl (fun a => ⟨rfl, by cases a.2 <;> simp⟩) _
  names _ _ e := e ▸ ⟨rfl, rfl⟩
  blindEval _ _ _ _ e := e ▸ rfl
  evaluate _ _ _ _ e := e ▸ rfl
  verify _ _ _ _ _ e := e ▸ rfl
  upkeep _ _ e := e ▸ rfl
  validate _ _ := .refl (fun a => ⟨rfl, by cases a.2 <;> simp⟩) _
  shorten _ _ _ _ _ := rfl
  stored _ _ := .refl (fun a => ⟨rfl, by cases a.2 <;> simp⟩) _
  cref _ _ e := e ▸ rfl
  blind _ _ _ _ e := e ▸ .refl (fun a => ⟨rfl, by cases a.2 <;> simp⟩) _
  finalize _ _ _ e := e ▸ .refl (fun _ => ⟨rfl, rfl⟩) _
  fn _ _ _ _ := rfl

theorem play_good {M : Model Q R} (hM : M.Fixed H) {g g' : Bytes → Bytes → Comp Q R Bool}
    (e : ∀ pk r, (g pk r).eval H = (g' pk r).eval H) : S.play g M = S.play g' M := by
  simp only [Scheme.play, Play.mk.injEq, true_and]
  funext A
  have : ∀ s, (S.keyChecks g s).eval H = (S.keyChecks g' s).eval H := fun s => by
    have app : ∀ {l₁ l₂ : List (Comp Q R Bool)}, List.Forall₂ (fun a b => a.eval H = b.eval H) l₁ l₂ →
        (every l₁).eval H = (every l₂).eval H := by
      intro _ _ h; induction h with
      | nil => rfl
      | cons a _ ih => simp only [every_cons, eval_bind, a, ih]
    refine app (List.rel_append (List.rel_append (List.forall₂_refl _) ?_) (List.forall₂_refl _))
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, eval_map, e,
      implies_true]
  show M.run (serve (S.clients ⊤) A {} >>= fun o => hon (S.keyChecks g o.2)) false =
    M.run (serve (S.clients ⊤) A {} >>= fun o => hon (S.keyChecks g' o.2)) false
  simp only [hM.run_bind_hon, this]

/-- Each winning probability in `Γ` is near the one in `Γ'` of the adversary with `X` built in.
`N` bounds the weight `w` of the adversary's own queries plus the price of each call. -/
structure Carries {M M' : Model Q R} (Γ : Play M Leak) (Γ' : Play M' Leak) (X : Emul M M')
    (w : M.E ⊕ Q → ℕ) (ps : Srv → ℕ) (pw : Pw → ℕ) (c : ℕ) (ε : ℕ → ℝ≥0∞) : Prop where
  servers : ∀ A N, A.Cost (Sum.elim w ps) N → Near (ε N) (Γ.servers A) (Γ'.servers (X.adv A))
  clients : ∀ lim A N, A.Cost (Sum.elim w fun _ => c) N →
    Near (ε N) (Γ.clients lim A) (Γ'.clients lim (X.adv A))
  pw : ∀ g p A N, A.Cost (Sum.elim w pw) N → Near (ε N) (Γ.pw g p A) (Γ'.pw g p (X.adv A))
  verif : ∀ lim A N, A.Cost (Sum.elim w fun _ => c) N →
    Near (ε N) (Γ.verif lim A) (Γ'.verif lim (X.adv A))
  uniq : ∀ lim A N, A.Cost (Sum.elim w fun _ => c) N →
    Near (ε N) (Γ.uniq lim A) (Γ'.uniq lim (X.adv A))
  key : ∀ A N, A.Cost (Sum.elim w fun _ => c) N → Near (ε N) (Γ.key A) (Γ'.key (X.adv A))

/-- The price of a call in the password game. -/
def Pw.price (ps : Srv → ℕ) (c : ℕ) : Pw → ℕ
  | .srv q => ps q
  | .enrol _ => 0
  | _ => c

theorem cost_wrap {M : Model Q R} {G G' σ : Type} {RG : G → Type} {RG' : G' → Type}
    {w : M.E ⊕ Q → ℕ} {p : G → ℕ} {p' : G' → ℕ} {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)}
    (hk : ∀ q s, (k q s).Cost (Sum.elim w p') (p q)) {A : M.Adv G RG α} {n}
    (h : A.Cost (Sum.elim w p) n) (s : σ) : (wrap k A s).Cost (Sum.elim w p') n := by
  rw [wrap_eq]
  refine Cost.sim ?_ h s
  rintro (q | q) s
  exacts [Cost.map (Cost.ask ..) _, hk q s]

theorem cost_weaker {M : Model Q R} {G : Type} {RG : G → Type} {w : M.E ⊕ Q → ℕ} {p p' : G → ℕ}
    {A : M.Adv G RG α} {n} (h : A.Cost (Sum.elim w p) n) (e : ∀ q, p' q ≤ p q) :
    A.Cost (Sum.elim w p') n := h.mono_weight (by rintro (q | q); exacts [le_rfl, e q])

theorem Scheme.Prices.carries {M M' : Model Q R} {X : Emul M M'} {w : M.E ⊕ Q → ℕ} {ε}
    (hX : ∀ N, X.Sound w N (ε N)) {lab cKey cLoad cBlind cEval cFin cVal}
    (h : S.Prices (fun q => w (.inr q)) lab cKey cLoad cBlind cEval cFin cVal) {good}
    (hg : ∀ pk r, (good pk r).Cost (fun q => w (.inr q)) cLoad) {ps : Srv → ℕ} {c}
    (hs : ∀ q : Srv, q.price lab cKey cLoad cBlind cEval cFin cVal ≤ ps q)
    (hc : cVal + 2 * cLoad + cBlind + cEval + cFin + S.nOut * (cLoad + cVal) ≤ c) :
    Carries (S.play good M) (S.play good M') X w ps (Pw.price ps c) c ε := by
  have cl : ∀ {α} lim (A : Env M Leak α) N, A.Cost (Sum.elim w fun _ => c) N →
      (serve (S.clients lim) A {}).Cost w N := fun lim A N hA =>
    cost_serve_weight (h.clients lim) (cost_weaker hA fun q => by cases q <;> simp [Cli.price] <;> omega) _
  refine ⟨fun A N hA => (hX N).servers S good
      (cost_serve_weight h.servers (cost_weaker hA hs) _),
    fun lim A N hA => (hX N).clients S good (cl lim A N hA), fun g p A N hA => ?_,
    fun lim A N hA => (hX N).verif S (h.verif (fun _ => rfl) lim (cost_weaker hA fun q => ?_)),
    fun lim A N hA => (hX N).uniq S (cl lim A N hA),
    fun A N hA => (hX N).key S good (h.key (fun _ => rfl) hg (cost_weaker hA fun q => ?_))⟩
  · refine (hX N).pw S good (cost_serve_weight h.servers (Cost.bind' (m := 0)
      (cost_wrap (fun q v => ?_) hA _) (fun _ => .pure ..) le_rfl) _)
    have a : ∀ q : Srv, (call (M := M) (RG := Srv.Ans Leak) q).Cost
        (Sum.elim w (Srv.price lab cKey cLoad cBlind cEval cFin cVal))
        (q.price lab cKey cLoad cBlind cEval cFin cVal) := fun q => Cost.ask ..
    obtain ⟨pw, b, st, cl⟩ := v
    cases q with
    | srv q => exact (((a q).mono (hs q)).map _).map _
    | enrol D => cases pw; exacts [(Cost.coin _ _).map _, .pure ..]
    | steal i t =>
      cases pw; exacts [.pure .., ((a _).mono (by simp [Srv.price, Pw.price]; omega)).map _]
    | watch i t =>
      cases pw; exacts [.pure .., (((a _).mono (by simp [Srv.price, Pw.price]; omega)).map _).map _]
    | start i t =>
      cases pw; exacts [.pure .., (((a _).mono (by simp [Srv.price, Pw.price]; omega)).map _).map _]
    | cli q =>
      simp only [victim, alone]
      refine Cost.map (Cost.subst (w := w) (fun q => Cost.ask (w := Sum.elim w _) (.inl q))
        (weight_hon (fun _ => rfl) ?_)) _
      have a : ∀ q s, (S.clients ⊤ q s).Cost (fun q => w (.inr q)) c := fun q s =>
        (h.clients ⊤ q s).mono (by cases q <;> simp [Cli.price] <;> omega)
      cases q
      exacts [a (.load _) _, a (.start ..) _, (a (.finish ..) _).map _]
  all_goals cases q <;> simp [Cli.price, Cli.wFinish, Cli.wLoad] <;> omega

end Sylvanite.Final

namespace Sylvanite.Sponge
open Final
variable {M R C Leak : Type} (Z : Sponge M R C) [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
  [DecidableEq R] [DecidableEq C] [DecidableEq M]

/-- A number that is at least `|C|`, chosen so that nothing tries to compute it. -/
noncomputable def wide (C : Type) [Fintype C] : ℕ := (⟨_, le_rfl⟩ : ∃ n, Fintype.card C ≤ n).choose

/-- The calls of the permutation, where a message of more than `l` blocks counts `|C|` more at least. -/
noncomputable def limited (l : ℕ) (q : PermQ (R × C) ⊕ M) : ℕ := Z.calls q + wide C * Z.long l q

theorem sound (l N : ℕ) : (Z.emul l).Sound (Z.limited l) N (N ^ 2 / Fintype.card C) := fun α c h => by
  have e : (Z.ideal l).run c = (rom M fun _ => R).run ((Z.emul l).prog c) := by
    refine (Final.extend_run (M := rom M fun _ => R) (Z.sim l) Z.start (fun _ => 1) c).trans ?_
    unfold Emul.prog; congr 3; funext q t; cases q <;> rfl
  rcases lt_or_ge N (Fintype.card C) with hN | hN
  · refine e ▸ Z.indiff l α c N (h.mono_weight fun _ => Nat.le_add_right ..) ?_
    clear e
    induction h with
    | pure => exact .pure ..
    | sample p k n _ ih => exact .sample _ _ _ fun b => ih b hN
    | query q k n _ ih =>
      refine Comp.Cost.query' (fun r => ih r (by omega)) (Nat.le_of_eq ?_)
      by_contra x
      have := Nat.le_mul_of_pos_right (wide C) (Nat.pos_of_ne_zero x)
      have w : Fintype.card C ≤ wide C := Exists.choose_spec (p := (Fintype.card C ≤ ·)) _
      rw [add_zero] at this; unfold limited at hN; omega
  · have : (1 : ℝ≥0∞) ≤ N ^ 2 / Fintype.card C := by
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
      exact_mod_cast hN.trans (Nat.le_self_pow two_ne_zero N)
    exact fun E => ⟨(Privacy.Pr_le_one ..).trans (this.trans le_add_self),
      (Privacy.Pr_le_one ..).trans (this.trans le_add_self)⟩

theorem cheap (l : ℕ) : (Z.emul l).Cheap 1 := fun e t => Model.cost_hon (Z.sim_qbound e t)

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
theorem under_fixed (π) : (Z.under π).Fixed (Z.hash π) := fun _ _ => rfl

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
theorem rpm_run {α} (c : Prog M R C α) :
    Z.rpm.run c = (PMF.uniformOfFintype _).bind fun π => (Z.under π).run c := by
  refine (Z.model_run _ c).trans (congrArg _ (funext fun π => ?_))
  refine .trans ?_ (PMF.pure_bind ..).symm
  have : (Z.under π).step = fun q u => PMF.pure (Z.world π q, u) := by
    funext q u; cases q <;> rfl
  rw [this]
  refine ((congrArg _ (Comp.eval_eq_run ..)).trans ((PMF.map_comp ..).trans ?_)).symm
  exact PMF.map_id _

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
theorem mean_pr {α} {c : _ → Prog M R C α} {c'} (h : ∀ π, c π = c') (E) :
    mean (fun π => Pr ((Z.under π).run (c π)) E) = Pr (Z.rpm.run c') E := by
  simp only [h]; rw [rpm_run, pr_bind_ex]; rfl

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
theorem mean_apply {α} {c : _ → Prog M R C α} {c'} (h : ∀ π, c π = c') (a) :
    mean (fun π => (Z.under π).run (c π) a) = Z.rpm.run c' a := by
  simp only [h]; rw [rpm_run, PMF.bind_apply]; rfl

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
theorem play_eq {T : Equiv.Perm (R × C) → Scheme M (fun _ => R) Leak}
    {S : Scheme M (fun _ => R) Leak} {g g'}
    (e : ∀ π, (T π).play g (Z.under π) = S.play g' (Z.under π)) : Z.play T g = S.play g' Z.rpm := by
  have sv : ∀ π {G σ α : Type} {RG : G → Type} (h : ∀ q, σ → Comp M (fun _ => R) (RG q × σ))
      (A : Z.rpm.Adv G RG α) s, Model.serve (M := Z.under π) h A s = Model.serve h A s :=
    fun π _ _ _ _ h A s => serve_re (M := Z.rpm) _ _ h A s
  simp only [play, e]
  simp only [Scheme.play, Play.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext A; exact Z.mean_apply (fun π => congrArg _ (sv π _ A _)) _
  · funext lim A; exact Z.mean_apply (fun π => congrArg _ (sv π _ A _)) _
  · funext g p A
    exact Z.mean_apply (fun π => congrArg _ ((sv π S.servers _ {}).trans
      (congrArg (Model.serve (M := Z.rpm) S.servers · {})
        (pw_re (M := Z.rpm) (Z.under π).init (Z.under π).step S g p A)))) _
  · funext lim A
    exact Z.mean_apply (fun π => congrArg (· >>= fun o : _ × S.Clients => Model.hon (M := Z.rpm)
      (every (o.2.accepted.map (S.agrees o.2.valid)))) (sv π _ A _)) _
  · funext lim A; exact Z.mean_pr (fun π => sv π _ A _) _
  · funext A
    exact Z.mean_apply (fun π => congrArg (· >>= fun o => Model.hon (M := Z.rpm)
      (S.keyChecks g' o.2)) (sv π _ A _)) _

/-- `T π` is the code, `S` the specification, and `S₀` a form of it with bounded hash inputs. -/
theorem carries {T : Equiv.Perm (R × C) → Scheme M (fun _ => R) Leak}
    {S S₀ : Scheme M (fun _ => R) Leak} (ρ : ∀ π, Nonempty ((T π).Refines S (Z.hash π)))
    (ρ₀ : ∀ H, Nonempty (S₀.Refines S H)) {g g₀ : Bytes → Bytes → Comp M (fun _ => R) Bool}
    (e : ∀ H pk r, (g pk r).eval H = (g₀ pk r).eval H) {l lab cKey cLoad cBlind cEval cFin cVal}
    (h : S₀.Prices (fun m => Z.limited l (.inr m)) lab cKey cLoad cBlind cEval cFin cVal)
    (hg : ∀ pk r, (g₀ pk r).Cost (fun m => Z.limited l (.inr m)) cLoad) {ps : Srv → ℕ} {c}
    (hs : ∀ q : Srv, q.price lab cKey cLoad cBlind cEval cFin cVal ≤ ps q)
    (hc : cVal + 2 * cLoad + cBlind + cEval + cFin + S₀.nOut * (cLoad + cVal) ≤ c) :
    Carries (Z.play T g) (S.play g (rom M fun _ => R)) (Z.emul l) (Z.limited l) ps
      (Pw.price ps c) c fun N => N ^ 2 / Fintype.card C := by
  have a : Z.play T g = S₀.play g₀ Z.rpm := Z.play_eq fun π =>
    ((ρ π).some.play (Z.under_fixed π) g).trans (((ρ₀ _).some.play (Z.under_fixed π) g).symm.trans
      (play_good (Z.under_fixed π) (e _)))
  have b : S.play g (rom M fun _ => R) = S₀.play g₀ (rom M fun _ => R) := by
    rw [← playMean_eq ρ₀, ← playMean_eq (S := fun _ => S₀) fun H => ⟨(ρ₀ H).some.self⟩]
    simp only [playMean, fun H => play_good (S := S₀) (H := H) .fixed (e H)]
  rw [a, b]
  exact h.carries (Z.sound l) hg hs hc

end Sylvanite.Sponge
