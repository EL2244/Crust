import Sylvanite.Proof.Impl.Tokens.ClosedClients
import Sylvanite.Proof.Impl.Tokens.WholeCost
import Sylvanite.Proof.Impl.Tokens.MacStat
import Sylvanite.Proof.Math.Tokens.MacWeight
import Sylvanite.Proof.Math.Final.TransferFamily
/-! The ungated game in closed form, for the specification and for code that refines it. -/
open ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Whole Final Final.Model Final.Scheme Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} {S : Scheme Q R Leak} {k : Kind} {c : ℕ}

theorem free_close (hM : M.Pointwise fun _ => True) (h : Laws S c) (b) (A : M.Adv UQ (UQ.Ans Leak) α) :
    Close (Pr (M.run (Gate.game S k ⊤ b A)) fun o => o.2.gated = true)
      (M.run (Prod.fst <$> serve (free S) (Prod.fst <$> wrap (tokenClients k ⊤ b) A {}) {}))
      (S.withClients ⊤ (Prod.fst <$> wrap (tokenClients k ⊤ b) A {})) := by
  refine Pointwise.close_bad hM fun H _ τ e t => ?_
  have := (Wh.agree_game S k b e t (h.validate H) A (w := {}) (t := {}) nofun t).close_bad_right
    (u := fun o => o.1.1.1) (v := fun o => o.1.1.1) (bad := fun o => o.1.1.2.gated = true)
    fun _ _ x => x.imp_right fun x => by rw [x.1]
  simpa only [at_run, Gate.game, serve_map, Functor.map_map, Comp.run_map, PMF.map_comp, Privacy.Pr_map, zero_add,
    Function.comp_def] using this

/-- The forgers' hash calls, if those of the OPRF clients weigh nothing. -/
theorem forger_cost {u : Q → ℕ} (hu : ∀ q, u q ≤ 1) (e : Gate.Each S u 0) {mac} (hm : ∀ key x, (mac key x).QBound 1)
    {ι} [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l b j) {A : M.Adv UQ (UQ.Ans Leak) Bool} {h m}
    (h₁ : Model.Hashes A h) (h₂ : Calls A UQ.steps m) :
    (forger S mac own l k b j A).Cost (Sum.elim (Sum.elim M.cost u) fun _ => 0) (h + m) ∧
      Calls (forger S mac own l k b j A) (fun _ => 1) m := by
  have s := Wh.kept_calls l false Wh.blind_step (h₂.mono_weight (v := Un.wStep) fun q => by cases q <;> rfl)
  set B := Prod.fst <$> wrap (relay S own k b) (Gate.kept l false A) (([], []), {}, {})
  have b₂ : Calls B (fun _ => 1) m := (Calls.wrap (fun q s => Cost.bind' (n := 1 * Un.wStep q) (m := 0)
    (Wh.cost_fill _ (fun x => Calls.call (RG := Many ι) (fun _ => 1) (_, x)) q)
    (fun e => (Calls.alone ..).bind (m := 0) fun _ => .pure ..) (by simp)) s _).map _
  have b₁ : B.Cost (Sum.elim (Sum.elim M.cost u) fun _ => 0) h := by
    refine Cost.map ?_ _
    rw [wrap_eq]
    refine Cost.sim ?_ (Wh.kept_hashes l false h₁) _
    rintro (q | q) s
    · exact ((Cost.ask _).map _).mono (by cases q; exacts [le_rfl, hu _])
    · refine Cost.bind' (n := 0 * Un.wStep q) (m := 0) (Wh.cost_fill _ (fun x => Cost.ask _) q) (fun _ => ?_) (by simp)
      exact ((Cost.subst (w' := Sum.elim (Sum.elim M.cost u) fun _ => 0)
        (fun q => Cost.ask (R := SumR (SumR M.RE R) (Many ι)) (.inl q)) (Gate.step_cost k ⊤ b e ..)).bind (m := 0)
        fun _ => .pure ..).mono (by simp)
  refine ⟨(Cost.coin _ 0).bind' (m := h + m) (fun _ => Cost.map ?_ _) (by simp),
    ((Calls.coin _ _ 0).bind fun _ => (Calls.wrap (fun q u => Calls.map ?_ _) b₂ _).map _).mono (by simp)⟩
  · rw [wrap_eq]
    refine Cost.sim ?_ (Cost.add b₁ b₂) _
    rintro (q | q) s
    · exact ((Cost.ask _).map _).mono (by simp)
    · refine Cost.map ?_ _
      split
      · exact (Cost.ask _).mono (Nat.zero_le _)
      · exact (Cost.mono_weight (by rintro ((_ | q) | _); exacts [le_rfl, hu q, le_rfl])
          (Wh.keyed_hashes hm ..)).mono (by simp)
  · split
    exacts [Calls.call .., (Wh.keyed_calls ..).mono (Nat.zero_le _)]

theorem Each.mapLeak {Leak'} {u} (e : Gate.Each S u c) (f : Leak → Leak') : Gate.Each (S.mapLeak f) u c :=
  ⟨fun _ _ => (e.validate ..).map _, fun _ _ => (e.stored ..).map _, fun _ _ _ => (e.blind ..).map _,
    fun _ _ => (e.finalize ..).map _⟩

section
open MacRom
variable {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} (e : Gate.Each S wZero 0)
include e

theorem macTerms_rom : MacTerms S Rom k roMac fun h m => h / 2 ^ 256 + m / 2 ^ num(digestBits) := fun _ _ _ own l b j _ _ _ h₁ h₂ =>
  have ⟨x, y⟩ := forger_cost wZero_le e (mac := roMac) (fun _ _ => (Cost.ask _).map _) own l b j h₁ h₂
  macAdv_rom' _ x (checks_le y)

theorem macTerms_qrom (X) : MacTerms S (Qrom X) k roMac fun h m => qErr h m + m / 2 ^ num(digestBits) :=
  fun _ _ _ own l b j _ _ _ h₁ h₂ =>
    have ⟨x, y⟩ := forger_cost wZero_le e (mac := roMac) (fun _ _ => (Cost.ask _).map _) own l b j h₁ h₂
    macAdv_qrom' _ x y (checks_le y)
end

theorem free_lift {S' : Scheme Q R Leak} {H} (ρ : S.Refines S' H) (q) (s s') (h : ρ.Clis s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Clis o.2 o'.2) 0 ((free S q s).eval H) ((free S' q s').eval H) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | _ | _
  case load.short =>
    simp only [free, eval_bind]
    refine Lift.bind0 (ρ.stored sh r).lift ?_
    rintro ⟨l, k⟩ - ⟨_, k'⟩ ⟨⟨⟩, hc | _⟩
    · have e := ρ.cref _ _ hc
      exact Lift.pure ⟨by simp [e], { h with
        keys := forall₂_snoc h.keys (.some hc)
        short := by simp [e, h.short]
        pinned := by simp [e, h.pinned] }⟩
    · exact Lift.pure ⟨rfl, { h with
        keys := forall₂_snoc h.keys .none
        short := by simp [h.short]
        pinned := by simp [h.pinned] }⟩
  all_goals exact ρ.clients ⊤ _ s s' h

/-- Code that refines `S'` under every function plays the ungated game of `S'` on average. -/
theorem free_mean [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (N : M.Slices) {S : (∀ q, R q) → Scheme Q R Leak}
    {S' : Scheme Q R Leak} (ρ : ∀ H, Nonempty ((S H).Refines S' H)) :
    (fun E => mean fun H => freePlay (S H) (N.slice H) E) = freePlay S' M := by
  funext E
  rw [freePlay, ← N.mean_apply]
  refine mean_congr fun H => ?_
  obtain ⟨ρ⟩ := ρ H
  rw [freePlay, ← serve_re (M := M) N.init (N.step H), run_map', run_map']
  exact congrFun (congrArg _ (Lift.eq_of (run_lift_of fun t =>
    ((N.fixed H).serve_lift _ (free_lift ρ) E ρ.clis_init t).mono (fun _ _ x => x.1) le_rfl) fun _ _ x => x)) _

end Sylvanite.Impl.Tok
