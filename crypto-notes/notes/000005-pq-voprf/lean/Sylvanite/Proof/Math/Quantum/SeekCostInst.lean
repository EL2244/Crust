import Sylvanite.Proof.Math.Quantum.SeekCost
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
/-! The counts of the search for the named adversaries. -/
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding
open Quantum hiding hon
open Sylvanite.Comp hiding pure

section Owns
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' Leak α σ : Type} {RG : G → Type}
  {RG' : G' → Type} {p₀ : M.E → ℕ} {v : Q → ℕ} {n : ℕ}

/-- The weights `p₀` on operations and `v` on classical hash queries. -/
def wOwn (p₀ : M.E → ℕ) (v : Q → ℕ) : (M.E ⊕ Q) ⊕ G → ℕ
  | .inl (.inl o) => p₀ o
  | .inl (.inr q) => v q
  | _ => 0

/-- The operations and classical queries of `A` weigh at most `n`. -/
abbrev Owns (p₀ : M.E → ℕ) (v : Q → ℕ) (A : M.Adv G RG α) (n : ℕ) : Prop := Cost (wOwn p₀ v) A n

theorem Owns.call (q : G) : Owns p₀ v (call (M := M) (RG := RG) q) 0 := Cost.ask _

theorem Owns.hon {c : Comp Q R α} (h : c.Cost v n) : Owns p₀ v (alone (hon c) : M.Adv G RG α) n :=
  Cost.subst (w := fun x => wOwn (M := M) (G := G) p₀ v (.inl x)) (fun _ => Cost.ask _)
    (Cost.subst (fun q => Cost.ask (w := fun x => wOwn (M := M) (G := G) p₀ v (.inl x)) (Sum.inr q)) h)

theorem Owns.wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} (hk : ∀ q s, Owns p₀ v (k q s) 0)
    {A : M.Adv G RG α} (h : Owns p₀ v A n) (s) : Owns p₀ v (wrap k A s) n := by
  rw [wrap_eq]
  refine Cost.sim ?_ h s
  rintro ((e | q) | q) s
  exacts [Cost.map (Cost.ask ..) _, Cost.map (Cost.ask ..) _, hk q s]

theorem Owns.seeing {RG₁ : G → Type} (φ : ∀ q, RG q → RG₁ q) {A : M.Adv G RG₁ α} (h : Owns p₀ v A n) :
    Owns p₀ v (seeing φ A) n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q)
  exacts [Cost.ask _, Cost.ask _, (Owns.call q).map _]

variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X}

theorem Owns.values (i t xs) : Owns p₀ v (values i t xs : M.Adv Srv (Srv.Ans Leak) _) 0 := by
  induction xs with
  | nil => exact .pure ..
  | cons x xs ih => exact (Owns.call _).bind (m := 0) fun _ => ih.map _

theorem Owns.slimRest (f : FreePublic L E v) {A : M.Adv Srv (Srv.Ans Leak) α} (h : Owns p₀ v A n) (made) :
    Owns p₀ v (S.slimRest L X E A made) n := by
  refine (h.wrap (fun q s => ?_) _).map _
  have p := fun q => Owns.call (p₀ := p₀) (v := v) (M := M) (RG := Srv.Ans Leak) q
  cases q <;> simp only [slimCall]
  case key => exact .pure ..
  case corrupt => split; exacts [(p _).map _, .pure ..]
  case start i t xs =>
    refine Owns.hon (Cost.map ?_ _)
    cases s.key i
    exacts [.pure .., f.request ..]
  case finish =>
    refine Owns.hon ?_
    unfold slimFinish; split
    exacts [(f.finish ..).map _, .pure ..]
  all_goals rcases s.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (p _).map _
  case value.some => exact (p _).map _
  case eval.some i t req =>
    dsimp only [Option.elim]
    rcases s.replies.lookup _ with _ | r
    exacts [(p _).map _, (Owns.hon (f.again ..)).map _]
  case check.some => exact (p _).bind (m := 0) fun _ => (Owns.hon (f.verdict ..)).map _
  case session.some =>
    refine (Owns.hon (f.session ..)).bind (m := 0) ?_
    rintro ⟨⟨l, req, resp, ok⟩, s⟩
    dsimp only; split
    exacts [.pure .., (Owns.values ..).map _]

theorem Owns.omu {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Owns p₀ v A n) : Owns p₀ v (S.omu A) n := by
  refine Cost.bind (m := 0) (h.wrap (fun q s => (Owns.call q).map _) _) ?_
  rintro ⟨f, b⟩
  dsimp only
  split_ifs
  · exact (cost_every (n := 0) (by
      simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (Owns.call _).map _)).mono (by simp)
  · exact .pure ..

theorem Owns.focusS {A : M.Adv Srv (Srv.Ans Leak) α} (h : Owns p₀ v A n) (u i) :
    Owns p₀ v (focusS u i A) n :=
  (cost_opening (a := 0) (m := n) (W := wOwn p₀ v) (Owns.call _) (fun _ => Owns.call _) fun _ _ => (h.wrap
    (cost_focusSrv (v := fun _ => 0) (fun q _ _ => Owns.call q) (fun _ _ _ _ => le_rfl) _ _) _).map _).mono
    (by simp)

theorem Owns.focus {A : M.Adv Pw (Pw.Ans Leak) Bytes} (h : Owns p₀ v A n) (u i) :
    Owns p₀ v (Scheme.focus u i A) n := by
  refine Cost.mono (n := u * 0 + n) ?_ (by simp)
  exact cost_opening (W := wOwn (G := Pw) p₀ v) (Owns.call (Pw.srv _)) (fun _ => Owns.call (Pw.srv _)) fun _ _ => (h.wrap
    (cost_focusStep (W := wOwn p₀ v) (v := fun _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl) _ _) _).map _

theorem Owns.blank (f : X.mute.Free v) {A : M.Adv Pw (Pw.Ans Leak) α} (h : Owns p₀ v A n) (s) :
    Owns p₀ v (Model.wrap (blankVictim X) A s) n := by
  refine h.wrap (fun q s => ?_) _
  have p := fun q => Owns.call (p₀ := p₀) (v := v) (M := M) (RG := Srv.Ans Leak) q
  cases q <;> simp only [blankVictim, victim]
  case srv => exact ((p _).map _).map _
  case enrol => split_ifs; exacts [.pure .., (Cost.coin _ 0).map _]
  case cli q =>
    refine (Owns.hon ?_).map _
    cases q
    exacts [f.clients ⊤ (.load _) _, f.clients ⊤ (.start ..) _, (f.clients ⊤ (.finish ..) _).map _]
  case steal => cases s.pw; exacts [.pure .., (p _).map _]
  all_goals cases s.pw; exacts [.pure .., ((p _).map _).map _]
end Owns

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {α : Type} {p₀ : Op (RB Bytes Block) M → ℕ} {v : Bytes → ℕ} {n : ℕ}

/-- The weight `v` on strings, and none on typed queries. -/
abbrev onStr (v : Bytes → ℕ) : TQ C N → ℕ := Sum.elim v fun _ => 0

theorem Owns.upA {G RG} {A : (Qrom M).Adv G RG α}
    (h : Owns p₀ v A n) :
    Owns p₀ (onStr v) (upA T.β.lower askStr A : (T.qmodel M).Adv G RG α) n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q) <;> exact Cost.ask _

theorem free_onStr {c : Comp (TQ C N) (TR C N) α} (h : c.Cost Quantum.wStr 0) : c.Cost (onStr v) 0 :=
  h.of_zero (by rintro (_ | _) e; exacts [absurd e one_ne_zero, rfl])

namespace Setting
theorem owns_restS {D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (h : Owns p₀ (onStr v) D n) (l) :
    Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (T.restS D l) n :=
  have f := T.freePublic
  Cost.mono_weight (by rintro ((_ | _ | _) | _) <;> exact le_rfl) (h.slimRest
    ⟨fun _ _ => free_onStr (f.validate ..), fun _ _ _ => free_onStr (f.start ..),
      fun _ _ => free_onStr (f.finish ..), fun _ => free_onStr (f.reply ..),
      fun _ _ _ _ => free_onStr (f.again ..), fun _ _ _ _ _ => free_onStr (f.verdict ..)⟩ l)

theorem free_mute : T.sim.mute.Free (onStr v) :=
  have f := free_typed T.W T.Good (attempts T.W)
  ⟨fun _ _ => free_onStr (f.validate ..), fun _ _ => free_onStr (f.stored ..),
    fun _ _ _ => free_onStr (T.freePublic.start ..),
    fun _ _ => (free_onStr (T.freePublic.finish ..)).map _⟩

theorem owns_pwPlain {A : (T.qmodel M).Adv Pw (Pw.Ans ℕ) Bytes} (h : Owns p₀ (onStr v) A n) (g) :
    Owns p₀ (onStr v) (pwPlain T.sim g A) n := (h.blank free_mute _).map _

theorem owns_pwPrf {A : (T.qmodel M).Adv Pw (Pw.Ans ℕ) Bytes} (h : Owns p₀ (onStr v) A n) (g p) :
    Owns p₀ (onStr v) (pwPrf T.sim g p A) n := (h.blank free_mute _).map _

theorem Outer.slimBoundS {b} (h : T.Outer b) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    {qH u qU qE qF qV qS qN} (a : SrvBound B qH u qU qE qF qV qS qN) (l) :
    SlimBound (T.restS B l) (qH + 2 ^ 10 * qE + 3 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN) qU qE
      (qF + qV + P.nMain * qS) := by
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  exact ⟨slimRest_slim .., Comp.Cost.mono (slimRest_hashes hC
    ⟨h.last.reply, h.last.again, h.last.verdict⟩ a l) (by nlinarith), slimRest_upkeep a.upkeep _,
    slimRest_eval a.eval _, slimRest_value' start_cap a.value a.check a.session _⟩

variable {E : (C.suite N).cl.Thin} {d : (C.suite N).ServerKey}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {sz cr b} (ho : T.Outer b) (z : SizesR E ρ sz 65 cr cr) (hs : ∀ q, sz q ≤ 2 ^ 32) (hr : cr ≤ 2 ^ 31)
  (hk : P.keyTries * (3 * T.cpk + 8) + 1 ≤ 2 ^ 43)
include ho z hs hr hk

/-- At most `U` superposition queries and `2^32 U` operations. -/
theorem Outer.counts {u qH qU qE qF qV qS qN U} {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    (hD : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN)
    (w : qH + 2 ^ 43 * u + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + 2 ^ 39 * qS + 2 ^ 5 * qN ≤ U) (W k) :
    Counts (seekS T d E ρ (fun i : Fin (u + 1) => T.restS (D i)) W k) U (2 ^ 32 * U) qE
      (winN P qE (qF + qV + P.nMain * qS)) := by
  have m := Nat.mul_le_mul_right qS ho.cores.main.2
  have k := Nat.mul_le_mul_left u hk
  have r := Nat.mul_le_mul_right qE hr
  refine (seek_counts (Maker.calls_plain T u) z hs (by norm_num) (fun i => ho.slimBoundS (hD i)) W _).mono (by omega) ?_
    le_rfl le_rfl
  simp only [Nat.add_mul _ _ qE]
  omega

theorem Outer.omu_counts {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery} {n : Count} {u U}
    (a : AtServers A n) (hu : n.key = u + 1) (w : n.work + 2 ^ 11 * n.session ≤ U) (W k) :
    Counts (seekS T d E ρ (fun i : Fin (u + 1) =>
      T.restS (T.sch.omu (focusS (u + 1) i (upA T.β.lower askStr A)))) W k) U (2 ^ 32 * U) n.eval
      (n.symbols (C.suite N) + (n.eval * P.nMain + 1)) := by
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  simp only [Count.work] at w
  have m : qE * T.sch.nOut ≤ qE * 31 := Nat.mul_le_mul_left qE ho.cores.main.2
  refine (ho.counts z hs hr hk (fun i => omu_focusS_bound (S := T.sch) (u := u + 1) (n := i)
    (a.qbound (C := C) (N := N) T.β.lower)) (by dsimp only; omega) W k).mono le_rfl le_rfl le_rfl
    (le_of_eq ?_)
  simp only [winN, Count.symbols]
  change _ = (P.nMain + P.nChk) * qE + (_ + P.nMain * _) + (qE * P.nMain + 1)
  change _ + (qF + (qV + (qE * P.nMain + 1)) + _) = _
  ring

theorem Outer.pw_counts {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} {n : Count} {u U g p}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hu : n.key = u + 1) (hl : Calls A (Pw.wLoose g p) 0)
    (w : n.work + 2 ^ 11 * n.session ≤ U) (W k) :
    Counts (seekS T d E ρ (fun i : Fin (u + 1) =>
      T.restS (pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr A)))) W k) U (2 ^ 32 * U)
      n.eval (n.symbols (C.suite N)) := by
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  simp only [Count.work] at w
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right mF hF
  have e : ∀ i, pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) =
      pwPrf T.sim g p (focus (u + 1) i (upA T.β.lower askStr A)) := fun _ =>
    pwPlain_eq (M := T.qmodel M) _ (calls_focus rfl
      (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (.upA hl))
  simp only [e]
  exact ho.counts z hs hr hk (fun i => pwPrf_bound hC (focus_bound (u := u + 1) (n := i)
    (Setting.Outer.pwBound (T := T) a)) g p) (by dsimp only; omega) W k

omit ho z hs hr hk

/-- The search reads no string of weight `v` but those that `A` asks for. -/
theorem omu_strings (hρ : ∀ q, (ρ q).Cost v 0) {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery}
    (h : Owns p₀ v A n) (u W k) :
    (seekS T d E ρ (fun i : Fin (u + 1) =>
      T.restS (T.sch.omu (focusS (u + 1) i (upA T.β.lower askStr A)))) W k).Cost (Seeding.wStr p₀ v) n :=
  seekS_strings hρ (Maker.calls_plain T u) (fun _ => owns_restS ((Owns.upA h).focusS _ _).omu) W k

theorem pw_strings (hρ : ∀ q, (ρ q).Cost v 0) {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes}
    (h : Owns p₀ v A n) (g u W k) :
    (seekS T d E ρ (fun i : Fin (u + 1) =>
      T.restS (pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr A)))) W k).Cost
      (Seeding.wStr p₀ v) n :=
  seekS_strings hρ (Maker.calls_plain T u) (fun _ => owns_restS (owns_pwPlain ((Owns.upA h).focus _ _) g)) W k

end Setting
end Final
end Sylvanite
