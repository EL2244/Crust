import Sylvanite.Witness.Pop1Suites
/-! POPRF is lost against every simulator if the requests of watched sessions carry their inputs. -/
open ENNReal
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Carry
open Final Final.Model Final.Scheme Privacy Witness.Live Witness.Pop1 Omu
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {M' : Model Q' R'}
  {t : Bytes} {x₀ x₁ : List Bytes}

/-- Watches a session on `xs`, without its outputs, and tells whether the request carries `x₀`. -/
def watcher (t : Bytes) (x₀ xs : List Bytes) : M.Adv Srv (Srv.Ans Leak) Bool := do
  let some _ := (← call (RG := Srv.Ans Leak) (.key none)).2 | pure false
  let r ← call (RG := Srv.Ans Leak) (.session 0 t xs false)
  pure (decide (r.2.1.map (unglue · |>.1) = some x₀.flatten))

theorem ideal_blind (X : Simulator M M' Leak) (h : SameLengths x₀ x₁) :
    S.ideal X (watcher t x₀ x₀) = S.ideal X (watcher t x₀ x₁) := by
  simp only [ideal, watcher, call, sim_bind, sim_ask, map_bind]
  congr 2; funext ⟨⟨_, o⟩, s⟩; cases o; · rfl
  simp only [sim_bind, sim_ask, map_bind, idealStep, idealCall, bind_map_left, Bool.and_false, Bool.not_false, if_true, bind_assoc]
  erw [show x₀.map List.length = x₁.map List.length from h]; rfl

theorem real_watcher (xs) : S.real (M := M) (watcher t x₀ xs) = M.run (hon (keyed S fun sk pk =>
    (fun r => decide (r.2.1.map (unglue · |>.1) = some x₀.flatten)) <$> S.session sk pk t xs)) := by
  rw [real]
  congr 1
  simp only [keyed, watcher, serve_bind, serve_map, serve_call, servers, newSeed, Omu.hon_bind, Omu.hon_map, map_bind,
    bind_map_left, bind_assoc, pure_def, Omu.hon_pure, pure_bind']
  congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
  · rfl
  simp only [Option.map_some, serve_bind, serve_map, serve_call, servers, Scheme.onKey, List.nil_append, List.getElem?_cons_zero,
    Omu.hon_bind, Omu.hon_map, map_bind, bind_map_left, bind_assoc, pure_def, Omu.hon_pure, pure_bind', serve_pure, map_def]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem carry_broken (X : Simulator (rom Q R) M' Leak) (h : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) {ε : ℝ≥0∞}
    (he : Pr (out (unif R) (once S t x₀) []) (· = false) ≤ ε) :
    1 - ε ≤ (Pop1.carry S).poprfAdv X (watcher t x₀ x₀) + (Pop1.carry S).poprfAdv X (watcher t x₀ x₁) := by
  have a : 1 - ε ≤ (Pop1.carry S).real (M := rom Q R) (watcher t x₀ x₀) true := by
    rw [real_watcher, rom_hon]
    refine true_ge (le_trans (ro_le_of_eval _ fun H _ => ?_) he)
    simp only [once_keyed, keyed, eval_bind, eval_coin, pr_bind_ex]
    refine ex_mono _ fun s _ => ex_mono _ ?_
    rintro ⟨_, _ | ⟨sk, pk⟩⟩ -
    · exact le_rfl
    simp only [session_carry, Scheme.checked, map_def, bind_assoc, eval_bind, pr_bind_ex]
    refine ex_mono _ fun r hr => ?_
    rcases e : r.2.1 with _ | q
    · simp [session_some S r hr e, e, ex_pure]
    · simp [unglue_glue, e, ex_pure]
  have b : (Pop1.carry S).real (M := rom Q R) (watcher t x₀ x₁) true = 0 := by
    rw [real_watcher, rom_hon, ← pr_true_eq]
    refine le_antisymm (le_trans (ro_le_of_eval (c' := pure false) (E' := (· = true)) _ fun H _ => ?_) (by simp [out])) zero_le
    refine (pr_eq_zero fun b hb => ?_).le.trans zero_le
    simp only [keyed, eval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨_, -, ⟨_, _ | ⟨sk, pk⟩⟩, -, hb⟩ := hb
    · simp at hb; simp [hb]
    simp only [session_carry, Functor.map_map, eval_map, PMF.mem_support_map_iff] at hb
    obtain ⟨r, -, rfl⟩ := hb
    cases e : r.2.1 <;> simp [e, unglue_glue, flatten_ne h ne]
  rw [poprfAdv, poprfAdv, ← ideal_blind _ X h]
  refine a.trans ((le_add_adv _ _).trans ((add_comm ..).trans_le (add_le_add le_rfl ?_)))
  rw [adv, b]; simp

/-- In every suite one of the two watchers has advantage about 1/2 or more. -/
theorem suites (s : SuiteId) {Q' R'} {M' : Model Q' R'} (X : Simulator Rom M' ℕ) {t x₀ x₁} (h : Allowed s.P.nMain s.tagged t x₀)
    (hl : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) : let S := Pop1.carry (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β)
    1 - 1 / 2 ^ 75 ≤ S.poprfAdv X (watcher t x₀ x₀) + S.poprfAdv X (watcher t x₀ x₁) :=
  carry_broken _ X hl ne ((s.once h).trans s.pop1Err_le)

end Sylvanite.Witness.Carry
