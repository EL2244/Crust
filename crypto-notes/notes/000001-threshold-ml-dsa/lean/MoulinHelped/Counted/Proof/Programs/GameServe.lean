import Cost.Proof.StepPick
import MoulinHelped.Counted.Proof.Programs.GameServVerdict
open Common Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem serve_made : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ f n (s : State G) a x ws wa wx, n < 2 ^ 299 →
    state β n s ws → lateRun β a wa → asked β a.own.2 x wx → (lateKind β G).ok x →
    Cost.Ex E δ (oraPort β f) (tuple [ws, wa, wx]) (s.serve a x)
           (fun y w => answered x y.1 w.fst ∧ state β (n + 1) y.2 w.snd ∧ y.2.runs = s.runs ∧ y.2.fast = s.fast) c (2 ^ 47 + 2 ^ 31 + 2 ^ 7 * π + 2 ^ 10 * f) := by
  refine ⟨Cost.pick (.comp .fst (placeCode 2)) [(serve_matrix G).code, (serve_weights G).code, (serve_spend G).code, (serve_picks G).code,
    (serve_store G).code, (serve_report G).code] 0, fun E β π L δ f n s a x ws wa wx hn hs ha hx ok => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have := L.large
  have tag (j : ℕ) (e : wx.fst = num j) : run E (.comp .fst (placeCode 2)) (tuple [ws, wa, wx]) = pure (num j, 7) := e ▸ rfl
  have z : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 := by decide
  cases x with
  | matrix => exact (Ex.pick (tag 0 (by rw [show wx = _ from hx]; rfl)) rfl
      ((serve_matrix G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | weights => exact (Ex.pick (tag 1 (by rw [show wx = _ from hx]; rfl)) rfl
      ((serve_weights G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | spend => exact (Ex.pick (tag 2 (by obtain ⟨_, _, _, rfl, _⟩ := hx; rfl)) rfl
      ((serve_spend G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | offsets => exact (Ex.pick (tag 3 (by obtain ⟨_, _, _, _, rfl, _⟩ := hx; rfl)) rfl
      ((serve_picks G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | store => exact (Ex.pick (tag 4 (by obtain ⟨_, _, rfl, _⟩ := hx; rfl)) rfl
      ((serve_store G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | report => exact (Ex.pick (tag 5 (by obtain ⟨_, rfl, _⟩ := hx; rfl)) rfl
      ((serve_report G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
abbrev onRecord (c : Code) : Code := orElse (.comp (recAt_made G).code (.pair (.comp (placeCode 2) .snd) (.comp (placeCode 1) .fst))) c (.num 0)
theorem ex_named {E β δ f n m wo ws c} {no : ℕ} {s : State G} {p : Party G × KeyInfo × Vals → X Bool} (hn : n < 2 ^ 299) (hs : state β n s ws)
    (h : sized β no (place 1 wo)) (H : ∀ z : Held stored, Cost.Ex E δ (oraPort β f) (pair (pair wo ws) z.w) (p z.a) (sized 2) c m) :
    Cost.Ex E δ (oraPort β f) (pair wo ws) (s.stored[no]?.elim (pure false) p) (sized 2) (onRecord (G := G) c) (m + 2 ^ 13 + 4 * β) := by
  have : Has (state β n) s ws := ⟨hs⟩
  have g := use2 (E := E) (v := pair wo ws) (ev s.stored) (part 1 h (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair wo ws) () (same wo) .fst 1))
    fun _ _ p p' => (recAt_made G).spec E β _ _ _ _ p p' (by have := hs.1.2; omega)
  have g' := Ex.elim (f := fun _ => sized 2) (r' := sized 2) (h := g) (h' := Ex.pure (h := ev false)) (h'' := H)
  exact g'.mono (fun _ _ => id) (by omega)
abbrev rest : Code := .comp (.comp .snd .snd) (.comp .fst .fst)
abbrev keyIn : Code := .comp .fst (.comp .snd .snd)
abbrev sharesIn : Code := .comp .snd (.comp .snd .snd)
theorem run_rest {E a b u s w} : run E (.pair rest sharesIn) (pair (pair (pair a (pair b u)) s) w) = pure (pair u w.snd.snd, 13) := rfl
theorem verdict_modP (b no y) (s : State G) : adversaryWins b (.shareModP no y) s =
    s.stored[no]?.elim (pure false) fun z => pure (@decide (y = both fun k => (z.2.2 k).1) (propDecidable _)) := by
  have (o : Option (Party G × KeyInfo × Vals)) (d) : (pure (@decide (∃ z ∈ o, y = both fun k => (z.2.2 k).1) d) : X Bool) =
      o.elim (pure false) fun z => pure (@decide (y = both fun k => (z.2.2 k).1) (propDecidable _)) := by
    cases o
    exacts [congrArg pure (@decide_eq_false _ d fun ⟨_, g, _⟩ => nomatch g),
      congrArg pure ((@decide_eq_decide _ _ d _).2 ⟨fun ⟨_, g, g'⟩ => Option.some.inj g ▸ g', fun g => ⟨_, rfl, g⟩⟩)]
  exact this _ _
theorem verdict_modQ (b no y) (s : State G) : adversaryWins b (.shareModQ no y) s =
    s.stored[no]?.elim (pure false) fun z => pure (@decide (∀ k, y k = (z.2.2 k).2) (propDecidable _)) := by
  have (o : Option (Party G × KeyInfo × Vals)) (d) : (pure (@decide (∃ z ∈ o, ∀ k, y k = (z.2.2 k).2) d) : X Bool) =
      o.elim (pure false) fun z => pure (@decide (∀ k, y k = (z.2.2 k).2) (propDecidable _)) := by
    cases o
    exacts [congrArg pure (@decide_eq_false _ d fun ⟨_, g, _⟩ => nomatch g),
      congrArg pure ((@decide_eq_decide _ _ d _).2 ⟨fun ⟨_, g, g'⟩ => Option.some.inj g ▸ g', fun g => ⟨_, rfl, g⟩⟩)]
  exact this _ _
theorem verdict_forged (b no y σ) (s : State G) : adversaryWins b (.forged no y σ) s = s.stored[no]?.elim (pure false) fun z => (do
    let pk := z.2.1.pk (← call (Ora.a z.2.1.rho)); let ok ← verify hash pk y σ; let mu ← Common.digest hash pk y
    pure (decide (ok ∧ ∀ x ∈ s.sessions, Fresh b s z.2.1.keyNo y mu x))) := by
  rw [adversaryWins]; refine congrArg _ (funext fun ⟨_, key, _⟩ => ?_)
  refine bind_congr fun A => bind_congr fun ok => bind_congr fun mu => ?_
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
theorem ex_forged (b : Bool) {E β π} [L : Lends E G k β π] {δ f n} {no : ℕ} {y σ} {s : State G} {ws} (hn : n < 2 ^ 299)
    (ho : (code (Win.forged no y σ)).size ≤ β) (hs : state β n s ws) : Cost.Ex E δ (oraPort β f) (pair (code (Win.forged no y σ)) ws) (adversaryWins b (Win.forged no y σ) s) (sized 2)
    (onRecord (G := G) (.comp (forged_made k b).code (.pair (.pair (.comp .snd .fst) keyIn) rest))) (2 ^ 39 + 2 ^ 20 * π + 2 ^ 4 * f + n * (164 * 2 ^ 38 + 740 * π)) := by
  have := L.large; have h₁ := le_pair (le_pair ho).2
  have h₂ := le_pair h₁.2
  rw [verdict_forged]
  have g := ex_named (E := E) (δ := δ) (f := f) (wo := code (Win.forged no y σ)) (p := fun z => do
      let pk := z.2.1.pk (← call (Ora.a z.2.1.rho)); let ok ← verify hash pk y σ; let mu ← Common.digest hash pk y
      pure (decide (ok ∧ ∀ x ∈ s.sessions, Fresh b s z.2.1.keyNo y mu x))) hn hs ⟨rfl, h₁.1⟩ fun z =>
    ((forged_made k b).spec E β π δ f n s z.a.2.1 y σ ws _ _ _ hn hs z.ok.2.1 ⟨rfl, h₂.1⟩ ⟨rfl, h₂.2⟩).after
      (c' := .pair (.pair (.comp .snd .fst) keyIn) rest) (k := 17) rfl
  exact g.mono (fun _ _ => id) (by omega)
theorem ex_found (b : Bool) {E β π} [L : Lends E G k β π] {δ f n} {no : ℕ} {y} {s : State G} {ws} (hn : n < 2 ^ 299)
    (ho : (code (Win.key no y)).size ≤ β) (hs : state β n s ws) : Cost.Ex E δ (oraPort β f) (pair (code (Win.key no y)) ws) (adversaryWins b (Win.key no y) s) (sized 2)
    (onRecord (G := G) (.comp found_made.code (.pair keyIn rest))) (2 ^ 39 + 2 ^ 20 * π + 2 ^ 4 * f + n * (164 * 2 ^ 38 + 740 * π)) := by
  have := L.large; have h₁ := le_pair (le_pair ho).2
  have g := ex_named (E := E) (δ := δ) (f := f) (wo := code (Win.key no y))
    (p := fun z => (fun A => decide (Box.Finds A z.2.1.t y)) <$> call (Ora.a z.2.1.rho)) hn hs ⟨rfl, h₁.1⟩ fun z =>
    (found_made.spec E β δ f z.a.2.1 y _ _ z.ok.2.1 ⟨rfl, h₁.2⟩).after (c' := .pair keyIn rest) (k := 13) rfl
  exact g.mono (fun _ _ => id) (by omega)
theorem ex_modP (b : Bool) {E β π} [L : Lends E G k β π] {δ f n} {no : ℕ} {y} {s : State G} {ws} (hn : n < 2 ^ 299)
    (ho : (code (Win.shareModP no y)).size ≤ β) (hs : state β n s ws) : Cost.Ex E δ (oraPort β f) (pair (code (Win.shareModP no y)) ws) (adversaryWins b (Win.shareModP no y) s) (sized 2)
    (onRecord (G := G) (.comp modP_made.code (.pair rest sharesIn))) (2 ^ 39 + 2 ^ 20 * π + 2 ^ 4 * f + n * (164 * 2 ^ 38 + 740 * π)) := by
  have := L.large; have h₁ := le_pair (le_pair ho).2
  rw [verdict_modP]
  have g := ex_named (E := E) (δ := δ) (f := f) (wo := code (Win.shareModP no y))
    (p := fun z => pure (@decide (y = both fun k => (z.2.2 k).1) (propDecidable _))) hn hs ⟨rfl, h₁.1⟩ fun z => Ex.pure (h := ev_decide
      (evAfter (modP_made.spec E β y z.a.2.2 (code y) z.w.snd.snd ⟨rfl, h₁.2⟩ z.ok.2.2) (c' := .pair rest sharesIn) (k := 13) rfl))
  exact g.mono (fun _ _ => id) (by omega)
theorem ex_modQ (b : Bool) {E β π} [L : Lends E G k β π] {δ f n} {no : ℕ} {y} {s : State G} {ws} (hn : n < 2 ^ 299)
    (ho : (code (Win.shareModQ no y)).size ≤ β) (hs : state β n s ws) : Cost.Ex E δ (oraPort β f) (pair (code (Win.shareModQ no y)) ws) (adversaryWins b (Win.shareModQ no y) s) (sized 2)
    (onRecord (G := G) (.comp modQ_made.code (.pair rest sharesIn))) (2 ^ 39 + 2 ^ 20 * π + 2 ^ 4 * f + n * (164 * 2 ^ 38 + 740 * π)) := by
  have := L.large; have h₁ := le_pair (le_pair ho).2
  have hy : sized β y (code y) := ⟨rfl, h₁.2⟩
  rw [verdict_modQ]
  have g := ex_named (E := E) (δ := δ) (f := f) (wo := pair (num 3) (pair (num no) (code y)))
    (p := fun z => pure (@decide (∀ k, y k = (z.2.2 k).2) (propDecidable _))) hn hs ⟨rfl, h₁.1⟩ fun z => Ex.pure (h := ev_decide
      (evAfter (modQ_made.spec E β y z.a.2.2 (code y) z.w.snd.snd hy z.ok.2.2) run_rest))
  exact g.mono (fun _ _ => id) (by omega)
abbrev winCodes (b : Bool) : List Code := [onRecord (G := G) (.comp (forged_made k b).code (.pair (.pair (.comp .snd .fst) keyIn) rest)),
    onRecord (G := G) (.comp found_made.code (.pair keyIn rest)), onRecord (G := G) (.comp modP_made.code (.pair rest sharesIn)),
    onRecord (G := G) (.comp modQ_made.code (.pair rest sharesIn))]
theorem verdict_made (b : Bool) : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ f n (o : Win) (s : State G) wo ws, n < 2 ^ 299 →
    sized β o wo → state β n s ws → Cost.Ex E δ (oraPort β f) (pair wo ws) (adversaryWins b o s) (sized 2) c
      (2 ^ 40 + 2 ^ 20 * π + 2 ^ 4 * f + n * (164 * 2 ^ 38 + 740 * π)) := by
  refine ⟨Cost.pick (.comp .fst .fst) (winCodes k b) 0, fun E β π L δ f n o s wo ws hn ho hs => ?_,
    Sized.out.trans (by decide +kernel)⟩
  obtain ⟨rfl, ho⟩ := ho
  have z : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 := by decide
  have tag (j : ℕ) (o : Win) (e : (code o).fst = num j) : run E (.comp .fst .fst) (pair (code o) ws) = pure (num j, 3) := e ▸ rfl
  cases o
  · have g := Ex.pick (tag 0 _ rfl) (cs := winCodes k b) rfl (ex_forged k b (δ := δ) (f := f) hn ho hs)
    exact g.mono (fun _ _ => id) (by clear ho; omega)
  · have g := Ex.pick (tag 1 _ rfl) (cs := winCodes k b) rfl (ex_found k b (δ := δ) (f := f) hn ho hs)
    exact g.mono (fun _ _ => id) (by clear ho; omega)
  · have g := Ex.pick (tag 2 _ rfl) (cs := winCodes k b) rfl (ex_modP k b (δ := δ) (f := f) hn ho hs)
    exact g.mono (fun _ _ => id) (by clear ho; omega)
  · have g := Ex.pick (tag 3 _ rfl) (cs := winCodes k b) rfl (ex_modQ k b (δ := δ) (f := f) hn ho hs)
    exact g.mono (fun _ _ => id) (by clear ho; omega)
end MoulinHelped.Counted.Programs
