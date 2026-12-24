import Sylvanite.Proof.Impl.Tokens.IndStep
import Sylvanite.Proof.Math.Tokens.Wrap
import Sylvanite.Proof.Math.Sponge.Emul
import Sylvanite.Proof.Impl.Tokens.IndRealCost
import Sylvanite.Proof.Impl.Tokens.IndParts
import Sylvanite.Proof.Impl.Tokens.Shipped
import Sylvanite.Proof.Math.Ind.Compose
import Sylvanite.Proof.Defs.Tokens.IndClaims
/-! The claim of Proof/Defs/Tokens/IndClaims.lean from the three parts. -/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Ind Sylvanite.Ind Final Final.Model Final.Scheme Sylvanite.Comp Engine
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} {S : Scheme Q R Leak} {k : Kind}

theorem ideal_any {S' : Scheme Q R Leak} (hM : M.Pointwise fun _ => True)
    (e : ∀ H pk r t x, (S'.fn pk r t x).eval H = (S.fn pk r t x).eval H) (lim) (A : M.Adv UQ (UQ.Ans Leak) Bool) {σ}
    (h : ∀ q : Cli (List Bytes), σ → Comp Q R (q.Ans Leak × σ)) (s₀) :
    M.run (Prod.fst <$> serve h (idealTokens S' k lim A) s₀) = M.run (Prod.fst <$> serve h (idealTokens S k lim A) s₀) := by
  have f H s t x : (Tok.fresh S' s t x).eval H = (Tok.fresh S s t x).eval H := by
    simp only [Tok.fresh, eval_bind]; congr 1; funext n; congr 1
    cases s.valid.lookup _
    exacts [rfl, e ..]
  have r H s h : (renew S' s h).eval H = (renew S s h).eval H := by
    unfold renew; split
    exacts [by rw [eval_map, eval_map, f], rfl]
  have a H s q x : (renewAll S' s q x).eval H = (renewAll S s q x).eval H := by
    unfold renewAll; split
    exacts [by rw [eval_map, eval_map, r], by simp only [eval_bind, r], rfl]
  refine hM.run_eq fun H _ τ v t₀ => ?_
  simp only [idealTokens, serve_map, serve_wrap, at_run, run_map]
  rw [drive_congr fun q s t => ?_]
  simp only [through, idealClients, drive_bind, drive_map, drive_alone, run_map, run_bind]
  congr 2; funext o; congr 2
  exact (at_hon H v t₀ ..).trans ((congrArg _ (a ..)).trans (at_hon H v t₀ ..).symm)

/-! ### The calls of ideal tokens -/

theorem cost_clients {w : (M.E ⊕ Q) ⊕ Cli (List Bytes) → ℕ} {a} (h : ∀ q, w (.inr q) ≤ a) (lim b) (q : UQ) (s) :
    (tokenClients (M := M) (Leak := Leak) k lim b q s).Cost w (a * q.steps) := by
  have ask : ∀ q, (call (M := M) (RG := Cli.Ans Leak) q).Cost w a := fun q => (Cost.ask ..).mono (h q)
  cases q <;> simp only [tokenClients] <;> try exact .pure ..
  repeat' split
  any_goals exact .pure ..
  refine Cost.map ?_ _
  rename_i a _
  cases a <;> simp only [Tok.perform] <;> repeat' split
  any_goals exact .pure ..
  any_goals exact (Cost.coin ..).map _
  all_goals exact ((ask _).bind (m := 0) fun _ => .pure ..).mono (by simp [UQ.steps])

theorem cost_blank {u : M.E ⊕ Q → ℕ} {w : Cli (List Bytes) → ℕ} (h : ∀ k t x y, w (.start k t x) = w (.start k t y)) (q s) :
    (Tok.blank (M := M) (Leak := Leak) q s).Cost (Sum.elim u w) (w q) := by
  cases q <;> simp only [Tok.blank]
  exacts [(Cost.ask ..).map _, ((Cost.ask (w := Sum.elim u w) _).mono (h ..).le).map _, (Cost.ask ..).map _]

theorem renewAll_bound {c} (hf : ∀ pk r t x, (S.fn pk r t x).QBound c) (s) (q : UQ) (a) :
    (renewAll S s q a).QBound (c * q.shows) := by
  have r h : (renew S s h).QBound c := by
    unfold renew; split
    · refine Cost.map (((Cost.coin _ 0).bind fun _ => Cost.bind (m := 0) (n := c) ?_ fun _ => .pure ..).mono (by simp)) _
      cases s.valid.lookup _
      exacts [.pure .., hf ..]
    · exact .pure ..
  unfold renewAll; split
  · exact ((r _).map _).mono (by simp [UQ.shows])
  · exact ((r _).bind fun _ => (r _).bind (m := 0) fun _ => .pure ..).mono (by simp [UQ.shows]; omega)
  · exact .pure ..

variable {B : M.Adv UQ (UQ.Ans Leak) Bool} {n m t c : ℕ} {lim}

theorem ideal_hashes (hf : ∀ pk r t x, (S.fn pk r t x).QBound c) (h : Model.Hashes B n) (h' : Calls B UQ.shows t) :
    Model.Hashes (idealTokens S k lim B) (n + c * t) :=
  (Hashes.wrap (w := fun q => c * q.shows) (fun q s => ((Hashes.wrap (w := fun _ => 0) (n := 0) (m := 0)
    (cost_blank fun _ _ _ _ => rfl) ((cost_clients (a := 0) (by simp) _ _ q _).mono (by simp)) (Calls.zero _) _).bind fun o =>
      (Hashes.hon (renewAll_bound hf ..)).map _).mono (by simp)) h (h'.smul c) _).map _

theorem ideal_calls {w : Cli (List Bytes) → ℕ} (h₁ : ∀ q, w q ≤ 1) (h₂ : ∀ k t x y, w (.start k t x) = w (.start k t y))
    (h : Calls B UQ.steps m) : Calls (idealTokens S k lim B) w m :=
  (Calls.wrap (fun q s => ((Calls.wrap (cost_blank h₂) ((cost_clients (a := 1) (by simpa using h₁) _ _ q _).mono (one_mul _).le) _).bind (m := 0)
    fun o => (Calls.alone ..).map _)) h _).map _

/-! ### The claims -/

/-- From ideal tokens to the simulator. -/
theorem to_core {X : S.ClientSim} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    (hM : M.Pointwise fun _ => True) (hL : Laws S (2 ^ 31)) {η}
    (core : ∀ P : Scheme.Env M Leak Bool, EnvBound P (n + 2 ^ 31 * t) m m m →
      gap (S.withClients lim P true) (withCore X false lim (overCore P) true) ≤ η)
    (h₁ : Model.Hashes B n) (h₂ : Calls B UQ.steps m) (h₃ : Calls B UQ.shows t) :
    gap (S.withClients lim (idealTokens S k lim B) true) (withCore X false lim (overCore (idealTokens S k lim B)) true) ≤ η := by
  obtain ⟨g, gc, ge⟩ := hL.cheap
  rw [withCore_over, withClients, ← ideal_any (S' := proxy S g) hM ge, ← ideal_any (S' := proxy S g) hM ge, ← withCore_over]
  refine core _ ⟨ideal_hashes gc h₁ h₃, ?_, ?_, ?_⟩ <;> refine ideal_calls (fun q => ?_) (fun _ _ _ _ => rfl) h₂ <;>
    cases q <;> simp [Cli.wLoad, Cli.wStart, Cli.wFinish]

theorem played_re {σ} (i : PMF σ) (st) (l slack ok code) (A : Adv M α) :
    topped (M := M.re i st) (Leak := Leak) l slack ok code k A = topped (M := M) l slack ok code k A := by
  simp only [topped]
  erw [wrap_re (M := M)]
  rfl

/-- From ideal tokens for `topped A` to the simulator. -/
theorem to_sim {X : S.ClientSim} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    (hM : M.Pointwise fun _ => True) (hL : Laws S (2 ^ 31)) {short mac} (one : ∀ key y, (mac key y).QBound 1)
    (q : ∀ pk, (short pk).QBound (2 ^ 30)) (s : IsSimulated S X M k short mac) {l : Gate.Limits} {slack ok code η}
    (h₁ : 3000 + 2 * slack ≤ l.skew) (h₂ : l.skew ≤ 3600) {A : Adv M Bool} (f₁ : Model.Hashes A n) (f₂ : Calls A weight m)
    (f₃ : m < 2 ^ 63) (core : ∀ P : Scheme.Env M Leak Bool, EnvBound P (n + 2 ^ 30 * m + m + 2 ^ 31 * m) m m m →
      gap (S.withClients (l.stores * l.failures * l.windows : ℕ) P true)
        (withCore X false (l.stores * l.failures * l.windows : ℕ) (overCore P) true) ≤ η) :
    gap (S.withClients (l.stores * l.failures * l.windows : ℕ) (idealTokens S k (l.stores * l.failures * l.windows : ℕ)
        (Whole.armed mac (fun j => own l (j / 3)) l (fronted slack code mac short k (topped l slack ok code k A)))) true)
      (simulated l slack ok k X code short mac A true) ≤ η + split l slack ok k X code short mac A := by
  have b₂ := topped_steps (Leak := Leak) (l := l) (slack := slack) (ok := ok) (code := code) (k := k) f₂
  have a' := fronted_hashes (slack := slack) (code := code) (k := k)
    (fun key y => (one key y).mono (by norm_num)) q (topped_hashes f₁) (b₂.mono_weight fun q => by cases q.1 <;> rfl)
  have b' := fun {u n} hu hn h0 (c : Calls (topped (Leak := Leak) l slack ok code k A) _ n) =>
    Wh.armed_calls (mac := mac) (own := fun j => own l (j / 3)) (l := l) hu (fronted_calls (slack := slack) (code := code)
      (mac := mac) (short := short) (k := k) (u := u) hu hn h0 c)
  exact (gap_trans _ _ _).trans (add_le_add (to_core hM hL core
    (Wh.armed_hashes (own := fun j => own l (j / 3)) (l := l) one a' (fronted_calls Wh.blind_step (fun _ _ _ => rfl) (fun _ _ => rfl)
      (b₂.mono_weight fun q => by cases q.1 <;> rfl)) |>.mono (by simp))
    (b' (u := UQ.steps) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) b₂)
    (b' (u := UQ.shows) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (topped_shows f₂)))
    (s l slack ok code A m h₁ h₂ f₂ f₃))

section
open Code sylvanite_core
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} {D : Data C (proofs C.hashes c p)} {id : U8}
  {M M' : Model Bytes (Bridge.RB Bytes Block)} {ε κ : Count → ℕ → ℝ≥0∞} {δ μ : ℕ → ℕ → ℝ≥0∞}

theorem playedIn_eq (a : IsHosted) {𝒪} [Hashing 𝒪] {σ} (i : PMF σ) (st) (l slack ok) (A : Adv M Bool) :
    playedIn (N := M.re i st) id k l slack ok A = hosted (M := M.re i st) (Leak := Option Bool) l slack Impl.Scheme.plain id (fun j => own l (j / 3)) k false
      (topped (M := M) l slack ok id k A) := by
  rw [← played_re i st]
  exact a (M := M.re i st) _ l slack ok k id A

variable (hM : M'.Pointwise fun _ => True) (hL : Laws (D.spec.mapLeak noAttempt) (2 ^ 31))
  (q : ∀ pk, (D.lazySpec.shorten pk).QBound (2 ^ 30))
  (core : ∀ lim P n T, AtClients P n → n.work ≤ T → gap ((D.spec.mapLeak noAttempt).withClients (M := M') lim P true)
    (withCore (D.sim.mapLeak noAttempt) false lim (overCore P) true) ≤ ε n T + κ n T)
  (a : IsHosted) (s : IsSimulated _ (D.sim.mapLeak noAttempt) M' k D.lazySpec.shorten MacRom.roMac)
include hM hL q core a s

theorem indShip {X : M'.Slices} (ship : ClientsShip D id k X ε δ μ) : IndShip D id k X ε κ δ μ := by
  intro h l slack ok h₁ h₂
  rintro A ⟨n, m, T⟩ ⟨f₁, f₂, f₃, f₄⟩
  simp only [one_mul] at f₄
  have x := (ship h _ (fun j => own l (j / 3)) l slack _ _ m m T h₁ h₂ (topped_hashes (l := l) (slack := slack) (ok := ok)
    (code := id) (k := k) f₁) (topped_steps f₂) (topped_shows f₂) f₄).1 false
    (f₃.le.trans (Nat.pow_le_pow_right two_pos (by decide)))
  rw [mean_congr fun O => congrArg (· true) (@playedIn_eq _ _ _ a _ (h O) _ X.init (X.step O) l slack ok A)]
  refine (gap_trans _ _ _).trans ((add_le_add x (to_sim (mac := MacRom.roMac) hM hL (fun _ _ => (Comp.Cost.ask _).map _) q s h₁ h₂ f₁ f₂ f₃
    fun P x => core _ P _ T (atClients x.hash x.load x.start x.finish) (le_of_add_le_left (le_of_add_le_left f₄)))).trans_eq ?_)
  simp only [loss, one_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]; ring_nf; rfl
end

end Sylvanite.Impl.Tok
