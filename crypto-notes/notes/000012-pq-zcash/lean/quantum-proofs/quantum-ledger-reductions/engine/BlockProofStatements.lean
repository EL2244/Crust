import QuantumEngine.BlockProof
import QuantumEngine.HiddenPoints
import QuantumEngine.ReadingAnswerLists
import QuantumEngine.TwoColumnInstance
import QuantumEngine.TagEngine
import QuantumEngine.IndexErasure
/-! Block proofs in the abstract: Pf is a reading (Blk.Pf). -/
open Finset hiding dens
open QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
variable {X Y Pt Val Pl Tab : Type} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype Tab]
/-- Pf asks each place at most Γ times on every database and does not read its own cell; under Cons it returns the
logged transcript with one table for each step. -/
theorem pf_reading {pl : X → Pl} {R Γ : ℕ} (B : Blk pl Y Pt Tab R Γ) (g : Pt → Val) (D : DB X Y) :
    (∀ z π, (B.pf z g).count (lk pl D) π ≤ Γ) ∧ (∀ z v, B.pf z (Function.update g z v) = B.pf z g) ∧
    ∀ log zs r, Cons pl log D → B.Logged log zs r → ∀ k ≤ r, (B.pf (zs k) g).eval (lk pl D)
      = view R zs (B.tab (lk pl D) zs) (fun i => g (zs i)) k :=
  ⟨fun z => (B.Pf Val).few z g D, fun z => (B.Pf Val).own z g, fun _ _ _ c l _ => Blk.pf_log c l g⟩
/-- Logged openings stand in the tables; trees with places of their own meet the budget. -/
theorem openings {pl : X → Pl} (P : Places pl Y) (n : ℕ) (D : DB X Y) (x : X) :
    (∀ log x', Cons pl log D → Path pl P.fld log n x x' → x' ∈ (P.down n x).eval (lk pl D)) ∧
    ∀ (owner : Pl → Option ℕ) k, (∀ π, P.sub (pl x) π → pl x ≠ π → owner π = some k) →
      ∀ π, (P.down n x).count (lk pl D) π ≤ if owner π = some k then 1 else 0 :=
  ⟨fun _ _ c p => p.found c, fun _ _ h => few_places P h n D⟩
/-- The clause on listed proofs from its oracle-free form.  The output lists proofs j with rounds zs, last step r and
openings op; In says that the openings stand in the table of a step. -/
theorem listed_proofs_clause {W J Op : Type} [Fintype W] {pl : X → Pl} {R Γ : ℕ} (B : Blk pl Y Pt Tab R Γ) (𝒵 : Finset Pt)
    (shows : Pt → W → Prop) (log : W → DB X Y) (acc : W → (Pt → Val) → Prop) (Bad : View Pt Tab Val R → Finset Val)
    (lists : W → J → Prop) (zs : W → J → ℕ → Pt) (r : W → J → ℕ) (op : W → J → Op)
    (Acc : (ℕ → Pt) → (ℕ → Val) → ℕ → Op → Prop) (In : Op → ℕ → Tab → Prop) (Good : View Pt Tab Val R → Val → Prop)
    (RB : ∀ zs T ρ r op, Acc zs ρ r op → (∀ i ≤ r, In op i (T i)) → (∀ k ≤ r, ρ k ∉ Bad (view R zs T ρ k)) →
      Good (view R zs T ρ r) (ρ r))
    (val : ∀ w g j, acc w g → lists w j → Acc (zs w j) (fun i => g (zs w j i)) (r w j) (op w j) ∧
      B.Logged (log w) (zs w j) (r w j) ∧ (∀ i ≤ r w j, zs w j i ∈ 𝒵 ∧ shows (zs w j i) w) ∧
      ∀ D, Cons pl (log w) D → ∀ i ≤ r w j, In (op w j) i (B.tab (lk pl D) (zs w j) i))
    (b : B2 W X Y Pt Val) (a : acc b.1.1 b.2) (c : Cons pl (log b.1.1) b.1.2)
    (h : ∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad ((B.Pf Val).val z b)) :
    ∀ j, lists b.1.1 j → Good ((B.Pf Val).val (zs b.1.1 j (r b.1.1 j)) b) (b.2 (zs b.1.1 j (r b.1.1 j))) :=
  listed_proofs_link B 𝒵 shows log acc Bad lists zs r op Acc In Good RB val b a c h
/-- Any reading can list its answers, at no cost in lookups, and keeps its value within L and L₂ lookups; so the
branch with 80LΣ² applies to Pf and Rd. -/
theorem listing {Lab : Type} [Fintype Lab] {pl : X → Pl} {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ) (sh : Pl → Prop) (L L₂ : ℕ)
    (Γ0 : 0 < Γ) (h : ∀ z g D π, ¬ sh π → (R.rd z g).count (lk pl D) π ≤ 1) :
    (R.trace sh L L₂).Lists (fun π => if sh π then Γ else 1) (L * 1 + L₂ * Γ) ∧ ∀ z g f,
      (R.rd z g).uses f (¬ sh ·) ≤ L → (R.rd z g).uses f sh ≤ L₂ →
      (((R.trace sh L L₂).rd z g).eval f).2 = some ((R.rd z g).eval f) :=
  ⟨R.trace_lists sh L L₂ Γ0 h, fun z g f => (((R.rd z g).trace_spec sh L L₂ _ le_rfl).2.2 f).2.2⟩
/-- The value of the N-reading Blk.Rd under Cons; bud says that the cap does not fire. -/
theorem block_read_bound {Lab L J : Type} {pl : X → Pl} {R Γ : ℕ} {B : Blk pl Y Pt Tab R Γ} {log D : DB X Y} (c : Cons pl log D)
    {pay : Pt → Prop} (v0 : Val) {t : Pt → Tr Pl X Y L} {links : L → List (ℕ × Y)} {N : ℕ}
    (out : L × List (Option (View Pt Tab Val R × Val)) → Lab) {z : Pt} (p : pay z) (g : Pt → Val)
    (f : (t z).found (lk pl log)) (js : List J) (zs : J → ℕ → Pt) (r : J → ℕ) (y : J → Y)
    (e : links ((t z).eval (lk pl log)) = js.map fun j => (r j, y j)) (hn : js.length ≤ N)
    (l : ∀ j ∈ js, B.Logged log (zs j) (r j) ∧ log (B.call (zs j (r j))) = some (y j) ∧ ∀ i, ¬ pay (zs j i))
    (bud : ∀ π g', (t z).count (lk pl D) π + (js.map fun j => (B.bd (Val := Val) g' (r j, y j)).count (lk pl D) π).sum ≤ N) :
    ((B.Rd pay v0 t links N out).rd z g).eval (lk pl D) = some (out ((t z).eval (lk pl log),
      js.map fun j => some ((B.pf (zs j (r j)) g).eval (lk pl D), g (zs j (r j))))) :=
  Blk.rd_log c v0 out p g f js zs r y e hn l bud
/-- If h_* is a cut of h, the event of Find says that its output is a collision of h_*. -/
theorem find_pair {σ : Sig} (I : Inst σ) {cut : I.M.Dg → I.M.Dg} (e : ∀ m, I.M.hw m = cut (I.M.h m)) (o) :
    (I.M.CoT o.1 o.2.1 o.2.2 ∨ I.M.CoB o.1 o.2.1 o.2.2) ↔ I.M.Coll I.M.hw (I.pair o) := I.pair_iff e o
/-- The engine bound for tagged forms.  Tag, Miss and X₀ are data; x bounds the mean of Σ⟨Π_u X₀ Π_u⟩. -/
theorem tag_bound_engine {σ : Sig} {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {M : Key → QueryEngine.Data σ}
    (S : ∀ κ, Std (M κ)) (T : ∀ κ, Tagd (M κ)) (φ : Key → σ.Hs) (u1 : ∀ κ, ‖φ κ‖ ^ 2 = 1) {e δ B x Cd Ch Cf X : ℝ} {cm : ℕ → ℝ}
    {Φ : FPar} {r t lb : ℕ} (h : ∀ κ, (M κ).Hyp r 1 t lb) (s : ∀ κ, (S κ).Hyp e cm) (g : ∀ κ, (T κ).Hyp (S κ) δ)
    (f : ∀ κ, ((T κ).ops (S κ)).Fit Φ cm r t) (f1 : ∀ κ, (S κ).ops.F1 (φ κ) ≤ B)
    (hx : ∑ κ, π κ * ∑ u, ‖(T κ).X0 (pj ((M κ).occ u) (φ κ))‖ ^ 2 ≤ x)
    (a : AdvIn π (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) cm r 1 Cd Ch)
    (c : AdvRun π (fun κ => ⟨M κ, (T κ).ops (S κ), φ κ⟩) Φ lb (fun κ => Inst.plain ⟨M κ, (T κ).ops (S κ), φ κ⟩ Φ 1) Cf X) :
    (∀ κ, (grid Φ.J lb ((((T κ).ops (S κ)).eng Φ (φ κ)).game (Inst.plain ⟨M κ, (T κ).ops (S κ), φ κ⟩ Φ 1))).Valid (M κ).h) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (M κ).occ u b) (φ κ)‖ ^ 2
      ≤ B + ∑ i ∈ range r, cm i * (Cd + i * Ch) + x + Φ.ζ + (Φ.J / 2 * (lb * Cf) + X) + (δ + δ ^ 2) :=
  tagged_form_bound π0 π1 S T φ u1 h s g f f1 hx a c
/-- The mean of Σ⟨Π_u X₀ Π_u⟩.  X₀ keeps the blocks β and kills φ; off the blocks in two, the label is constant on C. -/
theorem tag_bound_mean {B U J : Type} [Fintype B] [Fintype U] [Fintype J] {X0 : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (p : Proj X0) (β : B → J)
    (c : ∀ j, Commute (pj fun b => β b = j) X0) {φ : Reg B ℂ} (z : X0 φ = 0) (occ : U → B → Prop)
    (d : ∀ u u' b, occ u b → occ u' b → u = u') (two : J → Prop) (C : B → Prop)
    (k : ∀ u b b', β b = β b' → C b → C b' → occ u b → occ u b') :
    ∑ u, ‖X0 (pj (occ u) φ)‖ ^ 2 ≤ ‖pj (fun b => two (β b)) φ‖ ^ 2 + 2 * ‖pj (fun b => ¬ two (β b) ∧ ¬ C b) φ‖ ^ 2 :=
  x0_mean p β c z occ d two C k
/-- An instance for ANY keyed hashes and ANY program: the message is not fixed by the point, there are two columns,
h_d and h_* are cuts of h, and Brk reads its collision off the decoded columns.  Φ and P meet the hypotheses of
theorem programs, so the games are valid. -/
theorem instance_any {W K Rs Msg Dg : Type} {k : ℕ} [Fintype W] [Fintype K] [Field K] [CharP K 2] [DecidableEq K]
    [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] [Fintype Msg] [DecidableEq Msg] [Fintype Dg] [DecidableEq Dg]
    (out : W → Msg × Msg) {β : Bg} {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) (S : Key → AnyHashToy.Sys K Rs Msg Dg k)
    {𝒯 : Key → Two W X Y Dg (Vl K k Rs)} (f : ∀ κ, (𝒯 κ).Fl β.d) (B : ∀ κ, (f κ).Bud univ β.q β.qc β.Q) (rb : 1 ≤ β.rb)
    (st : ∀ κ, (𝒯 κ).q ≤ β.Qn) (hp : ∀ κ, ((S κ).ok.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)) {δ : ℝ} (δ0 : 0 < δ)
    (δ1 : δ ≤ 1 / 2) : ∃ (Φ : FPar) (P : EP), (Φ.J = ⌈Real.logb (5 / 4) 20⌉₊ ∧ P.Hyp ∧ P.ν = Φ.ν ∧
      ∀ κ, (AnyHashToy.U (S κ) out (f κ)).Ok β.p 2 0 (fun _ => 2) Φ 1 1 1 1) ∧ ∀ Cd Ch Cf Xc,
      AdvIn π (fun κ => (AnyHashToy.U (S κ) out (f κ)).inst) (fun _ => 2) 1 1 Cd Ch →
      AdvRun π (fun κ => (AnyHashToy.U (S κ) out (f κ)).inst) Φ 1 (fun κ => (AnyHashToy.U (S κ) out (f κ)).inst.amp Φ P (1 : ℕ)) Cf Xc →
      ∑ κ, π κ * (𝒯 κ).Pr ((S κ).acc out)
        ≤ 2.06 * β.Lam ^ 2 * β.p + 4 * Cd + (Φ.J / 2 * Cf + Xc + 2 * δ ^ 2) / 0.054375 / (1 - δ) ^ 2 :=
  AnyHashToy.works out π0 π1 S f B rb st hp δ0 δ1
/-- The output names n distinct candidates, among them every point with Sel.  Then at most n points are selected, and
after "add a uniform index j, keep the branch where candidate j has label u" the shift of j by the index of u₁
leaves n^(-1/2) Π_u M_Z φ at j = 0 and nothing elsewhere. -/
theorem candidates {σ : Sig} (M : QueryEngine.Data σ) {n : ℕ} [NeZero n] (cand : σ.A → Fin n → Option σ.Pt)
    (inj : ∀ a j j' z, cand a j = some z → cand a j' = some z → j = j') (all : ∀ z Z b, M.Sel z Z b → ∃ j, cand b.1 j = some z) :
    (∀ b, (univ.filter fun z => M.Sel z (M.lab z b) b).card ≤ n) ∧ ∃ idx : σ.Pt → σ.A → Fin n, ∀ (φ : σ.Hs) u j b,
      pj (fun b' => cand b'.1 (j + idx u.1 b.1) = some u.1 ∧ M.occ u b') φ b = if j = 0 then pj (M.occ u) φ b else 0 :=
  erase_index M cand inj all
/-- The step after 2018/904 used in the Forge bound, one direction.  j is the fresh function with the input, s the seed.  The queries O, O' agree off X; given j, X has mean at most δ. -/
theorem hidden_points {E J S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype J]
    [Fintype S] (π : J → S → ℝ) (π0 : ∀ j s, 0 ≤ π j s) (π1 : ∑ j, ∑ s, π j s = 1) {U O' : J → ℕ → E →ₗ[ℂ] E}
    {O X : J → S → ℕ → E →ₗ[ℂ] E} (u : ∀ j t, Uni (U j t)) (o : ∀ j s t, Uni (O j s t)) (o' : ∀ j t, Uni (O' j t))
    (e : ∀ j s t x, O j s t (x - X j s t x) = O' j t (x - X j s t x)) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hX : ∀ j t x, ∑ s, π j s * ‖X j s t x‖ ^ 2 ≤ δ * (∑ s, π j s) * ‖x‖ ^ 2) (ψ : J → E) (hψ : ∀ j, ‖ψ j‖ = 1)
    {A : J → S → E →ₗ[ℂ] E} (a : ∀ j s, Proj (A j s)) (T : ℕ) :
    ∑ j, ∑ s, π j s * ‖A j s (run (U j) (O j s) 0 T (ψ j))‖ ^ 2
      ≤ (√(∑ j, ∑ s, π j s * ‖A j s (run (U j) (O' j) 0 T (ψ j))‖ ^ 2) + 2 * T * √δ) ^ 2 :=
  hidden π π0 π1 u o o' e δ0 hX ψ hψ a T

end EngineResults
