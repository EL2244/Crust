import Cost.Proof.Range.View
/-! # Certificates for the solvers of the base game (`lean/Cost/Statement/RangeKeys.lean`) -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
variable (F : Form)

/-- The steps of a move in `Range.steps`. -/
def perMove (g W : ℕ) : ℕ := (F.N + 8) * F.Λ * 2 ^ 33 + 2 ^ 42 + F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + ((F.N + 2) * F.Λ + 2 ^ 8) * (2 ^ 10 * g) +
  2 ^ 7 * toll g (W + 2 ^ 19) + 2 ^ 14 * W
/-- The first step, a move and the last step fit `Range.steps`, with `z` more for a move. -/
def Budget {G : Setting} [Data G.Γ.Sig] (g W z n₀ f : ℕ) (out : Forgery G → ℕ) : Prop := ∃ k, n₀ + 2 ^ 18 + k ≤ 2 ^ 42 + F.n * 2 ^ 36 + 2 ^ 14 * toll g (2 ^ 11) + F.N * 2 ^ 31 ∧
  f + W ≤ perMove F g W + z ∧ ∀ a m o, a.sigs.length ≤ m → (code a).size ≤ o → 2 * out a ≤ k + (m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * o + 2 ^ 4 * toll g (o + 2 ^ 19))
abbrev Base (G : Setting) (I' Q' : Type) (R' : Q' → Type) (α' : Type) := Plays ((Rho × Mat) × Keys G) (Move G) Move.Reply (Forgery G) I' Q' R' α'
variable [Fine F]
def MsisCert : Prop := ∃ M : Reduction, M.size ≤ 2 ^ 20 ∧ M.ans = .comp .ask (.ite (.comp .fst .fst) (.pair (.num 1) .fst) .fst) ∧
  ∀ g W, ∃ (P : Base F.G (Rho × Mat) _ (Plain F.G) (Vec 5 Fq × Vec 6 Fq)) (n₀ f : ℕ) (out : _),
    Cert (wire (Plain F.G) g (long g)) M P Move.isHash (Fit W) Shows (known (num 0)) ⟨n₀, wide F, 2 ^ 17, 0⟩ (fun _ => f) (fun y => queryFee g (code y)) out (fun _ => 0) ∧
    Budget F g W 0 n₀ f out ∧ ∀ A, World.rom.msis65 (toMsis A) ≤ (World.romWith (Side.law (G := F.G))).msis65 (P.run A)
/-- The steps do not depend on the price of requests or on the bound on replies. -/
def EufCert : Prop := ∀ i : Party F.G, ∃ M : Reduction, M.size ≤ 2 ^ 20 ∧ M.ans = .comp .ask (.pair (.num 0) (.ite (.comp .fst .fst) (.pair (.num 1) .fst) .fst)) ∧
  ∀ g W, ∃ P : Base F.G Instance _ (Signs F.G) (Bytes × Sig), (∀ ζ, Monotone ζ → ∀ ρ, 2 ^ 17 ≤ ρ → ρ ≤ wide F → ∃ (n₀ f : ℕ) (out : _),
    Cert (wireAt ρ (Signs F.G) g (signed g ζ)) M P Move.isHash (Fit W) Shows (known (num 0)) ⟨n₀, wide F, 2 ^ 17, 0⟩ (fun _ => f) (fun y => queryFee g (code y)) out (fun _ => 0) ∧
    Budget F g W (ζ (W + 3)) n₀ f out) ∧ ∀ A, (stock F.L).euf World.rom.env (toEuf A i) = (World.romWith (Side.law (G := F.G))).euf65 false F.L (P.run A)
/-- The state of a lattice solver holds the two tables where `tableAns` reads them. -/
def Laid (G : Setting) (t : Val) : Prop := ∃ tbl rest u rest' hs n T, t = pair (pair tbl rest) (pair (pair u rest') hs) ∧ Tbl n T tbl ∧
  ∀ key : Val, (padded G.b).Holds (u.get key.path)
def LatticeCert : Prop := ∀ (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U), (∃ M : Reduction, M.size ≤ 2 ^ 24 + 2 ^ 22 ∧ M.host.size ≤ 2 ^ 22 ∧ M.ans = tableAns ∧
    ∀ g W, ∃ (P : Base F.G Instance _ (Plain F.G) Prop) (n₀ f : ℕ) (out : _), Cert (wire (Plain F.G) g (long g)) M P Move.isHash (Fit W) Shows (tables F.r.b)
      ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ (fun _ => f) (fun y => queryFee g (code y)) out (fun _ => (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) ∧
      Budget F g W 0 n₀ f out ∧ (∀ s t, P.S s t → Laid F.G t) ∧
      ∀ A, World.rom.mlwe65 (Short.keyProg F.r.widths (toOne E A τ)) = (World.romWith (Side.law (G := F.G))).mlwe65 fun a t => P.run A (a, t)) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 24 + 2 ^ 22 ∧ M.host.size ≤ 2 ^ 22 ∧ M.ans = tableAns ∧
    ∀ g W, ∃ (P : Base F.G Instance _ (Plain F.G) World.Target) (n₀ f : ℕ) (out : _), Cert (wire (Plain F.G) g (long g)) M P Move.isHash (Fit W) Shows (tables F.r.b)
      ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ (fun _ => f) (fun y => queryFee g (code y)) out (fun _ => (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) ∧
      Budget F g W 0 n₀ f out ∧ (∀ s t, P.S s t → Laid F.G t) ∧
      ∀ A, World.rom.stmsis65 (Short.sisOn (Short.hintLaw F.r.widths) (toOne E A τ)) = (World.romWith (Side.law (G := F.G))).stmsis65 fun a t => P.run A (a, t)

/-! ## Tools -/
section
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {good : (x : Q) → R x → Prop}
omit [Fine F]
theorem under_true : ∀ p : Prog Q R β, Under good (fun _ => True) p
  | .ret _ => trivial | .draw _ k => fun b _ => under_true (k b) | .ask _ k => fun r _ => under_true (k r)
theorem Under.each {T : β → Prop} : ∀ {n : ℕ} {f : Fin n → Prog Q R β}, (∀ i, Under good T (f i)) → Under good (fun v => ∀ i, T (v i)) (each n f)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => Under.bind (fun a ha => Under.bind (fun v hv i => by cases i using Fin.cases; exacts [ha, hv _]) (Under.each fun i => h i.succ)) (h 0)
theorem Under.via {good' : (x : Q') → R' x → Prop} {T : β → Prop} {ι : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Under good' (good x) (ι x)) :
    ∀ {p : Prog Q R β}, Under good T p → Under good' T (p.via ι)
  | .ret _, u => u | .draw _ _, u => fun b hb => Under.via h (u b hb) | .ask x _, u => Under.bind (fun r hr => Under.via h (u r hr)) (h x)
end
variable {F}
omit [Fine F] in
theorem spares_under (a : Rho × Mat) (s : State F.G) (κ l) : Under (R := Need.Ans) (fun y r => Good (F := F) (.inl y) r)
    (fun r : Option (Party F.G → Lot F.G → Dealt × Pair × (Fin 17 → Fq)) × State F.G => ∀ v ∈ r.1, ∀ i b, Little 24 (v i b).2.1) (act s κ l a .spares) := by
  have one (p : Prop) [Decidable p] (e : Label F.G) : Under (R := Need.Ans) (fun y r => Good (F := F) (.inl y) r) (fun v : Dealt × Pair × (Fin 17 → Fq) => Little 24 v.2.1)
      (if p then call (Need.spare e l) else pure 0) := by
    split_ifs
    exacts [fun r h => h, ⟨fun _ => (by decide : (code (0 : ℤ)).size ≤ 24), fun _ => (by decide : (code (0 : ℤ)).size ≤ 24)⟩]
  rw [act]; split
  · split_ifs
    · rename_i d _ _
      have all := Under.each (n := F.N) (T := fun v : Fin F.Λ → Dealt × Pair × (Fin 17 → Fq) => ∀ b, Little 24 (v b).2.1) fun i =>
        Under.each (n := F.Λ) fun b => one (i ∉ F.C ∧ d.Spare i b) (κ, i, b)
      exact Under.bind (fun v hv _ e => Option.some.inj e ▸ hv) all
    · exact nofun
  · exact nofun
omit [Fine F] in
theorem host_under (a : Rho × Mat) (x : Move F.G) (s : State F.G) : Under Good (fun r => Shows x r.1) (host a x s) := by
  have easy {x : Move F.G} (h : ∀ r, Shows x r) : Under Good (fun r => Shows x r.1) (host a x s) := by
    rw [show (fun r : x.Reply × State F.G => Shows x r.1) = fun _ => True from funext fun r => eq_true (h _)]; exact under_true _
  obtain _ | _ | ⟨κ, l, y⟩ | _ := x
  case ask =>
    cases y
    case spares =>
      rw [host]; split_ifs
      · exact nofun
      · exact Under.via (good' := Good) (ι := fun y => call (R := RangeKeys.Below F.G) (Sum.inl y)) (fun y r h => h) (spares_under a s κ l)
    all_goals exact easy fun _ => trivial
  all_goals exact easy fun _ => trivial
omit [Fine F] in
theorem host_shows {W y a s x v c n} (h : Ex lib 0 (needPort F W y) v (host a x s) (after F W) c n) :
    Ex lib 0 (needPort F W y) v (host a x s) (fun r z => after F W r z ∧ Shows x r.1) c n :=
  ⟨(Sim.under (J := needPort F W y) (good := Good) (fun _ _ _ u => u.2) h.out (host_under a x s)).mono fun _ _ _ ⟨⟨u, l⟩, v⟩ => ⟨⟨u, v⟩, l⟩⟩
omit [Fine F] in
theorem caps {A : Adversary F.G} {x : Caps} (h : Capped A x) (i) : Law.Calls (!Move.isHash ·) (A i) x.qS ∧ Law.Calls (bad x) (A i) 0 ∧
    Leaves (fun f => f.sigs.length ≤ x.m ∧ (code f).size ≤ x.o) (A i) := ⟨h.1.1 i, (h.2 i).1, leaves_and (h.1.2 i) (h.2 i).2⟩
/-- From a certificate and its budget to the cost in the claim. -/
theorem runs_of {I' Q' α' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] [Faithful Q'] [Faithful α'] {g : ℕ} {more M}
    {P : Base F.G I' Q' R' α'} {φ n₀ w f z D out room} {x : Caps} {ok : Val → Prop}
    (C : Cert (wire R' g more) M P Move.isHash (Fit x.w) Shows φ ⟨n₀, wide F, 2 ^ 17, w⟩ (fun _ => f) (fun y => queryFee g (code y)) out room)
    (B : Budget F g x.w z n₀ f out) (hD : ∀ s t, P.S s t → room s ≤ D) (hok : ∀ s t, P.S s t → Quickly F R' g (library g more) M t →
      Stays R' (library g more) (2 ^ 17) D (fun _ => w) M φ {y : Move F.G | ¬ y.isHash ∧ (code y).size ≤ x.w ∧ Neat y} t → ok t)
    {A : Adversary F.G} (hA : Capped A x) : M.Costs I' α' R' (library g more) Move.isHash (2 ^ 17) (wide F) A (2 ^ 18) (steps F g x + x.qS * z) ok ∧
      ∀ i : I', (code i).size ≤ 2 ^ 18 → Close (2 ^ 17) 0 (P.run A i) ((around R' (library g more) M I' α').run A i) := by
  have : Nonempty (Forgery F.G) := some_leaf (A (Classical.arbitrary _))
  obtain ⟨k, b₁, b₂, b₃⟩ := B
  refine Cert.sound (ρ := 2 ^ 17) C (bad := bad x) (N := x.qS * (f + x.w) + (k + (x.m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19)))) wide_min hD
    (fun y hy hb => (fits hy hb).symm) (fun s t hs u v => hok s t hs (fun y hy => Ends.mono (fun _ _ u => ⟨u.1.trans (by beta_reduce; unfold queryFee; omega), u.2⟩) (u y hy))
      ⟨v.1, fun y hy => v.2 y ⟨hy.1, hy.2.2, hy.2.1⟩⟩) ?_ fun i => ⟨(caps hA i).2.1, Charged.of_calls (bad := bad x) (fun y hy hb => by
        have := (fits hy (by simpa using hb)).1; omega) (caps hA i).1 (caps hA i).2.1 (spends_mono (fun a u => b₃ a _ _ u.1 u.2) (Short.spends_of_leaves (caps hA i).2.2))⟩
  have := Nat.mul_le_mul_left x.qS b₂
  rw [Nat.mul_add x.qS (perMove ..)] at this
  simp only [steps, perMove] at *; omega
end Cost.Range
