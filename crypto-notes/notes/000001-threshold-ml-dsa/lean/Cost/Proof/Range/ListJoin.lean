import Cost.Proof.Range.ListClaims
import Cost.Proof.Range.SeedTop
import Cost.Proof.Range.InnerRank
/-! # The layers over the solvers below -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Circuit Shape
open Cost.Nilas (left beside)
open Seeds (More Draw Noted layer seeds seedAns drawLaw)
variable {P : Pool} {g ρ : ℕ} {β γ I' α' : Type}

/-! ## Further oracles -/
def side : (x : Bytes ⊕ Side P.inner.G) → Prog (Bytes ⊕ Most P) (Plain P) (Range.Plain P.inner.G x)
  | .inl y => call (R := Plain P) (.inl y) | .inr z => call (R := Plain P) (.inr (.more (.side z)))
def most : (x : Bytes ⊕ More P.inner.G) → Prog (Bytes ⊕ Most P) (Plain P) (Seeds.Plain P.inner.G x)
  | .inl y => call (R := Plain P) (.inl y) | .inr z => call (R := Plain P) (.inr (.more z))
def drawing (z : Draw P.inner.G) : Prog (Bytes ⊕ Most P) (Plain P) (Blocks × (Fin 17 → Fq)) := call (R := Plain P) (.inr (.more (.draw z.e z.σ)))
def grouped (P : Pool) : Grouped (Most.law (P := P)) (More.law (G := P.inner.G)) (Spots.law (P := P)) :=
  ⟨fun | .inl z => .more z | .inr (.first x) => .first x | .inr (.pad j r) => .pad j r, by rintro (x | x | ⟨_, _⟩) (y | y | ⟨_, _⟩) e <;> cases e <;> rfl,
    by rintro (_ | _ | _) <;> rfl, fun _ => PMF.map_id _, by rintro (_ | _) <;> exact PMF.map_id _⟩
variable [Sound P]
theorem sim_side {T : β → γ → ℕ → Prop} {p : Prog _ (Range.Plain P.inner.G) β} {m : Cost.Run γ} (h : Sim 0 (wire (Range.Plain P.inner.G) g (long g)) T p m) :
    Sim 0 (wireAt ρ (Plain P) g (longest g)) T (p.via side) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    have fits : ∀ (x : Bytes ⊕ Side P.inner.G) (r : Range.Plain P.inner.G x), (code r).size ≤ 2 ^ 17 := by
      rintro (_ | _ | _ | _) r
      exacts [(out_size r).le.trans (by decide), (Nilas.dig_size r).trans (by decide), (cover_size (F := P.form) r).trans (by decide), by
        have := Nilas.dig_size r.1; have := cover_size (F := P.form) r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega]
    have f : toll g (code x).size + longest g (code x) = toll g (code x).size + long g (code x) := congrArg _ (by
      rcases x with y | z
      · rw [longest, Seeds.longer_side]; split_ifs; exacts [(long_h _).symm, rfl]
      · exact (if_neg (by rcases z with _ | _ | _ <;> simp [code, Val.fst, Val.snd, Val.nat])).trans (Seeds.longer_side (.inr z)))
    rcases x with y | z
    · exact Sim.ask (J := wireAt ρ (Plain P) g (longest g)) (x := .inl y) hc fun r w hr => (ih r w ⟨hr.1, hr.1 ▸ fits (.inl y) r⟩).mono fun a y j u => (congrArg (fun n => T a y (j + n)) f).mpr u
    · exact Sim.ask (J := wireAt ρ (Plain P) g (longest g)) (x := .inr (.more (.side z))) hc fun r w hr => (ih r w ⟨hr.1, (congrArg Val.size hr.1).trans_le (fits (.inr z) r)⟩).mono
        fun a y j u => (congrArg (fun n => T a y (j + n)) f).mpr u
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem drawing_ex (z : Draw P.inner.G) : Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (num 1) (code z)) (drawing z) asCode .ask (1482 * g + 2000) :=
  (Seeds.ask_at (R' := Plain P) (.inr (.more (.draw z.e z.σ)))).mono (fun _ _ => id) (by
    have := label_size' (F := P.form) z.e; have := op_size z.σ
    have s : (code z).size ≤ 980 := by change Nat.size 3 + 1 + ((code z.e).size + (code z.σ).size + 1) + 1 ≤ _; rw [show Nat.size 3 = 2 by decide]; omega
    change 2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + longest g (pair (num 1) (code z)) ≤ _
    rw [toll_short (by omega), longest, if_neg (show ¬ 4 ≤ (pair (num 1) (code z)).snd.fst.nat from (by decide : ¬ 4 ≤ 3)), Seeds.longer, if_pos ⟨rfl, rfl⟩]; omega)
omit [Sound P] in
theorem spotted_ex (z : Spots P) : Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (num 1) (code z)) (spotted z) asCode .ask (toll (2 * g + 2 ^ 16) (code z).size) := by
  have l : 2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 0 ≤ toll (2 * g + 2 ^ 16) (code z).size := by
    have := Nat.mul_le_mul_left g (show (2 + (code z).size + 1) / 1088 + 2 ≤ 2 * ((code z).size / 1088 + 2) by omega)
    simp only [toll, Nat.add_mul (2 * g), Nat.mul_assoc 2 g, Nat.mul_left_comm g 2] at *; omega
  cases z
  · exact (Seeds.ask_at (R' := Plain P) (.inr (.first _))).mono (fun _ _ => id) (le_of_eq_of_le (congrArg _ (if_pos (show 4 ≤ 5 by decide))) l)
  · exact (Seeds.ask_at (R' := Plain P) (.inr (.pad ..))).mono (fun _ _ => id) (le_of_eq_of_le (congrArg _ (if_pos (show 4 ≤ 6 by decide))) l)

/-! ## The layer for seeds over a solver that serves no signature -/
abbrev Asked (W : ℕ) (y : Down P) : Prop := Seeds.Fit W y ∧ ∀ i m, y ≠ .base (.sign i m)
abbrev Shown' (y : Down P) (r : y.Reply) : Prop := ∀ x, (e : y = .base x) → Shows x (e ▸ r :)
abbrev light (P : Pool) (g W : ℕ) : ℕ := 2 ^ 42 + 2 ^ 18 * g + 2 ^ 7 * toll g (W + 2 ^ 19) + 2 ^ 14 * W + P.Λ * 2 ^ 32 + 2 ^ 30 + 2 ^ 6 * W
abbrev dear (P : Pool) (g : ℕ) : ℕ := P.N * P.Λ * (2 ^ 33 + 2 ^ 10 * g) + P.Λ * 2 ^ 36
def isSign {G : Setting} : Move G → Bool | .sign .. => true | _ => false
theorem layer_quiet {G : Setting} {r k} (E : Fin G.f ↪ Party G) (S) (y : Full.Move G (dealing G r k)) (h : ∀ i m, y ≠ .base (.sign i m)) (s) :
    Law.Calls (Sum.elim isSign fun _ => false) ((layer E S).host y s) 0 := by
  refine Full.calls_map' _ (Full.calls_serve (o := onBelow isSign) (fun x T => ?_) ((Full.plays_calls E isSign y s.1).mono ?_).law _)
  · rcases x with x | z
    · exact .map (.call _)
    · cases z <;> first | exact .map (.call_zero rfl _) | (simp only [Seeds.held]; cases T _; exacts [fun _ => trivial, trivial])
  · rcases y with (_ | _ | _ | ⟨i, m⟩) | _ | _ | _ | _ <;> first | exact le_rfl | exact absurd rfl (h i m)
theorem layer_shows {G : Setting} {r k} (E : Fin G.f ↪ Party G) (S) (x : Move G) (s) :
    Range.Under (R := Seeds.Under G) (fun | .inl y, r => ¬ y.isHash → Shows y r | .inr _, _ => True) (fun r => ¬ x.isHash → Shows x r.1) ((layer (r := r) (k := k) E S).host (.base x) s) :=
  fun _ h => h
theorem below_cert [Data I'] [Data α'] {M N : Reduction} {U : Base P.inner.G I' _ (Range.Plain P.inner.G) α'} {φ : Shape} {W n₀ w : ℕ} {f out room}
    {S : Rep (Noted P.inner.G (dealing P.inner.G P.r P.k))}
    (C : Cert (wire (Range.Plain P.inner.G) g (long g)) M U Move.isHash (Asking W) Shows φ ⟨n₀, wide P.form, 2 ^ 17, w⟩ f (fun y => queryFee g (code y)) out room)
    (hf : ∀ y, f y + W ≤ kindFee P.form g W y) (hφ : ∀ t, φ.Writes keyBits t t w) (hS : ∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds (.plain P.inner) s.1.shown t)
    (D : ∀ τ ζ, Over (movePort (fun _ : Draw P.inner.G => Blocks × (Fin 17 → Fq)) (Move.isHash (G := P.inner.G)) (Range.Fit W) Shows (wide P.form) f τ ζ) N (layer (G := P.inner.G) P.first S)
      Full.Move.isHash (Seeds.Fit W) (fun _ _ => True) (.node (.table (num 0) Seeds.seeded) (known (num 0))) ⟨2 ^ 47 + 2 ^ 30, wide P.form, 0, (P.N * P.Λ + 1) * 2 ^ 23⟩ 1
      (fun y => Seeds.sends f y + P.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + if Seeds.isSeeds y then P.N * P.Λ * 2 ^ 39 else 0) (fun _ => 10) Eq fun s => #{e | s.1.shown e ≠ none} * 2 ^ 22 + 1) :
    Cert (wireAt (2 ^ 21) (Plain P) g (longest g)) (stacked N M isQuery .ask (seedAns M.ans .ask)) ((layer (G := P.inner.G) P.first S).on (U.via side) drawing) Full.Move.isHash (Asked W) Shown'
      (Seeds.atop φ) ⟨n₀ + (2 ^ 47 + 2 ^ 30) + 20, wide P.form, 2 ^ 21, (P.N * P.Λ + 1) * 2 ^ 23 + (2 * 1 + 1) * w + 1⟩
      (fun y => light P g W + (if heavy y then dear P g else 0) + if Seeds.isSeeds y then P.N * P.Λ * 2 ^ 39 else 0) (fun y => Seeds.queryFees g (code y))
      (fun a => out a + (code a).size + 30) fun s => #{e | s.1.1.shown e ≠ none} * 2 ^ 22 + 1 + room s.2 + 1 := by
  have D := D (fun y => queryFee g (code y)) fun _ => 1482 * g + 2000
  have cut {δ : Type} {v p} {r : Rep δ} {c n Γ} (h : Ex lib 0 (movePort (fun _ : Draw P.inner.G => Blocks × (Fin 17 → Fq)) Move.isHash (Range.Fit W) Shows (wide P.form) f
      (fun y => queryFee g (code y)) (fun _ => 1482 * g + 2000) Γ) v p r c n) (u : Law.Calls (Sum.elim isSign fun _ => false) p 0) : Ex lib 0 (movePort (fun _ : Draw P.inner.G =>
      Blocks × (Fin 17 → Fq)) Move.isHash (Asking W) Shows (wide P.form) f (fun y => queryFee g (code y)) (fun _ => 1482 * g + 2000) Γ) v p r c n :=
    ⟨Sim.within (J := movePort _ Move.isHash (Range.Fit W) Shows (wide P.form) f (fun y => queryFee g (code y)) (fun _ => 1482 * g + 2000) Γ) (J' := movePort _ Move.isHash (Asking W) Shows (wide P.form) f (fun y => queryFee g (code y)) (fun _ => 1482 * g + 2000) Γ)
      (fun x _ a b => And.intro a.1 fun y e => (a.2 y e).imp id fun t => ⟨t, by rintro i m rfl; subst e; cases b⟩) rfl rfl h.out u⟩
  refine (Seeds.seeded_at (V := P.inner) (fine' := Asked W) (good := Shown')
    (f' := fun y => Seeds.sends f y + P.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + if Seeds.isSeeds y then P.N * P.Λ * 2 ^ 39 else 0) (C.via (ι := side) sim_side) drawing_ex hφ hS
    ⟨fun i => cut (D.first i) trivial, fun Γ y s t hy hf hs => ⟨?_⟩, fun a s t hs => cut (D.last a s t hs) trivial, D.room⟩).mono (fun _ => id) (fun y hy h => ?_) fun _ _ => le_rfl
  · have a := (cut (D.host Γ y s t hy hf.1 hs) (layer_quiet _ _ y hf.2 s)).out
    by_cases e : ∃ x, y = .base x
    · obtain ⟨x, rfl⟩ := e
      exact (Sim.under (by rintro (_ | _) _ _ u; exacts [u.2, trivial]) a (layer_shows _ S x s)).mono fun _ _ _ ⟨⟨⟨b, _, c⟩, d⟩, u⟩ => ⟨⟨b, fun _ e => by cases e; exact u hy, c⟩, d⟩
    · exact a.mono fun _ _ _ ⟨⟨b, _, c⟩, d⟩ => ⟨⟨b, fun x u => absurd ⟨x, u⟩ e, c⟩, d⟩
  · have n := Nat.mul_le_mul_right (2 ^ 33 + 2 ^ 10 * g) (Nat.le_mul_of_pos_left P.Λ (Sound.out (P := P)).1.2.1)
    have : Seeds.sends f y ≤ 2 ^ 42 + 2 ^ 18 * g + 2 ^ 7 * toll g (W + 2 ^ 19) + 2 ^ 14 * W + if heavy y then dear P g else 0 := by
      rcases y with (x | _ | ⟨κ, l, x⟩ | ⟨i, m⟩) | _ | _ | ⟨κ, l⟩ | _ <;> first | exact Nat.zero_le _ | exact absurd rfl hy | exact absurd rfl (h.2 _ _) | skip
      · have := hf (.ask κ l x); cases x <;> simp only [Seeds.sends, kindFee, lots, dealt', heavy, dear, if_true, Bool.false_eq_true, if_false] at * <;> omega
      · have := hf (.ask κ l .spares); simp only [Seeds.sends, kindFee, lots, dealt', heavy, dear, if_true] at *; omega
    simp only [light]; omega

/-! ## The laws -/
omit [Sound P] in
theorem via_on {I₁ Q₁ α₁ I Q α Z Q' Q'' : Type} {R₁ : Q₁ → Type} {R : Q → Type} {V : Z → Type} {R' : Q' → Type} {R'' : Q'' → Type} (U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α)
    (B : Plays I Q R α I' Q' R' α') (ι : (x : Q') → Prog Q'' R'' (R' x)) (lo : (z : Z) → Prog Q'' R'' (V z)) (A : I₁ → Prog Q₁ R₁ α₁) (i : I') :
    (U.on (B.via ι) lo).run A i = ((B.first i).via (left V) >>= fun y => (U.run A y.1).serve (beside V B.host) y.2 >>= fun r => (B.last r.1 r.2).via (left V)).via
      fun | .inl x => ι x | .inr z => lo z := by
  have e {δ : Type} (p : Prog Q' R' δ) : (p.via (left V)).via (fun | .inl x => ι x | .inr z => lo z) = p.via ι :=
    (Common.via_via ..).trans (congrArg (Prog.via · p) (funext fun x => Common.via_call ..))
  simp only [run_on, Common.via_bind, Common.via_serve, e]
  refine congrArg _ (funext fun y => congrArg (fun h => Prog.serve h _ _ >>= _) (funext fun x => funext fun s => ?_))
  rcases x with x | z
  exacts [(e _).symm, ((Common.via_map ..).trans (congrArg _ (Common.via_call ..))).symm]
omit [Sound P] in
theorem on_via {I₁ Q₁ α₁ I Q α Z Q₀ Q' Q'' : Type} {R₁ : Q₁ → Type} {R : Q → Type} {V : Z → Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α) (B : Plays I Q R α I' Q₀ R₀ α') (ι : (x : Q₀) → Prog Q' R' (R₀ x)) (lo : (z : Z) → Prog Q' R' (V z)) (κ : (x : Q') → Prog Q'' R'' (R' x)) :
    (U.on (B.via ι) lo).via κ = U.on (B.via fun x => (ι x).via κ) fun z => (lo z).via κ := by
  have m : (fun x s => ((B.via ι).mid lo x s).via κ) = (B.via fun x => (ι x).via κ).mid fun z => (lo z).via κ :=
    funext fun | .inl _ => funext fun _ => Common.via_via .. | .inr _ => funext fun _ => Common.via_map ..
  simp only [Plays.on, Plays.via, Common.via_bind, Common.via_map, Common.via_serve, Common.via_via] at m ⊢
  rw [m]
omit [Sound P] in
theorem layer_law {I₁ Q₁ α₁ I Q α Z Z₁ Z₂ : Type} {R₁ : Q₁ → Type} {R : Q → Type} {V : Z → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {ν : (z : Z) → PMF (V z)} {ν₁ : (z : Z₁) → PMF (V₁ z)}
    {ν₂ : (z : Z₂) → PMF (V₂ z)} (H : Grouped ν ν₁ ν₂) (U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z₂) (Two R V₂) α) (B : Plays I Q R α I' (Bytes ⊕ Z₁) (Two (fun _ => Out) V₁) α')
    {T : I → Prog Q R α} {A : I₁ → Prog Q₁ R₁ α₁} (h : ∀ i, Ladder.Same (T i) (aside ν₂ (U.run A i))) (i : I') :
    Ladder.Same (aside ν₁ (B.run T i)) (aside ν ((U.on (B.via fun x => H.sort (.inl x)) fun z => H.sort (.inr z)).run A i)) := by
  have one : Ladder.Same (B.run T i) (B.run (fun j => aside ν₂ (U.run A j)) i) := .right (B.first i) fun y => .left (Prog.Same.serve (h y.1) _ _) _
  rw [via_on]
  exact .trans (Prog.Same.map (Prog.Same.serve (one.trans (.of_eq (run_aside B _ i))) _ _) _)
    (.trans (H.aside _).symm (.of_eq (congrArg (fun f => aside ν (Prog.via f _)) (funext fun | .inl _ | .inr _ => rfl))))
theorem whole_law (hL : LateLaw P) {S S'} (U : Base P.inner.G I' _ (Range.Plain P.inner.G) α') (A : Hashed.Adversary P.B P.X) (i : I') :
    Ladder.Same (aside Side.law (U.run (start A) i)) (aside Most.law (((late S').on ((layer (G := P.inner.G) P.first S).on (U.via side) drawing) spotted).run A i)) := by
  have a : (fun x => (grouped P).sort (Q := Bytes) (R := fun _ => Out) (.inl x)) = most := funext (by rintro (_ | _) <;> rfl)
  have b : (fun z => (grouped P).sort (Q := Bytes) (R := fun _ => Out) (.inr z)) = spotted := funext (by rintro (_ | _) <;> rfl)
  have c : (fun x => (Seeds.more (G := P.inner.G) x).via most) = side := funext (by rintro (_ | _) <;> rfl)
  have one := layer_law (grouped P) (late S') ((layer (G := P.inner.G) P.first S).on (U.via Seeds.more) Seeds.drawPlain) (hL S' A) i
  simp only [a, b, on_via, c] at one
  exact (Seeds.plain_law (G := P.inner.G) (S := S) Seeds.layerLaw _ i U).trans one
end Cost.Range.Lists
