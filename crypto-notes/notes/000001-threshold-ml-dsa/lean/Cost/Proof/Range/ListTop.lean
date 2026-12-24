import Cost.Proof.Range.ListJoin
import Cost.Proof.Range.ListRoom
import Cost.Proof.Range.ListClaims
import Cost.Proof.Range.ListBound
import Cost.Proof.Range.ListTidy
/-! # The counted claim on range keys with lists and digests -/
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
open Seeds (More Draw Noted layer seeds seedAns)
variable {P : Pool} {g : ℕ} {I' α' : Type}

def bad (x : Seeds.Caps) (y : Hashed.Move P.B P.X) : Bool := !y.isHash && (x.w < (code y).size ∨ ¬ Neat y)
theorem capped {x : Seeds.Caps} {y : Hashed.Move P.B P.X} (hy : ¬ y.isHash) (hb : bad x y = false) : Fit x.w y := by
  rw [bad, Bool.eq_false_iff.2 hy, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, not_or, not_not, not_lt] at hb; exact hb.symm
abbrev fullQuery : Code := .ite .fst (ap .eq .fst (.num 1)) (ap .sub (.num 2) (.comp .fst .snd))
theorem tells_full {G : Setting} {X : Full.Dealing G} (y : Full.Move G X) : Tells (code y) y.isHash fullQuery := by
  have t (j : ℕ) (v : Val) (h : 0 < j) (h' : j < 8) : run lib fullQuery (pair (num j) v) = pure (num (if num j = num 1 then 1 else 0), 1 + (1 + (Nat.size 1 + 1) + 1 + (j.size + 1 + (Nat.size 1 + 1)) + 1) + 1) :=
    run_then (x := num j) rfl (by simp; omega) rfl
  have u (j : ℕ) (v : Val) (b : Bool) (h : j < 4) (e : 2 ≤ j ↔ ¬ b) : Tells (pair (num 0) (pair (num j) v)) b fullQuery :=
    ⟨num (2 - j), 1 + (Nat.size 2 + 1 + 3 + 1 + (Nat.size 2 + j.size + 1) + 1) + 1, run_else rfl rfl, by
      have := Nat.size_le.2 (show j < 2 ^ 2 from h); rw [show Nat.size 2 = 2 by decide]; omega, by rw [← e, num.injEq]; omega⟩
  rcases y with (_ | _ | _ | _) | _ | _ | _ | _
  iterate 4 exact u _ _ _ (by simp) (by simp [Full.Move.isHash, Move.isHash])
  all_goals exact ⟨_, _, t _ _ (by simp) (by simp), by dsimp only; decide, by simp [Full.Move.isHash]⟩
variable [Sound P]
theorem late_query (S) (y : Hashed.Move P.B P.X) (hy : y.isHash) (s : Kept P) : (late S).host y s = (·, s) <$> (Hashed.Lazy.reads P.cut () y).via spot := by
  cases y <;> first | exact (congrArg _ (Common.via_map ..)).trans (Functor.map_map ..) | cases hy
theorem reply_fits : Sound P → 2 ^ 21 ≤ wide P.form := fun h => by
  have := Nat.mul_le_mul (show 2 ≤ P.N + 1 by have := h.out.1.2.1; omega) (show 4 ≤ P.Λ + 2 by have := h.out.2.1; omega)
  change _ ≤ (P.N + 1) * (P.Λ + 2) * 2 ^ 18; omega
theorem move_fits (P : Pool) [h : Sound P] (g W : ℕ) : moveFee P W (2 * g + 2 ^ 16) (66 * g + 2 ^ 17) (1484 * g + 5000) + (P.N + 3) * (light P g (W + 2 ^ 23) + 2 ^ 33 + 2 ^ 7 * W) + dear P g + 30 + W ≤
    (P.N + 8) * P.Λ * (2 ^ 35 + 2 ^ 12 * g) + P.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + (P.N + 4) * (2 ^ 44 + 2 ^ 19 * g + 2 ^ 7 * toll g (W + 2 ^ 24) + 2 ^ 15 * W) := by
  have t (c n : ℕ) : toll (2 * g + 1024 * c) n ≤ 2 * toll g n + c * n + 2048 * c := by
    have := Nat.mul_le_mul_left c (show 1024 * (n / 1088) ≤ n by omega)
    calc toll (2 * g + 1024 * c) n = 2 * toll g n + c * (1024 * (n / 1088)) + 2048 * c := by simp only [toll]; ring
      _ ≤ _ := by omega
  have a := toll_mono g (show W + 2 ^ 23 + 2 ^ 19 ≤ W + 2 ^ 24 by omega); have b := toll_mono g (show W + 2 ^ 15 + 2 ^ 15 ≤ W + 2 ^ 24 by omega)
  have c := toll_mono g (show W + 2 ^ 15 ≤ W + 2 ^ 24 by omega)
  have t₁ : toll (2 * g + 2 ^ 16 + 2 ^ 12) (2 ^ 13) ≤ _ := t 68 _
  have t₂ : toll (2 * g + 2 ^ 16 + 2 ^ 12) (W + 2 ^ 15 + 2 ^ 15) ≤ _ := t 68 _
  have t₃ : toll (2 * g + 2 ^ 16 + 2 ^ 14) (W + 2 ^ 15) ≤ _ := t 80 _
  have l := Nat.mul_le_mul_left P.L (show 2 ^ 30 + 4 * toll (2 * g + 2 ^ 16 + 2 ^ 12) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by omega)
  have lots : (P.N + 2) * P.Λ * (66 * g + 2 ^ 17 + (1484 * g + 5000) + 2 ^ 34) + P.Λ * 2 ^ 37 + (P.N + 3) * (P.Λ * 2 ^ 32) + dear P g ≤ (P.N + 8) * P.Λ * (2 ^ 35 + 2 ^ 12 * g) := by
    have key : ∀ x y u v : ℕ, (2 ^ 34 + 136072) * x + 2 * (2 ^ 34 + 136072) * y + 1550 * u + 3100 * v + y * 2 ^ 37 + (x + 3 * y) * 2 ^ 32 + (2 ^ 33 * x + 2 ^ 10 * u + y * 2 ^ 36) ≤
      2 ^ 35 * x + 2 ^ 38 * y + 2 ^ 12 * u + 2 ^ 15 * v := fun _ _ _ _ => by omega
    exact (le_of_eq (by ring)).trans ((key (P.N * P.Λ) P.Λ (P.N * P.Λ * g) (P.Λ * g)).trans (le_of_eq (by ring)))
  generalize toll g (W + 2 ^ 24) = T at *
  have n := Nat.mul_le_mul_left (P.N + 3) (show light P g (W + 2 ^ 23) + 2 ^ 33 + 2 ^ 7 * W ≤ P.Λ * 2 ^ 32 + (2 ^ 43 + (2 ^ 19 * g + 2 ^ 7 * T + 2 ^ 15 * W)) by simp only [light]; omega)
  have e : (P.N + 4) * (2 ^ 44 + 2 ^ 19 * g + 2 ^ 7 * T + 2 ^ 15 * W) = (P.N + 3) * (2 ^ 43 + (2 ^ 19 * g + 2 ^ 7 * T + 2 ^ 15 * W)) +
    (P.N * 2 ^ 43 + 5 * 2 ^ 43 + 2 ^ 19 * g + 2 ^ 7 * T + 2 ^ 15 * W) := by ring
  have rest : 2 ^ 8 * (66 * g + 2 ^ 17 + (1484 * g + 5000)) + 2 ^ 44 + (2 ^ 29 + 4 * toll (2 * g + 2 ^ 16 + 2 ^ 12) (W + 2 ^ 15 + 2 ^ 15) + 2 ^ 4 * (W + 2 ^ 15)) +
    2 ^ 4 * toll (2 * g + 2 ^ 16 + 2 ^ 14) (W + 2 ^ 15) + 2 ^ 13 * W + 30 + W ≤ P.N * 2 ^ 43 + 5 * 2 ^ 43 + 2 ^ 19 * g + 2 ^ 7 * T + 2 ^ 15 * W := by clear n e lots l; omega
  rw [Nat.mul_add (P.N + 3)] at n
  rw [e, moveFee, signFee]
  linarith
omit [Sound P] in
theorem reply_at {I Q α Z I₁ Q₁ α₁ : Type} {R : Q → Type} {V : Z → Type} {R₁ : Q₁ → Type} [Data I] [Data α] [Data I₁] [Data Q₁] [∀ x, Data (R₁ x)] [Data α₁] {K N}
    {U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α} {o fine good ψ a b c d n f out next room} (D : Over K N U o fine good ψ ⟨a, b, c, d⟩ n f out next room) (ρ : ℕ) :
    Over K N U o fine good ψ ⟨a, b, ρ, d⟩ n f out next room := ⟨D.first, D.host, D.last, D.room⟩
/-- The three layers run within the steps of the claim. -/
theorem whole_runs [Data I'] [Data α'] [Nonempty α'] [Faithful α']
    {M N N' : Reduction} {U : Base P.inner.G I' _ (Range.Plain P.inner.G) α'} {φ : Shape} {n₀ w room : ℕ} {f out} {β : Type} {sh : U.σ → Label P.inner.G → Option β} {S S'} {x : Seeds.Caps} {ok : Val → Prop} {routine : Code → Code}
    {A : Hashed.Adversary P.B P.X} (hA : Capped A x)
    (C : Cert (wire (Range.Plain P.inner.G) g (long g)) M U Move.isHash (Asking (x.w + 2 ^ 23)) Shows φ ⟨n₀, wide P.form, 2 ^ 17, w⟩ f (fun y => queryFee g (code y)) out
      fun s => room + (#{e | sh s e ≠ none} + 1) * 2 ^ 18) (B : Within P.form g (x.w + 2 ^ 23) n₀ f out) (hφ : ∀ t, φ.Writes keyBits t t w) (hw : w ≤ ((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 19)
    (hS : ∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds (.plain P.inner) s.1.shown t)
    (D : ∀ τ ζ, Over (movePort (fun _ : Draw P.inner.G => Blocks × (Fin 17 → Fq)) (Move.isHash (G := P.inner.G)) (Range.Fit (x.w + 2 ^ 23)) Shows (wide P.form) f τ ζ) N (layer (G := P.inner.G) P.first S)
      Full.Move.isHash (Seeds.Fit (x.w + 2 ^ 23)) (fun _ _ => True) (.node (.table (num 0) Seeds.seeded) (known (num 0))) ⟨2 ^ 47 + 2 ^ 30, wide P.form, 0, (P.N * P.Λ + 1) * 2 ^ 23⟩ 1
      (fun y => Seeds.sends f y + P.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * (x.w + 2 ^ 23) + if Seeds.isSeeds y then P.N * P.Λ * 2 ^ 39 else 0) (fun _ => 10) Eq fun s => #{e | s.1.shown e ≠ none} * 2 ^ 22 + 1)
    (D' : ∀ f f' f'' γ α δ, Over (spotPort P (x.w + 2 ^ 23) f f' f'' γ α δ) N' (late S') Hashed.Move.isHash (Fit x.w) (fun _ _ => True) (known (num 0)) ⟨P.size * 2 ^ 30 + 2 ^ 24, roomy P, 0, 0⟩ (P.N + 3)
      (fun y => moveFee P x.w γ α δ + (P.N + 3) * (f + 2 ^ 33 + 2 ^ 7 * x.w) + f' + if isSeeds y then f'' else 0) (fun _ => 200) (fun a x => x.sigs = a.sigs ∧ (code x).size ≤ (code a).size) fun _ => 0)
    (few : Keeps RangeKeys.Lists.asked U fun T s => In T (sh s)) (hQ : ∀ (B : Beneath P I' α') ans s u w (y : Hashed.Move P.B P.X), y.isHash → (∀ x : Down P, x.isHash → ∃ p, B.host x s = (·, s) <$> p ∧
        Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code x) w) p (Cost.sized (2 ^ 21)) ans (Seeds.queryFees g (code x))) →
      ∃ p, ((Hashed.Lazy.reads P.cut () y).via spot).serve (B.mid spotted) s = (·, s) <$> p ∧
        Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code y) (pair u w)) p (Cost.sized (2 ^ 21)) (routine ans) (queryFees g (code y)))
    (holds : ∀ s t, U.S s t → (φ.fill t).Holds t) : let K := stacked N' (stacked N M isQuery .ask (seedAns M.ans .ask)) fullQuery .ask (routine (seedAns M.ans .ask)); let E := library g (longest g)
    (∀ s u v t, U.S s t → ((Seeds.atop φ).fill (pair v t)).Holds (pair v t) → Quickly P (Plain P) g E K (pair u (pair v t)) → Holding P E K (under φ) room x (pair u (pair v t)) →
      ok (pair u (pair v t))) → K.Costs I' α' (Plain P) E Hashed.Move.isHash (2 ^ 21) (roomy P) A (2 ^ 18) (steps P g x) ok ∧ ∀ i : I', (code i).size ≤ 2 ^ 18 →
      Close (2 ^ 21) 0 (((late S').on ((layer (G := P.inner.G) P.first S).on (U.via side) drawing) spotted).run A i) ((around (Plain P) E K I' α').run A i) := by
  intro K E hok
  have : Nonempty (Hashed.Forgery P.B) := some_leaf (A (Classical.arbitrary _))
  obtain ⟨j, b₁, b₂, b₃⟩ := B
  obtain ⟨⟨-, hN, hN', -, -, hΛ, -⟩, -⟩ := Sound.out (P := P)
  let γ := 2 * g + 2 ^ 16
  have C₀ := below_cert C b₂ hφ hS D
  have D₁ := D' (light P g (x.w + 2 ^ 23)) (dear P g) (P.N * P.Λ * 2 ^ 39) γ (66 * g + 2 ^ 17) (1484 * g + 5000)
  let last (a : Hashed.Forgery P.B) : ℕ := (j + (a.sigs.length + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * (code a).size + 2 ^ 4 * toll g ((code a).size + 2 ^ 19))) / 2 + 2 * (code a).size + 300
  have big := reply_fits (P := P) inferInstance
  have K₁ := Cert.over (ans := routine (seedAns M.ans .ask)) (τ₁ := fun y => queryFees g (code y)) (out₂ := last) (D := reply_at D₁ (2 ^ 21))
    (C₀.mono (fun _ => id) (fun _ _ _ => le_rfl) fun y hy => by
      rcases y with (y | ⟨e, op⟩ | _ | _) | _ | _ | _ | _ <;> try cases hy
      · have := Nat.mul_le_mul_left g (show ((code (0, y)).size + 16) / 1088 + 2 ≤ 2 * ((code (0, y)).size / 1088 + 2) by omega)
        change (if num 0 = num 1 then _ else (toll g ((code (0, y)).size + 16) + 5 * (code (0, y)).size + 2 ^ 16 + if num 0 = num 1 then _ else 0) + 12) ≤ toll γ (code (0, y)).size
        rw [if_neg (by simp), if_neg (by simp)]
        simp only [toll, γ, Nat.add_mul (2 * g), Nat.mul_assoc 2 g, Nat.mul_left_comm g 2] at *; omega
      · have := label_size' (F := P.form) e; have := op_size op
        have s : (code (1, e, op)).size ≤ 980 := by change Nat.size 1 + 1 + ((code e).size + (code op).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
        change (if num 0 = num 1 then _ else (toll g ((code (1, e, op)).size + 16) + 5 * (code (1, e, op)).size + 2 ^ 16 + if num 1 = num 1 then 64 * g else 0) + 12) ≤ 66 * g + 2 ^ 17
        rw [if_neg (by simp), if_pos rfl, toll_short (by omega)]; omega
      · exact (if_pos rfl).le) big tells_full spotted_ex
    (fun t => ⟨1, by dsimp only; omega, ⟨0, Nat.one_pos, Range.still _ _, trivial⟩, writes_le (hφ _) (by dsimp only; omega)⟩)
    (fun a y u => by have := b₃ y a.sigs.length (code a).size (u.1 ▸ le_rfl) u.2; have := u.2; simp only [last]; omega) (fun a => by simp only [last]; omega)
    fun y s t hy ⟨u, w, e, h₁, h₂⟩ => by
      obtain ⟨p, a, b⟩ := hQ _ _ s.2 u w y hy fun x hx => C₀.ans x s.2 w hx h₂
      refine ⟨p, ?_, e ▸ b⟩
      exact (congrArg (fun z => (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve _ z s.2) (late_query S' y hy s.1)).trans
        ((congrArg _ ((Common.serve_map ..).trans (congrArg _ a))).trans ((congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)))
  have kept := seeded_keeps (G := P.inner.G) P.first S (few.via side) drawing
  let m := moveFee P x.w γ (66 * g + 2 ^ 17) (1484 * g + 5000) + (P.N + 3) * (light P g (x.w + 2 ^ 23) + 2 ^ 33 + 2 ^ 7 * x.w) + dear P g + 30 + x.w
  refine (K₁.keep (Roomed _) (late_first S' kept spotted) fun y s _ => late_host S' kept spotted y s).sound (bad := bad x) (D := room + (P.most * P.N * P.Λ + 1) * 2 ^ 23)
    (N := x.qS * m + x.c * (P.N * P.Λ * 2 ^ 39) + (j + (x.m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19)) + 4 * x.o + 600))
    (big.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))) (fun s t u => by
      have a : #{e | s.2.1.1.shown e ≠ none} ≤ _ := u.2.card u.2.2.1
      have b : #{e | sh s.2.2 e ≠ none} ≤ _ := u.2.card u.2.2.2
      omega)
    (fun y hy hb => capped hy hb) (fun s t hst q st => ?_) ?_ fun i => ⟨(hA.2 i).2.1, Seeds.charged_two (big := isSeeds) (bad := bad x)
      (T := fun a => a.sigs.length ≤ x.m ∧ (code a).size ≤ x.o) (fun y hy hb => by
        have : (code y).size ≤ x.w := (capped hy (Bool.eq_false_iff.2 hb)).2
        simp only [m]; omega)
      (fun a u => by
        have := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ u.1) 2) (show 2 ^ 31 + 2 ^ 9 * (code a).size + 2 ^ 4 * toll g ((code a).size + 2 ^ 19) ≤
          2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19) by have := toll_mono g (Nat.add_le_add_right u.2 (2 ^ 19)); have := u.2; omega)
        have := u.2; simp only [last, Nat.succ_eq_add_one] at *; omega) (hA.1.1 i) (hA.2 i).1 (hA.2 i).2.1 (leaves_and (hA.1.2 i) (hA.2 i).2.2)⟩
  · obtain ⟨⟨u, w, e, h₁, v, w', e', h₂, h₃⟩, -⟩ := hst
    obtain ⟨t₁, rest, rfl, h₄⟩ := hS _ _ h₂
    subst e e'
    refine hok _ _ _ _ h₃ (Seeds.holds_atop h₄ (holds _ _ h₃)) (fun y hy => Ends.mono (fun r n u => ⟨u.1.trans (by beta_reduce; unfold queryFees; omega), u.2⟩) (q y hy))
      ⟨st.1, fun y hy => Ends.mono (fun _ _ u => writes_le u ?_) (st.2 y ⟨hy.1, hy.2.2, hy.2.1⟩)⟩
    have := Nat.mul_le_mul_right P.Λ (Nat.le_add_right P.N 2)
    have := Nat.mul_le_mul (show 2 * (P.N + 3) + 1 ≤ 263 by omega) (show (P.N * P.Λ + 1) * 2 ^ 23 + (2 * 1 + 1) * w + 1 ≤ ((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 24 by omega)
    beta_reduce; dsimp only; omega
  · have := Nat.mul_le_mul_left x.qS (move_fits P g x.w)
    simp only [steps, m, γ] at *; omega
theorem forger_runs {M : Reduction} {U : Plays ((Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) (Hashed.Move P.B P.X) Hashed.Move.Reply (Hashed.Forgery P.B) Instance _ (Signs P) (Bytes × Sig)}
    {x : Seeds.Caps} {A : Hashed.Adversary P.B P.X} (hA : Capped A x) {ζ : ℕ → ℕ}
    (C : Cert (wireAt (2 ^ 21) (Signs P) g (signed g ζ)) M U Hashed.Move.isHash (Fit x.w) (fun _ _ => True) (known (num 0)) ⟨P.size * 2 ^ 30 + 2 ^ 24, roomy P, 2 ^ 21, 0⟩
      (fun _ => moveFee P x.w (2 * g + 2 ^ 11) (64 * g + 2 ^ 12) (1483 * g + 2 ^ 12) + ζ (x.w + 2 ^ 15)) (fun y => queryFees g (code y))
      (fun f => 2 ^ 24 + toll g ((code f).size + 320) + 2 ^ 6 * (code f).size) fun _ => 0) (hP : ∀ s, Passes g (library g (signed g ζ)) M s) : let E := library g (signed g ζ)
    M.Costs Instance (Bytes × Sig) (Signs P) E Hashed.Move.isHash (2 ^ 21) (roomy P) A (2 ^ 18) (steps P g x + x.qS * ζ (x.w + 2 ^ 15)) (fun s => Quickly P (Signs P) g E M s ∧ Passes g E M s) ∧
      ∀ i : Instance, (code i).size ≤ 2 ^ 18 → Close (2 ^ 21) 0 (U.run A i) ((around (Signs P) E M Instance (Bytes × Sig)).run A i) := by
  have : Nonempty (Hashed.Forgery P.B) := some_leaf (A (Classical.arbitrary _))
  have big := reply_fits (P := P) inferInstance
  refine C.sound (bad := bad x) (D := 0) (N := x.qS * (moveFee P x.w (2 * g + 2 ^ 11) (64 * g + 2 ^ 12) (1483 * g + 2 ^ 12) + ζ (x.w + 2 ^ 15) + x.w) + x.c * 0 +
      2 * (2 ^ 24 + toll g (x.o + 320) + 2 ^ 6 * x.o)) (big.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))) (fun _ _ _ => le_rfl)
    (fun y hy hb => capped hy hb)
    (fun s t _ q _ => ⟨fun y hy => Ends.mono (fun r n u => ⟨u.1.trans (by beta_reduce; unfold queryFees; omega), u.2⟩) (q y hy), hP t⟩) ?_ fun i =>
      ⟨(hA.2 i).2.1, Seeds.charged_two (big := isSeeds) (bad := bad x) (T := fun a => (code a).size ≤ x.o) (fun y hy hb => by
        have : (code y).size ≤ x.w := (capped hy (Bool.eq_false_iff.2 hb)).2
        omega) (fun a u => by have := toll_mono g (Nat.add_le_add_right u 320); omega) (hA.1.1 i) (hA.2 i).1 (hA.2 i).2.1 (hA.2 i).2.2⟩
  have t {a b : ℕ} (n : ℕ) (h : a ≤ b) : toll a n ≤ toll b n := Nat.mul_le_mul_right _ h
  have a : moveFee P x.w (2 * g + 2 ^ 11) (64 * g + 2 ^ 12) (1483 * g + 2 ^ 12) ≤ moveFee P x.w (2 * g + 2 ^ 16) (66 * g + 2 ^ 17) (1484 * g + 5000) := by
    have := Nat.mul_le_mul_left ((P.N + 2) * P.Λ) (show 64 * g + 2 ^ 12 + (1483 * g + 2 ^ 12) + 2 ^ 34 ≤ 66 * g + 2 ^ 17 + (1484 * g + 5000) + 2 ^ 34 by omega)
    have := t (x.w + 2 ^ 15) (show 2 * g + 2 ^ 11 + 2 ^ 14 ≤ 2 * g + 2 ^ 16 + 2 ^ 14 by omega); have := t (x.w + 2 ^ 15 + 2 ^ 15) (show 2 * g + 2 ^ 11 + 2 ^ 12 ≤ 2 * g + 2 ^ 16 + 2 ^ 12 by omega)
    have := Nat.mul_le_mul_left P.L (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (t (2 ^ 13) (show 2 * g + 2 ^ 11 + 2 ^ 12 ≤ 2 * g + 2 ^ 16 + 2 ^ 12 by omega))) (2 ^ 30))
    unfold moveFee signFee; linarith
  have b := Nat.mul_le_mul_left x.qS (show moveFee P x.w (2 * g + 2 ^ 11) (64 * g + 2 ^ 12) (1483 * g + 2 ^ 12) + ζ (x.w + 2 ^ 15) + x.w ≤ _ + ζ (x.w + 2 ^ 15) from
    (by have := move_fits P g x.w; omega : _ ≤ (P.N + 8) * P.Λ * (2 ^ 35 + 2 ^ 12 * g) + P.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) +
      (P.N + 4) * (2 ^ 44 + 2 ^ 19 * g + 2 ^ 7 * toll g (x.w + 2 ^ 24) + 2 ^ 15 * x.w) + ζ (x.w + 2 ^ 15)))
  have := Nat.mul_le_mul_right (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19)) (Nat.one_le_pow 2 (x.m + 1) x.m.succ_pos)
  have := toll_mono g (show x.o + 320 ≤ x.o + 2 ^ 19 by omega)
  rw [Nat.mul_add x.qS _ (ζ _)] at b
  simp only [steps]; omega
theorem same_most {β : Type} {p p' : Prog _ (Plain P) β} (h : Close (2 ^ 21) 0 p p') : Ladder.Same p p' :=
  same_of_close (O := { Z := Most P, V := Most.Ans, query_inj := Faithful.inj, answer_inj := fun _ => Faithful.inj, ρ := 2 ^ 21, g := 0, hash_fits := by decide, fits := fun z => plain_fits (.inr z) }) h
omit [Sound P] in
theorem marked {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (E : Library) (M : Reduction) {j : ℕ} {m}
    (h : Cost.Plain m M.ans j) (hs : M.ans.simple) {below : Q' → Bool} (hm : ∀ y : Q', m (code y) → below y) :
    Law.Pointwise Hashed.Move.isHash (Sum.elim below fun _ => false) j (around (P := P) R' E M I' α').host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link E M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (Nilas.plain_marked (h.out _ _) (below_run _ _ hs _))
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨hm _ (e.choose_spec.symm ▸ hu), Nat.one_pos, fun _ => trivial⟩, trivial]
    · cases hu
  · exact (if_pos hx).trans (bind_bind (link _ M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
omit [Sound P] in
theorem still_at (F : Form) (t : Val) : (tables F.r.b).Writes keyBits t t (((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19) := Seeds.still_tables t
omit [Sound P] in
theorem laid_holds {G : Setting} {t : Val} (h : Laid G t) : ((tables G.b).fill t).Holds t := let ⟨_, _, _, _, _, _, _, e, a, b⟩ := h; e ▸ tables_hold a b
theorem rank_runs [Data α'] [Nonempty α'] [Faithful α'] (hL : LateLaw P) {M N N' : Reduction} {U : Base P.inner.G Instance _ (Range.Plain P.inner.G) α'} {β : Type}
    {sh : U.σ → Label P.inner.G → Option β} {S : Rep (Noted P.inner.G (dealing P.inner.G P.r P.k))} {S'} {x : Seeds.Caps} {routine : Code → Code} {A : Hashed.Adversary P.B P.X} (hA : Capped A x)
    (C : ∃ n₀ f out, Cert (wire (Range.Plain P.inner.G) g (long g)) M U Move.isHash (Asking (x.w + 2 ^ 23)) Shows (tables P.r.b) ⟨n₀, wide P.form, 2 ^ 17, ((P.N + 2) * P.Λ + 2 ^ 8) * 2 ^ 19⟩ f
      (fun y => queryFee g (code y)) out (fun s => (P.n + 1) * cellBits + (#{e | sh s e ≠ none} + 1) * 2 ^ 18) ∧ Within P.form g (x.w + 2 ^ 23) n₀ f out)
    (l : ∀ s t, U.S s t → Laid P.inner.G t) (few : Keeps RangeKeys.Lists.asked U fun T s => In T (sh s)) (hS : ∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds (.plain P.inner) s.1.shown t)
    (D : ∀ W b f τ ζ, wide P.form ≤ b → (∀ i : (Rho × Mat) × Keys P.inner.G, (code i).size ≤ b) →
      Over (movePort (fun _ : Draw P.inner.G => Blocks × (Fin 17 → Fq)) (Move.isHash (G := P.inner.G)) (Range.Fit W) Shows b f τ ζ) N (layer (G := P.inner.G) P.first S)
      Full.Move.isHash (Seeds.Fit W) (fun _ _ => True) (.node (.table (num 0) Seeds.seeded) (known (num 0))) ⟨2 ^ 47 + 2 ^ 30, b, 0, (P.N * P.Λ + 1) * 2 ^ 23⟩ 1
      (fun y => Seeds.sends f y + P.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + if Seeds.isSeeds y then P.N * P.Λ * 2 ^ 39 else 0) (fun _ => 10) Eq fun s => #{e | s.1.shown e ≠ none} * 2 ^ 22 + 1)
    (given : ∀ i : (Rho × Mat) × Keys P.inner.G, (code i).size ≤ wide P.form)
    (D' : ∀ f f' f'' γ α δ, Over (spotPort P (x.w + 2 ^ 23) f f' f'' γ α δ) N' (late S') Hashed.Move.isHash (Fit x.w) (fun _ _ => True) (known (num 0)) ⟨P.size * 2 ^ 30 + 2 ^ 24, roomy P, 0, 0⟩ (P.N + 3)
      (fun y => moveFee P x.w γ α δ + (P.N + 3) * (f + 2 ^ 33 + 2 ^ 7 * x.w) + f' + if isSeeds y then f'' else 0) (fun _ => 200) (fun a x => x.sigs = a.sigs ∧ (code x).size ≤ (code a).size) fun _ => 0)
    (hQ : ∀ (B : Beneath P Instance α') ans s u w (y : Hashed.Move P.B P.X), y.isHash → (∀ x : Down P, x.isHash → ∃ p, B.host x s = (·, s) <$> p ∧
        Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code x) w) p (Cost.sized (2 ^ 21)) ans (Seeds.queryFees g (code x))) →
      ∃ p, ((Hashed.Lazy.reads P.cut () y).via spot).serve (B.mid spotted) s = (·, s) <$> p ∧
        Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code y) (pair u w)) p (Cost.sized (2 ^ 21)) (routine ans) (queryFees g (code y)))
    : let K := stacked N' (stacked N M isQuery .ask (seedAns M.ans .ask)) fullQuery .ask (routine (seedAns M.ans .ask)); let E := library g (longest g)
    (∀ u v t, Laid P.inner.G t → ((Seeds.atop (tables P.r.b)).fill (pair v t)).Holds (pair v t) → Quickly P (Plain P) g E K (pair u (pair v t)) →
      Holding P E K (under (tables P.r.b)) ((P.n + 1) * cellBits) x (pair u (pair v t)) → Reads P (Plain P) g E K x (pair u (pair v t))) →
    K.Costs Instance α' (Plain P) E Hashed.Move.isHash (2 ^ 21) (roomy P) A (2 ^ 18) (steps P g x) (Reads P (Plain P) g E K x) ∧
      ∀ i, Ladder.Same (aside Side.law (U.run (start A) i)) (aside Most.law ((around (Plain P) E K Instance α').run A i)) := by
  intro K E h
  obtain ⟨_, _, _, c, b⟩ := C
  have H := whole_runs (ok := Reads P (Plain P) g E K x) hA c b (still_at P.form) le_rfl hS (fun τ ζ => D _ _ _ τ ζ le_rfl given) D' few hQ
    (fun s t u => laid_holds (G := P.inner.G) (l s t u)) fun s u v t w => h u v t (l s t w)
  exact ⟨H.1, fun i => (whole_law hL U A i).trans (Prog.Same.map (Prog.Same.serve (same_most (H.2 i (size_instance i))) _ _) _)⟩
theorem unforgeable_of (hT : ∀ P [Sound P], LateCode P) (hL : ∀ P [Sound P], LateLaw P) (hF : ∀ P [Sound P], ForgerCert P) (hQ : ∀ P [Sound P], QueryCode P) : Unforgeable := fun P ok => by
  have : Sound P := ⟨ok⟩
  obtain ⟨S, N, sN, hS, D⟩ := Seeds.layerCode P.form (backCode _) P.inner P.first (.plain _) P.k ok.2.2.1
  obtain ⟨S', N', sN', D'⟩ := hT P
  obtain ⟨routine, q₁, q₂, q₃, q₄, q₅⟩ := hQ P
  obtain ⟨M, sM, aM, cM⟩ := innerMsisCert (F := P.form) rfl
  choose U sU aU cU using hF P
  have rank (j : ℕ) := innerRankCert (F := P.form) (h := rfl) P.first (j % 2 ^ 64) (Nat.mod_lt _ (by decide))
  choose K sK hK aK cK using fun j => (rank j).1
  choose T sT hT' aT cT using fun j => (rank j).2
  let top (M : Reduction) := stacked N' (stacked N M isQuery .ask (seedAns M.ans .ask)) fullQuery .ask (routine (seedAns M.ans .ask))
  have size (M : Reduction) (h' : M.ans.size ≤ 300) : (top M).size ≤ 2 ^ 23 + 2 ^ 22 + M.size + 4 * M.host.size := by
    have := (q₁ (seedAns M.ans .ask)).1
    simp only [top, stacked, midCode, seedAns, Seeds.seedAnsBy, Seeds.seedRead, Reduction.size, Code.size, Nat.size_zero, Nat.size_one, show Nat.size 2 = 2 by decide, show Nat.size 3 = 2 by decide] at *; omega
  refine ⟨⟨U, top M, fun j => top (K j), fun j => top (T j)⟩, sU, ?_, fun j _ => ⟨?_, ?_⟩, fun g x A hA => ?_⟩
  · have := size M (aM ▸ by decide); simp only [Reduction.size] at *; omega
  · have := size (K j) (aK j ▸ Sized.out); have := sK j; have := hK j; dsimp only; omega
  · have := size (T j) (aT j ▸ Sized.out); have := sT j; have := hT' j; dsimp only; omega
  have given (i : (Rho × Mat) × Keys P.inner.G) : (code i).size ≤ wide P.form := by
    have := size_seed i.1; have : (code (α := Fin P.N → Unit) i.2).size ≤ P.N * (1 + 1) + 1 := Nilas.size_fn fun _ => le_rfl
    have := reply_fits (P := P) inferInstance; have := ok.1.2.2.1
    change (code i.1).size + (code (α := Fin P.N → Unit) i.2).size + 1 ≤ _; omega
  have hA' (i) := (hA.2 i)
  obtain ⟨⟨_, _, _, c₁, b₁⟩, l₁⟩ := cM g (x.w + 2 ^ 23)
  have m := whole_runs (N := N) (N' := N') (S := S) (S' := S' x.w) (room := 0) (β := Unit) (sh := fun _ _ => none) (ok := Moves P (Plain P) g (library g (longest g)) (top M) x) hA
    (c₁.wider fun _ => Nat.zero_le _) b₁ (fun _ => trivial) (Nat.zero_le _) hS (fun τ ζ => D _ _ _ τ ζ le_rfl given) (D' x.w)
    ⟨fun _ _ => leaves_wider (fun _ _ _ c => absurd rfl c) (leaves_all _), fun _ _ _ _ _ _ c => absurd rfl c, fun _ _ _ _ _ => leaves_wider (fun _ _ _ c => absurd rfl c) (leaves_all _)⟩ (q₂ g _ _)
    (fun _ _ _ => rfl) fun s u v t _ hs q st => q₄ g _ _ x u v t (by rw [← aM]; rfl) hs q st
  have key (j) := rank_runs (N := N) (N' := N') (S' := S' x.w) (hL P) hA (cK j g (x.w + 2 ^ 23)).1 (cK j g (x.w + 2 ^ 23)).2.1 (rank_keeps ..) hS D given (D' x.w) (q₂ g _ _)
    fun u v t => q₃ g _ _ x u v t (by rw [← aK j]; rfl)
  have sis (j) := rank_runs (N := N) (N' := N') (S' := S' x.w) (hL P) hA (cT j g (x.w + 2 ^ 23)).1 (cT j g (x.w + 2 ^ 23)).2.1 (rank_keeps ..) hS D given (D' x.w) (q₂ g _ _)
    fun u v t => q₃ g _ _ x u v t (by rw [← aT j]; rfl)
  choose Pu c₂ l₂ using fun j => cU j g x.w
  have u (j) (ζ) (hζ : Monotone ζ) := forger_runs hA (c₂ j ζ hζ) fun s => q₅ g _ _ s (aU j)
  have three (M : Reduction) (h : M.ans = tableAns ∨ M.ans = plainAns) : Cost.Plain anyCall (top M).ans 3 ∧ (top M).ans.simple := by
    have : Cost.Plain anyCall M.ans 2 := h.elim (· ▸ plain_table) (· ▸ Plain.mono (show Cost.Plain anyCall plainAns _ by unfold plainAns route; infer_instance) (by decide))
    exact ⟨(q₁ _).2.2 (Seeds.plain_seeds (by decide)), (q₁ _).2.1 (h.elim (· ▸ by decide) (· ▸ by decide))⟩
  refine ⟨⟨fun j ζ hζ => ⟨(u j ζ hζ).1, ?_⟩, ⟨m.1, marked _ _ (three M (.inr aM)).1 (three M (.inr aM)).2 fun _ _ => rfl⟩, fun j _ =>
    ⟨⟨(key j).1, marked _ _ (three _ (.inl (aK j))).1 (three _ (.inl (aK j))).2 fun _ _ => rfl⟩, (sis j).1, marked _ _ (three _ (.inl (aT j))).1 (three _ (.inl (aT j))).2 fun _ _ => rfl⟩⟩,
    fun v hv hp => ?_⟩
  · refine marked _ _ (m := leftCall) (aU j ▸ Plain.mono (show Cost.Plain leftCall forgerAns _ by unfold forgerAns; infer_instance) (by decide)) (aU j ▸ by decide) fun y h => ?_
    cases y; exacts [rfl, absurd (of_decide_eq_true h) (by simp [code, Val.fst])]
  intro v' c
  have side := Common.Ladder.sideOracles _ _ (Side.law (G := P.inner.G)); have all := Common.Ladder.sideOracles _ _ (Most.law (P := P))
  have hp' : Hashed.Lazy.NotNegative v' := fun _ _ => hp _ _
  have main := bounded P (tidied A) x.qS x.m v (tidied_asks hA.1) (tidied_bounds hA.1 hv) hp
  rw [show start (tidied A) = start A from congrArg (Full.toBase (G := P.inner.G) P.first) (tidied_late ..)] at main
  refine ((tidied_chance A).trans main).trans (add_le_add (add_le_add (sum_le_sum fun j _ => ?_) le_rfl) (Hashed.Lazy.lift_mono v' 0 0 (add_le_add ?_
    (Hashed.Lazy.lift_mono v' c _ (sum_le_sum fun j hj => le_of_eq ?_) (hp' _ _).1)) (hp' _ _).1))
  · exact (l₂ j A).trans (Nilas.euf_close ((World.romWith (Most.law (P := P))).mldsa false Stock.key P.L 55) _ (d := inferInstanceAs (Data ((Bytes ⊕ Most P) ⊕ Bytes)))
      (d' := (inferInstance : ∀ y, Data (Signs P y))) (ρ := 2 ^ 21) plain_fits (fun sk m => leaves_wider (fun _ u => le_trans u (by decide)) (Gyre.sign_short _ P.L sk.1 sk.2 m))
      fun pk => (u j 0 fun _ _ _ => le_rfl).2 pk (size_instance pk))
  · unfold msis; split_ifs
    · rfl
    · exact (l₁ _).trans_eq ((side.2.2.1 _ _ _).trans ((msis_same (W := .rom) fun a => (whole_law (S := S) (S' := S' x.w) (hL P) _ A a).trans
        (Prog.Same.map (Prog.Same.serve (same_most (m.2 a (size_seed a))) _ _) _)).trans (all.2.2.1 _ _ _).symm))
  · have e : j % 2 ^ 64 = j := Nat.mod_eq_of_lt ((mem_range.1 hj).trans_le ok.2.2.2.2)
    have e₁ := ((cK j g (x.w + 2 ^ 23)).2.2 (start A)).trans ((side.2.1 _ _).trans ((mlwe_same (W := .rom) fun a t => (key j).2 (a, t)).trans (all.2.1 _ _).symm))
    have e₂ := ((cT j g (x.w + 2 ^ 23)).2.2 (start A)).trans ((side.2.2.2.1 _ _ _).trans ((stmsis_same (W := .rom) fun a t => (sis j).2 (a, t)).trans (all.2.2.2.1 _ _ _).symm))
    rw [e] at e₁ e₂
    exact congrArg (_ + 1.004 * ·) (congrArg (· + 1 / 2 ^ 199) (congrArg₂ (· + ·) e₁ e₂))
end Cost.Range.Lists
