import Cost.Proof.Range.NameLays
import Cost.Proof.Range.SeedJoin
/-! # The routine for queries in the game with digests -/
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
variable {P : Pool} [Sound P] {g : ℕ} {I' α' : Type}
section
variable {Q β : Type} {R : Q → Type} {J : Port Q R} {v w : Val} {p : Prog Q R β} {r : Rep β} {c c' : Code} {n k : ℕ}
theorem ex_beside (h : Ex lib 0 J v p r c n) (e : run lib c' v = pure (w, k)) : Ex lib 0 J v p (fun a z => ∃ t, z = pair t w ∧ r a t) (.pair c c') (n + k + 1) := ⟨by
  rw [run, e]; exact h.out.right _ fun _ y _ ⟨a, b⟩ => ⟨⟨y.1, rfl, a⟩, by simp only; omega⟩⟩
theorem ex_before (h : Ex lib 0 J v p r c n) (e : run lib c' v = pure (w, k)) : Ex lib 0 J v p (fun a z => ∃ t, z = pair w t ∧ r a t) (.pair c' c) (n + k + 1) := ⟨by
  rw [run, e]; exact h.out.right _ fun _ y _ ⟨a, b⟩ => ⟨⟨y.1, rfl, a⟩, by simp only; omega⟩⟩
end
theorem spot_ex (z : Spots P) : Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (num 1) (code z)) (spotted z) asCode .ask ((code z).size + 3 + toll g ((code z).size + 3)) := by
  have ask (y : Most P) (h : 4 ≤ (code y).fst.nat) : Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (num 1) (code y)) (call (R := Plain P) (.inr y)) asCode .ask
      ((code y).size + 3 + toll g ((code y).size + 3)) :=
    ⟨Sim.ask (J := wireAt (2 ^ 21) (Plain P) g (longest g)) (x := .inr y) rfl fun r u hu => Sim.ret ⟨hu.1, by
      change 2 + (code y).size + 1 + (0 + (toll g (2 + (code y).size + 1) + longest g (pair (num 1) (code y)))) ≤ _
      rw [longest, if_pos (show 4 ≤ (pair (num 1) (code y)).snd.fst.nat from h), show 2 + (code y).size + 1 = (code y).size + 3 by omega]; omega⟩⟩
  cases z
  exacts [ask (.first _) (show 4 ≤ 5 by decide), ask (.pad ..) (show 4 ≤ 6 by decide)]
omit [Sound P] in
theorem fee_at (j : ℕ) (v : Val) : queryFees g (pair (num j) v) = toll g (j.size + 1 + v.size + 1 + 16) + 7 * (j.size + 1 + v.size + 1) +
    if j = 0 then 2 ^ 16 + 64 else 2 ^ 18 + if j = 2 then 1484 * g else if j = 1 then 66 * g else 4 * g := by simp only [queryFees, Val.fst, Val.size, num.injEq]
omit [Sound P] in
theorem fee_below (j : ℕ) (v : Val) : Seeds.queryFees g (pair (num 0) (pair (num j) v)) = toll g (j.size + 1 + v.size + 1 + 16) + 5 * (j.size + 1 + v.size + 1) + 2 ^ 16 +
    (if j = 1 then 64 * g else 0) + 12 := by simp only [Seeds.queryFees, queryFee, Val.fst, Val.snd, Val.size, num.injEq, zero_ne_one, if_false]
theorem late_ex (B : Beneath P I' α') (ans : Code) (s : B.σ) (u w : Val) (y : Hashed.Move P.B P.X) (hy : y.isHash) (h : ∀ x : Down P, x.isHash → ∃ p, B.host x s = (·, s) <$> p ∧
      Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code x) w) p (sized (2 ^ 21)) ans (Seeds.queryFees g (code x))) :
    ∃ p, ((Hashed.Lazy.reads P.cut () y).via spot).serve (B.mid spotted) s = (·, s) <$> p ∧
      Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (code y) (pair u w)) p (sized (2 ^ 21)) (lateAns P.N ans) (queryFees g (code y)) := by
  have pad (j r) := (spot_ex (P := P) (g := g) (.pad j r)).mono (n' := 2 * g + 530) (fun _ _ => id) (by have := pad_size j r; rw [toll_short (by omega)]; omega)
  have still {β : Type} (p : Spotted P β) : (p.via lowered).serve (B.mid spotted) s = (·, s) <$> p.via spotted :=
    still_served (fun z => Common.serve_call (R := Lower P) (B.mid spotted) (.inr z) s) p
  choose f e₁ e₂ using h
  have moved (j : ℕ) (e : Label P.inner.G) (op : Fin 17 → Fq) : Ex lib 0 (wireAt (2 ^ 21) (Plain P) g (longest g)) (pair (pair (num j) (code (e, op))) (pair u w))
      ((movedP e).via spotted) (fun e' z => z = code (e', op)) (lotAt P.N) (2 * g + 187850) :=
    (ex_beside ((moved_ex pad e).after (v := pair (pair (num j) (code (e, op))) (pair u w)) (c' := .comp .fst (.comp .snd .fst)) (k := 5) rfl) (w := code op) (k := 5) rfl).mono
      (fun _ _ ⟨_, a, b⟩ => by rw [a, show _ = code _ from b]; rfl) (by omega)
  have kind (i j : ℕ) (v z : Val) : run lib (kindIs i) (pair (pair (num j) v) z) = pure (num (if num j = num i then 1 else 0), 3 + (i.size + 1) + 1 + (j.size + 1 + (i.size + 1)) + 1) := rfl
  have s2 : Nat.size 2 = 2 := by decide
  have s3 : Nat.size 3 = 2 := by decide
  have l (e : Label P.inner.G) (op : Fin 17 → Fq) : (code (e, op)).size ≤ 964 := by
    have := name_size (F := P.form) e; have := op_size op; change (code e).size + (code op).size + 1 ≤ _; omega
  rcases y with x | ⟨e, op⟩ | ⟨e, σ⟩ | x | _ | _ | _ | _ | _ <;> try cases hy
  · refine ⟨f (.base (.hash x)) rfl, (Common.serve_call (R := Lower P) (B.mid spotted) (.inl (.base (.hash x))) s).trans (e₁ _ rfl),
      (ex_zero (k := 3) rfl ((e₂ (.base (.hash x)) rfl).after (k := 7) rfl)).mono (fun _ _ => id) ?_⟩
    refine le_trans ?_ (fee_at 0 (code x)).ge
    rw [show Seeds.queryFees g (code (.base (.hash x) : Down P)) = _ from fee_below 0 (code x), if_neg (by decide), if_pos rfl]; omega
  · refine ⟨(movedP e).via spotted >>= fun e' => f (.base (.commit e' op)) rfl, ?_, ?_⟩
    · change (Prog.via spot (Hashed.Lazy.moved P.cut e >>= fun e' => Hashed.Lazy.pass P.cut (.base (.commit e' op)))).serve _ s = _
      rw [Common.via_bind, moved_eq, Common.serve_seq, still, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun e' => (Common.serve_call (R := Lower P) (B.mid spotted) (.inl (.base (.commit e' op))) s).trans (e₁ _ rfl))
    · have a := ex_beside (ex_pos (e := .pair (.num 1) (lotAt P.N)) (kind 1 1 _ _) (by simp) (ex_before (ex_before (moved 1 e op) (c' := .num 1) rfl) (c' := .num 0) rfl))
        (c' := .comp .snd .snd) (w := w) (k := 3) rfl
      refine (ex_pos (w := num 1) (k := 3) rfl (by simp) (ex_zero ((kind 3 1 _ _).trans (by rw [if_neg (by simp)])) (ex_chain a (m' := 66 * g + 70400) fun e' z hz => ?_))).mono
        (fun _ _ => id) ?_
      · obtain ⟨_, rfl, _, rfl, _, rfl, rfl⟩ := hz
        refine (e₂ (.base (.commit e' op)) rfl).mono (fun _ _ => id) ?_
        have := l e' op
        refine (fee_below 1 (code (e', op))).trans_le ?_
        rw [if_pos rfl, Nat.size_one, toll_short (by omega)]; omega
      · have : g * 2 ≤ toll g (Nat.size 1 + 1 + (code (e, op)).size + 1 + 16) := Nat.mul_le_mul_left g (by omega)
        refine le_trans ?_ (fee_at 1 (code (e, op))).ge
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl, s3, Nat.size_zero]; rw [Nat.size_one] at *; omega
  · refine ⟨(movedP e).via spotted >>= fun e' => f (.draw e' σ) rfl, ?_, ?_⟩
    · change (Prog.via spot (Hashed.Lazy.moved P.cut e >>= fun e' => Hashed.Lazy.pass P.cut (.draw e' σ))).serve _ s = _
      rw [Common.via_bind, moved_eq, Common.serve_seq, still, bind_map_left]
      exact (congrArg _ (funext fun e' => (Common.serve_call (R := Lower P) (B.mid spotted) (.inl (.draw e' σ)) s).trans (e₁ _ rfl))).trans
        (bind_bind ((movedP e).via spotted) (fun e' => f (.draw e' σ) rfl) fun r => .ret (r, s)).symm
    · have a := ex_beside (ex_zero (t := .pair (.num 0) (.pair (.num 1) (lotAt P.N))) ((kind 1 2 _ _).trans (by rw [if_neg (by simp)])) (ex_before (moved 2 e σ) (c' := .num 1) rfl))
        (c' := .comp .snd .snd) (w := w) (k := 3) rfl
      refine (ex_pos (w := num 2) (k := 3) rfl (by simp) (ex_zero ((kind 3 2 _ _).trans (by rw [if_neg (by simp)])) (ex_chain a (m' := 1484 * g + 5000) fun e' z hz => ?_))).mono
        (fun _ _ => id) ?_
      · obtain ⟨_, rfl, _, rfl, rfl⟩ := hz
        exact (e₂ (.draw e' σ) rfl).mono (fun _ _ => id) (le_of_eq (if_pos rfl))
      · have : g * 2 ≤ toll g (Nat.size 2 + 1 + (code (e, σ)).size + 1 + 16) := Nat.mul_le_mul_left g (by omega)
        refine le_trans ?_ (fee_at 2 (code (e, σ))).ge
        rw [if_neg (by decide), if_pos rfl, s3, Nat.size_one]; rw [s2] at *; omega
  · refine ⟨(nameP x).via spotted, (congrArg (fun p => Prog.serve (B.mid spotted) p s) (answers_eq x)).trans (still _), ?_⟩
    have sz (x : Name P.B) : (code (Spots.first x)).size = (code x).size + 5 := by change Nat.size 5 + 1 + (code x).size + 1 = _; rw [show Nat.size 5 = 3 by decide]; omega
    have a := name_ex (φ := fun x => (code x).size + 8 + toll g ((code x).size + 8)) pad (fun x => (spot_ex (.first x)).mono (fun _ _ => id) (by rw [sz])) x
    refine (ex_pos (w := num 3) (k := 3) rfl (by simp) (ex_pos (kind 3 3 _ _) (by simp) (a.after (k := 3) rfl))).mono
      (fun d z p => ⟨p, by rw [show z = code d from p]; exact (Nilas.dig_size d).trans (by decide)⟩) ?_
    have := toll_mono g (show (code x).size + 8 ≤ Nat.size 3 + 1 + (code x).size + 1 + 16 by omega)
    refine le_trans ?_ (fee_at 3 (code x)).ge
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; rw [s3] at *; omega
theorem queryCode (P : Pool) [Sound P] : QueryCode P :=
  ⟨lateAns P.N, fun ans => ⟨(late_size (parties (P := P)).2 ans).trans (by omega), late_simple _, late_plain _⟩, fun _ _ _ B ans s u w y => late_ex B ans s u w y,
    fun _ _ _ _ _ _ _ e l hs q st => reads_of e l hs (named_of e hs q st), fun _ _ _ _ _ _ _ e hs q st => moves_of e hs (named_of e hs q st), fun _ _ _ s e => passes_forger e s⟩
end Cost.Range.Lists
