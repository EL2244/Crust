import MoulinMajority.Counted.Proof.Forgery.AnsRunKinds
import MoulinMajority.Counted.Proof.Forgery.AnsShelfLay
open Cost Cost.Flat MoulinMajority.Counted.Programs
noncomputable section
set_option exponentiation.threshold 600
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs (Shelf)
open MoulinMajority.Counted.Programs.Ans (pack_inj ex_yes ex_no size_past)
open MoulinMajority.Counted.Programs.Ans renaming cut → cutN
open MoulinMajority.Counted.Programs.Ans renaming past → pastN
variable {Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {π : Prices} {G : Setup}
  {e : Z → ℕ × Val} {f : (z : Z) → Val → V z} {l : ℕ → ℕ} {b i j : ℕ} {t t₁ t₂ : Val} {w y : Bytes} {shelf : Programs.Shelf G}

abbrev audits (w : Bytes) : Prop := Cost.pack w = 495020043142867338694195878546262814573
theorem head_iff : headP (Cost.pack y) ↔ y.take 3 = [2, 2, 0] := by
  rw [← Programs.Ans.head_iff]; unfold headP Programs.Ans.headP cutN; omega
theorem past_zero (x k : ℕ) : pastN x k = 0 ↔ x.size ≤ k := by rw [pastN, Nat.size_le, Nat.div_eq_zero_iff_lt (by positivity)]
theorem name_eq (h : y.take 3 = [2, 2, 0]) (p : Prop) : cutN (cutN (pastN (Cost.pack y) 24) 512 + pick (pastN (Cost.pack y) 536) top (blank p)) 513 =
    Cost.pack ((y.drop 3).take 64) := by
  have := past_zero (Cost.pack y) 536
  rw [← Ans.nameKey_eq h]
  unfold Ans.nameKey Ans.topIf pick top blank bitsOf
  unfold cutN pastN at *
  split_ifs <;> omega
theorem rest_eq : restN (Cost.pack y) = Cost.pack (y.drop 67) := by
  have := past_zero (Cost.pack y) 536
  rw [← Ans.restN_eq]
  unfold Programs.Ans.restN Ans.restOf restN pick bitsOf
  split_ifs <;> omega
theorem hit_iff (hN : namesAt b i shelf.named t₁) : (shelf.nameOf w y).elim (¬ hitP t₁.snd (Cost.pack y) (audits w))
    fun c => hitP t₁.snd (Cost.pack y) (audits w) ∧ nameN t₁.snd (Cost.pack y) (audits w) - 1 = c := by
  have audit : audits w ↔ w = label "audit" := by
    rw [audits, ← show Cost.pack (label "audit") = 495020043142867338694195878546262814573 by decide +kernel]; exact ⟨pack_inj, congrArg _⟩
  unfold Shelf.nameOf hitP Ans.live
  split_ifs with c
  · have := hN.2 ((y.drop 3).take 64)
    have q : nameN t₁.snd (Cost.pack y) (audits w) = (t₁.snd.get (code ((y.drop 3).take 64)).path).nat := by unfold nameN; rw [name_eq c.2]; rfl
    rw [this] at q
    cases k : shelf.named ((y.drop 3).take 64) with
    | none => rw [k] at q; exact fun z => z.2.1 q
    | some i => rw [k] at q; exact ⟨⟨audit.not.2 c.1, q ▸ i.succ_ne_zero, head_iff.2 c.2⟩, by rw [q]; rfl⟩
  · exact fun z => c ⟨audit.not.1 z.1, head_iff.1 z.2.2⟩
theorem high_eq (hN : namesAt b i shelf.named t₁) (p : Part) :
    (evenSpot (cellOf shelf w y, p)).2 = pair (highK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)) (num p.bits) := by
  have hit := hit_iff (w := w) (y := y) hN
  unfold cellOf highK
  cases k : shelf.nameOf w y with
  | none => rw [k] at hit; rw [if_neg hit]; rfl
  | some c => rw [k] at hit; rw [if_pos hit.1, hit.2, rest_eq]; rfl
theorem held_eq (hN : namesAt b i shelf.named t₁) (hS : streamsAt j shelf.held t₂) :
    (okP t₁.snd (Cost.pack w) (Cost.pack y) (audits w) →
      t₂.snd.get (heldK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)).path = flagged (heldOf shelf w y)) ∧
    (¬ okP t₁.snd (Cost.pack w) (Cost.pack y) (audits w) → heldOf shelf w y = none) := by
  have hit := hit_iff (w := w) (y := y) hN
  unfold heldOf okP heldK dead
  rw [rest_eq, past_zero, past_zero]
  cases k : shelf.nameOf w y with
  | none => rw [k] at hit; exact ⟨fun z => absurd z.1 hit, fun _ => rfl⟩
  | some c =>
    rw [k] at hit
    have cell := hS.2 (c, w, y.drop 67)
    refine ⟨fun z => ?_, fun z => by_contra fun q => z ⟨hit.1, ?_, ?_, trivial⟩⟩
    · rw [hit.2, cutN, cutN, Nat.mod_eq_of_lt (Nat.size_le.1 z.2.1), Nat.mod_eq_of_lt (Nat.size_le.1 z.2.2.1)]
      exact cell.1
    · have := (cell.2 q).1; rw [size_pack]; dsimp only at this; omega
    · have := (cell.2 q).2; rw [size_pack]; dsimp only at this; omega

theorem ex_held {α : Type} {J : Port (Q' ⊕ Z) (Two R' V)} {O : Prop} {o : Option Stream} {K : Val} {x s k k' : ℕ} {ok c c' : Code}
    {p : Prog (Q' ⊕ Z) (Two R' V) α} {g : Stream → α} {r : Cost.Rep α} (hk : run E ok K = pure (Ans.bit O, 3)) (hx : x.size ≤ s)
    (yes : O → num x = flagged o) (no : ¬ O → o = none) (h : ∀ u, x = 2 * digits u + 1 → Cost.Ex E 0 J (pair K (num x)) (pure (g u)) r c k)
    (h' : Cost.Ex E 0 J (pair K (num x)) p r c' k') : Cost.Ex E 0 J (pair K (num x)) (o.elim p fun u => pure (g u)) r (.ite (held ok) c c') (k + k' + s + 20) := by
  have t₀ : To' E (pair K (num x)) (.comp ok .fst) (Ans.bit O) 5 := To'.comp (w := K) (m := 1) (.now rfl) (.now hk)
  have t₁ := (To'.now (E := E) (v := pair K (num x)) (c := .snd) rfl).low (.lit 1)
  simp only [Nat.size_one] at t₁
  by_cases q : O
  · obtain ⟨m, hm, run⟩ := t₀.yes (f' := .num 0) (by simp [Ans.bit, code, q]) t₁
    cases o with
    | none =>
      obtain rfl : x = 0 := num.inj (yes q)
      exact (ex_no run h').mono (fun _ _ => id) (by omega)
    | some u =>
      have e : x = 2 * digits u + 1 := num.inj (yes q)
      exact (ex_yes run (fun z => by have := num.inj z; omega) (h u e)).mono (fun _ _ => id) (by omega)
  · rw [show Ans.bit O = num 0 by simp [Ans.bit, code, q]] at t₀
    obtain ⟨m, hm, run⟩ := t₀.no (f := flag) (.lit 0)
    rw [no q]
    exact (ex_no run h').mono (fun _ _ => id) (by simp only [Nat.size_zero] at hm; omega)
theorem parts_of (x : ℕ) : (2 * x + 1) / 2 ^ 1 = x ∧ (2 * x + 1) / 2 ^ 10241 = x / 2 ^ 10240 :=
  ⟨by omega, by rw [show 10241 = 1 + 10240 from rfl, pow_add, ← Nat.div_div_eq_div_mul, show (2 * x + 1) / 2 ^ 1 = x by omega]⟩
theorem does_genS {cell : (z : (Fun ⊕ Place) × Part) → Prog (Q' ⊕ Z) (Two R' V) z.2.Ans} {ora : (z : Piece) → Prog (Q' ⊕ Z) (Two R' V) z.Ans}
    (h : ∀ x, Keeps R' E π e f (cell x) (part x.2) (evenSpot x).2 x.2.bits)
    (h' : ∀ a b c, Keeps (α := Low) R' E π e f (ora (.tie a b c)) dig (pieceAt (.tie a b c)).2 10240)
    (hN : namesAt b i shelf.named t₁) (hS : streamsAt j shelf.held t₂) (hb : b ≤ 300) {rs : List ℕ} (r : Row l 3 (2952900000 :: 17 :: 246727 :: rs))
    (w y : Bytes) : Does R' E π l e f (pair t₁.snd (pair t₂.snd t)) (pair (num 12) (code (w, y)))
      (joined <$> (rowAt w y).elim (shelved shelf cell w y .low) (fun x => ora (.tie x.1 x.2.1 x.2.2)) <*> shelved shelf cell w y .high) genS 3 := by
  have cN : Ans.cells 300 t₁.snd t₁.snd := ⟨rfl, fun k => let ⟨n, p, q⟩ := hN.1.2.2.1 k; ⟨n, p, q.trans hb⟩⟩
  have pre := To'.of (prep.spec.2.1 E t₁.snd t₂.snd (Cost.pack w) (Cost.pack y) (code w).size (code y).size (audits w) cN le_rfl le_rfl
    (Ans.two_le y)) fun _ q => q
  have held := held_eq (w := w) (y := y) hN hS
  have high := high_eq (w := w) (y := y) hN
  obtain ⟨x, ex, sx⟩ := hS.1.2.2.1 (heldK t₁.snd (Cost.pack w) (Cost.pack y) (audits w))
  have n₁ : (nameN t₁.snd (Cost.pack y) (audits w) - 1).size ≤ 300 := (Nat.size_le_size (Nat.sub_le ..)).trans (Ans.look_eq cN _).2
  have n₂ : (restN (Cost.pack y)).size ≤ (Cost.pack y).size + 1 := by
    have := size_past (Cost.pack y) 536; unfold restN pick; split_ifs; exacts [Nat.le_add_left .., by omega]
  have k₁ : (heldK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)).size ≤ 25300 := by
    have := Ans.size_cut (Cost.pack w) 193; have := Ans.size_cut (restN (Cost.pack y)) 24801
    simp only [heldK, Val.size]; omega
  have k₂ : (highK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)).size ≤ 312 + (Cost.pack w).size + (Cost.pack y).size := by
    unfold highK four; split_ifs <;> simp +ground only [Val.size] <;> omega
  have k₃ : (lowK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)).size ≤ 312 + (Cost.pack w).size + (Cost.pack y).size := by
    unfold lowK; split_ifs
    · simp +ground only [four, Val.size]; omega
    · exact k₂
  obtain ⟨ℓ, eℓ⟩ : ∃ ℓ, (pair (num 12) (code (w, y))).size = ℓ := ⟨_, rfl⟩
  have hℓ : ℓ = (Cost.pack w).size + (Cost.pack y).size + 9 := by
    rw [← eℓ, show code (w, y) = pair (num (Cost.pack w)) (num (Cost.pack y)) from rfl]; simp +ground only [Val.size]; omega
  have l₁ : (pair (lowK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)) (num 10240)).size ≤ ℓ + 1088 := by simp +ground only [Val.size]; omega
  have kh : Keeps (α := High) R' E π e f (cell (cellOf shelf w y, .high)) dig
      (pair (highK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)) (num 268425216)) 268425216 := high .high ▸ h (cellOf shelf w y, .high)
  replace kh := kh ℓ (by simp +ground only [Val.size]; omega)
  rw [ex] at held
  unfold outV at pre
  generalize eK : pair (pair (pair (lowK _ _ _ _) _) _) _ = K at pre
  have two := sizes
  have X : To' E (pair K (num x)) .snd (num x) 1 := .now rfl
  generalize es : 2 ^ 28 + 1 = s at sx
  have hi : Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (pair K (num x)) (shelved shelf cell w y .high) dig highS _ :=
    ex_held (α := High) (g := fun u => partIn u .high) (k := s + 33) (by rw [← eK]; rfl) sx held.1 held.2
      (fun u q => Ex.pure (h := ((X.shr (.lit 10241)).le (by have : Nat.size 10241 = 14 := by decide +kernel
                                                             omega)).ev (by rw [q, (parts_of _).2, ← digits_high]; rfl)))
      (Ex.after (k := 5) kh (by rw [← eK]; rfl))
  have lo : Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (pair K (num x))
      ((rowAt w y).elim (shelved shelf cell w y .low) fun x => ora (.tie x.1 x.2.1 x.2.2)) dig lowS
      (2 * s + 40 + (2 * (pair (lowK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)) (num 10240)).size + 10240 +
        ((10240 / 1088 + 2) * π.g + byLength π.g ℓ) + 5 + 1) + s + 20) := by
    have cut (u) (q : x = 2 * digits u + 1) : Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (pair K (num x)) (pure (partIn u .low)) dig
        (ap .low (ap .shr .snd (.num 1)) (.num 10240)) (2 * s + 40) := Ex.pure (h := (((X.shr (.lit 1)).low (.lit 10240)).le (by
      have := Nat.size_le_size (Nat.div_le_self x (2 ^ 1)); simp only [Nat.size_one]; omega)).ev (by rw [q, (parts_of _).1, ← digits_low]; rfl))
    have tie : tieP (Cost.pack w) (Cost.pack y) (headP (Cost.pack y)) ↔ rowAt w y ≠ none := tieP_iff w y
    cases q : rowAt w y with
    | none =>
      have miss := tie.not.2 (not_not.2 q)
      refine ex_held (α := Low) (O := ¬ tieP (Cost.pack w) (Cost.pack y) (headP (Cost.pack y)) ∧ okP t₁.snd (Cost.pack w) (Cost.pack y) (audits w))
        (g := fun u => partIn u .low) (by rw [← eK]; rfl) sx (fun z => held.1 z.2) (fun z => held.2 fun z' => z ⟨miss, z'⟩) cut
        (Ex.after (k := 5) ((?_ : Keeps (α := Low) R' E π e f _ dig
          (pair (lowK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)) (num 10240)) 10240) ℓ l₁) (by rw [← eK]; rfl))
      rw [lowK, if_neg miss]; exact high .low ▸ h (cellOf shelf w y, .low)
    | some z =>
      have met := tie.2 (q ▸ Option.some_ne_none z)
      refine ex_held (α := Low) (O := ¬ tieP (Cost.pack w) (Cost.pack y) (headP (Cost.pack y)) ∧ okP t₁.snd (Cost.pack w) (Cost.pack y) (audits w))
        (o := none) (g := fun u => partIn u .low) (by rw [← eK]; rfl) sx (fun z => absurd met z.1) (fun _ => rfl) cut
        (Ex.after (k := 5) ((?_ : Keeps (α := Low) R' E π e f _ dig
          (pair (lowK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)) (num 10240)) 10240) ℓ l₁) (by rw [← eK]; rfl))
      have := h' z.1 z.2.1 z.2.2
      rw [rowAt_some q] at this
      rw [lowK, if_pos met]; exact this
  have read : To' E (pair K (pair t₂.snd (heldK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)))) (.pair .fst (.comp (.op .get) .snd))
      (pair K (num x)) (2 * 25300 + 4) := ex ▸ ((To'.now (c := .fst) rfl).pair ((To'.now (c := .snd) rfl).comp (.now rfl))).le (by
    change 1 + (1 + 2 * (heldK t₁.snd (Cost.pack w) (Cost.pack y) (audits w)).size + 1) + 1 ≤ _; omega)
  have W : To' E (pair (pair (num 12) (code (w, y))) (pair t₁.snd (pair t₂.snd t))) (.comp .fst Ans.rest) (num (Cost.pack w)) 5 := .now rfl
  have start := (W.eq (.lit 495020043142867338694195878546262814573)).pair
    (.now rfl : To' E _ (.pair Ans.rest (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (pair (code (w, y)) (pair t₁.snd t₂.snd)) 13)
  rw [show num (if Cost.pack w = 495020043142867338694195878546262814573 then 1 else 0) = Ans.bit (audits w) by unfold Ans.bit; congr] at start
  obtain ⟨m₁, b₁, run₁⟩ := start; obtain ⟨m₂, b₂, run₂⟩ := pre; obtain ⟨m₃, b₃, run₃⟩ := read
  refine ⟨_, (((ex_join lo hi).after run₃).after run₂).after run₁, ?_⟩
  have s' : Nat.size 495020043142867338694195878546262814573 = 129 := by decide +kernel
  have : Nat.size 12 = 4 := by decide
  rw [r.steps', eℓ, show 10240 / 1088 + 2 = 11 by norm_num, show 268425216 / 1088 + 2 = 246716 by norm_num]
  clear eℓ
  simp only [Val.size, show (code w).size = (Cost.pack w).size + 1 from rfl, show (code y).size = (Cost.pack y).size + 1 from rfl,
    show Part.bits .high = 268425216 from rfl] at *
  omega
end MoulinMajority.Counted.Forgery.Ans
