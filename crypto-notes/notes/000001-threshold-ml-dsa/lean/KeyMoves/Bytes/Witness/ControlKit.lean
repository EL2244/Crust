import KeyMoves.Bytes.Witness.Chance
import KeyMoves.Bytes.Proof.CoreFix

/-! # Tools for the controls: the claim without one of its terms, and chances of short programs -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask)

/-- The claim `Realizes` in the form of `realizes_iff`, with `adv` in the place of all advantages. -/
def RealizesWithOnly (adv : ∀ {T : Sorts} {F : Frame T}, (Public → Prog (Call F) Call.Ans Prop) → ℝ) : Prop :=
  ∀ (T : Sorts) (F : Frame T) C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃, Premises F C A e₁ e₂ e₃ γ calls made held q₁ q₂ q₃ →
    realChance (realCode (F := F) C A) ≤ idealChance (idealCode (F := F) C A) + (adv (realCode (F := F) C A) + rest F γ calls made held) +
      (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)
theorem realizes_both : Realizes ↔ RealizesWithOnly fun code => ccas code + eufs code := realizes_iff

variable {T : Sorts} {F : Frame T} {α : Type} {code : Public → Prog (Call F) Call.Ans Prop}
theorem real_all (hs : ∀ links : Links F, ∃ sign : Place → ℕ → ℕ, ∀ p d, signOf links p d = .pure (sign p d)) (h : ∀ keys coins links t sign,
    ∃ r ∈ Fixed.run ⟨t, kemOf keys coins, (some <| coins ·), sign⟩ (pub keys links) false (code (pub keys links)) ([], []), r.1) : realChance code = 1 := by
  rw [real_eq, ENNReal.toReal_eq_one_iff]
  refine le_antisymm (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
    (le_mean _ fun keys _ => le_mean _ fun coins _ => le_mean _ fun links _ => le_mean _ fun r hr => (ind_pos ?_).ge)
  obtain ⟨sign, e⟩ := hs links
  exact Fixed.run_all (ω := ⟨fun z => (Table.law F z).support_nonempty.choose, kemOf keys coins, (some <| coins ·), sign⟩) (W := (·.1)) e
    (fun t _ => h keys coins links t sign) r hr
theorem ideal_none (hs : ∀ links : Links F, ∃ sign : Place → ℕ → ℕ, ∀ p d, signOf links p d = .pure (sign p d)) (h : ∀ (keys : Keys F) links t kem sign,
    ∃ r ∈ Fixed.run ⟨t, kem, fun _ => none, sign⟩ (pub keys links) true (code (pub keys links)) ([], []), ¬ r.1) : idealChance code = 0 := by
  rw [ideal_eq, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_zero_iff.1 (mean_le _ fun keys _ => mean_le _ fun links _ => mean_le _ fun c _ => mean_le _ fun r hr => (ind_neg ?_).le))
  obtain ⟨sign, e⟩ := hs links
  exact Fixed.run_all (ω := ⟨fun z => (Table.law F z).support_nonempty.choose, idealKem keys c, fun _ => none, sign⟩) (W := (¬ ·.1)) e
    (fun t _ => h keys links t _ sign) r hr

/-- The answer stands in the table `G`, or it is that of the KEM. -/
def Sees (G : Tbl F) (kem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → a.Reply) : (c : Call F) → c.Ans → Prop
  | .str o, v => look G o = some v
  | .kem a, v => v = kem a
  | _, _ => True
section
variable {P : Public} {strict : Bool} {opens : F.Slot → Option F.suite.Coins} {kem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → a.Reply}
  {sg : List (Place × ℕ × ℕ) → Place → ℕ → Unit → PMF (ℕ × Unit)}
theorem ends_seen {p : Prog (Call F) Call.Ans α} {post : α → Prop} {u G} (h : Obeys (fun _ => True) (Sees G kem) p post) :
    ∀ r ∈ (lawWith (answers P strict opens (fun a t => .pure (kem a, t)) sg) p u).support, Bytes.Within r.2.2.1 G → post r.1 := by
  induction p generalizing u with
  | ret a => intro r hr _; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r m
  | ask c k ih =>
    intro r hr w
    obtain ⟨y, a, m⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih y.1 (h.2 _ ?_) r m w
    have later := lawWith_inv (h := answers P strict opens (fun a t => .pure (kem a, t)) sg) (Inv := fun u : Sigs × Tbl F × Unit => Bytes.Within y.2.2.1 u.2.1)
      (fun _ _ i _ b z v e => answers_within b z v (i z v e)) _ (fun _ _ => id) r m
    cases c <;> simp only [answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, exists_eq_left] at a
    case str => obtain ⟨_, b, rfl⟩ := a; exact w _ _ (later _ _ (ro_within b).2)
    case kem => exact a ▸ rfl
    all_goals trivial
theorem clash_rare {p : Prog (Call F) Call.Ans α} {n : ℕ} (hp : p.Calls Call.isOracle n) :
    mean (lawWith (answers P strict opens (fun a t => .pure (kem a, t)) sg) p (start F)) (fun r => ind (Clash r.2.2.1)) ≤ n * (n * (2 ^ F.bits : ℝ≥0∞)⁻¹) := by
  have one (z : @Table T) (G : Tbl F) {m : ℕ} (l : 1 ≤ m) (i : Tab.size G + m ≤ n) :
      mean (ro (Table.law F) z G) (fun r => ind (Clash r.2)) ≤ ind (Clash G) + n * (2 ^ F.bits : ℝ≥0∞)⁻¹ := by
    have l' : 1 ≤ n := l.trans (by exact_mod_cast le_add_self.trans i)
    have := ro_birthday (Table.law F) (mark F) mark_rare (call z) (n := 1) (s₀ := n - 1) (Prog.Calls.call_one z).law G (by
      rw [← ENat.add_le_add_iff_right (ENat.natCast_ne_top 1), ← Nat.cast_add, Nat.sub_add_cancel l']
      exact le_trans (by gcongr) i)
    rwa [lawWith_call, Nat.cast_one, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel l'] at this
  have size (z : @Table T) (G : Tbl F) {m : ℕ} (l : 1 ≤ m) (i : Tab.size G + m ≤ n) {r} (hr : r ∈ (ro (Table.law F) z G).support) :
      Tab.size r.2 + (m - 1 : ℕ) ≤ n := by
    refine le_trans (add_le_add_left (ro_size _ hr) _) ?_
    rwa [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' l]
  refine (mean_lawWith_le_calls (h := answers P strict opens (fun a t => .pure (kem a, t)) sg) (Ψ := fun u => ind (Clash u.2.1))
    (Inv := fun m u => Tab.size u.2.1 + m ≤ n) (fun c u m l i r hr => ?_) (fun c u m l i => ?_) hp.law hp.law (by simp [start, Tab.size, Tab.dom])).trans
    (by rw [ind_neg (fun ⟨_, _, _, _, _, e, _⟩ => nomatch e), zero_add])
  · cases c <;> simp only [answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, exists_eq_left] at hr
    case opens | check => exact hr ▸ i
    case kem => exact hr ▸ le_trans (by gcongr; exact Nat.sub_le ..) i
    case sign => obtain ⟨_, -, rfl⟩ := hr; exact i
    all_goals obtain ⟨_, h, rfl⟩ := hr; exact size _ _ l i h
  · cases c <;> simp only [answers, mean_map, mean_pure, mean_const, le_self_add]
    all_goals simpa [Call.isOracle] using one _ _ l i
end
theorem real_seen (h : ∀ keys coins links G, Obeys (fun _ => True) (Sees G (kemOf keys coins)) (code (pub keys links)) id) : realChance code = 1 := by
  rw [real_eq, ENNReal.toReal_eq_one_iff]
  exact le_antisymm (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (le_mean _ fun keys _ => le_mean _ fun coins _ =>
    le_mean _ fun links _ => le_mean _ fun r hr => (ind_pos (ends_seen (h keys coins links _) r hr fun _ _ => id)).ge)
/-- The uniform secret of a slot seldom equals a function of its coins. -/
theorem secret_rare (keys : Keys F) (x : F.Slot) (g : F.suite.Coins → GyreHelped.Links.Key) :
    mean (unif (Caps F)) (fun t => ind ((idealKem keys t (.link x)).2 = g (t x).1)) ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow F.Slot (fun _ => F.suite.Coins) fun _ => GyreHelped.Links.Key).symm, mean_unif_prod]
  refine mean_le _ fun c _ => ?_
  let y := (GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host (ctOf keys fun z => (c z, 0)) x.host (ctOf keys (fun z => (c z, 0)) x)).getD x
  show mean _ (fun u : F.Slot → GyreHelped.Links.Key => ind (u y = g (c x))) ≤ _
  rw [GyreHelped.Links.mean_unif_entry y]
  simp only [update_self, mean_const, mean_ind_eq, unif_apply]
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem ideal_rare {n : ℕ} (hn : ∀ P, (code P).Calls Call.isOracle n) (x : F.Slot) (g : F.suite.Coins → GyreHelped.Links.Key)
    (h : ∀ (keys : Keys F) links (t : Caps F) G, (Injective fun p => (keys p).1) → ¬ Clash G → (idealKem keys t (.link x)).2 ≠ g (t x).1 →
      Obeys (fun _ => True) (Sees G (idealKem keys t)) (code (pub keys links)) Not) :
    idealChance code ≤ F.n ^ 2 * twice F.suite.keygen + (1 / 2 ^ 256 + n ^ 2 / 2 ^ F.bits) := by
  have t₁ : 0 ≤ twice F.suite.keygen := ENNReal.toReal_nonneg
  rw [ideal_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono _ (g' := fun keys => ind (¬ Injective fun p => (keys p).1) +
    ((2 ^ 256 : ℝ≥0∞)⁻¹ + n * (n * (2 ^ F.bits : ℝ≥0∞)⁻¹))) fun keys _ => mean_le _ fun links _ => ?_).trans ?_)
  · by_cases inj : Injective fun p => (keys p).1; swap
    · exact (mean_le_one _ fun _ => mean_ind_le_one ..).trans ((ind_pos inj).ge.trans le_self_add)
    refine le_trans ?_ le_add_self
    refine (mean_mono _ (g' := fun t => ind ((idealKem keys t (.link x)).2 = g (t x).1) + n * (n * (2 ^ F.bits : ℝ≥0∞)⁻¹)) fun t _ => ?_).trans
      ((mean_add_const ..).trans_le (add_le_add_left (secret_rare keys x g) _))
    by_cases e : (idealKem keys t (.link x)).2 = g (t x).1
    · exact (mean_ind_le_one ..).trans ((ind_pos e).ge.trans le_self_add)
    exact ((mean_ind_mono _ fun r hr w => by_contra fun no => ends_seen (h keys links t _ inj no e) r hr (fun _ _ => id) w).trans
      (clash_rare (hn _))).trans le_add_self
  · rw [mean_add_const, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_div]
    rw [div_eq_mul_inv, sq (n : ℝ≥0∞), mul_assoc]
    exact add_le_add_left (twice_le ..) _

section
variable {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} {A : α → Prop} {B : β → Prop} (h : Leaves A p) (g : ∀ a, A a → Leaves B (f a)) : Leaves B (p >>= f) := by
  induction p with
  | ret a => exact g a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun v => ih v (h v)
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by induction p <;> trivial
theorem leaves_fst {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {A : α → Prop} (hp : Leaves A p) (s) : Leaves (A ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask c k ih => exact leaves_bind (leaves_any _) fun r _ => ih _ (hp _) _
theorem leaves_quiet {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {o : Q → Bool} {I : σ → Prop} (hh : ∀ x s, o x = false → I s → Leaves (I ·.2) (h x s))
    {p : Prog Q R α} (hp : p.Calls o 0) {s} (hs : I s) : Leaves (I ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask c k ih => exact leaves_bind (hh c s (by simpa using hp.1) hs) fun r i => ih _ (by simpa using hp.2 _) i
end
/-- The calls that test a signature. -/
def isCheck : Call F → Bool | .check .. => true | _ => false
/-- A forger that sees no test of a signature gives out the empty message with the signature 0. -/
theorem eufs_zero (hq : ∀ P, (code P).Calls isCheck 0) (hv : ∀ vk, F.suite.verify vk [] 0 = false) : eufs code = 0 := sum_eq_zero fun p _ => by
  have quiet {Q R} (P kem sign opens) : Leaves (·.2.2 = []) (aside (Table.law F) ((code P).serve (serve (Q := Q) (R := R) P false opens kem sign) ([], []))) :=
    leaves_bind (leaves_fst (leaves_quiet (I := fun s : Sigs => s.2 = []) (fun c s a b => by
      cases c
      case check => cases a
      case opens => exact b
      all_goals exact leaves_bind (leaves_any _) fun _ _ => b) (hq P) rfl) _) fun _ => id
  have out (vk) : Leaves (· = ([], 0)) (forger code p vk) := by
    unfold forger
    refine leaves_bind (leaves_any _) fun keys _ => leaves_bind (leaves_any _) fun coins _ => leaves_bind (leaves_any _) fun links _ =>
      leaves_bind (quiet _ _ _ _) fun r e => ?_
    show ((r.2.2.find? _).map _).getD _ = _
    rw [e]; rfl
  unfold SigScheme.euf
  rw [Env.pr_eq_mean, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_zero_iff.1 (mean_le _ fun s _ => mean_le _ fun r hr => (ind_neg (lawWith_leaves (P := Not) ?_ s r hr)).le))
  exact leaves_bind (leaves_any _) fun k _ => leaves_bind (leaves_fst (out k.1) _) fun ⟨⟨m, x⟩, log⟩ e => by cases e; exact fun w => Bool.false_ne_true ((hv _).symm.trans w.1)
theorem toy_signs {n cap bare lax} (links : Links (small n cap (toy bare lax))) : ∃ sign : Place → ℕ → ℕ, ∀ p d, signOf links p d = .pure (sign p d) := by
  have : ∀ p d, ∃ x, signOf links p d = .pure x := fun p d => by unfold signOf; split <;> exact ⟨_, rfl⟩
  choose sign e using this
  exact ⟨sign, e⟩
/-- On two places with one nonce each, the terms that are no advantages are small. -/
theorem rest_tiny {n cap bare lax calls made held} (hn : n ≤ 2) (hc : cap ≤ 1) (h₁ : calls ≤ 2 ^ 10) (h₂ : made ≤ 2 ^ 10) (h₃ : held ≤ 2 ^ 14) :
    rest (small n cap (toy bare lax)) (1 / 2 ^ 256) calls made held ≤ 1 / 2 ^ 200 := by
  have s : Fintype.card (small n cap (toy bare lax)).Slot ≤ 8 := by
    show Fintype.card (Fin n × Fin cap × Bool × Fin n) ≤ 8
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact Nat.mul_le_mul hn (Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 hn))
  have t := toy_twice bare lax
  have t₁ : 0 ≤ twice (toy bare lax).keygen + twice (toy bare lax).linkgen := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  unfold rest
  generalize Fintype.card (small n cap (toy bare lax)).Slot = S at *
  have : (S : ℝ) ≤ 8 := by exact_mod_cast s
  have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have : (calls : ℝ) ≤ 2 ^ 10 := by exact_mod_cast h₁
  have : (made : ℝ) ≤ 2 ^ 10 := by exact_mod_cast h₂
  have : (held : ℝ) ≤ 2 ^ 14 := by exact_mod_cast h₃
  simp only [small, toy_failure, mul_zero, zero_add]
  calc _ ≤ 2 ^ 2 * (2 / 2 ^ 256) + 4 * (2 ^ 10 + 8) * (2 ^ 10 + 2 ^ 14 + 8) * (1 / 2 ^ 256) + 16 * (2 ^ 10 + 2 ^ 14 : ℝ) ^ 2 / 2 ^ 256 +
      4 * (2 ^ 10 + 2 ^ 14) / 2 ^ 256 := by gcongr
    _ ≤ _ := by norm_num

end KeyMoves.Bytes.Witness
