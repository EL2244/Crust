import Cost.Proof.Range.Program
import Cost.Proof.Range.Late
import Cost.Proof.Range.Solvers
import Cost.Proof.Range.Sim
import Cost.Proof.Range.Held
import Cost.Proof.Nilas.Top
import RangeKeys.Proof.Top
import RangeKeys.Proof.Outer
import RangeKeys.Proof.Seals
import RangeKeys.Proof.Reads
import RangeKeys.Proof.Guesses
import RangeKeys.Proof.Guards
import RangeKeys.Proof.Counts
import RangeKeys.Proof.Reshares
/-! # The counted claim on range keys, its numbers and its quantum reading -/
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
variable {F : Form} {g : ℕ}

theorem fit_of (h : F.Ok) (hC : #F.C ≤ F.G.f) : ∃ E, F.G.Fit E (2 * F.L + 4) := by
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hC (by rw [Fintype.card_fin]; change (F.N - 1) / 3 ≤ F.N; omega)
  refine ⟨(T.orderEmbOfFin hc).toEmbedding, ⟨h.2.1, h.2.2.1⟩, fun j hj => ?_, fun pk terms pk' terms' e => ?_, _root_.Nilas.Rows.stock_bounded F.L⟩
  · have : j ∈ Set.range (T.orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; exact hT hj
    exact this
  · have e : F.pre ++ pk.encode ++ terms = F.pre ++ pk'.encode ++ terms' := e
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e
    exact (List.append_inj e (by rw [PK.length_encode, PK.length_encode])).1
theorem unforgeable_of (hK : ∀ F [Fine F], LatticeCert F) (hE : ∀ F [Fine F], EufProgram F) (hM : ∀ F [Fine F], MsisProgram F) : Unforgeable := fun F ok hC => by
  have : Fine F := ⟨ok⟩
  obtain ⟨E, hG⟩ := fit_of ok hC
  choose D sD hD using hE F
  obtain ⟨M, sM, hM⟩ := hM F
  choose K sK _ eK hK' using fun τ => (hK F E τ).1
  choose S sS _ eS hS' using fun τ => (hK F E τ).2
  refine ⟨⟨D, M, K, S⟩, sD, sM, fun τ => ⟨(sK τ).trans (by decide), (sS τ).trans (by decide)⟩, fun g x A hA => ?_⟩
  choose P n f o C B laid law using fun τ => hK' τ g x.w
  choose P' n' f' o' C' B' laid' law' using fun τ => hS' τ g x.w
  have k (τ) := lattice_runs (eK τ) (C τ) (B τ) (laid τ) hA
  have k' (τ) := lattice_runs (eS τ) (C' τ) (B' τ) (laid' τ) hA
  refine ⟨⟨fun i => (hD i g x A hA).1, (hM g x A hA).1, fun τ => ⟨(k τ).1, (k' τ).1⟩⟩, fun v hv => ?_⟩
  intro c
  have out : outer A x.m ≤ outside ⟨D, M, K, S⟩ g A x :=
    add_le_add (sum_le_sum fun i _ => (hD i g x A hA).2) (by split_ifs; exacts [le_rfl, (hM g x A hA).2])
  have core (τ) (_ : τ ∈ univ) : ShortLived.chance F.G.signer (toOne E A τ) ≤
      (v.under (max · 2) c).set 1 (4 * F.n + 8 * x.m + 4) F.n (F.n * (16 / 2 ^ 1000)) + 1.004 * (lattice ⟨D, M, K, S⟩ g A τ + 1 / 2 ^ 199) := by
    have rules := (reduces_of outer_holds reshares seals reads guards guesses counts F.G E _ hG A x.qS x.m v hA.1 hv).2 τ
    have b := Short.bound Short.hintsNear Short.keyNear (ShortLived.rowsFit F.r ok.1 F.n).1 one_ranges _ x.m _ rules.2 rules.1 (Nilas.factor_le (small (F := F)).2.2.2.2.1)
    exact b.trans (le_of_eq (congrArg (_ + 1.004 * ·) (congrArg (· + 1 / 2 ^ 199) (congrArg₂ (· + ·)
      ((law τ A).trans (mlwe_same (W := .romWith Side.law) fun a t => (k τ).2 (a, t))) ((law' τ A).trans (stmsis_same (W := .romWith Side.law) fun a t => (k' τ).2 (a, t)))))))
  exact (outer_holds F.G E _ hG A x.m hA.1.2).trans (add_le_add out (lift_mono F.G v _ ENNReal.toReal_nonneg (sum_le_sum core)
    (core_near reshares seals reads guards guesses counts F.G E _ hG A x.qS x.m v hA.1 hv)))
theorem hosted (F : Form) [Fine F] : HostCode F := hostCode F (earlyCode F) (lateCode F)
theorem unforgeable : Unforgeable := unforgeable_of (fun F _ => latticeCert (hosted F) simCode heldLaw) (fun F _ => eufProgram (eufCert (hosted F)))
  fun F _ => msisProgram (msisCert (hosted F))
theorem steps_claim : Steps := fun F ⟨hr, _, hN, _, hn, hΛ, _⟩ hL g h => by
  have c := (Short.rows_small _ hr).2.2.2.1
  have a (k : ℕ) {N Λ : ℕ} (e : F.N ≤ N) (e' : F.Λ ≤ Λ) : (F.N + k) * F.Λ ≤ (N + k) * Λ := Nat.mul_le_mul (by omega) e'
  have l := Nat.mul_le_mul hL (show 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * (2 ^ 20 * 9) by unfold toll; omega)
  refine ⟨?_, fun e e' => ?_, fun e => ?_⟩
  · have := a 8 hN hΛ; have := Nat.mul_le_mul (Nat.add_le_add_right (a 2 hN hΛ) (2 ^ 8)) (Nat.mul_le_mul_left (2 ^ 10) h)
    simp only [steps, toll] at *; omega
  · have := a 8 e e'; have := Nat.mul_le_mul (Nat.add_le_add_right (a 2 e e') (2 ^ 8)) (Nat.mul_le_mul_left (2 ^ 10) h)
    simp only [steps, toll] at *; omega
  · have := Nat.mul_le_mul (Nat.mul_le_mul e hN) hΛ; simp only [cellBits]; omega
theorem factor_claim : Factor := by
  refine ⟨fun r hr m m' => ?_, fun n r h => by simp only [lookUnits, perms]; omega, fun p h => by omega⟩
  have : r.b ∈ [9, 10, 11, 12, 13] := (by decide +kernel : ∀ r ∈ rows, r.b ∈ [9, 10, 11, 12, 13]) r hr
  simp only [commitUnits, blocks, blocks']
  generalize r.b = b at *
  obtain ⟨c, d, e, e₁, e₂, e₃, h₁, h₂, h₃⟩ : ∃ c d e, (512 + 24 * m + b * m' + 1087) / 1088 = c ∧ (25 * m + 1087) / 1088 = d ∧ (b * m' + 1087) / 1088 = e ∧
      512 + 24 * m + b * m' ≤ 1088 * c ∧ 1088 * d ≤ 25 * m + 1087 ∧ 1088 * e ≤ b * m' + 1087 := ⟨_, _, _, rfl, rfl, rfl, by omega, by omega, by omega⟩
  rw [e₁, e₂, e₃]; clear e₁ e₂ e₃
  have one : c = 1 ∧ d ≤ 1 ∧ e ≤ 1 ∨ 2 ≤ c := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rcases one with ⟨rfl, _, _⟩ | _ <;> split_ifs <;> exact ⟨by omega, by omega, by omega⟩
open Circuit Shape in
theorem shapes_claim : Shapes := fun F ok E => by
  have : Fine F := ⟨ok⟩
  have dig (x : Dig) : (bits 513).Holds (code x) := Nat.le_of_succ_le_succ (Nilas.dig_size x)
  have pad (b : ℕ) (x : Pad b) : (entries 1536 (.bits b)).Holds (code x) := by
    have := Nilas.entries_holds (t := .bits b) (fun y : ZMod (2 ^ b) => Nilas.bits_holds (Nat.size_le.2 (ZMod.val_lt y))) (List.ofFn x)
    rwa [List.length_ofFn] at this
  refine ⟨⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, ⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩,
    fun ℓ x e => ((Ladder.shapes (bare 0)).2.1 x ℓ e).2, fun e op => ?_⟩
  · have l := Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)
    have kind {j : ℕ} (e₁ : t.left = known (num 1)) (e₂ : t.right.left = known (num j)) : ∃ z, x = .inr z ∧ (code z).fst = num j := by
      rw [e₁] at l
      obtain y | z := x
      · exact absurd (num.inj l.1) (by decide)
      · have := (Shape.sides (p := (code z).fst) (q := (code z).snd) (by cases z <;> exact l.2)).1
        rw [e₂] at this; exact ⟨z, rfl, this⟩
    simp only [sideLent] at e
    split at e <;> cases e <;> obtain ⟨z, rfl, ez⟩ := kind (by assumption) (by assumption) <;> cases z <;> have := num.inj ez <;> first | omega | skip
    exacts [dig r, ⟨Nilas.Entries.holds (X := Vec 6 Fq) r.1, pad _ r.2⟩]
  · have l := (Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)).1
    simp only [hashLent] at e
    split at e <;> cases e
    rename_i h; rw [h] at l
    obtain x | x := x
    exacts [Nat.le_of_succ_le_succ (out_size r).le, absurd (num.inj l) (by decide)]
  · obtain ⟨-, -, hN, hU, -, hΛ, -⟩ := ok
    have o := Nilas.entries_holds (t := bits 23) (fun y : Fq => Nilas.bits_holds (Nat.size_le.2 ((ZMod.val_lt y).trans (by decide)))) (List.ofFn op)
    rw [List.length_ofFn] at o
    exact ⟨rfl, ⟨Nat.size_le.2 (e.1.isLt.trans hU), Nat.size_le.2 (e.2.1.isLt.trans_le hN), Nat.size_le.2 (e.2.2.isLt.trans_le hΛ)⟩, o⟩
theorem leaves_wider {Q α : Type} {R : Q → Type} {P P' : α → Prop} (h : ∀ a, P a → P' a) : ∀ {p : Prog Q R α}, Leaves P p → Leaves P' p
  | .ret _, u => h _ u | .draw _ _, u => fun b => leaves_wider h (u b) | .ask _ _, u => fun b => leaves_wider h (u b)
theorem ask_inj {G : Setting} {κ l} : ∀ (x y : Ask G), Neat (.ask κ l x) → Neat (.ask κ l y) → code x = code y → x = y := by
  have tag {x y : Ask G} (e : code x = code y) : x.ctorIdx = y.ctorIdx := by
    have t (x : Ask G) : (code x).fst = num x.ctorIdx := by cases x <;> rfl
    exact num.inj ((t x).symm.trans (e ▸ t y))
  intro x y hx hy e
  have h := tag e
  cases x <;> cases y <;> first | (simp [Ask.ctorIdx] at h; done) | skip
  · rfl
  · exact congrArg _ (code_inj (pair.inj e).2)
  · have := code_inj (α := Party G × (Lot G → Dig)) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
  · exact congrArg _ (deal_inj hx hy (pair.inj e).2)
  · rfl
  · exact congrArg _ (plan_inj hx hy (pair.inj e).2)
  · rfl
  · have := code_inj (α := (Fin G.D → Fin 17 → Fq) × Bytes) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
  · have := code_inj (α := ℕ × Bytes × Pad G.b) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
  · exact congrArg _ (code_inj (α := ℕ) (pair.inj e).2)
  · have := code_inj (α := ℕ × (Fin G.D → Fin 17 → Fq)) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
theorem move_inj {G : Setting} : Set.InjOn (code (α := Move G)) {y | Neat y} := fun x hx y hy e => by
  have t (x : Move G) : (code x).fst = num x.ctorIdx := by cases x <;> rfl
  have h := num.inj ((t x).symm.trans (e ▸ t y))
  cases x <;> cases y <;> first | (simp [Move.ctorIdx] at h; done) | skip
  · exact congrArg _ (code_inj (α := Bytes) (pair.inj e).2)
  · have := code_inj (α := Label G × (Fin 17 → Fq)) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
  · obtain ⟨e₁, e⟩ := pair.inj (pair.inj e).2; obtain ⟨e₂, e₃⟩ := pair.inj e
    obtain rfl := code_inj (α := Fin G.U) e₁; obtain rfl := code_inj (α := Party G) e₂; exact congrArg _ (ask_inj _ _ hx hy e₃)
  · have := code_inj (α := Party G × Bytes) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
theorem codes_claim : Codes := fun F ok => by
  have : Fine F := ⟨ok⟩
  refine ⟨move_inj, fun _ => Faithful.inj, fun f f' e => ?_, Faithful.inj, ?_, size_instance, size_seed, ?_,
    fun sk m => leaves_wider (fun _ h => h.trans (by decide)) (Gyre.sign_short _ F.L sk.1 sk.2 m)⟩
  · obtain ⟨e₁, e⟩ := pair.inj e; obtain ⟨e₂, e⟩ := pair.inj e; obtain ⟨e₃, e⟩ := pair.inj e; obtain ⟨e₄, e⟩ := pair.inj e; obtain ⟨e₅, e₆⟩ := pair.inj e
    have k := code_inj (α := Rho × Mat × Vec 6 (Fin 1024)) e₁
    have a₂ := code_inj (α := Bytes) e₂; have a₃ := DFunLike.coe_injective (code_inj (α := Fin F.G.D → Party F.G) e₃)
    have a₄ := code_inj (α := Fin F.G.D → Sig) e₄; have a₅ := code_inj (α := Bytes) e₅; have a₆ := code_inj (α := List Sig) e₆
    obtain ⟨⟨_, _, _⟩, _, _, _, _, _⟩ := f; obtain ⟨⟨_, _, _⟩, _, _, _, _, _⟩ := f'
    simp only [Prod.mk.injEq] at k a₂ a₃ a₄ a₅ a₆
    obtain ⟨rfl, rfl, rfl⟩ := k; subst a₂ a₃ a₄ a₅ a₆; rfl
  · rintro ((x | x) | x) <;> exact fun _ _ e => code_inj e
  · rintro (y | _ | _ | _) r
    exacts [(out_size r).le.trans (by decide), (Nilas.dig_size r).trans (by decide), (cover_size r).trans (by decide), by
      have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega]
theorem forgers_claim : Forgers := fun F B => by
  refine .trans (congrArg _ (funext fun pk => ?_)) (euf_aside (F := F) _).symm
  refine (Common.via_self _).symm.trans (.trans (congrArg (Prog.via · _) (funext ?_)) (Common.via_via ..).symm)
  rintro ((y | z) | m) <;> rfl
open Superposed in
theorem lifts_claim : Lifts := fun F Q' I' α' R' _ _ _ _ _ M A more o k ok g T j q d h i hg hi hA => by
  intro E hM
  have wide : Law.Pointwise Move.isHash (Sum.elim o fun _ => true) k (around (F := F) R' E M I' α').host := fun y s hy =>
    let ⟨f, p, e⟩ := hM.2 y s hy; ⟨f, plain_wider (by rintro (z | z) u; exacts [u, rfl]) p, e⟩
  have fee (z : Q' ⊕ ℕ × Val) : g ≤ E.toll (z.map code id) := by
    have t (n : ℕ) : g ≤ toll g n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    cases z; exacts [(t _).trans (Nat.le_add_right _ _), t _]
  have along {β : Type} : ∀ {p : Cost.Low R' β} {k m}, Law.Plain (Sum.elim o fun _ => false) p k →
      Along E (2 ^ 17) (fun z => !Sum.elim o (fun _ => false) z) p m fun _ j => j = m := fun {p} => by
    induction p with
    | ret => exact fun _ => rfl
    | draw => exact fun u => u.elim
    | ask z f ih => exact fun u r _ => by beta_reduce; rw [u.1]; exact ih r (u.2.2 r)
  have within (s : Val) : Within Move.Reply R' E (2 ^ 17) (Sum.elim o fun _ => false) M (Move.isHash (G := F.G)) s := fun y hy => by
    obtain ⟨f, p, e⟩ := hM.2 y s hy
    have e' : (·, s) <$> (keeps Move.Reply R' E M).ans s y = (·, s) <$> f :=
      Eq.trans (bind_bind (link E M.ans (.pair (code y) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)) ((if_pos hy).symm.trans e)
    exact along (k := k) (plain_unmap (f := (·, s)) (e' ▸ plain_map _ p))
  exact ⟨Superposed.lifted hA wide, lives hA wide hM.1 hi hg fun z _ => fee z, usual _ _ _ I' Q' α' Move.Reply R' _ M _ _ k i A j q d h _ _ _ hA (Superposed.lifted hA wide)
    ((lives (c := Sum.elim o fun _ => false) hA wide hM.1 hi hg fun z _ => fee z).imp fun s _ => within s)⟩
end Cost.Range
