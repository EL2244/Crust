import Refine.Nunatak.Proof.Signer.Codes
import Refine.Nunatak.Proof.Signer.After
/-! # A body up to its end, and empty bodies -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
variable {S : Setup} {I : In} {P : Got} {st : St}
open Form

theorem Form.open_eq (p : Plan) (a : At) (x : Option (GF × GF × GF)) (hs) (c : Option (GF × GF)) (v) (rest : Bytes) :
    (bodyBytes gfEnc p a ⟨x, hs, c, v, none⟩).dropLast ++ rest = flag x.isSome ++
      ((x.elim [] fun x => fieldBytes x.1 ++ fieldBytes x.2.1 ++ fieldBytes x.2.2) ++ ([.ofNat 256 hs.length] ++
      ((hs.zipIdx.flatMap fun h => halfBytes p (a.halves + h.2) h.1) ++ (flag c.isSome ++
      ((c.elim [] fun x => fieldBytes x.1 ++ fieldBytes x.2) ++ (flag v.isSome ++
      (v.elim [] (levelEnc (a.count a.levels)) ++ rest))))))) := by
  have e (A : Bytes) : (A ++ flag false ++ []).dropLast = A := by simp [flag]
  refine (congrArg (· ++ rest) (e _)).trans ?_
  repeat rw [← List.append_assoc]
  rfl
theorem readOpen_bytes {y b rest} (ok : I.rq.plan.Ok) (h : readOpen S I P st y = .ok (b, rest)) :
    b.fin = none ∧ Normal I.rq.plan (atTheirs I st) b ∧
      y = (bodyBytes gfEnc I.rq.plan (atTheirs I st) b).dropLast ++ rest := by
  obtain ⟨has, m₀, e₀, h₁⟩ := Form.bind_ok.1 h
  obtain ⟨_, m, r₀, h₂⟩ := Form.bind_ok.1 h₁
  obtain ⟨first, m₁, e₁, h₃⟩ : ∃ first m₁, (if has = true then some <$> readFirst S I P st else pure none) m = .ok (first, m₁) ∧
      (do
        let count := number (← cut 1)
        let halves ← (List.range count).mapM fun i => readHalf I (theirsN st + i)
        let coin ← optional (readCoin I st (max (mineN st) (theirsN st + count)))
        let level ← optional (readLevel S I P st)
        pure ⟨first, halves, coin, level, none⟩ : Reader (Body gfField)) m₁ = .ok (b, rest) := by
    cases has <;> exact Form.bind_ok.1 h₂
  obtain ⟨z, m₂, e₂, h₄⟩ := Form.bind_ok.1 h₃
  obtain ⟨hs, m₃, e₃, h₅⟩ := Form.bind_ok.1 h₄
  obtain ⟨coin, m₄, e₄, h₆⟩ := Form.bind_ok.1 h₅
  obtain ⟨level, m₅, e₅, h₇⟩ := Form.bind_ok.1 h₆
  obtain ⟨hb, w₆⟩ := Form.pure_ok.1 h₇
  obtain ⟨n₅, w₅⟩ := (optional_iff (level_ok (levelCount_all ok _))).1 ((guards_level.optional _ _ _).1 e₅).1
  obtain ⟨-, w₄⟩ := (optional_iff coin_ok).1 (((guards_coin _).optional _ _ _).1 e₄).1
  obtain ⟨n, n₃, w₃⟩ := (mapM_ok fun i => half_ok ok.1 ok.2.2.1 (theirsN st + i)).1
    ((guards_mapM (fun i => guards_half (theirsN st + i)) _ _ _ _).1 e₃).1
  obtain ⟨l, w₂⟩ := cut_ok.1 e₂
  obtain ⟨x, w⟩ := count_byte l
  have w₁ := ((optional_iff first_ok).1 (Form.bind_ok.2 ⟨has, m₀, e₀,
    (Form.refuse_ok.1 r₀).2 ▸ ((guards_first.branch has _ _ _).1 e₁).1⟩)).2
  subst hb
  refine ⟨rfl, ⟨n ▸ x, n₃, n₅⟩, Eq.trans ?_ (open_eq _ _ first hs coin level rest).symm⟩
  rw [w₁, w₂, w₃, w₄, w₅, w₆, n, ← w]; rfl
theorem levelCount_pos {p : Plan} (ok : p.Ok) {k : ℕ} (h : k < 5) : levelCount p k ≠ 0 := by
  have low : 3744 ≤ signerSlots p := by have := List.length_pos_of_ne_nil ok.2.2.2.1; unfold signerSlots; omega
  obtain ⟨w₁, w₂, -⟩ := Facts.widths_le (signerSlots p)
    (by have := ok.1; have := ok.2.2.1; unfold signerSlots cap Facts.maxSlots at *; omega)
  have up (b L c : ℕ) (a : 1 ≤ L) (e : L ≤ 30) (d : c * 30 ≤ b) : c ≤ (b + L - 1) / L :=
    (Nat.le_div_iff_mul_le a).2 (by have := Nat.mul_le_mul_left c e; omega)
  have b₁ : 3744 ≤ Check.before (signerSlots p) 1 := low.trans (le_max_left _ _)
  have b₂ : 124 ≤ Check.before (signerSlots p) 2 := up _ _ _ (Check.width_pos _ 1) w₁ (le_trans (by norm_num) b₁)
  have b₃ : 4 ≤ Check.before (signerSlots p) 3 := up _ _ _ (Check.width_pos _ 2) w₂ (le_trans (by norm_num) b₂)
  have two (j : ℕ) (e : 2 ≤ Check.before (signerSlots p) j) : 2 ≤ Check.width (signerSlots p) j := by
    obtain ⟨a, b⟩ := Check.least_spec (4 - j) (Check.before (signerSlots p) j)
    by_contra x
    rw [show Check.least (4 - j) (Check.before (signerSlots p) j) = 1 by unfold Check.width at x; omega, one_pow] at b
    omega
  have := two 1 (by omega); have := two 2 (by omega); have := two 3 (by omega)
  have := Check.width_pos (signerSlots p) 4
  unfold levelCount Check.count
  interval_cases k <;> simp <;> omega
theorem bare_length {p : Plan} {a : At} {b : Body gfField} (ok : p.Ok) (h : b.level.isSome → a.count a.levels ≠ 0) :
    (bodyBytes gfEnc p a b).length = 5 ↔ Bare b := by
  have pos : 0 < halfWords p a.halves := by
    refine Nat.mul_pos ?_ (side_words _).2.1
    unfold sideAt
    split
    · rename_i e; by_contra x; rw [nonceOpenings, if_neg (show ¬ 0 < p.fresh from x)] at e; cases e
    · exact List.length_pos_of_ne_nil ok.2.2.2.1
  obtain ⟨x, hs, c, v, t⟩ := b
  rw [bodyBytes_length]
  cases x <;> cases hs <;> cases c <;> cases v <;> cases t <;> simp [Bare, List.range'_succ] at h ⊢ <;> omega

end Refine.Nunatak.Engine.Exchange
