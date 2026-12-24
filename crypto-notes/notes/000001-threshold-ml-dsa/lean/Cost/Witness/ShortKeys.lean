import Cost.Proof.Short.Rows
import Cost.Witness.Ladder
import ShortLived.Witness.Controls
/-! # Witnesses for one signer with counted reductions -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Short.Witness
open Classical Common ShortLived Cost.Ladder Val
open Data (code)

/-- A forger that asks for the key, opens a session, queries the hash and asks for the response. -/
def player (r : Row) (cap : ℕ) : Adversary (r.signer cap) := fun _ => .ask (.key 0 0) fun _ => .ask (.open 0 [] 0 ((0, 0) : Mat × Pad r.b)) fun _ =>
  .ask (.hash []) fun _ => .ask (.answer 0) fun _ => .ret ([], [])
/-- At each row it meets the caps with three moves of at most `2^18` bits, and the rules with one query. It fails the caps that allow two moves. -/
def CapsMet : Prop := ∀ r ∈ rows, ∀ cap, Capped (player r cap) 3 (2 ^ 18) (2 ^ 18) 0 ∧ (Rules.counted 1).Bounds Move.isHash (player r cap) ∧
  ¬ Capped (player r cap) 2 (2 ^ 18) (2 ^ 18) 0
/-- Each row lies in the ranges that the programs serve, and nonces of width 100 do not. -/
def InRange : Prop := (∀ r ∈ rows, Sizes r.widths r.B r.cap) ∧ ¬ Sizes ⟨100, 100, 100, 100⟩ 1 1
/-- The premise on code can fail: a constant never computes the rounding, and no pair of programs computes it in zero steps. -/
def PremiseBites : Prop := ∀ O : Oracles, (∀ t, ¬ Computes O (.num 0) (enc 9) t) ∧ ∀ c, ¬ Computes O (.pair c c) (enc 9) 0
/-- The shape of a query in `Answers` holds the code of each query of `H` of that length. -/
def Shapes : Prop := ∀ (X Off : Type) [Data Off] (x : Bytes) ℓ, 8 * x.length ≤ ℓ → (hashQuery ℓ).right.Holds (code (.hash x : Move X Off))
/-- A forger that hopes for the share 0, and signs under the key 0. -/
def hopeful (S : Signer) : Adversary S := fun a => do
  let _ ← call (R := Move.Reply) (.key 0 0)
  pure ([], [← ShortLived.Witness.zeroSig (fun x => call (R := Move.Reply) (.hash x)) a []])
/-- The game can be won: this forger wins whenever the share is 0, which has a positive chance at each row. -/
def CanBeWon : Prop := (∀ S : Signer, (S.share 0).toReal ≤ chance S (hopeful S)) ∧ ∀ r ∈ rows, ∀ cap, 0 < chance (r.signer cap) (hopeful _)

open ShortLived.Witness in
theorem wins_at_zero (S : Signer) (a : Rho × Mat) : lazy (fun _ => unif Out)
    ((hopeful S a).serve (ShortLived.step S a) ⟨0, none, 0, fun _ => none⟩ >>= fun r => winsWith S call a r.1 r.2.t r.2.sessions)
    (fun _ => none) True = 1 := by
  refine (ENNReal.toReal_eq_one_iff _).1 (sure _ fun g => ?_)
  have e : ∀ x, fixed g (call x : Prg Out) = .pure (g x) := fun _ => rfl
  have ran : fixed g ((hopeful S a).serve (ShortLived.step S a) ⟨0, none, 0, fun _ => none⟩) =
      .pure (([], [zeroAt g a []]), ⟨0, some 0, 0, fun _ => none⟩) := by
    have z : image a.2 (rotP 0 0) + 0 = 0 := by
      have (n : ℕ) : rot 0 (0 : Vec n ℤ) = 0 := by funext i; simp [rot, scale, ringMul]
      simp only [rotP, Prod.fst_zero, Prod.snd_zero, this, add_zero]; exact Ladder.image_zero _
    simp only [hopeful, zeroSig, digest, serve_seq, serve_call, serve_pure, ShortLived.step, pure_bind,
      fixed_bind, fixed_map, fixed_call, fixed_pure, PMF.pure_bind, z]
    rfl
  rw [ShortLived.Witness.fixed_bind, ran, PMF.pure_bind]
  simp only [winsWith, points, List.mapM_cons, List.mapM_nil, ShortLived.Witness.fixed_bind, fixed_map, fixed_pure, PMF.pure_bind,
    accepts_zero e, fixed_recompute e, fixed_digest e]
  simp
theorem at_one {α β γ : Type} (p : PMF α) (p' : PMF β) (f : α → β → PMF γ) (y : β) (z : γ) (h : ∀ x, f x y z = 1) :
    p' y ≤ (p.bind fun x => p'.bind (f x)) z := by
  rw [PMF.bind_apply]
  calc p' y = ∑' x, p x * p' y := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by
      rw [PMF.bind_apply]; exact le_trans (by rw [h x, mul_one]) (ENNReal.le_tsum y)) _
theorem canBeWon : CanBeWon := by
  have main (S : Signer) : (S.share 0).toReal ≤ chance S (hopeful S) := by
    rw [chance, Common.Pr, Common.law_eq_lazy]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (at_one (unif (Rho × Mat)) S.share (fun a s => lazy (fun _ => unif Out)
      ((hopeful S a).serve (ShortLived.step S a) ⟨s, none, 0, fun _ => none⟩ >>= fun r => winsWith S call a r.1 r.2.t r.2.sessions)
      fun _ => none) 0 True (wins_at_zero S))
  exact ⟨main, fun r _ cap => (ENNReal.toReal_pos (ShortLived.Witness.zeroIsDrawn r.s1 r.s2) (PMF.apply_ne_top _ _)).trans_le (main (r.signer cap))⟩
theorem capsMet : CapsMet := fun r hr cap => by
  have hb := (rows_small r hr).1
  have a : (code (0 : Vec 6 Fq)).size ≤ 38401 := size_six 0
  have b : (code (0 : Mat)).size ≤ 192073 := size_mat 0
  have c : (code (0 : Pad r.b)).size ≤ 1536 * 2 + 1 :=
    (code_of_many (many_code (l := List.ofFn (0 : Pad r.b)) (r := sized 1) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact ⟨rfl, by change (0 : ZMod (2 ^ r.b)).val.size + 1 ≤ 1; simp⟩)).2.trans (by simp)
  have o : ¬ 2 ^ 18 < Nat.size 2 + 1 + (Nat.size 0 + 1 + (Nat.size 1 + 1 + (Nat.size 0 + 1 +
      ((code (0 : Mat)).size + (code (0 : Pad r.b)).size + 1) + 1) + 1) + 1) + 1 := by norm_num [size_log]; omega
  have n : ¬ 2 ^ 18 < Nat.size 3 + 1 + (Nat.size 0 + 1) + 1 := by norm_num [size_log]
  have z {p : Prop} [Decidable p] (h : ¬ p) : (true && decide p).toNat ≤ 0 := by simp [h]
  have k' : ¬ 2 ^ 18 < (code (.key 0 0 : Move (r.signer cap).X (r.signer cap).Off)).size := by
    rw [show (code (.key 0 0 : Move (r.signer cap).X (r.signer cap).Off)) = pair (num 1) (pair (num 0) (code (0 : Vec 6 Fq))) from rfl]
    simp only [Val.size, Nat.size_one, Nat.size_zero]; omega
  refine ⟨fun _ => ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩,
    ⟨z k', fun _ => ⟨(z o).trans (Nat.zero_le _), fun _ => ⟨Nat.zero_le _, fun _ => ⟨(z n).trans (Nat.zero_le _), fun _ => trivial⟩⟩⟩⟩,
    fun _ _ _ _ => ⟨le_rfl, by decide +kernel⟩⟩, (Common.Hop.rulesMeet _ _ _ _ _).1 _ 1 fun _ =>
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩, fun h => ?_⟩
  exact absurd (show 1 ≤ 0 from ((((h default).1.2 none).2 none).2 default).1) (by decide)
theorem shapes : Shapes := fun _ _ _ x ℓ h => ((Ladder.shapes Ladder.Witness.hashOnly).2.1 x ℓ h).2
theorem inRange : InRange := ⟨fun _ hr => row_sizes hr le_rfl, fun h => absurd h.2.2.1 (by norm_num)⟩
theorem premiseBites : PremiseBites := fun O => by
  refine ⟨fun t h => ?_, fun c h => ?_⟩
  · obtain ⟨-, k, -, e⟩ := h 0
    have := congrArg Prod.fst (Prog.ret.inj e)
    exact absurd this (by rw [code_listed, List.ofFn_succ]; exact fun e => nomatch e)
  · obtain ⟨-, k, l, e⟩ := h 0
    simp only [Cost.run] at e
    cases e' : Cost.run O.library c (code (0 : Vec 6 Fq)) with
    | ret x => rw [e'] at e; have := congrArg Prod.snd (Prog.ret.inj e); simp only at this; omega
    | draw _ _ => rw [e'] at e; cases e
    | ask _ _ => rw [e'] at e; cases e
end Cost.Short.Witness
