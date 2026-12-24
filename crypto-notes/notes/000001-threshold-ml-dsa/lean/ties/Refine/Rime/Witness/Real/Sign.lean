import Refine.Rime.Witness.Real.Picks
import Refine.Rime.Witness.Real.Run.Session
/-! # From the values of the run to Sign and Combine of the model -/
noncomputable section
namespace RimeReal
open Classical Rime Rime.Tie Rime.Tie.Witness Rime.Tie.Witness.Whole Rime.Encoding Rime.Masked Finset RimeReal.Values
open Common hiding Dig Seed
open Fips204 (ml65 real toMat integerToBytes)
open Fips204.Twin (dig hashNum now_eq)
open Fips204.Keccak (shake256 shake128)
open Refine.Mldsa (used)
open RimeTwin (Try pieceOf nonceOf ballOf rests phasesOf blockOf nonceIs nonceIs_spec picks_spec coinsN coinsN_spec matrixT_spec)
attribute [local instance] form
attribute [local irreducible] gaussianSample keyCheck stockPiece cells Rime.choose Wide.intt Common.image Oracles.matrix wide accept
  combine phases admissible sampleInBall w1Encode maskOf hashNum padded
attribute [local irreducible] Values.xi1 Values.key1 Values.own1 Values.pieceKey1 Values.pieceLabel1 Values.piece1 Values.boxed1 Values.mac1
  Values.certified1 Values.token1 Values.sd1 Values.coin1 Values.xi2 Values.key2 Values.own2 Values.pieceKey2
  Values.pieceLabel2 Values.piece2 Values.boxed2 Values.mac2 Values.certified2 Values.token2 Values.sd2 Values.coin2 Values.pid
  Values.idLabel Values.shared Values.pub Values.gid Values.mu Values.handle Values.ssid Values.lb Values.keySum Values.sigSum
  Values.sum Values.column0 Values.column1 Values.label01 Values.nonce01 Values.label02 Values.nonce02 Values.score0
  Values.cells0 Values.opened0 Values.high0 Values.label11 Values.nonce11 Values.label12 Values.nonce12 Values.score1
  Values.cells1 Values.opened1 Values.high1 Values.label21 Values.nonce21 Values.label22 Values.nonce22 Values.score2
  Values.cells2 Values.opened2 Values.high2
variable {φ : Fns} {κ : Caps 2}

theorem ssid_at : (sessionOf (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ)).ssid.bytes = ssid := by
  have h := ssid_is
  simp only [session, now_eq] at h
  obtain ⟨c₁, p₁⟩ := stream_is (φ := φ) (κ := κ) 0 (n := 1) rfl rfl
  obtain ⟨c₂, p₂⟩ := stream_is (φ := φ) (κ := κ) 1 (n := 2) rfl rfl
  have b : 2 ^ bits 1 = 1024 := by decide +kernel
  have w (k : Fin 3) := padded_eq (k := k) (W := (desk φ κ).sum k) fun i => by
    rw [sum_is, Pi.add_apply, Pi.add_apply, ZMod.val_add, ZMod.val_add, Nat.mod_add_mod, (matrix_facts.1 k).1, p₁, p₂]
    exact congrArg _ b
  refine at_step φ κ (x := .session ..) ?_ h
  have m : members (everyone φ κ).1 (fun j => (vals φ κ j).commit) = (vals φ κ 0).commit.bytes ++ (vals φ κ 1).commit.bytes := by
    rw [members, show List.finRange (rowAt 3).n = [0, 1] from rfl]; simp [everyone]
  have s : wraps (desk φ κ).sum = wrapBytes ((desk φ κ).sum 0) ++ (wrapBytes ((desk φ κ).sum 1) ++ wrapBytes ((desk φ κ).sum 2)) := by
    rw [wraps]; simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  rw [w, w, w] at s
  rw [c₁, c₂] at m
  simp only [inputMasked, heads, String.reduceAppend, group_is, keyed.choose_spec.2.2.2.2.2]
  show frame _ [gid, mu, le16 (setNo (everyone φ κ).1), members (everyone φ κ).1 (fun j => (vals φ κ j).commit), wraps (desk φ κ).sum] = _
  rw [m, s, show setNo (everyone φ κ).1 = 3 from (by decide : setNo (univ : Finset (Fin 2)) = 3)]; rfl
variable (φ κ) in
abbrev label : Dig := labelAt (std φ κ) (sessionOf (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ)).ssid ((desk φ κ).pick (std φ κ) (grp φ κ))
theorem label_is : (label φ κ).bytes = lb := at_step φ κ (x := .challenges ..) (by
  simp only [inputMasked, heads, String.reduceAppend, ssid_at, fun k => (picked (φ := φ) (κ := κ) k).1, Option.elim_some, List.ofFn_succ,
    List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]; rfl) lb_is
theorem answer_at (j : Fin 2) {key tk c S Y} (e₁ : two key1 key2 j = key) (e₂ : two token1 token2 j = tk) (e₃ : two piece1 piece2 j = S)
    (e₄ : (vals φ κ j).nonce (0 : Fin 3) = some (nonceOf Y)) (l : key.length = 32 ∧ c.length = 64)
    (h₁ : gives 64 "rime/masked-65/coin" [tk, lb, le16 0] c = true) (h₂ : Fips204.Twin.now (coinsN key c) (accepts try0.ball S Y) = true) :
    answers (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ) j (0 : Fin 3) =
      some (bare try0.ball S Y + masksAt (share φ κ j) univ (hs (std φ κ) (.mask (label φ κ) (0 : Fin 3)))) := by
  have a : (hs (std φ κ) (.coin (vals φ κ j).token (label φ κ) (0 : Fin 3))).bytes = c :=
    at_step φ κ (x := .coin ..) (by simp only [inputMasked, heads, String.reduceAppend, token_is, e₂, label_is]; rfl) h₁
  have s : shareOf (share φ κ j).E (share φ κ j).i (everyone φ κ) = scaled (pieceOf S) := e₃ ▸ share_is j
  have yes : acceptsAt (std φ κ) (share φ κ j) (everyone φ κ) (vals φ κ j).token (label φ κ) (0 : Fin 3) (ballOf try0.ball) (nonceOf Y) = true := by
    rw [now_eq, ← accepts_spec (coinsN_spec l.1 l.2), ← a, ← e₁, ← root_is (φ := φ) (κ := κ) j] at h₂
    rw [acceptsAt, s, show (rowAt 3).Z = 14259200000 by decide +kernel, show (rowAt 3).L = 1 by decide]
    refine (congrArg (accept _ _ _ _ _ _) (funext fun m => ?_)).trans h₂
    exact congrArg (fun n => Block.cut (blockOf _ 5 n _) 0 8) (Nat.mod_eq_of_lt (m.isLt.trans (by decide)))
  rw [answers, answersAt, (picked 0).1, Option.bind_some, e₄, Option.getD_some]
  refine (if_pos yes).trans (congrArg some ?_)
  rw [responseAt]
  erw [s]
  rw [show (((rowAt 3).L : ℕ) : Fq) = 1 from Nat.cast_one, inv_one, one_smul]; rfl
theorem masks_cancel (l : Dig) : masksAt (share φ κ 0) univ l + masksAt (share φ κ 1) univ l = 0 := by
  have two (f : Fin (rowAt 3).n → Vec 5 Fq) : ∑ j, f j = f (0 : Fin 2) + f (1 : Fin 2) := Fin.sum_univ_two _
  have a : masksAt (share φ κ 0) univ l = maskOf (φ.stock.F.use pair (.mask 8193 l)) := by
    rw [masksAt, two, maskAt, maskAt, show (share φ κ 0).i = (0 : Fin 2) from rfl, if_neg (lt_irrefl _),
      if_pos (show (0 : Fin 2) < 1 by decide), if_neg (notMem_erase _ _),
      if_pos (show (1 : Fin 2) ∈ univ.erase 0 by decide), neg_zero, zero_add]
    erw [numbers]; rfl
  have b : masksAt (share φ κ 1) univ l = -maskOf (φ.stock.F.use pair (.mask 8193 l)) := by
    rw [masksAt, two, maskAt, maskAt, show (share φ κ 1).i = (1 : Fin 2) from rfl, if_neg (show ¬ (1 : Fin 2) < 0 by decide), if_neg (lt_irrefl _),
      if_pos (show (0 : Fin 2) ∈ univ.erase 1 by decide), if_neg (notMem_erase _ _), neg_zero, add_zero]
    erw [numbers]; rfl
  rw [a, b, add_neg_cancel]
/-- The first attempt gives the signature, if all signers answered it and Combine passes. -/
theorem first_of [Form] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {g : Group (G φ κ)} {d : Desk φ κ} {z k rest x j H M T w ct c y n s}
    (ks : List.finRange ρ.K = k :: rest) (all : d.Every z k) (p : d.pick O g k = some x) (hA : g.A = O.matrix g.rho) (hH : xof O = H)
    (hM : d.msg = M) (hc : d.ctx = []) (full : (Fips204.expandA ml65 H used g.rho.bytes).isSome) (hT : g.key = T)
    (hw : (cells g.A ρ.hidden (d.opened k)).w1 j = w) (hn : (cells g.A ρ.hidden (d.opened k)).shift = n) (hx : x.point = d.mu O g ++ w1Encode w)
    (h₁ : x.ctilde = ct) (h₂ : x.c = c) (hy : ∑ j ∈ d.S.1, (z j k).getD 0 = y) (e : combine g.A T w ct c (y + shiftOf n) = some s) :
    d.first O g z = some (sigBytes s) ∧ Fips204.verify ml65 H used g.pk.encode M (sigBytes s) [] = some (some true) := by
  subst hH hM hT hw hn h₁ h₂ hy
  have sg : d.signature O g k x (∑ j ∈ d.S.1, (z j k).getD 0) = some (sigBytes s) := by
    rw [(Combine.assembles φ κ O g d k x _ hA (by rw [hc]; decide) p).2 full, Combine.combined_eq O g d k hx, e]; rfl
  refine ⟨?_, hc ▸ of_decide_eq_true (Option.filter_eq_some_iff.1 sg).2⟩
  rw [Desk.first, ks, List.findSome?_cons, if_pos all, p, Option.bind_some, sg]
theorem answered : (desk φ κ).Every (answers (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ)) (0 : Fin 3) ∧
    ∑ j ∈ (desk φ κ).S.1, (answers (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ) j (0 : Fin 3)).getD 0 =
      bare try0.ball piece1 try0.nonce1 + bare try0.ball piece2 try0.nonce2 := by
  have a₁ := answer_at (φ := φ) (κ := κ) 0 (key := key1) (tk := token1) (S := piece1) (Y := try0.nonce1) rfl rfl rfl (nonce_is 0).1
    ⟨lengths.1, lengths.2.2.1⟩ coin1_is accepts1
  have a₂ := answer_at (φ := φ) (κ := κ) 1 (key := key2) (tk := token2) (S := piece2) (Y := try0.nonce2) rfl rfl rfl (nonce_is 0).2
    ⟨lengths.2.1, lengths.2.2.2⟩ coin2_is accepts2
  have m := masks_cancel (φ := φ) (κ := κ) (hs (std φ κ) (.mask (label φ κ) (0 : Fin 3)))
  generalize answers (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ) = z at a₁ a₂ ⊢
  generalize masksAt (share φ κ 0) univ _ = m₁ at a₁ m
  generalize masksAt (share φ κ 1) univ _ = m₂ at a₂ m
  generalize bare try0.ball piece1 try0.nonce1 = b₁ at a₁ ⊢
  generalize bare try0.ball piece2 try0.nonce2 = b₂ at a₂ ⊢
  refine ⟨fun j _ => both (P := fun j => (z j (0 : Fin 3)).isSome) (by rw [a₁]; rfl) (by rw [a₂]; rfl) j, (Fin.sum_univ_two _).trans ?_⟩
  rw [a₁, a₂, Option.getD_some, Option.getD_some, add_add_add_comm, m, add_zero]
theorem finishes : ∃ σ, (desk φ κ).first (std φ κ) (grp φ κ) (answers (std φ κ) (grp φ κ) (share φ κ) (everyone φ κ)) = some σ ∧
    real.h σ 32 = sigSum ∧ Fips204.verify ml65 real used (grp φ κ).pk.encode message σ [] = some (some true) := by
  obtain ⟨s, e, d⟩ := (matrix_facts (φ := φ) (κ := κ)).2
  obtain ⟨p, p₀, p₁⟩ := picked (φ := φ) (κ := κ) 0
  obtain ⟨B, eB, -, key, -⟩ := keyed (φ := φ) (κ := κ)
  have := first_of (ρ := rowAt 3) (k := (0 : Fin 3)) (rest := [1, 2]) (j := try0.pick) (H := real) (M := message) rfl answered.1 p rfl rfl rfl rfl
    (Option.isSome_iff_exists.2 ⟨B, eB⟩) key p₁ p₀ (by rw [mu_is]) rfl rfl answered.2 e
  exact ⟨_, this.1, d, this.2⟩

end RimeReal
