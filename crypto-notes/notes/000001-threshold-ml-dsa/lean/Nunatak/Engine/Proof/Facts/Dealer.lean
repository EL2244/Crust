import Nunatak.Engine.Proof.Facts.Causal
/-! # What a signer computes from the honest dealer's part -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

section Tables
variable {F : Field₂} {M : EtaMac}

theorem loc_eq_localWith (I : Inputs F M) (P : Part F M) (st : RunState F M) (sA sB : Sid → Seed F M)
    (hD : I.seedD = (if I.me = 0 then sA else sB)) :
    I.loc P st = localWith I.A I.rq I.sid sA sB (Inputs.dealtIn P) I.me := by
  funext side k c
  rcases Fin.exists_fin_two.1 ⟨I.me, rfl⟩ with h | h
  · rw [h] at hD; simp only [if_true] at hD
    cases side <;> simp [Inputs.loc, localWith, Inputs.indices, dealerCoord, hD, h]
  · rw [h] at hD; simp only [show ¬ ((1 : Signer) = 0) by decide, if_false] at hD
    cases side <;> simp [Inputs.loc, localWith, Inputs.indices, dealerCoord, hD, h]

theorem localAtDealer_eq (A : Mat) (rq : Request) (s : Sid) (sA sB : Sid → Seed F M) (j : Signer) (side : Side)
    (k : Fin cap) (c : Fin side.coords) (hk : k.val < rq.plan.items side) :
    localAtDealer A rq s sA sB j side k c = localWith A rq s sA sB (dealtHalves A rq s sA sB) j side k c := by
  simp [localAtDealer, localWith, dealtHalves, hk]

theorem loc_eq_dealer (I : Inputs F M) (P : Part F M) (st : RunState F M) (sA sB : Sid → Seed F M)
    (hD : I.seedD = (if I.me = 0 then sA else sB))
    (hdealt : I.me = 1 → ∀ (side : Side) (k : Fin cap), k.val < I.rq.plan.items side →
      Inputs.dealtIn P side k = dealtHalves I.A I.rq I.sid sA sB side k)
    (side : Side) (k : Fin cap) (hk : k.val < I.rq.plan.items side) :
    I.loc P st side k = localAtDealer I.A I.rq I.sid sA sB I.me side k := by
  funext c
  rw [loc_eq_localWith I P st sA sB hD, localAtDealer_eq _ _ _ _ _ _ _ _ _ hk]
  rcases Fin.exists_fin_two.1 ⟨I.me, rfl⟩ with h | h
  · rw [h]; simp [localWith, localOf]
  · rw [h]; simp only [localWith]; rw [hdealt h side k hk]

theorem sameTables : SameTables := by
  refine ⟨fun F M I P st sA sB hD => loc_eq_localWith I P st sA sB hD,
    fun F M A rq s sA sB j side k c hk => localAtDealer_eq A rq s sA sB j side k c hk,
    fun F M I P st sA sB hD hdealt => ⟨?_, ?_⟩⟩
  · unfold Inputs.dealerTables
    apply lanes.2.2.2
    intro side k hk
    funext c
    rw [loc_eq_dealer I P st sA sB hD hdealt side k hk]
    rcases Fin.exists_fin_two.1 ⟨I.me, rfl⟩ with h | h <;> simp [h]
  · unfold Inputs.firstTables
    apply lanes.2.2.2
    intro side k hk
    funext c
    rw [loc_eq_dealer I P st sA sB hD hdealt side k hk]
end Tables

/-! ## Tags -/

theorem bits_sum (n : ℕ) : ∀ m, ∑ i ∈ range m, (n / 2 ^ i % 2) * 2 ^ i = n % 2 ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Finset.sum_range_succ, bits_sum n m, Nat.mod_pow_succ]
    ring

theorem decode_encodeQ (x : Fq) : decodeQ (encodeQ x) = some x := by
  have hv : ∑ i : Fin 24, (encodeQ x i).val * 2 ^ i.val = x.val := by
    have e : ∀ i : Fin 24, (encodeQ x i).val = x.val / 2 ^ i.val % 2 := by
      intro i; unfold encodeQ; rw [ZMod.val_natCast, Nat.mod_mod]
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun i => x.val / 2 ^ i % 2 * 2 ^ i), bits_sum]
    exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt x) (by norm_num))
  unfold decodeQ
  simp only [hv]
  rw [if_pos (ZMod.val_lt x), ZMod.natCast_zmod_val]

theorem decode_zeroQ : decodeQ (0 : Word) = some 0 := by
  have hv : ∑ i : Fin 24, ((0 : Word) i).val * 2 ^ i.val = 0 := by simp
  unfold decodeQ
  simp only [hv]
  rw [if_pos (by norm_num)]
  rfl

theorem decodeTag_of (w : TagWords) (t : Tag) (h : ∀ j, decodeQ (w j) = some (t j)) : decodeTag w = some t := by
  have hs : ∀ j, (decodeQ (w j)).isSome := fun j => by rw [h j]; rfl
  unfold decodeTag
  rw [dif_pos hs]
  exact congrArg some (funext fun j => Option.get_of_mem _ (h j))

theorem decode_encodeTag (t : Tag) : decodeTag (encodeTag t) = some t :=
  decodeTag_of _ _ fun j => decode_encodeQ (t j)

theorem decode_zeroTag : decodeTag (0 : TagWords) = some 0 :=
  decodeTag_of _ _ fun _ => decode_zeroQ

theorem xi'_g (A : Mat) (g g' : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (P : AttemptPiece) (hK : K ≠ 2) :
    xi' A g K x P = xi' A g' K x P := by
  unfold xi'; rw [wOf_g A K g g' x _ hK]

theorem signingTags_attempt {F : Field₂} {M : EtaMac} (A : Mat) (rq : Request) (s : Sid) (own other : Sid → Seed F M)
    (i : Signer) (key : ModPair) (a : Fin cap) (g : Vec 5 (ZMod 8)) :
    (signingTags A rq s own other (pieceOf i) key).2 a =
      attemptTags (other s).batchKey.1 ((other s).attemptKey a)
        (xi (noncePiece own s rq.plan (rq.plan.placeOf a)),
          xi' A g (pieceOf i) (noncePiece own s rq.plan (rq.plan.placeOf a)) ((own s).attempt a)) ((own s).eta a) := by
  simp only [signingTags]
  rw [xi'_g A 0 g (pieceOf i) _ _ (by rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h | h <;> subst h <;> decide)]
end Nunatak.Engine.Facts
