import Rime.Counted.Proof.Library.Witness.KeysSize
import Rime.Counted.Proof.Samplers.Sets
import Rime.Proof.Costs.Size
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem rows_of (h : x.ρ ∈ Rime.rows) : 2 ≤ x.ρ.t ∧ x.ρ.t ≤ x.ρ.n ∧ x.ρ.n ≤ 5 ∧ x.ρ.n.choose (x.ρ.t - 1) ≤ 10 :=
  (by decide : ∀ ρ ∈ Rime.rows, 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 5 ∧ ρ.n.choose (ρ.t - 1) ≤ 10) _ h
theorem parts_le (h : x.ρ ∈ Rime.rows) : (pieceSets x.G).length ≤ 10 := (Costs.parts_length x.G).trans (rows_of h).2.2.2
theorem width_15 (h : x.ρ ∈ Rime.rows) : x.G.width ≤ 15 := by
  have := parts_le h; have := (rows_of h).2.2.1; change x.ρ.n + (pieceSets x.G).length ≤ _; omega
theorem led_le (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (dealtBy i).length ≤ 10 := (List.length_filter_le ..).trans (parts_le h)

class Lin (φ : Fees) (e : ℕ) (a b : outParam ℕ) : Prop where out : e ≤ a * φ.β + b
instance linβ : Lin φ φ.β 1 0 := ⟨by omega⟩
instance (priority := 1100) linNum [Numeral n] : Lin φ n 0 n := ⟨by omega⟩
instance linAdd [h : Lin φ e a b] [h' : Lin φ e' a' b'] : Lin φ (e + e') (a + a') (b + b') :=
  ⟨by have := h.out; have := h'.out; rw [Nat.add_mul]; omega⟩
instance linMul [Numeral k] [h : Lin φ e a b] : Lin φ (k * e) (k * a) (k * b) :=
  ⟨by rw [Nat.mul_assoc, ← Nat.mul_add]; exact Nat.mul_le_mul_left k h.out⟩
instance (priority := 900) linTimes [h : Lin φ e a b] [u : Le a 0] [h' : Lin φ e' a' b'] : Lin φ (e * e') (b * a') (b * b') := ⟨by
  have := h.out; rw [Nat.le_zero.1 u.out] at this
  rw [Nat.mul_assoc, ← Nat.mul_add]; exact Nat.mul_le_mul (by omega) h'.out⟩
class Snug (E : Library) (α : Type) [Data α] (b : outParam ℕ) : Prop where out : ∀ y : α, (code y).size ≤ b
instance snugBytes : Snug E (Fin n → Fin 256) (8 * n + 2) := ⟨Small.out⟩
instance snugParty [h : Lends E x φ] : Snug E (Fin x.ρ.n) 4 :=
  ⟨fun i => Nat.succ_le_succ (Nat.size_le.2 (i.2.trans_le ((rows_of h.row).2.2.1.trans (by decide))))⟩
instance snugSet [h : Lends E x φ] : Snug E {S : Finset (Fin x.ρ.n) // #S = m} 6 :=
  ⟨fun S => Nat.succ_le_succ (Nat.size_le.2 ((setNo_lt S.1).trans_le (Nat.pow_le_pow_right two_pos (rows_of h.row).2.2.1)))⟩
instance snugTry : Snug E (Fin 64) 7 := ⟨fun i => Nat.succ_le_succ (Nat.size_le.2 i.2)⟩
instance (priority := 900) snugParties [Data α] [h : Lends E x φ] [u : Snug E α b] : Snug E (Fin x.ρ.n → α) (5 * (b + 1) + 1) :=
  ⟨fun f => (fun_size f fun _ => u.out _).trans (by have := (rows_of h.row).2.2.1; gcongr)⟩
instance snugOption [Data α] [u : Snug E α b] : Snug E (Option α) (b + 3) :=
  ⟨fun | none => by change 1 ≤ _; omega | some y => by have := u.out y; change 2 + (code y).size + 1 ≤ _; omega⟩
instance snugPair [Data α] [Data β] [u : Snug E α a] [u' : Snug E β b] : Snug E (α × β) (a + b + 1) :=
  ⟨fun y => by have := u.out y.1; have := u'.out y.2; change (code y.1).size + (code y.2).size + 1 ≤ _; omega⟩
instance snugSecond : Snug E (SecondEntry x.G) 12805 := ⟨fun y => Snug.out (E := E) (α := B 1568 × Key) (y.ek, y.coin)⟩
instance snugImage : Snug E (Vec 6 Fq) 38401 := ⟨vec_size⟩
instance snugWide : Snug E Wide 38401 := ⟨fun f => fun_size (b := 24) f fun i => Nat.succ_le_succ (Nat.size_le.2 (f i).2)⟩
instance snugMat : Snug E Mat 192073 := ⟨mat_size⟩
class Field [Data α] (E : Library) (v : Val) (y : α) (b : outParam ℕ) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : Ev E v y (sized b) c n
instance (priority := 500) fieldAny [Data α] {y : α} [h : Ev E v y (sized b) c n] : Field E v y b c n := ⟨h⟩
instance (priority := 900) fieldSnug [Data α] {y : α} [u : Snug E α b] [h : Ev E v y (sized a) c n] : Field E v y b c n :=
  ⟨h.as fun _ g => ⟨g.1, g.1 ▸ u.out y⟩⟩
instance (priority := 900) fieldNum [h : Up E v k N c n] [u : Le N 7] : Field E v k 4 c n :=
  ⟨h.ev.as fun _ g => sized_num.2 ⟨g.1, Nat.succ_le_succ (Nat.size_le.2 (by have := u.out; have := g.2; omega))⟩⟩
instance fieldPair [Data α] [Data β] {y : α} {z : β} [h : Field E v y a c m] [h' : Field E v z b c' m'] :
    Field E v (y, z) (a + b + 1) (.pair c c') (m + m' + 1) := ⟨codePair (h := h.out) (h' := h'.out)⟩
instance evNum [h : Lends E x φ] {i : Party x.G} [u : Ev E v i (sized a) c m] :
    Ev E v (number i) (upto 5) (ap .add c (.num 1)) (m + 10) := by
  have : i.val < 5 := i.2.trans_le (rows_of h.row).2.2.1
  have g : Ev E v i.val (upto 4) c m := u.as fun _ g => ⟨g.1, by omega⟩
  exact (Ev.want (e := i.val + 1) (r := upto (4 + 1))).le (by have : wd 4 = 4 ∧ wd 1 = 2 := by simp only [wd_eq]; decide
                                                              omega)
theorem tagged [Data α] [Data β] {y : α} {z : β} (t : ℕ) (h : Field E v y s c n) (e : code z = code (t, y)) (ht : t < 32 := by decide) :
    Ev E v z (sized (s + 7)) (.pair (.num t) c) (n + 7) := by
  have := Nat.size_le.2 (show t < 2 ^ 5 from ht)
  refine (h.out.tag t fun u g => ⟨by rw [e, g.1]; rfl, ?_⟩).le (by omega)
  have := g.2; simp only [Val.size]; omega
theorem bare [Data β] {z : β} (t : ℕ) (e : code z = code (t, ())) (ht : t < 4 := by decide) :
    Ev E v z (sized 5) (.pair (.num t) (.num 0)) 5 := by
  have := Nat.size_le.2 (show t < 2 ^ 2 from ht)
  exact ⟨pair (num t) (num 0), t.size + 1 + 1 + 1, rfl, ⟨e.symm, by simp only [Val.size, Nat.size_zero]; omega⟩, by omega⟩

variable {K K' : Key} {V d d' : Dig} {i j : Party x.G} {C : PieceSet x.G} {y : Bytes} {l : List Key} {ct ek : B 1568}
instance evNonce : Ev E v (DrawName.nonce : DrawName x.G) (sized 5) (.pair (.num 0) (.num 0)) 5 := bare 0 rfl
instance evRole : Ev E v (DrawName.role : DrawName x.G) (sized 5) (.pair (.num 1) (.num 0)) 5 := bare 1 rfl
instance evKem : Ev E v (DrawName.kem : DrawName x.G) (sized 5) (.pair (.num 2) (.num 0)) 5 := bare 2 rfl
instance evSig : Ev E v (DrawName.sig : DrawName x.G) (sized 5) (.pair (.num 3) (.num 0)) 5 := bare 3 rfl
instance evM [h : Field E v (k, ek) s c n] :
    Ev E v (DrawName.m k ek : DrawName x.G) (sized (s + 7)) (.pair (.num 4) c) (n + 7) := tagged 4 h rfl
instance evCoin : Ev E v (Deal.coin : Deal x.G) (sized 5) (.pair (.num 0) (.num 0)) 5 := bare 0 rfl
instance evRoot : Ev E v (Deal.root : Deal x.G) (sized 5) (.pair (.num 1) (.num 0)) 5 := bare 1 rfl
instance evSeed [h : Field E v C s c n] :
    Ev E v (Deal.seed C : Deal x.G) (sized (s + 7)) (.pair (.num 2) c) (n + 7) := tagged 2 h rfl
instance evSi [h : Field E v V s c n] :
    Ev E v (Deal.opening V : Deal x.G) (sized (s + 7)) (.pair (.num 3) c) (n + 7) := tagged 3 h rfl
instance evOne {z : FirstEntry} [h : Field E v z s c n] :
    Ev E v (Entry.one z : Entry x.G) (sized (s + 7)) (.pair (.num 1) c) (n + 7) := tagged 1 h rfl
instance evTwo {z : SecondEntry x.G} [h : Field E v z s c n] :
    Ev E v (Entry.two z : Entry x.G) (sized (s + 7)) (.pair (.num 2) c) (n + 7) := tagged 2 h rfl
instance evThree {z : ThirdEntry x.G} [h : Field E v z s c n] :
    Ev E v (Entry.three z : Entry x.G) (sized (s + 7)) (.pair (.num 3) c) (n + 7) := tagged 3 h rfl
instance evFour {z : Option Seed} [h : Field E v z s c n] :
    Ev E v (Entry.four z : Entry x.G) (sized (s + 7)) (.pair (.num 4) c) (n + 7) := tagged 4 h rfl
instance ptHost [h : Field E v K s c n] :
    Ev E v (Point.identity K : Point x.G) (sized (s + 7)) (.pair (.num 0) c) (n + 7) := tagged 0 h rfl
instance ptRun [h : Field E v (K, V, K') s c n] :
    Ev E v (Point.run K V K' : Point x.G) (sized (s + 7)) (.pair (.num 3) c) (n + 7) := tagged 3 h rfl
instance ptDraw {z : DrawName x.G} [h : Field E v (d, V, z) s c n] :
    Ev E v (Point.draw d V z : Point x.G) (sized (s + 7)) (.pair (.num 4) c) (n + 7) := tagged 4 h rfl
instance ptEntry {z : Entry x.G} [h : Field E v z s c n] :
    Ev E v (Point.entry z : Point x.G) (sized (s + 7)) (.pair (.num 5) c) (n + 7) := tagged 5 h rfl
instance ptRound [h : Field E v (V, k, m, d) s c n] :
    Ev E v (Point.round V k m d : Point x.G) (sized (s + 7)) (.pair (.num 6) c) (n + 7) := tagged 6 h rfl
instance ptView {es : List Dig} [h : Field E v (V, k, es, y) s c n] :
    Ev E v (Point.view V k es y : Point x.G) (sized (s + 7)) (.pair (.num 7) c) (n + 7) := tagged 7 h rfl
instance ptPair [h : Field E v (K, V, k, m, ct) s c n] :
    Ev E v (Point.pair K V k m ct : Point x.G) (sized (s + 7)) (.pair (.num 8) c) (n + 7) := tagged 8 h rfl
instance ptPad [h : Field E v d s c n] :
    Ev E v (Point.pad d : Point x.G) (sized (s + 7)) (.pair (.num 9) c) (n + 7) := tagged 9 h rfl
instance ptTag [h : Field E v (d, l) s c n] :
    Ev E v (Point.tag d l : Point x.G) (sized (s + 7)) (.pair (.num 10) c) (n + 7) := tagged 10 h rfl
instance ptGive [h : Field E v d s c n] :
    Ev E v (Point.give d : Point x.G) (sized (s + 7)) (.pair (.num 11) c) (n + 7) := tagged 11 h rfl
instance ptGroup [h : Field E v (d, V, d') s c n] :
    Ev E v (Point.group d V d' : Point x.G) (sized (s + 7)) (.pair (.num 12) c) (n + 7) := tagged 12 h rfl
instance ptPub {P : Public x.G} [h : Field E v P s c n] :
    Ev E v (Point.publicValues P : Point x.G) (sized (s + 7)) (.pair (.num 13) c) (n + 7) := tagged 13 h rfl
instance ptMac [h : Field E v (K, d, k, y) s c n] :
    Ev E v (Point.mac K d k y : Point x.G) (sized (s + 7)) (.pair (.num 14) c) (n + 7) := tagged 14 h rfl
instance ptBox [h : Field E v (K, d) s c n] :
    Ev E v (Point.box K d : Point x.G) (sized (s + 7)) (.pair (.num 15) c) (n + 7) := tagged 15 h rfl
instance ptCertified {z : Box} [h : Field E v (d, k, z) s c n] :
    Ev E v (Point.certify d k z : Point x.G) (sized (s + 7)) (.pair (.num 16) c) (n + 7) := tagged 16 h rfl
instance ptId [h : Field E v d s c n] :
    Ev E v (Point.id d : Point x.G) (sized (s + 7)) (.pair (.num 17) c) (n + 7) := tagged 17 h rfl
instance ptPiece {r : Fin 64} [h : Field E v (d, C, r) s c n] :
    Ev E v (Point.piece d C r : Point x.G) (sized (s + 7)) (.pair (.num 18) c) (n + 7) := tagged 18 h rfl
instance ptPieceKey [h : Field E v (K, d, C) s c n] :
    Ev E v (Point.pieceKey K d C : Point x.G) (sized (s + 7)) (.pair (.num 19) c) (n + 7) := tagged 19 h rfl
instance ptDeal {z : Deal x.G} [h : Field E v (d, z) s c n] :
    Ev E v (Point.dealDraw d z : Point x.G) (sized (s + 7)) (.pair (.num 20) c) (n + 7) := tagged 20 h rfl
instance ptRootKey [h : Field E v K s c n] :
    Ev E v (Point.rootKey K : Point x.G) (sized (s + 7)) (.pair (.num 21) c) (n + 7) := tagged 21 h rfl
instance ptCoin [h : Field E v (d, i, K) s c n] :
    Ev E v (Point.coin d i K : Point x.G) (sized (s + 7)) (.pair (.num 22) c) (n + 7) := tagged 22 h rfl
instance ptDealt [h : Field E v (d, i, j, l) s c n] :
    Ev E v (Point.dealDigest d i j l : Point x.G) (sized (s + 7)) (.pair (.num 23) c) (n + 7) := tagged 23 h rfl
instance ptRho {f : Party x.G → Key} [h : Field E v (V, f) s c n] :
    Ev E v (Point.rho V f : Point x.G) (sized (s + 7)) (.pair (.num 24) c) (n + 7) := tagged 24 h rfl
instance ptPairKey [h : Field E v d s c n] :
    Ev E v (Point.pairKey d : Point x.G) (sized (s + 7)) (.pair (.num 25) c) (n + 7) := tagged 25 h rfl
instance ptImage {z : Seed} [h : Field E v (V, i, z) s c n] :
    Ev E v (Point.image V i z : Point x.G) (sized (s + 7)) (.pair (.num 26) c) (n + 7) := tagged 26 h rfl
end Rime.Counted.Protocol
