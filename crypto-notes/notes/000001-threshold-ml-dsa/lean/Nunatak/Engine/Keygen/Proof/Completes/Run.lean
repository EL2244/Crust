import Nunatak.Engine.Keygen.Proof.Completes.Proofs
/-! # The values and messages of an honest run

On fixed answers of the oracles, fresh strings and coins, a run among three honest parties has one set of values and one
list of messages. This file writes them out, by round, sender and receiver. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

/-- All that fixes an honest run: the functions in place of the PRF and of ExpandA, the answers of the oracles, the coins of
ML-KEM, the fresh strings and the roles. -/
structure Setup (G : FieldQ) (κ : Kem) (Yb : Type) where
  F : Str32 → Name → Yb × KRec G
  expandA : Rho → Mat
  g : (x : Call G κ) → x.Reply
  coins : Party → Party → κ.Coins
  fresh : Party → Str32
  roles : Roles

namespace Setup
variable {G : FieldQ} {κ : Kem} {Yb : Type} (w : Setup G κ Yb)

/-- The answers to the calls of party `i`. -/
def ans (i : Party) : (x : PCall G κ) → x.Reply
  | .oracle x => w.g x
  | .derive _ ss s => (w.F ss (.inr s)).2.pair
  | .seed _ k s => (w.F k (.inr s)).2
  | .keypair j => (κ.keygen (w.coins i j)).1
  | .encaps j ek => κ.encaps ek (w.coins i j)
  | .decaps j ct => κ.decaps (κ.keygen (w.coins i j)).2 ct

/-! ## Rounds 0 and 1, and the pair keys -/

/-- The encapsulation key of party `i` for party `j`. -/
def ek (i j : Party) : κ.EK := (κ.keygen (w.coins i j)).1
/-- The encapsulation of party `j` to party `i`. -/
def enc (i j : Party) : κ.CT × Str32 := κ.encaps (w.ek i j) (w.coins j i)
/-- On each link, decapsulation gives the encapsulated secret. -/
def Good : Prop := ∀ i j, i < j → κ.decaps (κ.keygen (w.coins i j)).2 (w.enc i j).1 = (w.enc i j).2
/-- The broadcast of round 0. -/
def hello (i : Party) : Hello κ := (w.fresh i, ((List.finRange 3).filter (i < ·)).map (w.ek i))
/-- The broadcast of round 1. -/
def cts (i : Party) : Cts κ := ((List.finRange 3).filter (· < i)).map fun j => (w.enc j i).1
/-- The name of the run. -/
def sid : Str64 := w.g (.sha w.roles w.hello w.cts)
/-- The encapsulated secret of the link between two parties. -/
def secret (i j : Party) : Str32 := if i < j then (w.enc i j).2 else (w.enc j i).2
/-- The pair key that party `p` lacks. -/
def key (p : Party) : Str32 := (w.F (w.secret (p + 1) (p + 2)) (.inr w.sid)).2.pair
/-- Its record at the name of the run. -/
def recAt (p : Party) : KRec G := (w.F (w.key p) (.inr w.sid)).2
/-- The record of the pair key of piece `K`. -/
def vals (K : Piece) : KRec G := w.recAt (w.roles (lacking K))

/-! ## The dealing and the proofs -/

/-- `o⁽²⁾`. -/
def o₂ : Dealt := dealtTwo (w.vals 0).digit (w.vals 1).digit (w.vals 0).dealt
/-- `d₁`. -/
def d₁ : ModPair := dOf (w.vals 0).dealt (w.vals 2).digit (w.vals 0).piece
/-- `d₂`. -/
def d₂ : ModPair := dOf w.o₂ (w.vals 2).digit (w.vals 1).piece
/-- The piece of the two signers. -/
def sC : ModPair := pieceC w.d₁ w.d₂ (w.vals 2).digit
/-- The digest of the dealing of each signer, and zero for the dealer. -/
def δ : Role → Str64
  | 0 => 0
  | 1 => w.g (.digest (w.vals 0).held (.held (w.vals 0).dealt))
  | 2 => w.g (.digest (w.vals 1).held (.held w.o₂))
/-- The first verifier's factors in each proof. -/
def tabU : Fin 3 → ℕ → Fq
  | 0 => u₀ (w.vals 0).digit
  | 1 => uOf (w.vals 0).dealt
  | 2 => uOf w.o₂
/-- The first verifier's constants in each proof. -/
def tabL₁ : Fin 3 → ℕ → Fq
  | 0 => negDealt (w.vals 0).dealt
  | 1 => negPiece (w.vals 0).piece
  | 2 => negPiece (w.vals 1).piece
/-- The second verifier's factors in each proof. -/
def tabV : Fin 3 → ℕ → Fq
  | 0 => v₀ (w.vals 1).digit
  | 1 => vOf (w.vals 2).digit
  | 2 => vOf (w.vals 2).digit
/-- The second verifier's constants in each proof. -/
def tabL₂ : Fin 3 → ℕ → Fq
  | 0 => negDealt w.o₂
  | 1 => negPiece w.d₁
  | 2 => negPiece w.d₂
/-- The statement of each proof. -/
def stmt : Fin 3 → Dealt ⊕ ModPair
  | 0 => .inl w.o₂
  | 1 => .inr w.d₁
  | 2 => .inr w.d₂
/-- The salt of each proof. -/
def salt (p : Fin 3) : Str32 :=
  if p = 0 then (w.vals (PState.secondPair p)).salt p else w.g (.salt ((w.vals (PState.secondPair p)).salt p) (w.δ p))
/-- The stream that the prover shares with the first verifier. -/
def stream (p : Fin 3) : Tape G := (w.vals (PState.firstPair p)).proof p
/-- The first draw of the stream that the prover shares with the second verifier. -/
def pv (p : Fin 3) : G.E := (w.vals (PState.secondPair p)).proof p 0
/-- The levels and digests of each proof. -/
def pf (p : Fin 3) : Levels G × (Fin 6 → Str64) :=
  proved w.g w.sid p (w.tabU p) (w.tabL₁ p) (w.tabV p) (w.tabL₂ p) (w.salt p) (w.stream p) (w.pv p) (w.stmt p)
/-- The first verifier's final of each proof. -/
def fin₁ (p : Fin 3) : Final G := firstFinal w.g w.sid p (w.tabU p) (w.tabL₁ p) (w.stream p) (w.pf p).2
/-- The second verifier's final of each proof. -/
def fin₂ (p : Fin 3) : Final G := secondFinal w.g w.sid p (w.tabV p) (w.tabL₂ p) (w.pv p) (w.pf p).1 (w.pf p).2

theorem holds (p : Fin 3) : Check.Holds (shape p) (w.tabU p) (w.tabV p) (w.tabL₁ p) (w.tabL₂ p) := by
  fin_cases p
  exacts [holds_dealer _ _ _, holds_signer _ _ _, holds_signer _ _ _]

theorem passes (p : Fin 3) : Passes (w.fin₁ p) (w.fin₂ p) := proved_passes _ _ _ _ _ _ _ _ _ _ _ (w.holds p)

theorem digests_pf (p : Fin 3) : digests w.g w.sid p (w.salt p) (w.stmt p) (w.pf p).1 = (w.pf p).2 :=
  digests_proved ..

theorem pf_fit (p : Fin 3) : LevelsFit p (w.pf p).1 := proved_fit _ _ _ _ _ _ _ _ _ _ _

/-! ## The pieces and the openings -/

/-- The piece that party `p` lacks. -/
def pieceAt (p : Party) : ModPair :=
  if (w.roles.symm p).rev = 2 then w.sC else (w.vals (w.roles.symm p).rev).piece
/-- `ρ`. -/
def ρ : Rho := xor (xor (w.recAt 0).rho (w.recAt 1).rho) (w.recAt 2).rho
/-- `t`. -/
def t : Vec 6 Fq := ∑ p, tOf (w.expandA w.ρ) (w.pieceAt p)
/-- The opening of piece `j` of `ρ` from party `i`. -/
def rhoOpen (i j : Party) : Rho :=
  if i = j + 1 then (w.recAt j).rho else w.g (.macRho ((w.recAt (j + 1)).opening (PState.openIdx j 0)) (w.recAt j).rho)
/-- The opening of piece `j` of `t` from party `i`. -/
def tOpen (i j : Party) : Vec 6 Fq ⊕ Str32 :=
  if i = j + 1 then .inl (tOf (w.expandA w.ρ) (w.pieceAt j))
  else .inr (w.g (.macT ((w.recAt (j + 1)).opening (PState.openIdx j 1)) (tOf (w.expandA w.ρ) (w.pieceAt j))))
/-- The echo from party `i` to party `j`. -/
def echo (i j : Party) : Str64 := w.g (.digest ((w.recAt (third i j)).echo i) (.echo w.sid w.ρ w.t (w.pieceAt (third i j))))
/-- The piece hash of piece `j`. -/
def pieceHash (j : Party) : Str64 := w.g (.digest (w.recAt j).hashSalt (.pieceHash (w.pieceAt j)))

/-! ## The messages -/

/-- The body that the party in role `a` sends to the party in role `b` in round `r`, if it sends one. -/
def body (r : ℕ) (a b : Role) : Option (Body G) :=
  if a = b then none
  else if r = 2 then
    (if a = 0 then some (if b = 1 then .digests (w.pf 0).2 else .dealt w.o₂ (w.pf 0).1)
    else if a = 1 then some (if b = 0 then .digests (w.pf 1).2 else .signer (w.δ 1) w.d₁ (w.pf 1).1) else none)
  else if r = 3 then
    (if a = 2 then some (if b = 0 then .digestsFinal (w.pf 2).2 (w.fin₂ 1) else .signerFinal (w.δ 2) w.d₂ (w.pf 2).1 (w.fin₂ 0))
    else if b = 2 then some (.final (if a = 0 then w.fin₁ 1 else w.fin₁ 0)) else none)
  else if r = 4 then (if a = 2 ∨ b = 2 then none else some (.final (if a = 0 then w.fin₁ 2 else w.fin₂ 2)))
  else if r = 5 then (if a = 0 then none else some (.rho (w.rhoOpen (w.roles a) (w.roles b))))
  else if r = 6 then
    (if a = 0 then some (.rhoT (w.rhoOpen (w.roles a) (w.roles b)) (w.tOpen (w.roles a) (w.roles b))) else none)
  else if r = 7 then (if a = 0 then none else some (.t (w.tOpen (w.roles a) (w.roles b))))
  else if r = 8 then some (.echo (w.echo (w.roles a) (w.roles b)) (w.pieceHash (w.roles b)))
  else none
/-- The heads of that message. -/
def heads (r : ℕ) (a b : Role) : Heads := (if a = 0 then none else some (w.δ a), (finalOf r a b).map fun p => (w.pf p).2)
/-- The message. -/
def msg (r : ℕ) (a b : Role) : Option (Msg G κ) := (w.body r a b).map (.body (w.heads r a b))
/-- The messages of round `r` from the party in role `a`. -/
def out (r : ℕ) (a : Role) : Outbox G κ := fun j => w.msg r a (w.roles.symm j)
/-- The messages of round `r` to the party in role `b`. -/
def inbox (r : ℕ) (b : Role) : Outbox G κ := fun j => w.msg r (w.roles.symm j) b

variable {w} {r : ℕ} {a b : Role} {x : Body G}

theorem body_ne (h : w.body r a b = some x) : a ≠ b := by
  rintro rfl; simp [body] at h

theorem body_round (h : w.body r a b = some x) : 2 ≤ r ∧ (a = 2 → 3 ≤ r) := by
  refine ⟨?_, ?_⟩
  · by_contra hr
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals simp [body] at h
  · rintro rfl
    by_contra hr
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    all_goals simp [body] at h

theorem body_fit (h : w.body r a b = some x) (lv : Fin 3 × Levels G) (e : x.levels = some lv) : LevelsFit lv.1 lv.2 := by
  unfold body at h
  split_ifs at h <;> cases h <;> cases e <;> exact w.pf_fit _

theorem finalOf_spec {p : Fin 3} (h : finalOf r a b = some p) : p ≠ a ∧ p ≠ b ∧ (if p = 2 then 3 else 2) < r := by
  unfold finalOf at h
  split_ifs at h with h1 h2 h3 <;> cases h
  · exact ⟨h1.2.1.symm, h1.2.2.symm, by simp [h1.1]⟩
  · refine ⟨?_, ?_, by simp [h2.1]⟩ <;> rintro rfl <;> simp_all
  · exact ⟨h3.2.1.symm, h3.2.2.symm, by simp [h3.1]⟩

/-! ## The key -/

theorem sum_pieceAt : ∑ p, w.pieceAt p = (w.vals 0).piece + (w.vals 1).piece + w.sC := by
  rw [← w.roles.sum_comp, Fin.sum_univ_three]
  simp only [pieceAt, Equiv.symm_apply_apply]
  rw [if_pos (by decide), if_neg (by decide), if_neg (by decide)]
  show w.sC + (w.vals 1).piece + (w.vals 0).piece = _
  abel

/-- States that keep the shares of the run agree on a key. -/
theorem agree {sts : Party → PState G κ}
    (h : ∀ i, (sts i).kept = some ⟨fun p => if p = i then 0 else w.pieceAt p, ((w.ρ, w.expandA w.ρ), w.t)⟩) :
    Agree w.expandA sts := by
  have hs := sum_small (w.vals 0).digit (w.vals 1).digit (w.vals 2).digit (w.vals 0).dealt (w.vals 0).piece (w.vals 1).piece
  refine ⟨_, w.pieceAt, h, rfl, ?_, ?_, ?_⟩
  · rw [sum_pieceAt]; exact hs.1
  · rw [sum_pieceAt]; exact hs.2
  · simp only [t, Fin.sum_univ_three, tOf_add]

end Setup
end Nunatak.Engine.Keygen.Honest
