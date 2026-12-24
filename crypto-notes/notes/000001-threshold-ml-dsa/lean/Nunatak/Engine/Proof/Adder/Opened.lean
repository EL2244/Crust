import Nunatak.Engine.Proof.Laws.Statement
import Nunatak.Engine.Proof.Facts.Claims
/-! # The opened values are true

On every hidden values that give a view in which the honest signer has sent all its halves, the corrupt signer's tables are
those at `ω₀`, since they read only the view and the seeds that it holds. So its relations hold there too. The honest
dealer's relations hold, and so do the honest signer's, whose halves are honest. With all three, the openings give the true
roundings and the true masked high bits (`Facts.Rounds`). -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit)

set_option maxRecDepth 100000

namespace Setting
variable {F : Field₂} {M : EtaMac} (S : Setting F M)

theorem i_cases : S.i = 0 ∨ S.i = 1 := Fin.exists_fin_two.mp ⟨S.i, rfl⟩

theorem inputs_seedD' (ω : Hidden M) : (S.inputs ω).seedD = S.hiddenSeed ω := rfl
theorem inputs_me (ω : Hidden M) : (S.inputs ω).me = S.honest := rfl

theorem hidden_eq (ω : Hidden M) : S.hiddenSeed ω = if S.honest = 0 then S.seeds ω 0 else S.seeds ω 1 := by
  rcases S.i_cases with h | h
  · have e1 : S.honest = 1 := by simp [honest, h]
    rw [if_neg (by rw [e1]; decide)]
    unfold seeds; rw [if_neg (by rw [h]; decide), if_neg (by decide)]
  · have e1 : S.honest = 0 := by simp [honest, h]
    rw [if_pos e1]
    unfold seeds; rw [if_neg (by rw [h]; decide), if_neg (by decide)]

theorem inputs_seedD (ω : Hidden M) :
    (S.inputs ω).seedD = if (S.inputs ω).me = 0 then S.seeds ω 0 else S.seeds ω 1 := by
  rw [inputs_seedD', inputs_me, hidden_eq]

theorem seeds_two (ω : Hidden M) : S.seeds ω 2 = S.seedC := by
  unfold seeds
  rcases S.i_cases with h | h <;> rw [h, if_neg (by decide), if_pos rfl]

theorem seeds_triple (ω : Hidden M) : (![S.seeds ω 0, S.seeds ω 1, S.seedC] : Piece → Sid → Seed F M) = S.seeds ω := by
  funext K; fin_cases K
  · rfl
  · rfl
  · exact (S.seeds_two ω).symm

theorem seeds_other (ω ω' : Hidden M) (K : Piece) {s' : Sid} (hs : s' ≠ S.sid) : S.seeds ω K s' = S.seeds ω' K s' := by
  unfold seeds hiddenSeed
  split_ifs <;> simp [hs]

theorem noncePiece_old (hS : S.Ok) (ω ω' : Hidden M) (K : Piece) {j : ℕ} (hj : S.rq.plan.fresh ≤ j)
    (hjn : j < S.rq.plan.nonces) : noncePiece (S.seeds ω K) S.sid S.rq.plan j = noncePiece (S.seeds ω' K) S.sid S.rq.plan j := by
  unfold noncePiece Plan.oldAt
  rw [if_neg (not_lt.2 hj)]
  have hl : j - S.rq.plan.fresh < S.rq.plan.old.length := by unfold Plan.nonces at hjn; omega
  rw [List.getElem?_eq_getElem hl]
  simp only
  rw [S.seeds_other ω ω' K (hS.2 _ (List.getElem_mem hl))]

theorem sent_length (ω : Hidden M) (t : List (Opening .commit)) : ∀ o, (S.sent ω t o).length = o
  | 0 => rfl
  | o + 1 => by simp [sent, sent_length ω t o]

theorem sent_getD (ω : Hidden M) (t : List (Opening .commit)) : ∀ o o', o' < o → (S.sent ω t o).getD o' 0 = S.half ω t o'
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | o + 1, o', h => by
    simp only [sent]
    rcases Nat.lt_or_ge o' o with h' | h'
    · rw [List.getD_append _ _ _ _ (by rw [sent_length]; exact h'), sent_getD ω t o o' h']
    · have : o' = o := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [sent_length]), sent_length, Nat.sub_self]
      rfl

section Run
variable {F : Field₂} {M : EtaMac} (S : Setting F M)

theorem halvesOf_run (m t : List (Opening .commit)) (b : Bool) :
    Inputs.halvesOf (runState (F := F) (M := M) m t) b = if b then m else t := by
  cases b <;> simp [Inputs.halvesOf, runState]

theorem opened_run (m t : List (Opening .commit)) (o : ℕ) :
    Inputs.opened (runState (F := F) (M := M) m t) o = fun k c => m.getD o 0 k c + t.getD o 0 k c := by
  funext k c; simp only [Inputs.opened, halvesOf_run, if_true, Bool.false_eq_true, if_false]

/-- On a view in which the honest signer has sent all its halves, each of its halves is its honest half on the whole view. -/
theorem mine_honest (hF : Facts.Causal) (ω : Hidden M) (t : List (Opening .commit)) :
    ∀ o < S.total, (Inputs.halvesOf (runState (F := F) (M := M) (S.sent ω t S.total) t) true).getD o 0 =
      (S.inputs ω).myHalf (S.part ω) (runState (S.sent ω t S.total) t) o := by
  intro o ho
  rw [halvesOf_run, if_pos rfl, S.sent_getD ω t _ _ ho]
  unfold half
  refine hF.1 F M _ _ _ _ o fun o' ho' => ?_
  rw [opened_run, opened_run, S.sent_getD ω t _ _ ho', S.sent_getD ω t _ _ (by omega)]
end Run

section Tables
variable {F : Field₂} {M : EtaMac} (S : Setting F M)

theorem tables_congr (hL : Facts.Lanes) {rel rel' : Facts.Family}
    (h : ∀ (s : Side) (k : Fin cap) (c : Fin s.coords), k.val < S.rq.plan.items s → rel s k c = rel' s k c) :
    batchTables S.rq rel = batchTables S.rq rel' :=
  hL.2.2.2 S.rq rel rel' fun s k hk => funext fun c => h s k c hk

theorem localWith_zero (sA sB sB' : Sid → Seed F M) (h h' : (side : Side) → Halves side) (side : Side) (k : Fin cap)
    (c : Fin side.coords) :
    Facts.localWith S.A S.rq S.sid sA sB h 0 side k c = Facts.localWith S.A S.rq S.sid sA sB' h' 0 side k c := by
  cases side <;> simp [Facts.localWith, localOf, dealerCoord]

theorem localWith_one (sA sA' sB : Sid → Seed F M) (h : (side : Side) → Halves side) (side : Side) (k : Fin cap)
    (c : Fin side.coords) :
    Facts.localWith S.A S.rq S.sid sA sB h 1 side k c = Facts.localWith S.A S.rq S.sid sA' sB h 1 side k c := by
  cases side <;> simp [Facts.localWith, localOf, dealerCoord]

theorem seeds_own (ω : Hidden M) : S.seeds ω (pieceOf S.i) = S.own := by
  unfold seeds; rw [if_pos rfl]

theorem dealer_holds (hL : Facts.Lanes) (hT : Facts.SameTables) (hD : Facts.DealerHolds) (ω : Hidden M) :
    Facts.HoldsOn
      (batchTables S.rq fun side k c => Engine.Adder.dealerRel₁ side.shape
        (Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) 0 side k c))
      (batchTables S.rq fun side k c => Engine.Adder.dealerRel₂ side.shape
        (Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) 1 side k c)) := by
  have := hD F M S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1)
  rwa [S.tables_congr hL fun s k c hk => by rw [hT.2.1 F M S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) 0 s k c hk],
    S.tables_congr hL (rel := fun side k c => Engine.Adder.dealerRel₂ side.shape
      (localAtDealer S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) 1 side k c))
      fun s k c hk => by rw [hT.2.1 F M S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) 1 s k c hk]] at this

theorem honest_holds (hL : Facts.Lanes) (hC : Facts.Causal) (hT : Facts.SameTables) (hS : Facts.SignerHolds) (ω : Hidden M)
    (t : List (Opening .commit)) (j : Signer) (hj : j = S.honest) :
    Facts.HoldsOn
      (batchTables S.rq fun side k c => Engine.Adder.signerRel₁ side.shape j
        (Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) j side k c))
      ((S.inputs ω).secondTables (runState (S.sent ω t S.total) t) j) := by
  subst hj
  have h1 := hS F M (S.inputs ω) (S.part ω) (runState (S.sent ω t S.total) t) (S.mine_honest hC ω t)
  have hdealt : (S.inputs ω).me = 1 → ∀ (side : Side) (k : Fin cap), k.val < (S.inputs ω).rq.plan.items side →
      Inputs.dealtIn (S.part ω) side k = dealtHalves (S.inputs ω).A (S.inputs ω).rq (S.inputs ω).sid (S.seeds ω 0)
        (S.seeds ω 1) side k := by
    intro hme side k _
    have hi : S.i = 0 := by
      rcases S.i_cases with h | h
      · exact h
      · exfalso; rw [inputs_me] at hme; simp [honest, h] at hme
    have hp : S.part ω = .inr ((S.dealt ω .nonce, S.dealt ω .commit), 0) := by simp [part, hi]
    rw [hp]; cases side <;> rfl
  have h2 := (hT.2.2 F M (S.inputs ω) (S.part ω) (runState (S.sent ω t S.total) t) (S.seeds ω 0) (S.seeds ω 1)
    (S.inputs_seedD ω) hdealt).2
  rw [h2] at h1
  rw [S.tables_congr hL (rel' := fun side k c => Engine.Adder.signerRel₁ side.shape S.honest
    (localAtDealer S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) S.honest side k c))
    fun s k c hk => by rw [hT.2.1 F M S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) S.honest s k c hk]; rfl]
  exact h1
end Tables

section Corrupt
variable {F : Field₂} {M : EtaMac} (S : Setting F M)

/-- The corrupt signer's values, as the dealer forms them, are the same at all hidden values of one view. -/
theorem local_corrupt (ω₀ ω : Hidden M) (hv : S.viewDealt ω₀ = S.viewDealt ω) (side : Side) (k : Fin cap)
    (c : Fin side.coords) :
    Facts.localWith S.A S.rq S.sid (S.seeds ω₀ 0) (S.seeds ω₀ 1) (S.dealt ω₀) S.i side k c =
      Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) S.i side k c := by
  have own₀ := S.seeds_own ω₀; have own := S.seeds_own ω
  rcases S.i_cases with h | h
  · rw [h] at own₀ own ⊢
    rw [S.localWith_zero _ _ (S.seeds ω 1) _ (S.dealt ω)]
    simp only [pieceOf] at own₀ own
    rw [show S.seeds ω₀ 0 = S.seeds ω 0 from own₀.trans own.symm]
  · rw [h] at own₀ own ⊢
    have hd : S.dealt ω₀ = S.dealt ω := by simpa [viewDealt, h] using hv
    rw [S.localWith_one _ (S.seeds ω 0), hd]
    simp only [pieceOf] at own₀ own
    rw [show S.seeds ω₀ 1 = S.seeds ω 1 from own₀.trans own.symm]

theorem corrupt_holds (hL : Facts.Lanes) (hC : Facts.Causal) (hT : Facts.SameTables) (ω₀ ω : Hidden M)
    (t m : List (Opening .commit)) (hv : S.viewDealt ω₀ = S.viewDealt ω)
    (hrel : ¬ FalseRel (S.firstP ω₀) (S.secondP ω₀ m t)) (j : Signer) (hj : j = S.i) :
    Facts.HoldsOn
      (batchTables S.rq fun side k c => Engine.Adder.signerRel₁ side.shape j
        (Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) j side k c))
      ((S.inputs ω).secondTables (runState m t) j) := by
  subst hj
  have h1 : Facts.HoldsOn (S.firstP ω₀) (S.secondP ω₀ m t) := by
    by_contra hc; exact hrel ((hL.2.2.1 _ _).2 hc)
  have e1 : S.firstP ω₀ = batchTables S.rq fun side k c => Engine.Adder.signerRel₁ side.shape S.i
      (Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) S.i side k c) :=
    S.tables_congr hL fun s k c hk => by
      show Engine.Adder.signerRel₁ s.shape S.i (localAtDealer S.A S.rq S.sid (S.seeds ω₀ 0) (S.seeds ω₀ 1) S.i s k c) = _
      rw [hT.2.1 F M S.A S.rq S.sid (S.seeds ω₀ 0) (S.seeds ω₀ 1) S.i s k c hk]
      exact congrArg _ (S.local_corrupt ω₀ ω hv s k c)
  have e2 : S.secondP ω₀ m t = (S.inputs ω).secondTables (runState m t) S.i :=
    hC.2.1 F M (S.inputs ω₀) (S.inputs ω) (runState m t) (runState m t) S.i rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, e2] at h1
  exact h1
end Corrupt

end Setting

theorem gFresh_view {F : Field₂} {M : EtaMac} (S : Setting F M) (ω : Hidden M) (m t : List (Opening .commit))
    (k : Fin cap) : (S.inputs ω).gFresh (runState m t) k = S.gView m t k := rfl

theorem w1Hat_view {F : Field₂} {M : EtaMac} (S : Setting F M) (ω : Hidden M) (m t : List (Opening .commit))
    (a : Fin cap) : (S.inputs ω).w1Hat (runState m t) a = S.wView m t a := rfl

set_option maxHeartbeats 2000000 in
theorem opened_of (hL : Facts.Lanes) (hC : Facts.Causal) (hT : Facts.SameTables) (hD : Facts.DealerHolds)
    (hS : Facts.SignerHolds) (hR : Facts.Rounds) {F : Field₂} {M : EtaMac} : Setting.Opened F M := by
  intro S hOk t U h m ω₀ h₀ hrel hold ω hω
  have hm : S.sent ω t S.total = m := hω.2.2
  have hv : S.viewDealt ω₀ = S.viewDealt ω := h₀.2.1.trans hω.2.1.symm
  have hgold : ∀ j, (S.inputs ω).rq.plan.fresh ≤ j → j < (S.inputs ω).rq.plan.nonces →
      (S.inputs ω).gOld j = gOf fun K => noncePiece (![S.seeds ω 0, S.seeds ω 1, (S.inputs ω).seedC] K)
        (S.inputs ω).sid (S.inputs ω).rq.plan j := by
    intro j h1 h2
    show S.gOld j = gOf fun K => noncePiece (![S.seeds ω 0, S.seeds ω 1, S.seedC] K) S.sid S.rq.plan j
    rw [S.seeds_triple ω, hold j h1 h2]
    exact congrArg gOf (funext fun K => S.noncePiece_old hOk ω₀ ω K h1 h2)
  have sig : ∀ j : Signer, Facts.HoldsOn
      (batchTables S.rq fun side k c => Engine.Adder.signerRel₁ side.shape j
        (Facts.localWith S.A S.rq S.sid (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) j side k c))
      ((S.inputs ω).secondTables (runState m t) j) := by
    intro j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj | hj <;> rcases S.i_cases with hi | hi
    · exact S.corrupt_holds hL hC hT ω₀ ω t m hv hrel j (hj.trans hi.symm)
    · rw [← hm]; exact S.honest_holds hL hC hT hS ω t j (by simp [Setting.honest, hj, hi])
    · rw [← hm]; exact S.honest_holds hL hC hT hS ω t j (by simp [Setting.honest, hj, hi])
    · exact S.corrupt_holds hL hC hT ω₀ ω t m hv hrel j (hj.trans hi.symm)
  obtain ⟨R1, R2⟩ := hR F M (S.inputs ω) (runState m t) (S.seeds ω 0) (S.seeds ω 1) (S.dealt ω) hOk.1
    (S.inputs_seedD ω) hgold (S.dealer_holds hL hT hD ω) (sig 0) (sig 1)
  have e3 : (![S.seeds ω 0, S.seeds ω 1, (S.inputs ω).seedC] : Piece → Sid → Seed F M) = S.seeds ω := S.seeds_triple ω
  rw [e3] at R1 R2
  exact ⟨fun k hk => (R1 k hk).symm.trans (gFresh_view S ω m t k),
    fun a ha => (R2 a ha).symm.trans (w1Hat_view S ω m t a)⟩
end Nunatak.Engine.Laws
