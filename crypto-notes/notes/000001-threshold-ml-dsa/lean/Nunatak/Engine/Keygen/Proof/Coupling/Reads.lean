import Nunatak.Engine.Keygen.Proof.Coupling.World
import Nunatak.Engine.Proof.Check.HidesTop
/-! # What the table fixes of a run, and how two tables are related

`Reads x k T` says that the digests and coins in `x` are those that the table `T` holds for the honest parties' proofs of run
`k`. Given the other parts of `x`, exactly one choice of them reads a table. `TabRel` relates the tables of the two games. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}
variable (F : Str32 → Name → Yb × KRec G) (c : Party)

/-- The answer of a digest under the key named `n` of the pair `K_p`, whose value is `key` if the corrupt party holds it. -/
def look (T : Table G κ Yb) (k : ℕ) (s : Str64) (p : Party) (n : KName) (key : Str32) (h : HashIn G) : Option Str64 :=
  if p = c then T (.dig k s n h) else T (.pub (.digest key h))
/-- The answer of the chain. -/
def lookChain (T : Table G κ Yb) (s : Str64) (h : List (ChainItem G)) : Weights G × Str32 × G.E :=
  (T (.pub (.chain s h))).getD 0

namespace Ctx
variable (x : Ctx G) (T : Table G κ Yb) (k : ℕ) (s : Str64) (v : Plain G) (q : Fin 3)
/-- The answer of the digest of the dealing of the signer that proves proof `q`. -/
def lookHeld : Option Str64 :=
  look c T k s (x.lacker (PState.firstPair q)) (.lab .held) (x.known F c (x.lacker (PState.firstPair q))).held
    (.held (x.dealtOf F c v q))
/-- The answer of the salt of proof `q`, under the key that the corrupt party holds. -/
def lookSalt : Option Str32 := T (.pub (.salt ((x.known F c (x.lacker (PState.secondPair q))).salt q) (x.delta q)))
/-- The answer of a digest of proof `q`. -/
def lookDig (h : HashIn G) : Option Str64 :=
  look c T k s (x.lacker (PState.secondPair q)) (saltName q (x.delta q)) (x.salt q) h

/-- The digests and coins of proof `q` are those of the table, at the name `s` and the record `v`. -/
structure ReadsAt : Prop where
  delta : x.delta q = if q = 0 then 0 else (x.lookHeld F c T k s v q).getD 0
  salt : x.salt q = if q = 0 then (x.known F c (x.lacker (PState.secondPair q))).salt q else (x.lookSalt F c T q).getD 0
  g₀ : (x.coins q).g 0 = (x.lookDig c T k s q (.statement s q (x.stmt F c v q))).getD 0
  w : (x.coins q).w = (lookChain T s [.dg ((x.coins q).g 0)]).1
  pre : (x.coins q).pre = (lookChain T s [.dg ((x.coins q).g 0)]).2.1
  g : ∀ i : Fin 5, (x.coins q).g i.succ = (x.lookDig c T k s q (.level s q i.succ (x.levels F c v q i))).getD 0
  pts : ∀ i : Fin 5, (x.coins q).pts i = (lookChain T s ((x.coins q).chain i)).2.2
/-- The digests and coins of the honest parties' proofs are those of the table, and zero for a proof that no honest party
can make. -/
def Reads : Prop := ∀ q, (x.roles q ≠ c → ∀ v, T (.vals k (x.sid (x.roles q))) = some v → x.ReadsAt F c T k (x.sid (x.roles q)) v q) ∧
  (x.roles q = c ∨ T (.vals k (x.sid (x.roles q))) = none → x.delta q = 0 ∧ x.salt q = 0 ∧ x.coins q = ⟨0, 0, 0, 0⟩)
end Ctx

theorem levelAt_congr (x : Ctx G) (v : Plain G) (q : Fin 3) (w : Weights G) {pts pts' : Fin 5 → G.E} {i : Fin 5}
    (h : ∀ j : Fin 5, j < i → pts j = pts' j) : x.levelAt F c v q w pts i = x.levelAt F c v q w pts' i := by
  unfold Ctx.levelAt; rw [Check.levelReads _ _ _ _ _ _ _ _ _ _ pts pts' i h]

/-- The parts of a context that the states of the parties fix. -/
def Ctx.base (x : Ctx G) : Roles × (Party → Option (Str64 × (Party → Str32))) × Option Dealt := (x.roles, x.formed, x.dealt)

/-- A context with the given parts for proof `q`. -/
def Ctx.set (x : Ctx G) (q : Fin 3) (δ : Str64) (σ : Str32) (C : Coins G) : Ctx G :=
  { x with delta := update x.delta q δ, salt := update x.salt q σ, coins := update x.coins q C }

theorem exists_readsAt (x : Ctx G) (T : Table G κ Yb) (k : ℕ) (s : Str64) (v : Plain G) (q : Fin 3) :
    ∃ δ σ C, ∀ y : Ctx G, y.base = x.base → y.delta q = δ → y.salt q = σ → y.coins q = C → y.ReadsAt F c T k s v q := by
  let δ := if q = 0 then 0 else (x.lookHeld F c T k s v q).getD 0
  let σ := if q = 0 then (x.known F c (x.lacker (PState.secondPair q))).salt q else
    (T (.pub (.salt ((x.known F c (x.lacker (PState.secondPair q))).salt q) δ))).getD 0
  let dg (h : HashIn G) := (look c T k s (x.lacker (PState.secondPair q)) (saltName q δ) σ h).getD 0
  let g₀ := dg (.statement s q (x.stmt F c v q))
  let a := lookChain T s [.dg g₀]
  let lv := x.levelAt F c v q a.1
  let g₁ := dg (.level s q 1 (lv 0 0))
  let p₁ := (lookChain T s [.dg g₀, .pre a.2.1, .dg g₁]).2.2
  let g₂ := dg (.level s q 2 (lv ![p₁, 0, 0, 0, 0] 1))
  let p₂ := (lookChain T s ([.dg g₀, .pre a.2.1, .dg g₁] ++ [.pt p₁, .dg g₂])).2.2
  let g₃ := dg (.level s q 3 (lv ![p₁, p₂, 0, 0, 0] 2))
  let p₃ := (lookChain T s ([.dg g₀, .pre a.2.1, .dg g₁] ++ [.pt p₁, .dg g₂] ++ [.pt p₂, .dg g₃])).2.2
  let g₄ := dg (.level s q 4 (lv ![p₁, p₂, p₃, 0, 0] 3))
  let p₄ := (lookChain T s ([.dg g₀, .pre a.2.1, .dg g₁] ++ [.pt p₁, .dg g₂] ++ [.pt p₂, .dg g₃] ++ [.pt p₃, .dg g₄])).2.2
  let g₅ := dg (.level s q 5 (lv ![p₁, p₂, p₃, p₄, 0] 4))
  let p₅ := (lookChain T s ([.dg g₀, .pre a.2.1, .dg g₁] ++ [.pt p₁, .dg g₂] ++ [.pt p₂, .dg g₃] ++ [.pt p₃, .dg g₄] ++
    [.pt p₄, .dg g₅])).2.2
  refine ⟨δ, σ, ⟨![g₀, g₁, g₂, g₃, g₄, g₅], a.1, a.2.1, ![p₁, p₂, p₃, p₄, p₅]⟩, ?_⟩
  rintro ⟨r, f, d, δs, σs, Cs⟩ hb h1 h2 h3
  obtain ⟨r', f', d', δs', σs', Cs'⟩ := x
  simp only [Ctx.base, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl, rfl⟩ := hb
  dsimp only at h1 h2 h3
  have hl : ∀ (i : Fin 5) pts, (∀ j : Fin 5, j < i → (Cs q).pts j = pts j) →
      Ctx.levels F c ⟨r, f, d, δs, σs, Cs⟩ v q i = lv pts i := fun i pts h => by
    unfold Ctx.levels; dsimp only; rw [levelAt_congr F c _ v q _ h, h3]; rfl
  have hd : ∀ h, (Ctx.lookDig c ⟨r, f, d, δs, σs, Cs⟩ T k s q h).getD 0 = dg h := fun h => by
    unfold Ctx.lookDig; dsimp only; rw [h1, h2]; rfl
  refine ⟨h1, by rw [Ctx.lookSalt]; dsimp only; rw [h1, h2]; rfl, by rw [hd]; dsimp only; rw [h3]; rfl,
    by dsimp only; rw [h3]; rfl, by dsimp only; rw [h3]; rfl,
    fun i => ?_, fun i => ?_⟩
  · rw [hd]
    fin_cases i
    · exact (congrFun (congrArg Coins.g h3) _).trans (by rw [hl _ 0 (by simp)]; rfl)
    · refine (congrFun (congrArg Coins.g h3) _).trans ?_
      rw [hl _ ![p₁, 0, 0, 0, 0] (by rw [h3]; intro j; fin_cases j <;> simp)]; rfl
    · refine (congrFun (congrArg Coins.g h3) _).trans ?_
      rw [hl _ ![p₁, p₂, 0, 0, 0] (by rw [h3]; intro j; fin_cases j <;> simp)]; rfl
    · refine (congrFun (congrArg Coins.g h3) _).trans ?_
      rw [hl _ ![p₁, p₂, p₃, 0, 0] (by rw [h3]; intro j; fin_cases j <;> simp)]; rfl
    · refine (congrFun (congrArg Coins.g h3) _).trans ?_
      rw [hl _ ![p₁, p₂, p₃, p₄, 0] (by rw [h3]; intro j; fin_cases j <;> simp)]; rfl
  · dsimp only; rw [h3]; fin_cases i <;> rfl

theorem exists_reads (x : Ctx G) (T : Table G κ Yb) (k : ℕ) : ∃ y : Ctx G, y.base = x.base ∧ y.Reads F c T k := by
  have h : ∀ q, ∃ δ σ C, ∀ y : Ctx G, y.base = x.base → y.delta q = δ → y.salt q = σ → y.coins q = C →
      (y.roles q ≠ c → ∀ v, T (.vals k (y.sid (y.roles q))) = some v → y.ReadsAt F c T k (y.sid (y.roles q)) v q) ∧
      (y.roles q = c ∨ T (.vals k (y.sid (y.roles q))) = none → y.delta q = 0 ∧ y.salt q = 0 ∧ y.coins q = ⟨0, 0, 0, 0⟩) := by
    intro q
    have hb : ∀ y : Ctx G, y.base = x.base → y.roles = x.roles ∧ y.sid = x.sid := fun y e => by
      simp only [Ctx.base, Prod.mk.injEq] at e
      exact ⟨e.1, funext fun i => by rw [Ctx.sid, Ctx.sid, e.2.1]⟩
    by_cases h0 : x.roles q = c ∨ T (.vals k (x.sid (x.roles q))) = none
    · refine ⟨0, 0, ⟨0, 0, 0, 0⟩, fun y e h1 h2 h3 => ⟨fun hq v hv => ?_, fun _ => ⟨h1, h2, h3⟩⟩⟩
      rw [(hb y e).1, (hb y e).2] at *
      rcases h0 with h0 | h0
      · exact absurd h0 hq
      · rw [h0] at hv; cases hv
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (not_or.1 h0).2
      obtain ⟨δ, σ, C, h⟩ := exists_readsAt F c x T k (x.sid (x.roles q)) v q
      refine ⟨δ, σ, C, fun y e h1 h2 h3 => ⟨fun _ v' hv' => ?_, fun h' => ?_⟩⟩
      · rw [(hb y e).1, (hb y e).2] at *
        rw [hv] at hv'; cases hv'; exact h y e h1 h2 h3
      · rw [(hb y e).1, (hb y e).2] at h'; exact absurd h' h0
  choose δ σ C h using h
  exact ⟨{ x with delta := δ, salt := σ, coins := C }, rfl, fun q => h q _ rfl rfl rfl rfl⟩

theorem readsAt_unique {x y : Ctx G} (hb : y.base = x.base) {T : Table G κ Yb} {k : ℕ} {s : Str64} {v : Plain G} {q : Fin 3}
    (a : x.ReadsAt F c T k s v q) (b : y.ReadsAt F c T k s v q) :
    y.delta q = x.delta q ∧ y.salt q = x.salt q ∧ y.coins q = x.coins q := by
  obtain ⟨r, f, d, δs, σs, Cs⟩ := y
  obtain ⟨r', f', d', δs', σs', Cs'⟩ := x
  simp only [Ctx.base, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl, rfl⟩ := hb
  have h1 : δs q = δs' q := b.delta.trans a.delta.symm
  have h2 : σs q = σs' q := by
    refine b.salt.trans (Eq.trans ?_ a.salt.symm); unfold Ctx.lookSalt; dsimp only; rw [h1]; rfl
  have hd : ∀ h, Ctx.lookDig c ⟨r, f, d, δs, σs, Cs⟩ T k s q h = Ctx.lookDig c ⟨r, f, d, δs', σs', Cs'⟩ T k s q h :=
    fun h => by unfold Ctx.lookDig; dsimp only; rw [h1, h2]; rfl
  have g0 : (Cs q).g 0 = (Cs' q).g 0 := b.g₀.trans (Eq.trans (by rw [hd]; rfl) a.g₀.symm)
  have hw : (Cs q).w = (Cs' q).w := b.w.trans (Eq.trans (by dsimp only; rw [g0]) a.w.symm)
  have hp : (Cs q).pre = (Cs' q).pre := b.pre.trans (Eq.trans (by dsimp only; rw [g0]) a.pre.symm)
  have hg : ∀ i : Fin 5, (∀ j : Fin 5, j < i → (Cs q).pts j = (Cs' q).pts j) → (Cs q).g i.succ = (Cs' q).g i.succ :=
    fun i h => (b.g i).trans (Eq.trans (by
      rw [hd]; unfold Ctx.levels; dsimp only; rw [levelAt_congr F c _ v q _ h, hw]; rfl) (a.g i).symm)
  have g1 : (Cs q).g 1 = (Cs' q).g 1 := hg 0 (by simp)
  have p0 : (Cs q).pts 0 = (Cs' q).pts 0 :=
    (b.pts 0).trans (Eq.trans (by simp only [Coins.chain, Fin.val_zero, g0, hp, g1]) (a.pts 0).symm)
  have g2 : (Cs q).g 2 = (Cs' q).g 2 := hg 1 fun j hj => by fin_cases j <;> simp_all
  have p1 : (Cs q).pts 1 = (Cs' q).pts 1 :=
    (b.pts 1).trans (Eq.trans (by simp only [Coins.chain, Fin.val_one, g0, hp, g1, p0, g2]) (a.pts 1).symm)
  have g3 : (Cs q).g 3 = (Cs' q).g 3 := hg 2 fun j hj => by fin_cases j <;> simp_all
  have p2 : (Cs q).pts 2 = (Cs' q).pts 2 :=
    (b.pts 2).trans (Eq.trans (by simp only [Coins.chain, Fin.val_two, g0, hp, g1, p0, g2, p1, g3]) (a.pts 2).symm)
  have g4 : (Cs q).g 4 = (Cs' q).g 4 := hg 3 fun j hj => by fin_cases j <;> simp_all
  have p3 : (Cs q).pts 3 = (Cs' q).pts 3 :=
    (b.pts 3).trans (Eq.trans (by
      show (lookChain T s ((Cs q).chain 3)).2.2 = (lookChain T s ((Cs' q).chain 3)).2.2
      simp only [Coins.chain, g0, hp, g1, p0, g2, p1, g3, p2, g4]) (a.pts 3).symm)
  have g5 : (Cs q).g 5 = (Cs' q).g 5 := hg 4 fun j hj => by fin_cases j <;> simp_all
  have p4 : (Cs q).pts 4 = (Cs' q).pts 4 :=
    (b.pts 4).trans (Eq.trans (by
      show (lookChain T s ((Cs q).chain 4)).2.2 = (lookChain T s ((Cs' q).chain 4)).2.2
      simp only [Coins.chain, g0, hp, g1, p0, g2, p1, g3, p2, g4, p3, g5]) (a.pts 4).symm)
  refine ⟨h1, h2, Coins.ext (funext fun i => ?_) hw hp (funext fun i => ?_)⟩
  · fin_cases i; exacts [g0, g1, g2, g3, g4, g5]
  · fin_cases i; exacts [p0, p1, p2, p3, p4]

theorem reads_unique {x y : Ctx G} (hb : y.base = x.base) {T : Table G κ Yb} {k : ℕ} (a : x.Reads F c T k)
    (b : y.Reads F c T k) : y = x := by
  have hb' := hb
  simp only [Ctx.base, Prod.mk.injEq] at hb'
  have hs : y.sid = x.sid := funext fun i => by rw [Ctx.sid, Ctx.sid, hb'.2.1]
  have h : ∀ q, y.delta q = x.delta q ∧ y.salt q = x.salt q ∧ y.coins q = x.coins q := fun q => by
    have a' := a q; have b' := b q
    rw [hb'.1, hs] at b'
    by_cases h0 : x.roles q = c ∨ T (.vals k (x.sid (x.roles q))) = none
    · obtain ⟨e1, e2, e3⟩ := a'.2 h0; obtain ⟨f1, f2, f3⟩ := b'.2 h0
      exact ⟨f1.trans e1.symm, f2.trans e2.symm, f3.trans e3.symm⟩
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (not_or.1 h0).2
      exact readsAt_unique F c hb (a'.1 (not_or.1 h0).1 v hv) (b'.1 (not_or.1 h0).1 v hv)
  exact Ctx.ext hb'.1 hb'.2.1 hb'.2.2 (funext fun q => (h q).1) (funext fun q => (h q).2.1) (funext fun q => (h q).2.2)

end Nunatak.Engine.Keygen.Couple
