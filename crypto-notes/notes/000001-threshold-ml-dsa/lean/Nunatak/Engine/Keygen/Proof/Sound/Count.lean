import Nunatak.Engine.Keygen.Proof.Sound.Ev
/-! # The calls of the oracles in one step of an honest party

Each step of an honest party makes at most 200 calls of the oracles, on every path. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} (st : PState G κ) (ext : Over)

instance (rb : Roles) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ) :
    Cnt (α := Str64) (ask (G := G) (.sha rb b₀ b₁)) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (x : HashIn G) : Cnt (α := Str64) (ask (κ := κ) (.digest k x)) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (δ : Str64) : Cnt (α := Str32) (ask (G := G) (κ := κ) (.salt k δ)) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (x : Rho) : Cnt (α := Rho) (ask (G := G) (κ := κ) (.macRho k x)) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (x : Vec 6 Fq) : Cnt (α := Str32) (ask (G := G) (κ := κ) (.macT k x)) 1 :=
  ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (s : Str64) (h : List (ChainItem G)) : Cnt (α := Weights G × Str32 × G.E) (ask (κ := κ) (.chain s h)) 1 :=
  ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (p : Party) : Cnt (st.valuesAt p) 0 := by
  unfold PState.valuesAt
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) : Cnt (st.values K) 0 := by
  unfold PState.values
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : ℕ) (j : Party) : Cnt (st.body r j) 0 := by
  unfold PState.body
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (ib : Outbox G κ) (l : List Party) : Cnt (st.expect ib l) 0 := by
  unfold PState.expect
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) : Cnt (st.digits K) 0 := by
  unfold PState.digits
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dealtOne) 0 := by
  unfold PState.dealtOne
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) : Cnt (st.seedPiece K) 0 := by
  unfold PState.seedPiece
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dealtTwoAtD) 0 := by
  unfold PState.dealtTwoAtD
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dealtTwoAtE₂) 0 := by
  unfold PState.dealtTwoAtE₂
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) (o : Dealt) : Cnt (st.held K o) 1 := by
  unfold PState.held
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dOneAtE₂) 0 := by
  unfold PState.dOneAtE₂
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dTwoAtE₁) 0 := by
  unfold PState.dTwoAtE₁
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dOneAtE₁) 0 := by
  unfold PState.dOneAtE₁
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dTwoAtE₂) 0 := by
  unfold PState.dTwoAtE₂
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.pieceCAt) 0 := by
  unfold PState.pieceCAt
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Party) : Cnt (st.piece p) 0 := by
  unfold PState.piece
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (δ : Str64) : Cnt (st.saltOf p δ) 1 := by
  unfold PState.saltOf
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) : Cnt (st.streamOf p) 0 := by
  unfold PState.streamOf
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) : Cnt (st.pvOf p) 0 := by
  unfold PState.pvOf
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (g : Fin 6 → Str64) : Cnt (st.coinsOf g) 6 := by
  unfold PState.coinsOf
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (x : Dealt ⊕ ModPair) : Cnt (st.prove p u l₁ v l₂ δ x) 12 := by
  unfold PState.prove
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) : Cnt (st.final₁ p u l₁ g) 6 := by
  unfold PState.final₁
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (δ : Str64) (x : Dealt ⊕ ModPair) (lv : Levels G) : Cnt (st.digestsOf p δ x lv) 7 := by
  unfold PState.digestsOf
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (x : Dealt ⊕ ModPair) (lv : Levels G) : Cnt (st.final₂ p v l₂ δ x lv) 13 := by
  unfold PState.final₂
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : Role) : Cnt (st.delta r) 1 := by
  unfold PState.delta
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dealerFinal₁) 6 := by
  unfold PState.dealerFinal₁
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.dealerFinal₂) 6 := by
  unfold PState.dealerFinal₂
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.firstFinal₀) 6 := by
  unfold PState.firstFinal₀
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.firstFinal₂) 13 := by
  unfold PState.firstFinal₂
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.secondFinal₀) 13 := by
  unfold PState.secondFinal₀
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.secondFinal₁) 13 := by
  unfold PState.secondFinal₁
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) : Cnt (st.myDigests p) 7 := by
  unfold PState.myDigests
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : ℕ) (j : Party) : Cnt (st.headsTo r j) 8 := by
  unfold PState.headsTo
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : ℕ) (j : Party) (ib : Outbox G κ) : Cnt (st.take r j ib) 8 := by
  unfold PState.take
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Party) : Cnt (st.rhoPiece ext p) 0 := by
  unfold PState.rhoPiece
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (A : Mat) (p : Party) : Cnt (st.tPiece ext A p) 0 := by
  unfold PState.tPiece
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (j : Party) : Cnt (st.rhoOpening ext j) 1 := by
  unfold PState.rhoOpening
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (A : Mat) (j : Party) : Cnt (st.tOpening ext A j) 1 := by
  unfold PState.tOpening
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (v h : Rho) : Cnt (st.takeRho ext v h) 1 := by
  unfold PState.takeRho
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (A : Mat) (v h : Vec 6 Fq ⊕ Str32) : Cnt (st.takeT ext A v h) 1 := by
  unfold PState.takeT
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.rhoReceived) 0 := by
  unfold PState.rhoReceived
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.tReceived) 0 := by
  unfold PState.tReceived
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.rhoNow ext) 1 := by
  unfold PState.rhoNow
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (ρ : Rho) (t : Vec 6 Fq) (i j : Party) : Cnt (st.echoTo ρ t i j) 1 := by
  unfold PState.echoTo
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (j : Party) : Cnt (st.pieceHashOf j) 1 := by
  unfold PState.pieceHashOf
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (cs : Party → Option (Cts κ)) (j : Party) : Cnt (st.shared cs j) 0 := by
  unfold PState.shared
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem others_le : st.others.length ≤ 3 := (List.length_filter_le _ _).trans (by simp)
theorem cnt_send (r : ℕ) (ms : List (Party × Body G)) (h : ms.length ≤ 3) : Cnt (st.sendWith r ms) 24 := by
  unfold PState.sendWith
  refine Cnt.bind (h := Cnt.mapM (a := 8) (fun m => ?_) ms h) (by decide) fun _ => Cnt.pure
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
/-- A list made by `mapM` is as long as the list that it reads. -/
theorem post_mapM {γ δ : Type} (f : γ → PProg G κ δ) (l : List γ) : Post (fun r => r.length = l.length) (l.mapM f) := by
  induction l with
  | nil => exact Post.pure rfl
  | cons x l ih =>
    rw [List.mapM_cons]
    exact Post.bind fun _ => Post.bind' _ ih fun _ e => Post.pure (by simp [e])
theorem calls_bind_ev {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ}
    (hp : p.Calls o a) (hf : ∀ x, Ev (fun _ _ => True) p x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x rfl).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) fun y e => hf y ⟨x, e⟩
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) fun y e => hf y ⟨r, trivial, e⟩
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
theorem cnt_mapM_bind {γ δ β : Type} {f : γ → PProg G κ δ} {l : List γ} {k : List δ → PProg G κ β} (a : ℕ) {n : ℕ}
    (hl : l.length ≤ 3) (hf : ∀ x, Cnt (f x) a) (hn : 3 * a ≤ n) (hk : ∀ r, r.length ≤ 3 → Cnt (k r) (n - 3 * a)) :
    Cnt (l.mapM f >>= k) n := by
  refine ⟨?_⟩
  rw [OptionT.run_bind, Option.elimM]
  refine (calls_bind_ev (b := n - 3 * a) (Cnt.mapM hf l hl).calls fun o e => ?_).mono (by omega)
  cases o with
  | none => trivial
  | some r => exact (hk r ((post_mapM f l _ r e).le.trans hl)).calls

variable (expandA : Rho → Mat) (ib : Outbox G κ)
instance : Cnt st.round₀ 200 := by
  unfold PState.round₀
  refine Cnt.bind (h := Cnt.mapM (a := 0) (k := 3) (fun m => inferInstance) _ ((List.length_filter_le _ _).trans (by simp)))
    (by decide) fun _ => Cnt.pure
instance : Cnt (st.round₁ ib) 200 := by
  unfold PState.round₁
  refine Cnt.bind (by decide) fun _ => Cnt.bind (by decide) fun _ => Cnt.bind (h := Cnt.mapM (a := 0) (k := 3) (fun m => ?_) _
    ((List.length_filter_le _ _).trans (by simp))) (by decide) fun _ => Cnt.pure
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Cnt (st.round₂ ib) 200 := by
  unfold PState.round₂
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.round₃ ib) 200 := by
  unfold PState.round₃
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.round₄ ib) 200 := by
  unfold PState.round₄
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.round₅ ext ib) 200 := by
  unfold PState.round₅
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.round₆ ext expandA ib) 200 := by
  unfold PState.round₆
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.round₇ ext expandA ib) 200 := by
  unfold PState.round₇
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.round₈ ext expandA ib) 200 := by
  unfold PState.round₈
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
instance : Cnt (st.last ext expandA ib) 200 := by
  unfold PState.last
  repeat' first
    | exact Cnt.of (by decide)
    | refine Cnt.bind (by decide) fun _ => ?_
    | refine Cnt.bind (h := cnt_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
    | refine cnt_mapM_bind 2 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
    | refine Cnt.bind (h := Cnt.foldlM (a := 8) (k := 3) (fun _ _ => ?_) _
        (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
    | rw [bind_assoc]
    | split
    | dsimp only
/-- **One step makes at most 200 calls of the oracles.** -/
theorem step_calls : (st.step ext expandA ib).run.Calls isOracle 200 := by
  suffices Cnt (st.step ext expandA ib) 200 from this.calls
  unfold PState.step
  split <;> first | infer_instance | exact Cnt.fail

end Nunatak.Engine.Keygen.Sound
