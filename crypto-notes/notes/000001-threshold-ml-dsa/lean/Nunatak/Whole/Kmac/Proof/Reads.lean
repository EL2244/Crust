import Nunatak.Engine.Keygen.Proof.Sound.Count
/-! # The reads of records in one step of an honest party

Each step of an honest party in key generation reads at most 500 records of its keys, on every path. -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Keygen Nunatak.Engine.Keygen.Sound
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {G : FieldQ} {κ : Kem} {α β : Type}

/-- The reads of a record among a party's calls. -/
def isRecord : PCall G κ → Bool
  | .derive .. | .seed .. => true
  | _ => false
/-- The program reads at most `n` records. -/
class Rds (p : PProg G κ α) (n : outParam ℕ) : Prop where
  calls : p.run.Calls isRecord n
namespace Rds
theorem of {p : PProg G κ α} {a n : ℕ} [h : Rds p a] (l : a ≤ n) : Rds p n := ⟨h.calls.mono l⟩
theorem pure {a : α} {n : ℕ} : Rds (Pure.pure a : PProg G κ α) n := ⟨trivial⟩
theorem fail {n : ℕ} : Rds (failure : PProg G κ α) n := ⟨trivial⟩
theorem bind {p : PProg G κ α} {f : α → PProg G κ β} {a n : ℕ} [h : Rds p a] (l : a ≤ n) (hf : ∀ x, Rds (f x) (n - a)) :
    Rds (p >>= f) n := by
  refine ⟨?_⟩
  rw [OptionT.run_bind, Option.elimM]
  refine h.calls.bind_le (b := n - a) (fun o => ?_) (by omega)
  cases o with
  | none => trivial
  | some x => exact (hf x).calls
instance (a : α) : Rds (Pure.pure a : PProg G κ α) 0 := pure
instance : Rds (failure : PProg G κ α) 0 := fail
instance (x : Engine.Keygen.Call G κ) : Rds (ask x) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (p : Party) (ss : Str32) (s : Str64) : Rds (kem (.derive p ss s) : PProg G κ _) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (p : Party) (k : Str32) (s : Str64) : Rds (kem (.seed p k s) : PProg G κ _) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (j : Party) : Rds (kem (.keypair j) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (j : Party) (ek : κ.EK) : Rds (kem (.encaps j ek) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (j : Party) (ct : κ.CT) : Rds (kem (.decaps j ct) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (b : Prop) : Rds (need b : PProg G κ Unit) 0 := by unfold need; split; exacts [pure, fail]
instance {p : PProg G κ α} {f : α → β} {a : ℕ} [Rds p a] : Rds (f <$> p) a := by
  rw [← bind_pure_comp]; exact bind le_rfl fun _ => pure
theorem mapM {γ : Type} {f : γ → PProg G κ α} {a : ℕ} (h : ∀ x, Rds (f x) a) (l : List γ) {k : ℕ} (hl : l.length ≤ k) :
    Rds (l.mapM f) (k * a) := by
  induction l generalizing k with
  | nil => exact pure
  | cons x l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hl; omega⟩
    have := ih (k := k) (by simpa using hl)
    have := h x
    rw [List.mapM_cons]
    exact bind (a := a) (by nlinarith) fun _ => bind (a := k * a) (by rw [Nat.succ_mul]; omega) fun _ => pure
theorem foldlM {γ : Type} {f : α → γ → PProg G κ α} {a : ℕ} (h : ∀ s x, Rds (f s x) a) (l : List γ) {k : ℕ}
    (hl : l.length ≤ k) (s : α) : Rds (l.foldlM f s) (k * a) := by
  induction l generalizing k s with
  | nil => exact pure
  | cons x l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hl; omega⟩
    have := h s x
    rw [List.foldlM_cons]
    refine bind (a := a) (by nlinarith) fun s' => ?_
    have := ih (k := k) (by simpa using hl) s'
    exact of (a := k * a) (by rw [Nat.succ_mul]; omega)
end Rds
variable (st : PState G κ) (ext : Over)
instance (rb : Roles) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ) :
    Rds (α := Str64) (ask (G := G) (.sha rb b₀ b₁)) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (x : HashIn G) : Rds (α := Str64) (ask (κ := κ) (.digest k x)) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (δ : Str64) : Rds (α := Str32) (ask (G := G) (κ := κ) (.salt k δ)) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (x : Rho) : Rds (α := Rho) (ask (G := G) (κ := κ) (.macRho k x)) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (k : Str32) (x : Vec 6 Fq) : Rds (α := Str32) (ask (G := G) (κ := κ) (.macT k x)) 0 :=
  ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (s : Str64) (h : List (ChainItem G)) : Rds (α := Weights G × Str32 × G.E) (ask (κ := κ) (.chain s h)) 0 :=
  ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (p : Party) : Rds (st.valuesAt p) 1 := by
  unfold PState.valuesAt
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) : Rds (st.values K) 1 := by
  unfold PState.values
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : ℕ) (j : Party) : Rds (st.body r j) 0 := by
  unfold PState.body
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (ib : Outbox G κ) (l : List Party) : Rds (st.expect ib l) 0 := by
  unfold PState.expect
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) : Rds (st.digits K) 1 := by
  unfold PState.digits
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dealtOne) 1 := by
  unfold PState.dealtOne
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) : Rds (st.seedPiece K) 1 := by
  unfold PState.seedPiece
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dealtTwoAtD) 3 := by
  unfold PState.dealtTwoAtD
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dealtTwoAtE₂) 0 := by
  unfold PState.dealtTwoAtE₂
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (K : Piece) (o : Dealt) : Rds (st.held K o) 1 := by
  unfold PState.held
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dOneAtE₂) 0 := by
  unfold PState.dOneAtE₂
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dTwoAtE₁) 0 := by
  unfold PState.dTwoAtE₁
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dOneAtE₁) 3 := by
  unfold PState.dOneAtE₁
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dTwoAtE₂) 2 := by
  unfold PState.dTwoAtE₂
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.pieceCAt) 4 := by
  unfold PState.pieceCAt
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Party) : Rds (st.piece p) 4 := by
  unfold PState.piece
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (δ : Str64) : Rds (st.saltOf p δ) 1 := by
  unfold PState.saltOf
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) : Rds (st.streamOf p) 1 := by
  unfold PState.streamOf
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) : Rds (st.pvOf p) 1 := by
  unfold PState.pvOf
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (g : Fin 6 → Str64) : Rds (st.coinsOf g) 0 := by
  unfold PState.coinsOf
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (x : Dealt ⊕ ModPair) : Rds (st.prove p u l₁ v l₂ δ x) 3 := by
  unfold PState.prove
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) : Rds (st.final₁ p u l₁ g) 1 := by
  unfold PState.final₁
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (δ : Str64) (x : Dealt ⊕ ModPair) (lv : Levels G) : Rds (st.digestsOf p δ x lv) 1 := by
  unfold PState.digestsOf
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (x : Dealt ⊕ ModPair) (lv : Levels G) : Rds (st.final₂ p v l₂ δ x lv) 2 := by
  unfold PState.final₂
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : Role) : Rds (st.delta r) 4 := by
  unfold PState.delta
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dealerFinal₁) 3 := by
  unfold PState.dealerFinal₁
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.dealerFinal₂) 5 := by
  unfold PState.dealerFinal₂
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.firstFinal₀) 3 := by
  unfold PState.firstFinal₀
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.firstFinal₂) 3 := by
  unfold PState.firstFinal₂
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.secondFinal₀) 3 := by
  unfold PState.secondFinal₀
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.secondFinal₁) 3 := by
  unfold PState.secondFinal₁
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Fin 3) : Rds (st.myDigests p) 1 := by
  unfold PState.myDigests
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : ℕ) (j : Party) : Rds (st.headsTo r j) 5 := by
  unfold PState.headsTo
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (r : ℕ) (j : Party) (ib : Outbox G κ) : Rds (st.take r j ib) 5 := by
  unfold PState.take
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (p : Party) : Rds (st.rhoPiece ext p) 1 := by
  unfold PState.rhoPiece
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (A : Mat) (p : Party) : Rds (st.tPiece ext A p) 4 := by
  unfold PState.tPiece
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (j : Party) : Rds (st.rhoOpening ext j) 2 := by
  unfold PState.rhoOpening
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (A : Mat) (j : Party) : Rds (st.tOpening ext A j) 5 := by
  unfold PState.tOpening
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (v h : Rho) : Rds (st.takeRho ext v h) 3 := by
  unfold PState.takeRho
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (A : Mat) (v h : Vec 6 Fq ⊕ Str32) : Rds (st.takeT ext A v h) 9 := by
  unfold PState.takeT
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.rhoReceived) 0 := by
  unfold PState.rhoReceived
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.tReceived) 0 := by
  unfold PState.tReceived
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance : Rds (st.rhoNow ext) 3 := by
  unfold PState.rhoNow
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (ρ : Rho) (t : Vec 6 Fq) (i j : Party) : Rds (st.echoTo ρ t i j) 5 := by
  unfold PState.echoTo
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (j : Party) : Rds (st.pieceHashOf j) 5 := by
  unfold PState.pieceHashOf
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
instance (cs : Party → Option (Cts κ)) (j : Party) : Rds (st.shared cs j) 0 := by
  unfold PState.shared
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem rds_send (r : ℕ) (ms : List (Party × Body G)) (h : ms.length ≤ 3) : Rds (st.sendWith r ms) 24 := by
  unfold PState.sendWith
  refine Rds.bind (h := Rds.mapM (a := 8) (fun m => ?_) ms h) (by decide) fun _ => Rds.pure
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem rds_mapM_bind {γ δ β : Type} {f : γ → PProg G κ δ} {l : List γ} {k : List δ → PProg G κ β} (a : ℕ) {n : ℕ}
    (hl : l.length ≤ 3) (hf : ∀ x, Rds (f x) a) (hn : 3 * a ≤ n) (hk : ∀ r, r.length ≤ 3 → Rds (k r) (n - 3 * a)) :
    Rds (l.mapM f >>= k) n := by
  refine ⟨?_⟩
  rw [OptionT.run_bind, Option.elimM]
  refine (calls_bind_ev (b := n - 3 * a) (Rds.mapM hf l hl).calls fun o e => ?_).mono (by omega)
  cases o with
  | none => trivial
  | some r => exact (hk r ((post_mapM f l _ r e).le.trans hl)).calls
variable (expandA : Rho → Mat) (ib : Outbox G κ)
theorem early : Rds st.round₀ 500 ∧ Rds (st.round₁ ib) 500 := by
  refine ⟨?_, ?_⟩
  · unfold PState.round₀
    refine Rds.bind (h := Rds.mapM (a := 0) (k := 3) (fun m => inferInstance) _ ((List.length_filter_le _ _).trans (by simp)))
      (by decide) fun _ => Rds.pure
  unfold PState.round₁
  refine Rds.bind (by decide) fun _ => Rds.bind (by decide) fun _ => Rds.bind (h := Rds.mapM (a := 0) (k := 3) (fun m => ?_) _
    ((List.length_filter_le _ _).trans (by simp))) (by decide) fun _ => Rds.pure
  repeat' first | exact Rds.of (by decide) | refine Rds.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem late : Rds (st.round₂ ib) 500 ∧ Rds (st.round₃ ib) 500 ∧ Rds (st.round₄ ib) 500 ∧ Rds (st.round₅ ext ib) 500 ∧
    Rds (st.round₆ ext expandA ib) 500 ∧ Rds (st.round₇ ext expandA ib) 500 ∧ Rds (st.round₈ ext expandA ib) 500 ∧
    Rds (st.last ext expandA ib) 500 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | unfold PState.round₂ | unfold PState.round₃ | unfold PState.round₄ | unfold PState.round₅ | unfold PState.round₆
      | unfold PState.round₇ | unfold PState.round₈ | unfold PState.last
    repeat' first
      | exact Rds.of (by decide)
      | refine Rds.bind (by decide) fun _ => ?_
      | refine Rds.bind (h := rds_send _ _ _ (by first | assumption | simp)) (by decide) fun _ => ?_
      | refine rds_mapM_bind 16 (by first | exact others_le _ | simp) (fun _ => ?_) (by decide) fun _ _ => ?_
      | refine Rds.bind (h := Rds.foldlM (a := 16) (k := 3) (fun _ _ => ?_) _
          (by first | exact others_le _ | exact (List.length_filter_le _ _).trans (by simp)) _) (by decide) fun _ => ?_
      | rw [bind_assoc]
      | split
      | dsimp only
/-- **One step reads at most 500 records.** -/
theorem step_reads : (st.step ext expandA ib).run.Calls isRecord 500 := by
  suffices Rds (st.step ext expandA ib) 500 from this.calls
  obtain ⟨h0, h1⟩ := early st ib
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := late st ext expandA ib
  unfold PState.step
  split <;> first | assumption | exact Rds.fail
end Nunatak.Whole.Kmac
