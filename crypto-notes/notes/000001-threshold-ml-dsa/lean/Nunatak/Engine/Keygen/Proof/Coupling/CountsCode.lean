import Nunatak.Engine.Keygen.Proof.Coupling.Next
/-! # The calls of an honest party's code

A host answers each call of the code by a program with a bounded number of marked calls: `a` for the chain and for a digest,
`m` for the draw of a salt, and `d` for a keyed hash. This file counts the marked calls of each function of the code under
such a host. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {α β : Type} {Q : Type} {R : Q → Type}

/-- The weight of a call of the code. -/
def weight (a m d : ℕ) : ACall G → ℕ
  | .chain .. => a | .mark .. => m | .digest .. => a | .macRho .. => d | .macT .. => d

/-- A host of the code whose answers make at most the weight of the call in marked calls. -/
structure Priced (G : FieldQ) (Q : Type) (R : Q → Type) where
  (host : (x : ACall G) → Prog Q R x.Reply) (o : Q → Bool) (a m d : ℕ)
  calls : ∀ x, (host x).Calls o (weight a m d x)

namespace Priced
variable (P : Priced G Q R)
/-- A program that does not stop makes at most `n` marked calls under the host. -/
def Total (p : BProg G α) (n : ℕ) : Prop := (p.via P.host).Calls P.o n
/-- A program that may stop makes at most `n` marked calls under the host. -/
def Costs (p : AProg G α) (n : ℕ) : Prop := P.Total p.run n

variable {P}
namespace Total
theorem mono {p : BProg G α} {a b : ℕ} (h : P.Total p a) (l : a ≤ b) : P.Total p b := Prog.Calls.mono h l
theorem pure {x : α} {n : ℕ} : P.Total (pure x) n := trivial
theorem done {x : α} : P.Total (Pure.pure x) 0 := trivial
theorem bind {p : BProg G α} {f : α → BProg G β} {a b : ℕ} (h : P.Total p a) (hf : ∀ x, P.Total (f x) b) :
    P.Total (p >>= f) (a + b) := by
  unfold Total; rw [via_bind]; exact Prog.Calls.bind h hf
theorem ask (x : ACall G) : P.Total (bask x) (weight P.a P.m P.d x) := by
  unfold Total bask; rw [via_call]; exact P.calls x
theorem chain {s : Str64} {h : List (ChainItem G)} : P.Total (bask (.chain s h)) P.a := ask _
theorem digest {p : Party} {n : KName} {x : HashIn G} : P.Total (bask (.digest p n x)) P.a := ask _
theorem ite {b : Prop} [Decidable b] {p p' : BProg G α} {n : ℕ} (h : P.Total p n) (h' : P.Total p' n) :
    P.Total (if b then p else p') n := by split <;> assumption
end Total

namespace Costs
theorem mono {p : AProg G α} {a b : ℕ} (h : P.Costs p a) (l : a ≤ b) : P.Costs p b := Prog.Calls.mono h l
theorem pure {x : α} {n : ℕ} : P.Costs (pure x) n := trivial
theorem done {x : α} : P.Costs (Pure.pure x) 0 := trivial
theorem fail {n : ℕ} : P.Costs (failure : AProg G α) n := trivial
theorem bindE {p : AProg G α} {f : α → AProg G β} {a b : ℕ} {E : α → Prop} (h : P.Costs p a) (he : Ends E p)
    (hf : ∀ x, E x → P.Costs (f x) b) : P.Costs (p >>= f) (a + b) := by
  unfold Costs Total; rw [run_bind', via_bind]
  refine calls_bind_leaves h (leaves_via he _) fun o ho => ?_
  cases o with
  | none => trivial
  | some x => exact hf x (ho x rfl)
theorem bind {p : AProg G α} {f : α → AProg G β} {a b : ℕ} (h : P.Costs p a) (hf : ∀ x, P.Costs (f x) b) :
    P.Costs (p >>= f) (a + b) := bindE h (Ends.any p) fun x _ => hf x
theorem map {p : AProg G α} {f : α → β} {a : ℕ} (h : P.Costs p a) : P.Costs (f <$> p) a := by
  rw [← bind_pure_comp]; exact bind h fun _ => done
theorem lift {p : BProg G α} {a : ℕ} (h : P.Total p a) : P.Costs (lift p) a := Total.bind h fun _ => Total.done
theorem opt {o : Option α} : P.Costs (opt o) 0 := trivial
theorem ite {b : Prop} [Decidable b] {p p' : AProg G α} {n : ℕ} (h : P.Costs p n) (h' : P.Costs p' n) :
    P.Costs (if b then p else p') n := by split <;> assumption
theorem check {b : Prop} : P.Costs (check b) 0 := ite pure fail
theorem mapM {f : α → AProg G β} {a : ℕ} (h : ∀ x, P.Costs (f x) a) {l : List α} {L : ℕ} (hl : l.length ≤ L) :
    P.Costs (l.mapM f) (L * a) := by
  induction l generalizing L with
  | nil => exact pure
  | cons x l ih =>
    rw [List.mapM_cons]
    exact mono (bind (h x) fun _ => bind (ih le_rfl) fun _ => done)
      (by have := Nat.mul_le_mul_right a hl; rw [List.length_cons, Nat.add_mul] at this; omega)
end Costs
end Priced

theorem ends_mapM (f : α → OptionT (Prog Q R) β) {l : List α} {L : ℕ} (hl : l.length ≤ L) :
    Ends (fun l' => l'.length ≤ L) (l.mapM f) := by
  induction l generalizing L with
  | nil => exact Ends.pure (Nat.zero_le _)
  | cons x l ih =>
    rw [List.mapM_cons]
    exact Ends.skip fun _ => Ends.bind (ih le_rfl) fun _ h => Ends.pure (by simp only [List.length_cons] at *; omega)

theorem length_others (st : PState G κ) : st.others.length ≤ 2 := by
  unfold PState.others; generalize st.me = i; revert i; decide
theorem length_signers (st : PState G κ) : (A.signers st).length ≤ 2 := List.length_filter_le _ _

namespace Priced
variable (P : Priced G Q R) (st : PState G κ) (val : Party → Plain G) (ext : Over)

theorem held (K : Piece) (o : Dealt) : P.Total (A.held st K o) P.a := Total.digest
theorem saltMark (q : Fin 3) (δ : Str64) : P.Total (A.saltMark st q δ) P.m := Total.ite Total.pure (Total.ask _)
theorem dig (q : Fin 3) (δ : Str64) (x : HashIn G) : P.Total (A.dig st q δ x) P.a := Total.digest
theorem coinsOf (g : Fin 6 → Str64) : P.Total (A.coinsOf st g) (6 * P.a) := by
  unfold A.coinsOf
  exact Total.mono (Total.bind Total.chain fun _ => Total.bind Total.chain fun _ => Total.bind Total.chain fun _ =>
    Total.bind Total.chain fun _ => Total.bind Total.chain fun _ => Total.bind Total.chain fun _ => Total.done) (by omega)
theorem prove (q : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) :
    P.Total (A.prove st val q u l₁ v l₂ δ stmt) (11 * P.a + P.m) := by
  unfold A.prove
  exact Total.mono (Total.bind (P.saltMark ..) fun _ => Total.bind (P.dig ..) fun _ => Total.bind Total.chain fun _ =>
    Total.bind (P.dig ..) fun _ => Total.bind Total.chain fun _ => Total.bind (P.dig ..) fun _ =>
    Total.bind Total.chain fun _ => Total.bind (P.dig ..) fun _ => Total.bind Total.chain fun _ =>
    Total.bind (P.dig ..) fun _ => Total.bind Total.chain fun _ => Total.bind (P.dig ..) fun _ => Total.done) (by omega)
theorem final₁ (q : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) : P.Total (A.final₁ st val q u l₁ g) (6 * P.a) :=
  Total.bind (P.coinsOf ..) fun _ => Total.done
theorem digestsOf (q : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    P.Total (A.digestsOf st q δ stmt lv) (6 * P.a + P.m) := by
  unfold A.digestsOf
  exact Total.mono (Total.bind (P.saltMark ..) fun _ => Total.bind (P.dig ..) fun _ => Total.bind (P.dig ..) fun _ =>
    Total.bind (P.dig ..) fun _ => Total.bind (P.dig ..) fun _ => Total.bind (P.dig ..) fun _ =>
    Total.bind (P.dig ..) fun _ => Total.done) (by omega)
theorem final₂ (q : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) :
    P.Total (A.final₂ st val q v l₂ δ stmt lv) (12 * P.a + P.m) := by
  unfold A.final₂
  exact Total.mono (Total.bind (P.digestsOf ..) fun _ => Total.bind (P.coinsOf ..) fun _ => Total.done) (by omega)

theorem delta (r : Role) : P.Costs (A.delta st val r) P.a :=
  .ite (.ite (.lift (P.held ..)) (.mono (.bind .opt fun _ => .lift (P.held ..)) (by omega))) (.mono .opt (Nat.zero_le _))
theorem dealerFinal₁ : P.Costs (A.dealerFinal₁ st val) (6 * P.a) := by
  unfold A.dealerFinal₁; split; exacts [.lift (P.final₁ ..), .fail]
theorem dealerFinal₂ : P.Costs (A.dealerFinal₂ st val) (6 * P.a) := by
  unfold A.dealerFinal₂; split; exacts [.lift (P.final₁ ..), .fail]
theorem firstFinal₀ : P.Costs (A.firstFinal₀ st val) (6 * P.a) := by
  unfold A.firstFinal₀; split; exacts [.lift (P.final₁ ..), .fail]
theorem firstFinal₂ : P.Costs (A.firstFinal₂ st val) (12 * P.a + P.m) := by
  unfold A.firstFinal₂; split; exacts [.lift (P.final₂ ..), .fail]
theorem secondFinal₀ : P.Costs (A.secondFinal₀ st val) (12 * P.a + P.m) := by
  unfold A.secondFinal₀; split; exacts [.lift (P.final₂ ..), .fail]
theorem secondFinal₁ : P.Costs (A.secondFinal₁ st val) (12 * P.a + P.m) := by
  unfold A.secondFinal₁; split; exacts [.lift (P.final₂ ..), .fail]
theorem madeDigests (r : ℕ) (j : Party) : P.Costs (A.madeDigests st r j) (6 * P.a + P.m) := by
  unfold A.madeDigests; split; exacts [.lift (P.digestsOf ..), .lift (P.digestsOf ..), .lift (P.digestsOf ..), .fail]
theorem myDigests : ∀ p, P.Costs (A.myDigests st p) (6 * P.a + P.m)
  | 0 => .ite (.mono .opt (Nat.zero_le _)) (P.madeDigests ..)
  | 1 => .ite (.mono .opt (Nat.zero_le _)) (P.madeDigests ..)
  | 2 => .ite (.mono .opt (Nat.zero_le _)) (P.madeDigests ..)
theorem heads (r : ℕ) (a b : Role) : P.Costs (A.heads st val r a b) (7 * P.a + P.m) := by
  unfold A.heads; dsimp only
  split_ifs <;> split
  · exact .mono (.bind .done fun _ => .bind (.map (P.myDigests ..)) fun _ => .done) (by omega)
  · exact .mono (.bind .done fun _ => .bind .done fun _ => .done) (by omega)
  · exact .mono (.bind (.map (P.delta ..)) fun _ => .bind (.map (P.myDigests ..)) fun _ => .done) (by omega)
  · exact .mono (.bind (.map (P.delta ..)) fun _ => .bind .done fun _ => .done) (by omega)
theorem take (r : ℕ) (j : Party) (inbox : Outbox G κ) : P.Costs (A.take st val r j inbox) (7 * P.a + P.m) := by
  unfold A.take; split
  · exact .mono (.bind .check fun _ => .bind (P.heads ..) fun _ => .bind .check fun _ => .done) (by omega)
  · exact .fail
theorem sendWith (r : ℕ) {ms : List (Party × Body G)} (L : ℕ) (hl : ms.length ≤ L) :
    P.Costs (A.sendWith st val r ms) (L * (7 * P.a + P.m)) :=
  .bind (.mapM (fun _ => .bind (P.heads ..) fun _ => .done) hl) fun _ => .done
theorem takeAll (r : ℕ) (inbox : Outbox G κ) {js : List Party} (L : ℕ) (hl : js.length ≤ L) :
    P.Costs (A.takeAll st val r inbox js) (L * (7 * P.a + P.m)) := by
  induction js generalizing st L with
  | nil => exact .pure
  | cons j js ih =>
    unfold A.takeAll; rw [List.foldlM_cons]
    exact .mono (.bind (.bind (P.take ..) fun _ => .done) fun st' => ih st' _ le_rfl)
      (by have := Nat.mul_le_mul_right (7 * P.a + P.m) hl; rw [List.length_cons, Nat.add_mul] at this; omega)
theorem rhoOpening (j : Party) : P.Total (A.rhoOpening st val ext j) P.d := Total.ite Total.pure (Total.ask _)
theorem tOpening (M : Mat) (j : Party) : P.Costs (A.tOpening st val ext M j) P.d :=
  .mono (.bind .opt fun _ => .ite .pure (.map (.lift (Total.ask (.macT ..))))) (Nat.zero_add _).le
theorem rhoNow : P.Costs (A.rhoNow st val ext) P.d :=
  .mono (.bind .opt fun _ => .bind .opt fun _ => .bind (a := P.d) (.lift (Total.ask _)) fun _ => .bind .check fun _ => .done)
    (by omega)
theorem tNow (M : Mat) : P.Costs (A.tNow st val ext M) P.d :=
  .mono (.bind .opt fun _ => .bind .opt fun _ => .bind .opt fun _ => .bind .opt fun _ => .bind (a := P.d) (.lift (Total.ask _)) fun _ =>
    .bind .check fun _ => .bind .opt fun _ => .bind .opt fun _ => .done) (by omega)
theorem echoTo (ρ : Rho) (t : Vec 6 Fq) (i j : Party) : P.Costs (A.echoTo st val ρ t i j) P.a :=
  .mono (.bind .opt fun _ => .lift Total.digest) (by omega)
theorem pieceHashOf (j : Party) : P.Costs (A.pieceHashOf st val j) P.a :=
  .mono (.bind .opt fun _ => .lift Total.digest) (by omega)

theorem dealer₂ : P.Costs (A.dealer₂ st val) (26 * P.a + 3 * P.m) := by
  unfold A.dealer₂
  exact .mono (.bind (.lift (P.prove ..)) fun _ => P.sendWith _ _ _ 2 le_rfl) (by omega)
theorem first₂ : P.Costs (A.first₂ st val) (26 * P.a + 3 * P.m) := by
  unfold A.first₂
  exact .mono (.bind (.lift (P.held ..)) fun _ => .bind (.lift (P.prove ..)) fun _ => P.sendWith _ _ _ 2 le_rfl) (by omega)
theorem deal : P.Costs (deal st val) (26 * P.a + 3 * P.m) := .map (.ite (P.dealer₂ ..) (P.first₂ ..))
theorem round₃ (inbox : Outbox G κ) : P.Costs (A.round₃ st val inbox) (64 * P.a + 7 * P.m) := by
  unfold A.round₃
  refine .ite ?_ (.ite ?_ ?_)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind (P.dealerFinal₁ ..) fun _ =>
      .bind (P.sendWith _ _ _ 1 le_rfl) fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind (P.firstFinal₀ ..) fun _ =>
      .bind (P.sendWith _ _ _ 1 le_rfl) fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind (P.take ..) fun _ => .bind (P.secondFinal₀ ..) fun _ =>
      .bind (P.secondFinal₁ ..) fun _ => .bind .opt fun _ => .bind (.lift (P.held ..)) fun _ => .bind (.lift (P.prove ..)) fun _ =>
      .bind (P.sendWith _ _ _ 2 le_rfl) fun _ => .done) (by omega)
theorem round₄ (inbox : Outbox G κ) : P.Costs (A.round₄ st val inbox) (38 * P.a + 4 * P.m) := by
  unfold A.round₄
  refine .ite ?_ (.ite ?_ ?_)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind .opt fun _ => .bind (P.dealerFinal₁ ..) fun _ =>
      .bind .check fun _ => .bind (P.dealerFinal₂ ..) fun _ => .bind (P.sendWith _ _ _ 1 le_rfl) fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind .opt fun _ => .bind (P.firstFinal₀ ..) fun _ =>
      .bind .check fun _ => .bind (P.firstFinal₂ ..) fun _ => .bind (P.sendWith _ _ _ 1 le_rfl) fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind (P.take ..) fun _ => .bind .opt fun _ => .bind .opt fun _ =>
      .bind (P.secondFinal₀ ..) fun _ => .bind .check fun _ => .bind (P.secondFinal₁ ..) fun _ => .bind .check fun _ => .done)
      (by omega)
theorem openRho : P.Costs (A.openRho st val ext) (14 * P.a + 2 * P.m + 2 * P.d) := by
  unfold A.openRho
  exact .mono (.bindE (.mapM (fun _ => .bind (.lift (P.rhoOpening ..)) fun _ => .done) (length_others st))
    (ends_mapM _ (length_others st)) fun _ h => .bind (P.sendWith _ _ _ 2 h) fun _ => .done) (by omega)
theorem round₅ (inbox : Outbox G κ) : P.Costs (A.round₅ st val ext inbox) (33 * P.a + 4 * P.m + 2 * P.d) := by
  unfold A.round₅
  refine .ite ?_ (.ite ?_ ?_)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind .opt fun _ => .bind (P.dealerFinal₂ ..) fun _ =>
      .bind .check fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind .opt fun _ => .bind (P.firstFinal₂ ..) fun _ =>
      .bind .check fun _ => P.openRho ..) (by omega)
  · exact .mono (.bind .check fun _ => P.openRho ..) (by omega)
theorem round₆ (expandA : Rho → Mat) (inbox : Outbox G κ) :
    P.Costs (A.round₆ st val ext expandA inbox) (28 * P.a + 4 * P.m + 5 * P.d) := by
  unfold A.round₆
  refine .ite ?_ ?_
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind (P.take ..) fun _ => .bind (P.rhoNow ..) fun _ =>
      .bindE (.mapM (L := 2) (fun _ => .bind (.lift (P.rhoOpening ..)) fun _ => .bind (P.tOpening ..) fun _ => .done) le_rfl)
        (ends_mapM (L := 2) _ le_rfl) fun _ h => .bind (P.sendWith _ _ _ 2 h) fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .done) (by omega)
theorem round₇ (expandA : Rho → Mat) (inbox : Outbox G κ) :
    P.Costs (A.round₇ st val ext expandA inbox) (21 * P.a + 3 * P.m + 3 * P.d) := by
  unfold A.round₇
  refine .ite ?_ ?_
  · exact .mono (.bind .check fun _ => .done) (by omega)
  · exact .mono (.bind .check fun _ => .bind (P.take ..) fun _ => .bind (P.rhoNow ..) fun _ =>
      .bindE (.mapM (fun _ => .bind (P.tOpening ..) fun _ => .done) (length_others _))
        (ends_mapM _ (length_others _)) fun _ h => .bind (P.sendWith _ _ _ 2 h) fun _ => .done) (by omega)
theorem round₈ (expandA : Rho → Mat) (inbox : Outbox G κ) :
    P.Costs (A.round₈ st val ext expandA inbox) (32 * P.a + 4 * P.m + 2 * P.d) := by
  unfold A.round₈
  exact .mono (.bind .check fun _ => .bind (P.takeAll _ _ _ _ 2 (length_signers _)) fun _ => .bind (P.rhoNow ..) fun _ =>
    .bind (P.tNow ..) fun _ =>
      .bindE (.mapM (fun _ => .bind (P.echoTo ..) fun _ => .bind (P.pieceHashOf ..) fun _ => .done) (length_others _))
        (ends_mapM _ (length_others _)) fun _ h => .bind (P.sendWith _ _ _ 2 h) fun _ => .done) (by omega)
theorem last (expandA : Rho → Mat) (inbox : Outbox G κ) :
    P.Costs (A.last st val ext expandA inbox) (16 * P.a + 2 * P.m + 2 * P.d) := by
  unfold A.last
  exact .mono (.bind .check fun _ => .bind (P.takeAll _ _ _ _ 2 (length_others _)) fun _ => .bind (P.rhoNow ..) fun _ =>
    .bind (P.tNow ..) fun _ => .bind .opt fun _ => .bind .opt fun _ => .bind (P.echoTo ..) fun _ => .bind .check fun _ =>
    .bind (P.echoTo ..) fun _ => .bind .check fun _ => .bind .check fun _ => .bind .opt fun _ => .bind .opt fun _ => .done) (by omega)
/-- **The calls of one step from round 3 on.** -/
theorem step (expandA : Rho → Mat) (inbox : Outbox G κ) : P.Costs (A.step st val ext expandA inbox)
    (64 * P.a + 4 * P.m + 5 * P.d + if st.stage = 3 then 3 * P.m else 0) := by
  unfold A.step; split
  · rename_i h; exact .mono (P.round₃ ..) (by rw [if_pos h]; omega)
  · exact .mono (P.round₄ ..) (by omega)
  · exact .mono (P.round₅ ..) (by omega)
  · exact .mono (P.round₆ ..) (by omega)
  · exact .mono (P.round₇ ..) (by omega)
  · exact .mono (P.round₈ ..) (by omega)
  · exact .mono (P.last ..) (by omega)
  · exact .fail
end Priced

end Nunatak.Engine.Keygen.Couple
