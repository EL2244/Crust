import MoulinCores.Proof.Engine.Heard
import MoulinCores.Proof.Many
import MoulinCores.Proof.Wire.OuterGame

/-! # The forger's calls, by the kind of move -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Swap
namespace Priced
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type}

/-- The calls of the hash in a step of the book, and those that the simulator adds. -/
def hashes : MoulinCores.Call p → ℕ | .act _ (.hear ..) => 4 | _ => 0
def writes : MoulinCores.Call p → ℕ | .act _ (.top ..) => 2 | .act _ (.round ..) => 1 | _ => 0
theorem costs_step {c : Bytes ⊕ Ask p → ℕ} {v : ℕ} (one : ∀ z, c (.inl z) ≤ 1) (ask : ∀ y, c (.inr y) ≤ v * price (.inr y)) (D : Finset p.Party)
    (x : MoulinCores.Call p) (B : Book p) : Costs c (Book.step D N x B) (hashes x + v * writes x) := by
  have zero (y : Ask p) (h : price (.inr y) = 0) (n) : Costs c (vault y) n := costs_vault ((ask y).trans (by rw [h]; exact Nat.zero_le _))
  cases x with
  | key => exact Costs.ite trivial (zero _ rfl _).map
  | propose | drop | restart => trivial
  | act m x =>
    simp only [Book.step]
    split
    swap; · trivial
    cases x with
    | hear i l w =>
      simp only [Book.act]
      split
      · refine Costs.bind (a := 1 + 1) (b := 1 + 1) ?_ (fun mu => ?_) (Nat.le_add_right ..)
        · exact (costs_hash one _).bind (fun _ => (costs_hash one _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
        · refine Costs.bind (a := 1 + 1) (b := 0) ?_ (fun _ => trivial) le_rfl
          exact (costs_hash one _).bind (fun _ => (costs_hash one _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
      · trivial
    | «open» i l kit =>
      simp only [Book.act]
      split
      · refine Costs.ite (Costs.map ?_) trivial
        exact (zero _ rfl 0).bind (fun ψ => Costs.ite ((zero _ rfl 0).bind (fun _ => (zero _ rfl 0).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl) trivial)
          (Nat.zero_le _)
      · trivial
    | tell i l ψ D => simp only [Book.act]; split <;> trivial
    | release i l =>
      simp only [Book.act]
      split
      · exact Costs.ite (Costs.map (Costs.ite ((zero _ rfl 0).bind (fun _ => Costs.pure _ 0) (Nat.zero_le _)) trivial)) trivial
      · trivial
    | ask i =>
      simp only [Book.act]
      split
      · exact Costs.ite (zero _ rfl _).map.map trivial
      · trivial
    | top i l msg => exact Costs.ite (Costs.map (Costs.ite (costs_vault ((ask _).trans (Nat.le_add_left ..))).map (zero _ rfl _).map)) trivial
    | round => exact Costs.ite (costs_vault ((ask _).trans (Nat.le_add_left ..))).map.map trivial
    | close i l => trivial
    | join l | fail l | pass l _ | spoil => exact Costs.ite trivial trivial
    | nonce | kit | block | start | enter | showBlock | showDither => exact Costs.ite (zero _ rfl _).map.map trivial
theorem step_alone (D : Finset p.Party) (x : MoulinCores.Call p) (B : Book p) : Costs (fun y => (Sum.isLeft y).toNat) (Book.step D N x B) (hashes x) :=
  (costs_step N (v := 0) (fun _ => le_rfl) (fun _ => Nat.zero_le _) D x B).le (by omega)

/-- The prices on the ideal steps and on messages. -/
def onSteps : Bytes ⊕ MoulinCores.Call p → ℕ | .inl _ => 1 | .inr x => hashes x + writes x
def onMoves {R : Rings p} : Bytes ⊕ Wire.Move R → ℕ | .inl _ => 1 | .inr (.hash _) => 0 | .inr (.call x ..) => 2 * hashes x + writes x
theorem costs_forger {A : Adversary p (Bytes × Sig)} {n} (h : Costs onSteps A n) (k) : Law.Calls (fun _ => true) (forger N C A k) n := by
  have one : Costs price (around C N A) n := by
    refine Costs.serve ?_ h _
    rintro (x | x) B
    exacts [(costs_hash (fun _ => le_rfl) x).map, (costs_step N (v := 1) (fun _ => le_rfl) (fun _ => (one_mul _).ge) C x B).le (by rw [one_mul]; rfl)]
  exact costs_iff.1 (Costs.serve (costs_simHost N k) one.map _).map
theorem costs_wire {R : Rings p} {D D' : Finset p.Party} {A : Wire.Player R α} {n} (h : Costs onMoves A n) : Costs onSteps (Wire.translate D D' N A) n := by
  refine Costs.map (MoulinCores.Wire.Outer.costs_aside (Costs.serve ?_ h _))
  rintro (z | z | ⟨x, named, marks⟩) ⟨W, M⟩
  · exact Costs.map (Costs.call le_rfl)
  · refine Costs.ite (Costs.map ?_) trivial
    cases M.set z with
    | none => exact MoulinCores.Wire.Outer.costs_look _
    | some v => trivial
  show Costs _ (MoulinCores.Wire.relay D D' N (.call x named marks) (W, M)) (2 * hashes x + writes x)
  rw [MoulinCores.Wire.relay]
  refine Costs.ite (Costs.bind (a := hashes x + writes x) (b := hashes x) (Costs.call le_rfl)
    (fun r' => Costs.bind (a := hashes x) (b := 0) ?_ (fun o => ?_) le_rfl) (by omega)) trivial
  · refine Costs.via ?_ (step_alone N D x W.book)
    rintro (z | z)
    exacts [Costs.call le_rfl, trivial]
  · obtain ⟨r, B⟩ := o
    dsimp only
    split
    · next j l req _ =>
      refine (MoulinCores.Wire.Outer.costs_fake D D' _ _ j l).bind (b := 0) (fun o => ?_) le_rfl
      cases l with
      | release a v => exact Costs.ite (Costs.bind (a := 0) (b := 0) (Costs.map (Costs.call le_rfl)) (fun _ => trivial) le_rfl) trivial
      | _ => trivial
    · trivial
theorem costs_moving {R : Rings p} (μ) {A : Wire.Player R α} {n} (h : Costs onMoves A n) : Costs onMoves (Wire.moving μ A) n := by
  rw [Joined.Second.moving_eq]
  refine Costs.via (fun x => ?_) h
  rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _⟩ <;> try exact Costs.call le_rfl
  cases x with
  | enter i j E δ => exact fun _ _ => Costs.call le_rfl
  | _ => exact Costs.call le_rfl

/-- The prices on the moves beside the engine. -/
def onTurns {Z : Type} : Bytes ⊕ F.Turn Z → ℕ | .inl _ => 1 | .inr (.late ..) => 12 | .inr (.collect ..) => F.most | _ => 0
abbrev inCopy : (Bytes ⊕ Wire.Move F.rings) ⊕ (F.setting C C').Hash → ℕ := Sum.elim onMoves fun _ => 0
theorem costs_ideal (x named) {n} (h : 2 * hashes x + writes x ≤ n) : Costs inCopy (ideal' (F := F) (C := C) (C' := C') x named) n := Costs.map (Costs.call h)
theorem costs_inner (x : Prog (F.setting C C').Hash (Hash.Ans _) α) (n) : Costs inCopy (Frame.inner x) n := by
  unfold Frame.inner
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x n)
  exact fun z => Costs.call (le_refl 0)
theorem costs_forEach {β : Type} [Zero β] (o : F.Order) {f : F.Index → F.Relay C C' β} {k} (h : ∀ a, Costs inCopy (f a) k) :
    Costs inCopy (forEach o f) (F.most * k) := costs_each fun a => Costs.ite (h a) trivial
theorem costs_make (s : F.Copy C C') (o rid) : Costs inCopy (s.make o rid) 0 := by
  unfold Copy.make
  refine Costs.ite ?_ trivial
  split
  · exact (costs_forEach o (k := 0) fun _ => (costs_ideal _ _ le_rfl).map).bind (fun _ => Costs.pure _ 0) le_rfl
  · exact (costs_forEach o (k := 0) fun _ => (costs_ideal _ _ le_rfl).map).map
  · trivial
theorem costs_start (s : F.Copy C C') (j x) : Costs inCopy (s.start X j x) 0 :=
  (costs_inner _ 0).bind (fun _ => (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
theorem costs_move : ∀ x s, Costs inCopy (Copy.move N X x s) (onTurns (.inr x)) := by
  rintro (z | _ | j | ⟨j, o | x⟩ | _ | _ | ⟨x, m⟩ | z) s
  all_goals simp only [Copy.move, onTurns]
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · exact Costs.ite trivial ((costs_ideal _ _ le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl)
  · exact Costs.ite trivial (costs_inner ..).map
  · refine Costs.ite ?_ ((costs_start ..).bind (b := 0) (fun r => ?_) le_rfl)
    · split
      · trivial
      · refine (costs_start ..).bind (b := 0) (fun r => ?_) le_rfl
        split
        · trivial
        · exact Costs.ite ((costs_ideal _ _ le_rfl).bind (b := 0) (fun _ => (costs_ideal _ _ le_rfl).bind (fun _ => (costs_make ..).map) le_rfl) le_rfl)
            ((costs_ideal _ _ le_rfl).bind (fun _ => (costs_make ..).map) le_rfl)
    · split
      · trivial
      · exact (costs_make ..).map
  · trivial
  · split
    · refine Costs.ite (Costs.map ?_) trivial
      unfold Copy.pass
      split
      · refine Costs.ite ((costs_forEach _ (k := 1) fun _ => (costs_ideal _ _ le_rfl).map).bind (b := 0) (fun _ => ?_) (by omega)) (Costs.le (a := 0) ?_ (Nat.zero_le _)) <;>
          exact (costs_ideal _ _ le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl
      · trivial
    · trivial
  · split
    · exact (costs_ideal _ _ le_rfl).map
    · trivial
  · by_cases late : Frame.Late x ∧ s.desk.Admits N x
    swap; · rw [if_neg late]; trivial
    have price : 2 * hashes x + writes x + hashes x ≤ 12 := by
      clear late
      cases x with
      | act _ x => cases x <;> simp [hashes, writes]
      | _ => simp [hashes, writes]
    rw [if_pos late]
    refine Costs.bind (a := 2 * hashes x + writes x) (b := hashes x) (Costs.call le_rfl) (fun r => Costs.bind (b := 0) ?_ (fun _ => trivial) le_rfl) price
    refine Costs.via ?_ (step_alone N C x s.desk.book)
    rintro (z | z)
    exacts [Costs.call le_rfl, trivial]
  · cases z
    case enter =>
      dsimp only
      split
      · refine (costs_forEach _ (k := 0) fun a => ?_).bind (fun _ => Costs.pure _ 0) le_rfl
        exact (costs_forM (k := 0) (fun b => (costs_ideal _ _ le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl) _).bind (b := 0)
          (fun _ => (costs_ideal _ _ le_rfl).bind (fun _ => (costs_ideal _ _ le_rfl).map) le_rfl) (by omega)
      · exact (costs_inner ..).map
    all_goals exact (costs_inner ..).map
theorem costs_both {P : F.MailHearer C C' α} {n} (h : Costs (Sum.elim onTurns fun _ => 0) P n) : Costs onMoves (translateHeard N X (throughHeard X P)) n := by
  have step (c s) : Costs onTurns (throughMove X c s) (onTurns c) := by
    have sim {β : Type} (x : (F.setting C C').Acts β) : Costs (onTurns (F := F))
        (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))) 0 := by
      refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x 0)
      exact fun z => Costs.call (le_refl 0)
    rcases c with z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | z | k | _ | _ | _
    all_goals simp only [throughMove]
    any_goals exact Costs.map (Costs.call le_rfl)
    · refine Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
      obtain _ | ⟨rid, n⟩ := a
      exacts [trivial, (sim _).map]
    all_goals exact sim _
  have mid : Costs (Sum.elim onTurns fun _ => 0) (throughHeard X P) n := by
    refine Costs.map (Costs.serve ?_ h _)
    rintro (c | y) s
    exacts [Costs.via (fun z => Costs.call le_rfl) (step c s), Costs.map (Costs.call le_rfl)]
  refine Costs.map (costs_aside _ (Costs.serve ?_ mid _))
  rintro ((z | x) | y) s
  exacts [Costs.map (Costs.call le_rfl), costs_move N X x s, trivial]
end Priced
open Priced

theorem heardCounts : HeardCounts := fun p F C C' X N P h l c hP key => by
  refine costs_forger N (costs_wire N (costs_moving _ (A := feigning _) fun w _ => costs_both N X
    ((((Costs.of_calls (hP w).1).add ((Costs.of_calls (hP w).2.1).times 12)).add ((Costs.of_calls (hP w).2.2).times F.most)).mono
      (by rintro ((z | z | _ | _ | _ | _ | _ | _ | _) | _) <;> simp [onTurns]) le_rfl))) key

end MoulinCores.Run
