import OutsideTables.Work.Statement
import OutsideTables.Proof.Ideal.Counts
import OutsideTables.Proof.Wire.Calls
import OutsideTables.Proof.Engine.Runs.Calls

/-! # The calls of the forger, counted by requests -/
noncomputable section
namespace OutsideTables.Work
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Run Run.Frame Wire.Tally
open MoulinCores (Costs costs_iff)
open MoulinTables.Counted (costs_simHost)
variable {p : Profile} {α : Type} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}

/-- The prices of calls, layer by layer. -/
def onAsk : Bytes ⊕ Ask p → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.complete ..) => 32 | _ => 0
def onCall : Bytes ⊕ Call p → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.list ..) | .inr (.mask ..) => 34 | _ => 0
def onMove {R : Rings p} : Bytes ⊕ Move R → ℕ | .inl _ => 1 | .inr (.hand ..) => p.most * 16 | .inr x => 68 * (Asks x).toNat
theorem costs_adapt (x : Bytes ⊕ Ask p) (s) : Costs MoulinTables.Counted.price (adapt x s) (onAsk x) := by
  rcases x with x | x
  · exact (Costs.call le_rfl).map
  cases x with
  | plus e l i =>
    simp only [adapt]
    split
    · exact Costs.ite (Costs.map (Costs.call le_rfl)) (Costs.sample _ _).map
    · exact (Costs.sample _ _).map
  | complete l D named =>
    refine (Costs.sample _ 0).bind (b := 32) (fun u => Costs.ite trivial ?_) le_rfl
    exact Costs.bind (a := 0) (b := 32) (Costs.call le_rfl) (fun _ => (Costs.call le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
  | _ => exact Costs.map (Costs.call le_rfl)
theorem costs_book (gate : Prop) (x : Call p) (B : Book p) : Costs onAsk (Book.step C Cs cap gate x B) (onCall (.inr x)) := by
  unfold Book.step
  split
  swap
  · split
    · exact Costs.ite trivial (Costs.map (Costs.call le_rfl))
    · trivial
  cases x with
  | nonce | kit => exact Costs.ite trivial (Costs.map (Costs.call le_rfl))
  | commit => exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  | plus => exact Costs.map (Costs.call le_rfl)
  | list => exact Costs.ite (Costs.ite (Costs.map (Costs.call (by simp [onAsk, onCall]))) trivial) trivial
  | mask l m i =>
    simp only [Book.act]
    refine elim trivial fun o => ?_
    split
    · refine Costs.ite (last (Ideal.costs_pick (j := 1) (a := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) ..) fun π => ?_) trivial
      split
      · trivial
      · exact elim trivial fun r => Costs.ite (Costs.map (Costs.call le_rfl)) trivial
    · trivial
  | ask m i => exact elim trivial fun r => elim trivial fun y => Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  | _ => trivial
theorem costs_forger {A : Adversary p (Bytes × Sig)} {n} (hA : Costs onCall A n) (k : Public) : Costs (fun _ => 1) (forger C Cs cap A k) n := by
  have one : Costs onAsk (around C Cs cap A) n := by
    refine Costs.serve ?_ hA _
    rintro (x | x) B
    exacts [(Costs.call le_rfl).map, costs_book _ x B]
  exact (Costs.serve (costs_simHost k) (Costs.serve costs_adapt one _).map _).map

section Wire
variable {R : Rings p} {C' : Finset p.Helper}
theorem costs_both (x : Call p) (W : Desk R) : Costs (Sum.elim onCall fun _ => 0) (both C Cs cap x W) (onCall (.inr x) + price 1 0 x) := by
  refine Costs.bind (Costs.call le_rfl) (fun r => Costs.map (Costs.via ?_ (costs_step C Cs cap (c := fun | .inl _ => 1 | _ => 0)
    (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun y _ => rfl) _ x _))) le_rfl
  rintro (z | z)
  · exact Costs.call le_rfl
  · cases z <;> cases x <;> first | trivial | exact Costs.call le_rfl
theorem costs_relaying (x : Call p) (e) (W : Desk R) (M : Notes R) :
    Costs (Sum.elim onCall fun _ => 0) (relaying C Cs cap x e W M) (onCall (.inr x) + price 1 0 x) :=
  last (costs_both x W) fun _ => elim trivial fun _ => last (costs_fake C Cs _ _ (fun W => (costs_both (.ask ..) W).map) ..) fun _ => trivial
theorem costs_relay (x : Move R) (s : Desk R × Notes R) : Costs (Sum.elim onCall fun _ => 0) (relay C C' Cs cap x s) (onMove (.inr x)) := by
  obtain ⟨W, M⟩ := s
  have t (ok) (x no : Call p) (g) (hx : onCall (.inr x) + price 1 0 x = 0) (hn : onCall (.inr no) + price 1 0 no = 0) :
      Costs (Sum.elim onCall fun _ => 0) (tested C Cs cap ok x no g W) 0 := Costs.ite ((costs_both x W).le hx.le).map ((costs_both no W).le hn.le).map
  cases x with
  | oracle z => exact (costs_read ..).map
  | key => exact (costs_both .key W).map
  | enrol => exact Costs.ite (costs_rowsOf ..).map trivial
  | hand a b ν =>
    refine elim trivial fun x => ?_
    split
    · rename_i h
      refine last ((foldlM (a := 16) (fun s i => (costs_both _ _).map) _ _).le ?_) fun _ => Costs.ite (costs_handing ..).map trivial
      rw [List.length_range]; exact Nat.mul_le_mul_right _ h.2.2.1.2.1
    · trivial
  | take => exact first (elim trivial fun _ => Costs.map (each0 fun _ => by exact Costs.ite trivial (costs_mine _))) fun _ => (t _ _ _ _ rfl rfl).map
  | seeds => exact first (elim trivial fun _ => costs_reads ..) fun _ => (t _ _ _ _ rfl rfl).map
  | answer => exact (costs_relaying ..).map
  | «show» => exact first (elim trivial fun _ => Costs.map (each0 fun _ => by exact costs_read ..)) fun _ => (t _ _ _ _ rfl rfl).map
  | call x =>
    cases x
    case commit => simp only [Wire.relay]; rw [if_neg (by simp [Wire.Plain])]; trivial
    all_goals first
      | exact (costs_relaying ..).le (by simp [onCall, onMove, price, Asks])
      | exact Costs.ite ((costs_relaying ..).le (by simp [onCall, onMove, price, Asks])) trivial
theorem costs_wire {P' : Player R α} {n} (h : Costs onMove P' n) : Costs onCall (Wire.translate C C' Cs cap P') n := by
  refine Costs.map (Tally.aside _ (Costs.serve ?_ h _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_relay x s]
theorem costs_moving (μ) {P' : Player R α} {n} (h : Costs onMove P' n) : Costs onMove (moving μ P') n := by
  refine Costs.via (fun x => ?_) h
  split
  exacts [first (Costs.sample _ 0) fun _ => Costs.call le_rfl, Costs.call le_rfl]
end Wire

variable {F : Frame p} {C' : Sets p.Helper p.h} (X : F.Rules C C')
def onTurn {Z : Type} : Bytes ⊕ F.Turn C C' Z → ℕ | .inl _ => 1 | .inr (.hand ..) => p.most * 16 | .inr (.late x) => 68 * (Asks x).toNat | _ => 0
theorem costs_through {P : F.MailPlayer C C' α} {n} (h : Costs onTurn P n) : Costs onTurn (through X P) n := by
  have sim {β : Type} (x : (F.setting C C').Acts β) : Costs (onTurn (F := F) (C := C) (C' := C'))
      (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') ℕ (Adv.Ans (F.setting C C')))) (.inr (.engine z))) 0 := by
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x 0)
    exact fun z => Costs.call (le_refl 0)
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | x | z | _ | _ | _) s
  case inr.start =>
    refine first (Costs.call le_rfl) fun a => ?_
    obtain _ | ⟨rid, n⟩ := a
    · trivial
    · exact first (Costs.call le_rfl) fun _ => (sim ..).map
  all_goals first | exact sim .. | exact Costs.map (Costs.call le_rfl)
theorem costs_runs {P : F.RunPlayer C C' α} {n} (h : Costs onTurn P n) : Costs onMove (Frame.translate X P) n := by
  have ideal (x : OutsideTables.Call p) (e : Asks (R := F.R) (.call x) = false) : Costs (Sum.elim onMove fun _ => 0) (ideal' (F := F) (C := C) (C' := C') x) 0 :=
    Costs.map (Costs.call (by simp [onMove, e]))
  have inner {β : Type} (x : Prog (F.setting C C').Hash (Hash.Ans _) β) : Costs (Sum.elim onMove fun _ => 0) (Frame.inner (F := F) (C := C) (C' := C') x) 0 := by
    unfold Frame.inner
    refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x 0)
    exact fun z => Costs.call (le_refl 0)
  have touch (s : F.Copy C C') (rid) : Costs (Sum.elim onMove fun _ => 0) (s.touch rid) 0 :=
    Costs.ite trivial (first (each0 fun _ => (ideal _ rfl).map) fun _ => first (each0 fun _ => (ideal _ rfl).map) fun _ =>
      first (Costs.sample _ 0) fun _ => first (Costs.sample _ 0) fun _ => trivial)
  refine Costs.map (Tally.aside _ (Costs.serve ?_ h _))
  rintro (z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | x | z) s
  · exact Costs.map (Costs.call le_rfl)
  all_goals simp only [Copy.move, onTurn]
  · exact first (Costs.call le_rfl) fun _ => trivial
  · trivial
  · exact Costs.ite (touch ..).map trivial
  · exact Costs.ite trivial (inner _).map
  · refine Costs.ite (first (inner _) fun r => ?_) trivial
    split
    exacts [first (ideal _ rfl) fun _ => (touch ..).map, trivial]
  · split
    exacts [Costs.map (Costs.call le_rfl), trivial]
  · exact Costs.ite trivial (first (inner _) fun _ => first (ideal _ rfl) fun _ => (ideal _ rfl).map)
  · cases x
    case hand => split; exacts [False.elim ‹_›, trivial]
    all_goals exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (inner _).map
attribute [local irreducible] Costs Law.Calls in
theorem requestCalls : RequestCalls := fun p _ _ _ _ X _ μ _ _ _ _ c k => costs_iff.1 (costs_forger (costs_wire (costs_moving μ
  ((Costs.sample _ 0).bind (fun w => costs_runs X (costs_through X ((((costs_iff.2 (c w).1).add ((costs_iff.2 (c w).2.1).times 68)).add
    ((costs_iff.2 (c w).2.2).times (16 * p.most))).mono (by rintro (z | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [onTurn, mul_comm]) le_rfl))) (zero_add _).le))) k)

end OutsideTables.Work
