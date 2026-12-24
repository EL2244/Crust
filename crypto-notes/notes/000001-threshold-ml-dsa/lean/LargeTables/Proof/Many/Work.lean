import LargeTables.Statement.Programs.Ends
import LargeTables.Proof.Many.Counts
import LargeTables.Proof.Wire.Counts
import LargeTables.Proof.Signer.Sampled.Games
import LargeTables.Proof.Join.Rules

/-! # The calls of the hash that the forger makes -/
noncomputable section
namespace LargeTables.Run.Work
open Common Common.KeyOnly Finset Function Classical LargeTables.Setting Frame Calls Several
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (Short serve_kept act_kept leaves_map costs_simHost elim_of)
open MoulinTables.Run.Local (leaves_map')
attribute [local irreducible] Common.each

variable {p : Profile} {α : Type} (C C' : Finset p.Party) (Q : ℕ)
/-- One for a call of the hash, and 544 for Commit, List and Number. -/
def onSteps : Bytes ⊕ Call p → ℕ | .inl _ => 1 | .inr (.commit ..) | .inr (.list ..) | .inr (.number ..) => 544 | _ => 0
def onMove {R : Wire.Rings p} : Wire.Move R → ℕ | .commit .. | .late (.list ..) | .late (.number ..) => 544 | _ => 0
def onWire {R : Wire.Rings p} : Bytes ⊕ Wire.Turn R → ℕ | .inl _ => 1 | .inr (.move x) => onMove x | _ => 0
def onTurn {F : Frame p} {Z : Type} : Bytes ⊕ F.Turn Z → ℕ | .inl _ => 1 | .inr (.move x) => onMove x | _ => 0

theorem act_work (k : Public) (x : Call p) {B : Book p} (i : Short B) : Costs Signer.Counting.price (B.act C Q k x) (onSteps (.inr x)) := by
  have all := (act_kept (C := C) (Q := Q) (c := Signer.Counting.price) (j := 1) (a := 0) (b := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun x => by cases x <;> simp [Signer.Counting.price]) le_rfl k x i).1
  cases x with
  | commit | list | number => exact all
  | nonce | kit | coin => exact Costs.ite trivial (Costs.map (Costs.call le_rfl))
  | plus => exact Costs.map (Costs.call le_rfl)
  | ask n =>
    simp only [Book.act]
    refine elim_of (P := (Costs Signer.Counting.price · 0)) trivial fun r => ?_
    split
    · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
    · trivial
  | _ => trivial
theorem forger_work {A : Adversary p (Bytes × Sig)} {n : ℕ} (h : Costs onSteps A n) (k : Public) : Law.Calls (fun _ => true) (forger C Q A k) n := by
  have one : Costs Signer.Counting.price (around C Q A) n := by
    refine serve_kept (I := Short) ?_ h _ fun _ _ _ e => nomatch e
    rintro (x | x) B i
    · exact ⟨(Costs.call le_rfl).map, leaves_map fun _ => i⟩
    · refine ⟨?_, (step_kept C Q 0 x i).2⟩
      show Costs _ (Book.step C Q x B) _
      unfold Book.step
      split
      · exact act_work C Q _ x i
      · split
        · exact Costs.ite trivial (Costs.map (Costs.call le_rfl))
        · trivial
  exact costs_iff.1 (Costs.serve (costs_simHost k) one.map _).map
theorem moving_work (μ) {A : Adversary p α} {n : ℕ} (h : Costs onSteps A n) : Costs onSteps (moving μ A) n := by
  rw [Signer.Sampling.moving_eq]
  refine Costs.via (fun x => ?_) h
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | commit a s => exact fun _ _ => Costs.call le_rfl
    | _ => exact Costs.call le_rfl

section Messages
open Wire Wire.Counts
open MoulinTables.Wire.Ends (costs_foldlM)
variable {R : Rings p}
theorem move_work (M : Notes R) (x : Move R) : Costs (Sum.elim onSteps fun _ => 0) (M.move C Q C' x) (onMove x) := by
  have all := costs_move C C' Q (c := onSteps) (w := 544) (a := 0) (n := 544) (fun x => by cases x <;> simp [onSteps]) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
    le_rfl (by omega) M x
  have ps (x) (h : onSteps (.inr x) = 0) : Costs (Sum.elim onSteps fun _ => 0) (pass (R := R) x) 0 := Costs.call h.le
  cases x with
  | hash | commit => exact all
  | release j k D m π =>
    simp only [Notes.move]
    cases M.desk.book.next j k D m with
    | none => trivial
    | some o =>
      simp only [Option.elim_some]
      refine Costs.ite (seq0 ?_ fun ok => ?_) (seq0 trivial fun ok => ?_)
      · cases M.opened (numbered o.view) with
        | none => trivial
        | some y => exact Costs.map (costs_holds C π _ _ _)
      all_goals
        refine Costs.ite (seq0 (ps _ rfl) fun _ => seq0 (each0 fun _ => Costs.ite (ps _ rfl) trivial) fun z =>
            seq0 (Costs.sample _ 0) fun u => seq0 (each0 fun i => ?_) fun _ => seq0 (costs_fake C _ _ _ _ _) fun _ => Costs.map ?_) trivial
        · split
          · exact Costs.map (costs_keys C _ _ _ _)
          · exact Costs.map (costs_keys C _ _ _ _)
          · trivial
        · refine Costs.le (costs_foldlM (a := 0) (fun _ i => ?_) _ _) (by simp [onMove])
          cases (z i).join with
          | none => trivial
          | some y => exact costs_unlock C C' _ _ _ _
  | «show» j k i y =>
    simp only [Notes.move]
    cases M.desk.shown j k i with
    | none => trivial
    | some v => exact seq0 (costs_look _) fun _ => Costs.ite (ps _ rfl).map trivial
  | late x =>
    cases x with
    | list | number => exact all
    | take j b y => exact Costs.ite (ps _ rfl).map trivial
    | plus | close | spend | restart => exact (ps _ rfl).map
    | _ => trivial
theorem translate_work {A : Player R α} {n : ℕ} (h : Costs onWire A n) : Costs onSteps (translate C Q C' A) n := by
  refine Costs.map (costs_aside (Costs.serve ?_ h _))
  rintro (z | x) M
  · exact Costs.map (Costs.call le_rfl)
  · cases x with
    | key => exact Costs.map (Costs.call le_rfl)
    | share y => trivial
    | make y => cases y <;> exact Costs.map (Costs.call le_rfl)
    | hold j y => exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
    | move x => exact move_work C C' Q M x
end Messages

variable {F : Frame p} (X : F.Rules)
theorem relayed_work (dealer k) (x : F.Turn F.setting.Adv) (s) :
    Costs (Sum.elim onWire fun _ => 0) (relayed C C' Q X dealer k x s) (onTurn (.inr x)) := by
  have pl (x : F.Turn F.setting.Adv) (h : (∃ y, x = .move y) → s.1.desk.book.key = none) : Costs (Sum.elim onWire fun _ => 0) (played C C' Q X dealer k x s) 0 :=
    costs_off (c₁ := fun _ => 0) (fun _ e => by omega)
      (played0 C C' Q X (c := fun z => min (Sum.elim onWire (fun _ => 0) z) 1) (fun _ => rfl) (fun _ => min_le_right ..) dealer k x s h) (Costs.zero _ 0)
  have wi (x : Wire.Turn F.rings) : Costs (Sum.elim onWire fun _ => 0) (wired x) (onWire (.inr x)) := Costs.call le_rfl
  cases x with
  | key => trivial
  | share y r => exact bind0 (ite0 (wi (.share y))) fun _ => pl _ (by simp)
  | collect j i =>
    refine bind0 ?_ fun _ => pl _ (by simp)
    split
    · exact bind0 ((costs_forM (a := 0) _ fun _ => wi (.make _)).le (by simp)) fun _ =>
        (costs_forM (a := 0) _ fun a => (costs_forM (a := 0) _ fun _ => wi (.hold ..)).le (by simp)).le (by simp)
    · trivial
  | take j y z =>
    refine bind0 (pl _ (by simp)) fun r => end0 ?_
    split
    exacts [wi (.share _), trivial]
  | move x =>
    have other (x : Wire.Move F.rings) : Costs (Sum.elim onWire fun _ => 0) (if s.1.desk.book.key = none then played C C' Q X dealer k (.move x) s
        else (·, s) <$> wired (.move x)) (onMove x) := by
      split_ifs with e
      exacts [(pl _ fun _ => e).le (Nat.zero_le _), (wi _).map]
    cases x with
    | hash z => exact (wi _).map
    | late y => cases y <;> first | exact other _ | exact (wi _).map
    | _ => exact other _
  | _ => exact pl _ (by simp)
theorem toWire_work (dealer) {P : F.Runner} {n : ℕ} (h : Costs onTurn P n) : Costs onWire (toWire C C' Q X dealer P) n := by
  refine Costs.map (Costs.map (Costs.serve (c := Sum.elim onWire fun _ => 0) (fun z T => ?_) ?_ _))
  · rcases z with z | z
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      exacts [trivial, (Costs.sample _ _).map]
  · refine Costs.bind (a := 0) (Costs.call le_rfl) (fun k => Costs.serve (fun z s => ?_) h _) (by omega)
    rcases z with z | z
    · exact Costs.map (Costs.call le_rfl)
    · exact relayed_work C C' Q X dealer k z s
theorem toRuns_work (J : Setup F X C C') {P : F.Forger} {n : ℕ} (h : Costs onTurn P n) : Costs onTurn (toRuns C C' X P) n := by
  have ok := programsGood p F X C' J.frame J.rules
  have top (x y) (e : X.profile x = some y) : y.prog.height ≤ F.top := Finset.sup_le fun ρ hρ => ((ok x y e).1.checks ρ hρ).2.1
  exact Bridging.costs_relay C C' X top (a := 0) (b := 0) (fun _ => le_rfl) le_rfl (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => ⟨le_rfl, le_rfl⟩) ⟨rfl, rfl, fun _ _ => rfl⟩ (fun _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) h
theorem counted {Z β : Type} {B : Z → Type} {P : F.Player Z β B α} {h w : ℕ} (c₁ : Law.Calls Sum.isLeft P h) (c₂ : P.Asks w) : Costs onTurn P (h + 544 * w) := by
  refine ((costs_iff.2 c₁).add ((costs_iff.2 c₂).times 544)).mono ?_ le_rfl
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | x) | _)
  case inr.move.late => cases x <;> simp [onTurn, onMove]
  all_goals simp [onTurn, onMove]

/-! ## The other runs -/
theorem move_light {R : Wire.Rings p} {Y : Type} {V : Y → Type} {c : Y ⊕ Wire.Table R → ℕ} (hc : ∀ z, c (.inr z) = 0) (W : Wire.Desk R) (hashed ν)
    (x : Wire.Move R) (h : onMove x = 0) (e : ∀ κ l i, x ≠ .late (.plus κ l i)) : Costs c (W.move C Q hashed ν x : Wire.With R Y V _) 0 := by
  cases x with
  | hash z => exact (look0 hc _).map
  | commit => cases h
  | release j n d k π =>
    refine elim_of (P := (Costs c · 0)) trivial fun o => ?_
    dsimp only
    split_ifs
    · exact bind0 (holds0 hc ..) fun _ => ite0 (send0 hc ..).map
    · exact bind0 trivial fun _ => ite0 (send0 hc ..).map
  | «show» j n i k => exact elim_of (P := (Costs c · 0)) trivial fun _ => end0 (look0 hc _)
  | late x =>
    cases x
    case plus => exact (e _ _ _ rfl).elim
    case list | number => cases h
    all_goals trivial
variable {k : ℕ} (ν : MoulinTables.Shares → PMF Pair)
theorem within_work (M : Mat) (r : Fin k) (x : F.Turn F.setting.Adv) (g : F.Home) (i : Short g.desk.book) :
    Costs (innerCost onTurn 1 0 0 0) (within C C' Q F.innerPorts ν M r x g) (onTurn (.inr x)) := by
  have t := (within_kept C C' Q ν (c := onTurn) (j := 1) (a := 0) (dr := 0) (w := 0) M r x g i).1
  cases x with
  | move y =>
    by_cases h : onMove y = 0
    · let e : ((F.Inner ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → ℕ := fun | .inl (.inl z) => innerCost (k := k) onTurn 1 0 0 0 (.inl z) | _ => 0
      refine Costs.le (Costs.via (c := e) ?_ ?_) (Nat.zero_le _)
      · rintro ((z | (_ | _)) | z) <;> exact Costs.call le_rfl
      · by_cases u : ∃ κ l i, y = .late (.plus κ l i)
        · obtain ⟨κ, l, i, rfl⟩ := u
          exact (Costs.sample _ 0).map
        · have m := (move_light C Q (c := e) (fun _ => rfl) g.desk (hashed (F := F) (A := Inner.Ans)) ν y h
            fun κ l i c => u ⟨κ, l, i, c⟩).map (f := fun r => (r.1, { g with desk := r.2 }))
          cases y with
          | late z => cases z <;> first | exact m | exact (u ⟨_, _, _, rfl⟩).elim
          | _ => exact m
    · refine t.le ?_
      rcases y with _ | _ | _ | _ | z
      case late => cases z <;> simp_all [own, onTurn, onMove]
      all_goals simp_all [own, onTurn, onMove]
  | engine z => exact t.le (by cases z <;> simp [own, advCost, onTurn])
  | _ => exact t
theorem against_work (i : Fin k) {P : F.Runners k} {n : ℕ} (h : Costs onTurn P.plain n) : Costs onTurn (against C C' Q X ν i P) n := by
  have b : Bounds (F := F) onTurn 1 0 0 0 := ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩
  refine fun M _ => Costs.map (Costs.map (Costs.serve (c := Sum.elim onTurn fun _ => 0) (fun z T => ?_) ?_ _))
  · rcases z with z | z
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      exacts [trivial, (Costs.sample _ _).map]
  refine serve_kept (I := fun s : F.Homes k × F.setting.Func => ∀ r, Short (s.1.home r).desk.book) ?_ (costs_plain.1 h) _ fun _ _ _ _ e => nomatch e
  rintro (z | ⟨r, x⟩) s hs
  · exact ⟨Costs.map (Costs.call (x := Sum.inl (Sum.inl z)) le_rfl), leaves_map fun _ => hs⟩
  have m := move_all (e := innerCost onTurn 1 0 0 0) (n := onTurn (.inr x)) s.1 hs (fun y h => if r = i ∧ y.Local then
      (·, h) <$> call (R := Two (Two Inner.Ans fun _ => Out) Tagged.Val) (.inl (.inl (.inr y))) else within C C' Q F.innerPorts ν (M r) r y h) r x fun g hg => by
    split_ifs with e
    · refine ⟨(Costs.call ?_).map, leaves_map fun _ => hg⟩
      cases x <;> exact le_rfl
    · exact ⟨within_work C C' Q ν (M r) r x g hg, (within_kept C C' Q ν (c := onTurn) (j := 1) (a := 0) (dr := 0) (w := 0) (M r) r x g hg).2⟩
  exact ⟨(Costs.serve (shadow_costs C C' X b _) m.1 _).map, leaves_map' (leaves_serve m.2 _ _) fun _ h => h⟩

theorem _root_.LargeTables.Run.forgerWork : ForgerWork := by
  intro p F X C C' Q h w key J
  refine ⟨fun dealer P c₁ c₂ => ?_, fun d k P i c₁ c₂ => ?_⟩
  · exact forger_work C Q (moving_work _ (translate_work C C' Q (toWire_work C C' Q X dealer (toRuns_work C C' X J (counted c₁ c₂))))) key
  · have a := toRuns_work C C' X J (P := (·.2) <$> P.plain) (counted c₁ c₂).map
    rw [← allToRuns_plain] at a
    exact forger_work C Q (moving_work _ (translate_work C C' Q (toWire_work C C' Q X false (against_work C C' Q X _ i (costs_of_map a))))) key

end LargeTables.Run.Work
