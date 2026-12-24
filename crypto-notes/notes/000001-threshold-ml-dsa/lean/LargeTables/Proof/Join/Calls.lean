import LargeTables.Proof.Join.Steps
import LargeTables.Proof.Signer.Counts

/-! # The counts of the second translator -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (costs_each costs_mapM)
open MoulinTables (Item Shares)
namespace Calls

theorem costs_forM {Q γ : Type} {R : Q → Type} {c : Q → ℕ} {a : ℕ} {f : γ → Prog Q R Unit} (l : List γ) (h : ∀ i, Costs c (f i) a) :
    Costs c (l.forM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.forM_eq_forM, List.forM_cons]; exact (h x).bind (fun _ => ih) (by simp [Nat.succ_mul, add_comm])

section Zero
variable {Q α β : Type} {R : Q → Type} {c : Q → ℕ}
theorem bind0 {x : Prog Q R α} {f : α → Prog Q R β} (h : Costs c x 0) (hf : ∀ a, Costs c (f a) 0) : Costs c (x >>= f) 0 := h.bind hf le_rfl
theorem end0 {x : Prog Q R α} {f : α → β} (h : Costs c x 0) : Costs c (x >>= fun a => pure (f a)) 0 := bind0 h fun _ => trivial
theorem each0 {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Costs c (f i) 0) : Costs c (each n f) 0 := (costs_each h).le (by simp)
theorem mapM0 {f : β → Prog Q R α} (l : List β) (h : ∀ i, Costs c (f i) 0) : Costs c (l.mapM f) 0 := (costs_mapM h l).le (by simp)
theorem ite0 {P : Prop} {_ : Decidable P} {x : Prog Q R α} {a : α} (h : Costs c x 0) : Costs c (if P then x else pure a) 0 := Costs.ite h trivial
theorem else0 {P : Prop} {_ : Decidable P} {x : Prog Q R α} {a : α} (h : Costs c x 0) : Costs c (if P then pure a else x) 0 := Costs.ite trivial h
end Zero

section Messages
variable {p : Profile} {R : Wire.Rings p} {X : Type} {Y : X → Type} {c : X ⊕ Wire.Table R → ℕ} (hc : ∀ z, c (.inr z) = 0)
include hc
theorem look0 (z : Wire.Table R) : Costs c (Wire.look z : Wire.With R X Y _) 0 := Costs.call (hc z).le
theorem keyed0 (j l) : Costs c (Wire.keyed j l : Wire.With R X Y _) 0 := by
  cases l
  case number => exact (look0 hc _).map
  case release => exact each0 fun _ => bind0 (look0 hc _) fun _ => end0 (look0 hc _)
  all_goals trivial
theorem chain0 (v i j) : Costs c (Wire.chain v i j : Wire.With R X Y _) 0 := bind0 (look0 hc _) fun _ => end0 (mapM0 _ fun _ => look0 hc _)
theorem bodies0 (j l) : Costs c (Wire.bodies j l : Wire.With R X Y _) 0 := by
  cases l
  case release =>
    refine Costs.map (each0 fun _ => ite0 (bind0 (chain0 hc _ _ _) fun _ => ?_))
    exact look0 hc _
  all_goals trivial
theorem macs0 (C v j y) : Costs c (Wire.macs C v j y : Wire.With R X Y _) 0 := each0 fun _ => ite0 (look0 hc _)
theorem shut0 (C) (m : Wire.Mine R) (j chals l) : Costs c (m.shut C j chals l : Wire.With R X Y _) 0 := by
  cases l
  case number => exact bind0 (macs0 hc _ _ _ _) fun _ => bind0 (look0 hc _) fun _ => end0 (look0 hc _)
  case release => exact each0 fun _ => ite0 (bind0 (look0 hc _) fun _ => end0 (look0 hc _))
  all_goals trivial
theorem send0 (C) (m : Wire.Mine R) (j chals A y l) : Costs c (m.send C j chals A y l : Wire.With R X Y _) 0 :=
  bind0 (look0 hc _) fun _ => bind0 (keyed0 hc _ _) fun _ => bind0 (shut0 hc _ _ _ _ _) fun _ => end0 (bodies0 hc _ _)
theorem holds0 (π : Wire.Proof R) (C v g y) : Costs c (π.holds C v g y : Wire.With R X Y _) 0 := end0 (each0 fun _ => ite0 (look0 hc _))
theorem move0 (W : Wire.Desk R) (C Q hashed ν) (h : W.book.key = none) (x : Wire.Move R) : Costs c (W.move C Q hashed ν x : Wire.With R X Y _) 0 := by
  have booked (x : Call p) (hx : x ≠ .key) : W.booked C Q hashed x = (pure (x.refuse, W) : Wire.With R X Y _) := by
    simp only [Wire.Desk.booked, Book.step, h]
    cases x <;> first | exact (hx rfl).elim | rfl
  cases x with
  | hash z => exact (look0 hc _).map
  | commit j a => exact ite0 (bind0 (Costs.sample _ 0) fun _ => (send0 hc ..).map)
  | release j n d k π =>
    refine Signer.Counting.elim_of (P := (Costs c · 0)) trivial fun o => ?_
    dsimp only
    split_ifs
    · exact bind0 (holds0 hc ..) fun _ => ite0 (send0 hc ..).map
    · exact bind0 trivial fun _ => ite0 (send0 hc ..).map
  | «show» j n i k => exact Signer.Counting.elim_of (P := (Costs c · 0)) trivial fun _ => end0 (look0 hc _)
  | late x =>
    cases x
    case plus κ l i => simp only [Wire.Desk.move]; rw [booked (.plus κ l i) nofun]; trivial
    case list j l => simp only [Wire.Desk.move]; rw [booked (.list j l) nofun]; exact bind0 trivial fun _ => ite0 (send0 hc ..).map
    case number j n t =>
      simp only [Wire.Desk.move]; rw [booked (.number j n t) nofun]
      exact bind0 trivial fun _ => Signer.Counting.elim_of (P := (Costs c · 0)) trivial fun _ => (send0 hc ..).map
    all_goals trivial
end Messages

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules)
section Turn
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B)
/-- One for a call of H. -/
def onH : ((Q ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → ℕ | .inl (.inl (.inr _)) => 1 | _ => 0
theorem port0 {α : Type} (x : Prog Q A α) : Costs onH (port (F := F) x) 0 := by
  unfold port; refine Costs.via (c := fun _ => 0) (fun _ => ?_) (Costs.zero x 0); exact Costs.call (Nat.le_refl 0)
theorem keys0 (z : F.Table) : Costs onH (look (Q := Q) (A := A) z) 0 := Costs.call le_rfl
theorem list0 (s : F.Home) (j l o₁ o₂ y) : Costs onH (s.list (Q := Q) (A := A) C j l o₁ o₂ y) 0 :=
  end0 (each0 fun _ => ite0 (keys0 _))
theorem turn0 (dealt M own last ν) (x : F.Turn Z) (s : F.Home) (h : (∃ y, x = .move y) → s.desk.book.key = none) :
    Costs onH (turn C C' N E dealt M own last ν x s) 0 := by
  cases x with
  | key | matrix => trivial
  | share y r =>
    simp only [turn]; split
    · exact ite0 (end0 ((costs_forM (a := 0) _ fun _ => port0 _).le (by simp)))
    · trivial
  | draw j => exact (port0 _).map
  | start j x =>
    simp only [turn]; split
    · refine else0 ?_
      split_ifs
      · exact bind0 (Costs.sample _ 0) fun _ => end0 (port0 _)
      · exact bind0 trivial fun _ => end0 (port0 _)
    · trivial
  | collect j n =>
    refine Signer.Counting.elim_of (P := (Costs onH · 0)) trivial fun o => bind0 (port0 _) fun r => ?_
    split
    exacts [list0 C .., bind0 (keys0 _) fun _ => list0 C .., trivial, trivial]
  | take j a y =>
    simp only [turn]; split
    · refine bind0 (each0 fun _ => ite0 (keys0 _)) fun _ => ?_
      exact else0 (else0 (Costs.ite (ite0 (list0 C ..)) (ite0 (list0 C ..))))
    · trivial
  | weights g => exact (keys0 _).map
  | engine z => exact (port0 _).map
  | move x =>
    have m := (move0 (c := onH (F := F) (Q := Q)) (fun _ => rfl) s.desk C N (hashed (A := A)) ν (h ⟨_, rfl⟩) x).map
      (f := fun r => (r.1, { s with desk := r.2 }))
    cases x with
    | late y => cases y <;> first | exact m | exact (Costs.sample _ 0).map
    | _ => exact m
end Turn

variable {c : (Bytes ⊕ Wire.Turn F.rings) ⊕ F.setting.Hash ⊕ F.Table ⊕ Wire.Table F.rings → ℕ} (hc : ∀ z, c (.inr z) = 0) (h1 : ∀ z, c z ≤ 1)
include hc h1 in
theorem played0 (dealer k) (x : F.Turn F.setting.Adv) (s) (h : (∃ y, x = .move y) → s.1.desk.book.key = none) : Costs c (played C C' N X dealer k x s) 0 := by
  refine (Costs.serve (c := onH) (fun z t => ?_) (turn0 C C' N _ _ _ _ _ _ x s.1 h) _).map
  have own {α : Type} (x : F.setting.Code α) : Costs c (x.via fun z => call (R := Two (Two (fun _ => Out) Wire.Turn.Reply)
      (Two (Hash.Ans _) (Two Table.Val Wire.Table.Val))) (.inr (.inl z))) 0 := Costs.via (c := fun _ => 0) (fun _ => Costs.call (hc _).le) (Costs.zero x 0)
  rcases z with ((z | z) | z) | z
  · rcases z with z | z
    · exact own _
    · cases z with
      | pass => exact bind0 (own _) fun r => by split <;> trivial
      | _ => exact own _
  · exact (Costs.call (h1 _)).map
  · exact (Costs.call (hc _).le).map
  · exact (Costs.call (hc _).le).map
theorem items_le (g : F.Dg) (o : F.Order) : (o.items g).length ≤ 2 * F.most := by
  cases o with
  | attempts k n =>
    rw [Order.items, List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    generalize e : List.length _ = t
    have : t ≤ F.most := e ▸ (List.length_filter_le _ _).trans_eq List.length_finRange
    omega
  | kits k n =>
    rw [Order.items, List.length_map]
    generalize e : List.length _ = t
    have : t ≤ F.most := e ▸ (List.length_filter_le _ _).trans_eq List.length_finRange
    omega
  | _ => exact Nat.zero_le _
theorem name_inj (g : F.Dg) {a b : F.Index} (h : F.name g a = F.name g b) : a = b := Fin.ext (by simpa [Frame.name] using h)
theorem filter_le (g : F.Dg) (o : F.Order) (a : F.Index) :
    ((o.items g).filter fun z => z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]).length ≤ 2 := by
  have nd (n : ℕ) : ((List.finRange F.most).filter (·.val < n)).Nodup := (List.nodup_finRange _).filter _
  have sub {l : List Item} (d : l.Nodup) {x y : Item} (h : ∀ z ∈ l, z = x ∨ z = y) : l.length ≤ 2 :=
    (List.Subperm.length_le (List.subperm_of_subset d (l₂ := [x, y]) fun z hz => by simpa using h z hz))
  cases o with
  | attempts k n =>
    refine sub (x := .attempt (F.name g a)) (y := .coin (F.name g a)) (List.Nodup.filter _ ?_) fun z hz => ?_
    · rw [Order.items, List.nodup_flatMap]
      refine ⟨fun _ _ => by simp, (nd n).imp fun {x y} e => ?_⟩
      have : F.name g x ≠ F.name g y := fun h => e (name_inj g h)
      simp [Function.onFun, List.disjoint_left, this]
    · simp only [Order.items, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hz
      obtain ⟨⟨_, _, rfl | rfl⟩, h⟩ := hz <;> simp_all
  | kits k n =>
    refine sub (x := .kit (F.name g a)) (y := .kit (F.name g a)) (List.Nodup.filter _ ?_) fun z hz => ?_
    · exact (nd n).map fun x y e => name_inj g (by simpa using e)
    · simp only [Order.items, List.mem_filter, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hz
      obtain ⟨⟨_, _, rfl⟩, h⟩ := hz; simp_all
  | _ => exact Nat.zero_le _

/-- The cost of a turn: a for a call of Hash, b for a collected result, 0 for a turn of the engine, and d for any other turn. -/
def price {Z : Type} (a b d : ℕ) : F.Turn Z → ℕ | .move (.hash _) => a | .collect .. => b | .engine _ => 0 | _ => d
include hc h1 in
theorem relayed_costs (dealer k) {a u : ℕ} (ha : ∀ z, c (.inl (.inr (.move (.hash z)))) ≤ a) (hu : ∀ x, (∀ z, x ≠ .move (.hash z)) → c (.inl (.inr x)) ≤ u)
    (x : F.Turn F.setting.Adv) (s) : Costs c (relayed C C' N X dealer k x s) (price a (4 * F.most * u) u x) := by
  have pl (x : F.Turn F.setting.Adv) (h : (∃ y, x = .move y) → s.1.desk.book.key = none) := played0 C C' N X hc h1 dealer k x s h
  have wi (x : Wire.Turn F.rings) (h : ∀ z, x ≠ .move (.hash z)) : Costs c (wired x) u := Costs.call (hu x h)
  cases x with
  | key => trivial
  | share y r => exact Costs.bind (a := u) (Costs.ite (wi (.share y) (by simp)) (Costs.pure _ _)) (fun _ => pl _ (by simp)) le_rfl
  | collect j i =>
    refine Costs.bind (a := 4 * F.most * u) ?_ (fun _ => pl _ (by simp)) le_rfl
    split
    · rename_i o g _ _ _ _
      refine (costs_forM _ fun _ => wi _ (by simp)).bind (b := F.most * (2 * u)) (fun _ => ?_) (by have := items_le g o; nlinarith)
      refine (costs_forM (a := 2 * u) _ fun a => (costs_forM _ fun _ => wi _ (by simp)).le (Nat.mul_le_mul_right _ ?_)).le (by simp)
      exact filter_le g o a
    · trivial
  | take j y z =>
    refine (pl _ (by simp)).bind (b := u) (fun r => Costs.bind (a := u) (b := 0) ?_ (fun _ => trivial) le_rfl) (by simp [price])
    split
    exacts [wi _ (by simp), trivial]
  | move x =>
    have other (x : Wire.Move F.rings) (h : ∀ z, x ≠ .hash z) : Costs c (if s.1.desk.book.key = none then played C C' N X dealer k (.move x) s
        else (·, s) <$> wired (.move x)) u := by
      split_ifs with e
      exacts [(pl _ fun _ => e).le (Nat.zero_le _), (wi _ fun z e => h z (by cases e; rfl)).map]
    cases x with
    | hash z => exact (Costs.call (ha z)).map
    | late y => cases y <;> first | exact other _ (by simp) | exact (wi _ (by simp)).map
    | _ => exact other _ (by simp)
  | engine z => exact pl _ (by simp)
  | _ => exact (pl _ (by simp)).le (Nat.zero_le _)
theorem toWire_costs (dealer) (P : F.Runner) (o : Bytes ⊕ Wire.Turn F.rings → Bool) {e a u t : ℕ} (he : ∀ z, (o (.inl z)).toNat ≤ e)
    (ha : ∀ z, (o (.inr (.move (.hash z)))).toNat ≤ a) (hu : ∀ x, (∀ z, x ≠ .move (.hash z)) → (o (.inr x)).toNat ≤ u)
    (hP : Costs (Sum.elim (fun _ => e) (price a (4 * F.most * u) u)) P t) : Law.Calls o (toWire C C' N X dealer P) (u + t) := by
  refine costs_iff.1 (Costs.map (Costs.map (Costs.serve (c := Sum.elim (fun z => (o z).toNat) fun _ => 0) (fun z T => ?_) ?_ _)))
  · rcases z with z | z
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      exacts [trivial, (Costs.sample _ _).map]
  · refine Costs.bind (Costs.call (hu .key (by simp))) (fun k => Costs.serve (fun z s => ?_) hP _) le_rfl
    rcases z with z | z
    · refine Costs.map (Costs.call ?_); exact he z
    · exact relayed_costs C C' N X (fun _ => rfl) (by rintro (z | z); exacts [Bool.toNat_le _, Nat.zero_le _]) dealer k ha hu z s
end Calls
open Calls

theorem wireCalls : WireCalls := by
  intro p F X C C' N dealer P h h' n m ⟨c₁, c₂, c₃, c₄⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using toWire_costs C C' N X dealer P Sum.isLeft (e := 1) (a := 0) (u := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl)
      ((costs_iff.2 c₁).mono (by rintro (z | z); exacts [le_rfl, by unfold price; simp only [Sum.elim_inr]; split <;> simp]) le_rfl)
  · rw [← zero_add h']
    exact toWire_costs C C' N X dealer P _ (e := 0) (a := 1) (u := 0) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun x hx => by split <;> simp_all) ((costs_iff.2 c₂).mono (by
        rintro (z | z); exacts [le_rfl, by unfold price; simp only [Sum.elim_inr]; split <;> simp]) le_rfl)
  · rw [Frame.moves, add_comm]
    exact toWire_costs C C' N X dealer P _ (e := 0) (a := 0) (u := 1) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) (((costs_iff.2 c₄).add ((costs_iff.2 c₃).times (4 * F.most))).mono (by
        rintro (z | z); exacts [Nat.zero_le _, by unfold price; simp only [Sum.elim_inr]; split <;> simp_all]) le_rfl)

end LargeTables.Run
