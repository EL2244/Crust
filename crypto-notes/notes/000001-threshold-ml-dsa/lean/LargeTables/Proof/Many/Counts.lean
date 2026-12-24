import LargeTables.Proof.Many.CountsTurn

/-! # The counts of the adversary against one run -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical LargeTables.Setting Frame Calls
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (Short serve_kept)
open MoulinTables (Shares)
open MoulinTables.Run.Local (leaves_bind leaves_map leaves_map' leaves_seq leaves_ite leaves_via)
namespace Several

section Engine
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile) (a : ℕ)
theorem descend_costs (e : List G.Pub) (r g) : Costs (fun _ => a) (descend e r g) (a * e.length) := by
  induction e generalizing r g with
  | nil => trivial
  | cons x l ih => exact (Costs.call le_rfl).bind (fun _ => ih _ _) (by rw [List.length_cons, Nat.mul_succ, add_comm])
theorem start_costs (i x v s) : Costs (fun _ => a) (user C X (.start i x v) s) a := by
  simp only [user]; split
  · trivial
  · exact Costs.ite (Costs.call le_rfl).map trivial
theorem pass_costs (i n e y z s) : Costs (fun _ => a) (adversary C C' (.pass i n e y z) s) (a * e.length) := by
  simp only [adversary]; split
  · exact Costs.ite ((descend_costs a e _ _).bind (b := 0) (fun _ => else0 (ite0 (Costs.sample _ 0).map)) le_rfl) trivial
  · trivial
end Engine

variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair)
variable (c : Bytes ⊕ F.Turn F.setting.Adv → ℕ) (j a dr w : ℕ)
def advCost : F.setting.Adv → ℕ | .hash _ => a | .pass i n e y z => a * e.length + c (.inr (.engine (.pass i n e y z))) | _ => 0
def innerCost : (F.Inner ⊕ Bytes) ⊕ F.Tagged k → ℕ
  | .inl (.inl (.inl (.inl (.draw _)))) => dr | .inl (.inl (.inl (.inl (.start ..)))) => a | .inl (.inl (.inl (.inl _))) => 0
  | .inl (.inl (.inl (.inr z))) => advCost c a z
  | .inl (.inl (.inr (.start l y))) => 2 * a + c (.inr (.start l y)) | .inl (.inl (.inr x)) => c (.inr x)
  | .inl (.inr _) => j | .inr (.inl (_, .weights _)) => w | .inr _ => 0
def price : Bytes ⊕ F.Turn F.setting.Adv → ℕ
  | .inl _ => j | .inr (.draw _) => dr | .inr (.start l y) => 2 * a + c (.inr (.start l y)) | .inr (.collect l n) => w + c (.inr (.collect l n))
  | .inr (.weights _) => w | .inr (.move (.hash z)) => c (.inr (.move (.hash z))) | .inr (.move x) => 544 * j + c (.inr (.move x))
  | .inr (.engine z) => advCost c a z | x => c x
structure Bounds : Prop where
  hash : ∀ z, c (.inl z) ≤ j
  prime : ∀ z, c (.inr (.engine (.hash z))) ≤ a
  ready : c (.inr (.engine .ready)) = 0
  chosen : ∀ i n, c (.inr (.engine (.chosen i n))) = 0
  draw : ∀ l, c (.inr (.draw l)) ≤ dr
  weights : ∀ g, c (.inr (.weights g)) ≤ w
variable {c j a dr w} (b : Bounds c j a dr w)
include b
theorem shadow_costs (ours) (z : (F.Inner ⊕ Bytes) ⊕ F.Tagged k) (t) :
    Costs (Sum.elim c fun _ => 0) (shadow C C' X ours z t) (innerCost c j a dr w z) := by
  have hand (x : F.Turn F.setting.Adv) : Costs (Sum.elim c fun _ => 0) (handed (k := k) x) (c (.inr x)) := Costs.call le_rfl
  have own {α : Type} {x : F.setting.Code α} {n} (h : Costs (fun _ => a) x n) :
      Costs (Sum.elim c fun _ => 0) (x.via fun z => handed (k := k) (.engine (.hash z))) n := Costs.via (fun z => (hand _).le (b.prime z)) h
  rcases z with (((z | z) | x) | z) | ⟨o, z⟩ | z
  · cases z
    case draw l => exact ((hand _).le (b.draw l)).map
    case start => exact own (start_costs C X.profile a ..)
    all_goals trivial
  · cases z
    case hash z => exact own (Costs.call le_rfl).map
    case ready => exact ((hand _).le b.ready.le).map
    case points => trivial
    case chosen i n => exact Costs.ite ((hand _).le (b.chosen i n).le).map trivial
    case pass i n e y z => exact (own (pass_costs C C' a ..)).bind (fun _ => Costs.ite (hand (.engine (.pass i n e y z))).map (Costs.pure _ _)) le_rfl
  · cases x
    case start l y =>
      refine ((hand _).le (b.prime _)).bind (b := c (.inr (.start l y)) + a) (fun _ => Costs.ite trivial
        ((hand _).bind (fun _ => Costs.ite (own (start_costs C X.profile a ..)).map trivial) le_rfl)) (by simp only [innerCost]; omega)
    all_goals exact (hand _).map
  · exact Costs.map (Costs.call (x := Sum.inl (Sum.inl z)) (b.hash z))
  · cases z
    · exact (Costs.call le_rfl).map
    · exact ((hand _).le (b.weights _)).map
  · exact (Costs.call le_rfl).map
omit b in
theorem within_kept (M : Mat) (r : Fin k) (x : F.Turn F.setting.Adv) (h : F.Home) (i : Short h.desk.book) :
    Costs (innerCost c j a dr w) (within C C' N F.innerPorts ν M r x h) (own dr a w j (advCost c a) x) ∧
      Leaves (Short ·.2.desk.book) (within C C' N F.innerPorts ν M r x h) := by
  let e : ((F.Inner ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → ℕ := fun
    | .inl (.inl z) => innerCost (k := k) c j a dr w (.inl z) | .inl (.inr (.weights _)) => w | _ => 0
  have t := turn_kept C C' N F.innerPorts (c := e) (dr := dr) (st := a) (w := w) (j := j) (en := advCost c a) (fun _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) M (fun _ => masks) (fourthList · M) ν x h i
  refine ⟨Costs.via (c := e) ?_ t.1, MoulinTables.Run.Local.leaves_via t.2 _⟩
  rintro ((z | (_ | _)) | z) <;> exact Costs.call le_rfl
omit b in
theorem move_all {Q Z β : Type} {A : Q → Type} {B : Z → Type} {e : (Q ⊕ Bytes) ⊕ F.Tagged k → ℕ} (s : F.Homes k) (i : ∀ r, Short (s.home r).desk.book)
    (run : (x : F.Turn Z) → F.Home → F.Codes k Q A (x.Reply β B × F.Home)) (r : Fin k) (x : F.Turn Z) {n : ℕ}
    (h : ∀ g, Short g.desk.book → Costs e (run x g) n ∧ Leaves (Short ·.2.desk.book) (run x g)) :
    Costs e (s.move run r x) n ∧ Leaves (fun o => ∀ r, Short (o.2.home r).desk.book) (s.move run r x) := by
  have h := h { s.home r with salts := s.salts } (i r)
  have u (g : F.Home) (hg : Short g.desk.book) (r') : Short (update s.home r g r').desk.book := by
    rw [update_apply]; split_ifs; exacts [hg, i r']
  cases x
  case draw => exact ⟨h.1.map.map, leaves_map' (leaves_map' h.2 (P := fun o => ∀ r, Short (o.2.home r).desk.book) fun o ho => u _ ho) fun o ho => by
    dsimp only; split_ifs <;> exact ho⟩
  case start => exact ⟨Costs.ite h.1.map.map trivial, leaves_ite (leaves_map' (leaves_map' h.2 (P := fun o => ∀ r, Short (o.2.home r).desk.book)
    fun o ho => u _ ho) fun o ho => ho) i⟩
  all_goals exact ⟨h.1.map, leaves_map' h.2 fun o ho => u _ ho⟩
theorem against_costs (i : Fin k) {P : F.Runners k} {n : ℕ} (h : Costs (price c j a dr w) P.plain n) : Costs c (against C C' N X ν i P) n := by
  refine fun M _ => Costs.map (Costs.map (Costs.serve (c := Sum.elim c fun _ => 0) (fun z T => ?_) ?_ _))
  · rcases z with z | z
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      exacts [trivial, (Costs.sample _ _).map]
  refine serve_kept (I := fun s : F.Homes k × F.setting.Func => ∀ r, Short (s.1.home r).desk.book) ?_ (costs_plain.1 h) _ fun _ _ _ _ e => nomatch e
  rintro (z | ⟨r, x⟩) s hs
  · exact ⟨Costs.map (Costs.call (x := Sum.inl (Sum.inl z)) (b.hash z)), leaves_map _ fun _ => hs⟩
  have m := move_all (e := innerCost c j a dr w) (n := price c j a dr w (.inr x)) s.1 hs (fun y h => if r = i ∧ y.Local then
      (·, h) <$> call (R := Two (Two Inner.Ans fun _ => Out) Tagged.Val) (.inl (.inl (.inr y))) else within C C' N F.innerPorts ν (M r) r y h) r x fun g hg => by
    have t := within_kept C C' N ν (c := c) (j := j) (a := a) (dr := dr) (w := w) (M r) r x g hg
    split_ifs with e
    · refine ⟨(Costs.call ?_).map, leaves_map _ fun _ => hg⟩
      rcases x with _ | _ | _ | _ | _ | _ | g | _ | (_ | _ | _ | _ | _) | _ <;>
        first | exact e.2.elim | exact b.weights g | exact le_rfl | exact Nat.le_add_left ..
    · refine ⟨t.1.le ?_, t.2⟩
      rcases x with _ | _ | _ | _ | _ | _ | g | _ | (_ | _ | _ | _ | _) | _ <;> simp only [own, price] <;> omega
  exact ⟨(Costs.serve (shadow_costs C C' X b _) m.1 _).map, leaves_map' (leaves_serve m.2 _ _) fun _ h => h⟩
end Several
open Several

theorem eachCalls {p : Profile} {F : Frame p} (X : F.Rules) (C C' : Finset p.Party) (Q k : ℕ) (ν : Shares → PMF Pair) (P : F.Runners k) {h h' n m e l : ℕ}
    (c₁ : P.plain.Calls h h' n m) (c₂ : Runner.Counts P.plain e l) (i : Fin k) :
    (against C C' Q X ν i P).Calls (h + 544 * m) h' n (m + n) ∧ Runner.Counts (against C C' Q X ν i P) (e * (l + 1) + 2 * m) l := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := c₁
  obtain ⟨b₁, b₂⟩ := c₂
  rw [← costs_iff] at a₁ a₂ a₃ a₄ b₁ b₂
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine costs_iff.1 (against_costs C C' Q X ν (j := 1) (a := 0) (dr := 0) (w := 0) ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl⟩ i ((a₁.add (a₄.times 544)).mono ?_ le_rfl))
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> simp [Several.price, advCost]
  · refine costs_iff.1 (against_costs C C' Q X ν (j := 0) (a := 0) (dr := 0) (w := 0) ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl⟩ i (a₂.mono ?_ le_rfl))
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> simp [Several.price, advCost]
  · refine costs_iff.1 (against_costs C C' Q X ν (j := 0) (a := 0) (dr := 0) (w := 0) ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl⟩ i (a₃.mono ?_ le_rfl))
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> simp [Several.price, advCost]
  · refine costs_iff.1 (against_costs C C' Q X ν (j := 0) (a := 0) (dr := 1) (w := 1) ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl⟩ i ((a₄.add a₃).mono ?_ le_rfl))
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> simp [Several.price, advCost]
  · refine costs_iff.1 (against_costs C C' Q X ν (j := 0) (a := 1) (dr := 0) (w := 0) ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl⟩ i (costs_off ?_ b₂ (((b₁.times (l + 1)).add (a₄.times 2)).le (by rw [mul_comm]))))
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> simp [Several.price, advCost]
  · refine costs_iff.1 (against_costs C C' Q X ν (j := 0) (a := 0) (dr := 0) (w := 0) ⟨fun _ => le_rfl, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl⟩ i (b₂.mono ?_ le_rfl))
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ | _) <;> simp [Several.price, advCost]

end LargeTables.Run
