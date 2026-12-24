import Graupel.Keygen.Quantum.Proof.Tosses.Tools
/-! # The host around the box of hidden names -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open scoped ENNReal
variable {P : Plan} (Φ : Strings P) {Q τ : Type} {R : Q → Type} {A : Player P}

abbrev Names (P : Plan) : Lab P → Type := fun _ => P.Rnd
/-- The opening of a late commitment is read from a private cell of its label. -/
def named : Ops Φ (Two (Basic Φ) (Names P)) where
  base p := .ask (.inl (.inr p)) .ret
  cell x := .ask (.inl (.inl x)) .ret
  first l := .ask (.inr l) fun r => .ask (.inl (.inr (l, r))) fun y => .ret y.1
  opens s j _ _ _ := .ask (.inr (s, j)) fun r => .ask (.inl (.inr ((s, j), r))) fun y => .ret (r, y.2)
abbrev Hidden (P : Plan) := Keyed.Call.Reply (N := P.Rnd) (H := Lab P) (Pairs P (Lab P)) (· = ·)
def boxed : Ops Φ (Two (Hidden P) (Strs Φ)) where
  base p := .ask (.inl (.ask p.2 p.1)) .ret
  cell x := .ask (.inr x) .ret
  first l := .ask (.inl (.eval l l rfl)) fun y => .ret y.1
  opens s j _ _ _ := .ask (.inl (.show (s, j))) fun r => .ask (.inl (.eval (s, j) (s, j) rfl)) fun y => .ret (r, y.2)
abbrev Kept (P : Plan) := Keyed.Cell P.Rnd (Lab P) (Lab P)
abbrev Kept.Ans : Spot P ⊕ Kept P → Type := Two (Strs Φ) (Keyed.Cell.Ans (Pairs P (Lab P)))
def keptLaw : (z : Spot P ⊕ Kept P) → PMF (Kept.Ans Φ z) := laws (fun _ => unif _) (Keyed.Cell.law fun _ => unif _)
instance : (z : Spot P ⊕ Kept P) → Countable (Kept.Ans Φ z)
  | .inl _ | .inr (.base ..) | .inr (.own ..) | .inr (.name _) => inferInstance
variable {Φ}
/-- The values of G, from the values B under the written points and the strings C. -/
def values (z : State P) (B : Pt P → P.Fp × P.W) (C : Spot P → Φ.Y) : (x : Hash P) → x.Ans
  | .commit s j r => (z.com (s, j, r)).getD (B ((s, j), r))
  | .toss s m => Φ.a (C (.inl (s, m)))
  | .crs m => Φ.b (C (.inr m))
theorem gives_look {o : Ops Φ R} {h : (y : Q) → τ → PMF (R y × τ)} {t : τ} {z : State P} {B C}
    (base : ∀ p : Pt P, z.com (p.1.1, p.1.2, p.2) = none → lawWith h (o.base p) t = .pure (B p, t))
    (cell : ∀ x, lawWith h (o.cell x) t = .pure (C x, t)) : Gives h t (o.look z) (values z B C) := by
  rintro (⟨s, j, r⟩ | ⟨s, m⟩ | m)
  · rcases e : z.com (s, j, r) with _ | y <;> simp only [Ops.look, values, e, Option.elim, Option.getD]
    exacts [base ((s, j), r) e, rfl]
  all_goals simp only [Ops.look, values, lawWith_map, cell, PMF.pure_map]

/-! ## Early names -/
def toNames : (Spot P ⊕ Pt P) ⊕ Lab P → Spot P ⊕ Kept P
  | .inl (.inl x) => .inl x | .inl (.inr p) => .inr (.base p.2 p.1) | .inr l => .inr (.name l)
def fromNames : (z : (Spot P ⊕ Pt P) ⊕ Lab P) → Kept.Ans Φ (toNames z) → Two (Basic Φ) (Names P) z
  | .inl (.inl _) | .inl (.inr _) | .inr _ => id
theorem named_le : plain (laws (basicLaw Φ) fun _ => unif P.Rnd) (named Φ) False A ≤
    (Keyed.early (· = ·) fun _ => unif _).chance ((layer (fun _ => unif _) (boxed Φ) False).run fun _ => A) := by
  rw [plain_via (ν' := keptLaw Φ) (fun z => fromNames z <$> call (toNames z)) fun p => tables.1 _ _ _ _ _ _ _ _ _ p ?_ ?_]
  · refine le_of_le_of_eq ?_ (box_served ..).symm
    refine served_le _ (fun _ _ _ _ => True) (fun g => ⟨fun z t t' _ => ⟨values z (fun p => g (.inr (.base p.2 p.1))) fun x => g (.inl x),
      gives_look (fun _ _ => PMF.bind_pure _) fun _ => PMF.bind_pure _, gives_look (fun _ _ => PMF.bind_pure _) fun _ => PMF.bind_pure _⟩,
      fun _ _ _ _ _ _ _ _ _ _ => trivial, fun z t t' s j F F' _ _ _ e => ?_, fun z t t' s j k c F F' _ _ e => ?_⟩) fun _ => trivial
    · change avg (PMF.bind (.pure (g (.inr (.name (s, j))), ())) _) F ≤ avg (PMF.bind (.pure (g (.inr (.base (g (.inr (.name (s, j)))) (s, j))), t')) _) F'
      rw [PMF.pure_bind, PMF.pure_bind]
      change avg (PMF.bind (.pure (g (.inr (.base (g (.inr (.name (s, j)))) (s, j))), ())) _) F ≤ _
      rw [PMF.pure_bind]
      exact (avg_pure ..).trans_le ((e _ _ _ fun _ => trivial).trans_eq (avg_pure ..).symm)
    · change avg (PMF.bind (.pure (g (.inr (.name (s, j))), ())) _) F ≤ avg (PMF.bind (.pure (g (.inr (.name (s, j))), t')) _) F'
      rw [PMF.pure_bind, PMF.pure_bind]
      change avg (PMF.bind (.pure (g (.inr (.base (g (.inr (.name (s, j)))) (s, j))), ())) _) F ≤
        avg (PMF.bind (.pure (g (.inr (.base (g (.inr (.name (s, j)))) (s, j))), t')) _) F'
      rw [PMF.pure_bind, PMF.pure_bind]
      exact (avg_pure ..).trans_le ((e _ _ _ trivial).trans_eq (avg_pure ..).symm)
  · rintro ((x | ⟨l, r⟩) | l) ((x' | ⟨l', r'⟩) | l') e <;> simp_all [toNames]
  · rintro ((x | p) | l) <;> exact PMF.map_id _

/-! ## Late names -/
def toOwn : (Spot P ⊕ Pt P) ⊕ Lab P → Spot P ⊕ Kept P
  | .inl (.inl x) => .inl x | .inl (.inr p) => .inr (.base p.2 p.1) | .inr l => .inr (.own l l)
def fromOwn : (z : (Spot P ⊕ Pt P) ⊕ Lab P) → Kept.Ans Φ (toOwn z) → Two (Basic Φ) (Pairs P (Lab P)) z
  | .inl (.inl _) | .inl (.inr _) | .inr _ => id
/-- Each shown name belongs to an opened commitment, and its point is written. -/
def Shown (z : State P) (t : List (Lab P × P.Rnd)) : Prop :=
  ∀ p ∈ t, z.com (p.1.1, p.1.2, p.2) ≠ none ∧ ∃ c r, z.vowed p.1 = some (c, some r)
theorem Shown.vowing {z : State P} {t s j} (h : Shown z t) (e : z.vowed (s, j) = none) (c r) : Shown (vowing z s j c r) t := fun p m => by
  obtain ⟨a, c', r', b⟩ := h p m
  refine ⟨a, c', r', (update_of_ne (fun n => ?_) ..).trans b⟩
  rw [n, e] at b; cases b
theorem late_le : (Keyed.late (· = ·) fun _ => unif _).chance ((layer (fun _ => unif _) (boxed Φ) False).run fun _ => A) ≤
    plain (ownedLaw Φ) (owned Φ) False A := by
  rw [plain_via (ν' := keptLaw Φ) (fun z => fromOwn z <$> call (toOwn z)) fun p => tables.1 _ _ _ _ _ _ _ _ _ p ?_ ?_]
  · refine le_of_eq_of_le (box_served ..) ?_
    refine served_le _ (fun _ z t _ => Shown z t) (fun g => ⟨fun z t t' h => ⟨values z (fun p => g (.inr (.base p.2 p.1))) fun x => g (.inl x),
      gives_look (fun p e => ?_) fun _ => PMF.bind_pure _, gives_look (fun _ _ => PMF.bind_pure _) fun _ => PMF.bind_pure _⟩,
      fun _ _ _ _ _ _ _ h _ e => h.vowing e _ _, fun z t t' s j F F' h _ n e => ?_, fun z t t' s j k c F F' h n e => ?_⟩) fun _ => nofun
    · refine (PMF.bind_pure _).trans ?_
      simp only [onFixed, Hop.under]
      rw [List.find?_eq_none.2 fun y m b => ?_]
      · rfl
      obtain ⟨b₁, b₂⟩ := @of_decide_eq_true _ (_) b
      exact (h y m).1 (by rw [b₁, b₂]; exact e)
    · change avg (PMF.bind (.pure (g (.inr (.own (s, j) (s, j))), t)) _) F ≤ avg (PMF.bind (.pure (g (.inr (.own (s, j) (s, j))), ())) _) F'
      rw [PMF.pure_bind, PMF.pure_bind]
      exact (avg_pure ..).trans_le ((e _ _ _ fun w => h.vowing n _ _).trans_eq (avg_pure ..).symm)
    · simp only [boxed, owned, lawWith, onFixed, Hop.under]
      rw [List.find?_eq_none.2 fun y m b => ?_]
      swap
      · obtain ⟨-, c', r', b'⟩ := h y m
        rw [@of_decide_eq_true _ (_) b, n] at b'; cases b'
      change avg (PMF.bind ((unif P.Rnd).bind fun n => .pure (n, t ++ [((s, j), n)])) _) F ≤ _
      rw [PMF.bind_bind, Key.avg_bind', Key.avg_bind']
      refine avg_le_avg fun r _ => ?_
      rw [PMF.pure_bind]
      change avg (PMF.bind (.pure (g (.inr (.own (s, j) (s, j))), _)) _) F ≤ avg (PMF.bind (.pure (g (.inr (.own (s, j) (s, j))), ())) _) F'
      rw [PMF.pure_bind, PMF.pure_bind]
      refine (avg_pure ..).trans_le ((e _ _ _ fun p m => ?_).trans_eq (avg_pure ..).symm)
      rcases List.mem_append.1 m with m | m
      · obtain ⟨a, c', r', b⟩ := h p m
        have ne : p.1 ≠ (s, j) := fun e' => by rw [e', n] at b; cases b
        exact ⟨fun e' => a ((update_of_ne (fun e'' => ne (by cases e''; rfl)) ..).symm.trans e'), c', r', (update_of_ne ne ..).trans b⟩
      · cases List.mem_singleton.1 m
        exact ⟨fun e' => (by cases (update_self ..).symm.trans e'), c, r, update_self ..⟩
  · rintro ((x | ⟨l, r⟩) | l) ((x' | ⟨l', r'⟩) | l') e <;> simp_all [toOwn]
  · rintro ((x | p) | l) <;> exact PMF.map_id _
end MoulinUnaided.EngineWire.Tosses.Lifted
