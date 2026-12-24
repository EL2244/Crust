import Graupel.Keygen.Quantum.Proof.Tosses.Tools
import Common.Hops.Proof.Logged
/-! # A second opening of a late commitment shows two equal first parts under one label -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Common.Hop Classical Function Finset
open Graupel.Keygen.Quantum (Acts same_calls)
open scoped ENNReal
namespace Bind
variable {P : Plan} {Φ : Strings P}

theorem grows {Z α : Type} {V : Z → Type} {w : Z → Bool} {E : α → Prop} {p : Prog Z V α} (h : Leaves E p) (L : Seen V) :
    Leaves (fun y => E y.1 ∧ L ⊆ y.2) (p.serve (logger w) L) := by
  induction p generalizing L with
  | ret a => exact ⟨h, List.Subset.refl _⟩
  | draw p k ih => exact fun b => ih b (h b) L
  | ask z k ih =>
    refine fun v => leaves_imp (ih v (h v) _) fun y e => ⟨e.1, List.Subset.trans ?_ e.2⟩
    split_ifs
    exacts [List.subset_cons_self .., List.Subset.refl _]
variable (Φ) in
abbrev Vals := Two (Basic Φ) (Pairs P (Lab P))
def watch : (Spot P ⊕ Pt P) ⊕ Lab P → Bool | .inl (.inl _) => false | _ => true
def mark : (z : (Spot P ⊕ Pt P) ⊕ Lab P) → Vals Φ z → Option (Lab P × P.Fp)
  | .inl (.inl _), _ => none
  | .inl (.inr p), y => some (p.1, y.1)
  | .inr l, y => some (l, y.1)
/-- Each late commitment has its cell in the log, the table holds opened points alone, and the flag shows in the log. -/
structure Inv (u : State P × Prop) (L : Seen (Vals Φ)) : Prop where
  own : ∀ s j c o, j ∈ P.late s → u.1.vowed (s, j) = some (c, o) → ∃ y : P.Fp × P.W, ⟨.inr (s, j), y⟩ ∈ L ∧ y.1 = c.1
  com : ∀ s j r y, u.1.com (s, j, r) = some y → ∃ c, u.1.vowed (s, j) = some (c, some r)
  lost : u.2 → ¬ Apart mark L
variable {u : State P × Prop} {L L' : Seen (Vals Φ)}
theorem Inv.mono (i : Inv u L) (h : L ⊆ L') : Inv u L' :=
  ⟨fun s j c o a b => let ⟨y, m, e⟩ := i.own s j c o a b; ⟨y, h m, e⟩, i.com, fun l a => i.lost l fun x m y m' => a x (h m) y (h m')⟩
theorem Inv.vowing (i : Inv u L) {s j c o} (new : u.1.vowed (s, j) = none)
    (own : j ∈ P.late s → ∃ y : P.Fp × P.W, ⟨.inr (s, j), y⟩ ∈ L ∧ y.1 = c.1) : Inv (vowing u.1 s j c o, u.2) L := by
  refine ⟨fun s' j' c' o' a b => ?_, fun s' j' r y e => ?_, i.lost⟩
  · by_cases e : (s', j') = (s, j)
    · cases e
      simp only [Lifted.vowing, update_self, Option.some.injEq, Prod.mk.injEq] at b
      exact b.1 ▸ own a
    · exact i.own s' j' c' o' a ((update_of_ne e ..).symm.trans b)
  · obtain ⟨c', h⟩ := i.com s' j' r y e
    exact ⟨c', (update_of_ne (fun x => by cases x; exact nomatch new.symm.trans h) ..).trans h⟩
theorem Inv.wrote (i : Inv u L) {s j k c y} (old : u.1.vowed (s, j) = some (c, none)) : Inv (wrote u.1 s j k c y, u.2) L := by
  refine ⟨fun s' j' c' o' a b => ?_, fun s' j' r y' e => ?_, i.lost⟩
  · by_cases e : (s', j') = (s, j)
    · cases e
      simp only [Lifted.wrote, update_self, Option.some.injEq, Prod.mk.injEq] at b
      exact b.1 ▸ i.own _ _ _ _ a old
    · exact i.own s' j' c' o' a ((update_of_ne e ..).symm.trans b)
  · by_cases x : (s', j', r) = (s, j, y.1)
    · cases x; exact ⟨c, update_self ..⟩
    · obtain ⟨c', h⟩ := i.com s' j' r y' ((update_of_ne x ..).symm.trans e)
      exact ⟨c', (update_of_ne (fun x => by cases x; exact nomatch old.symm.trans h) ..).trans h⟩
/-- A list of openings that passes leaves each unwritten point in the log. -/
theorem total_logs (z : State P) (s k r) (l : List P.Id) (m) (L : Seen (Vals Φ)) :
    Leaves (fun y => L ⊆ y.2 ∧ (y.1 ≠ none → ∀ j ∈ l, z.com (s, j, r j) = none →
      ∃ v : P.Fp × P.W, ⟨.inl (.inr ((s, j), r j)), v⟩ ∈ y.2 ∧ v.1 = (P.list s k j).1))
      ((total ((owned Φ).look z) s k r l m).serve (logger watch) L) := by
  induction l generalizing m L with
  | nil => exact ⟨List.Subset.refl _, fun _ _ h => nomatch h⟩
  | cons i l ih =>
    have rest (y : P.Fp × P.W) (L' : Seen (Vals Φ)) (sub : L ⊆ L') (here : z.com (s, i, r i) = none → ⟨.inl (.inr ((s, i), r i)), y⟩ ∈ L') :
        Leaves (fun y => L ⊆ y.2 ∧ (y.1 ≠ none → ∀ j ∈ i :: l, z.com (s, j, r j) = none →
          ∃ v : P.Fp × P.W, ⟨.inl (.inr ((s, j), r j)), v⟩ ∈ y.2 ∧ v.1 = (P.list s k j).1))
        ((if y.1 = (P.list s k i).1 then total ((owned Φ).look z) s k r l (m + P.enc.symm ((P.list s k i).2 - y.2)) else pure none).serve
          (logger watch) L') := by
      split_ifs with e
      · refine leaves_imp (ih _ L') fun a h => ⟨List.Subset.trans sub h.1, fun n j hj c => ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        exacts [⟨y, h.1 (here c), e⟩, h.2 n j hj c]
      · exact ⟨sub, fun n => absurd rfl n⟩
    rw [total, Ops.look]
    rcases e : z.com (s, i, r i) with _ | y
    · exact fun y => rest y _ (List.subset_cons_self ..) fun _ => List.mem_cons_self ..
    · exact rest y L (List.Subset.refl _) fun c => nomatch e.symm.trans c
theorem step (x : Call P) (u : State P × Prop) (L : Seen (Vals Φ)) (i : Inv u L) :
    Leaves (fun r => Inv r.1.2 r.2) (((owned Φ).host x u).serve (logger watch) L) := by
  have keep {α : Type} {p : Prog _ (Vals Φ) (α × State P × Prop)} (h : Leaves (fun r => Inv r.2 L) p) :
      Leaves (fun r => Inv r.1.2 r.2) (p.serve (logger watch) L) := leaves_imp (grows h L) fun _ e => e.1.mono e.2
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩ <;> rw [Ops.host]
  · exact keep (leaves_map _ fun _ => i)
  · split
    · exact i
    · next new =>
      split_ifs with late
      · exact fun y w => (i.mono (List.subset_cons_self ..)).vowing new fun _ => ⟨y, List.mem_cons_self .., rfl⟩
      · have v : Leaves (fun r => Inv (r.2, u.2) L) (vow ((owned Φ).look u.1) s j u.1) := fun x r =>
          leaves_bind (p := (owned Φ).look u.1 (.commit s j r)) (leaves_true _) fun y _ =>
            i.vowing (c := (y.1, y.2 + P.enc x)) (o := some r) new fun a => absurd a late
        exact keep (leaves_bind v fun _ h => h)
  · split
    · exact i
    · next old => exact keep (leaves_map _ fun _ => i.wrote old)
    · exact i
  · rw [bind_eq, Law.serve_bind]
    refine leaves_bind (total_logs u.1 s k r _ 0 L) ?_
    rintro ⟨_ | m, L'⟩ ⟨sub, seen⟩
    · exact i.mono sub
    have i' : Inv (u.1, u.2 ∨ Twice u.1 s k r) L' := by
      refine ⟨(i.mono sub).own, i.com, ?_⟩
      rintro (l | ⟨j, late, c, r₀, v, e, ne⟩) apart
      · exact (i.mono sub).lost l apart
      obtain ⟨y, m, e'⟩ := (i.mono sub).own s j c _ late v
      obtain ⟨y', m', e''⟩ := seen nofun j (by simpa using P.among s late) (Option.eq_none_iff_forall_ne_some.2 fun y h => by
        obtain ⟨c', h'⟩ := i.com _ _ _ _ h
        exact ne (Option.some.inj (Prod.mk.inj (Option.some.inj (h'.symm.trans v))).2))
      exact nomatch apart _ m _ m' (congrArg (fun f => some ((s, j), f)) (e'.trans (e.trans e''.symm)))
    exact leaves_imp (grows (E := fun r => Inv r.2 L') (leaves_map _ fun _ => i') L') fun _ e => e.1.mono e.2
theorem first_part (l : Lab P) (d : Option (Lab P × P.Fp)) :
    (unif (P.Fp × P.W)).toOuterMeasure {y | some (l, y.1) = d} ≤ .ofReal (1 / Fintype.card P.Fp) := by
  rw [← mean_ind, mean_unif_prod, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
  simp only [mean_const]
  refine (mean_ind_mem_le _ (fun a => (unif_apply a).le) {a | some (l, a) = d} 1 (Set.encard_le_one_iff.2 fun a b x y => ?_)).trans_eq (by simp)
  exact (Prod.mk.inj (Option.some.inj (x.trans y.symm))).2
theorem plain_look (z : State P) (x : Hash P) : Law.Plain (fun _ => true) ((owned Φ).look z x) 1 := by
  rcases x with ⟨s, j, r⟩ | _ | _
  · rw [Ops.look]
    cases z.com (s, j, r)
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  all_goals exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem lost_le {B : Unit → Player P} {v : Gains} {n : ℕ} (b : v.Bounds isG B) (few : ∀ i, Law.Calls isStep (B i) n) :
    (Game.on (ownedLaw Φ) (pure ((), .init P, False)) (owned Φ).host fun _ u => pure (decide u.2)).chance B ≤
      v.collide 1 (n * (P.N + 2)) (1 / Fintype.card P.Fp) := by
  refine collide_le (ownedLaw Φ) (pure ((), State.init P, False)) (owned Φ).host B watch isG (fun _ u => pure (decide u.2)) mark Inv ?_ (fun x u L hx i => ?_) (fun x u L _ => step x u L)
    (fun a u L i e => i.lost (of_decide_eq_true e)) v 1 _ _ (by positivity) (fun x u hx => ?_) b (fun z z' y' w _ _ => ?_) ?_
  · exact show Inv (.init P, False) [] from ⟨nofun, nofun, False.elim⟩
  · rcases x with x | _ | _ | _ <;> first | exact leaves_map _ fun _ => i | cases hx
  · rcases x with x | _ | _ | _ <;> cases hx
    exact ⟨lower ((owned Φ).look u.1 x), Hop.via_map .., fun k => weigh_plain (plain_look u.1 x)⟩
  · rcases z with (_ | p) | l
    exacts [absurd w nofun, first_part p.1 _, first_part l _]
  · refine (Hop.owns _ _ _ _ _ _ _ _ _ isG _ B n few).2.1 (fun _ m => m * (P.N + 2)) _ ⟨fun _ => le_rfl, fun x u m _ => ?_, fun _ _ _ => trivial⟩
    have c := calls_host (owned Φ) (c := watch) (w := 1) (by omega) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) x u
    have c' : Law.Calls (onSide watch) (lower ((owned Φ).host x u)) (1 * (P.N + 2)) := calls_via c fun z => ⟨(one_mul _).ge, fun _ => trivial⟩
    exact Law.spends_of_calls c' (by nlinarith) fun _ _ l => by rw [add_mul] at l; omega
end Bind
theorem binds : Binds := fun P Φ A q d h n u few => by
  obtain ⟨B, e, b⟩ := (u.mono (Nat.le_add_right h (2 * n * (P.N + 2)))).gains
  have s := Common.Hop.splits _ _ _ _ (Game.on (ownedLaw Φ) (pure ((), .init P, False)) (owned Φ).host fun _ _ => pure true) (fun _ => A) _
    (fun a u => pure (a, u)) (verdict False) (verdict True) (fun y => decide y.2.2) fun y a => by
      by_cases l : y.2.2 <;> simp_all [verdict]
  rw [plain_game, plain_game]
  refine le_trans s (add_le_add le_rfl ((chance_same _ e).trans_le ?_))
  exact Bind.lost_le b fun i => same_calls (e i) few
end MoulinUnaided.EngineWire.Tosses.Lifted
