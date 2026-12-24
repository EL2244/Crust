import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingEarly
/-! # The private cells get their last names -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
variable {m : ℕ} {b : Book G}

inductive Late (used : List (Name G)) (free : Name G → Prop) (first sure : Dig × Pr G → Option (Option (Handle G))) (role : Dig → Option (Finset (Party G))) : BoxAt G → At G → Prop
  | side {z} : Side z → Late used free first sure role (.inr z) z
  | base y x : Late used free first sure role (.inl (.base y x)) (baseAt y x)
  | key {h rid p n} : first (rid, p) = some h ∧ rising h ∅ p = n → Late used free first sure role (.inl (.name (.inl (h, rid, p, n)))) (.inl (.inl (.key rid p)))
  | run {h rid p n} : ¬ (first (rid, p) = some h ∧ rising h ∅ p = n) → .inl (h, rid, p, n) ∈ used ∨ free (.inl (h, rid, p, n)) →
      Late used free first sure role (.inl (.name (.inl (h, rid, p, n)))) (.inl (.inr (.run h rid p n)))
  | flow {h rid x y p n l R} : Marks h R x y p n l → role rid = some R → sure (rid, p) = some h →
      Late used free first sure role (.inl (.own (.inl (h, rid, p, n)) (.inl l))) (.inl (.inr (.flow rid x y)))
  | off {h rid x y p n l R} : Marks h R x y p n l → role rid = some R → sure (rid, p) ≠ some h → .inl (h, rid, p, n) ∈ used →
      Late used free first sure role (.inl (.own (.inl (h, rid, p, n)) (.inl l))) (.inl (.inr (.off h rid x y)))
  | source i u th : Late used free first sure role (.inl (.own (.inr (i, u, th)) (.inr ()))) (.inl (.inr (.source i u th)))
def Book.Late (b : Book G) := Flow.Late b.used b.Free b.first b.sure b.role
theorem Marks.ends {h : Option (Handle G)} {R R' x y x' y' p n n' l} (u : Marks h R x y p n l) (v : Marks h R' x' y' p n' l) : x = x' ∧ y = y' :=
  ends_eq (u.1.trans v.1.symm) (u.2.2.trans v.2.2.symm)
theorem late_pairs (b : Book G) : Many.Pairs (Boxed G) (Below G) b.Late := by
  refine ⟨fun u v => ?_, fun {a b z} u v => ?_, fun u => ?_⟩
  · cases u with
    | flow w _ u => cases v with
      | flow w' => obtain ⟨rfl, rfl⟩ := w.ends w'; rfl
      | off _ _ v => exact (v u).elim
    | off w _ u => cases v with
      | flow _ _ v => exact (u v).elim
      | off w' => obtain ⟨rfl, rfl⟩ := w.ends w'; rfl
    | _ => cases v <;> first | rfl | contradiction
  · generalize e : z = z' at v
    cases u with
    | side n => cases v with
      | side => rw [e]
      | base => exact (base_side _ _ (e ▸ n)).elim
      | _ => subst e; exact n.elim
    | base y x => cases v with
      | side n => exact (base_side _ _ (e ▸ n)).elim
      | base => obtain ⟨rfl, rfl⟩ := base_inj e; rfl
      | _ => cases x <;> cases e
    | key u => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | key v => cases e; cases u.1.symm.trans v.1; cases u.2.symm.trans v.2; rfl
      | _ => cases e
    | run => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | run => cases e; rfl
      | _ => cases e
    | flow w r u => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | flow w' r' v =>
        cases e; cases w.1.symm.trans w'.1; cases u.symm.trans v; cases r.symm.trans r'; cases w.2.1.symm.trans w'.2.1; cases w.2.2.symm.trans w'.2.2; rfl
      | _ => cases e
    | off w r => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | off w' r' => cases e; cases w.1.symm.trans w'.1; cases r.symm.trans r'; cases w.2.1.symm.trans w'.2.1; cases w.2.2.symm.trans w'.2.2; rfl
      | _ => cases e
    | source => cases v with
      | side n => subst e; exact n.elim
      | base y x => cases x <;> cases e
      | source => cases e; rfl
      | _ => cases e
  · cases u with
    | base y x => cases x <;> rfl
    | _ => rfl
theorem late_grow (b b' : Book G) (u : Turns b b') (z z') (h : b.Late z z') : b'.Late z z' := by
  cases h with
  | side n => exact .side n
  | base => exact .base ..
  | key e => exact .key ⟨u.first _ _ e.1, e.2⟩
  | run e c => exact .run (fun w => (u.first' _ _ w.1).elim (fun v => e ⟨v, w.2⟩) fun w => c.elim (w _).1 (w _).2) (c.imp (u.used ·) (u.free _))
  | flow w r e => exact .flow w (u.role _ _ r) (u.sure _ _ e)
  | off w r e c => exact .off w (u.role _ _ r) (fun w => (u.sure' _ _ w).elim e (· _ c)) (u.used c)
  | source => exact .source ..
theorem late_eq {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) (e : b.shown = []) :
    lazy (boxedLaw G) (runOut p (joint true) ([], [])) (fun _ => none) true = lazy (belowLaw G) (p.via (after true false false)) (fun _ => none) true := by
  refine e ▸ simulated (r := Book.Late) late_pairs late_grow (fun _ a _ => by cases a <;> rfl) (fun b a u T T' K K' i next => ?_) h _ _
    (kin_start (late_pairs _) e)
  have p := late_pairs b
  cases a with
  | cell z => exact i.side p u.1 (.side u.1) next
  | ask y x =>
    simp only [joint, Law.nest, boxing, Prog.serve, Many.low, if_true]
    split
    · next q e => have v := List.find?_some e; exact (u q (List.mem_of_find?_eq_some e) (by simpa using v)).elim
    · exact i.base p (.base y x) next
  | run h rid q n first =>
    cases first
    · exact i.read p (.run (fun w => nomatch u.2.2 w) (u.1.imp_left fun o => by obtain ⟨z, c, e⟩ := List.mem_map.1 o; exact e ▸ i.out z c)) (not_seedy nofun)
        (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
    · exact i.read p (.key (u.2.1 rfl)) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) next
  | seeds k => exact i.seeds u next
  | flow h rid x y R sure =>
    cases sure
    · exact i.read p (.off ⟨rfl, rfl, rfl⟩ u.2.2 (fun w => nomatch u.2.1.2 w) u.1.1) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
        fun f T T' i => i.side p (z := padAt ..) trivial (.side trivial) fun w => next (crossed f w)
    · exact i.read p (.flow ⟨rfl, rfl, rfl⟩ u.2.2 (u.2.1.1 rfl)) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
        fun f T T' i => i.side p (z := padAt ..) trivial (.side trivial) fun w => next (crossed f w)
  | pad => exact i.side p (z := padAt ..) trivial (.side trivial) next
  | source k =>
    exact i.read p (.source k.1 k.2.1 k.2.2) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) fun y T T' i => next y T T' i.source
  | wide k =>
    exact i.read p (.source k.1 k.2.1 k.2.2) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _) fun y T T' i =>
      i.side p (z := widerAt y) trivial (.side trivial) next
  | wider y => exact i.side p (z := widerAt y) trivial (.side trivial) next
  | «show» k =>
    rcases k with ⟨h, rid, q, n⟩ | k
    · exact i.read p (.run (fun w => u.2 _ _ _ _ rfl w.1) (.inl u.1.1)) (not_seedy nofun) (fun ⟨_, e⟩ => nomatch e) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
        fun n T T' i => next n T T' (i.show u.1.1 nofun)
    · exact i.head u.1.1 fun n T T' i e => next n T T' (i.show u.1.1 fun _ w => by cases w; exact e)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
