import Graupel.Adaptive.Whole.Proof.MirrorOuterReal
import Graupel.Moves.Proof.Plan
import Graupel.Moves.Proof.OuterBase
import Graupel.Proof.Release.Clear
import Graupel.Proof.Top.OutCoins
/-! # Across resharing under adaptive corruption: the order of the counts, and the record in the clear -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Proof
open Graupel.Proof.Text (map_twice map_then then_map then_assoc pure_then)
open Graupel.Release (via_leaves serve_leaves)
open Graupel.Reshare.AfterKeygen (dealing)
open Graupel.Tamper.Release (Test Opens Clear)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (S : Source) {α β : Type}
attribute [local irreducible] Tamper.Short rings

/-! ## The order of the counts -/
/-- The record changes no reply. -/
theorem blind (test test' : Test E) (x) (p : Prog _ (Replies F S) β) : ∀ (s : Play F) l,
    (fun r => (r.1, { r.2 with record := [] })) <$> p.serve (answer F S test x) s =
      (fun r => (r.1, { r.2 with record := [] })) <$> p.serve (answer F S test' x) { s with record := l } := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun s l => congrArg (Prog.draw q) (funext fun b => ih b s l)
  | ask y k ih =>
    intro s l
    refine (then_map ..).trans (Eq.trans ?_ (then_map ..).symm)
    rcases y with (y | d) | c <;> simp only [answer] <;> split_ifs
    any_goals exact ih _ _ _
    all_goals
      refine (map_then ..).trans (Eq.trans ?_ (map_then ..).symm)
      exact bind_congr fun r => ih _ _ _
/-- What a win asks for, where valid says that the signature is valid. -/
def Wins (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop) (r : (Bytes × Sig) × Play F) (valid : Prop) : Prop :=
  r.2.changed ∧ Short r.2.κ ∧ (∀ h ∈ r.2.handle, h ∉ r.2.formed) ∧ Fit r.2.g.log ∧ valid ∧ new r.2.record r.2.g.log r.1.1
/-- The rest of the game from the state s, for the public key pk and the dealer's shares x. -/
def remains (test : Test E) (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop) (pk : PK) (x : Party → RQ)
    (p : Prog (Call F S) (Replies F S) (Bytes × Sig)) (s : Play F) : Prog (Query kem.CT) Query.Ans Prop :=
  p.serve (answer F S test x) s >>= fun r => Wins F new r <$> (scheme F).verify r.2.g.log.pub pk r.1.1 r.1.2
/-- The first state of the game. -/
def begin (k : (Seat L → kem.EK) × (Seat L → Ring kem)) (κ : Keys) (x : Party → RQ) : Play F :=
  ⟨false, false, κ, none, ⟨⟨(κ.table, k.1), []⟩, first F k κ.table 0 x, k.1, ∅⟩, [], []⟩
variable {S} (A : Adversary F S)
theorem chance_remains (test : Test E) (new) : chance F S test new A = (Env.random Query.law).Pr (closed (rings L kem) >>= fun k =>
    ((dealing L).via fun z => call (R := Query.Ans) (.inl (.inl z))) >>= fun d =>
      remains F S test new d.1.table.pk d.2 (A (fill 0 d.1.table, k.1)) (begin F k d.1 d.2)) := rfl
theorem chance_blind (test test' : Test E) (P) : chance F S test (fun _ => P) A = chance F S test' (fun _ => P) A := by
  rw [chance_remains, chance_remains]
  refine congrArg (Env.random Query.law).Pr (bind_congr fun k => bind_congr fun d => ?_)
  have e (test p s) : remains F S test (fun _ => P) d.1.table.pk d.2 p s = ((fun r => (r.1, { r.2 with record := [] })) <$>
      p.serve (answer F S test d.2) s) >>= fun r => Wins F (fun _ => P) r <$> (scheme F).verify r.2.g.log.pub d.1.table.pk r.1.1 r.1.2 :=
    Eq.symm (map_then ..)
  rw [e, e, blind F S test test' d.2 _ _ []]
  rfl
theorem chance_mono (test : Test E) {new new'} (h : ∀ l w m, new l w m → new' l w m) :
    chance F S test new A ≤ chance F S test new' A := by
  let p := closed (rings L kem) >>= fun k => ((dealing L).via fun z => call (R := Query.Ans) (.inl (.inl z))) >>= fun d =>
    (A (fill 0 d.1.table, k.1)).serve (answer F S test d.2) (begin F k d.1 d.2) >>= fun r =>
      (r, ·) <$> (scheme F).verify r.2.g.log.pub d.1.table.pk r.1.1 r.1.2
  have a (new) : chance F S test new A = (Env.random Query.law).Pr ((fun y => Wins F new y.1 y.2) <$> p) := by
    rw [chance_remains]
    simp only [p, remains, then_map, map_twice]
  rw [a, a]
  exact Env.pr_mono_map _ _ fun _ _ => .imp_right (.imp_right (.imp_right (.imp_right (.imp_right (h _ _ _)))))
/-- An excuse for fewer parties is an excuse for more. -/
theorem new_mono (w : Log (scheme F)) {did did'} (h : ∀ c r, did' c r → did c r) {m} (n : New w did m) : New w did' m := by
  rintro k v ⟨r, a, b, c, d⟩
  refine n k v ⟨r, a, b.trans (card_le_card fun j m => ?_), fun j m u => (c j m u).imp_left (h _ _), d⟩
  simp only [mem_filter] at m ⊢
  exact ⟨m.1, m.2.imp_left (.imp_left (h _ _))⟩
theorem later : Later := fun _ _ _ _ F A test =>
  (chance_blind F A (fun _ _ _ _ _ => True) test fun w m => ∀ y, New w (Finished w y) m).trans_le
    (chance_mono F A test (new' := fun l w m => ∀ y z, New w (Released w l y z) m) fun _ w _ n y _ => new_mono F w (fun _ _ u => u.1) (n y))

/-! ## The two tests on the states that occur -/
/-- The machine has this table, and its state of signing was reached on it. -/
def Well (table : Table) (c : Core E L) : Prop := c.table = table ∧ ∀ st ∈ c.held, st.secrets.table = table ∧ Graupel.Release.Sound st.secrets st
omit F in
theorem step_well {table} {c : Core E L} (h : Well table c) (r) (x : Input' L kem) : Leaves (fun y => Well table y.2) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact h
  · cases held : c.held with
    | none => exact h
    | some s =>
      refine Leaves.map _ (via_leaves _ (((h.2 s held).2.step ..).mono fun y u => ⟨h.1, ?_⟩))
      rintro _ ⟨⟩; exact u.secrets ▸ ⟨(h.2 s held).1, u⟩
  · split_ifs; swap; · exact h
    cases c.role _; · exact h
    refine Text.leaves_then (P := fun y => Well table y.2) ?_ fun _ e => e
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact h
  · refine Text.leaves_then (P := fun y => Well table y.2) ?_ fun _ e => e
    unfold advance
    dsimp only
    split
    case h_6 =>
      split_ifs with ok; swap; · exact h
      iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
      refine leaves_map _ fun _ => ⟨h.1, ?_⟩
      rintro _ ⟨⟩; exact ⟨h.1, rfl, fun _ => trivial, nofun⟩
    all_goals repeat' first
      | exact h | refine leaves_map _ fun _ => h | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem stays {t : Table} (x : Move (scheme F)) (g : Config (scheme F)) (h : ∀ s, Well t (g.state s).1.1) :
    Leaves (fun r => ∀ s, Well t (r.2.state s).1.1) ((model F).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer]; split_ifs <;> exact h
  | ideal c x => rw [Model.answer]; split_ifs <;> exact h
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    have one : Leaves (fun r => Well t r.2.1.1) ((scheme F).step i run x c (g.state i)) := fun ek => via_leaves _ (Leaves.map _
      (serve_leaves (P := fun y : _ × Core E L => Well t y.2) _
        (step_well (c := knowing F ek (g.state i).1.1) (h i) run x) _))
    refine Leaves.bind (serve_leaves _ one _) ?_
    rintro ⟨⟨y, s⟩, z⟩ u j
    by_cases e : j = i
    · subst e; exact (congrArg (fun y : (scheme F).State => Well t y.1.1) (dif_pos rfl)).mpr u
    · exact (congrArg (fun y : (scheme F).State => Well t y.1.1) (dif_neg e)).mpr (h j)
/-- On keys for which the evaluator is right, the two tests give the same entries. -/
theorem same_entries {κ : Keys} (right : E.Right κ) {core} (h : ∀ s, Well κ.table (core s)) (x r) :
    entries F Clear κ core x r = entries F Opens κ core x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  any_goals rfl
  unfold entries
  dsimp only
  cases held : (core i).held with
  | none => rfl
  | some s =>
  dsimp only [Option.elim]
  cases told : s.run run with
  | told t rid view live =>
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some l =>
        obtain ⟨table, sound⟩ := (h i).2 s held
        have now := sound.run run
        rw [told] at now
        obtain ⟨⟨α₀, made, passes⟩, good⟩ := now.2 b k m
        have iff (α) (block : k.1.block = E.eval κ.table α) : Opens κ s.secrets b k l ↔
            (let r := rejectionTest (generate (seedOf κ.sk) α) b.position k.2.2 κ.s κ.Γ; l = r.1 ∧ r.2 (rangeOf l)) := by
          have test := right.test α b.position k.2.2 s.secrets.id (block ▸ passes) good
          unfold Opens
          rw [table, block]
          exact Graupel.Release.reads_phase E κ test.1 (test.2 _)
        exact if_congr ⟨fun c => (iff α₀ (table ▸ made)).2 (c α₀ (table ▸ made)), fun o α' block' => (iff α' block').1 o⟩ rfl rfl
  | _ => rfl

/-! ## The game in three stages -/
/-- The evaluator is right after each change that leaves short errors. -/
def Fine (E : Evaluator) (κ : Keys) : Prop := ∀ d : Change, Short (d.moved κ) → E.Right (d.moved κ)
variable (S) in
/-- The change left long errors, or the states agree and the evaluator is right for the keys, or will be. -/
inductive Agree : Play F → Play F → Prop
  | dealt {κ h g l f} : (∀ c, ∀ y ∈ (S.draw c κ).support, Fine E (withParts κ y)) →
      Agree ⟨false, false, κ, h, g, l, f⟩ ⟨false, false, κ, h, g, l, f⟩
  | drawn {κ h g l f} : Fine E κ → Agree ⟨true, false, κ, h, g, l, f⟩ ⟨true, false, κ, h, g, l, f⟩
  | long {κ h g l l' f} : ¬ Short κ → Agree ⟨true, true, κ, h, g, l, f⟩ ⟨true, true, κ, h, g, l', f⟩
  | right {κ h g l f} : E.Right κ → (∀ s, Well κ.table (g.state s).1.1) → Agree ⟨true, true, κ, h, g, l, f⟩ ⟨true, true, κ, h, g, l, f⟩
theorem remains_eq (G new pk x p) : ∀ s s', Agree F S s s' →
    fixed G (remains F S Clear new pk x p s) = fixed G (remains F S Opens new pk x p s') := by
  induction p with
  | ret a =>
    rintro _ _ (_ | _ | long | _)
    any_goals rfl
    exact congrArg (fun f => fixed G (f <$> _)) (funext fun _ => propext ⟨fun c => (long c.2.1).elim, fun c => (long c.2.1).elim⟩)
  | draw q f ih => exact fun s s' h => congrArg q.bind (funext fun b => ih b s s' h)
  | ask y f ih =>
    intro s s' h
    have step (test s) : fixed G (remains F S test new pk x (.ask y f) s) = (fixed G (answer F S test x y s)).bind fun r =>
        fixed G (remains F S test new pk x (f r.1) r.2) := (congrArg _ (Law.bind_assoc ..)).trans (fixed_bind ..)
    rw [step, step]
    rcases h with @⟨κ, _, g, l, _, h⟩ | @⟨κ, _, g, l, _, h⟩ | @⟨κ, _, g, l, l', _, h⟩ | @⟨κ, _, g, l, _, h, well⟩ <;>
      rcases y with (y | d) | c <;>
      simp only [answer, fixed_map, PMF.bind_map, fixed_pure, PMF.pure_bind, Bool.false_eq_true, if_true, if_false, false_and, and_false,
        not_true, not_false_iff, and_self]
    · exact bind_congr_support _ fun _ _ => ih _ _ _ (.dealt h)
    · exact ih _ _ _ (.dealt h)
    · exact bind_congr_support _ fun y m => ih _ _ _ (.drawn (h c y (Text.fixed_sample G (S.draw c κ) ▸ m)))
    · exact bind_congr_support _ fun _ _ => ih _ _ _ (.drawn h)
    · refine ih _ _ _ (if ok : Short (d.moved κ) then .right (h d ok) fun s => ⟨rfl, fun st m => ?_⟩ else .long ok)
      simp only [changed, first, AfterKeygen.machines, cores] at m
      split_ifs at m <;> cases m
      exact ⟨rfl, rfl, fun _ => trivial, nofun⟩
    · exact ih _ _ _ (.drawn h)
    · exact bind_congr_support _ fun _ _ => ih _ _ _ (.long h)
    · exact ih _ _ _ (.long h)
    · exact ih _ _ _ (.long h)
    · refine bind_congr_support _ fun r m => ?_
      rw [comp_apply, comp_apply, same_entries F h well]
      exact ih _ _ _ (.right h (Graupel.Out.leaves_fixed G (stays F y g well) r m))
    · exact ih _ _ _ (.right h well)
    · exact ih _ _ _ (.right h well)
/-- The dealer's keys, drawn on the oracles of the game. -/
abbrev drawing : Prog (Query kem.CT) Query.Ans Keys := keyGen.via fun z => call (R := Query.Ans) (.inl (.inl z))
omit F in
/-- Two games that agree at each table on all keys outside a set of chance ε. -/
theorem near {f f' : _ → Keys → Prog (Query kem.CT) Query.Ans Prop} {bad : Keys → Prop} {ε : ℝ} (pos : 0 ≤ ε)
    (same : ∀ G k κ, ¬ bad κ → fixed G (f k κ) = fixed G (f' k κ)) (h : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε) :
    (Env.random Query.law).Pr (closed (rings L kem) >>= fun k => drawing >>= f k) ≤
      (Env.random Query.law).Pr (closed (rings L kem) >>= fun k => drawing >>= f' k) + ε := by
  have few : lazy Query.law ((fun κ => decide (bad κ)) <$> drawing (kem := kem)) (fun _ => none) true ≤ .ofReal ε := by
    have : lazy Query.law (drawing (kem := kem)) (fun _ => none) = keyGenDist :=
      Moment.tables.1 _ _ _ _ Query.Ans Oracle.dist Query.law (fun z => .inl (.inl z)) (fun _ => id) keyGen
        (Sum.inl_injective.comp Sum.inl_injective) fun _ => PMF.map_id _
    refine le_of_eq_of_le ?_ h
    rw [lazy_map, this, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun κ => by simp)
  rw [Falls.Mirror.pr_eq, Falls.Mirror.pr_eq, ← ENNReal.toReal_ofReal pos,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl few))
  refine (lazy_le Query.law _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [then_map]
  rw [one_mul, add_zero, fixed_bind, fixed_bind, bind_true, bind_true,
    ← avg_const (fixed G (closed (rings L kem))) (fixed G (_ <$> _) true), ← Hops.Tool.Hyb.avg_add]
  refine avg_le_avg fun k _ => ?_
  rw [fixed_bind, fixed_bind, bind_true, bind_true, fixed_map, map_true, ← Hops.Tool.Hyb.avg_add]
  refine avg_le_avg fun κ _ => ?_
  by_cases u : bad κ
  · exact le_add_left ((PMF.coe_le_one ..).trans_eq (by simp [indB, u]))
  · rw [fixed_map, fixed_map, same G k κ u]; exact le_self_add
theorem cleared : Cleared := fun S E L kem F A ε pos right => by
  let f (test : Test E) (k : (Seat L → kem.EK) × (Seat L → Ring kem)) (κ : Keys) : Prog (Query kem.CT) Query.Ans Prop :=
    sample (unif (Fin (L.t 0 - 1) → RQ)) >>= fun a => let x (i : Party) := ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k
      remains F S test (fun l w m => ∀ y z, New w (Released w l y z) m) κ.table.pk x (A (fill 0 κ.table, k.1)) (begin F k κ x)
  have form (test) : forgeBy F S test A = (Env.random Query.law).Pr (closed (rings L kem) >>= fun k => drawing >>= f test k) := by
    refine (chance_remains F A test _).trans (congrArg (Env.random Query.law).Pr ?_)
    simp only [f, dealing, Hop.via_bind, via_sample, Hop.via_pure, then_assoc, pure_then]
  rw [form, form]
  refine near pos (fun G k κ u => congrArg (PMF.bind _) (funext fun a => remains_eq F G _ _ _ _ _ _ (.dealt ?_))) right
  exact fun c y m d ok => by_contra fun v => u ⟨c, y, m, d, ok, v⟩
end Graupel.Reshare.Moves.Outside
