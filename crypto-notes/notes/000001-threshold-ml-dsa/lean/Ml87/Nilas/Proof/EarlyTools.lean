import Ml87.Nilas.Proof.Labels
import Ml87.Nilas.Proof.Runs
import Ml87.ShortLived.Proof.Until
import Ml87.Nilas.Proof.Eval
-- A copy of `Nilas.Proof.EarlyTools` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The real game and the early box on one family of oracles, and records without the values that the box still holds -/
noncomputable section
namespace Nilas.Plan.Early
open Common Common.Hop ShortLived Classical Function
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α β : Type}

theorem fixed_leaves {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {X : α → Prop} {p : Prog Z V α} (h : Leaves X p) :
    ∀ a ∈ (fixed g p).support, X a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw q k ih =>
    intro b hb
    have e : fixed g (.draw q k) = q.bind fun c => fixed g (k c) := (fixed_bind g (sample q) k).trans (by
      rw [show fixed g (sample q : Prog Z V _) = q from PMF.bind_pure q])
    rw [e, PMF.mem_support_bind_iff] at hb
    obtain ⟨c, -, hc⟩ := hb
    exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (q : PMF α) : fixed g (sample q : Prog Z V α) = q :=
  PMF.bind_pure q

variable (P I)
/-- The protocol's points, and the points of the box's oracle. -/
abbrev Both := Two (Point.Ans (IK := I.PK) (b := P.b)) fun p : Label × Seed => Dig × p.1.Pd P.b
/-- Where each point of the real game lies in this family. -/
def spot : Point I.PK P.b → Point I.PK P.b ⊕ Label × Seed
  | .share h i op => .inr (.share h i, op)
  | .nonce kid i op => .inr (.nonce kid i, op)
  | x => .inl x
def back : (x : Point I.PK P.b) → Both P I (spot P I x) → x.Ans
  | .h _, v | .list _, v | .share .., v | .key .., v | .turn _, v | .nonce .., v | .spin .., v => v
def relabel (x : Point I.PK P.b) : Prog _ (Both P I) x.Ans := back P I x <$> call (spot P I x)
def bothLaw : (z : Point I.PK P.b ⊕ Label × Seed) → PMF (Both P I z) := laws Point.law fun _ => unif _
variable {P I}
theorem spot_injective : Injective (spot P I) := by
  intro x y e
  cases x <;> cases y <;> simp_all [spot]
theorem keep (p : Code I.PK P.b α) :
    lazy (bothLaw P I) (p.via (relabel P I)) (fun _ => none) = lazy Point.law p fun _ => none :=
  Hop.tables.1 _ _ _ _ _ Point.law (bothLaw P I) (spot P I) (back P I) p spot_injective fun z => by
    cases z <;> exact PMF.map_id _

variable (g : (z : Point I.PK P.b ⊕ Label × Seed) → Both P I z)
/-- The table of the real game's points. -/
def seen (x : Point I.PK P.b) : x.Ans := back P I x (g (spot P I x))
theorem fixed_relabel (p : Code I.PK P.b α) : fixed g (p.via (relabel P I)) = fixed (seen g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih =>
    exact (fixed_bind g (sample q) _).trans ((congrArg₂ _ ((fixed_sample ..).trans (fixed_sample ..).symm)
      (funext ih)).trans (fixed_bind (seen g) (sample q) k).symm)
  | ask x k ih => exact ih _
end Nilas.Plan.Early

namespace Nilas.Plan.Early
open Common Common.Hop ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK : Type} {b : ℕ} {α : Type}

/-- An unbound nonce without its value and opening. -/
def blankNonce (e : Nonce b) : Nonce b := if e.bound = none then ⟨0, 0, e.cm, none⟩ else e
/-- A run without its share and opening before Open, and without the values and openings of its unbound nonces. -/
def blankRun (r : Run IK b) : Run IK b :=
  { r with s := if r.opened.isSome then r.s else 0, op := if r.opened.isSome then r.op else 0,
           nonces := fun k => (r.nonces k).map blankNonce }
variable {u : ℕ}
theorem update_nonces (ns : ℕ → Option (Nonce b)) (n : ℕ) (x : Option (Nonce b)) :
    update (fun k => (ns k).map blankNonce) n (x.map blankNonce) = fun k => (update ns n x k).map blankNonce := by
  funext k
  by_cases c : k = n
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c]

/-! ## Steps that do not read these values -/
theorem ite_map {Q β : Type} {R : Q → Type} {c : Prop} {i i' : Decidable c} {f : α → β} {p q : Prog Q R β} {p' q' : Prog Q R α}
    (h : c → p = f <$> p') (h' : ¬ c → q = f <$> q') : @ite _ c i p q = f <$> @ite _ c i' p' q' := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
theorem bind_map {Q β γ : Type} {R : Q → Type} {f : α → β} {p : Prog Q R γ} {k : γ → Prog Q R β} {k' : γ → Prog Q R α}
    (h : ∀ x, k x = f <$> k' x) : p >>= k = f <$> (p >>= k') := (congrArg _ (funext h)).trans (Law.bind_assoc ..).symm
variable (a : Rho × Mat)
theorem finish_blank (ops) (r : Run IK P.b) :
    finish P a ops (blankRun r) = (fun x => (x.1, blankRun x.2)) <$> finish P a ops r := by
  obtain ⟨p, L, h, i, s, op, cm, opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  cases opened <;> cases key <;> try rfl
  exact ite_map (fun _ => rfl) fun _ => bind_map fun got => ite_map (fun _ => rfl) fun _ => rfl
theorem answer_blank (n ops) (r : Run IK P.b) :
    answer P a n ops (blankRun r) = (fun x => (x.1, blankRun x.2)) <$> answer P a n ops r := by
  obtain ⟨p, L, h, i, s, op, cm, opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  have e := update_nonces nonces n none
  rcases opened with _ | o
  · rfl
  rcases hn : nonces n with _ | ⟨y, op', cm', _ | β⟩
  · simp only [answer, blankRun, hn]; rfl
  · simp only [answer, blankRun, hn, Option.map_some, blankNonce, if_true]; rfl
  simp only [answer, blankRun, hn, Option.map_some, blankNonce, reduceCtorEq, if_false, Option.isSome_some, if_true]
  split_ifs <;> try rfl
  refine Eq.trans (congrArg _ (funext fun got => ?_)) (Law.bind_assoc ..).symm
  split_ifs
  · exact congrArg (fun ns => pure (_, Run.mk p L h i s op cm _ key ns made count answered ledger _)) e
  · refine Eq.trans (congrArg _ (funext fun x => ?_)) (Law.bind_assoc ..).symm
    split_ifs
    · exact congrArg (fun ns => pure (_, Run.mk p L h i s op cm _ key ns made count _ _ _)) e
    · exact congrArg (fun ns => pure (_, Run.mk p L h i s op cm _ key ns made count answered ledger _)) e
end Nilas.Plan.Early

namespace Nilas.Plan.Early
open Common Common.Hop ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK : Type} {b u : ℕ} {α : Type}

/-- A step that adds nothing for the box to hold. -/
def Shrinks (r r' : Run IK b) : Prop := r'.made = r.made ∧ r'.opened = r.opened ∧ r'.op = r.op ∧ r'.s = r.s ∧
  ∀ k x, r'.nonces k = some x → r.nonces k = some x
theorem Shrinks.refl (r : Run IK b) : Shrinks r r := ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩

variable (a : Rho × Mat)
theorem shrinks_finish (ops) (r : Run IK P.b) : Leaves (fun x => Shrinks r x.2) (finish P a ops r) := by
  unfold finish; split
  · exact leaves_ite (fun _ => Shrinks.refl r) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => Shrinks.refl r) fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  · exact Shrinks.refl r
theorem shrinks_answer (n ops) (r : Run IK P.b) : Leaves (fun x => Shrinks r x.2) (answer P a n ops r) := by
  have e (k x) (h : update r.nonces n none k = some x) : r.nonces k = some x := by
    by_cases c : k = n
    · subst c; simp at h
    · rwa [update_of_ne c] at h
  unfold answer; split
  · exact leaves_ite (fun _ => Shrinks.refl r) fun _ => leaves_ite (fun _ => Shrinks.refl r) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => ⟨rfl, rfl, rfl, rfl, e⟩) fun _ => leaves_seq _ fun _ =>
        leaves_ite (fun _ => ⟨rfl, rfl, rfl, rfl, e⟩) fun _ => ⟨rfl, rfl, rfl, rfl, e⟩
  · exact Shrinks.refl r
theorem leaves_step {X : State P I → Prop} {x : Move P I} {s : Held P I} (h : Leaves (fun y => X y.2) (host P I s.1.1 x s.2)) :
    Leaves (fun y => y.2.1 = s.1 ∧ X y.2.2) (step P I x s) := Hop.leaves_bind (leaves_via h _) fun _ k => ⟨rfl, k⟩

/-! ## Open and Reveal on a run and on its blank record -/
variable (o : (x : Point IK P.b) → x.Ans)
theorem open_pair (S ds salt sum terms) (r : Run IK P.b) :
    (∃ err, eval o («open» P S ds salt sum terms r) = (.error err, r) ∧
      eval o («open» P S ds salt sum terms (blankRun r)) = (.error err, blankRun r)) ∨
    r.opened = none ∧ ∃ k, eval o («open» P S ds salt sum terms r) = (.ok r.op, { r with opened := some k }) ∧
      eval o («open» P S ds salt sum terms (blankRun r)) = (.ok (blankRun r).op, { blankRun r with opened := some k }) := by
  have e : «open» P S ds salt sum terms (blankRun r) = (fun x => (x.1.map fun _ => (blankRun r).op,
      { blankRun r with opened := x.2.opened })) <$> «open» P S ds salt sum terms r :=
    ite_map (fun _ => rfl) fun _ => ite_map (fun _ => rfl) fun _ => ite_map (fun _ => rfl) fun _ =>
      ite_map (fun _ => rfl) fun _ => rfl
  rw [e, eval_map]
  rcases eval_open o S ds salt sum terms r with ⟨err, h⟩ | ⟨n, -, -, -, h⟩ <;> rw [h]
  · exact .inl ⟨err, rfl, rfl⟩
  · exact .inr ⟨n, _, rfl, rfl⟩
def RevealPair (r : Run IK b) (n : ℕ) (x x' : Result IK b Seed) : Prop :=
  (∃ err, x = (.error err, r) ∧ x' = (.error err, blankRun r)) ∨
  ∃ y op cm β, r.nonces n = some ⟨y, op, cm, none⟩ ∧
    x = (.ok op, { r with nonces := update r.nonces n (some ⟨y, op, cm, some β⟩), count := r.count + 1 }) ∧
    x' = (.ok 0, { blankRun r with nonces := update (blankRun r).nonces n (some ⟨0, 0, cm, some β⟩), count := r.count + 1 })
theorem pair_ite {r : Run IK P.b} {n : ℕ} {c : Prop} {i i' : Decidable c} {p q p' q' : Code IK P.b (Result IK P.b Seed)}
    (h : c → RevealPair r n (eval o p) (eval o p')) (h' : ¬ c → RevealPair r n (eval o q) (eval o q')) :
    RevealPair r n (eval o (@ite _ c i p q)) (eval o (@ite _ c i' p' q')) := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
theorem reveal_pair (n salt ds sum ctx M) (r : Run IK P.b) : RevealPair r n (eval o (reveal P a n salt ds sum ctx M r))
    (eval o (reveal P a n salt ds sum ctx M (blankRun r))) := by
  have no (err) : RevealPair r n (.error err, r) (.error err, blankRun r) := .inl ⟨err, rfl, rfl⟩
  have hb : (blankRun r).nonces n = (r.nonces n).map blankNonce := rfl
  unfold reveal
  rw [hb]
  obtain ⟨p, L, h, i, s, op₀, cm₀, opened, key, nonces, made, count, answered, ledger, spent⟩ := r
  rcases opened with _ | k
  · exact no _
  rcases key with _ | t
  · exact no _
  dsimp only [blankRun] at no ⊢
  rcases hn : nonces n with _ | ⟨y, op, cm, _ | β⟩
  · exact no _
  · rw [Option.map_some, blankNonce, if_pos rfl]
    refine pair_ite o (fun _ => no _) fun _ => ?_
    refine pair_ite o (fun _ => no _) fun _ => ?_
    refine pair_ite o (fun _ => no _) fun _ => ?_
    refine pair_ite o (fun _ => no _) fun _ => ?_
    exact Or.inr ⟨y, op, cm, _, hn, rfl, rfl⟩
  · rw [Option.map_some, blankNonce, if_neg (by simp)]
    refine pair_ite o (fun _ => no _) fun _ => ?_
    refine pair_ite o (fun _ => no _) fun h => ?_
    exact (h fun c => by cases c.1).elim
/-- A request to a run whose step draws nothing. -/
theorem fixed_onRun (o : (x : Point I.PK P.b) → x.Ans) {g : State P I} {ℓ r} (hr : g.runs ℓ = some r) (c : r.p ∉ g.corrupt)
    {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} (h : NoDraw (f r)) (keys) :
    fixed o ((onRun P I ℓ g f).via (signing P I keys)) =
      .pure ((eval o (f r)).1, { g with runs := update g.runs ℓ (some (eval o (f r)).2) }) := by
  simp only [onRun, hr]
  rw [if_neg c, Hop.via_bind, lift_via, fixed_bind, fixed_eval o h, PMF.pure_bind]; rfl
end Nilas.Plan.Early

namespace Nilas.Plan.Early
open Common Common.Hop ShortLived Classical Function
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {u : ℕ}

theorem same_runs {g : State P I} {r} (h : g.runs u = some r) : update g.runs u (some r) = g.runs := by
  rw [← h, update_eq_self]
theorem avg_two {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) (F : γ → ℝ≥0∞) :
    avg (p.bind fun a => q.bind fun b => .pure (f a b)) F = avg p fun a => avg q fun b => F (f a b) :=
  (Key.avg_bind' ..).trans (congrArg _ (funext fun _ => (Key.avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))))
theorem two_draws {α β γ γ' δ : Type} {p : PMF α} {q : PMF β} {f : α → β → γ} {f' : α → β → γ'} {k : γ' → PMF δ} {F F'}
    (h : ∀ a b, F (f a b) ≤ avg (k (f' a b)) F') : avg (p.bind fun a => q.bind fun b => .pure (f a b)) F ≤
      avg ((p.bind fun a => q.bind fun b => .pure (f' a b)).bind k) F' := by
  rw [Key.avg_bind' _ k, avg_two, avg_two]
  exact avg_le_avg fun a _ => avg_le_avg fun b _ => h a b
theorem const_draws {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → β → γ} {F c} (h : ∀ a b, F (f a b) ≤ c) :
    avg (p.bind fun a => q.bind fun b => .pure (f a b)) F ≤ c := by
  rw [avg_two]
  exact (avg_le_avg fun a _ => (avg_le_avg fun b _ => h a b).trans (avg_const ..).le).trans (avg_const ..).le

end Nilas.Plan.Early

namespace Nilas.Plan
open Common Common.Hop ShortLived Classical Function
open scoped ENNReal
namespace Early
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {u : ℕ}

theorem first_start (n : ℕ) : Leaves (fun y => ∃ keys, y.2.2 = ⟨keys, [], fun _ => none, 0, []⟩) (first P I n) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨_, rfl⟩
instance : ∀ z, Countable (Both P I z)
  | .inl x => inferInstanceAs (Countable x.Ans)
  | .inr p => inferInstanceAs (Countable (Dig × p.1.Pd P.b))
end Early
open Early

end Nilas.Plan
