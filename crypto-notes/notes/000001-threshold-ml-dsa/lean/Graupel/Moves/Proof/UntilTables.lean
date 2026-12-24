import Common.Tools.OracleTable
import Graupel.Adaptive.Whole.Proof.HopKeys
import Graupel.Moves.Proof.UntilLedger
/-! # Across resharing under adaptive corruption: the table of the PRF beside the tables of hidden keys -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common
variable {L : Line} {kem : Kem} {CT : Type} {l l' : List (Mark L CT)} {h h' : Label L CT} {k k' : Key} {x x' : PrfIn CT}
  {I I' : Option Digest → Prop}

/-- A point of the tables, with the map that reads the value for the input x from it. -/
abbrev At (L : Line) (x : PrfIn CT) := Σ z : Spot L CT, z.Ans → x.Ans
def signed (c : L.Place) : (x : PrfInput) → At L (PrfIn.base (CT := CT) x)
  | .pad i j k x => ⟨.pad c ((k, x), i, j), Wide.part k⟩
  | .gate i j d l => ⟨.gate ((i, j), d, l), id⟩
  | .coins i s u x => ⟨.coins ⟨c, i, s, u, x⟩, id⟩
/-- The point of a value under a hidden key, where I says which shares and runs belong to a sharing of the key. -/
def place (I : Option Digest → Prop) (h : Label L CT) (x : PrfIn CT) : At L x :=
  let rest : At L x := ⟨.own (.inl (.inr h, x)), id⟩
  match h, x, rest with
  | .coin (c, _) o, .base x, rest | .pair c o .., .base x, rest => if I o then signed c x else rest
  | _, .point rid lo hi _, rest => if I (some rid) then ⟨.deal (.inl (rid, lo.party, hi.party)), id⟩ else rest
  | .coin s o, .draw me fresh .blinds view, rest => if I o ∧ me = oldNo s.2 then ⟨.deal (.inr (s, view, fresh)), id⟩ else rest
  | .hk s, .coinKey .., _ => ⟨.own (.inr s), id⟩
  | _, _, rest => rest
/-- The point of a value under a name, or in the public table. -/
def spot (I : Option Digest → Prop) (k : Key) (x : PrfIn CT) : Option (Label L CT) → At L x
  | some h => place I h x
  | none => ⟨.own (.inl (.inl k, x)), id⟩
/-- The read of a point. -/
def At.read (z : At L x) : Prog (Spot L CT) Spot.Ans x.Ans := z.2 <$> call z.1
/-- Its law. -/
def At.law (z : At L x) : PMF x.Ans := z.1.law.map z.2
theorem secret_eq (v : Vault L kem) (h : Label L kem.CT) (k : Key) (x : PrfIn kem.CT) :
    (tabled call).secret v h k x = (place v.Inner h x).read := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with ⟨_ | _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;>
    first | rfl | (simp only [tabled, means, secret, place]; split <;> rfl)
theorem signed_law (c : L.Place) (x : PrfInput) : (signed (CT := CT) c x).law = x.dist := by
  rcases x with ⟨i, j, k, x⟩ | _ | _
  · exact Falls.Wide.part_law i j k x
  all_goals exact PMF.map_id _
theorem spot_law (I) (k : Key) (x : PrfIn CT) (r : Option (Label L CT)) : (spot I k x r).law = x.dist := by
  rcases r with _ | _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;>
    first | exact PMF.map_id _ | (simp only [spot, place]; split <;> first | exact PMF.map_id _ | exact signed_law ..)
theorem signed_inj {c c' : L.Place} {x x'} (e : (signed (CT := CT) c x).1 = (signed c' x').1) : x = x' := by
  cases x <;> cases x' <;> cases e <;> rfl
theorem signed_ne {c : L.Place} {x} : (∀ z, (signed (CT := CT) c x).1 ≠ .own z) ∧ ∀ z, (signed (CT := CT) c x).1 ≠ .deal z := by
  cases x <;> exact ⟨nofun, nofun⟩
/-- The five kinds of points. -/
theorem place_cases (I) (h : Label L CT) (x : PrfIn CT) : (place I h x).1 = .own (.inl (.inr h, x)) ∨
    (∃ c y, x = .base y ∧ (place I h x).1 = (signed c y).1) ∨
    (∃ rid lo hi pad, x = .point rid lo hi pad ∧ (place I h x).1 = .deal (.inl (rid, lo.party, hi.party))) ∨
    (∃ s fresh view, x = .draw (oldNo s.2) fresh .blinds view ∧ (place I h x).1 = .deal (.inr (s, view, fresh))) ∨
    ∃ s a b, h = .hk s ∧ x = .coinKey a b ∧ (place I h x).1 = .own (.inr s) := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;>
    first
    | exact .inl rfl
    | exact .inr (.inr (.inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩)))
    | (simp only [place]; split
       · first
         | exact .inr (.inl ⟨_, _, rfl, rfl⟩)
         | exact .inr (.inr (.inl ⟨_, _, _, _, rfl, rfl⟩))
         | (rename_i z; exact .inr (.inr (.inr (.inl ⟨_, _, _, by rw [z.2], rfl⟩))))
       · exact .inl rfl)
/-- Two inputs are not read at one point. -/
theorem Goes.inj {r r'} (c : Calm l) (a : Goes l k x r) (b : Goes l k' x' r') (e : (spot I k x r).1 = (spot I k' x' r').1) :
    (k, x) = (k', x') := by
  have pub {k x h x'} (e : (spot I k x (none : Option (Label L CT))).1 = (place I h x').1) : False := by
    rcases place_cases I h x' with z | ⟨_, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ | ⟨_, _, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ <;> rw [z] at e
    · cases e
    · exact signed_ne.1 _ e.symm
    all_goals cases e
  rcases r with _ | h <;> rcases r' with _ | h'
  · cases e; rfl
  · exact (pub e).elim
  · exact (pub e.symm).elim
  obtain ⟨y, t, a⟩ := a; obtain ⟨y', t', b⟩ := b
  have same (u : x = x') (n : ¬ Twofold x) : (k, x) = (k', x') := by
    subst u; obtain rfl := c.one_name a b (t'.trans t.symm) (not_twofold n t); rw [c.one_key a b]
  change (place I h x).1 = (place I h' x').1 at e
  rcases place_cases I h x with z | ⟨_, _, rfl, z⟩ | ⟨_, _, _, _, rfl, z⟩ | ⟨_, _, _, rfl, z⟩ | ⟨_, _, _, rfl, rfl, z⟩ <;>
    rcases place_cases I h' x' with z' | ⟨_, _, rfl, z'⟩ | ⟨_, _, _, _, rfl, z'⟩ | ⟨_, _, _, rfl, z'⟩ | ⟨_, _, _, rfl, rfl, z'⟩ <;>
    rw [z, z'] at e <;> first | exact (signed_ne.1 _ e).elim | exact (signed_ne.1 _ e.symm).elim | exact (signed_ne.2 _ e).elim |
      exact (signed_ne.2 _ e.symm).elim | exact same (by rw [signed_inj e]) id | skip
  all_goals simp only [Spot.own.injEq, Spot.deal.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl⟩ := e; rw [c.one_key a b]
  · obtain ⟨rfl, u, v⟩ := e
    obtain rfl := Single.eq (by trivial) t; obtain rfl := Single.eq (by trivial) t'
    obtain ⟨rfl, w⟩ := Prod.mk.inj (c.one_stream a b u.symm v.symm)
    rw [c.one_key a b, w]
  · obtain ⟨rfl, rfl, rfl⟩ := e; exact same rfl id
  · subst e
    obtain rfl := Single.eq (by trivial) t; obtain rfl := Single.eq (by trivial) t'
    cases c.one_kept (c.kept a) (c.kept b); rfl

/-- Each value of the PRF lies at its point, and each point that was read holds the value of an input. -/
structure Tabs (I : Option Digest → Prop) (l : List (Mark L CT)) (T : Tab fun z : Key × PrfIn CT => z.2.Ans)
    (H : Tab (Spot.Ans (L := L) (CT := CT))) : Prop where
  real : ∀ k x a, T (k, x) = some a → ∃ r, Goes l k x r ∧ (H (spot I k x r).1).map (spot I k x r).2 = some a
  hidden : ∀ z, H z ≠ none → ∃ k x r, Goes l k x r ∧ (spot I k x r).1 = z ∧ T (k, x) ≠ none
variable {T : Tab fun z : Key × PrfIn CT => z.2.Ans} {H : Tab (Spot.Ans (L := L) (CT := CT))}
theorem Tabs.move (t : Tabs I l T H) (m : ∀ k x r, Goes l k x r → Goes l' k x r ∧ spot I' k x r = spot I k x r) : Tabs I' l' T H where
  real k x a e := let ⟨r, g, z⟩ := t.real k x a e; ⟨r, (m k x r g).1, (m k x r g).2 ▸ z⟩
  hidden z e := let ⟨k, x, r, g, u, v⟩ := t.hidden z e; ⟨k, x, r, (m k x r g).1, (m k x r g).2 ▸ u, v⟩
theorem Tabs.append (t : Tabs I l T H) (c : Calm (l' ++ l)) : Tabs I (l' ++ l) T H := t.move fun _ _ _ g => ⟨g.append c, rfl⟩
theorem update_tab {Z : Type} {V : Z → Type} (T : Tab V) {z z' : Z} (u : z' ≠ z) (v) : update T z v z' = T z' := update_of_ne u _ _
/-- A read of the PRF and a read of the input's point give one value. -/
theorem Tabs.read {r} (t : Tabs I l T H) (c : Calm l) (g : Goes l k x r) :
    Coupled (fun a b => a.1 = b.1 ∧ Tabs I l a.2 b.2) 1 0 (ro (fun z : Key × PrfIn CT => z.2.dist) (k, x) T)
      (lawWith (ro Spot.law) (spot I k x r).read H) := by
  rw [At.read, lawWith_map, lawWith_call]
  rcases e : T (k, x) with _ | a
  · have n : H (spot I k x r).1 = none := by
      by_contra n
      obtain ⟨k', x', r', g', u, v⟩ := t.hidden _ n
      exact v ((g'.inj c g u) ▸ e)
    rw [ro_none _ e, ro_none _ n, ← spot_law I k x r, At.law, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro b _ rfl
    refine ⟨rfl, fun k' x' a w => ?_, fun z w => ?_⟩
    · by_cases u : (k', x') = (k, x)
      · cases u; exact ⟨r, g, by simpa using w⟩
      · obtain ⟨r', g', z⟩ := t.real k' x' a ((update_tab T u _).symm.trans w)
        refine ⟨r', g', (congrArg _ (update_of_ne (fun v => ?_) _ _)).trans z⟩
        exact u (g'.inj c g v)
    · by_cases u : z = (spot I k x r).1
      · exact ⟨k, x, r, g, u.symm, by simp⟩
      · obtain ⟨k', x', r', g', v, v'⟩ := t.hidden z (by simpa [update_of_ne u] using w)
        refine ⟨k', x', r', g', v, ?_⟩
        by_cases u' : (k', x') = (k, x)
        · cases u'; simp
        · exact (update_tab T u' _).trans_ne v'
  · obtain ⟨r', g', z⟩ := t.real k x a e
    obtain rfl := g'.unique c g
    obtain ⟨b, u, rfl⟩ := Option.map_eq_some_iff.1 z
    rw [ro_some _ e, ro_some _ u, PMF.pure_map]
    exact Coupled.pure ⟨rfl, t⟩
end Graupel.Reshare.Moves
