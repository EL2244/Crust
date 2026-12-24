import Model.PH.Plea
import Model.PH.Keys
/-! A row under notes against the row of its owner. -/
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}

/-- Committee, numbers of two stored shares, keeper, owner, other end, name, digest, row and slots. -/
structure Copy where
  (d a b : Nat)
  (l i j : Fin 128)
  (name dg : Y)
  fps : List Bytes
  slots : Id → Bytes
/-- held at the keeper, then the rows of both ends. The bits: held says 1 and the honest owner gives another row; the rows differ on the pair. -/
noncomputable def askHeld (U : Setup) (o : Copy) : Prog (RCmd K) (RAns K) (Copy × Bool × Bool) :=
  .ask (.hear (o.d, o.l) o.name (.held (oldId o.i) o.dg o.slots)) fun a => .ask (.hear (o.d, o.i) o.name .row) fun r =>
    .ask (.hear (o.d, o.j) o.name .row) fun r' => .ret (o, decide (a = .said [[1]] ∧ (U.com o.d).bad o.i = false ∧ ∀ ns, r ≠ .said [o.fps.flatten, ns]),
      decide (o.j ≠ o.i ∧ r ≠ .quiet ∧ r' ≠ .quiet ∧ fpIn (U.com o.d) o.i o.j r ≠ fpIn (U.com o.d) o.j o.i r'))
/-- The keys for j in two stored shares of one name. -/
noncomputable def twins (U : Setup) (o : Copy) (s : RWorld K) : List (Nat × Nat) :=
  match (s.disk (o.d, o.i))[o.a]?, (s.disk (o.d, o.i))[o.b]? with
  | some x, some y => if x.name = y.name ∧ o.j.val < (U.com o.d).N ∧ o.j ≠ o.i ∧ (U.com o.d).bad o.i = false ∧ o.i.val < (U.com o.d).N then
      [(x.pk (oldId o.j), y.pk (oldId o.j))] else []
  | _, _ => []
noncomputable def finHeld (U : Setup) (_ : Env) (y : Copy × Bool × Bool) (s : RWorld K) : BP K Bool :=
  (hashP (.rowd y.1.name (oldId y.1.i) y.1.fps)).bind fun v => (unlike (twins U y.1 s)).map fun u => y.2.1 && decide (v = y.1.dg) || y.2.2 || u
theorem mem_twins {U : Setup} {o : Copy} {s : RWorld K} {e} (m : e ∈ twins U o s) : twins U o s = [e] ∧ ∃ x ∈ s.disk (o.d, o.i), ∃ y ∈ s.disk (o.d, o.i),
    (x.name = y.name ∧ o.j.val < (U.com o.d).N ∧ o.j ≠ o.i ∧ (U.com o.d).bad o.i = false ∧ o.i.val < (U.com o.d).N) ∧
      e = (x.pk (oldId o.j), y.pk (oldId o.j)) := by
  unfold twins at m ⊢
  split at m
  case h_2 => cases m
  next x y a b =>
  split at m
  case isFalse => cases m
  next c =>
  cases List.mem_singleton.1 m
  exact ⟨if_pos c, x, List.mem_of_getElem? a, y, List.mem_of_getElem? b, c, rfl⟩
/-- The call makes no note. -/
def NoNote : BQ K → Prop
  | .eval _ u => ∀ cx a b who, u ≠ noteCall cx a b who
  | _ => True
end E2E.RO
