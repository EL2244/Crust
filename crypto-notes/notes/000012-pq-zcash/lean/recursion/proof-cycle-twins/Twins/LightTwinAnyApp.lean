import Twins.UnfoldingLastStep
import Twins.JoinFurtherTables
import Twins.ToyBindingsRuns
import Twins.ToyCompleteness
/-! A light twin for any application (ok, out) that is code: up to a children, pairs at fixed places. -/
open Classical
noncomputable section
namespace LazyTwins.ApplicationToy
open Sys
/-- root, λ, value of the header cell, value of the step cell -/
abbrev Kd (K : Type) := ℕ × K × (K × K) × K × K
structure Rec (K St : Type) where (s : St) (w f : K × K) (ks : List (Kd K))
inductive C (K St : Type) | step (d : Bool) (n : ℕ) (p : K) (m : K × K × List K) | hdr (rk r : ℕ) | rcd (R : Rec K St)
abbrev T (K St : Type) : Ty :=
  { C := C K St, V := K × K, G := K, Key := Unit, Id := Unit, PD := Unit, FD := Unit, M := K × K × List K, Col := Unit,
    Root := ℕ, Acc := Unit, Rec := Rec K St, Y := Unit, Pad := Unit, F := K, Pt := K × K × K, H := Unit, Cl := Unit,
    W := Option (Rec K St), Tst := K × K }
variable {K St : Type} [Field K] (ok : St → List ℕ → Prop) (out : St → ℕ) (a : ℕ) (s0 : St)
def nd (k : Kd K) : Node (T K St) := ⟨(), 0, k.1, (), k.2.1, 0, (), [(k.2.2.1.1, k.2.1, [])], fun _ => [], fun _ => ((), [])⟩
def lk (k : Kd K) : Link (T K St) := ⟨(), k.2.1, (k.2.2.1.1, k.2.2.2), 0⟩
def cells (k : Kd K) : L (T K St) := [(.hdr 0 k.1, k.2.2.1), (.step true 0 0 (k.2.2.1.1, k.2.1, []), k.2.2.2)]
def fm (ks : List (Kd K)) : K × K × List K := (0, 0, ks.map (·.2.2.2.1))
def chk (g : K) (R : Rec K St) : Prop := R.w.1 = g ∧ ok R.s (R.ks.map (·.1)) ∧ R.ks.length ≤ a
def S : Sys (T K St) :=
  { dg := Prod.fst, zero := 0, col0 := (), reg := (), kdf := fun _ _ => none, ks := fun _ => none,
    enc := fun _ e => match e with
      | .step d n p m => some (.step d.isLeft n p m) | .hdr _ rk _ r _ => some (.hdr rk r) | .rcd _ R => some (.rcd R) | _ => none
    dom := fun _ _ => (), fdom := fun _ _ => (), leaf := fun _ => false, len := fun _ => 0,
    st := fun m => (⟨(), 0, .inl m.1⟩, m.2.1), rt := fun _ _ _ => none, ht := fun _ _ => 0,
    kn := fun _ _ _ m => (m.2.2.take a).map fun g => ((), 0, g), pd := fun _ _ _ => none, mix := fun _ _ => 0,
    fh := fun _ ms => ms.flatMap fun m => m.2.2.map fun _ => (), qs := fun _ _ => [],
    dec := fun _ _ _ v0 _ => v0 = 0, xi := fun _ t => (t.head?.map fun y => (y.1.1, y.2)).getD 0
    ev := fun R x => if chk ok a x.1 R then 0 else x.2.2
    claims := fun _ _ _ => [], bad := fun _ _ m s v => (∃ R ∈ s.1, ¬ chk ok a m.1 R) ∧ v.2 = 0,
    Ext := fun t => t.head?.bind (·.2.1.1)
    accCl := fun _ _ => (), tru := fun _ => True, fdec := fun _ _ _ _ _ => True, fbad := fun _ _ _ _ _ => False,
    valid := fun s W => ∃ g, s = ⟨(), 0, .inl g⟩ ∧ ∃ R ∈ W, chk ok a g R, Lam := fun _ W => W.getD ⟨s0, 0, 0, []⟩,
    frame := fun _ W => let R := W.getD ⟨s0, 0, 0, []⟩; ⟨(), out R.s, (), R.ks.map nd, [fm R.ks], (), ()⟩
    pairs := fun _ R => (.hdr 0 (out R.s), R.w) :: (.step false 0 0 (fm R.ks), R.f) :: R.ks.flatMap cells
    ok := fun t v => v = t, links := fun _ R => R.ks.map lk, allow := fun _ _ => True,
    app := fun _ W rs => let R := W.getD ⟨s0, 0, 0, []⟩; (test (ok R.s rs)).bind fun _ => .ret (out R.s)
    trap := fun _ _ => False, isApp := fun _ => False, cst := [] }
def b0 : Com (T K St) := ⟨fun _ => False, fun _ => 0, fun x => (0, x.2.1), fun _ => (0, 0, []), fun _ _ _ => [], fun _ _ _ _ => False, fun _ _ _ => True⟩
/-- **the honest prover** of a derivation (last step first): four calls a step; each step sits over all earlier ones -/
def hon : List St → P (T K St) (List (Kd K) × Log (Link (T K St)) (Rcd (T K St)))
  | [] => .ret ([], [])
  | s :: ds => (hon ds).bind fun x => .call (.hdr 0 (out s)) fun w => .call (.step false 0 0 (fm x.1)) fun f =>
      .call (.rcd ⟨s, w, f, x.1⟩) fun l => .call (.step true 0 0 (w.1, l.1, [])) fun z =>
        .ret ((out s, l.1, w, z) :: x.1, (lk (out s, l.1, w, z), .inl ⟨s, w, f, x.1⟩) :: x.2)
def Der : List St → Prop | [] => True | s :: ds => ok s (ds.map out) ∧ Der ds
variable {ok out a s0} {B : C K St → Option (K × K)}
theorem ver_ok {k : Kd K} (h : ∀ q ∈ cells k, B q.1 = some q.2) :
    run B ((S ok out a s0).ver () (nd k)) = some (k.2.2.2.1, [((k.2.2.1.1, k.2.1, []), k.2.2.2)]) :=
  run_bind_some.2 ⟨none, rfl, run_bind_some.2 ⟨_, call_ok (h _ List.mem_cons_self), run_bind_some.2 ⟨(), run_test.2 ⟨rfl, rfl⟩,
    run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨_, call_ok (h _ (.tail _ List.mem_cons_self)), rfl⟩⟩,
      run_bind_some.2 ⟨(), rfl, run_bind_some.2 ⟨(), run_test.2 rfl, rfl⟩⟩⟩⟩⟩⟩
theorem sound : (S (K := K) ok out a s0).SoundBoth b0 where
  noclaim _ _ _ _ := rfl
  HFold _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  HGates := by
    rintro O _ _ - ⟨_, rfl, R, rfl, rfl, c, l⟩ t
    have m : ∀ q ∈ (S ok out a s0).pairs () R, on O ((S ok out a s0).pairs () R) q.1 = some q.2 := fun q h => by
      rw [on, if_pos ⟨_, h, rfl⟩]; exact congrArg _ (t _ h)
    have V := fun k (h : k ∈ R.ks) => ver_ok (ok := ok) (out := out) (a := a) (s0 := s0) fun q x =>
      m q (.tail _ (.tail _ (List.mem_flatMap.2 ⟨k, h, x⟩)))
    refine ⟨⟨fun c => (run (on O ((S ok out a s0).pairs () R)) ((S ok out a s0).ver () c)).getD (0, []),
      call_ok (m _ List.mem_cons_self), nofun, trivial, fun c h => ?_, ?_, fun _ => ?_⟩,
      .inl (run_bind_some.2 ⟨(), run_test.2 (by erw [List.map_map]; exact c), rfl⟩)⟩
    · obtain ⟨k, h', rfl⟩ := List.mem_map.1 h
      exact ⟨le_rfl, (V k h').trans (by rw [V k h']; rfl)⟩
    · erw [List.map_map]
      exact List.map_congr_left fun k h => by simp only [Function.comp, V k h]; rfl
    · refine run_bind_some.2 ⟨none, rfl, run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨_,
        call_ok (m _ (.tail _ List.mem_cons_self)), rfl⟩⟩, run_bind_some.2 ⟨none, rfl, run_test.2 ⟨?_, ?_, trivial⟩⟩⟩⟩
      · change ((R.ks.map _).take a).map _ = ((R.ks.map nd).filter fun _ => true).map _
        rw [List.take_of_length_le (by simpa), List.filter_true, List.map_map, List.map_map]
        exact List.map_congr_left fun k h => by simp only [Function.comp, V k h]; rfl
      · change (R.ks.map _).map _ ++ [] = ((R.ks.map nd).filter fun _ => true).map _
        rw [List.filter_true, List.map_map, List.map_map, List.append_nil]; rfl
  norec i R q m e := by
    obtain ⟨c, v⟩ := q; cases e
    simp [S, cells] at m
  an _ := ⟨le_rfl, fun _ => rfl⟩
  HHashed s lam R t v0 _ _ p r e := by
    obtain ⟨l, g, d, -, n⟩ := p
    rcases t with _ | ⟨⟨m, ⟨_, o⟩, v⟩, _ | _⟩ <;> cases l
    cases g; cases d; cases r
    exact ⟨⟨_, rfl, _, rfl, by_contra fun x => n.1 ⟨⟨_, rfl, x⟩, (e.trans (if_neg x)).symm⟩⟩, rfl⟩
  HCommitted _ _ _ _ _ n := n.elim
  code _ _ _ _ _ n := n.elim
  tag i t x e y _ := by cases t <;> cases e; rfl
  am _ _ n := n.elim
theorem keys {D} : (S (K := K) ok out a s0).Keys D where
  inj e e' c x y := by
    rcases e with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases x <;>
      rcases e' with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> cases y <;> rfl
  key _ := rfl
  cst := List.nil_subset _
theorem hon_ends {ds D r E} (x : Ends (hon (K := K) out ds) D r E) : r.isSome ∧ E.length ≤ D.length + 4 * ds.length := by
  have c : ∀ {α c k n}, (∀ v D r E, Ends (k v) D r E → r.isSome ∧ E.length ≤ D.length + n) →
      ∀ D r E, Ends (.call c k : P (T K St) α) D r E → r.isSome ∧ E.length ≤ D.length + (n + 1) := fun h D r E y => by
    cases y with
    | old _ y => exact (h _ _ _ _ y).imp_right (by omega)
    | new _ y => exact (h _ _ _ _ y).imp_right (by simp; omega)
  induction ds generalizing r E with
  | nil => cases x; simp
  | cons s ds ih =>
    rcases x.of_bind with y | ⟨_, _, y, z⟩
    · cases (ih y).1
    · exact (c (fun _ => c fun _ => c fun _ => c (n := 0) fun _ _ _ _ y => by cases y; simp) _ _ _ z).imp_right fun l => by
        have := (ih y).2; simp only [List.length_cons]; omega
theorem hon_ok {ds x} (d : Der ok out ds) (l : ds.length ≤ a + 1) (h : run B (hon out ds) = some x) : x.1.map (·.1) = ds.map out ∧
    (S ok out a s0).FiledBoth b0 B x.2 ∧ ∀ k ∈ x.1, (∀ q ∈ cells k, B q.1 = some q.2) ∧ ∃ y, (lk k, y) ∈ x.2 := by
  induction ds generalizing x with
  | nil => cases h; exact ⟨rfl, nofun, nofun⟩
  | cons s ds ih =>
    simp only [hon, run_bind_some, run_call, Option.bind_eq_some_iff, run_ret, Option.some.injEq] at h
    obtain ⟨x, h, w, h1, f, h2, m, h3, z, h4, rfl⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih d.2 (by simp at l; omega) h
    have up : ∀ {j}, (∃ y, (j, y) ∈ x.2) → ∀ p, ∃ y, (j, y) ∈ p :: x.2 := fun ⟨y, e⟩ _ => ⟨y, .tail _ e⟩
    refine ⟨congrArg _ i1, List.forall_mem_cons.2 ⟨⟨run_bind_some.2 ⟨m, call_ok h3, run_bind_some.2 ⟨(), run_test.2 ⟨rfl,
      (if_pos ⟨rfl, i1 ▸ d.1, ?_⟩).symm, id⟩, rfl⟩⟩, List.forall_mem_cons.2 ⟨⟨_, h1, rfl⟩, List.forall_mem_cons.2 ⟨⟨_, h2, rfl⟩,
        fun q e => let ⟨k, e1, e2⟩ := List.mem_flatMap.1 e; ⟨_, (i3 k e1).1 q e2, rfl⟩⟩⟩,
      fun j e => let ⟨k, e1, e2⟩ := List.mem_map.1 e; up (e2 ▸ (i3 k e1).2) _⟩,
      fun y e => ⟨(i2 y e).1, (i2 y e).2.1, fun j n => up ((i2 y e).2.2 j n) _⟩⟩,
      List.forall_mem_cons.2 ⟨⟨by simp [cells, h1, h4], _, List.mem_cons_self⟩, fun k e => ⟨(i3 k e).1, up (i3 k e).2 _⟩⟩⟩
    have := congrArg List.length i1
    simp at this l ⊢; omega
/-- **Completeness** for the toy: on a valid derivation of at most a + 1 steps, every run of the prover ends with each output accepted -/
theorem complete {ds D r E} (d : Der ok out ds) (l : ds.length ≤ a + 1) (x : Ends (hon (K := K) out ds) D r E) :
    ∃ y ∈ r, ∀ v ∈ ds.map out, ∃ k ∈ y.1, k.1 = v ∧ (S ok out a s0).AccBoth b0 E (nd k) := by
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (hon_ends x).1
  obtain ⟨i1, i2, i3⟩ := hon_ok (s0 := s0) d l x.ran
  refine ⟨y, rfl, fun v m => ?_⟩
  obtain ⟨k, k1, k2⟩ := List.mem_map.1 (i1 ▸ m)
  obtain ⟨c, _, e⟩ := i3 k k1
  exact ⟨k, k1, k2, accBoth_ok i2 ⟨ver_ok c, nofun, fun _ => trivial⟩ e⟩
variable [Fintype K]
theorem rare : (S (K := K) ok out a s0).RareRows id (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 (a + 1) :=
  have R := Toy.rare (a := (⟨0, 0, 0, 0, 0⟩ : Toy.Par K))
  ⟨R.dg, R.ok, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ e => e.elim,
    fun _ _ _ _ => Toy.dens_snd {0} (fun _ e => Finset.mem_singleton.2 e.2) (by simp),
    fun _ _ _ _ => (dens_false fun _ => id).le, fun _ _ _ _ e => (nomatch e),
    fun _ _ _ _ => (List.length_map _).trans_le ((List.length_take_le _ _).trans (Nat.le_succ _)),
    fun _ => ⟨by positivity, le_rfl⟩, le_rfl, by omega⟩
theorem twin (Q : ℕ) : (S (K := K) ok out a s0).Twin ((S ok out a s0).AccBoth b0) (S ok out a s0).EvLast Q
    (Q * ((a + 3) * Q + 8) / Fintype.card K) := by
  have Y := twinLast (Q := Q) (sound (K := K) (ok := ok) (out := out) (a := a) (s0 := s0)) rare
  refine ⟨Y.yields, Y.graph, Y.mono, fun α P D f u => (Y.rare α P D f u).trans ?_⟩
  have p : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sq : (1 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 / Fintype.card K := by field_simp; exact p
  have q : (0:ℝ) ≤ Q := by positivity
  have : (0:ℝ) ≤ a * (Q ^ 2 * (1 / Fintype.card K)) := by positivity
  simp only [kapRows, Fintype.sum_unique, div_eq_mul_one_div (4:ℝ), div_eq_mul_one_div (Q * ((a + 3) * Q + 8) : ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left sq q]
end LazyTwins.ApplicationToy
