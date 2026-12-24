import Twins.ToyJoins
/-! A nested twin with two levels: the parent lists its child's calls, record call and gate. -/
open Classical
noncomputable section
namespace LazyTwins.NestedToy
open Sys
inductive C0 (K : Type) | step (n : ℕ) (p : K) (m : Bool × K × K) | hdr (rk : ℕ) (r : K) | app (x : K) | rc (x : K × K × K)
structure Top (K : Type) where (tbl : List (C0 K × K × K)) (lam : K) (x : K × K × K)
abbrev T (K : Type) : Ty :=
  { C := C0 K ⊕ Top K, V := K × K, G := K, Key := Unit, Id := Bool, PD := Unit, FD := Unit, M := Bool × K × K, Col := Unit,
    Root := K, Acc := Unit, Rec := (K × K × K) ⊕ Top K, Y := Unit, Pad := Unit, F := K, Pt := (Bool × K) × K, H := Unit,
    Cl := Unit, W := (K × K × K) ⊕ Top K, Tst := K × K }
variable {K : Type} [Field K]
def lift (l : List (C0 K × K × K)) : L (T K) := l.map fun q => (.inl q.1, q.2)
def nd (i : Bool) (r x lam : K) : Node (T K) := ⟨i, 0, r, (), lam, 0, (), [(i, x, lam)], fun _ => [], fun _ => ((), [])⟩
def chk : Bool × K → (T K).Rec → Prop
  | (false, r), .inl x => x.2.1 = r
  | (true, g), .inr R => let B := fun c => get (lift R.tbl) (.inl c)
    (∃ w ∈ B (.hdr 0 R.x.2.1), w.1 = g) ∧ (∃ z, B (.step 0 0 (false, R.x.2.1, R.lam)) = some z) ∧
      (∃ l ∈ B (.rc R.x), l.1 = R.lam) ∧ B (.app R.x.1) = some R.x.2
  | _, _ => False
def S : Sys (T K) :=
  { dg := Prod.fst, zero := 0, col0 := (), reg := (), kdf := fun _ _ => none, ks := fun _ => none,
    enc := fun _ e => match e with
      | .step (.inl _) n p m => some (.inl (.step n p m)) | .hdr true rk _ r _ => some (.inl (.hdr rk r))
      | .rcd false (.inl x) => some (.inl (.rc x)) | .rcd true (.inr R) => some (.inr R) | _ => none
    dom := fun _ _ => (), fdom := fun _ _ => (), leaf := fun i => !i, len := fun _ => 0,
    st := fun m => (⟨m.1, 0, if m.1 then .inl m.2.1 else .inr m.2.1⟩, m.2.2), rt := fun _ _ _ => none, ht := fun _ _ => 0,
    kn := fun _ _ _ _ => [], pd := fun _ _ _ => none, mix := fun _ _ => 0, fh := fun _ _ => [], qs := fun _ _ => [],
    dec := fun _ _ _ v0 _ => v0 = 0, xi := fun _ t => match t with | [(m, v)] => ((m.1, m.2.1), v.2) | _ => ((false, 0), 0)
    ev := fun R x => if chk x.1 R then 0 else x.2
    claims := fun _ _ _ => [], bad := fun _ _ m s v => (∃ R ∈ s.1, ¬ chk (m.1, m.2.1) R) ∧ v.2 = 0,
    Ext := fun t => match t with | [(_, (some R, _), _)] => R | _ => .inl 0
    accCl := fun _ _ => (), tru := fun _ => True, fdec := fun _ _ _ _ _ => False, fbad := fun _ _ _ _ _ => False,
    valid := fun s W => ∃ i g, s = ⟨i, 0, if i then .inl g else .inr g⟩ ∧ chk (i, g) W, Lam := fun _ W => W,
    frame := fun _ W => match W with
      | .inl x => ⟨(), x.2.1, (), [], [], (), ()⟩ | .inr R => ⟨(), R.x.2.1, (), [nd false R.x.2.1 R.x.2.1 R.lam], [], (), ()⟩
    pairs := fun _ W => match W with | .inl x => [(.inl (.app x.1), x.2)] | .inr R => lift R.tbl
    ok := fun t v => v = t,
    links := fun _ W => match W with
      | .inl _ => []
      | .inr R => [⟨false, R.lam, ((false, R.x.2.1), ((get (lift R.tbl) (.inl (.step 0 0 (false, R.x.2.1, R.lam)))).getD 0).2), 0⟩]
    allow := fun i l => l = if i then [false] else [],
    app := fun _ W rs => match W with | .inl x => .call (.inl (.app x.1)) fun v => .ret v.1 | .inr _ => .ret (rs.headD 0)
    trap := fun _ _ => False, isApp := fun c => ∃ x, c = .inl (.app x), cst := [] }
theorem ver_ok {B : (T K).C → Option (K × K)} {i r g lam z} (hx : run B (S.stm () i 0 r ()) = some (if i then .inl g else .inr g))
    (h : B (.inl (.step 0 0 (i, g, lam))) = some z) : run B (S.ver () (nd i r g lam)) = some (z.1, [((i, g, lam), z)]) :=
  run_bind_some.2 ⟨none, rfl, run_bind_some.2 ⟨_, hx, run_bind_some.2 ⟨(), run_test.2 ⟨rfl, rfl⟩, run_bind_some.2 ⟨_,
    run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨z, call_ok h, rfl⟩⟩, run_bind_some.2 ⟨(), rfl, run_bind_some.2 ⟨(), run_test.2 rfl, rfl⟩⟩⟩⟩⟩⟩
omit [Field K] in
theorem on_get {O : (T K).C → K × K} {l : L (T K)} (t : ∀ q ∈ l, O q.1 = q.2) {c v} (e : get l c = some v) : on O l c = some v := by
  have := get_mem e
  rw [on, if_pos ⟨_, this, rfl⟩]; exact congrArg _ (t _ this)
theorem sound : (S (K := K)).Sound where
  noclaim _ _ _ _ := rfl
  HFold _ _ _ _ _ _ _ d := d.elim
  HGates := by
    rintro O _ (x | R) - ⟨_ | _, g, rfl, c⟩ t <;> try exact c.elim
    · cases c
      exact ⟨⟨fun _ => (0, []), rfl, fun _ => rfl, rfl, fun _ m => (nomatch m), rfl, fun n => (n rfl).elim⟩,
        .inl (call_ok (on_get t (if_pos rfl)))⟩
    · obtain ⟨⟨w, w1, rfl⟩, ⟨z, z1⟩, -⟩ := c
      refine ⟨⟨fun _ => (z.1, [((false, R.x.2.1, R.lam), z)]), call_ok (on_get t w1), nofun, rfl, fun c m => ?_, ?_,
        fun n => (n rfl).elim⟩, .inl rfl⟩
      · cases List.mem_singleton.1 m; exact ⟨le_rfl, ver_ok rfl (on_get t z1)⟩
      · exact congrArg (fun o : Option (K × K) => [(⟨false, R.lam, ((false, R.x.2.1), (o.getD 0).2), 0⟩ : Link (T K))]) z1
  norec := by
    rintro (_ | _) (x | R) q m e <;> first | cases e | skip
    · cases List.mem_singleton.1 m; cases e
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; cases e
  HProof s lam R t v0 _ l g d e _ n := by
    rcases t with _ | ⟨⟨m, ⟨_, o⟩, v⟩, _ | _⟩ <;> cases l
    cases g; cases d
    exact ⟨⟨_, _, rfl, by_contra fun x => n.1 ⟨⟨_, rfl, x⟩, (e.trans (if_neg x)).symm⟩⟩, rfl⟩
theorem nested : (S (K := K)).Nested := by
  rintro O _ (x | R) - ⟨_ | _, g, rfl, c⟩ t l m <;> first | exact c.elim | cases m
  · obtain ⟨-, -, ⟨y, y1, y2⟩, a⟩ := c
    exact ⟨.inl R.x, ⟨y, call_ok (on_get t y1), y2⟩, (if_pos rfl).symm, fun q m => by
      cases List.mem_singleton.1 m; exact ⟨_, on_get t a, rfl⟩⟩
  · rename_i m; cases m
theorem keys {D} : (S (K := K)).Keys D where
  inj e e' c x y := by
    rcases e with ⟨_ | _⟩ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | _ | _ <;> cases x <;>
      rcases e' with ⟨_ | _⟩ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | _ | _ <;> cases y <;> rfl
  key _ := rfl
  cst := List.nil_subset _
/-- an honest caller: child, then parent -/
def hon (x : K) : P (T K) Unit := .call (.inl (.app x)) fun v => .call (.inl (.rc (x, v))) fun l =>
  .call (.inl (.step 0 0 (false, v.1, l.1))) fun z => .call (.inl (.hdr 0 v.1)) fun w =>
  .call (.inr ⟨[(.app x, v), (.rc (x, v), l), (.step 0 0 (false, v.1, l.1), z), (.hdr 0 v.1, w)], l.1, x, v⟩) fun m =>
  .call (.inl (.step 0 0 (true, w.1, m.1))) fun _ => .ret ()
theorem hon_acc {x : K} {D} (h : run (get D) (hon x) = some ()) : ∃ u, u.id = true ∧ S.AccN D u := by
  simp only [hon, run_call, Option.bind_eq_some_iff] at h
  obtain ⟨v, h1, l, h2, z, h3, w, h4, m, h5, y, h6, -⟩ := h
  refine ⟨nd true v.1 w.1 m.1, rfl, .inr _, run_bind_some.2 ⟨_, ver_ok (call_ok h4) h6, run_bind_some.2 ⟨(),
    run_test.2 ⟨fun _ _ => trivial, fun _ => trivial⟩, run_bind_some.2 ⟨m, call_ok h5, run_bind_some.2 ⟨(),
      run_test.2 ⟨rfl, (if_pos ?_).symm⟩, each_pairs.2 fun q hq => ⟨q.2, ?_, rfl⟩⟩⟩⟩⟩⟩
  · change chk (true, w.1) _; simp [chk, lift, LazyTwins.get]
  · rcases hq with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hq⟩⟩⟩⟩
    exacts [h1, h2, h3, h4, nomatch hq]
variable [Fintype K]
theorem rare : (S (K := K)).RareRows id (1 / Fintype.card K) (fun _ : Unit => 4 / Fintype.card K) (fun _ => 2) 0 1 :=
  have R := JoinToy.rare (K := K) (b := 0)
  ⟨R.dg, R.ok, fun _ => (dens_false fun _ => id).trans_le (by positivity), fun _ _ e => e.elim,
    fun _ _ _ _ => Toy.dens_snd {0} (fun _ e => Finset.mem_singleton.2 e.2) (by simp),
    fun _ _ _ _ => (dens_false fun _ => id).le, fun _ _ _ _ e => (nomatch e), fun _ _ _ _ => Nat.zero_le _, R.pos⟩
/-- **Closed** for the nested twin, with bound Q(3Q+7)/|K|; `honest` shows its premise is met: the honest caller's parent is accepted and unfolds. -/
theorem closed {α} {P : P (T K) α} {Q} (l : Len P Q) : pr P [] (fun E => ¬ S.Always S.AccN 1 [] E) ≤ Q * (3 * Q + 7) / Fintype.card K :=
  (nested_twins sound nested rare (fun _ => le_rfl) keys (D0 := []) trivial fun r E x _ s _ =>
    List.countP_le_length.trans (s.length_le.trans (by simpa using l _ _ _ x))).trans (JoinToy.kap_le Q)
theorem honest (x : K) : 1 - (150 : ℝ) / Fintype.card K ≤ pr (hon x) [] fun E => ∃ u, u.id = true ∧ S.AccN E u ∧ S.Unf E u := by
  have c : ∀ {c k n}, (∀ v D r E, Ends (k v) D r E → r = some () ∧ E.length ≤ D.length + n) →
      ∀ D r E, Ends (.call c k : P (T K) Unit) D r E → r = some () ∧ E.length ≤ D.length + (n + 1) := fun h D r E y => by
    cases y with
    | old _ y => exact (h _ _ _ _ y).imp_right (by omega)
    | new _ y => exact (h _ _ _ _ y).imp_right (by simp; omega)
  have e : ∀ D r E, Ends (hon x) D r E → r = some () ∧ E.length ≤ D.length + 6 :=
    c fun _ => c fun _ => c fun _ => c fun _ => c fun _ => c (n := 0) fun _ _ _ _ y => by cases y; simp
  have := closed (P := hon x) fun D r E y => (e D r E y).2
  rw [pr_not] at this
  refine le_trans (by norm_num at this ⊢; linarith) (pr_mono (E := S.Always S.AccN 1 []) fun r E y a => ?_)
  obtain ⟨u, i, b⟩ := hon_acc (y.ran.trans (e _ _ _ y).1)
  exact ⟨u, i, b, ((a E List.nil_suffix List.suffix_rfl).1 u b).unf⟩
end LazyTwins.NestedToy
