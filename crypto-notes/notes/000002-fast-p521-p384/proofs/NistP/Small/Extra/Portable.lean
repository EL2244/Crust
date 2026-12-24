import NistP.Small.Extra.Text
import NistP.Small.Check.ExtraPortable
/-! # The further calls over the portable machine (statement, and soundness of the check) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text
open NistP.SmallBase NistP.SmallBase.Trace Expect
open NistP.SmallBase.Words.Modulus (Gives)
set_option maxHeartbeats 400000
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p} {ι : ℕ → List ℕ} {A : Atoms} {F : Calls}

/-- From inputs that hold ι, the call ends, keeps to its two arrays, and Q holds of the status and the output. -/
def AnswersPlain (C : Curve) (X : Format C.p) (P : Program) (G : Form) (given : List Given) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  Words.ActsOn P G.entry (fun w => ∀ g ∈ given, g.Holds X ι w) fun _ o => ∃ out, Shows X (o.getLastD 0 :: o.dropLast) (resultWant G.bytes) out ∧ Q out

theorem refusesAt_sound {R : C.S} {c : Small.Ctx} {σ} (V : c.Valid A D X R F) {given : List Given} {n} {w : List W} {r outs want} (S : Sats F σ r) (hw : ∀ i < n, σ i = w.getD i 0) (G : ∀ g ∈ given, g.Holds X ι w)
    {h k j m} (e : Ends c given n r fun s => c.refuses s outs want (loadedAt h k j, .num m)) (hb : h < rawBase) (l : k * j + k ≤ (ι h).length)
    (bad : ¬ (0 < bigEndian (((ι h).drop (k * j)).take k) ∧ bigEndian (((ι h).drop (k * j)).take k) < m)) : Shows X (outs.map (·.eval σ)) want ([1] :: .replicate (want.length - 1) [0]) := by
  obtain ⟨s, st, e⟩ := e
  simp only [Ctx.refuses, Option.any_eq_true, Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at e
  obtain ⟨ds, ev, ⟨sd, z⟩, ft⟩ := e
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) (ideal C R) (extend rawBase ι σ) _ V.ordered
  have same : extend rawBase ι σ h = ι h := if_pos hb
  exact refused_at (ρ := ρ) ft (fun N => Ctx.values_show V H (extend_node ι σ) (Ctx.steps_ok V H (extend_node ι σ) hw (given_extend G) st S ⟨N, by rw [z]; exact .zero, by simp [sd]⟩) ev)
    (loadedAt_eval (same ▸ l)) (same ▸ bad)

theorem plain_paths {R : C.S} {E : Trees} {bytes secrets Q} (H : Decided E C D R ι bytes secrets Q) (known : ∀ s ∈ secrets, (rows s.2).any (·.1 < rawBase))
    {A : List Bool → Atoms} {c : List Bool → Small.Ctx} (V : ∀ π ∈ paths (E.tree false unit), (c π).Valid (A π) D X R F) {given : List Given} {w : List W} (G : ∀ g ∈ given, g.Holds X ι w) {σ : List Bool → ℕ → W} {rev : List Bool → Rev} {outs : List Bool → List Node} {base : List Bool → ℕ}
    (c1 : ∀ π ∈ paths (E.tree false unit), Sats F (σ π) (rev π) ∧ (∀ i < base π, σ π i = w.getD i 0) ∧
      Reaches (c π) given (base π) (rev π) (plainAims bytes D.form.size (D.constant 4) secrets (E.bt (A π) true) (E.bt (A π) false) π (outs π))) :
    ∃ π ∈ paths (E.tree false unit), π.length < (outs π).length ∧ ∃ ks out, Outcomes ks π ∧ Shows X (((outs π).take π.length).map (·.eval (σ π))) (testsWant π.length) ks ∧
      Shows X ((results π.length (outs π)).map (·.eval (σ π))) (resultWant bytes) out ∧ Q out := by
  let ι0 (i : ℕ) := if i < rawBase then ι i else [0]
  have cp (ι' : ℕ → List ℕ) (e : ∀ i < rawBase, ι' i = ι i) : cap (real C.p (ideal C R) ι') = real C.p (ideal C R) ι0 := by
    simp only [cap, real, ι0]; congr 1; funext i; split <;> simp [*]
  have ps (b) : paths (E.tree b (real C.p (ideal C R) ι0)) = paths (E.tree b unit) := by rw [← E.to_unit, paths_map]
  have lt (π) (m : π ∈ paths (E.tree false unit)) : π.length < (outs π).length := by
    obtain ⟨v, _, -, e⟩ := (c1 π m).2.2 _ (.head _)
    exact Nat.blt_eq.mp (Bool.and_eq_true_iff.1 e).1
  have tests (π) (m : π ∈ paths (E.tree false unit)) {ks} (oc : Outcomes ks π) (t : (along false (E.tree true (real C.p (ideal C R) ι0)) π).Holds (ideal C R) ks) :
      Shows X (((outs π).take π.length).map (·.eval (σ π))) (testsWant π.length) ks := by
    obtain ⟨S, hw, c1⟩ := c1 π m
    obtain ⟨v, e⟩ := c1 _ (.head _)
    exact gives_sound ((V π m).but v) S hw G e (fun _ z => (Bool.and_eq_true_iff.1 z).2) (E.expected_natural false π) E.expects
      (fun ι' e => by simp only [Trees.expected, cp ι' e]; exact E.lower_real basic.toBasic _ _ _ _ _ t) (by simp)
  rcases H ι0 (fun i hi => if_pos hi) with ⟨out, t, q⟩ | ⟨t, q, h, hh, bad⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps] at m
    refine ⟨π, m, lt π m, ks, out, oc, tests π m oc (E.tests _ π ▸ t1), ?_, q⟩
    obtain ⟨S, hw, c1⟩ := c1 π m
    obtain ⟨v, e⟩ := c1 _ (.tail _ (.head _))
    exact gives_sound ((V π m).but v) S hw G e (fun _ => id) (E.expected_natural true π) E.expects
      (fun ι' e => by simp only [Trees.expected, cp ι' e]; exact E.lower_real basic.toBasic _ _ _ _ _ t2) (by simp)
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps, E.same] at m
    refine ⟨π, m, lt π m, ks, _, oc, tests π m oc t1, ?_, q⟩
    have bare : ((E.bt (A π) true).along true π).any (·.2.isEmpty) = true := by
      have u (α δ) (S : Sig α δ) : (along true (E.tree true S) π).map (fun _ => ()) = along true (E.tree true unit) π := by rw [along_map, E.to_unit]
      have z := (u _ _ (real C.p (ideal C R) ι0)).trans (u _ _ (lift (cap (A π).sig))).symm
      cases a : along true (E.tree true (real C.p (ideal C R) ι0)) π <;> rw [a] at t2 z
      · cases b : along true (E.tree true (lift (cap (A π).sig))) π <;> rw [b] at z <;> simp only [RTree.map, RTree.ret.injEq, reduceCtorEq] at z
        obtain ⟨k, y⟩ := along_some (look := (A π).look) b
        have := congrArg List.length z.2
        rw [Trees.bt, y]
        obtain rfl := t2.2
        simpa using this.symm
      · exact absurd a (along_ne _ _ _ _ _ _ _)
      · exact t2.elim
    obtain ⟨S, hw, c1⟩ := c1 π m
    have bad := bad ι (fun _ => 0) fun _ _ => rfl
    have low := known h hh
    have go (s j) (hs : s < rawBase) (m' : (s, j) ∈ refusals secrets) (l : D.form.size * j + D.form.size ≤ (ι s).length)
        (z : ¬ (0 < bigEndian (((ι s).drop (D.form.size * j)).take D.form.size) ∧ bigEndian (((ι s).drop (D.form.size * j)).take D.form.size) < D.constant 4)) : Shows X ((results π.length (outs π)).map (·.eval (σ π))) (resultWant bytes) (refusal bytes) := by
      obtain ⟨v, e⟩ := c1 _ (.tail _ (.tail _ (List.mem_map_of_mem (a := (s, j)) (by rwa [if_pos bare]))))
      simpa [resultWant, refusal] using refusesAt_sound ((V π m).but v) S hw G e hs l z
    obtain ⟨n, s⟩ := h
    match s, low, bad, hh with
    | .bad (.inp s), low, bad, hh =>
      have l : (ι s).length = D.form.size := bad.1
      exact go s 0 (by simpa [rows] using low) (List.mem_flatMap.2 ⟨_, hh, by simp [rows]⟩) (by omega) (by rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le l.le]; exact bad.2)
    | .bad8 (.inp s), low, ⟨l, j, hj, bad⟩, hh =>
      have l : (ι s).length = 8 * D.form.size := l
      exact go s j (by simpa [rows] using low) (List.mem_flatMap.2 ⟨_, hh, by simp [rows, hj]⟩) (by nlinarith) bad

/-- If the checks on paths pass, the call answers as its trees decide. -/
theorem plain_covered {R : C.S} {P T jobs lanes le A} {means inl laws early late} {E : Trees} {G : Form} {given secrets bytes} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (e : E.bt A true = early ∧ E.bt A false = late) (known : secrets.all (fun s => (rows s.2).any (·.1 < rawBase)) = true)
    (c : Covered inl P rules (taken bytes (jobs.map (·.sum))) G.entry late.paths (context A le means laws .nil (numbered [])) given (plainAims G.bytes D.form.size (D.constant 4) secrets early late))
    {ι Q} (H : Decided E C D R ι G.bytes secrets Q) : AnswersPlain C X P G given ι Q := by
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨rfl, rfl⟩ := e
  intro Y m args w ld I pw giv
  obtain ⟨F, t, G', hs⟩ := U.world
  have V := L.valid (D := D) (R := R) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G' (hb F G') (by simp)
  replace V := V.also (L.inlines G') mo
  rw [Reached, E.bt_paths] at c
  choose! outs b e1 e2 using c
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := plain_paths H (List.all_eq_true.1 known) (fun _ _ => V) giv (σ := fun π => (Bld.fn (b π) (outs π)).nodes F.fn w) (rev := fun π => (b π).rev) (outs := outs) (base := fun π => (b π).base)
    fun π hπ => ⟨fine_sats (e1 π hπ).fine _ _, Fn.nodes_in F (Bld.fn (b π) (outs π)) w, e2 π hπ⟩
  obtain ⟨res, s, call⟩ := conclude' (g := Bld.fn (b π) (outs π)) lt ((e1 π hπ).follows t rules_ok (fun u hu => hs Y u (List.mem_filter.1 hu).1) m args w ld I pw) oc s1 s2
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨o, e ▸ s, ans⟩, r⟩

/-- If the checks on paths pass, run i, which the driver has as number j, keeps the promise of its program. -/
theorem run_plain {R : ℕ} (ok : D.Ok C R) {P T jobs lanes le i j A} {K : Key} {means inl laws e} (hi : i ≠ 3) (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : A.ordered = true)
    (E : plainly A (Expect.program A.sig (K.consts true) i) = e) (k : D.key = K)
    (c : Covered inl P rules (jobs.map (·.sum)) (roomy (D.run i) j 0) [[]] (context A le means laws .nil (numbered [])) (D.run i).given (runAims8 (D.run i).want e
      (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []) (inRows i) D.form.size (D.constant 4))) : Words.Acts P (roomy (D.run i) j 0) (Promise C D X i) := by
  subst k E
  rw [← D.consts_key] at c
  obtain ⟨more, mo, c⟩ := c
  obtain ⟨F, t, G, hs⟩ := U.world
  have V := L.valid (D := D) (R := (R : C.S)) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G (hb F G) (by simp)
  replace V := V.also (L.inlines G) mo
  obtain ⟨outs, b, w, c⟩ := c [] (.head _)
  intro Y m args x ld I pw _
  refine (w.follows t rules_ok (hs Y) m args x ld I pw (by simp)).mono fun v m' ⟨s, f, y, e, r⟩ => ⟨s, f, y, e ▸ judged_core ok true ?_ (fun h hh => ?_) fun h hh ι G ⟨l, q, hq, bad⟩ => ?_, r⟩
  · obtain ⟨v, c⟩ := c _ (.head _)
    exact gives_takes (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) c (fun _ => id) (Expect.natural _ i) expects_plainly
  · obtain ⟨v, c⟩ := c _ (.tail _ (List.mem_map_of_mem (a := (h, 0)) (List.mem_append_left _ (List.mem_map_of_mem hh))))
    intro ι G hb l bad
    rw [if_neg hi]
    exact refusesAt_sound (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) G (h := h) (j := 0) c hb (by omega) (by rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le l.le]; exact bad)
  · obtain ⟨v, c⟩ := c _ (.tail _ (List.mem_map_of_mem (a := (h, q)) (List.mem_append_right _ (List.mem_flatMap.2 ⟨h, hh, List.mem_map_of_mem (List.mem_range.2 hq)⟩))))
    exact refusesAt_sound (V.but v) (fine_sats w.fine outs x) (Fn.nodes_in F (Bld.fn b outs) x) G (h := h) (j := q) c (by unfold inRows at hh; split_ifs at hh <;> simp at hh <;> unfold rawBase <;> omega) (by nlinarith) bad

end NistP.Small.Extra
