import Stateless.Steps.Proof.Adder.Output.Values
/-! # Nodes and exchanges

A node of two or three children joins blocks that follow one another into one block. If its value `P` is not formed, the block starts
at place 0, where no carry comes in. -/
namespace Stateless.Steps.Output
open Nunatak.Adder (Bit bit carryNat)

variable {C : Circuit} {iA iB r a n : ℕ} {v e : ℕ → Bit} {P : Prop}

/-- The values 0 and 0. -/
abbrev zeros : Lin × Lin := (⟨fun _ _ => 0, []⟩, ⟨fun _ _ => 0, []⟩)
/-- The value of an expanded product over two or three openings. -/
def Expands (r : ℕ) (v : ℕ → Bit) (T : List (ℕ × ℕ)) (L : Lin) : Prop :=
  T.length = 2 ∨ T.length = 3 → ∀ e', ev r v e' L = (T.map fun t => e' t.1 + v t.2).prod

theorem Expands.two {s t : ℕ × ℕ} {L : Lin} {x y : Bit} (h : Expands r v [s, t] L) (hs : Shown C v e n s x)
    (ht : Shown C v e n t y) : Means C r v e (n + 1) L (x * y) := fun m hm => by
  rw [h (.inl rfl), ← hs m hm, ← ht m hm]; simp

theorem Expands.three {s t u : ℕ × ℕ} {L : Lin} {x y z : Bit} (h : Expands r v [s, t, u] L) (hs : Shown C v e n s x)
    (ht : Shown C v e n t y) (hu : Shown C v e n u z) : Means C r v e (n + 1) L (x * (y * z)) := fun m hm => by
  rw [h (.inr rfl), ← hs m hm, ← ht m hm, ← hu m hm]; simp

theorem Means.add {L L' : Lin} {x y : Bit} (h : Means C r v e n L x) (h' : Means C r v e n L' y) :
    Means C r v e n (L.add L') (x + y) := fun m hm => by rw [ev_add, h m hm, h' m hm]

theorem means_zero : Means C r v e n zeros.2 0 := fun _ _ => by simp [ev]

theorem carry_zero (x y : ℕ) : carryNat x y 0 = 0 := by simp [carryNat, Nat.mod_one]

/-- The places of a node: from the start of its first child to the end of its last. -/
def span (rs : List (ℕ × ℕ)) (nd : List ℕ) : ℕ × ℕ := ((rs.getD (nd.headD 0) (0, 0)).1, (rs.getD (nd.getLastD 0) (0, 0)).2)
/-- The children of a node have values and follow one another, and the node starts at place 0 unless its `P` is formed. -/
def nodeOk (rs : List (ℕ × ℕ)) (needs : Bool) : List ℕ → Bool
  | [x, y] => x < rs.length && y < rs.length && (rs.getD x (0, 0)).2 = (rs.getD y (0, 0)).1 &&
      (needs || (rs.getD x (0, 0)).1 = 0)
  | [x, y, z] => x < rs.length && y < rs.length && z < rs.length && (rs.getD x (0, 0)).2 = (rs.getD y (0, 0)).1 &&
      (rs.getD y (0, 0)).2 = (rs.getD z (0, 0)).1 && (needs || (rs.getD x (0, 0)).1 = 0)
  | _ => false

/-- What a node opened: `G` of all children but the last, and the needed `P`. -/
def Opened (C : Circuit) (r : ℕ) (v e : ℕ → Bit) (n : ℕ) (vals : List (Lin × Lin)) (nd : List ℕ) (needs : Bool)
    (gs ps : List (ℕ × ℕ)) : Prop :=
  List.Forall₂ (fun c g => ∀ x, Means C r v e n (vals.getD c zeros).1 x → Shown C v e n g x) nd.dropLast gs ∧
  List.Forall₂ (fun c g => ∀ x, Means C r v e n (vals.getD c zeros).2 x → Shown C v e n g x)
    (if needs then nd else nd.drop 1) ps

/-- A node's values give the carry out of its places. -/
theorem block_node {vals : List (Lin × Lin)} {rs : List (ℕ × ℕ)} (hv : List.Forall₂ (Block C r v e a n) vals rs)
    {nd : List ℕ} {needs : Bool} {gs ps : List (ℕ × ℕ)} {ts : List Lin} {p : Lin} (ok : nodeOk rs needs nd = true)
    (ho : Opened C r v e n vals nd needs gs ps)
    (ht : List.Forall₂ (fun g => Expands r v (g.1 :: (if needs then ps.drop 1 else ps).drop g.2)) gs.zipIdx ts)
    (hp : if needs then Expands r v ps p else p = zeros.2) :
    Block C r v e a (n + 1) (ts.foldl Lin.add (vals.getD (nd.getLastD 0) zeros).1, p) (span rs nd) := by
  obtain ⟨hg, hps⟩ := ho
  unfold nodeOk at ok
  split at ok
  · rename_i x y
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hx, hy⟩, hxy⟩, h0⟩ := ok
    obtain ⟨Gx, Px, gx, px, cx⟩ := forall₂_getD hv hx zeros (0, 0)
    obtain ⟨Gy, Py, gy, py, cy⟩ := forall₂_getD hv hy zeros (0, 0)
    rcases hg with _ | ⟨g0, _ | _⟩
    have gy' := gy.mono (Nat.le_succ n)
    cases needs
    · rcases hps with _ | ⟨p1, _ | _⟩
      rcases ht with _ | ⟨t0, _ | _⟩
      obtain rfl : p = zeros.2 := hp
      refine ⟨_, _, gy'.add (Expands.two t0 (g0 _ gx) (p1 _ py)), means_zero, ?_⟩
      have h0 : (rs.getD x (0, 0)).1 = 0 := by simpa using h0
      simp only [span, List.headD_cons, List.getLastD_cons, List.getLastD_nil]
      rw [cy, ← hxy, cx, h0, carry_zero]
      simp only [Nat.cast_zero]; ring
    · rcases hps with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
      rcases ht with _ | ⟨t0, _ | _⟩
      refine ⟨_, _, gy'.add (Expands.two t0 (g0 _ gx) (p1 _ py)), Expands.two hp (p0 _ px) (p1 _ py), ?_⟩
      simp only [span, List.headD_cons, List.getLastD_cons, List.getLastD_nil]
      rw [cy, ← hxy, cx]
      ring
  · rename_i x y z
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩, h0⟩ := ok
    obtain ⟨Gx, Px, gx, px, cx⟩ := forall₂_getD hv hx zeros (0, 0)
    obtain ⟨Gy, Py, gy, py, cy⟩ := forall₂_getD hv hy zeros (0, 0)
    obtain ⟨Gz, Pz, gz, pz, cz⟩ := forall₂_getD hv hz zeros (0, 0)
    rcases hg with _ | ⟨g0, _ | ⟨g1, _ | _⟩⟩
    have gz' := gz.mono (Nat.le_succ n)
    cases needs
    · rcases hps with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩
      rcases ht with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩
      obtain rfl : p = zeros.2 := hp
      refine ⟨_, _, (gz'.add (Expands.three t0 (g0 _ gx) (p1 _ py) (p2 _ pz))).add (Expands.two t1 (g1 _ gy) (p2 _ pz)),
        means_zero, ?_⟩
      have h0 : (rs.getD x (0, 0)).1 = 0 := by simpa using h0
      simp only [span, List.headD_cons, List.getLastD_cons, List.getLastD_nil]
      rw [cz, ← hyz, cy, ← hxy, cx, h0, carry_zero]
      simp only [Nat.cast_zero]; ring
    · rcases hps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
      rcases ht with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩
      refine ⟨_, _, (gz'.add (Expands.three t0 (g0 _ gx) (p1 _ py) (p2 _ pz))).add (Expands.two t1 (g1 _ gy) (p2 _ pz)),
        Expands.three hp (p0 _ px) (p1 _ py) (p2 _ pz), ?_⟩
      simp only [span, List.headD_cons, List.getLastD_cons, List.getLastD_nil]
      rw [cz, ← hyz, cy, ← hxy, cx]
      ring
  · cases ok

/-- The nodes of exchange `n`. -/
def here (L : Plan) (n : ℕ) : List (List ℕ × ℕ) := L.nodes.zipIdx.filter fun nd => L.exchanges.getD nd.2 0 = n
/-- Whether a node needs its `P`. -/
def needsAt (L : Plan) (nd : List ℕ × ℕ) : Bool := L.needsP L.nodes.length (L.digits.length + nd.2)

theorem forall₂_comp {γ δ ε : Type} {R : γ → δ → Prop} {S : δ → ε → Prop} {T : γ → ε → Prop} {l : List γ} {m : List δ}
    {o : List ε} (h : List.Forall₂ R l m) (h' : List.Forall₂ S m o) (k : ∀ x ∈ l, ∀ y z, R x y → S y z → T x z) :
    List.Forall₂ T l o := by
  induction h generalizing o with
  | nil => cases h'; exact .nil
  | cons hxy _ ih => cases h' with
    | cons hyz h' => exact .cons (k _ (by simp) _ _ hxy hyz) (ih h' fun x hx => k x (by simp [hx]))

/-- After an exchange each new node has the values of its places. -/
theorem Spec.exchange (h : C.Meets iA iB r v e) (L : Plan) (vals : List (Lin × Lin)) (rs : List (ℕ × ℕ))
    (ok : ∀ nd ∈ here L n, nodeOk rs (needsAt L nd) nd.1 = true) (hv : P → List.Forall₂ (Block C r v e a n) vals rs) :
    Spec C v P (L.exchange vals n) fun out =>
      List.Forall₂ (Block C r v e a (n + 1)) out (rs ++ (here L n).map fun nd => span rs nd.1) := by
  unfold Plan.exchange
  refine Ends.bind (Spec.mapM (fun nd (x : List ℕ × Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) => x.1 = nd.1 ∧
      x.2.1 = needsAt L nd ∧ Opened C r v e n vals nd.1 (needsAt L nd) x.2.2.1 x.2.2.2) _ fun nd _ => ?_) fun shown => ?_
  · exact Ends.bind (Spec.mapM _ _ fun c _ => Spec.shows h n _) fun gs =>
      Ends.bind (Spec.mapM _ _ fun c _ => Spec.shows h n _) fun ps => Spec.pure fun q => ⟨rfl, rfl, q.1.2, q.2⟩
  refine Ends.bind (Spec.mapM (fun (x : List ℕ × Bool × List (ℕ × ℕ) × List (ℕ × ℕ)) out =>
      nodeOk rs x.2.1 x.1 = true → Opened C r v e n vals x.1 x.2.1 x.2.2.1 x.2.2.2 →
        Block C r v e a (n + 1) out (span rs x.1)) _ fun x _ => ?_) fun new => Spec.pure fun q => ?_
  · obtain ⟨nd, needs, gs, ps⟩ := x
    refine Ends.bind (Spec.mapM (fun g => Expands r v (g.1 :: (if needs then ps.drop 1 else ps).drop g.2)) _
      fun g _ => Spec.expand h n _) fun ts => ?_
    cases needs
    · exact Ends.bind (Q := fun p => p = zeros.2) (Spec.pure fun _ => rfl) fun p => Spec.pure fun q ok ho =>
        block_node (hv q.1.1.1) ok ho q.1.2 q.2
    · exact Ends.bind (Spec.expand h n _) fun p => Spec.pure fun q ok ho => block_node (hv q.1.1.1) ok ho q.1.2 q.2
  · refine List.rel_append ((hv q.1.1).imp fun _ _ b => b.mono (Nat.le_succ n)) ?_
    rw [List.forall₂_map_right_iff]
    refine (forall₂_comp (T := fun nd out => Block C r v e a (n + 1) out (span rs nd.1)) q.1.2 q.2
      fun nd hnd x out ⟨q1, q2, q3⟩ q4 => ?_).flip
    rw [q1, q2] at q4
    exact q4 (ok nd hnd) q3
end Stateless.Steps.Output
