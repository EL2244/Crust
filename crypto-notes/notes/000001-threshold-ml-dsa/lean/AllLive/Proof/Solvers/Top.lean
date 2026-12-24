import AllLive.Proof.Solvers.Inner
import AllLive.Statement.Solvers
import Common.Hops.Reduction
/-! # The reductions are quantum programs -/
noncomputable section
namespace AllLive.Proof.Sol
open Classical Common Common.Hop Function Rel
open Finset hiding image
variable {G : Setting}

/-- A distribution that is uniform on one of the listed types. -/
def Listed (r : Row) {T : Type} (p : PMF T) : Prop := (∃ (_ : Fintype T) (_ : Nonempty T), p = unif T) ∧ T ∈ kinds r
theorem use_listed (u : Use G.r) : Listed G.r u.law := by
  cases u <;> exact ⟨⟨_, inferInstance, rfl⟩, by simp only [kinds, List.mem_cons, true_or, or_true]⟩
theorem point_listed (x : Point G.r G.κ) : Listed G.r x.law := by
  cases x with
  | deal _ u => exact use_listed u
  | _ => exact ⟨⟨_, inferInstance, rfl⟩, by simp only [kinds, List.mem_cons, true_or, or_true]⟩
theorem ora_listed (z : Ora G.r G.κ) : Listed G.r z.law := by
  rcases z with y | x
  · exact ⟨⟨_, inferInstance, rfl⟩, List.mem_cons_self⟩
  · exact point_listed x
theorem side_listed (z : Outer.Side G) : Listed G.r z.law := by
  cases z with
  | point x => exact point_listed x
  | _ => exact ⟨⟨_, inferInstance, rfl⟩, by simp only [kinds, List.mem_cons, true_or, or_true]⟩
theorem uniform_of {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {r : Row} (h : ∀ z, Listed r (ν z)) : Uniform ν (kinds r) :=
  ⟨fun z => (h z).1, fun z => (h z).2⟩
theorem small_of {Q : Type} {o : Q → Bool} {R : Q → Type} {l : List Type} (h : ∀ x, o x → R x ∈ l ∧ Finite (R x)) : Small o R :=
  ⟨(l.map Nat.card).sum, fun x hx => have := (h x hx).2
    ⟨(Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (h x hx).1)))⟩⟩
theorem small_reply : Small Sum.isLeft (Reply G) := small_of (l := kinds G.r) fun
  | .inl z, _ => ⟨(ora_listed z).2, let ⟨_, _, _⟩ := (ora_listed z).1; Finite.of_fintype _⟩
  | .inr _, h => nomatch h
theorem _root_.AllLive.Proof.host : Host := fun _ => ⟨fun _ _ => rfl, uniform_of ora_listed⟩

theorem Steps.mono {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o c Inv w w'}
    (s : L.Steps o c Inv w) (l : w ≤ w') : L.Steps o c Inv w' :=
  ⟨fun i => spends_mono (s.first i) l, fun x t hx ht => spends_mono (s.host x t hx ht) l, fun b t ht => Law.calls_mono (s.last b t ht) l⟩
theorem effort_le (r : Row) : effort r + 18 ≤ r.work := by unfold Row.work effort; nlinarith
theorem cpa_reduction (j : G.Party) :
    Reduction (toCpa j) Sum.isLeft (fun _ => false) (toCpa j).run (fun _ => ()) (fun _ => True) fromOwn (kinds G.r) 1 G.r.work 1 :=
  reduces _ _ _ _ _ _ _ _ _ (toCpa j) _ _ _ _ _ _ (fun _ => 1) (fun _ => True) _ 1
    ⟨fun | _, .inl _, _ => rfl | _, .inr _, h => (nomatch h), fun | _, .inl _, _, _ => ⟨le_rfl, fun _ => trivial⟩ | _, .inr _, _, h => (nomatch h)⟩
    (Steps.mono (cpa_steps j _) ((Nat.le_add_right ..).trans (effort_le _))) (fun _ _ => trivial)
    (uniform_of fun | .inl z => ora_listed z | .inr u => use_listed u) small_reply ⟨0, fun e => e.elim⟩
    (.inr (.inr ⟨fun | .inl z, _, _ => .inr ⟨.inr (.inl z), rfl, rfl, rfl⟩ | .inr _, _, h => (nomatch h), le_rfl⟩))

/-- A layer with the simulator as its host. -/
abbrev simulating {I α : Type} (first : I → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) (Inner.Shown G.r × Inner.State G.r))
    (last : Bytes × Sig → Inner.State G.r → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α) :
    Layer (Inner.Shown G.r) (Inner.Call.Reply (r := G.r)) (Bytes × Sig) I (fun _ : Bytes => Out) α :=
  ⟨Inner.State G.r, Empty, Nothing, fun _ => pure (), first, fun x s => Inner.upper (Inner.answer G.C G.qs call x s), last⟩
section
variable {I α : Type} {first : I → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) (Inner.Shown G.r × Inner.State G.r)}
  {last : Bytes × Sig → Inner.State G.r → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) α}
theorem reads_tables : ((outer G).comp (simulating first last)).Reads Sum.isLeft (fun _ => true)
    (fun s => ((s.1.given.1, s.1.written), s.2.set)) fromTables (max · 2) := by
  have w1 (k : ℕ) : 1 ≤ max k 2 := (le_max_right _ _).trans' one_le_two
  refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩
  · rcases x with (y | x) | x
    · obtain ⟨s, t⟩ := s
      show (fun r => (r.1.1, r.1.2, r.2)) <$> (right (Inner.upper ((·, t) <$> (t.set y).elim (call y) pure)) >>= fun r =>
        pure ((r.1, s), r.2)) = (·, s, t) <$> (t.set y).elim _ pure
      cases t.set y <;> rfl
    · obtain ⟨s, t⟩ := s
      show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve _ ((·, s) <$> Outer.look s.given.1 s.written x) t = _
      cases x with
      | expandA rho => simp only [fromTables, Outer.look]; split_ifs <;> rfl
      | commit gid j sd => simp only [fromTables, Outer.look]; cases s.written (gid, j, sd) <;> rfl
      | commitPad gid j sd k => simp only [fromTables, Outer.look]; cases s.written (gid, j, sd) <;> rfl
      | _ => rfl
    · cases hx
  · rcases x with (y | x) | x
    · simp only [fromTables]; cases t.2 y
      · exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
      · trivial
    · cases x with
      | expandA rho =>
        simp only [fromTables]; split_ifs
        · trivial
        · exact ⟨w1 k, fun _ => trivial⟩
      | commit gid j sd =>
        simp only [fromTables]; cases t.1.2 (gid, j, sd)
        · exact ⟨w1 k, fun _ => trivial⟩
        · trivial
      | commitPad gid j sd k' =>
        simp only [fromTables]; cases t.1.2 (gid, j, sd)
        · exact ⟨w1 k, fun _ => ⟨by omega, fun _ => trivial⟩⟩
        · trivial
      | _ => exact ⟨w1 k, fun _ => trivial⟩
    · cases hx
theorem lattice_reduction [Nonempty α] (st : (simulating first last).Steps Inner.Call.isOra (Sum.elim (fun _ => true) fun _ => true)
      (Points G.C G.qs) (G.r.K * (9 * 2701) + 6)) :
    Reduction ((outer G).comp (simulating first last)) Sum.isLeft (fun _ => true) (fun A => (simulating first last).run ((outer G).run A))
      (fun s => ((s.1.given.1, s.1.written), s.2.set)) Tables.Few fromTables (kinds G.r) 2 (G.r.work + 3 * (9 * 2701 * G.r.K)) 4 := by
  have e : (fun A => (simulating first last).run ((outer G).run A)) = ((outer G).comp (simulating first last)).run :=
    funext fun A => (composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ A).symm
  rw [e]
  have s := stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ (outer G) (simulating first last) isOra Inner.Call.isOra (fun _ => true) id _ _ _ 2 _
    (fun x s hx => host_profile x s hx) (outer_keeps _ _ fun x s => calls_sub (fun _ _ => rfl) (calls_answer x s)) (outer_keeps _ _ messages) st
  refine reduces _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (max · 2) _ _ 4 reads_tables (Steps.mono s ?_) (fun s h => ⟨?_, ?_⟩)
    (uniform_of fun | .inl z => side_listed z | .inr z => z.elim) small_reply (small_of (l := [Out]) fun _ _ => ⟨List.mem_cons_self, inferInstance⟩)
    (.inl le_rfl)
  · have := effort_le G.r; simp only [id, max_self]; omega
  · obtain ⟨k, a, b, c⟩ := h.1
    exact a.trans (by exact_mod_cast (by omega : k ≤ G.qc))
  · exact h.2.2.2.trans (by exact_mod_cast (by nlinarith [h.2.2.1] : 8 * G.r.K * done s.2 ≤ 8 * (G.qs * G.r.K)))
end
theorem _root_.AllLive.Proof.solvers : Solvers := fun _ S =>
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  ⟨cpa_reduction, lattice_reduction (toKey_steps S), lattice_reduction (toTarget_steps S),
    lattice_reduction ⟨fun _ _ _ => points_begin .., host_keeps, fun _ _ _ => calls_pure _⟩⟩
end AllLive.Proof.Sol
