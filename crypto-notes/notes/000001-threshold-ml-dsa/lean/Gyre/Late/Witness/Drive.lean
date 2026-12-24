import Gyre.Late.Witness.Moves
/-! # The honest members of a batch follow a true transcript -/
noncomputable section
namespace Gyre.Late.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
open Gyre.Engine.Witness (Path coef_at)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ}
  {R : Share κ → Prop} {b : Bat κ} {s : State κ} {U : View p}

theorem Bat.Is.next {j x} (h : b.Is F T U j x) (e : Event p) (said) : b.Is F T (U ++ [e]) j { x with
    said, seen := some ⟨b.J, b.head, U ++ [e], digest F T (.next (chain F T b.head U) e)⟩ } :=
  ⟨h.party, h.job, h.batch, h.points, by rw [chain_snoc], h.halted⟩
theorem Bat.Is.say {j x} (h : b.Is F T U j x) (said) : b.Is F T U j { x with said } := ⟨h.party, h.job, h.batch, h.points, h.seen, h.halted⟩
variable (hF : ∀ a, NoDraw (F.code a)) (B : b.Fine) (k : b.Runs Γ H E R s) (o : Alone b.n b.J b.sid s)
include hF B k
/-- A step that only appends an event. -/
theorem all_next {a : Party p → Proc κ → Prop} (e : Event p) (mv : ℕ → Move κ) (hn : ∀ n t, (mv n).proc t = n)
    (hm : ∀ n, Inner (mv n)) (keep : ∀ j x V, a j x → a j { x with seen := V })
    (h : ∀ s', Mono R s s' → Frame b.n b.J s s' → At b.n b.J s' (fun j x => x.party = j ∧ x.batch = some (b.sid, b.M) ∧ a j x) → ∀ j ∈ b.J, ∀ x,
      b.Is F T U j x → a j x → Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (mv (b.n j)) s' ()) ([], { s' with procs := s'.procs.set (b.n j) { x with
        seen := some ⟨b.J, b.head, U ++ [e], digest F T (.next (chain F T b.head U) e)⟩ } }, ()))
    (t : At b.n b.J s fun j x => b.Is F T U j x ∧ a j x) : Moved F Γ H E T ω R b s (b.Is F T (U ++ [e])) fun _ => True := by
  obtain ⟨s', l, m, f, t', -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj (Q := fun _ _ => True)
    (b := fun j x => b.Is F T (U ++ [e]) j x ∧ a j x) (fun _ _ _ _ _ => trivial) (fun s' m f mid j hj x hx ax => by
      obtain ⟨l, nx⟩ := next_step hF (mv (b.n j)) (by rw [hn]; exact hx) ax.1.batch (hm _) (by
        rw [hn]; exact h s' m f (fun i hi => (mid i hi).imp fun _ z => ⟨z.1, z.2.elim (fun w => ⟨w.1.party, w.1.batch, w.2⟩)
          fun w => ⟨w.1.party, w.1.batch, w.2⟩⟩) j hj x ax.1 ax.2)
      exact ⟨_, _, .single nx, .of rfl, trivial, rfl, ax.1.next e _, keep _ _ _ ax.2⟩) t
  exact ⟨s', l, m, f, fun j hj => (t' j hj).imp fun _ z => ⟨z.1, z.2.1⟩, trivial⟩
theorem all_say {c} (hc : (b.plan.run U).1 = c) (mv : ℕ → Move κ) (y : Party p → Claim κ) (hn : ∀ n t, (mv n).proc t = n)
    (hm : ∀ n, Inner (mv n))
    (h : ∀ s' j x, b.Is F T U j x → place Γ H E s' x = (c.map (eval (point j)), (b.plan.run U).2) → ∃ v f,
      Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (mv (b.n j)) s' ())
        (v, { s' with procs := s'.procs.set (b.n j) { x with said := (y j, U) :: x.said }, first := f }, ()))
    (t : At b.n b.J s (b.Is F T U)) : Moved F Γ H E T ω R b s (fun j x => b.Is F T U j x ∧ y j ∈ x.said.map (·.1)) fun _ => True := by
  obtain ⟨s', l, m, f, t', -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj (Q := fun _ _ => True)
    (b := fun j x => b.Is F T U j x ∧ y j ∈ x.said.map (·.1)) (fun _ _ _ _ _ => trivial) (fun s' m f _ j hj x hx ax => by
      obtain ⟨v, f, e⟩ := h s' j x ax (k.place m hj ax hc)
      obtain ⟨l, nx⟩ := next_step hF (mv (b.n j)) (by rw [hn]; exact hx) ax.batch (hm _) (by rw [hn]; exact e)
      exact ⟨_, _, .single nx, .of rfl, trivial, rfl, ax.say _, List.mem_cons_self ..⟩) t
  exact ⟨s', l, m, f, t', trivial⟩
include o
theorem all_echo {c} (hc : (b.plan.run U).1 = .echo c) (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (b.Is F T (U ++ [.echoed])) fun _ => True :=
  (all_say hF B k hc .vouch (fun _ => .vouch (chain F T b.head U)) (fun _ _ => rfl) (fun _ => trivial) (fun s' j x h e => ⟨[], s'.first, by
    simp only [step, e, h.halted, h.seen, Plan.map]; exact .pure _⟩) t).then fun s₁ m f t₁ =>
  all_next hF B (k.mono m) .echoed .pass (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ a => a) (fun s' m' f' mid j hj x h a => by
    simp only [step, (k.mono m).place m' hj h hc, h.halted, h.seen, Plan.map]
    rw [if_pos ⟨a, B.quorum.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, valid_at B ((o.frame f).frame f') mid hi⟩)⟩]
    exact ((Ev.hash _).map _).map _) t₁
omit o in
theorem all_tell {v c} (hc : (b.plan.run U).1 = .tell v c) (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (fun j x => b.Is F T (U ++ [.told]) j x ∧
      (Claim.shares (chain F T b.head U) (digest F T (.body (v.map (eval (point j))))), U) ∈ x.said) fun _ => True := by
  obtain ⟨s', l, m, f, t', -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj (Q := fun _ _ => True)
    (b := fun j x => b.Is F T (U ++ [.told]) j x ∧ (Claim.shares (chain F T b.head U) (digest F T (.body (v.map (eval (point j))))), U) ∈ x.said)
    (fun _ _ _ _ _ => trivial) (fun s' m f _ j hj x hx ax => by
      let y : Proc κ := { x with
        said := (Claim.shares (chain F T b.head U) (digest F T (.body (v.map (eval (point j))))), U) :: x.said
        seen := some ⟨b.J, b.head, U ++ [.told], digest F T (.next (chain F T b.head U) .told)⟩ }
      obtain ⟨g, e⟩ : ∃ g, Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (.release (b.n j)) s' ())
          (v.map (eval (point j)), { s' with procs := s'.procs.set (b.n j) y, first := g }, ()) := by
        refine ⟨if (b.plan.run U).2 ∧ ¬ ∃ k, (x.job, b.sid, chain F T b.head U, k) ∈ s'.first then
          (x.job, b.sid, chain F T b.head U, 0) :: s'.first else s'.first, ?_⟩
        simp only [step, k.place m hj ax hc, ax.halted, ax.seen, Plan.map, plainHook, via_pure, pure_bind, if_true, y]
        refine (Ev.hash _).bind (((Ev.hash _).map _).bind ?_)
        split <;> exact .pure _
      obtain ⟨l, nx⟩ := next_step hF (.release (b.n j)) hx ax.batch trivial e
      exact ⟨_, y, .single nx, .of rfl, trivial, rfl, ax.next .told _, List.mem_cons_self ..⟩) t
  exact ⟨s', l, m, f, t', trivial⟩
theorem all_show {v note c} (hc : (b.plan.run U).1 = .show v note c) (hs : ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      ∀ j name, R ⟨j, name, b.sid, rho, t, fun i => (s1 i).eval (point j)⟩) (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (b.Is F T (U ++ [.shown (v.map (eval 0))])) fun s' => ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      ∀ j ∈ b.J, (s'.stored j (digest F T (.name b.sid (chain F T b.head (U ++ [.shown (v.map (eval 0))])) rho t))).isSome := by
  have low : ∀ x ∈ v, x.natDegree ≤ p.f := (hc ▸ B.low.run U : (Plan.show v note c).Low p.f).1
  let P : List (Poly p) := v.map fun x i => x.coeff i
  have hP (j) : P.map (·.at j) = v.map (eval (point j)) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => coef_at (low x hx) j
  have h0 : P.map (· 0) = v.map (eval 0) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  let y (j : Party p) : Claim κ := .shares (chain F T b.head U) (digest F T (.body (v.map (eval (point j)))))
  refine (all_say hF B k hc .release y (fun _ _ => rfl) (fun _ => trivial) (fun s' j x h e => ⟨v.map (eval (point j)), if (b.plan.run U).2 ∧
    ¬ ∃ k, (x.job, b.sid, chain F T b.head U, k) ∈ s'.first then (x.job, b.sid, chain F T b.head U, note.length) :: s'.first else s'.first, by
      simp only [step, e, h.halted, h.seen, Plan.map, plainHook, via_pure, pure_bind, Bool.false_eq_true, if_false]
      refine (Ev.hash _).bind ?_
      split <;> exact .pure _⟩) t).then fun s₁ m f t₁ => ?_
  obtain ⟨s', l, m', f', t', q⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj
    (Q := fun j s' => ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      (s'.stored j (digest F T (.name b.sid (chain F T b.head (U ++ [.shown (v.map (eval 0))])) rho t))).isSome)
    (b := fun j x => b.Is F T (U ++ [.shown (v.map (eval 0))]) j x ∧ y j ∈ x.said.map (·.1))
    (fun j s s' m h rho t s1 e => by obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h rho t s1 e); rw [m.stored hw]; rfl)
    (fun s' m' f' mid j hj x hx ax => by
      have val {i} (hi : i ∈ b.J) : s'.valid b.sid b.M (y i) i := valid_at B ((o.frame f).frame f') (fun i hi => (mid i hi).imp fun _ z =>
        ⟨z.1, z.2.elim (fun w => ⟨w.1.party, w.1.batch, w.2⟩) fun w => ⟨w.1.party, w.1.batch, w.2⟩⟩) hi
      have ok : ¬ ¬ (P.length = (v.map (eval (point j))).length ∧ s'.valid b.sid b.M (y x.party) x.party ∧
          2 * p.f + 1 ≤ #{i | s'.valid b.sid b.M (y i) i}) := not_not.2 ⟨by simp [P], ax.1.party ▸ val hj,
        B.many.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, val hi⟩)⟩
      have go {r : List Fq × State κ × Unit} (h : Ev F T (match (c (v.map (eval 0))).map (eval (point j)) with
          | .store rho t s1 => Late.hash (.name b.sid (chain F T b.head (U ++ [.shown (v.map (eval 0))])) rho t) >>= fun name => pure ([], { s' with
              procs := s'.procs.set (b.n j) { x with seen := some ⟨b.J, b.head, U ++ [.shown (v.map (eval 0))], chain F T b.head (U ++ [.shown (v.map (eval 0))])⟩ }
              disk := s'.disk ++ [⟨x.party, name, b.sid, rho, t, s1⟩] }, ())
          | _ => pure ([], { s' with procs := s'.procs.set (b.n j) { x with
              seen := some ⟨b.J, b.head, U ++ [.shown (v.map (eval 0))], chain F T b.head (U ++ [.shown (v.map (eval 0))])⟩ } }, ())) r) :
          Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (.take (b.n j) P) s' ()) r := by
        simp only [step, (k.mono m).place m' hj ax.1 hc, ax.1.halted, ax.1.seen, Plan.map]
        refine (Ev.each fun i => Ev.hash _).bind ?_
        simp only [hP, h0]
        rw [if_neg ok]
        refine ((Ev.hash _).map _).bind ?_
        rw [chain_snoc] at h
        simp only [ax.1.halted] at h
        revert h
        cases (c (v.map (eval 0))).map (eval (point j)) <;> exact id
      have is : b.Is F T (U ++ [.shown (v.map (eval 0))]) j { x with
          seen := some ⟨b.J, b.head, U ++ [.shown (v.map (eval 0))], chain F T b.head (U ++ [.shown (v.map (eval 0))])⟩ } :=
        ⟨ax.1.party, ax.1.job, ax.1.batch, ax.1.points, rfl, ax.1.halted⟩
      cases e : c (v.map (eval 0))
      case store rho t s1 =>
        rw [e] at go
        obtain ⟨l, nx⟩ := next_step hF (.take (b.n j) P) hx ax.1.batch trivial (go ((Ev.hash _).bind (.pure _)))
        refine ⟨_, _, .single nx, ⟨List.prefix_append .., fun w hw => (List.mem_append.1 hw).imp_right fun hw => ?_⟩, ?_, rfl, is, ax.2⟩
        · rw [List.mem_singleton.1 hw, ax.1.party]; exact hs _ _ _ e _ _
        · rintro _ _ _ ⟨⟩
          exact List.find?_isSome.2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [ax.1.party]⟩
      all_goals
        rw [e] at go
        obtain ⟨l, nx⟩ := next_step hF (.take (b.n j) P) hx ax.1.batch trivial (go (.pure _))
        exact ⟨_, _, .single nx, .of rfl, nofun, rfl, is, ax.2⟩) t₁
  exact ⟨s', l, m', f', fun j hj => (t' j hj).imp fun _ z => ⟨z.1, z.2.1⟩, fun rho t s1 e j hj => q j hj rho t s1 e⟩
omit k o in
/-- The members follow any path that is true for their sharings and stores nothing, if its challenges are those of the table. -/
theorem follow (one : ∀ d, T (.challenge d) = Ext.of 1) (V : View p) (hV : ∀ r, .coin r ∈ V → r = Ext.of 1) {s U} (k : b.Runs Γ H E R s)
    (o : Alone b.n b.J b.sid s) (t : At b.n b.J s (b.Is F T U)) (h : Path False ((b.plan.run U).1.map (eval 0)) (b.plan.run U).2 V) :
    Moved F Γ H E T ω R b s (b.Is F T (U ++ V)) fun _ => True := by
  induction V generalizing s U with
  | nil => exact ⟨s, .refl, .of rfl, ⟨rfl, fun _ _ => rfl⟩, by simpa using t, trivial⟩
  | cons e V ih =>
    have t' : At b.n b.J s fun j x => b.Is F T U j x ∧ True := fun j hj => (t j hj).imp fun _ z => ⟨z.1, z.2, trivial⟩
    have first : Moved F Γ H E T ω R b s (b.Is F T (U ++ [e])) fun _ => True := by
      have h1 := h.1
      generalize hc : (b.plan.run U).1 = c at h1
      cases e <;> simp only [Engine.Witness.Fit] at h1
      case sums w =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        rename_i v _
        exact all_next hF B k _ (.sums · (v.map (eval 0))) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ a => a) (fun s' m _ _ j hj x h _ => by
          simp only [step, k.place m hj h hc, h.halted, h.seen, Plan.map, List.length_map, if_true]
          exact ((Ev.hash _).map _).map _) t'
      case coin r =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next hF B k _ .coin (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ a => a) (fun s' m _ _ j hj x h _ => by
          simp only [step, k.place m hj h hc, h.halted, h.seen, Plan.map]
          refine (Ev.look _).bind ?_
          rw [one, ← hV r (List.mem_cons_self ..)]
          exact ((Ev.hash _).map _).map _) t'
      case echoed =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_echo hF B k o hc t
      case shown w =>
        obtain ⟨n, x, h1, h2⟩ := h1
        cases c <;> cases h1
        obtain ⟨s', l, m, f, t, -⟩ := all_show hF B k o hc (fun rho t s1 e => (h2.resolve_left id rho t _ (congrArg (Plan.map (eval 0)) e)).elim) t
        exact ⟨s', l, m, f, t, trivial⟩
      case told =>
        obtain ⟨-, v, x, h1⟩ := h1
        cases c <;> cases h1
        obtain ⟨s', l, m, f, t, -⟩ := all_tell hF B k hc t
        exact ⟨s', l, m, f, fun j hj => (t j hj).imp fun _ z => ⟨z.1, z.2.1⟩, trivial⟩
      case message w =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next hF B k _ (.message · w) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ a => a) (fun s' m _ _ j hj x h _ => by
          simp only [step, k.place m hj h hc, h.halted, h.seen, Plan.map]
          exact ((Ev.hash _).map _).map _) t'
    simpa using first.then fun s₁ m f t₁ => ih (fun r hr => hV r (List.mem_cons_of_mem _ hr)) (k.mono m) (o.frame f) t₁
      (by simpa only [Plan.run_snoc, Plan.after_map] using h.2)
end Gyre.Late.Witness
