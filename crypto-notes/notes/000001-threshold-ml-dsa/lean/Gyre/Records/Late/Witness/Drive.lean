import Gyre.Records.Late.Witness.Moves
/-! # The honest members of a batch follow a true transcript -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows trim Event View Plan Coins Suite Ext header gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Engine.Witness (Path)
open Gyre.Reshare.Witness (coef_at)
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {T : (x : In κ) → x.Out} {ω : Draws κ}
  {R : Rule κ} {b : Bat κ} {s : State κ} {U : View p}

theorem Bat.Is.next {j x} (h : b.Is F T U j x) (e : Event p) (said) : b.Is F T (U ++ [e]) j { x with
    said, seen := some ⟨b.J, b.head, U ++ [e], digest F T (.next (chain F T b.head U) e)⟩ } :=
  ⟨h.party, h.job, h.line, h.batch, h.points, by rw [chain_snoc], h.halted⟩
theorem Bat.Is.say {j x} (h : b.Is F T U j x) (said) : b.Is F T U j { x with said } := ⟨h.party, h.job, h.line, h.batch, h.points, h.seen, h.halted⟩
/-- The openings after a lock, once `x` has released at the transcript `V`. -/
def marked (s : State κ) (x : Proc κ) (sid V : κ.Digest) (k : ℕ) (l : Bool) : List (Mark κ) :=
  if l ∧ ¬ ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V then ⟨x.job, x.line, sid, V, k⟩ :: s.first else s.first
theorem marked_safe {x : Proc κ} (h : Safe x.job) (sid V k l) : ∀ y ∈ marked s x sid V k l, y ∈ s.first ∨ Safe y.job := fun y hy => by
  unfold marked at hy
  split at hy
  · exact (List.mem_cons.1 hy).symm.imp_right fun e => by rw [e]; exact h
  · exact .inl hy
theorem marked_eq (x : Proc κ) (sid V k) (l : Bool) (t : State κ) (e : t.first = s.first) :
    (if l then if ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V then t else { t with first := ⟨x.job, x.line, sid, V, k⟩ :: s.first } else t) =
      { t with first := marked s x sid V k l } := by
  unfold marked
  cases l
  · simp [← e]
  · by_cases h : ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V
    · rw [if_pos rfl, if_pos h, if_neg fun a => a.2 h, ← e]
    · rw [if_pos rfl, if_neg h, if_pos ⟨rfl, h⟩]
theorem Ev.marked (x : Proc κ) (sid V k) (l : Bool) (t : State κ) (e : t.first = s.first) (v : List Fq) :
    Ev F T (Pure.pure (v, if l then if ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V then t else
      { t with first := ⟨x.job, x.line, sid, V, k⟩ :: s.first } else t, ())) (v, { t with first := marked s x sid V k l }, ()) := by
  rw [marked_eq x sid V k l t e]; exact .pure _
theorem Ev.marked_true (x : Proc κ) (sid V k) (t : State κ) (e : t.first = s.first) (v : List Fq) :
    Ev F T (Pure.pure (v, if ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V then t else
      { t with first := ⟨x.job, x.line, sid, V, k⟩ :: s.first }, ())) (v, { t with first := Witness.marked s x sid V k true }, ()) :=
  Ev.marked x sid V k true t e v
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
    (h : ∀ s' j x, b.Is F T U j x → place Γ H E s' x = (c.map (eval (b.job.com.point j)), (b.plan.run U).2) → ∃ v f, (∀ y ∈ f, y ∈ s'.first ∨ Safe y.job) ∧
      Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (mv (b.n j)) s' ())
        (v, { s' with procs := s'.procs.set (b.n j) { x with said := (y j, U) :: x.said }, first := f }, ()))
    (t : At b.n b.J s (b.Is F T U)) : Moved F Γ H E T ω R b s (fun j x => b.Is F T U j x ∧ y j ∈ x.said.map (·.1)) fun _ => True := by
  obtain ⟨s', l, m, f, t', -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj (Q := fun _ _ => True)
    (b := fun j x => b.Is F T U j x ∧ y j ∈ x.said.map (·.1)) (fun _ _ _ _ _ => trivial) (fun s' m f _ j hj x hx ax => by
      obtain ⟨v, f, hf, e⟩ := h s' j x ax (k.place m hj ax hc)
      obtain ⟨l, nx⟩ := next_step hF (mv (b.n j)) (by rw [hn]; exact hx) ax.batch (hm _) (by rw [hn]; exact e)
      exact ⟨_, _, .single nx, .mark rfl rfl hf, trivial, rfl, ax.say _, List.mem_cons_self ..⟩) t
  exact ⟨s', l, m, f, t', trivial⟩
include o
theorem all_echo {c} (hc : (b.plan.run U).1 = .echo c) (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (b.Is F T (U ++ [.echoed])) fun _ => True :=
  (all_say hF B k hc .vouch (fun _ => .vouch (chain F T b.head U)) (fun _ _ => rfl) (fun _ => trivial) (fun s' j x h e => ⟨[], s'.first, fun _ => .inl, by
    simp only [step, e, h.halted, h.seen, Plan.map]; exact .pure _⟩) t).then fun s₁ m f t₁ =>
  all_next hF B (k.mono m) .echoed .pass (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ a => a) (fun s' m' f' mid j hj x h a => by
    simp only [step, (k.mono m).place m' hj h hc, h.halted, h.seen, Plan.map]
    rw [if_pos ⟨a, (h.job ▸ B.quorum).trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, valid_at B ((o.frame f).frame f') mid hi⟩)⟩]
    exact ((Ev.hash _).map _).map _) t₁
omit o in
theorem all_tell {v c} (hk : ∀ a d, b.job ≠ .reshare a d) (hc : (b.plan.run U).1 = .tell v c) (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (fun j x => b.Is F T (U ++ [.told]) j x ∧
      (Claim.shares (chain F T b.head U) (digest F T (.body (v.map (eval (b.job.com.point j))))), U) ∈ x.said) fun _ => True := by
  obtain ⟨s', l, m, f, t', -⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj (Q := fun _ _ => True)
    (b := fun j x => b.Is F T (U ++ [.told]) j x ∧ (Claim.shares (chain F T b.head U) (digest F T (.body (v.map (eval (b.job.com.point j))))), U) ∈ x.said)
    (fun _ _ _ _ _ => trivial) (fun s' m f _ j hj x hx ax => by
      let y : Proc κ := { x with
        said := (Claim.shares (chain F T b.head U) (digest F T (.body (v.map (eval (b.job.com.point j))))), U) :: x.said
        seen := some ⟨b.J, b.head, U ++ [.told], digest F T (.next (chain F T b.head U) .told)⟩ }
      have e : Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (.release (b.n j)) s' ()) (v.map (eval (b.job.com.point j)),
          { s' with procs := s'.procs.set (b.n j) y, first := marked s' x b.sid (chain F T b.head U) 0 (b.plan.run U).2 }, ()) := by
        simp only [step, k.place m hj ax hc, ax.halted, ax.seen, Plan.map]
        split
        · exact absurd (ax.job.symm.trans ‹_›) (hk _ _)
        simp only [plainHook, via_pure, pure_bind, if_true, y, ax.halted]
        refine (Ev.hash _).bind (((Ev.hash _).map _).bind ?_)
        exact Ev.marked (s := s') x _ _ _ _ _ (by rfl) _
      obtain ⟨l, nx⟩ := next_step hF (.release (b.n j)) hx ax.batch trivial e
      exact ⟨_, y, .single nx, .mark rfl rfl (marked_safe (ax.job ▸ B.safe) _ _ _ _), trivial, rfl, ax.next .told _, List.mem_cons_self ..⟩) t
  exact ⟨s', l, m, f, t', trivial⟩
omit o in
/-- Each member of a resharing sends its vector. -/
theorem all_gift {v c a d} (hk : b.job = .reshare a d) (hc : (b.plan.run U).1 = .tell v c)
    (hg : ∀ j, R.gift ((j, b.sid, chain F T b.head U), v.map (eval (b.job.com.point j)))) (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (b.Is F T (U ++ [.told])) fun s' => ∀ j ∈ b.J, (s'.gift j b.sid (chain F T b.head U)).isSome := by
  refine each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj
    (Q := fun j s' => (s'.gift j b.sid (chain F T b.head U)).isSome) (b := b.Is F T (U ++ [.told]))
    (fun j s s' m h => by obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h; rw [m.gave hw]; rfl) (fun s' m f _ j hj x hx ax => ?_) t
  let y : Proc κ := { x with
    said := (Claim.shares (chain F T b.head U) (digest F T (.body [])), U) :: x.said
    seen := some ⟨b.J, b.head, U ++ [.told], digest F T (.next (chain F T b.head U) .told)⟩ }
  have e : Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (.release (b.n j)) s' ())
      ((p.C ∩ (κ.next a).members).toList.flatMap (slice (v.map (eval (b.job.com.point j)))), { s' with
        procs := s'.procs.set (b.n j) y, gifts := s'.gifts ++ [((x.party, b.sid, chain F T b.head U), v.map (eval (b.job.com.point j)))]
        first := marked s' x b.sid (chain F T b.head U) 0 true }, ()) := by
    simp only [step, k.place m hj ax hc, ax.halted, ax.seen, Plan.map]
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := Job.reshare.inj (hk.symm.trans (ax.job.symm.trans e))
      refine (Ev.hash _).bind (((Ev.hash _).map _).bind ?_)
      simp only [y, ax.halted]
      exact Ev.marked_true (s := s') x _ _ _ _ (by rfl) _
    · rename_i e; exact absurd (ax.job.trans hk) (e _ _)
  obtain ⟨l, nx⟩ := next_step hF (.release (b.n j)) hx ax.batch trivial e
  refine ⟨_, y, .single nx, ⟨List.prefix_refl _, fun _ => .inl, List.prefix_append .., fun w hw => (List.mem_append.1 hw).imp_right fun hw => ?_,
    marked_safe (ax.job ▸ B.safe) _ _ _ _⟩, ?_, rfl, ax.next .told _⟩
  · rw [List.mem_singleton.1 hw, ax.party]; exact hg j
  · rw [State.gift, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [ax.party]⟩
theorem all_show {v note c} (hc : (b.plan.run U).1 = .show v note c) (hs : ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      ∃ a, b.job = .keygen a ∧ ∀ j, let V := chain F T b.head (U ++ [.shown (v.map (eval 0))])
        R.share ⟨j, .born (digest F T (.name b.sid V rho t)) a b.sid V rho t, fun i => (s1 i).eval (b.job.com.point j)⟩)
    (t : At b.n b.J s (b.Is F T U)) :
    Moved F Γ H E T ω R b s (b.Is F T (U ++ [.shown (v.map (eval 0))])) fun s' => ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      ∀ j ∈ b.J, (s'.stored j (digest F T (.name b.sid (chain F T b.head (U ++ [.shown (v.map (eval 0))])) rho t))).isSome := by
  have low : ∀ x ∈ v, x.natDegree ≤ b.job.com.f := (hc ▸ B.low.run U : (Plan.show v note c).Low b.job.com.f).1
  let P : List (Poly p) := v.map fun x i => x.coeff i
  have hP (j) : P.map (b.job.com.at · j) = v.map (eval (b.job.com.point j)) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => coef_at _ ((low x hx).trans B.degree) j
  have h0 : P.map (· 0) = v.map (eval 0) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  have hcut : ∀ y ∈ P, b.job.com.cut y = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    funext i; simp only [Committee.cut]; split
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by have := low x hx; omega)).symm
  let y (j : Party p) : Claim κ := .shares (chain F T b.head U) (digest F T (.body (v.map (eval (b.job.com.point j)))))
  refine (all_say hF B k hc .release y (fun _ _ => rfl) (fun _ => trivial) (fun s' j x h e => ⟨v.map (eval (b.job.com.point j)),
    marked s' x b.sid (chain F T b.head U) note.length (b.plan.run U).2, marked_safe (h.job ▸ B.safe) _ _ _ _, by
      simp only [step, e, h.halted, h.seen, Plan.map, plainHook, via_pure, pure_bind, Bool.false_eq_true, if_false]
      refine (Ev.hash _).bind ?_
      exact Ev.marked (s := s') x _ _ _ _ _ (by rfl) _⟩) t).then fun s₁ m f t₁ => ?_
  obtain ⟨s', l, m', f', t', q⟩ := each_member (F := F) (Γ := Γ) (H := H) (E := E) (T := T) (ω := ω) (R := R) B.inj
    (Q := fun j s' => ∀ rho t s1, c (v.map (eval 0)) = .store rho t s1 →
      (s'.stored j (digest F T (.name b.sid (chain F T b.head (U ++ [.shown (v.map (eval 0))])) rho t))).isSome)
    (b := fun j x => b.Is F T (U ++ [.shown (v.map (eval 0))]) j x ∧ y j ∈ x.said.map (·.1))
    (fun j s s' m h rho t s1 e => by obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h rho t s1 e); rw [m.stored hw]; rfl)
    (fun s' m' f' mid j hj x hx ax => by
      have val {i} (hi : i ∈ b.J) : s'.valid b.sid b.M (y i) i := valid_at B ((o.frame f).frame f') (fun i hi => (mid i hi).imp fun _ z =>
        ⟨z.1, z.2.elim (fun w => ⟨w.1.party, w.1.batch, w.2⟩) fun w => ⟨w.1.party, w.1.batch, w.2⟩⟩) hi
      have ok : ¬ ¬ (P.length = (v.map (eval (b.job.com.point j))).length ∧ (∀ c ∈ P, b.job.com.cut c = c) ∧ s'.valid b.sid b.M (y x.party) x.party ∧
          2 * b.job.com.f + 1 ≤ #{i | s'.valid b.sid b.M (y i) i}) := not_not.2 ⟨by simp [P], hcut, ax.1.party ▸ val hj,
        B.many.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, val hi⟩)⟩
      let W := chain F T b.head (U ++ [.shown (v.map (eval 0))])
      let x' : Proc κ := { x with seen := some ⟨b.J, b.head, U ++ [.shown (v.map (eval 0))], W⟩ }
      have go {r : List Fq × State κ × Unit} (h : Ev F T (match (c (v.map (eval 0))).map (eval (b.job.com.point j)), b.job with
          | .store rho t s1, .keygen a => Late.hash (.name b.sid W rho t) >>= fun name => pure ([], { s' with
              procs := s'.procs.set (b.n j) x', disk := s'.disk ++ [⟨x.party, .born name a b.sid W rho t, s1⟩] }, ())
          | _, _ => pure ([], { s' with procs := s'.procs.set (b.n j) x' }, ())) r) :
          Ev F T (step F Γ H E plainHook ω.1 (b.n j) x b.sid b.M (.take (b.n j) P) s' ()) r := by
        simp only [step, (k.mono m).place m' hj ax.1 hc, ax.1.halted, ax.1.seen, Plan.map]
        refine (Ev.each fun i => Ev.hash _).bind ?_
        simp only [ax.1.job, hP, h0]
        rw [if_neg ok]
        refine ((Ev.hash _).map _).bind ?_
        simp only [W, x', chain_snoc, ax.1.halted, ax.1.job] at h
        revert h
        cases (c (v.map (eval 0))).map (eval (b.job.com.point j)) <;> cases b.job <;> exact id
      have is : b.Is F T (U ++ [.shown (v.map (eval 0))]) j x' :=
        ⟨ax.1.party, ax.1.job, ax.1.line, ax.1.batch, ax.1.points, rfl, ax.1.halted⟩
      cases e : c (v.map (eval 0))
      case store rho t s1 =>
        obtain ⟨a, ea, ha⟩ := hs _ _ _ e
        rw [e] at go
        simp only [Plan.map] at go
        generalize hv : (eval (b.job.com.point j) ∘ s1 : Vec 5 Fq) = w at go
        rw [ea] at go
        obtain ⟨l, nx⟩ := next_step hF (.take (b.n j) P) hx ax.1.batch trivial (go ((Ev.hash _).bind (.pure _)))
        refine ⟨_, _, .single nx, ⟨List.prefix_append .., fun w hw => (List.mem_append.1 hw).imp_right fun hw => ?_, List.prefix_refl _,
          fun _ => .inl, fun _ => .inl⟩, ?_, rfl, is, ax.2⟩
        · rw [List.mem_singleton.1 hw, ax.1.party, ← hv]; exact ha j
        · rintro _ _ _ ⟨⟩
          exact List.find?_isSome.2 ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [ax.1.party, Line.name, W]⟩
      all_goals
        rw [e] at go
        obtain ⟨l, nx⟩ := next_step hF (.take (b.n j) P) hx ax.1.batch trivial (go (.pure _))
        exact ⟨_, _, .single nx, .of rfl, nofun, rfl, is, ax.2⟩) t₁
  exact ⟨s', l, m', f', fun j hj => (t' j hj).imp fun _ z => ⟨z.1, z.2.1⟩, fun rho t s1 e j hj => q j hj rho t s1 e⟩
omit k o in
/-- The members follow any path that is true for their sharings and stores nothing, if its challenges are those of the table. -/
theorem follow (one : ∀ d, T (.challenge d) = Ext.of 1) (V : View p) (hV : ∀ r, .coin r ∈ V → r = Ext.of 1)
    (hk : (∀ a d, b.job ≠ .reshare a d) ∨ .told ∉ V) {s U} (k : b.Runs Γ H E R s)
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
        obtain ⟨s', l, m, f, t, -⟩ := all_tell hF B k (hk.resolve_right fun h => h (List.mem_cons_self ..)) hc t
        exact ⟨s', l, m, f, fun j hj => (t j hj).imp fun _ z => ⟨z.1, z.2.1⟩, trivial⟩
      case message w =>
        obtain ⟨x, h1⟩ := h1
        cases c <;> cases h1
        exact all_next hF B k _ (.message · w) (fun _ _ => rfl) (fun _ => trivial) (fun _ _ _ a => a) (fun s' m _ _ j hj x h _ => by
          simp only [step, k.place m hj h hc, h.halted, h.seen, Plan.map]
          exact ((Ev.hash _).map _).map _) t'
    simpa using first.then fun s₁ m f t₁ => ih (fun r hr => hV r (List.mem_cons_of_mem _ hr))
      (hk.imp_right fun h h' => h (List.mem_cons_of_mem _ h')) (k.mono m) (o.frame f) t₁
      (by simpa only [Plan.run_snoc, Plan.after_map] using h.2)
end Gyre.Records.Late.Witness
