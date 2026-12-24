import Gyre.Records.Proof.FollowNext
/-! # Moves that count tags and signatures: pass, take and disclose -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
theorem valid_runs {ρ : Reader z α} {x : Proc p π} {sid y τ a A b} (h : ρ.Runs (valid enc x sid y τ) a A b) (i) (hi : i ∈ A) :
    (sid.2 i).isSome ∧ ((∃ k, τ i = some (.inl k)) ∨ i ∈ p.C ∨ ρ.Signed b i (enc (.claim sid (y i)))) := by
  obtain ⟨v, run, rfl⟩ := h.map
  obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
  obtain ⟨c, c', -, r, le⟩ := run.each i
  refine ⟨h1, ?_⟩
  split at r
  · exact .inl ⟨_, ‹_›⟩
  · by_cases e : i ∈ p.C
    · exact .inr (.inl e)
    · exact .inr (.inr (le.2 _ _ (r.le.2 _ _ (r.signedBy h2 e))))
  · exact absurd (r.pure.1 ▸ h2) id
theorem getD_flat {a b : ℕ} (c : Fin a → Fin b → Fq) (i : Fin a) (k : Fin b) :
    ((List.ofFn c).flatMap List.ofFn).getD (i.val * b + k.val) 0 = c i k := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero => rw [List.getD_append _ _ _ _ (by simp)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega), ← ih (fun i => c i.succ) i]
      congr 1; simp [Nat.succ_mul]; omega
variable (G : Γ.Good) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (nb : ¬ s.Bad)
include T in
theorem said_ideal {sid a i c c'} (hs : trSid s sid = some a) (h : ∃ w ∈ s.state.dealer sid i, c ∈ w.2.said)
    (hc : trClaim s sid c = some c') : (i, a, c') ∈ t.said := by
  obtain ⟨⟨n, x⟩, hw, hx⟩ := h
  obtain ⟨-, h2, rfl, h4, h5⟩ := State.dealer_iff.1 hw
  obtain ⟨M, hM, e⟩ := Option.map_eq_some_iff.1 h5
  obtain ⟨A, W, m⟩ := T.procs n x h2
  obtain rfl : sid = (x.job, M.1) := Prod.ext h4.symm e.symm
  obtain ⟨y, hy, r⟩ := m.said M hM c hx
  rw [hc] at hy; cases hy
  simp only [trSid, m.task, Option.map_some, Option.some.injEq] at hs; exact hs ▸ r
include T in
/-- Each member that passes the sieved check counts in the ideal game. -/
theorem valid_ideal {n x v M a W y τ A} {y' : Party p → Statement p} (h : At g ω Γ H E s s' t n x v M a W)
    (hy : ∀ i, trClaim s (x.job, M.1) (y i) = some (y' i)) (own : y x.party ∈ x.said)
    (run : (reader g z (widthOf Γ H E) ω gf).Runs (valid enc x (x.job, M.1) y (scrub s.state x (x.job, M.1) y τ)) s A u) :
    ∀ i ∈ insert x.party A, t.valid (a, M.1) (y' i) i := fun i hi => by
  have f := (T.good.procs n x h.left).dealt M h.members
  rcases mem_insert.1 hi with rfl | hi
  · exact ⟨by show (M.1 x.party).isSome; rw [f.1]; rfl, .inr (said_ideal T h.sid ⟨(n, x), State.dealer_iff.2 ⟨f.1, h.left, rfl, rfl, by rw [h.members]; rfl⟩, own⟩ (hy _))⟩
  obtain ⟨l, ⟨k, e⟩ | c | c⟩ := valid_runs run i hi
  · refine ⟨l, ?_⟩
    unfold scrub at e; split at e
    · split at e
      · rename_i c; exact c.imp id fun ⟨w, hw, b, _⟩ => said_ideal T h.sid ⟨w, hw, b⟩ (hy i)
      · cases e
    · rename_i ne; exact absurd e (ne k)
  · exact ⟨l, .inl c⟩
  · exact ⟨l, .inr (said_ideal T h.sid (T.good.signed i _ ((Quiet.valid ..).old run c)) (hy i))⟩
theorem count_ge {a y} {A : Finset (Party p)} (h : ∀ i ∈ A, t.valid a y i) : #A ≤ t.count a y :=
  card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, h i hi⟩
theorem At.awake {n x v M a W} (h : At g ω Γ H E s s' t n x v M a W) (hh : x.halted = false) : n ∉ s.opened := fun c => by
  simpa [hh] using (h.mirror.opened c M h.members).1
variable [Countable π.kem.EK]
include G inj T nb
theorem step_pass (n τ) : Couples g z keys ω gf enc Γ H E s s' t (.pass n τ) := by
  obtain ⟨τ', sv⟩ : ∃ τ', sieved s (.pass n τ) = .pass n τ' := by
    unfold sieved sieve; split; exact ⟨_, rfl⟩; split
    · split <;> first | exact ⟨_, rfl⟩ | (rename_i e; cases e; try exact ⟨_, rfl⟩)
    · exact ⟨_, rfl⟩
  refine at_cases (mv := .pass n τ) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .pass n τ) (mv' := .pass n) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hl <;> cases sc <;> try exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR)
  cases c <;> cases c' <;> first | exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR) | (simp only [Plan.map, reduceCtorEq] at sh; done) | skip
  rw [sv] at eL eR; dsimp only at eL eR
  rename_i V k k'
  obtain rfl : τ' = scrub s.state _ (job, M.1) (fun _ => .vouch V) τ := by
    have := h.members; dsimp only at this; subst this
    have := sv; simp only [sieved, if_neg (h.awake rfl), sieve, h.left, Move.pass.injEq] at this; exact this.2.symm
  refine step_after inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.valid ..) fun A u m run gd _ => ⟨rfl, ?_⟩
  dsimp only at gd ⊢
  split_ifs at gd ⊢ with c c' c'
  · have hv := (h.mirror.script V rfl M h.members).1
    have all := valid_ideal T h (y' := fun _ => .vouch W) (fun _ => by simp [trClaim, hv]) c.1 run
    have := T.next m h rfl gd
    have hi := h.ideal; simp only [Move.proc] at hi
    have c1 := ((all j (mem_insert_self ..)).2.resolve_left (T.good.procs _ _ h.left).honest)
    simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, c1, h.com, c.2.trans (count_ge all)]
    exact this
  · exact absurd (moved_script h.right rfl rfl) c'
  · exact absurd rfl c'
  · exact T.stay m gd
theorem step_take (n P τ) : Couples g z keys ω gf enc Γ H E s s' t (.take n P τ) := by
  obtain ⟨τ', sv⟩ : ∃ τ', sieved s (.take n P τ) = .take n P τ' := by
    unfold sieved sieve; split; exact ⟨_, rfl⟩; split
    · split <;> first | exact ⟨_, rfl⟩ | (rename_i e; cases e; try exact ⟨_, rfl⟩)
    · exact ⟨_, rfl⟩
  refine at_cases (mv := .take n P τ) G T nb trivial (fun a b _ => step_idle inj T (by simp [Move.kind]) rfl (by simp) a b) fun x v M a W h eL eR => ?_
  have idle := step_idle (keys := keys) (mv := .take n P τ) (mv' := .take n P) (Γ := Γ) (H := H) (E := E) inj T (by simp [Move.kind]) rfl (by simp)
  have nd := h.node; have sh := h.shape; have lock := h.lock
  unfold step at eL eR
  generalize hp : place Γ H E s.state x = c at *; generalize place Γ H E s'.state _ = c' at *
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hl <;> cases sc <;> try exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR)
  cases c <;> cases c' <;> first | exact idle (by rw [sv] at *; exact eL) (by rw [sv] at *; exact eR) | (simp only [Plan.map, reduceCtorEq] at sh; done) | skip
  rw [sv] at eL eR; dsimp only at eL eR
  rename_i V w nt k w' nt' k'
  obtain rfl : τ' = scrub s.state _ (job, M.1) (fun i => .shares V (P.map (job.com.at · i))) τ := by
    have := h.members; dsimp only at this; subst this
    have := sv; simp only [sieved, if_neg (h.awake rfl), sieve, h.left, Move.take.injEq] at this; exact this.2.2.symm
  have len : w'.length = w.length := by simpa [Plan.map, Plan.front] using congrArg (fun c : Plan PUnit => c.front.2.1.length) sh
  have nx : (k' (P.map (· 0))).map (fun _ => PUnit.unit) = (k (P.map (· 0))).map fun _ => PUnit.unit := by
    simp only [Plan.map, Plan.show.injEq] at sh; exact congrFun sh.2.2 _
  rw [len, bind_pure_comp] at eR; rw [bind_pure_comp] at eL
  refine step_after inj T (by simp [Move.kind]) rfl (by simp) ((congrArg (drive enc Γ H E · s.state) sv).trans eL) ((congrArg (drive enc Γ H E · s'.state) sv).trans eR) (.valid ..) fun A u m run gd _ => ⟨rfl, ?_⟩
  dsimp only at gd ⊢
  by_cases c : P.length = w.length ∧ (∀ c ∈ P, job.com.cut c = c) ∧ Claim.shares V (P.map (job.com.at · j)) ∈ sd ∧ 2 * job.com.f + 1 ≤ #(insert j A)
  swap
  · simp only [if_neg c] at gd ⊢; rw [if_neg (fun h => h rfl)]; exact T.stay m gd
  simp only [if_pos c] at gd ⊢
  have hv := (h.mirror.script V rfl M h.members).1
  have all := valid_ideal T h (y' := fun i => .shares W (P.map (job.com.at · i))) (fun _ => by simp [trClaim, hv]) c.2.2.1 run
  have hi := h.ideal; simp only [Move.proc] at hi
  have c2 : 2 * job.com.f + 1 ≤ #{i | t.valid (a, M.1) (.shares W (P.map (job.com.at · i))) i} :=
    c.2.2.2.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, all i hi⟩)
  simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, hi, Option.elim, Reshare.step, nd, show a.com = job.com from h.com, c.1, eq_true c.2.1,
    all j (mem_insert_self ..), c2]
  generalize hk : k (P.map (· 0)) = d at gd nx ⊢; generalize k' (P.map (· 0)) = d' at nx ⊢
  cases d <;> cases d' <;> first
    | (simp only [Plan.map, reduceCtorEq] at nx; done)
    | (dsimp only at gd ⊢; rw [if_pos (moved_script h.right rfl rfl)]; exact T.next m h rfl gd)
    | skip
  rename_i rho tt s1 rho' tt' s1'
  obtain ⟨rfl, rfl, -⟩ : rho' = rho ∧ tt' = tt ∧ _ := by simpa only [Plan.map, Plan.store.injEq] using nx
  dsimp only at gd ⊢; rw [if_pos (moved_script h.right rfl rfl)]
  obtain ⟨R, r, rfl⟩ : ∃ R r, job = .keygen R r := place_store (congrArg Prod.fst hp) hk
  obtain rfl : _ = a := Option.some.inj (trTask_keygen.symm.trans h.mirror.task)
  refine T.put m h.left rfl gd ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩ ?_ rfl rfl
    (fun w => ⟨_, _, h.mirror.step w m.items m.known m.opened ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩ (fun _ h => h)
      (by rw [h.members]; exact getElem?_set' h.ideal _) (fun c => by cases c) rfl rfl (.inr ⟨V, rfl, _, rfl, rfl⟩) (fun _ _ _ h => .inl h) id⟩)
    (fun _ h => h) (fun _ _ h => .inl h) (fun w => List.rel_append (T.diskW w) (.cons ⟨rfl, ?_, rfl⟩ .nil)) T.firstW
  · refine ⟨?_, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (T.bare.2 x) fun e => e ▸ rfl⟩
    have := T.bare.1; simp only [State.bare, State.mk.injEq, List.map_set, List.map_append] at this ⊢
    exact ⟨by rw [this.1]; rfl, by rw [this.2.1]; rfl, trivial, this.2.2.2⟩
  · simp only [Job.rows, Nat.unpair_pair]; exact trName_born.2 ⟨_, trView_push _ (w.view hv), rfl⟩
theorem step_disclose (n τ) : Couples g z keys ω gf enc Γ H E s s' t (.disclose n τ) := by
  obtain ⟨τ', sv⟩ : ∃ τ', sieved s (.disclose n τ) = .disclose n τ' := by
    unfold sieved sieve; split; exact ⟨_, rfl⟩; split
    · split <;> first | exact ⟨_, rfl⟩ | (rename_i e; cases e; try exact ⟨_, rfl⟩)
    · exact ⟨_, rfl⟩
  have main {α : Type} {core : Code p π α} {f : α → Sent p π} (eL : drive enc Γ H E (sieved s (.disclose n τ)) s.state = (fun a => (f a, s.state)) <$> core)
      (eR : drive enc Γ H E (sieved s (.disclose n τ)) s'.state = (fun a => (f a, s'.state)) <$> core) (calm : Calm core)
      (fin : ∀ a u, (reader g z (widthOf Γ H E) ω gf).Runs core s a u → (f a).keys ≠ [] → ∃ x v M A W, At g ω Γ H E s s' t n x v M A W ∧ x.halted ∧ .vote ∈ x.said ∧
        x.job.com.T ≤ t.count (A, M.1) .vote) : Couples g z keys ω gf enc Γ H E s s' t (.disclose n τ) := by
    unfold Couples mimic
    rw [host_other (by simp [Move.kind])]; unfold driveSim; rw [lft_get, show ahead (.disclose n τ) = pure () from rfl, pure_bind, lft_bind, rgt_bind]
    refine coupled_bind (couple_shadowed inj T (by rw [sv]; simp [Move.kind]) eL eR calm) ?_
    rintro _ _ ⟨a, u, rfl, rfl, m, run, gd, -⟩
    have T' := T.stay m gd
    dsimp only; rw [lft_modify]
    by_cases c : (f a).keys ≠ []
    swap
    · rw [if_neg (fun h => c h.2), if_neg c]; exact Coupled.pure (.inr ⟨rfl, T'⟩)
    obtain ⟨x, v, M, A, W, h, hh, hv, hc⟩ := fin a u run c
    have w : Wider s (u.on s.state) := by rw [on_self m]; exact m.wider
    have said : (x.party, (A, M.1), Statement.vote) ∈ t.said := by
      obtain ⟨_, e, r⟩ := h.mirror.said M h.members _ hv; cases e; exact r
    have io : idealOn g ω Γ H E (.disclose n) t =
        ((List.ofFn (ω.of n)).flatMap List.ofFn, { t with disclosed := (x.party, A, M.1) :: t.disclosed }) := by
      simp only [idealOn, moveOn, Reshare.answer, Reshare.Move.proc, h.ideal, Option.elim, Reshare.step, said, h.com, hc]; rfl
    rw [if_pos ⟨rfl, c⟩, if_pos c, rgt_bind, rgt_ideal, PMF.pure_bind, io]
    dsimp only
    rw [rgt_get, show (u.on s'.state).state.procs[n]? = some _ from h.right]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    have r1 (l) : pointsAt ω (u.on s.state) n l = fun t => x.job.com.at (trim (Batch.rows (x.job, M.1)) (dealt ω x.job.com n) t) l := by
      simp [pointsAt, Shadow.on, h.left, h.members]
    let u₂ : Shadow p π := { u.on s.state with
      opened := n :: u.opened
      known := Function.update u.known n fun l => some fun t => x.job.com.at (trim (Batch.rows (x.job, M.1)) (dealt ω x.job.com n) t) l }
    have w' : Wider (u.on s.state) u₂ := ⟨List.prefix_refl _, fun _ _ _ h => h⟩
    have := T'.update (n := n) (st' := s'.state) (t₁ := { t with disclosed := (x.party, A, M.1) :: t.disclosed }) (u := u₂)
      (List.prefix_refl _) (later_same rfl) T'.listed (fun sid i y hy => ?_) (T'.good.carry rfl fun sid i w hw =>
        and_self_iff.2 ⟨_, shadow_dealer.2 ⟨w, hw, rfl⟩, rfl⟩) T.bare
      (fun k c => ⟨rfl, rfl, rfl, Function.update_of_ne c .., fun h => (List.mem_cons.1 h).resolve_left c⟩) T.length (fun y hy => ?_)
      (fun _ h => h) (fun _ h => .inl h) (T'.diskW w') (T'.firstW w') fun k hk => (List.mem_cons.1 hk).symm.imp id fun (e : k = n) => ⟨x, e ▸ h.left, by simp [h.members]⟩
    · convert this using 1
      · simp only [Move.proc, u₂, ← r1]; rfl
      · simp only [getD_flat, Shadow.on, h.right, h.members, Option.bind_some, Option.map_some, Option.getD_some, u₂]; rfl
    · obtain ⟨c, b, hb, k⟩ := T'.shows sid i y hy
      refine ⟨c, b, w'.sid hb, fun l hl => ?_⟩
      by_cases e : y.1 = n
      · obtain ⟨⟨_, x'⟩, hw, rfl⟩ := shadow_dealer.1 hy
        obtain ⟨-, h2, rfl, h4, h5⟩ := State.dealer_iff.1 hw
        obtain rfl : x' = x := Option.some.inj (h2.symm.trans (by cases e; exact h.left))
        rw [h.members] at h5
        obtain rfl : sid = (x'.job, M.1) := Prod.ext h4.symm (Option.some.inj h5).symm
        rw [w.sid h.sid] at hb; cases hb; exact .inr (.head _)
      · exact (k l (by simp only [u₂, Function.update_of_ne e] at hl; exact hl)).imp id (.tail _)
    · obtain rfl : x = y := Option.some.inj (h.left.symm.trans hy)
      have r := h.mirror.wider (t₁ := t) w rfl (congrFun m.items n) (congrFun m.known n) (fun h => m.opened ▸ h) fun _ h => h
      refine ⟨A, W, w'.task r.task, r.proc, r.fresh, fun M' hM o ho => ?_, r.script, r.said, r.voted, fun _ M' hM => ?_⟩
      · obtain rfl : M = M' := Option.some.inj (h.members.symm.trans hM)
        obtain ⟨a, b, c, -, -, d⟩ := r.dealt M hM o ho
        exact ⟨a, b, c, fun l v hv => by simpa using (Option.some.inj (by simpa [u₂] using hv)).symm, fun l _ => by simp [u₂], d⟩
      · obtain rfl : M = M' := Option.some.inj (h.members.symm.trans hM); exact ⟨hh, hv, hc⟩
  refine at_cases (mv := .disclose n τ) G T nb trivial
    (fun a b _ => main (core := pure ()) (f := fun _ => {}) a b trivial fun _ _ _ c => absurd rfl c) fun x v M a W h eL eR => ?_
  rw [sv] at eL eR; unfold step at eL eR
  generalize place Γ H E s.state x = c at eL; generalize place Γ H E s'.state _ = c' at eR
  obtain ⟨c, lk⟩ := c; obtain ⟨c', lk'⟩ := c'; dsimp only at eL eR; rw [sv] at main
  refine main (core := valid enc x (x.job, M.1) (fun _ => .vote) τ')
    (f := fun A => if .vote ∈ x.said ∧ x.job.com.T ≤ #(insert x.party A) then { keys := List.ofFn x.out ++ List.ofFn x.coins } else {})
    (eL.trans (congrArg (· <$> _) (funext fun A => by split <;> rfl))) (eR.trans (congrArg (· <$> _) (funext fun A => by split <;> rfl))) (.valid ..) fun A u run c => ?_
  have c' : .vote ∈ x.said ∧ x.job.com.T ≤ #(insert x.party A) := by by_contra e; rw [if_neg e] at c; exact c rfl
  by_cases o : n ∈ s.opened
  · obtain ⟨a1, a2, a3⟩ := h.mirror.opened o M h.members; exact ⟨x, v, M, a, W, h, a1, a2, a3⟩
  obtain rfl : τ' = scrub s.state x (x.job, M.1) (fun _ => .vote) τ := by
    have l := h.left; simp only [Move.proc] at l
    have := sv; simp only [sieved, Move.proc, if_neg o, sieve, l, h.members] at this
    exact (Move.disclose.inj this).2.symm
  exact ⟨x, v, M, a, W, h, h.mirror.voted c'.1, c'.1, c'.2.trans (count_ge (valid_ideal T h (y' := fun _ => .vote) (fun _ => rfl) c'.1 run))⟩
end Gyre.Records
