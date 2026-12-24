import Rime.BoundSessions.Proof.KeyGeneration.ShellOffCorr
import Rime.BoundSessions.Proof.KeyGeneration.ShellOffDoom
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.Off
export Rime.Keygen.Shell.Off (Grew)
end Rime.BoundSessions.Keygen.Shell.Off
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.Off
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {p : Description G} {m : ℕ} {q : Past G}
def going (p : Description G) (i : Party G) (m : ℕ) : BoundSessions.Run G → Reply G → W T (Message G × Option (BoundSessions.Run G))
  | .three _ _ _ V₂ e₁ rho sid k x, .three e y => replyThree p i m V₂ e₁ rho sid k x e y
  | a, e => text i m (a.step p 0 i e)
theorem certified_one (h : Inv g F) (hp : F.1.1.description = some p) {gid V P b gid' V' P' b'} (s : Sealed F.1 m gid V P b)
    (s' : Sealed F.1 m gid' V' P' b') : gid = gid' ∧ b = b' := by
  obtain ⟨q, a, -, _, _, _, _, _, _, _, _, _, u⟩ := h.sealed hp s
  obtain ⟨q', a', -, _, _, _, _, _, _, _, _, _, u'⟩ := h.sealed hp s'
  obtain rfl : q = q' := Option.some.inj (a.symm.trans a')
  have := u.nth.symm.trans u'.nth
  simp only [Option.some.injEq, Prod.mk.injEq, Message.certification.injEq] at this
  exact ⟨this.2.2.2, this.2.2.1.2.2.1⟩
def Went (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (r : ℕ) (S' : Kept T) (t : Right T) (p : Description G) (m : ℕ)
    (i : Party G) (a : BoundSessions.Run G) (e : Reply G) : Prop := ∃ b' M B, run g C' ld (going p i m (zero a) e).run t.2 =
      ((Hop.eval (reads g i) (a.step (T := T) p 0 i e).run).map fun z => (z.1, z.2.map zero), b') ∧ Grew m M B t.2 b' ∧
    (∀ c, M c → Later g r S' fun _ _ gid => c.2 ≠ gid) ∧
    ∀ c, B c → Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2
theorem ready (hI : Inv g S) (hC : Corr g C' ld r S t) (a : S.1.2.past[m]? = some q) (off : ¬ OnRun t.1 m) : Ready g m q.sigma q.rs t.2 := by
  have k := made_of hI hC a
  simp only [sigmaOf, rsOf, a, Option.map_some, Option.getD_some] at k
  refine ⟨hC.lost, hC.won, k, fun ms s j hj e => ?_⟩
  cases hr : t.1.run with
  | none => simp [(hC.plain hr).1.star] at s
  | some R =>
    obtain ⟨_, _, _, y⟩ := hC.run R hr
    obtain rfl : R.ms = ms := Option.some.inj (y.star.symm.trans s)
    exact off ⟨R, hr, j, hj, e⟩
theorem went_four (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p)
    (a : S.1.2.past[m]? = some q) (off : ¬ OnRun t.1 m) {e₁ s₂ e₂ E e₃ z} (u : At₃ g S p q e₁ s₂ e₂ E e₃ z) (e₄) (e : Ext S S')
    (n : Noted g S' q.i (plan p q.i (inst₄ g p q e₁ e₂ e₃ z) (.four e₄))) (d : ¬ Dead g r S') :
    Went g C' ld r S' t p m q.i (inst₄ g p q e₁ e₂ e₃ z) (.four e₄) := by
  unfold inst₄ at n ⊢
  generalize (fun j : Party G => (pairs g p q e₁ e₂ z j).1) = k at n ⊢
  generalize (fun j : Party G => ((gots g p q e₁ e₂ z)[j.val]?.map (·.1)).getD []) = got at n ⊢
  generalize fourth g p q e₁ e₂ e₃ z = x at n ⊢
  let Y := reach (T := T) p q.i q.rs (v₂ g p e₁ e₂) (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) (tossOf g p e₁ e₂).1 (tossOf g p e₁ e₂).2 e₃ k got x e₄
  have gid {y} (hy : Hop.eval (reads g q.i) Y.run = some y) : Later g r S' fun _ _ gid => y.2.2.1 ≠ gid := fun F ms gid e' i b c v => by
    have ran : Ran (reads g q.i) (asked (reads g q.i) (plan (T := T) p q.i (.four q.sigma q.rs (v₂ g p e₁ e₂)
        (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) (tossOf g p e₁ e₂).1 (tossOf g p e₁ e₂).2 e₃ k got x) (.four e₄)).run) Y :=
      ⟨by rw [hy]; rfl, by simp only [plan, asked_optionBind]; exact List.subset_append_right ..⟩
    obtain ⟨r1, -, -, r4, -⟩ := ran_reach ran
    rw [eval_reach] at hy
    split at hy <;> cases hy
    exact off_gid f hI hC hp a off u (ext_trans e e') i b c v ((n.viewed r1.2).mono e'.log) ((n.has r4 rfl).mono e'.log)
  have mac {y} (hy : Hop.eval (reads g q.i) Y.run = some y) : Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms q.i) gid V P b →
      g (.inr (.seed q.i (.mac y.2.2.1 (number q.i) y.2.2.2))) ≠ b.2 := fun F ms gid' e' i b c v V P bx s o => by
    obtain ⟨q', -, -, _, _, _, _, _, _, _, _, _, u'⟩ := i.sealed (e'.params p (e.params p hp)) s
    have l : Logged g S' (.inr (.seed q.i (.mac y.2.2.1 (number q.i) y.2.2.2))) := n.mac (k := 0) (by
      simp only [plan, asked_optionBind]; unfold Y at hy; rw [hy]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    exact gid hy F ms gid' e' i b c v (mac_same b.1 (e'.log l) u'.mac.1 (o.trans u'.mac.2)).2.1
  have shut {c} (hc : c ∈ t.2.closed) (o : c.1 = q.i) : ∃ F ms V P bx, Ext S' F ∧ Inv g F ∧ Fine r F ∧ r ≠ G.W.qG ∧ Cert r F.1 ms c.2.1 ∧
      Sealed F.1 (ms q.i) c.2.1 V P bx ∧ bx.2 = c.2.2 := by
    obtain ⟨F, e', i, b⟩ := Pl.live d
    cases hr : t.1.run with
    | none => simp [(hC.plain hr).1.closed] at hc
    | some R =>
      obtain ⟨_, _, _, y⟩ := hC.run R hr
      have lt := run_lt hI hC hr
      obtain ⟨-, ms, gid, v⟩ := fine_cert b lt
      obtain ⟨V, P, bx, s, s', hj⟩ := y.closed c hc
      have s := sealed_mono (sealed_of y s).2 (ext_trans e e')
      rw [← y.later F ms gid (ext_trans e e') i b lt v _ hj, o] at s
      obtain ⟨-, V', P', b', s''⟩ := v.2 _ (o ▸ hj)
      exact ⟨F, ms, V, P, bx, e', i, b, lt, (certified_one i (e'.params p (e.params p hp)) s s'').1 ▸ v, s, s'⟩
  obtain ⟨b', run, grew⟩ := text_grew (C' := C') (ld := ld) (i := q.i) (M := fun c => ∃ y, Hop.eval (reads g q.i) Y.run = some y ∧ c = (q.i, y.2.2.1))
    (B := fun c => ∃ y, Hop.eval (reads g q.i) Y.run = some y ∧ c = (q.i, g (.inr (.seed q.i (.mac y.2.2.1 (number q.i) y.2.2.2)))))
    (calm_inst p 0 q.i (.four 0 0 _ _ _ _ e₃ k got x) (.four e₄)).noDraw (ready hI hC a off) fun y hy => by
      rcases asked_four q.i _ p _ _ _ _ _ _ _ _ _ _ _ y hy with o | ⟨v, hv, ⟨j, rfl⟩ | rfl⟩
      · exact .inl o
      · rw [shift_reach] at hv
        refine .inr (.inl ⟨_, _, _, _, rfl, ⟨v, hv, rfl⟩, fun c hc o => ?_⟩)
        obtain ⟨F, ms, V, P, bx, e', i, b, lt, ce, -⟩ := shut hc (congrArg Prod.fst o)
        exact gid hv F ms _ e' i b lt ce (congrArg Prod.snd o).symm
      · rw [shift_reach] at hv
        refine .inr (.inr ⟨_, _, rfl, ⟨v, hv, rfl⟩, fun c hc o => ?_⟩)
        obtain ⟨F, ms, V, P, bx, e', i, b, lt, ce, s, s'⟩ := shut hc (congrArg Prod.fst o)
        exact mac hv F ms _ e' i b lt ce V P bx s ((congrArg Prod.snd o).symm.trans s'.symm)
  exact ⟨b', _, _, run.trans (congrArg (·, b') (shift_four ..)), grew, by rintro _ ⟨y, hy, rfl⟩; exact gid hy,
    by rintro _ ⟨y, hy, rfl⟩; exact mac hy⟩
theorem went_idle {i a e} (h : going (T := T) p i m (zero a) e = text i m failure) (h' : a.step (T := T) p 0 i e = failure) :
    Went g C' ld r S' t p m i a e :=
  ⟨t.2, fun _ => False, fun _ => False, by rw [h, h']; rfl, .refl, fun _ => False.elim, fun _ => False.elim⟩
theorem went (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p)
    (a : S.1.2.past[m]? = some q) (off : ¬ OnRun t.1 m) {x} (al : alive S.1 m = some x) (one : ¬ x matches .one ..) (y : Reply G) (e : Ext S S')
    (n : Noted g S' q.i (plan p q.i x y)) (d : ¬ Dead g r S') : Went g C' ld r S' t p m q.i x y ∧ q.steps ≠ [] ∧ q.steps.length < 4 ∧
      ∀ z, Hop.eval (reads g q.i) (x.step (T := T) p 0 q.i y).run = some z → ∀ v ∈ z.2, Beyond t.2 m v := by
  have km := hC.kem m x al
  have rd := ready hI hC a off
  rcases (hI.chain hp a).alive al with ⟨-, rfl⟩ | ⟨l, e₁, s₂, -, rfl⟩ | ⟨l, e₁, s₂, e₂, E, -, rfl⟩ | ⟨l, e₁, s₂, e₂, E, e₃, z, u, rfl⟩
  · simp at one
  all_goals refine (fun h => ⟨h.1, by rintro o; simp [o] at l, by omega, h.2⟩) (?_ : _ ∧ _)
  all_goals cases y
  any_goals exact ⟨went_idle rfl rfl, fun _ h => nomatch h⟩
  · obtain ⟨b', x, y⟩ := text_grew (C' := C') (ld := ld) (i := q.i) (M := fun _ => False) (B := fun _ => False) (mild_two p q.i 0 0 _ _ _ _).noDraw rd
      fun z hz => .inl (calm_asked _ (mild_two ..) z hz)
    refine ⟨⟨b', _, _, x.trans (congrArg (·, b') (shift_two ..)), y, fun _ => False.elim, fun _ => False.elim⟩, fun z h v k => ?_⟩
    rw [inst₂, step_two] at h
    split at h
    · dsimp only at h; split at h
      · obtain ⟨E, -, rfl⟩ := Option.map_eq_some_iff.1 h
        cases k; exact km
      · cases h
    · cases h
  · obtain ⟨b', x, y⟩ := gives_three (C' := C') (ld := ld) (i := q.i) (M := fun _ => False) (B := fun _ => False) p _ _ _ _ _ _ _ _ t.2 rd km
    refine ⟨⟨b', _, _, x, y, fun _ => False.elim, fun _ => False.elim⟩, fun z h v k => ?_⟩
    rw [inst₃, step_three] at h
    split at h <;> cases h
    cases k; trivial
  · refine ⟨went_four f hI hC hp a off u _ e n d, fun z h v k => ?_⟩
    rw [inst₄, step_four] at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨_, -, _, -, _, -, -, _, -, rfl⟩ := h
    cases k
end Rime.BoundSessions.Keygen.Shell.Off
