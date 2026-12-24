import NunatakCores.Proof.Swap.Host
/-! # The late signer with fresh values written over the hash is the programmed host with true outcomes -/
noncomputable section
namespace NunatakCores.Swap
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} (g : Bytes → Out) {Q : ℕ} (key : Key)

theorem unif_one {β : Type} (f : Out → PMF β) : ((unif (Fin 1 → Out)).bind fun y => f (y 0)) = (unif Out).bind f := by
  rw [← unif_map_equiv (Equiv.funUnique (Fin 1) Out), PMF.bind_map]; rfl
theorem written_quiet {β γ σ : Type} (l : PMF γ) (f : γ → β) (n : β → σ) (u : List Bytes × Table) :
    fixed (V := fun _ => Out) g ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (writesAll (S := Draw p) (lateCaps Q) key.pub.pk)
      ((fun r : (β × Writes) × Unit => (some r.1.1, n r.1.1)) <$> ((fun v => ((f v, []), ())) <$> sample l :
        Prog Seed (fun _ => Out) _).via fun ct => call (R := Ask.Ans) (KeyOnly.Ask.ball ct)) u) =
      (l.map f).map fun r => (some r, n r, u) := by
  rw [PMF.map_comp]; rfl

/-- An attempt with one candidate, while there is room. -/
theorem written_attempt (msg : Bytes) (l : PMF (Draw p)) (w : Draw p → High) (u : List Bytes × Table) (room : u.1.length < Q) :
    fixed (V := fun _ => Out) g (writesAll (lateCaps Q) key.pub.pk (.attempt msg ((fun x => ([w x], x)) <$> l)) u) =
      l.bind fun x => (unif Out).map fun o =>
        (some ([(w x, o)], x), msg :: u.1, update u.2 (muT g u.2 key.pub.pk msg ++ w1Encode (w x)) (some o)) := by
  rw [writesAll, if_pos (show u.1.length < (lateCaps Q).Q from room)]
  simp only [fixed_seq, fixed_digest, PMF.pure_bind, fixed_draw, fixed_ret]
  refine (PMF.bind_map l _ _).trans (congrArg _ (funext fun x => ?_))
  exact unif_one fun o => PMF.pure
    (some ([(w x, o)], x), msg :: u.1, update u.2 (muT g u.2 key.pub.pk msg ++ w1Encode (w x)) (some o))

theorem written_eq (x : Bytes ⊕ Ask p) {s : St p} (f : Fine Q s) :
    fixed (V := fun _ => Out) g (writingAll (late p Q) (lateCaps Q) key x s) = progHost g Q key.pub (trueSettle key) x s := by
  rcases x with x | x
  · rfl
  by_cases h : s.1.1.Allows Q x
  · rcases Settles.cases x with n | ⟨a, msg, ρ, rfl⟩
    · rw [host_plain g _ _ h n]
      simp only [writingAll, lateStep, if_pos h]
      cases x with
      | settle => exact (n trivial).elim
      | key | block | release => refine Eq.trans ?_ (PMF.pure_map _ _).symm; rfl
      | nonce | showNonce | showBlock => rfl
      | enter a π R => exact written_quiet g key _ p.cells (fun r => (s.1.1.note (.enter a π R) r, s.1.2)) _
      | spoil a => exact written_quiet g key _ (fun x : Draw p => (x.items, x.dither)) (fun r => (s.1.1.note (.spoil a) r, s.1.2)) _
      | low a b c => exact written_quiet g key _ (onSlot b) (fun r => (s.1.1.note (.low a b c) r, s.1.2)) _
      | resp a c => rfl
    · rw [host_settle g _ _ h]
      simp only [writingAll, lateStep, if_pos h, serve_seq, serve_call, fixed_fmap, fixed_seq]
      rw [written_attempt g key msg _ _ _ (f.log ▸ f.logged.room f.wf h)]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, trueSettle, PMF.monad_map_eq_map, PMF.map_comp]
      refine Eq.trans ?_ (PMF.bind_comm _ _ _)
      refine congrArg _ (funext fun x => congrArg _ (funext fun o => ?_))
      have e : rd g (update s.2.2 (muT g s.2.2 key.pub.pk msg ++ w1Encode (x.top (s.1.1.tries a).setting ρ)) (some o))
          (List.ofFn (seedOf o)) = g (List.ofFn (seedOf o)) := by
        have n : (List.ofFn (seedOf o)).length ≠ 832 := by rw [List.length_ofFn]; norm_num
        rw [rd, update_of_ne (fun z => n (by rw [z]; exact length_point ..)), f.table _ n]; rfl
      simp only [comp_apply, serve_seq, serve_call, writesAll, fixed_seq, fixed_fmap, fixed_read, PMF.pure_map, PMF.pure_bind]
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      erw [e]
      exact PMF.pure_map _ _
  · rw [host_no g _ _ h]
    simp only [writingAll, lateStep, if_neg h]; rfl
end NunatakCores.Swap
