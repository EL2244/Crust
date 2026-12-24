import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCalmUp
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvKeeps
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneCorr
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneFound
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunCase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S : Kept T} {t : Right T} {p : Description G} {m : ℕ}
theorem Star.step_on {u : Up T} {R : Run G} {i : Party G} {a : Repair.Run G} (hR : u.run = some R) (mi : R.ms i = m)
    (one : ¬ a matches .one ..) (e : Reply G) :
    Keygen.step C' ld p i m u a e = (((fun x => (x.1, x.2.1, some x.2.2)) <$> onRun C' ld p i m R a e) <|> (quit : W T _)) := by
  have o : (u.run.filter fun R => R.ms i = m) = some R := by rw [hR]; exact Option.filter_eq_some_iff.2 ⟨rfl, by simp [mi]⟩
  unfold Keygen.step
  simp only [o, Option.isSome_some, true_or, if_true]
  cases a <;> cases e <;> first | rfl | simp at one
theorem won_else {α β : Type} {q : W T α} {k : α → β} {b : Box' T} (h : (run g C' ld q.run b).2.won) :
    (run g C' ld ((k <$> q) <|> (quit : W T β)).run b).2.won := by
  have e := run_wmap g C' ld (p := q) k b
  refine (congrArg (fun y : Option β × Box' T => y.2.won = true) (run_bind g C' ld (k <$> q).run _ b)).mpr ?_
  rw [e]
  cases (run g C' ld q.run b).1
  · exact On.won_stays _ _ h _ (by rw [fixed_eval g (noDraw_upper C' ld calm_quit _)]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  · exact h
theorem won_more {α : Type} {i m a e} {o : Option α} {k : α → Message G} {b : Box' T} (h : b.won) :
    (run g C' ld (o.elim (Keygen.spill i m a e).run fun z => pure (some (k z))) b).2.won := by
  cases o
  · exact On.won_stays _ _ h _ (by rw [fixed_eval g (noDraw_upper C' ld (calm_upSpill ..) _)]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  · exact h
theorem starred (two : On.Case fun a => a matches .two ..) (three : On.Case fun a => a matches .three ..)
    (four : On.Case fun a => a matches .four ..) : Steps Starred := by
  rintro G T C' ld w g r _ S t f hr ⟨m, e, a, rfl, ⟨R, hR, j, hj, mj⟩, al, one⟩ hI hC F F' hF
  have no : ¬ (Call.step (T := T) m e).isOra := by simp [Call.isOra]
  suffices k : ∃ y, fixed g (left (.step m e) S) = .pure y ∧ (Inv g y.2 → Ext S y.2 → Tie g C' ld r y (Hop.eval g (right C' ld r (.step m e) t))) by
    obtain ⟨y, a, b⟩ := k
    have c := (keeps G T C' ld w g f).2.1 _ S hI y (by rw [a]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
    rw [a, fixed_eval g (noDraw_right C' ld r _ t (by simp)), avg_pure, avg_pure]
    exact hF _ _ c.1 (b c.1 c.2)
  cases n : spotted g S.1 (.step m e) with
  | some y => exact ⟨_, left_spot g no hC.fresh n, fun _ _ => .inl fun F x _ z => by simpa [z.2.1] using x.forged rfl⟩
  | none =>
  obtain ⟨⟨i, o⟩, hm, h2⟩ := Option.bind_eq_some_iff.1 al
  cases (h2 : o = some _)
  obtain ⟨q, hq, qi⟩ := hI.record hm
  obtain ⟨hi', p, hp, -⟩ := hI.past m q hq
  obtain ⟨pid, V₁, -, st⟩ := hC.run R hR
  have ij : i = j := by
    have := st.seat j hj; rw [mj, hq] at this
    exact qi.symm.trans (congrArg Prod.fst (Option.some.inj this))
  subst ij
  have hi : Honest i := hj
  obtain ⟨n₁, n₂, n₃⟩ := hands_step g hp hm e
  refine ⟨_, (left_hands g no hC.fresh n).trans (fixed_hands g n₁ _), fun i' x => ?_⟩
  generalize hS : (((Hop.eval g (hands (.step m e) S.1)).2, logOf g (asked g (hands (.step m e) S.1)) ++ looked g S (.step m e)) : Kept T) = S' at i' x ⊢
  by_cases d : Dead g r S'
  · exact .inl d
  have lt := run_lt hI hC (show R ∈ t.1.run by rw [hR]; rfl)
  obtain ⟨F₀, ex₀, iF₀, fF₀⟩ := Pl.live d
  obtain ⟨-, ms, gid, c₀⟩ := fine_cert fF₀ lt
  obtain ⟨D, hD, w₀⟩ := whole_of f iF₀ fF₀.1 c₀
  subst hD
  have msj : ∀ j, Honest j → ms j = R.ms j := st.later F₀ ms D.gid (ext_trans x ex₀) iF₀ fF₀ lt c₀
  have st' : (jobOf g (S.1.1.vk i) i ((Hop.eval (reads g i) (plan p i a e).run).map (·.1))).1 = Hop.eval (reads g i) (a.step (T := T) p 0 i e).run := by
    rw [step_plan, eval_optionBind]
    cases Hop.eval (reads g i) (plan p i a e).run
    · rfl
    · exact job_text hi ((hI.vk _).trans (if_pos hi)) _
  have val : (Hop.eval g (hands (.step m e) S.1)).1 =
      (Hop.eval (reads g i) (a.step (T := T) p 0 i e).run).elim (Hop.eval (reads g i) (a.spill (T := T) i e).run) fun x => some x.1 := by
    rw [n₂, stepped]; simp only [st']
  cases ho : Hop.eval (reads g i) (a.step (T := T) p 0 i e).run with
  | none =>
    refine (d fun F ex iF fF => ?_).elim
    have ms' := msj i hi
    obtain ⟨-, ms₂, gid₂, c₂⟩ := fine_cert fF lt
    have : ms₂ i = R.ms i := st.later F ms₂ gid₂ (ext_trans x ex) iF fF lt c₂ i hi
    obtain ⟨D₂, -, w₂⟩ := whole_of f iF fF.1 c₂
    have past' : S'.1.2.past[m]? = some q := by
      rw [← hS, n₂, stepped]; simp only [st', ho]; exact hq
    have dead' : alive S'.1 m = none := by
      rw [← hS, n₂, stepped]; simp only [st', ho, alive]
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hm).1]; rfl
    have := (One.whole_at ex w₂ hi (by rw [this, mj]; exact past')).1 (by rw [this, mj]; exact dead')
    have short := (hI.chain hp hq).short
    rcases (hI.chain hp hq).alive (show S.1.1.runs[m]?.bind (·.2) = some a by rw [hm]; rfl) with
      ⟨s, rfl⟩ | ⟨s, -⟩ | ⟨s, -⟩ | ⟨s, -⟩ <;> first | (simp at one; done) | omega
  | some z =>
  obtain ⟨msg, next⟩ := z
  have x' : S' = On.after S m i (a, e, msg, (((Hop.eval (reads g i) (plan p i a e).run).map (·.2)).getD 0)) next
      (jobOf g (S.1.1.vk i) i ((Hop.eval (reads g i) (plan p i a e).run).map (·.1))).2
      (logOf g (asked g (hands (.step m e) S.1)) ++ looked g S (.step m e)) := by
    rw [← hS, n₂, stepped]; simp only [st', ho]; rfl
  have ins := hC.insts m i _ hm
  have hR' : t.1.run = some R := hR
  have keep : (fun j : Party G => ¬ (OnRun t.1 m ∧ Honest j)) = fun j => ¬ Honest j :=
    funext fun j => propext ⟨fun h k => h ⟨⟨R, hR, i, hi, mj⟩, k⟩, fun h k => h k.2⟩
  have rest : (fun j => (t.1.run.map (·.rest j i)).getD []) = fun j => R.rest j i := by rw [hR']; rfl
  rw [Option.map_some, keep, rest] at ins
  have hp' : t.1.params = some p := hC.params.trans hp
  have one' : ¬ blank (fun j => ¬ Honest j) (fun j => R.rest j i) a matches .one .. := by cases a <;> simp_all [blank]
  subst mj x'
  rw [val, ho]
  have key (k : ∀ {G}, Repair.Run G → Prop) (c : On.Case k) (ka : k a) := c G T C' ld w g r S t.1 t.2 p R i a e msg next _ _ _ F₀ ms D f
    (lt_of_le_of_ne hr lt) hI hC hR' hi hp hm ka ((congrArg _ (eval_plainly g _)).trans n) ho i' x ex₀ iF₀ fF₀ c₀ w₀ msj
  have kind : (a matches .two ..) ∨ (a matches .three ..) ∨ a matches .four .. := by cases a <;> simp at one ⊢
  obtain won | ⟨next', R', b', hw, hc⟩ := kind.elim (key _ two) fun h => h.elim (key _ three) (key _ four)
  · refine .inr (.inl ?_)
    have o := won _ (by rw [fixed_eval g (noDraw_upper C' ld (calm_onRun ..) _)]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
    rw [One.right_step hp' ins rfl, Star.step_on hR' rfl one']
    exact won_more (won_else o)
  · have e₁ := run_wmap g C' ld (p := onRun C' ld p i (R.ms i) R (blank (fun j => ¬ Honest j) (fun j => R.rest j i) a) e)
      (fun x => (x.1, x.2.1, some x.2.2)) t.2
    rw [One.wr_run hw] at e₁
    have := One.run_else (q := quit) e₁
    rw [One.right_step hp' ins ((congrArg (fun p : W T _ => run g C' ld p.run t.2) (Star.step_on hR' rfl one' e)).trans this)]
    exact .inr (.inr ⟨rfl, hc⟩)
end Rime.Estimates.Repair.Still.Keygen.Shell
