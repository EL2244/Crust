import Common.Hops.Proof.Table
import Rime.Mldsa87.Proof.EndGuard
import Rime.Mldsa87.Proof.EndKey
import Rime.Mldsa87.Proof.EndSisLate
import Rime.Mldsa87.Proof.EndSisShort
import Rime.Proof.Box.Sis
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
namespace Sis
variable {ρ : Row} {T : ℕ} {Cn α β : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

def based (q : P α) : X ρ T Cn α := q.via fun y => cell (.f y)
theorem lazy_based (q : P α) (H : Tab fun _ : Bytes => Out) (U : Tab (Cell.Ans (ρ := ρ) (T := T) Cn)) (h : ∀ y, U (.f y) = H y) :
    lazy (fun _ => unif Out) q H = lazy Cell.law (based q) U := by
  induction q generalizing H U with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b H U h)
  | ask y k ih =>
    change _ = lazy _ (.ask (Cell.f y) fun v => based (k v)) U
    cases e : H y with
    | some v => rw [lazy_ask_some _ e, lazy_ask_some _ ((h y).trans e)]; exact ih v H U h
    | none =>
      rw [lazy_ask_none _ e, lazy_ask_none _ ((h y).trans e)]
      refine congrArg _ (funext fun v => ih v _ _ fun z => ?_)
      by_cases c : z = y
      · subst c; rw [Moment.upd_self, Moment.upd_self]
      · exact (Moment.upd_ne (by simpa using c)).trans ((h z).trans (Moment.upd_ne c).symm)
theorem lazy_upper (p : X ρ T Cn α) (f : α → P β) (H : Tab fun _ : Bytes => Out) (S U : Tab (Cell.Ans (ρ := ρ) (T := T) Cn))
    (h : ∀ y, U (.f y) = H y) (h' : ∀ z, (∀ y, z ≠ .f y) → U z = S z) :
    lazy (fun _ => unif Out) ((down Cell.law (upper p) S).bind fun r => f r.1) H = lazy Cell.law (p >>= fun a => based (f a)) U := by
  induction p generalizing H S U with
  | ret a => exact lazy_based (f a) H U h
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b H S U h h')
  | ask z k ih =>
    change _ = lazy _ (.ask z fun v => k v >>= fun a => based (f a)) U
    by_cases c : ∀ y, z ≠ .f y
    · have e : upper (.ask z k) = .ask (.inr z) fun v => upper (k v) := by
        cases z with
        | f y => exact absurd rfl (c y)
        | _ => rfl
      rw [e]
      cases d : S z with
      | some v => rw [down_some _ _ d, lazy_ask_some _ ((h' z c).trans d)]; exact ih v H S U h h'
      | none =>
        rw [down_none _ _ d, lazy_ask_none _ ((h' z c).trans d)]
        refine congrArg (PMF.bind _) (funext fun v => ih v H _ _ (fun y => (Moment.upd_ne (c y).symm).trans (h y)) fun w hw => ?_)
        by_cases b : w = z
        · subst b; rw [Moment.upd_self, Moment.upd_self]
        · exact (Moment.upd_ne b).trans ((h' w hw).trans (Moment.upd_ne b).symm)
    · obtain ⟨y, rfl⟩ : ∃ y, z = .f y := by simpa using c
      change lazy _ (.ask y fun v => (down Cell.law (upper (k v)) S).bind fun r => f r.1) H = _
      cases e : H y with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ ((h y).trans e)]; exact ih v H S U h h'
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ ((h y).trans e)]
        refine congrArg _ (funext fun v => ih v _ _ _ (fun z => ?_) fun w hw => (Moment.upd_ne (hw y)).trans (h' w hw))
        by_cases c : z = y
        · subst c; rw [Moment.upd_self, Moment.upd_self]
        · exact (Moment.upd_ne (by simpa using c)).trans ((h z).trans (Moment.upd_ne c).symm)
theorem lazy_aside (p : X ρ T Cn α) (f : α → P β) : lazy (fun _ => unif Out) (aside Cell.law (upper p) >>= f) (fun _ => none) =
    lazy Cell.law (p >>= fun a => based (f a)) fun _ => none := by
  rw [← lazy_upper p f (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => rfl) fun _ _ => rfl, aside, serve_keeps]
  exact congrArg (lazy _ · _) (Law.map_bind ..)

abbrev Answer := Bytes × Vec 8 (ZMod 16) × Vec 7 Fq
def Solved (A : Mat) (t : Vec 8 Fq) (r : Answer) (c : Challenge) : Prop := r.1.length = 64 ∧ size (centred r.2.2) ≤ 769537 ∧
  size (centred ((fun k => (523776 * (r.2.1 k).val : Fq)) - (A.app r.2.2 - scale c t))) ≤ 769537
def check (A : Mat) (t : Vec 8 Fq) (r : Answer) : P Prop := do
  pure (Solved A t r (sampleInBall (← call (take 64 (← call (r.1 ++ w1Encode r.2.1))))))
theorem sis_eq (D : Mat × Vec 8 Fq → P Answer) : selfTarget D = (lazy (fun _ => unif Out) (sample (unif (Mat × Vec 8 Fq)) >>=
    fun i => (fun b : Prop => decide b) <$> (D i >>= check i.1 i.2)) (fun _ => none) true).toReal := by
  rw [selfTarget, Pr, older.1, ← _root_.map_bind, lazy_map, Core.map_decide]
  rfl
def final (o : Dig × Bytes) (s : State ρ T) : X ρ T Cn Answer := s.dealt.elim (pure ([], 0, 0)) fun t =>
  (Strong.sigDecode o.2).elim (pure ([], 0, 0)) fun y =>
    (fun r => (o.1.bytes, w1At ⟨s.rho, s.A, high t.2⟩ y (sampleInBall r), y.z)) <$> cell (.f y.ct)
theorem last_eq (o : Dig × Bytes) (s : State ρ T) : (toSis T O).last o s = upper (final o s) := by
  unfold toSis final
  dsimp only
  cases s.dealt <;> cases Strong.sigDecode o.2 <;> rfl
theorem toSis_run (B : Caller ρ T) (i : Mat × Vec 8 Fq) : (toSis T O).run B i = aside Cell.law (upper (sample (unif Key) >>=
    fun rho => (B (rho, i.1)).serve (answer O .planted) (blank rho i.1 (i.2 - ·) false) >>= fun r => final r.1 r.2)) := by
  refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun rho => ?_))
  change (B (rho, i.1)).serve (toSis T O).host (blank rho i.1 (i.2 - ·) false) >>= (fun r => (toSis T O).last r.1 r.2) =
    upper ((B (rho, i.1)).serve (answer O .planted) (blank rho i.1 (i.2 - ·) false) >>= fun r => final r.1 r.2)
  unfold upper
  rw [Hop.via_bind, Hop.via_serve]
  exact congrArg₂ _ rfl (funext fun r => last_eq O r.1 r.2)
def tested (A : Mat) (t : Vec 8 Fq) (o : Dig × Bytes) (s : State ρ T) : X ρ T Cn Bool :=
  final o s >>= fun r => based ((fun b : Prop => decide b) <$> check A t r)
variable (G : (z : Cell ρ T) → z.Ans Cn)
theorem last_le {A : Mat} (t : Vec 8 Fq) (o : Dig × Bytes) (s : State ρ T) (a u) (hA : s.A = A) (hd : s.dealt = some (u, t)) :
    fixed G (ending O .planted .unset o s) true ≤ fixed G (tested A t o (fix s a s)) true := by
  rw [fixed_ending]
  unfold verdict acceptedOf tested final
  simp only [hd, Option.elim]
  cases Strong.sigDecode o.2 with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) zero_le
  | some y =>
    refine Core.pure_le ?_
    simp only [Option.bind_some]
    split_ifs with ok
    swap; · nofun
    intro won
    have free := (of_decide_eq_true won).2
    have short : (tabsOf O .planted G).read s.slots y.ct = G (.f y.ct) := by
      have l : y.ct.length ≠ 1088 := by rw [ok.2, length_take64]; decide
      unfold Tabs.read Tabs.place
      rw [if_neg l]; exact ite_self _
    have long (x) (h : (tabsOf O .planted G).place s.slots x = none) : (tabsOf O .planted G).read s.slots x = G (.f x) := by
      unfold Tabs.read
      rw [h]; exact ite_self _
    rw [long _ free, short] at ok
    refine decide_eq_true ⟨Core.length_bytes _, ok.1.le.trans (by norm_num), ?_⟩
    subst hA
    exact (congrArg (fun z => size (centred ((fun k => (523776 * (w1At ⟨s.rho, s.A, high t⟩ y (sampleInBall (G (.f y.ct))) k).val : Fq)) -
      (s.A.app y.z - scale (sampleInBall (G (.f z))) t))) ≤ 769537) ok.2).mp (Short.near s.rho s.A t y (G (.f y.ct)))
theorem fixed_le (A : Mat) (rho : Key) (p : Prog (Call ρ T) Call.Reply (Dig × Bytes)) :
    (avg (unif (Vec 8 Fq)) fun t => fixed G (Ends.runs O .planted .unset p (blank rho A (fun _ => t) false)) true) ≤
      avg (unif (Vec 8 Fq)) fun t => fixed G (p.serve (answer O .planted) (blank rho A (t - ·) false) >>=
        fun r => tested A t r.1 r.2) true := by
  simp only [Ends.runs, fixed_run, fixed_answer]
  exact late_le (fin' := fun t o s => fixed G (tested A t o s) true)
    (fun o s h => by rw [fixed_ending, verdict, h]; exact PMF.pure_apply_of_ne _ _ (by simp))
    (fun t o s a u => last_le O G t o s a u) p (blank rho A id false) rfl rfl
theorem star_false (A : Mat) : Ends.star ρ false A = unif _ := if_neg Bool.false_ne_true
theorem solves' (B : Caller ρ T) : (world T O false false .planted .unset).chance B ≤ selfTarget ((toSis T O).run B) := by
  rw [Ends.world_law, sis_eq]
  simp only [star_false]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let p : X ρ T Cn Bool := sample (unif Mat) >>= fun A => sample (unif (Vec 8 Fq)) >>= fun t => sample (unif Key) >>= fun rho =>
    Ends.runs O .planted .unset (B (rho, A)) (blank rho A (fun _ => t) false)
  let p' : X ρ T Cn Bool := sample (unif (Mat × Vec 8 Fq)) >>= fun i => sample (unif Key) >>= fun rho =>
    (B (rho, i.1)).serve (answer O .planted) (blank rho i.1 (i.2 - ·) false) >>= fun r => tested i.1 i.2 r.1 r.2
  refine le_trans (b := lazy Cell.law p (fun _ => none) true) (le_of_eq rfl) (le_trans (b := lazy Cell.law p' (fun _ => none) true) ?_ ?_)
  · refine (lazy_le _ p p' (pure false) 1 0 fun g => ?_).trans
      (by rw [one_mul, add_zero, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero])
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    refine (bind_true _ _).trans_le (le_of_le_of_eq ?_ (congrArg (· true) (Reprogram.unif_prod (fun i : Mat × Vec 8 Fq => fixed g
      (sample (unif Key) >>= fun rho => (B (rho, i.1)).serve (answer O .planted) (blank rho i.1 (i.2 - ·) false) >>=
        fun r => tested i.1 i.2 r.1 r.2))).symm))
    refine le_of_le_of_eq (Core.Mix.avg_mono _ fun A => ?_) (bind_true _ _).symm
    refine (congrArg (· true) (PMF.bind_comm (unif (Vec 8 Fq)) (unif Key) fun t rho =>
      fixed g (Ends.runs O .planted .unset (B (rho, A)) (blank rho A (fun _ => t) false)))).trans_le (le_of_le_of_eq ?_
      (congrArg (· true) (PMF.bind_comm (unif (Vec 8 Fq)) (unif Key) fun t rho => fixed g ((B (rho, A)).serve (answer O .planted)
        (blank rho A (t - ·) false) >>= fun r => tested A t r.1 r.2))).symm)
    simp only [bind_true]
    exact Core.Mix.avg_mono _ fun rho => fixed_le O g A rho _
  · refine le_of_eq (congrArg (fun q : PMF Bool => q true) (congrArg (PMF.bind _) (funext fun i => ?_)))
    change lazy _ (sample (unif Key) >>= _) _ = lazy _ (_ <$> ((toSis T O).run B i >>= check i.1 i.2)) _
    rw [_root_.map_bind, toSis_run, lazy_aside]
    simp only [LawfulMonad.bind_assoc, tested]
end Sis
theorem solves (_G : Given) : Solves := fun _ _ _ _ _ O B _ _ _ _ => Sis.solves' O B
end Rime.Mldsa87.Ideal
