import Rime.Proof.Wanted.Tie
import Rime.Reasons.Proof.Flags.Base
import Rime.Reasons.Statement.WantedClaims
open Common.Hop Rime.Model Rime.Model.Wanted
noncomputable section
namespace Rime.Reasons.Wanted
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Reasons.Aside
open Rime.Model.Flags (avg_same masked)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type}

def asked (Φ : Face (signer ρ W)) : (y : Φ.O ⊕ Move ρ W) → Prog (Φ.O ⊕ Model.Move ρ W) (Reasons.Replies Φ (Option Why)) (Replies Φ y)
  | .inl o => .ask (.inl o) .ret
  | .inr y => .ask (.inr y.plain) fun r => .ret (y.back r.1, r.2)
theorem run_drop {Φ : Face (signer ρ W)} (A : Player Φ α) (i) : dropped A i = (A i).via (asked Φ) :=
  (run_rename ..).trans (congrArg (A i).via (funext fun y => by cases y <;> rfl))
theorem passes : Passes := by
  intro ρ W Φ α A
  have r := (Model.relayed ρ W).2 _ _ _ _ _ (Upper ρ W (Option Why) Φ.Rep) Wanted.down up Sum.isLeft Sum.isLeft (by rintro (_ | _) <;> rfl) A
  refine ⟨fun v => (r v 0).1, fun N => (r (Gains.counted 0) N).2, fun q h i => ?_⟩
  rw [← one_mul q]
  refine Small.calls_run (drop ρ W Φ.Rep α) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
  rintro (o | y) s <;> exact ⟨le_rfl, fun _ => trivial⟩
open Rime.Model.Hosted in
theorem lifts : Lifts := by
  intro ρ W Φ
  let h (y : Φ.O ⊕ Move ρ W) (s : Unit) := Functor.map (f := Prog _ (Reasons.Replies Φ (Option Why))) (·, s) (asked Φ y)
  have one : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Reasons.Replies Φ (Option Why) z → Replies Φ x, Sum.isLeft z ∧
      h x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (h x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  have last : ∀ (a : Output ρ W) (_ : Unit), Law.Calls Sum.isLeft
      (.ret a : Prog (Φ.O ⊕ Model.Move ρ W) (Reasons.Replies Φ (Option Why)) _) 0 := fun _ _ => trivial
  have run (A : Player Φ (Output ρ W)) (i) : dropped A i = (A i).serve h () >>= fun r => .ret r.1 := by
    rw [run_drop, serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
    exact (bind_pure _).symm
  have free : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → Law.Calls (!Sum.isLeft ·) (h x s) 0 := by
    rintro (z | y) s c
    exacts [⟨le_rfl, fun _ => trivial⟩, by cases c]
  have once : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls (!Sum.isLeft ·) (h x s) 1 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨Unit, (), h, fun a _ => .ret a, run, pointwise_one _ one, fun F q d n c =>
    ⟨funext fun i => (tree_shadow ..).trans (run F.shadow i).symm,
    ⟨c.1, fun i => tree_caps _ _ one msg last (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun N hN i => Law.calls_mono (Adaptive.Lifting.under_skel h id (c := (!Sum.isLeft ·)) (a := 0) (w := 1) free once
      (fun f s k => (plain_kept (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 k).1) _ _ _ _ _ N (c.2 _) (hN _)) (by omega),
    fun enc enc' code u => ⟨u.1, fun i => tree_caps _ _ one msg last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
  obtain ⟨z | y, k, rfl⟩ := k
  · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases k
theorem dropped_tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : dropped (tallied A) = Reasons.tallied (dropped A) := by
  funext i
  rw [Reasons.tallied, run_drop, run_drop, tallied]
  generalize 0 = n
  induction A i generalizing n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => cases y <;> exact congrArg _ (funext fun r => ih _ _)
theorem dropped_map {Φ : Face (signer ρ W)} {β : Type} (f : α → β) (A : Player Φ α) :
    dropped (fun vk => f <$> A vk) = fun vk => f <$> dropped A vk :=
  funext fun i => by rw [run_drop, run_drop, Hop.via_map]
theorem hosts : Host := by
  refine fun ρ W => ⟨fun x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole x k least weak o => ?_,
    fun x k least weak o => ?_, fun x k least weak o => ⟨o, id, fun _ => rfl⟩⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
theorem raises : Raises := by
  intro ρ W Φ x α last B
  have e (p : Prog (Φ.O ⊕ Model.Move ρ W) (Reasons.Replies Φ (Option Why)) α) : ∀ s,
      (raised (fun _ => p) (fun _ => none)).serve (host x Φ) s = p.serve (Reasons.host (reasons W) x Φ) s := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q f ih => exact fun s => congrArg _ (funext fun b => ih b s)
    | ask y f ih =>
      intro s
      rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | ⟨hd, sd⟩⟩
      rotate_right
      · have a : answer x (.request m (.sign hd sd fun _ => true)) s = Reasons.answer (reasons W) x (.request m (.sign hd sd)) s :=
          congrArg (· >>= _) (congrFun (full ρ W x m hd sd) s)
        refine (congrArg (fun t => Prog.bind (Prog.via Φ.text t) _) a).trans ?_
        exact congrArg _ (funext fun r => ih _ _)
      all_goals exact congrArg _ (funext fun r => ih _ _)
  simp only [chance_on, play]
  exact congrArg (fun p => (lazy Φ.ν p (fun _ => none) true).toReal) (congrArg _ (funext fun y =>
    congrArg (· >>= _) (e (B y.1) y.2)))

variable (x : Tests) {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z}
theorem why_bare (C) (y : Model.Move ρ W) (s : Model.State ρ W) : why C y (Wanted.bare s) = why C y s := by cases y <;> rfl
theorem refuses_back (y : Move ρ W) (r : y.Reply) : refuses y.plain (y.back r) = refuses y.plain r := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩
  rotate_right
  · cases r <;> rfl
  all_goals rfl
theorem step (st : Φ.Steady) (y) {s t : Model.State ρ W} (h : Wanted.bare s = Wanted.bare t) {F}
    {F' : Replies Φ y → Model.State ρ W → ℝ≥0∞}
    (k : ∀ r s' t', Wanted.bare s' = Wanted.bare t' → F (r, s') = F' r t') :
    avg (fixed g (host x Φ y s)) F = Hop.val (told x g) F' (asked Φ y) t := by
  rcases y with o | y
  · rw [asked, val_ask]
    simp only [val_ret, host, told, Reasons.host, fixed_map, avg_map]
    exact avg_same fun r _ => k _ _ _ h
  have same : why W.C y.plain s = why W.C y.plain t := by rw [← why_bare _ _ s, h, why_bare]
  let w (r : y.Reply) : Option Why := if refuses y.plain r then said g (why W.C y.plain t) else none
  refine (congrArg (avg · F) (fixed_tell g (still_text st) (Model.Wanted.answer x y s) (refuses y.plain)
    (sure_why W.C y.plain s) none)).trans ?_
  rw [avg_map, same]
  refine (Model.Wanted.step x st (.inr y) h (F' := fun r t => F' (r, w r) t) fun r s' t' h' => k _ _ _ h').trans ?_
  have a := val_pass x g st y.plain (fun r => (y.back r, ())) t w (fun r => by simp only [w, refuses_back])
    fun r t => F' r.1 t
  simp only [val_ask, val_ret, asked, Model.Wanted.asked] at a ⊢
  exact a.symm
theorem val_tie (st : Φ.Steady) {fin : α → Model.State ρ W → ℝ≥0∞} (blind : ∀ a s, fin a (Wanted.bare s) = fin a s)
    (p : Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α) : ∀ s t, Wanted.bare s = Wanted.bare t →
    Hop.val (fun y s => fixed g (host x Φ y s)) fin p s = Hop.val (told x g) fin (p.via (asked Φ)) t := by
  induction p with
  | ret a => exact fun s t h => (val_ret ..).trans ((blind a s).symm.trans ((h ▸ blind a t).trans (val_ret (told x g) fin a t).symm))
  | draw q k ih =>
    exact fun s t h => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t h)).trans
      (val_draw (told x g) fin q (fun b => (k b).via (asked Φ)) t).symm)
  | ask y k ih =>
    intro s t h
    rw [val_ask, show (Prog.ask y k).via (asked Φ) = asked Φ y >>= fun r => (k r).via (asked Φ) from rfl, Keygen.Couple.val_bind]
    exact step x st y h fun r s' t' h' => ih r s' t' h'
theorem tie (st : Φ.Steady) (k least) (A : Player Φ (Output ρ W × ℕ)) :
    (game x Φ k least true).chance A = (Reasons.game (reasons W) x Φ k least true).chance (dropped A) := by
  have := st.1
  rw [game, Reasons.game, chance_on, chance_on, lazy_same Φ.ν fun g => ?_]
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_same fun y _ => ?_
  rw [fixed_run g (host x Φ) (fun f s => (final k least true f s).via Φ.text),
    fixed_run g (Reasons.host (reasons W) x Φ) (fun f s => (final k least true f s).via Φ.text), run_drop]
  exact val_tie x st (fun a s => by rw [final_bare]) _ _ _ rfl

theorem forget_eq (A : Model.Wanted.Player Φ α) : forget A = fun vk => (A vk).via (dropping (Option Why)) :=
  funext fun vk => congrArg (A vk).via (funext fun | .inl _ | .inr _ => rfl)
theorem forget_game (st : Φ.Steady) (k least weak) (A : Model.Wanted.Player Φ (Output ρ W × ℕ)) :
    (game x Φ k least weak).chance (fun vk => (A vk).via (dropping (Option Why))) = (Model.Wanted.game x Φ k least weak).chance A := by
  have := st.1
  refine Aside.forget_eq Φ.ν _ (h := Model.Wanted.host x Φ) (h' := host x Φ) ?_ _ A
  rintro g (o | y) s
  · exact congrArg _ (Functor.map_map ..)
  · exact fixed_drop g (still_text st) (Model.Wanted.answer x y s) (refuses y.plain) (sure_why W.C y.plain s) none
theorem forgets : Forgets := fun ρ W Φ x k least weak A st => by
  rw [forget_eq]
  exact ⟨(congrArg _ (funext fun vk => (Hop.via_map ..).symm)).trans (forget_game x st k least weak _),
    (congrArg _ (funext fun vk => tally_dropping (A vk) 0)).trans (forget_game x st k least weak _)⟩
end Rime.Reasons.Wanted
