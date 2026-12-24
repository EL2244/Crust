import Rime.Proof.Flags.Tie
import Rime.Proof.Game.Lift
import Rime.Proof.WantedClaims
open Common.Hop
noncomputable section
namespace Rime.Model.Wanted
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Flags (eval_ite still_ite still_elim still_picks still_share still_sign onAsk fixed_process avg_same masked)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type}

def asked (Φ : Face (signer ρ W)) : (y : Φ.O ⊕ Move ρ W) → Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) (Replies Φ y)
  | .inl o => .ask (.inl o) .ret
  | .inr y => .ask (.inr y.plain) fun r => .ret (y.back r)
theorem run_drop {Φ : Face (signer ρ W)} (A : Player Φ α) (i) : dropped A i = (A i).via (asked Φ) :=
  (run_rename ..).trans (congrArg (A i).via (funext fun y => by cases y <;> rfl))
theorem passes : Passes := by
  intro ρ W Φ α A
  have r := (relayed ρ W).2 _ _ _ _ _ (Upper ρ W Φ.Rep) down up Sum.isLeft Sum.isLeft (by rintro (_ | _) <;> rfl) A
  refine ⟨fun v => (r v 0).1, fun N => (r (Gains.counted 0) N).2, fun q h i => ?_⟩
  rw [← one_mul q]
  refine Small.calls_run (drop ρ W Φ.Rep α) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
  rintro (o | y) s <;> exact ⟨le_rfl, fun _ => trivial⟩
open Rime.Model.Hosted in
theorem lifts : Lifts := by
  intro ρ W Φ
  let h (y : Φ.O ⊕ Move ρ W) (s : Unit) := Functor.map (f := Prog _ (Model.Replies Φ)) (·, s) (asked Φ y)
  have one : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Model.Replies Φ z → Replies Φ x, Sum.isLeft z ∧
      h x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (h x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  have last : ∀ (a : Output ρ W) (_ : Unit), Law.Calls Sum.isLeft
      (.ret a : Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) _) 0 := fun _ _ => trivial
  have run (A : Player Φ (Output ρ W)) (i) : dropped A i = (A i).serve h () >>= fun r => .ret r.1 := by
    rw [run_drop, serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
    exact (bind_pure _).symm
  refine ⟨Unit, (), h, fun a _ => .ret a, run, pointwise_one _ one, fun F q d n c =>
    ⟨funext fun i => (tree_shadow ..).trans (run F.shadow i).symm,
    ⟨c.1, fun i => tree_caps _ _ one msg last (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun enc enc' code u => ⟨u.1, fun i => tree_caps _ _ one msg last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
  obtain ⟨z | y, k, rfl⟩ := k
  · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases k
theorem dropped_tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : dropped (tallied A) = Model.tallied (dropped A) := by
  funext i
  rw [Model.tallied, run_drop, run_drop, tallied]
  generalize 0 = n
  induction A i generalizing n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => cases y <;> exact congrArg _ (funext fun r => ih _ _)
theorem dropped_map {Φ : Face (signer ρ W)} {β : Type} (f : α → β) (A : Player Φ α) :
    dropped (fun vk => f <$> A vk) = fun vk => f <$> dropped A vk :=
  funext fun i => by rw [run_drop, run_drop, Hop.via_map]
theorem hosts : Host := by
  refine fun ρ W => ⟨fun x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole x k least weak o => ?_, fun x k least weak o => ?_⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
theorem full : Full := fun ρ W x m hd sd => funext fun s => by
  have e (o : Option Pick) : (o.filter fun _ => true) = o := by cases o <;> rfl
  simp only [answer, Model.answer, session, signStep, Model.session, e]
  rfl
theorem raises : Raises := by
  intro ρ W Φ x α last B
  have e (p : Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) α) : ∀ s,
      (raised (fun _ => p) (fun _ => none)).serve (host x Φ) s = p.serve (Model.host x Φ) s := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q f ih => exact fun s => congrArg _ (funext fun b => ih b s)
    | ask y f ih =>
      intro s
      rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | ⟨hd, sd⟩⟩
      rotate_right
      · refine (congrArg (fun t => Prog.bind (Prog.via Φ.text t) _) (congrFun (full ρ W x m hd sd) s)).trans ?_
        exact congrArg _ (funext fun r => ih _ _)
      all_goals exact congrArg _ (funext fun r => ih _ _)
  simp only [chance_on, play]
  exact congrArg (fun p => (lazy Φ.ν p (fun _ => none) true).toReal) (congrArg _ (funext fun y =>
    congrArg (· >>= _) (e (B y.1) y.2)))

def gives {G : Setting} : Note G → Bool | .answer .. => true | _ => false
def strip (l : Log ρ W) : Log ρ W := l.filter fun e => !gives e.2.2
def bare (s : State ρ W) : State ρ W := { s with log := strip s.log }
theorem strip_strip (l : Log ρ W) : strip (strip l) = strip l := by simp [strip]
theorem bare_bare (s : State ρ W) : bare (bare s) = bare s := congrArg (fun l => { s with log := l }) (strip_strip s.log)
theorem strip_append (l l' : Log ρ W) : strip (l ++ strip l') = strip (l ++ l') := by simp [strip]
theorem final_bare (k least) (f : Output ρ W × ℕ) (s : State ρ W) : final k least true f (bare s) = final k least true f s := by
  have u (gid) : under (G := setting ρ W) (strip s.log) gid = (under (G := setting ρ W) s.log gid).filter fun e => !gives e.2 := by
    rw [under, under, strip, List.filter_map, List.filter_comm]; rfl
  have count {β : Type} (l : List β) (p q : β → Bool) (h : ∀ b, p b → q b) : (l.filter q).countP p = l.countP p := by
    rw [List.countP_filter]; exact List.countP_congr fun b _ => by simpa using h b
  have w : Within k least (bare s) ↔ Within k least s := by
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (Eq.to_iff (congrArg (· ≤ _) ?_)) (forall_congr' fun gid =>
      and_congr (Eq.to_iff (congrArg (· ≤ _) ?_)) (Eq.to_iff (congrArg (#· ≤ _) ?_)))))
    · exact count _ _ _ fun ⟨_, _, n⟩ => by cases n <;> simp [gives]
    · exact (congrArg _ (u gid)).trans (count _ _ _ fun ⟨_, n⟩ => by cases n <;> simp [gives])
    · refine (congrArg sessionIds (u gid)).trans (congrArg List.toFinset ?_)
      rw [List.filterMap_filter]
      exact congrArg (List.filterMap · _) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
  unfold final
  refine congrArg _ (funext fun p => congrArg _ (funext fun o => congrArg _ (funext fun g => congrArg _ (funext fun a =>
    congrArg _ (decide_eq_decide.2 ?_)))))
  simp only [if_true, w, show (bare s).log = strip s.log from rfl, u, List.mem_filter, gives, Bool.not_false, and_true]
theorem answer_bare (x : Tests) (y : Model.Move ρ W) (s : State ρ W) :
    (fun r => (r.1, bare r.2)) <$> Model.answer x y (bare s) = (fun r => (r.1, bare r.2)) <$> Model.answer x y s := by
  have e := strip_strip s.log
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩ <;> dsimp only [Model.answer, bare]
  · split_ifs <;> simp only [map_pure, e]
  · split
    · split_ifs <;> simp only [_root_.map_bind, map_pure, e]
    · simp only [map_pure, e]
  · split <;> simp only [_root_.map_bind, map_pure, e]
  · split
    · split_ifs <;> simp only [_root_.map_bind, map_pure, e]
    · simp only [map_pure, e]
  · split_ifs <;> simp only [_root_.map_bind, map_pure, Functor.map_map, e]
  · split <;> simp only [map_pure, Functor.map_map, e, strip_append]

set_option maxRecDepth 4000 in
theorem still_signStep (g : Group (setting ρ W)) (a hd sd want) (s : Store ρ W) : NoDraw (signStep g a hd sd want s) := by
  unfold signStep
  split
  · rename_i v c _
    refine noDraw_bind (noDraw_each fun _ => still_ite (noDraw_call _) (noDraw_pure _)) fun _ => still_ite ?_ (noDraw_pure _)
    refine noDraw_bind (still_picks g _ _) fun pk => still_ite ?_ (noDraw_pure _)
    exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun k => still_elim fun y => still_share a c.S v _ k y.c)
      fun _ => noDraw_pure _
  · exact noDraw_pure _
theorem eval_sign (G : (q : Ask (setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans q) (gr : Group (setting ρ W)) (a hd sd want)
    (s : Store ρ W) : let r := Hop.eval G (signStep gr a hd sd want s); let r' := Hop.eval G (Model.session gr a (.sign hd sd) s)
    r.1 = r'.1.map (fun z k => if want k then z k else none) ∧ r.2.1 = r'.2.1 ∧ (∀ n ∈ r.2.2, gives n) ∧ ∀ n ∈ r'.2.2, gives n := by
  unfold signStep Model.session
  rcases h : s.revealed hd with _ | ⟨v, c⟩
  · simp [h]
  · simp only [h, eval_bind, eval_pure, eval_ite, eval_each]
    split_ifs with h1 h2
    · refine ⟨congrArg some (funext fun k => ?_), rfl, by simp [gives], by simp [gives]⟩
      have e (o : Option Pick) (b : Bool) (f : Pick → Masked.Z ρ W (Option (Vec 5 Fq))) :
          Hop.eval G ((o.filter fun _ => b).elim (pure none) f) = if b then Hop.eval G (o.elim (pure none) f) else none := by
        cases o <;> cases b <;> rfl
      exact e ..
    · simp
    · simp
theorem drops : Drops := by
  intro ρ W G g a hd sd want s
  obtain ⟨e₁, e₂, -⟩ := eval_sign G g a hd sd want s
  rw [fixed_eval G (noDraw_map _ (still_signStep g a hd sd want s)), fixed_eval G (noDraw_map _ (still_sign g a hd sd s)),
    eval_map, eval_map, e₁, e₂]

variable (x : Tests) {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z}
theorem step_plain (y : Model.Move ρ W) {s t : State ρ W} (h : bare s = bare t) {F F' : y.Reply × State ρ W → ℝ≥0∞}
    (k : ∀ r s' t', bare s' = bare t' → F (r, s') = F' (r, t')) :
    avg (fixed g ((Model.answer x y s).via Φ.text)) F = avg (fixed g ((Model.answer x y t).via Φ.text)) F' := by
  have e (u) : avg (fixed g ((Model.answer x y u).via Φ.text)) (fun r => F' (r.1, bare r.2)) =
      avg (fixed g ((Model.answer x y (bare u)).via Φ.text)) fun r => F' (r.1, bare r.2) := by
    have := congrArg (fun p => avg (fixed g (Prog.via Φ.text p)) F') (answer_bare x y u)
    simpa only [Hop.via_map, fixed_map, avg_map, comp_def] using this.symm
  refine (avg_same fun r _ => k _ _ _ (bare_bare _).symm).trans ((e s).trans ((h ▸ e t).symm.trans (avg_same fun r _ => ?_)))
  exact (k _ _ _ (bare_bare r.2).symm).symm.trans (k _ _ _ rfl)
theorem step (st : Φ.Steady) (y) {s t : State ρ W} (h : bare s = bare t) {F} {F' : Replies Φ y → State ρ W → ℝ≥0∞}
    (k : ∀ r s' t', bare s' = bare t' → F (r, s') = F' r t') :
    avg (fixed g (host x Φ y s)) F = Hop.val (masked x g) F' (asked Φ y) t := by
  rcases y with o | y
  · rw [asked, val_ask]
    simp only [val_ret, host, masked, Model.host, fixed_map, avg_map]
    exact avg_same fun r _ => k _ _ _ h
  rw [asked, val_ask]
  simp only [val_ret]
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd, want⟩⟩
  · exact step_plain x (.name p) h k
  · exact step_plain x (.start j) h k
  · exact step_plain x (.deliver m r) h k
  · exact step_plain x (.recover j r) h k
  · exact step_plain x (.ack j gid) h k
  · exact step_plain x (.request m .offer) h k
  · exact step_plain x (.request m (.commit hd salt)) h k
  · exact step_plain x (.request m (.reveal hd S cms sum ctx msg)) h k
  have pr : s.processes = t.processes := (congrArg State.processes h :)
  have kp : s.kept = t.kept := (congrArg State.kept h :)
  dsimp only [host, masked, Model.host, answer, Model.answer, session]
  rw [← pr, ← kp]
  rcases s.processes[m]? with _ | ⟨gr, a⟩
  · exact (avg_pure _ _).trans ((k _ _ _ h).trans (Eq.trans (by rfl) (avg_pure _ _).symm))
  · dsimp only
    rw [fixed_process g st a _ (still_signStep gr a.toShare hd sd want _), fixed_process g st a _ (still_sign gr a.toShare hd sd _),
      avg_pure, avg_pure]
    obtain ⟨e₁, e₂, e₃, e₄⟩ := eval_sign (onAsk g a) gr a.toShare hd sd want (s.kept m)
    rw [e₁, e₂]
    refine k _ _ _ ?_
    have gone (n : List (Note (setting ρ W))) (c : ∀ e ∈ n, gives e) (l : Log ρ W) : strip (n.map (gr.gid, a.i, ·) ++ l) = strip l := by
      rw [strip, List.filter_append, List.filter_eq_nil_iff.2 (by simpa using c)]; rfl
    simp only [bare, State.mk.injEq, gone _ e₃, gone _ e₄] at h ⊢
    simp only [h, and_self]
theorem val_tie (st : Φ.Steady) {fin : α → State ρ W → ℝ≥0∞} (blind : ∀ a s, fin a (bare s) = fin a s)
    (p : Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α) : ∀ s t, bare s = bare t →
    Hop.val (fun y s => fixed g (host x Φ y s)) fin p s = Hop.val (masked x g) fin (p.via (asked Φ)) t := by
  induction p with
  | ret a => exact fun s t h => (val_ret ..).trans ((blind a s).symm.trans ((h ▸ blind a t).trans (val_ret (masked x g) fin a t).symm))
  | draw q k ih =>
    exact fun s t h => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s t h)).trans
      (val_draw (masked x g) fin q (fun b => (k b).via (asked Φ)) t).symm)
  | ask y k ih =>
    intro s t h
    rw [val_ask, show (Prog.ask y k).via (asked Φ) = asked Φ y >>= fun r => (k r).via (asked Φ) from rfl, Keygen.Couple.val_bind]
    exact step x st y h fun r s' t' h' => ih r s' t' h'
theorem tie (st : Φ.Steady) (k least) (A : Player Φ (Output ρ W × ℕ)) :
    (game x Φ k least true).chance A = (Model.game x Φ k least true).chance (dropped A) := by
  have := st.1
  have mono {p p' : Prog Φ.Z Φ.V Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
      lazy Φ.ν p (fun _ => none) true ≤ lazy Φ.ν p' (fun _ => none) true := by
    have z : lazy Φ.ν (pure false : Prog Φ.Z Φ.V Bool) (fun _ => none) true = 0 := PMF.pure_apply_of_ne _ _ nofun
    simpa only [z, one_mul, add_zero] using lazy_le Φ.ν p p' (pure false) 1 0 fun g => by
      rw [one_mul, add_zero]; exact (h g).le.trans le_self_add
  have same (g : (z : Φ.Z) → Φ.V z) :
      fixed g (play (setup.via Φ.text) (host x Φ) (fun f s => (final k least true f s).via Φ.text) A) true =
      fixed g (play (setup.via Φ.text) (Model.host x Φ) (fun f s => (final k least true f s).via Φ.text) (dropped A)) true := by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    refine avg_same fun y _ => ?_
    rw [fixed_run g (host x Φ) (fun f s => (final k least true f s).via Φ.text),
      fixed_run g (Model.host x Φ) (fun f s => (final k least true f s).via Φ.text), run_drop]
    exact val_tie x st (fun a s => by rw [final_bare]) _ _ _ rfl
  rw [game, Model.game, chance_on, chance_on, le_antisymm (mono same) (mono fun g => (same g).symm)]
end Rime.Model.Wanted
