import Flurry.Witness.Claims
import Flurry.Proof.Base
import Common.Prog
import Common.Oracle
import Common.Laws
import Common.OracleGames.Proof.Law
import Common.Basic
import Common.OracleGames.Proof.Move
import Common.Coin
import Common.OracleGames.Statement.Base
import Common.MLDSA
/-! # What holds on every path at a fixed oracle, and the probabilities that follow -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Z σ τ α β : Type} {R : Q → Type} {V : Z → Type}

/-- Each result meets P, when g answers the calls and the draws take any value. -/
def At (g : (z : Z) → V z) (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, At g P (k b)
  | .ask z k => At g P (k (g z))
variable {g : (z : Z) → V z}
theorem at_bind' {P : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) :
    At g P (p.bind f) ↔ At g (fun a => At g P (f a)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall_congr' ih
  | ask z k ih => exact ih _
theorem at_bind {P : β → Prop} (p : Prog Z V α) (f : α → Prog Z V β) :
    At g P (p >>= f) ↔ At g (fun a => At g P (f a)) p := at_bind' p f
theorem at_map {P : β → Prop} (p : Prog Z V α) (f : α → β) : At g P (f <$> p) ↔ At g (fun a => P (f a)) p := at_bind' p _
theorem at_pure {P : α → Prop} (a : α) : At g P (pure a) ↔ P a := Iff.rfl
theorem at_call {z} {P : V z → Prop} : At g P (call z) ↔ P (g z) := Iff.rfl
theorem at_sample {P : α → Prop} (p : PMF α) : At g P (sample p) ↔ ∀ a, P a := Iff.rfl
theorem At.mono {P P' : α → Prop} {p : Prog Z V α} (h : At g P p) (i : ∀ a, P a → P' a) : At g P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ih _ h
theorem At.fixed {P : α → Prop} {p : Prog Z V α} (h : At g P p) : ∀ a ∈ (Common.fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ h
variable {ν : (z : Z) → PMF (V z)}
/-- A property that holds at each oracle holds on each path of the drawn oracle. -/
theorem at_all {P : α → Prop} {p : Prog Z V α} : ∀ {T : Tab V}, (∀ g, Agrees T g → At g P p) →
    ∀ a ∈ (lazy ν p T).support, P a := by
  induction p with
  | ret a =>
    intro T h b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
    obtain ⟨g, hg⟩ := exists_agrees ν T; exact h g hg
  | draw q k ih =>
    intro T h a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b (fun g hg => h g hg b) a hb
  | ask z k ih =>
    intro T h a ha
    rcases e : T z with _ | v
    · rw [lazy_ask_none k e] at ha
      obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      refine ih v (fun g hg => ?_) a hv
      have := h g ((ext_update e v).agrees hg)
      rwa [At, hg z v (update_self ..)] at this
    · rw [lazy_ask_some k e] at ha
      exact ih v (fun g hg => by have := h g hg; rwa [At, hg z v e] at this) a ha
/-- A property that holds at one possible oracle holds on some path of the drawn oracle. -/
theorem at_some {P : α → Prop} {p : Prog Z V α} (hg : ∀ z, g z ∈ (ν z).support) : ∀ {T : Tab V}, Agrees T g → At g P p →
    ∃ a ∈ (lazy ν p T).support, P a := by
  induction p with
  | ret a => exact fun _ h => ⟨a, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | draw q k ih =>
    intro T hT h
    obtain ⟨b, hb⟩ := q.support_nonempty
    obtain ⟨a, ha, hp⟩ := ih b hT (h b)
    exact ⟨a, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ha⟩, hp⟩
  | ask z k ih =>
    intro T hT h
    rcases e : T z with _ | v
    · obtain ⟨a, ha, hp⟩ := ih (g z) (T := update T z (some (g z))) (fun y v hy => by
        by_cases c : y = z
        · subst c; rw [update_self] at hy; exact Option.some.inj hy
        · rw [update_of_ne c] at hy; exact hT y v hy) h
      exact ⟨a, by rw [lazy_ask_none k e]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hg z, ha⟩, hp⟩
    · obtain rfl := hT z v e
      obtain ⟨a, ha, hp⟩ := ih _ hT h
      exact ⟨a, by rwa [lazy_ask_some k e], hp⟩
def lowLaw : (z : Bytes ⊕ GIn G) → PMF (Low G z) | .inl _ => unif Out | .inr x => x.law
theorem law_low (p : Prog (Bytes ⊕ GIn G) (Low G) α) :
    law (aside GIn.law p) (fun _ => none) = lazy lowLaw p fun _ => none := by
  rw [older.1]
  refine (Common.moved _ _ _ _ _ _ _ p _ _).trans ?_
  congr 1 <;> funext z <;> cases z <;> rfl
theorem pr_one {p : Prog (Bytes ⊕ GIn G) (Low G) Prop} (h : ∀ g, At g (fun a => a) p) : Pr (aside GIn.law p) = 1 := by
  rw [Pr, law_low, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff]
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a ha => ?_⟩
  exact eq_true (at_all (fun g _ => h g) a ha)
theorem law_full (z : Bytes ⊕ GIn G) (v : Low G z) : v ∈ (lowLaw z).support := by
  rcases z with y | x
  · exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | pair p x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
theorem pr_pos {p : Prog (Bytes ⊕ GIn G) (Low G) Prop} {g} (h : At g (fun a => a) p) : 0 < Pr (aside GIn.law p) := by
  obtain ⟨a, ha, hp⟩ := at_some (ν := lowLaw) (fun z => law_full z _) (T := fun _ => none) (fun _ _ => nofun) h
  rw [Pr, law_low]
  exact ENNReal.toReal_pos (eq_true hp ▸ ha) (PMF.apply_ne_top _ _)

/-! ## Acts that do not refuse -/
/-- The act gives a value on each path, and Post holds of it and the state. -/
def Does (g : (z : Z) → V z) (p : Act σ V α) (s : σ) (Post : α → σ → Prop) : Prop :=
  At g (fun r => ∃ a, r.1 = some a ∧ Post a r.2) (p.run s)
variable {s : σ}
theorem Does.mono {P P' : α → σ → Prop} {p : Act σ V α} (h : Does g p s P) (i : ∀ a t, P a t → P' a t) : Does g p s P' :=
  At.mono h fun _ ⟨a, e, h⟩ => ⟨a, e, i _ _ h⟩
theorem does_bind {P : β → σ → Prop} (p : Act σ V α) (f : α → Act σ V β) :
    Does g (p >>= f) s P ↔ Does g p s fun a t => Does g (f a) t P := by
  rw [Does, act_run_bind, at_bind]
  refine ⟨fun h => h.mono ?_, fun h => At.mono h ?_⟩
  · rintro ⟨_ | a, t⟩ h
    · obtain ⟨_, e, -⟩ := h; cases e
    · exact ⟨a, rfl, h⟩
  · rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h
theorem does_pure {P : α → σ → Prop} (a : α) : Does g (pure a) s P ↔ P a s := by simp [Does, at_pure]
theorem does_map {P : β → σ → Prop} (f : α → β) (p : Act σ V α) : Does g (f <$> p) s P ↔ Does g p s fun a => P (f a) := by
  rw [map_eq_pure_bind, does_bind]; simp only [does_pure]
theorem does_need {P : α → σ → Prop} (o : Option α) : Does g (need o) s P ↔ ∃ a, o = some a ∧ P a s := Iff.rfl
theorem does_test {P : Unit → σ → Prop} (p : Prop) : Does g (test p) s P ↔ p ∧ P () s := by
  by_cases h : p <;> simp [test, does_need, h]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
theorem does_up {P : α → σ → Prop} (p : Prog Z V α) : Does g (up p) s P ↔ At g (P · s) p := by
  simp [Does, at_map]
theorem does_get {P : σ → σ → Prop} : Does g get s P ↔ P s s := by simp [Does, at_pure]
theorem does_modify {P : PUnit → σ → Prop} (f : σ → σ) : Does g (modify f) s P ↔ P ⟨⟩ (f s) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
theorem does_lift {P : α → σ → Prop} (p : StateT σ (Prog Z V) α) :
    Does g (liftM p) s P ↔ At g (fun r => P r.1 r.2) (p s) := by simp [Does, at_map]
theorem does_sec {m : Mem G} {P : α → Mem G × σ → Prop} (p : Act σ V α) :
    Does g (sec p) (m, s) P ↔ Does g p s fun a t => P a (m, t) := by simp [Does, at_map]
theorem does_mem {m : Mem G} {P : Mem G → Mem G × σ → Prop} : Does g mem (m, s) P ↔ P m (m, s) := by simp [Does, at_pure]
theorem does_put {m : Mem G} {P : Unit → Mem G × σ → Prop} (m' : Mem G) : Does g (put m') (m, s) P ↔ P () (m', s) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
theorem does_each {n : ℕ} {f : Fin n → Act σ V α} (v : Fin n → α) (h : ∀ j, Does g (f j) s fun a t => a = v j ∧ t = s)
    {P : (Fin n → α) → σ → Prop} (hp : P v s) : Does g (each n f) s P := by
  induction n with
  | zero => exact (does_pure _).2 (by convert hp)
  | succ n ih =>
    rw [each_succ_run, does_bind]
    refine (h 0).mono ?_
    rintro _ _ ⟨rfl, rfl⟩
    rw [does_bind]
    exact ih (fun i => v i.succ) (fun i => h i.succ) ((does_pure _).2 (by convert hp; exact Fin.cons_self_tail v))

/-! ## Scripts -/
variable {N : ℕ} {g : (z : Z) → V z} {h : (x : Call (small N)) → Act σ V x.Value}
/-- The script runs to its end against h, and Post holds of its result and the state. -/
def Plays (g : (z : Z) → V z) (h : (x : Call (small N)) → Act σ V x.Value) (p : Script N α) (s : σ)
    (Post : α → σ → Prop) : Prop :=
  At g (fun r => ∃ a, r.1 = some a ∧ Post a r.2) (p.run.serve (fun x => (h x).run) s)
theorem serve_bind' {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (f : α → Prog Q R β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  show (p.bind f).serve h s = _
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s >>= _) = ((h x s >>= _) >>= _)
    rw [LawfulMonad.bind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem plays_bind {P : β → σ → Prop} (p : Script N α) (f : α → Script N β) :
    Plays g h (p >>= f) s P ↔ Plays g h p s fun a t => Plays g h (f a) t P := by
  rw [Plays, OptionT.run_bind, Option.elimM, serve_bind', at_bind]
  refine ⟨fun h => h.mono ?_, fun h => At.mono h ?_⟩
  · rintro ⟨_ | a, t⟩ h
    · obtain ⟨_, e, -⟩ := h; cases e
    · exact ⟨a, rfl, h⟩
  · rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h
theorem plays_pure {P : α → σ → Prop} (a : α) : Plays g h (pure a) s P ↔ P a s :=
  ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨a, rfl, h⟩⟩
theorem plays_send (x : Call (small N)) {P : x.Value → σ → Prop} : Plays g h (send x) s P ↔ Does g (h x) s P :=
  at_bind' _ _
theorem at_player {p} {rho A} {P : Forgery (small N) → σ → Prop} (hp : Plays g h (p rho A) s P) :
    At g (fun r => P r.1 r.2) ((player p rho A).serve (fun x => (h x).run) s) := by
  rw [player, map_eq_pure_bind, serve_bind', at_bind]
  exact At.mono hp (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h)
end Flurry.Wit
