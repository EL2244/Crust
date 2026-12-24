import Moulin.IdealSigner.Proof.Strong.Base
import Moulin.IdealSigner.Proof.Released.Ends
/-! # What the third simulator keeps, and a solver's advantage as a chance against it -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Third
open Common Classical Function
open Common.Hop (leaves_map leaves_bind leaves_true calls_add calls_each calls_sample chance_on)
open Shared.Gauss
open Shared.Gauss.Core (leaves_any' leaves_weaken support_fixed)
open Shared.Gauss.Four (ends_then ends_pure ends_map)
open Released (Verdicts spareStart)
attribute [local irreducible] ranked offsetBy firstPassing pick each
variable (C : Caps)

theorem put_ne {T : Table} {x : Fin 16 → Bytes} {o y} (h : put T x o y ≠ none) : T y ≠ none ∨ ∃ j, x j = y := by
  unfold put at h
  generalize List.finRange 16 = l at h
  induction l generalizing T with
  | nil => exact .inl h
  | cons j l ih =>
    refine (ih h).elim (fun e => ?_) .inr
    by_cases u : y = x j
    · exact .inr ⟨j, u.symm⟩
    · revert e; dsimp only; cases o j
      exacts [fun e => .inl e, fun e => .inl (by rwa [← update_of_ne u _ T])]
theorem other {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (i sd u) : simulate C i sd x u = Released.simulate C i sd x u := by
  cases x <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim
theorem commit_cases (i sd no j m r p σ T D) : simulate C i sd (.commit no j m r p) ((σ, T), D) = pure (none, (σ, T), D) ∨
    σ.log.length < C.attempts ∧ ∃ pk t, σ.key = some (pk, t) ∧
      ∃ f : Fp → Bool → Bytes → Code (Option (Vec 6 Fq) × (State × Table) × Verdicts),
      (∀ v b mu, Leaves (fun y => y.2.1.1.log = (m, mu) :: σ.log ∧ y.2.1.1.key = σ.key ∧
        ∃ w, ∀ x, y.2.1.2 x ≠ none → T x ≠ none ∨ x ∈ Set.range (hashPoint pk.A mu w)) (f v b mu)) ∧
      (∀ c v b mu, Law.Calls c (f v b mu) 48) ∧
      simulate C i sd (.commit no j m r p) ((σ, T), D) = sample (unif Fp) >>= fun v => sample (coin (publicChance no.2.row v)) >>= fun b =>
        digest T.read pk m >>= f v b := by
  simp only [simulate]
  split
  swap; · exact .inl rfl
  split_ifs with h
  swap; · exact .inl rfl
  refine .inr ⟨h, _, _, ‹_›, _, fun v b mu => ?_, fun c v b mu => ?_, rfl⟩
  · cases b
    · exact leaves_any' (sample _) fun w => leaves_any' _ fun _ => ⟨rfl, rfl, 0, fun _ => .inl⟩
    · exact leaves_any' (sample _) fun o => leaves_any' _ fun _ => leaves_any' (sample _) fun _ => leaves_any' _ fun _ =>
        leaves_any' _ fun _ => leaves_any' _ fun _ => leaves_any' (sample _) fun _ => ⟨rfl, rfl, _, fun _ => put_ne⟩
  · have balls (o : Fin 16 → Out) : Law.Calls c (each 16 fun l => sampleInBall <$> T.read (take 48 (o l))) (16 * 1) :=
      calls_each fun _ => Law.calls_map.2 (calls_read c T _)
    cases b
    · refine calls_add (n := 0) (m := 48) (calls_sample _) fun w => calls_add (n := 32) (m := 16) (p := pick ..) ?_ fun _ => trivial
      rw [pick_eq _ .c32]; exact Law.calls_map.2 (Proof.Chain.calls_steer (calls_read _ T) ..)
    · refine calls_add (n := 0) (m := 48) (calls_sample _) fun o => calls_add (m := 32) (balls o) fun k =>
        calls_add (n := 0) (m := 32) (calls_sample _) fun z => calls_add (n := 0) (m := 32) ?_ fun w =>
        calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => calls_read c T _) fun o' => calls_add (m := 0) (balls o') fun _ =>
          calls_add (n := 0) (m := 0) (calls_sample _) fun _ => trivial
      cases firstPassing k; exacts [calls_sample _, trivial]
theorem sound (i sd) (x : Call) (u) (h : Sound C i u.1) : Leaves (Sound C i ·.2.1) (simulate C i sd x u) := by
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · rw [other C hx]; exact Released.Second.sound C i sd x u h
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  obtain ⟨⟨σ, T⟩, D⟩ := u
  rcases commit_cases C i sd no j m r p σ T D with e | ⟨room, pk, t, -, f, hf, -, e⟩ <;> rw [e]
  · exact h
  refine leaves_any' _ fun v => leaves_any' _ fun b => leaves_bind (digest_length _ pk m) fun mu len =>
    leaves_weaken (hf v b mu) fun y ⟨a, b, w, hw⟩ =>
    ⟨fun k hk => h.key k (b ▸ hk), fun x hx => ?_, ?_, by rw [a]; exact room⟩
  · rw [a]
    rcases hw x hx with e | ⟨l, rfl⟩
    · obtain ⟨n, hn, e⟩ := h.written x e; exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
    · exact ⟨mu, List.mem_cons_self, len, _, rfl⟩
  · rw [a]
    refine (Set.encard_le_encard (t := {x | T x ≠ none} ∪ Set.range (hashPoint pk.A mu w)) hw).trans ((Set.encard_union_le ..).trans ?_)
    have : (Set.range (hashPoint pk.A mu w)).encard ≤ 16 := by
      rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
    refine (add_le_add h.few this).trans (le_of_eq ?_)
    rw [List.length_cons]; push_cast; ring
theorem calls_simulate (c i sd) (x : Call) (u) : Law.Calls c (simulate C i sd x u) 50 := by
  by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
  · rw [other C hx]; exact Law.calls_mono (Released.Second.calls_simulate C c i sd x u) (by omega)
  push Not at hx
  obtain ⟨no, j, m, r, p, rfl⟩ := hx
  obtain ⟨⟨σ, T⟩, D⟩ := u
  rcases commit_cases C i sd no j m r p σ T D with e | ⟨-, pk, t, -, f, -, hf, e⟩ <;> rw [e]
  · trivial
  exact calls_add (n := 0) (m := 50) (calls_sample _) fun v => calls_add (n := 0) (m := 50) (calls_sample _) fun b =>
    calls_add (n := 2) (m := 48) (Proof.Chain.calls_digest (calls_read c T) ..) (hf c v b)
theorem inv_step (g : Fixed) (x) (u : Kept) (h : Sound C u.1.1 u.2.1) :
    Four.Ends g (spareHost C x u) fun y => Sound C y.2.1.1 y.2.2.1 :=
  ends_map (support_fixed g (sound C _ _ x _ h)) fun _ h => h
theorem solver_chance {β : Type} (k : Mat → PMF (Vec 6 Fq)) (last) (check : Instance → β → Common.P Prop) (A : Adversary) :
    World.rom.Pr (do let a ← World.rom.matrix; let t ← sample (k a.2); check (a, t) (← (reduction C last).run A (a, t))) =
    (spare C k fun o u => last o u.1.1 u.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> check u.1.1 b)).chance A := by
  have keep (p : Prog Call Call.Reply (Output × Sig)) (u : Kept) (F : Instance → (Output × Sig) × Kept → Code Bool) :
      p.serve (spareHost C) u >>= F u.1.1 = p.serve (spareHost C) u >>= fun r => F r.2.1.1 r := by
    induction p generalizing u with
    | ret a => rfl
    | draw d c ih => exact congrArg (Prog.draw d) (funext fun b => ih b u)
    | ask x c ih =>
      change (spareHost C x u >>= _) >>= _ = (spareHost C x u >>= _) >>= _
      simp only [spareHost, LawfulMonad.bind_assoc, bind_map_left]
      exact congrArg _ (funext fun y => ih y.1 (u.1, y.2))
  refine (rom_pr _).trans ?_
  rw [spare, chance_on]
  refine congrArg (fun q : PMF Bool => (q true).toReal) (Eq.trans (congrArg (lazy _ · _) ?_) (lazy_aside _))
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => ?_))
  change (fun b : Prop => decide b) <$> ((reduction C last).run A (a, t) >>= check (a, t)) = aside Oracle.law
    (.draw (given (unif LateSeed) (·.rho = a.1)) fun sd =>
      (A ()).serve (spareHost C) (((a, t), sd), (State.empty, fun _ => none), fun _ => (0, false)) >>=
      fun r => last r.1 r.2.1.1 r.2.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> check r.2.1.1 b))
  rw [_root_.map_bind]
  refine (aside_then _ _).trans ?_
  refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun sd => ?_))
  change ((A ()).serve (spareHost C) (((a, t), sd), (State.empty, fun _ => none), fun _ => (0, false)) >>=
    fun r => last r.1 r.2.1.1 r.2.2.1) >>= _ = _
  rw [LawfulMonad.bind_assoc]
  exact keep (A ()) (((a, t), sd), (State.empty, fun _ => none), fun _ => (0, false)) fun i r =>
    last r.1 r.2.1.1 r.2.2.1 >>= fun b => left ((fun b : Prop => decide b) <$> check i b)
theorem spare_profile (k l) : (spare C k l).Profile Call.isOracle (fun _ => false) fun _ => 1 := by
  rintro (z | _ | _ | _ | _ | _ | _ | _ | _) u h <;> try cases h
  exact Released.Second.spare_profile C k (fun _ _ => pure false) (.oracle z) u rfl
end Moulin.IdealSigner.Strong.Third
