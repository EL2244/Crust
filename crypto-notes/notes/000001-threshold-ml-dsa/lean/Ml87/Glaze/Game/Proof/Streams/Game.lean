import Ml87.Glaze.Game.Proof.Streams.Defs
import Ml87.Glaze.Game.Proof.Streams.Logs
import Ml87.Glaze.Common.Hops.Proof.ExpandA.Exact
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Game.Proof.Streams.Game` at the constants of ML-DSA-87.
/-! # The game on streams beside the game with direct draws -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Fixed.Factor (Took Grows ideal_grows)
open scoped ENNReal

/-! ## Fixed oracles beside open ones -/
section
variable {O Z α : Type} {RO : O → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (y : O) → RO y)
theorem val_eq_lazy (p : Prog Z V Prop) (T) : val ν p T = lazy ν p T True := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem val_fixed (p : Prog O RO α) (k : α → Prog Z V Prop) (T) :
    val ν ((p.via fun y => pure (g y)) >>= k) T = mean (fixed g p) fun a => val ν (k a) T := by
  induction p with
  | ret a => exact (mean_pure a fun a => val ν (k a) T).symm
  | draw l f ih => exact (val_sample ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
  | ask x f ih => exact ih _
theorem fixed_aside {h : (y : O ⊕ Z) → Prog Z V (Two RO V y)} (l : ∀ y, h (.inl y) = pure (g y)) (r : ∀ z, h (.inr z) = call z)
    (p : Prog (O ⊕ Z) (Two RO V) α) (T) : fixed g (Prod.fst <$> p.serve (keeps ν) T) = lazy ν (p.via h) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with y | z
    · rw [Prog.via, l]; exact ih _ T
    · rw [Prog.via, r]
      show fixed g (Prod.fst <$> (keeps ν (.inr z) T >>= _)) = lazy ν (.ask z _) T
      rw [lazy, keeps]
      rcases T z with _ | v
      · exact congrArg (ν z).bind (funext fun v => ih v _)
      · exact ih v T
end

/-- Reply and state of the game after a step. -/
def stepped {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (c : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (r : ((S.Out × List (Note τ)) × S.State) × S.Shared) :
    Option (S.Out × List (Note τ)) × Config S := (some r.1.1, ⟨c.log.add (.step i run x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩)
theorem stepped_state {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (c : Config S) (i run x r j) :
    (stepped c i run x r).2.state j = if j = i then r.1.2 else c.state j := by
  simp only [stepped, update_apply]
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} (g : Fix Γ) (n : Numbers) (Qr : ℕ) {α : Type}
/-! ## The hosts -/
def unlogged (c : Config (scheme N)) : Config P.draws.scheme := ⟨plain c.log, c.state, c.shared⟩
def fixed₃ (N : Tapes P.draws) (y) : Open N (Hashes₃ Γ y) := pure (g y)
def host₀ (x : Move (scheme N)) (c : Config (scheme N)) : Open N (x.Reply × Config (scheme N)) := ((model N n Qr).answer x c).via (fixing N g)
def host₁ : (x : Move (scheme N)) → Config (scheme N) → Open N (x.Reply × Config (scheme N))
  | .step i run x, c => if ¬ c.log.Corrupt i ∧ (model N n Qr).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) then
      sample (pure () : PMF Unit) >>= fun _ => stepped c i run x <$>
        direct N g c.log.Corrupt i run x (c.state i) c.shared
    else pure (none, c)
  | x, c => host₀ g n Qr x c
def host₂ : (x : Move (scheme N)) → Config P.draws.scheme → Open N (x.Reply × Config P.draws.scheme)
  | .oracle y, c => (·, c) <$> fixing N g y
  | .step i run x, c => ((P.draws.model n.Qa n.Qs Qr).answer (.step i run x) c).via (fixed₃ g N)
  | .ideal i x, c => ((P.draws.model n.Qa n.Qs Qr).answer (.ideal i x) c).via (fixed₃ g N)
  | .corrupt _, c => pure (none, c)
/-- The host inside `unstreamed`. -/
def answering : (x : Move (scheme N)) → Tab (Ans N) → Prog (Move P.draws.scheme) Move.Reply (x.Reply × Tab (Ans N))
  | .oracle (.inl y), T => (·, T) <$> call (Q := Move P.draws.scheme) (.oracle y)
  | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (law N z)) fun v => pure (v, T)
  | .step i run y, T => (·, T) <$> call (Q := Move P.draws.scheme) (.step i run y)
  | .ideal c y, T => (·, T) <$> call (Q := Move P.draws.scheme) (.ideal c y)
  | .corrupt _, T => pure (none, T)
theorem unstreamed_eq (A : Adversary (scheme N) α) (x) : unstreamed A x = Prod.fst <$> (A x).serve answering fun _ => none :=
  congrArg (Prod.fst <$> (A x).serve · _) (funext fun y => by rcases y with (y | z) | _ | _ | _ <;> rfl)

theorem host₀_step (i run x) (c : Config (scheme N)) : host₀ g n Qr (.step i run x) c =
    if ¬ c.log.Corrupt i ∧ (model N n Qr).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) then
      stepped c i run x <$>
        real N g c.log.Corrupt i run x (c.state i) c.shared
    else pure (none, c) := by
  have link (bad) : (fun y z => ((scheme N).link bad i y z).via (fixing N g)) = link₀ N g bad i := by
    funext y z; rcases y with y | y
    · exact (via_map ..).trans (congrArg _ (via_call ..))
    · rfl
  rw [host₀, Model.answer, via_ite]
  refine congrArg (ite _ · _) ?_
  simp only [real, Common.via_bind, via_sample, via_serve, link, _root_.map_bind]
  rfl
theorem host₁_abs (x : Move (scheme N)) (c) : (fun r => (r.1, unlogged r.2)) <$> host₁ g n Qr x c = host₂ g n Qr x (unlogged c) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨i, x⟩
  · simp only [host₁, host₀, host₂, Model.answer, Common.via_map, Common.via_call, Functor.map_map]
  · have link (bad) : (fun y z => (P.draws.scheme.link bad i y z).via (fixed₃ g N)) = link₁ N g bad i := by
      funext y z; rcases y with y | y <;> rfl
    simp only [host₁, host₂, Model.answer, via_ite, corrupt_eq, started_eq, allows_eq]
    split
    · next h =>
      refine .trans ?_ (if_pos h).symm
      simp only [direct, Common.via_bind, via_sample, via_serve, link, _root_.map_bind, Functor.map_map]
      rfl
    · next h => exact .trans rfl (if_neg h).symm
  · simp only [host₁, host₀, host₂, Model.answer, model, Model.static, false_and, if_false]; rfl
  · simp only [host₁, host₀, host₂, Model.answer, via_ite, corrupt_eq]
    split
    · next h => refine .trans ?_ (if_pos h).symm; rfl
    · next h => exact .trans rfl (if_neg h).symm
theorem fixed_run (win : Goal P.draws.scheme α) (p : Prog (Move (scheme N)) Move.Reply α) (T c) :
    fixed g ((Prod.fst <$> p.serve answering T).serve (P.draws.model n.Qa n.Qs Qr).answer c >>= fun r => win r.1 r.2) True =
      val (law N) (p.serve (host₂ g n Qr) c >>= fun r => (win r.1 r.2).via (fixed₃ g N)) T := by
  have one {β : Type} (q : Prog _ (Hashes₃ Γ) β) (f) : fixed g (q >>= f) True = mean (fixed g q) fun b => fixed g (f b) True := by
    rw [KeyOnly.fixed_bind, PMF.bind_apply, mean]
  induction p using Prog.induction_do generalizing T c with
  | hp a =>
    have := val_fixed (law N) g (win a c) pure T
    simp only [bind_pure, val, mean_lawWith_pure] at this
    exact (mean_ind_true _).symm.trans this.symm
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, val_sample, ← ih]
    rw [one, fixed_sample]
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, LawfulMonad.bind_assoc]
    rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨i, x⟩
    · exact ih _ T c
    · simp only [answering, host₂, fixing, bind_map_left, val_call]
      rcases e : T z with _ | v
      · simp only [ro_none _ e, mean_map, Option.elim_none, serve_map, serve_sample, bind_map_left, ← ih]
        rw [one, fixed_sample]
      · simp only [ro_some _ e, mean_pure, Option.elim_some, serve_pure, pure_bind, ih]
    · simp only [answering, host₂, serve_map, serve_call, bind_map_left]
      rw [one]
      refine .trans ?_ (val_fixed ..).symm
      exact congrArg _ (funext fun r => by rw [← ih, serve_map, bind_map_left])
    · exact ih _ T c
    · simp only [answering, host₂, serve_map, serve_call, bind_map_left]
      rw [one]
      refine .trans ?_ (val_fixed ..).symm
      exact congrArg _ (funext fun r => by rw [← ih, serve_map, bind_map_left])

/-! ## The run -/
def Sound (c : Config (scheme N)) : Prop := ∀ i, Held₂ i (c.state i).1.1 c.shared
def Used (c : Config (scheme N)) : Set (Key Γ) := {κ | Spent (c.state κ.owner).1.1 c.shared κ}
theorem Spent.grows {s : State₂ Γ} {z z' κ} (h : Spent s z κ) (m : Grows z z') : Spent s z' κ := by
  cases κ
  case pool id i => exact h.imp fun _ => m.took _ _
  all_goals exact h
theorem Held₂.grows {i} {s : State₂ Γ} {z z'} (h : Held₂ i s z) (m : Grows z z') : Held₂ i s z' :=
  fun id e => (h id e).imp fun _ => m.took _ _
section
variable (hm : ∀ bad i os run x, Matches N g bad i os run x) (hs : ∀ bad i os run, Stays N g bad i os run)
include hm hs
theorem sim_move (x : Move (scheme N)) (o : ¬ x.isOracle) (c) (h : Sound c) :
    Sims N (Used c) (host₀ g n Qr x c) (host₁ g n Qr x c) fun r S => Sound r.2 ∧ S ⊆ Used r.2 := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨i, x⟩
  · exact (o rfl).elim
  · rw [host₀_step, host₁]
    split
    swap
    · exact .pure ⟨h, subset_rfl⟩
    refine .eqv (.refl _) (.of_same (.sample_const _ _)) (.map ?_)
    by_cases e : Empty₃ x
    · simp only [real, direct, if_pos e, serve_pure]
      exact .eqv (.of_same (.sample_const _ _)) (.refl _) (.pure (by simpa only [Sound, Used, stepped, update_eq_self] using ⟨h, subset_rfl⟩))
    rw [real_body _ _ _ _ _ e, direct_body _ _ _ _ _ e]
    refine .map (((hm _ i _ run _ _ _ (Used c) fun κ m q => q ▸ m).ends (hs _ i _ run _ _ _ (h i))).mono
      fun r S ⟨⟨held, grows, stays⟩, new⟩ => ⟨fun j => ?_, fun κ m => ?_⟩)
    · rw [stepped_state]; split
      · next q => exact q ▸ held
      · exact (h j).grows grows
    · show Spent _ _ _
      rw [stepped_state]; split
      · next q => exact (new κ m).elim (fun m => stays κ (q ▸ m)) (·.2)
      · next q => exact Spent.grows ((new κ m).resolve_right fun m => q m.1) grows
  · simp only [host₁, host₀, Model.answer, model, Model.static, false_and, if_false]
    exact .pure ⟨h, subset_rfl⟩
  · simp only [host₁, host₀, Model.answer, via_ite]
    split
    · exact .calm (fun _ => trivial) fun r hr => ⟨fun j => (h j).grows (ideal_grows hr), fun κ m => Spent.grows m (ideal_grows hr)⟩
    · exact .pure ⟨h, subset_rfl⟩
theorem near_run {W : α → Config (scheme N) → Open N Prop} (calm : ∀ a c, Calm (W a c)) (p : Prog (Move (scheme N)) Move.Reply α) {q : ℕ}
    (hp : Law.Calls Move.isOracle p q) (c) (h : Sound c) : Near (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (Used c) q
      (p.serve (host₀ g n Qr) c >>= fun r => W r.1 r.2) (p.serve (host₁ g n Qr) c >>= fun r => W r.1 r.2) := by
  induction p generalizing q c with
  | ret a => exact (Near.calm (calm a c) fun a => .pure a).congr (congrArg _ (bind_pure (W a c)).symm) (congrArg _ (bind_pure (W a c)).symm)
  | draw l k ih => exact .draw l fun b hb => ih b (hp b hb) c h
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    by_cases o : x.isOracle
    · rcases x with (y | z) | _ | _ | _ <;> try cases o
      · exact (ih _ (hp.2 _) c h).mono subset_rfl (Nat.sub_le ..)
      · have l : 1 ≤ q := hp.1
        simp only [host₁, host₀, Model.answer, Common.via_map, Common.via_call, fixing, bind_map_left]
        refine (Near.read (n := q - 1) z fun v => ?_).mono subset_rfl (Nat.sub_add_cancel l).le
        exact ih v (hp.2 v) c h
    · exact sim_move g n Qr hm hs x o c h q _ _ fun r S m => (ih r.1 (hp.2 _) r.2 m.1).mono m.2 (Nat.sub_le ..)
theorem fixed_le (C) {win : Goal (scheme N) α} {win' : Goal P.draws.scheme α}
    (e : ∀ a c, (win a c).via (fixing N g) = (win' a (unlogged c)).via (fixed₃ g N)) {A : Adversary (scheme N) α} {q : ℕ}
    (hA : ∀ x, Law.Calls Move.isOracle (A x) q) : fixed g (aside (law N) ((model N n Qr).game C win A)) True ≤
      fixed g ((P.draws.model n.Qa n.Qs Qr).game C win' (unstreamed A)) True + q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have draw {β : Type} (l : PMF β) (f : β → Prog _ (Hashes₃ Γ) Prop) : fixed g (sample l >>= f) True = mean l fun b => fixed g (f b) True := by
    rw [KeyOnly.fixed_bind, fixed_sample, PMF.bind_apply, mean]
  rw [aside, fixed_aside (law N) g (h := fixing N g) (fun _ => rfl) fun _ => rfl, ← val_eq_lazy]
  simp only [Model.game, Model.play, onOracles, Common.via_bind, via_sample, Common.via_pure, _root_.map_bind, map_pure, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind, draw, val_sample, via_serve, unstreamed_eq, fixed_run, e, ← mean_add_const]
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  refine (near_run g n Qr hm hs (W := fun a c => (win' a (unlogged c)).via (fixed₃ g N)) (fun _ _ => .via (H := fixed₃ g N) (fun _ => trivial) _) _ (hA _) _
    fun i id h => (h rfl).elim).start.trans_eq (congrArg (fun p => val _ p _ + _) ?_)
  rw [← bind_map_left (f := fun r : α × Config (scheme N) => (r.1, unlogged r.2)) (g := fun r => (win' r.1 r.2).via (fixed₃ g N)),
    serve_abs unlogged (host₁_abs g n Qr)]
  simp only [unlogged, plain, List.map_map]; rfl
end

/-! ## The claims -/
theorem calls_answering {o : Move P.draws.scheme → Bool} {o' : Move (scheme N) → Bool} (h₁ : ∀ y, o (.oracle y) = o' (.oracle (.inl y)))
    (h₂ : ∀ i run x, o (.step i run x) = o' (.step i run x)) (h₃ : ∀ c x, o (.ideal c x) = o' (.ideal c x))
    {p : Prog (Move (scheme N)) Move.Reply α} {m : ℕ} (hp : Law.Calls o' p m) (T) : Law.Calls o (Prod.fst <$> p.serve answering T) m := by
  induction p generalizing m T with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) T
  | ask x k ih =>
    have next (r T) := Law.calls_mono (ih r (hp.2 r) T) (Nat.sub_le ..)
    rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · exact ⟨h₁ y ▸ hp.1, fun r => h₁ y ▸ ih r (hp.2 r) T⟩
    · simp only [Prog.serve, answering]
      rcases T z with _ | v
      · exact fun v _ => next v _
      · exact next v _
    · exact ⟨h₂ i run x ▸ hp.1, fun r => h₂ i run x ▸ ih r (hp.2 r) T⟩
    · exact next none T
    · exact ⟨h₃ c x ▸ hp.1, fun r => h₃ c x ▸ ih r (hp.2 r) T⟩
variable (hm : ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws), N.Fair → ∀ g bad i os run x, Matches N g bad i os run x)
  (hs : ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) g bad i os run, Stays N g bad i os run)
include hm hs
/-- Any goal that reads the log and the oracles of the protocol. -/
theorem goal_le (fair : N.Fair) (C) {win : Goal (scheme N) α} {win' : Goal P.draws.scheme α}
    (e : ∀ g a c, (win a c).via (fixing N g) = (win' a (unlogged c)).via (fixed₃ g N)) {A : Adversary (scheme N) α}
    (hA : ∀ x, Law.Calls Move.isOracle (A x) n.q) : (model N n Qr).adv (.random (oracles N)) C win A ≤
      (P.draws.model n.Qa n.Qs Qr).adv (world₃ Γ).env C win' (unstreamed A) + (n.q + n.qM) / 2 ^ 256 := by
  have env : (world₃ Γ).env = .random (OnEngine.glaze Γ).ν := congrArg Env.random (funext fun | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr _)) | .inr (.inr _) => rfl)
  have split (p : Prog _ _ Prop) : (Env.random (oracles N)).Pr p = (Env.random (OnEngine.glaze Γ).ν).Pr (aside (law N) p) := by
    rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ExpandA.Swap.lazy_aside]
    exact congrArg (fun ν => (lazy ν p (fun _ => none) True).toReal) (funext fun | .inl _ | .inr _ => rfl)
  rw [env]
  refine (split _).trans_le (Argument.Host.random_le _ _ _ (by positivity) fun g _ => (toReal_le_add (PMF.apply_ne_top _ _) (by finiteness)
    (fixed_le g n Qr (hm Γ P N fair g) (hs Γ P N g) C (e g) hA)).trans (add_le_add le_rfl ?_))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]
  gcongr; exact le_add_of_nonneg_right n.qM.cast_nonneg
theorem fresh_of : Fresh := fun Γ P N C n Qr A fair hA => by
  refine ⟨goal_le n Qr hm hs fair C (fun g f c => ?_) fun x => (hA x).1, fun x => ?_⟩
  · simp only [Model.unapproved, Model.forged, Model.valid, Common.via_bind, Common.via_pure, onOracles, via_via, Common.via_call, protects_eq, new_eq]
    rfl
  · rw [unstreamed_eq]
    exact ⟨calls_answering (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (hA x).1 _,
      calls_answering (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (hA x).2 _⟩
theorem alike_of : Alike := fun Γ P N C n Qr α A fair hA => by
  have event {τ O RO} {S : Scheme τ O RO} (M : Model S) (E : Env O RO) (C) (A : Adversary S α) (X : Set α) :
      M.adv E C (fun a _ => pure (a ∈ X)) A = ((E.law (Prod.fst <$> M.play C A)).toOuterMeasure X).toReal := by
    have : M.game C (fun a _ => pure (a ∈ X)) A = (fun r => r.1 ∈ X) <$> M.play C A := rfl
    rw [Model.adv, Env.Pr, this, ← mean_ind_true, Env.law_map, Env.law_map, mean_map]
    exact congrArg _ ((mean_map _ Prod.fst fun a => ind (a ∈ X)).symm.trans (mean_ind ..))
  have one (X : Set α) := (event ..).symm.trans_le ((goal_le n Qr hm hs fair C (win := fun a _ => pure (a ∈ X)) (win' := fun a _ => pure (a ∈ X))
    (fun _ _ _ => rfl) fun x => (hA x).1).trans_eq (congrArg (· + _) (event ..)))
  refine ciSup_le fun X => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (one X), ?_⟩
  have := one Xᶜ
  rw [toReal_event_compl, toReal_event_compl] at this
  have flip {a b c : ℝ} (h : 1 - a ≤ 1 - b + c) : b - a ≤ c := by linarith
  exact flip this

end Glaze.Game.Streams
