import Glaze.Game.Proof.Spools.Tape
/-! # Tapes cost only the guesses of seeds -/
noncomputable section
namespace Glaze.Game.Spools
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Streams
open Finset hiding image
open Fixed.Factor (Took Grows ideal_grows)
open Prog (Same)
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {W : Spool Γ} {α : Type}
  (g : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) → Hashes₅ N y) (n : Numbers) (Qr : ℕ)

abbrev Spins {β : Type} (W : Spool Γ) := Streams.Sim (α := β) (V := fun _ : B32 × B32 × Party Γ.ρ => W.Tape) (fun _ => W.law) (·.2) ((2 : ℝ≥0∞) ^ 256)⁻¹
def Spun (z : Ideal Γ) : Set (B32 × Party Γ.ρ) := {κ | Taken z κ.1 κ.2}
theorem calm_still {β : Type} (p : Prog _ (Hashes₅ N) β) : Calm (p.via (still g W)) := .via (H := still g W) (fun _ => trivial) p
theorem calm_shut {β : Type} (p : Open N β) : Calm (p.via (shut g W)) := .via (H := shut g W) (fun _ => trivial) p
theorem link₀_grows {g bad i z} (x z') (h : Grows z z') : Ends (fun r => Grows z r.2) (link₀ N g bad i x z') := by
  rcases x with x | x
  · exact .step _ fun _ => h
  · exact .sample fun _ hr => h.trans (ideal_grows hr)
theorem serve_grows {β : Type} (bad i) (p : Calls₅ N β) (z) : Ends (fun r => Grows z r.2) (p.serve ((Streams.scheme N).link bad i) z) :=
  ((Ends.all (P := fun _ => True) p fun _ => trivial).serve (I := Grows z) (fun x z' h => by
    rcases x with x | x
    · exact .step _ fun _ => h
    · exact .sample fun _ hr => h.trans (ideal_grows hr)) (.refl _)).mono fun _ m => m.2
theorem drawing_grows (x : Move (Streams.scheme N)) (c) : Ends (fun r => Grows c.shared r.2.shared) (drawing n Qr x c) := by
  by_cases st : Starts x
  · obtain ⟨i, run, id, S, B, os, rfl⟩ := st.form
    rw [drawing]
    split
    · exact .step _ fun _ => (serve_grows ..).map fun _ m => m
    · exact Grows.refl _
  rw [drawing_other n Qr st]
  rcases x with y | ⟨i, run, x⟩ | i | ⟨i, x⟩ <;> simp only [Model.answer]
  · exact .step _ fun _ => .refl _
  · split
    · exact .step _ fun _ => (serve_grows ..).bind fun _ m => m
    · exact Grows.refl _
  · split <;> exact Grows.refl _
  · split
    · exact (Ends.sample fun _ hr => ideal_grows hr).map fun _ m => m
    · exact Grows.refl _
theorem rest_shut (u : Supply N) (bad i run x s z) : ((rest u i run x s).serve ((Streams.scheme N).link bad i) z).via (still g W) = shaped <$>
    (body₀ (fun y => g (.inl y)) bad i (x.elim (fun _ _ => none) (·.2)) u run (x.map id (·.1)) s.1.1 (s.2, (s.1.2, none), z)).via (shut g W) := by
  rw [← Common.via_map, ← rest_via, via_via]
  exact congrArg (Prog.via · _) (funext fun | .inl _ | .inr _ => rfl)
theorem hides_tape (id i) : Hides (V := fun _ : B32 × B32 × Party Γ.ρ => W.Tape) (fun _ => W.law) (·.2) ((2 : ℝ≥0∞) ^ 256)⁻¹ (id, i)
    (sample (Common.unif B32) >>= fun seed => call (seed, id, i)) W.law :=
  .seeded (P := fun s => {(s, id, i)}) (fun s => Reads.call (ν := fun _ => W.law) (s, id, i)) (fun _ _ e => e ▸ rfl) fun z =>
    (mean_mono _ fun _ _ => ind_mono fun e => (congrArg Prod.fst (Set.mem_singleton_iff.1 e)).symm).trans (Seeding.guess z.1).le
theorem spin_pool (fair : W.Fair N) {bad i os run id S B} (s : State₂ Γ) (a : P.draws.Store × Low Γ) :
    Spins W (Spun a.2.2) ((sample (Common.unif B32) >>= fun seed => call (seed, id, i)) >>= fun t => sample (W.read B t) >>= fun v =>
      (body₀ (fun y => g (.inl y)) bad i os (values B v) run (.inr (.pool1 id S B)) s a).via (shut g W))
    (sample (law N (.pool 0 id i B)) >>= fun v => (body₀ (fun y => g (.inl y)) bad i os (values B v) run (.inr (.pool1 id S B)) s a).via (shut g W))
    fun r U => U = Spun a.2.2 ∨ Taken r.2.2.2 id i ∧ U = insert (id, i) (Spun a.2.2) := by
  have unused {β : Type} {p : Taped W β} {post : β → Set (B32 × Party Γ.ρ) → Prop} (c : Calm p) (e : Ends (post · (Spun a.2.2)) p) :
      Spins W (Spun a.2.2) ((sample (Common.unif B32) >>= fun seed => call (seed, id, i)) >>= fun t => sample (W.read B t) >>= fun _ => p)
        (sample (law N (.pool 0 id i B)) >>= fun _ => p) post :=
    .eqv (.trans (.right _ fun _ => .drop _ _) (.drop _ _)) (.drop _ _) (.calm c e)
  rcases pool_parts (N := N) (g := fun y => g (.inl y)) (bad := bad) (i := i) (os := os) (run := run) (id := id) (S := S) (B := B) s a with
    e | ⟨fin, low, -, d₀⟩
  · simp only [e]
    exact unused (calm_shut ..) (.all _ fun _ => .inl rfl)
  simp only [d₀, Common.via_map, Common.via_bind, ← _root_.map_bind]
  refine .map (.eqv (.of_same ((Same.right _ fun _ => (calm_shut ..).comm _ _).trans ((calm_shut ..).comm _ _))) (.of_same ((calm_shut ..).comm _ _))
    (.step (calm_shut ..) (ends_via (join_ends _) _) ?_))
  rintro ⟨_ | _, m⟩ h
  · exact unused (.pure _) (.inl rfl)
  obtain ⟨new, took, -⟩ := h rfl
  simp only [if_true]
  rw [← fair 0 id i B]
  refine .eqv (.refl _) (.of_same (.sample_bind _ _ _)) (.use (hides_tape id i) new (fun _ => .bind (.sample _) fun _ => calm_shut ..) fun t =>
    .step _ fun v => (ends_via (P := fun r => Taken r.2.2.2.2 id i) ?_ _).mono fun r q => .inr ⟨by rw [low]; exact q, rfl⟩)
  rw [tail]
  split
  · refine (Ends.map (E := fun r => Grows m.2.2 r.2.2.2) ((Ends.all (P := fun _ => True) _ fun _ => trivial).serve
      (I := fun l : Low Γ => Grows m.2.2 l.2) (fun y l h => ?_) (.refl _)) fun _ q => q.2).bind fun _ q => took.grows q
    exact ((Ends.all (P := fun _ => True) _ fun _ => trivial).serve link₀_grows h).map fun _ q => q.2
  · exact took
theorem spin_move (fair : W.Fair N) (x : Move (scheme N W)) (o : ¬ x.isOracle) (c) :
    Spins W (Spun c.shared) (hostBefore g n Qr x c) (hostAfter g n Qr x c) fun r U => U ⊆ Spun r.2.shared := by
  have same (y : Move (Streams.scheme N)) : Spins W (Spun c.shared) ((drawing n Qr y c).via (still g W)) ((drawing n Qr y c).via (still g W))
      fun r U => U ⊆ Spun r.2.shared := .calm (calm_still ..) ((ends_via (drawing_grows n Qr y c) _).mono fun _ m _ k => Taken.grows k m)
  rcases x with y | ⟨i, run, x⟩ | i | ⟨i, x⟩
  · exact (o rfl).elim
  · by_cases st : Starts (.step i run x : Move (Streams.scheme N))
    swap
    · have : hostBefore g n Qr (W := W) (.step i run x) c = hostAfter g n Qr (.step i run x) c := by
        rcases x with x | ⟨x, os⟩
        · rfl
        cases x
        case pool1 id S B => cases B <;> first | rfl | exact (st trivial).elim
        all_goals rfl
      rw [this]; exact same _
    obtain ⟨_, _, id, S, B, os, e⟩ := st.form
    cases e
    refine (Streams.Sim.ends (P := fun r => Grows c.shared r.2.shared) (post := fun r U => U = Spun c.shared ∨ Taken r.2.shared id i ∧
      U = insert (id, i) (Spun c.shared)) ?_ (ends_via (drawing_grows n Qr (.step i run (.inr (.pool1 id S (B + 1), os))) c) (still g W))).mono ?_
    · rw [hostBefore, hostAfter, drawing, via_ite]
      split
      swap
      · exact .pure (.inl rfl)
      have e (v) := (Common.via_map ..).trans (congrArg (stepped c i run (.inr (.pool1 id S (B + 1), os)) <$> ·)
        (rest_shut (W := W) g (values (B + 1) v) c.log.Corrupt i run (.inr (.pool1 id S (B + 1), os)) (c.state i) c.shared))
      rw [Common.via_bind, via_sample, funext e]
      simp only [← _root_.map_bind]
      exact .map (.map (spin_pool g fair (os := os) (S := S) (c.state i).1.1 ((c.state i).2, ((c.state i).1.2, none), c.shared)))
    · rintro r U ⟨grows, rfl | ⟨t, rfl⟩⟩
      · exact fun _ k => Taken.grows k grows
      · exact Set.insert_subset t fun _ k => Taken.grows k grows
  · exact .pure subset_rfl
  · exact same _
theorem near_tape (fair : W.Fair N) {V : α → Config (Streams.scheme N) → Taped W Prop} (calm : ∀ a c, Calm (V a c))
    (p : Prog (Move (scheme N W)) Move.Reply α) {q : ℕ} (hp : Law.Calls Move.isOracle p q) (c) :
    Near (V := fun _ : B32 × B32 × Party Γ.ρ => W.Tape) (fun _ => W.law) (·.2) ((2 : ℝ≥0∞) ^ 256)⁻¹ (Spun c.shared) q
      (p.serve (hostBefore g n Qr) c >>= fun r => V r.1 r.2) (p.serve (hostAfter g n Qr) c >>= fun r => V r.1 r.2) := by
  induction p generalizing q c with
  | ret a => exact (Near.calm (calm a c) fun a => .pure a).congr (congrArg _ (bind_pure (V a c)).symm) (congrArg _ (bind_pure (V a c)).symm)
  | draw l k ih => exact .draw l fun b hb => ih b (hp b hb) c
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    by_cases o : x.isOracle
    · rcases x with (y | z) | _ | _ | _ <;> try cases o
      · exact (ih _ (hp.2 _) c).mono subset_rfl (Nat.sub_le ..)
      · have l : 1 ≤ q := hp.1
        simp only [hostBefore, hostAfter, reading₆, bind_map_left]
        refine (Near.read (n := q - 1) z fun v => ?_).mono subset_rfl (Nat.sub_add_cancel l).le
        exact ih v (hp.2 v) c
    · exact spin_move g n Qr fair x o c q _ _ fun r S m => (ih r.1 (hp.2 _) r.2).mono m (Nat.sub_le ..)
/-- The host inside unspooled. -/
def answering₆ : (x : Move (scheme N W)) → Tab (fun _ : B32 × B32 × Party Γ.ρ => W.Tape) →
    Prog (Move (Streams.scheme N)) Move.Reply (x.Reply × Tab fun _ : B32 × B32 × Party Γ.ρ => W.Tape)
  | .oracle (.inl y), T => (·, T) <$> call (Q := Move (Streams.scheme N)) (.oracle y)
  | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample W.law) fun v => pure (v, T)
  | .step i run y, T => (·, T) <$> call (Q := Move (Streams.scheme N)) (.step i run y)
  | .ideal c y, T => (·, T) <$> call (Q := Move (Streams.scheme N)) (.ideal c y)
  | .corrupt _, T => pure (none, T)
theorem unspooled_eq (A : Adversary (scheme N W) α) (x) : unspooled A x = Prod.fst <$> (A x).serve answering₆ fun _ => none :=
  congrArg (Prod.fst <$> (A x).serve · _) (funext fun y => by rcases y with (y | z) | _ | _ | _ <;> rfl)
theorem tape_le (fair : W.Fair N) (C) {win : Goal (scheme N W) α} {win' : Goal (Streams.scheme N) α}
    (e : ∀ a c, (win a c).via (reading₆ g) = (win' a (lowered c)).via (still g W)) {A : Adversary (scheme N W) α} {q : ℕ}
    (hA : ∀ x, Law.Calls Move.isOracle (A x) q) : fixed g (aside (fun _ => W.law) ((model N W n Qr).game C win A)) True ≤
      fixed g (hybrid n Qr C win' (unspooled A)) True + q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have draw {β : Type} (l : PMF β) (f : β → Prog _ (Hashes₅ N) Prop) : fixed g (sample l >>= f) True = mean l fun b => fixed g (f b) True := by
    rw [KeyOnly.fixed_bind, fixed_sample, PMF.bind_apply, mean]
  have run := fixed_private (fun _ => W.law) g (H := drawing n Qr) (an := answering₆) (H' := hostAfter g n Qr) (fun x => by
    rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨i, x⟩
    · exact .inr ⟨_, fun _ => rfl, fun _ => rfl⟩
    · exact .inl ⟨z, fun v => v, fun T => by rw [answering₆]; congr!, fun _ => rfl⟩
    · exact .inr ⟨_, fun _ => rfl, fun _ => congrArg _ (serve_call ..).symm⟩
    · exact .inr ⟨pure none, fun _ => rfl, fun _ => rfl⟩
    · exact .inr ⟨_, fun _ => rfl, fun _ => congrArg _ (serve_call ..).symm⟩) win'
  rw [aside, fixed_aside (fun _ => W.law) g (h := reading₆ g) (fun _ => rfl) fun _ => rfl, ← val_eq_lazy]
  simp only [hybrid, Model.game, Model.play, onOracles, Common.via_bind, via_sample, Common.via_pure, _root_.map_bind, map_pure,
    LawfulMonad.bind_assoc, LawfulMonad.pure_bind, draw, val_sample, via_serve, unspooled_eq, run, e, ← mean_add_const]
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  refine .trans (le_of_eq (congrArg (fun p => Streams.val _ p _) ?_))
    (near_tape g n Qr fair (V := fun a c => (win' a c).via (still g W)) (fun _ _ => calm_still ..) _ (hA _) _).start
  rw [← bind_map_left (f := fun r : α × Config (scheme N W) => (r.1, lowered r.2)) (g := fun r => (win' r.1 r.2).via (still g W)),
    serve_abs lowered (before_abs g n Qr)]
  simp only [lowered, onStreams, List.map_map]; rfl
theorem calls_unspooled {o : Move (Streams.scheme N) → Bool} {o' : Move (scheme N W) → Bool} (h₁ : ∀ y, o (.oracle y) = o' (.oracle (.inl y)))
    (h₂ : ∀ i run x, o (.step i run x) = o' (.step i run x)) (h₃ : ∀ c x, o (.ideal c x) = o' (.ideal c x))
    {p : Prog (Move (scheme N W)) Move.Reply α} {m : ℕ} (hp : Law.Calls o' p m) (T) : Law.Calls o (Prod.fst <$> p.serve answering₆ T) m := by
  induction p generalizing m T with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) T
  | ask x k ih =>
    have next (r T) := Law.calls_mono (ih r (hp.2 r) T) (Nat.sub_le ..)
    rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · exact ⟨h₁ y ▸ hp.1, fun r => h₁ y ▸ ih r (hp.2 r) T⟩
    · simp only [Prog.serve, answering₆]
      rcases T z with _ | v
      · exact fun v _ => next v _
      · exact next v _
    · exact ⟨h₂ i run x ▸ hp.1, fun r => h₂ i run x ▸ ih r (hp.2 r) T⟩
    · exact next none T
    · exact ⟨h₃ c x ▸ hp.1, fun r => h₃ c x ▸ ih r (hp.2 r) T⟩

theorem fresh : Fresh := fun Γ P N W C n Qr A fair fair' hA => by
  have counts (x) : Law.Calls Move.isOracle (unspooled A x) n.q ∧ Law.Calls (!·.isOracle) (unspooled A x) n.qM := by
    rw [unspooled_eq]
    exact ⟨calls_unspooled (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (hA x).1 _,
      calls_unspooled (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (hA x).2 _⟩
  refine ⟨?_, (Streams.fresh Γ P N C n Qr _ fair counts).2⟩
  have env : (world₃ Γ).env = .random (OnEngine.glaze Γ).ν :=
    congrArg Env.random (funext fun | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr _)) | .inr (.inr _) => rfl)
  have split₆ (p : Prog _ _ Prop) : (Env.random (oracles N W)).Pr p = (Env.random (Streams.oracles N)).Pr (aside (fun _ => W.law) p) := by
    rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ExpandA.Swap.lazy_aside]
    exact congrArg (fun ν => (lazy ν p (fun _ => none) True).toReal) (funext fun | .inl _ | .inr _ => rfl)
  have split₅ (p : Prog _ _ Prop) : (Env.random (Streams.oracles N)).Pr p = (Env.random (OnEngine.glaze Γ).ν).Pr (aside (law N) p) := by
    rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ExpandA.Swap.lazy_aside]
    exact congrArg (fun ν => (lazy ν p (fun _ => none) True).toReal) (funext fun | .inl _ | .inr _ => rfl)
  have real {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ b + n.q * ((2 : ℝ≥0∞) ^ 256)⁻¹) : a.toReal ≤ b.toReal + n.q / 2 ^ 256 :=
    (toReal_le_add hb (by finiteness) h).trans_eq (by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv])
  have one := Argument.Host.random_le (Streams.oracles N) _ _ (by positivity) fun g _ => real (PMF.apply_ne_top _ _)
    (tape_le g n Qr fair' C (win := (model N W n Qr).unapproved 0) (win' := (Streams.model N n Qr).unapproved 0) (fun f c => by
      simp only [Model.unapproved, Model.forged, Model.valid, Common.via_bind, Common.via_pure, onOracles, via_via, Common.via_call,
        protects_eq, new_eq]
      rfl) fun x => (hA x).1)
  have two := Argument.Host.random_le (OnEngine.glaze Γ).ν _ _ (by positivity) fun g _ => real (PMF.apply_ne_top _ _)
    (hybrid_le g n Qr fair C (win := (Streams.model N n Qr).unapproved 0) (win' := (P.draws.model n.Qa n.Qs Qr).unapproved 0) (fun f c => by
      simp only [Model.unapproved, Model.forged, Model.valid, Common.via_bind, Common.via_pure, onOracles, via_via, Common.via_call,
        Streams.protects_eq, Streams.new_eq]
      rfl) fun x => (counts x).1)
  rw [← split₅] at two
  rw [← split₆] at one
  have flat {a b c e : ℝ} (h : a ≤ b + e / 2 ^ 256) (k : b ≤ c + e / 2 ^ 256) : a ≤ c + 2 * e / 2 ^ 256 := by rw [mul_div_assoc]; linarith
  rw [Draws.advantage, env]
  exact flat one two

end Glaze.Game.Spools
