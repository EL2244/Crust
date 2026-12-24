import Glaze.Finer.Game.Proof.Generated.PlantCommitsCore
-- A copy of `Glaze.Game.Proof.Generated.PlantCommitsCode` for cells of 11 bits and more signers.
/-! # Uniform commitments: the code of the levels 1 and 2 -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Committing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing (leaves_bind leaves_all leaves_map leaves_mono leaves_serve serve_only machine_of Due counted coinsOf)
open Writing.Plain (calls_across)
variable {ρ : Row} {Γ : Setting} {R : ℕ} {α β : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}

/-! ## The points for coins and commitments -/
abbrev Table₅ (ρ : Row) := Tab (Ora₅.Ans (ρ := ρ))
def own : Ora₅ ρ → Bool | .coin .. | .commit .. => true | _ => false
def look (T : Table₅ ρ) : Spots ρ | ((i, none), c) => T (.coin i c) | ((i, some (t, x)), s) => T (.commit i t x s)
def mix (S : Spots ρ) (T : Table₅ ρ) : Table₅ ρ | .coin i c => S ((i, none), c) | .commit i t x s => S ((i, some (t, x)), s) | z => T z
section
variable (S S' : Spots ρ) (T : Table₅ ρ)
theorem look_mix : look (mix S T) = S := funext fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl
theorem mix_mix : mix S (mix S' T) = mix S T := funext fun z => by cases z <;> rfl
theorem mix_look : mix (look T) T = T := funext fun z => by cases z <;> rfl
theorem mix_other {z} (h : ¬ own z) : mix S T z = T z := by cases z <;> first | rfl | exact (h rfl).elim
theorem mix_update {z} (h : ¬ own z) (a) : mix S (update T z a) = update (mix S T) z a := funext fun w => by
  by_cases e : w = z
  · subst e; rw [mix_other _ _ h, update_self, update_self]
  · rw [update_of_ne e]; cases w <;> first | rfl | exact update_of_ne e ..
theorem look_update {z} (h : ¬ own z) (a) : look (update T z a) = look T := funext fun ⟨⟨_, x⟩, _⟩ => by
  cases x <;> simp only [look] <;> refine update_of_ne ?_ .. <;> rintro rfl <;> exact h rfl
theorem update_coin (i c a) : update T (.coin i c) a = mix (update (look T) ((i, none), c) a) T := funext fun w => by
  by_cases e : w = .coin i c
  · subst e; simp only [mix, update_self]
  · rw [update_of_ne e]
    cases w <;> first | rfl | (simp only [mix]; rw [update_of_ne (by intro x; cases x <;> exact e rfl)]; rfl)
theorem update_commit (i t x s a) : update T (.commit i t x s) a = mix (update (look T) ((i, some (t, x)), s) a) T := funext fun w => by
  by_cases e : w = .commit i t x s
  · subst e; simp only [mix, update_self]
  · rw [update_of_ne e]
    cases w <;> first | rfl | (simp only [mix]; rw [update_of_ne (by intro x; cases x <;> exact e rfl)]; rfl)
end
def core (u : Mach Γ R) : Core Γ.ρ := ⟨u.tosses, u.sent, u.owner, u.opened, u.made, u.shown, fun p => (u.secrets p).part, look u.table⟩
def hide (ω : Strings ρ) (p : Party ρ × ℕ) (s : Secrets ρ) : Secrets ρ := { s with coin := ω (.coin p), fresh := ω (.fresh p) }
/-- The state of level 1 for the state `u` of level 2, the strings `ω` and the values `T`. -/
def lower (u : Mach Γ R) (ω : Strings Γ.ρ) (T : Spots Γ.ρ) : Mach Γ R :=
  { u with table := mix T u.table, secrets := fun p => hide ω p (u.secrets p) }
def write (m : Mach Γ R) (p : Head Γ.ρ × B32) (d : Dig) : Mach Γ R := { m with table := mix (update (look m.table) p (some d)) m.table }
def spot (p : Head Γ.ρ × B32) (m : Mach Γ R) : OnHash Γ (Dig × Mach Γ R) :=
  (look m.table p).elim ((fun d => (d, write m p d)) <$> sample (Common.unif Dig)) fun d => pure (d, m)
variable (u m : Mach Γ R) (ω : Strings Γ.ρ) (T : Spots Γ.ρ) (i : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) (t : Trail Γ.ρ)
theorem read_coin (c) : m.read (.coin i c) = spot ((i, none), c) m := by simp only [Mach.read, update_coin]; rfl
theorem read_commit (x s) : m.read (.commit i t x s) = spot ((i, some (t, x)), s) m := by simp only [Mach.read, update_commit]; rfl
theorem write_lower (p d) : write (lower u ω T) p d = lower u ω (update T p (some d)) := by simp only [write, lower, look_mix, mix_mix]
theorem lower_write (p d) : lower (write u p d) ω T = lower u ω T := by simp only [write, lower, mix_mix]
theorem core_write (p d) : core (write u p d) = { core u with pub := update (core u).pub p (some d) } := by simp only [write, core, look_mix]
theorem hide_update (p s) : (fun p' => hide ω p' (update u.secrets p s p')) = update (lower u ω T).secrets p (hide ω p s) :=
  funext fun p' => by by_cases e : p' = p <;> simp [e, lower]
theorem part_update (p s) : (fun p' => (update u.secrets p s p').part) = update (core u).part p s.part :=
  funext fun p' => by by_cases e : p' = p <;> simp [e, core]

/-! ## Calls that are answered alike -/
/-- The state in a result, at level 1. -/
def down (r : β × Mach Γ R) : β × Mach Γ R := (r.1, lower r.2 ω T)
theorem read_lower {z} (h : ¬ own z) : (lower u ω T).read z = down ω T <$> u.read z := by
  unfold Mach.read
  rw [show (lower u ω T).table z = u.table z from mix_other _ _ h]
  cases u.table z
  · simp only [Option.elim_none, Functor.map_map, down, lower, mix_update _ _ h]
  · rfl
theorem read_core {z} (h : ¬ own z) : Leaves (fun r => core r.2 = core u) (u.read z) := by
  unfold Mach.read
  cases u.table z
  · intro a; show core _ = _; simp only [core, look_update _ h]
  · exact rfl
theorem ask_lower (c x) : (lower u ω T).ask C c x = down ω T <$> u.ask C c x := by simp only [Mach.ask, Functor.map_map]; rfl
theorem any (p : OnHash Γ α) {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun a _ => h a
def mine : (Hash₃ Γ ⊕ Ora₅ Γ.ρ) ⊕ Ask₅ Γ → Bool | .inl (.inr z) => own z | _ => false
theorem low_read {k} (hk : ¬ 3 ≤ k) {z} (h : ¬ own z) : low C k i v (.inl (.inr z)) m = m.read z := by
  cases z <;> first | exact (h rfl).elim | rfl | simp only [low, hk, false_and, if_false]
theorem low_one (y) (h : ¬ mine y) : low C 1 i v y m = low C 2 i v y m := by
  rcases y with (z | z) | x
  · rfl
  · exact (low_read _ _ _ (by decide) h).trans (low_read _ _ _ (by decide) h).symm
  · rfl
theorem low_lower (y) : (fun r => (r.1, lower r.2 ω T)) <$> low C 2 i v y u = low C 2 i v y (lower u ω T) := by
  rcases y with (z | z) | x
  · rfl
  · by_cases h : own z
    · cases z <;> first | rfl | cases h
    · rw [low_read _ _ _ (by decide) h, low_read _ _ _ (by decide) h]; exact (read_lower _ _ _ h).symm
  · exact (ask_lower ..).symm
theorem low_core (k : Core Γ.ρ) (y u) (e : core u = k) : Leaves (fun r => core r.2 = k) (low (R := R) C 2 i v y u) := by
  subst e
  rcases y with (z | z) | x
  · exact any _ fun _ => rfl
  · by_cases h : own z
    · cases z <;> first | exact fun _ => rfl | cases h
    · rw [low_read _ _ _ (by decide) h]; exact read_core _ h
  · exact any _ fun _ => rfl
theorem serve_lower {c : Calls₅ Γ α} (h : c.Calls mine 0) : c.serve (low C 1 i v) (lower u ω T) = down ω T <$> c.serve (low C 2 i v) u := by
  rw [serve_only (fun y s e => low_one s i v y e) h]
  exact (serve_abs (lower · ω T) (fun y s => low_lower s ω T i v y) ..).symm
theorem serve_core (c : Calls₅ Γ α) : Leaves (fun r => core r.2 = core u) (c.serve (low C 2 i v) u) :=
  leaves_mono (leaves_serve (low_core i v _) (leaves_all (P := fun _ => True) _ fun _ => trivial) rfl) fun _ r => r.2
/-- The operations that run the party's code and read no coin or commitment. -/
def Flat : Op₅ Γ → Prop | .ora _ | .toss | .coin _ | .commit .. | .open _ => False | _ => True
theorem quiet (x : Op₅ Γ) (h : Flat x) (s) : (operate₅ test i run x s).Calls mine 0 := by
  have ask (x : Ask₅ Γ) : (ask₅ x).Calls mine 0 := .call_zero rfl 0
  cases x with
  | ora | toss | coin | commit | «open» => exact h.elim
  | sign | check => exact .map (ask _)
  | deal v => exact .sample_bind fun x => .bind (b := 0) (calls_across fun _ => .ite (ask _) (.pure ..)) fun _ => .pure ..
  | digests v =>
    refine .bind (b := 0) (calls_across fun _ => .ite (.pure ..) (ask _)) fun seeds => .ite (.map (calls_across fun U => ?_)) (.pure ..)
    cases seeds U
    exacts [.pure .., .call_zero rfl 0]
  | test | load => exact .pure ..
  | session x y =>
    simp only [operate₅]
    cases s.2 x
    · exact .pure ..
    · refine .map (Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun z => ?_) (.none _ 0))
      cases z
      exacts [.call_zero rfl _, ask _]
theorem unhide (x : Op₅ Γ) (h : Flat x) (p) (s : Secrets Γ.ρ) (L) : operate₅ test i run x (hide ω p s, L) =
    (fun r => (r.1, hide ω p r.2.1, r.2.2)) <$> operate₅ test i run x (s, L) := by
  cases x with
  | ora | toss | coin | commit | «open» => exact h.elim
  | sign | check | test | load => rfl
  | deal v => simp only [operate₅, _root_.map_bind, map_pure]
  | digests v =>
    simp only [operate₅, _root_.map_bind]
    refine congrArg _ (funext fun seeds => ?_)
    split
    · simp only [Functor.map_map]; rfl
    · rfl
  | session x y =>
    simp only [operate₅]
    cases L x
    · rfl
    · simp only [Option.elim_some, Functor.map_map]
theorem same_part (x : Op₅ Γ) (h : Flat x) (s L) : Leaves (fun r => r.2.1.part = s.part) (operate₅ test i run x (s, L)) := by
  have any {α : Type} (p : Calls₅ Γ α) : Leaves (fun _ => True) p := leaves_all _ fun _ => trivial
  cases x with
  | ora | toss | coin | commit | «open» => exact h.elim
  | sign | check => exact leaves_map (any _) fun _ _ => rfl
  | deal v => exact leaves_bind (any _) fun _ _ => leaves_bind (any _) fun _ _ => rfl
  | digests v =>
    refine leaves_bind (any _) fun seeds _ => ?_
    split
    · exact leaves_map (any _) fun d _ => rfl
    · exact rfl
  | test | load => exact rfl
  | session x y =>
    simp only [operate₅]
    cases L x
    · exact rfl
    · exact leaves_map (any _) fun _ _ => rfl
theorem byCode_lower (x : Op₅ Γ) (h : Flat x) : byCode test C 1 i run v x (lower u ω T) = down ω T <$> byCode test C 2 i run v x u := by
  rw [byCode, byCode]
  refine (congrArg (fun p => _ <$> Prog.serve _ p _) (unhide ω i run x h (i, run) (u.secrets (i, run)) (u.keys i))).trans ?_
  rw [serve_map, serve_lower u ω T i v (quiet i run x h _)]
  simp only [Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => Prod.ext rfl ?_)
  simp only [down, ← hide_update r.2 ω T]; rfl
theorem byCode_core (x : Op₅ Γ) (h : Flat x) : Leaves (fun r => core r.2 = core u) (byCode test C 2 i run v x u) := by
  refine leaves_map (leaves_serve (low_core i v _) (same_part i run x h _ _) rfl) fun r ⟨a, b⟩ => ?_
  rw [← b]
  refine Core.ext rfl rfl rfl rfl rfl rfl ((part_update ..).trans ?_) rfl
  rw [a, b]; exact update_eq_self ..
theorem allows_lower (y) : (lower u ω T).Allows C n Qr R₀ y ↔ u.Allows C n Qr R₀ y := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl
theorem after_lower (y a) : (lower u ω T).after y a = lower (u.after y a) ω T := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals first | rfl | (simp only [Mach.after]; split <;> rfl) | (cases a <;> rfl)
/-- The calls that touch no coin or commitment. -/
def Even : Inner Γ → Prop | .ora z => ¬ own z | .act _ _ x => Flat x ∨ ∃ z, x = .ora z ∧ ¬ own z | _ => True
/-- What such a call does to the notes. -/
def moved (k : Core Γ.ρ) : Inner Γ → Core Γ.ρ | .act i run (.deal v) => k.deal i run v | _ => k
theorem answer_flat (k X) {x : Op₅ Γ} (h : Flat x) :
    answer test C k X (.act i run x) (m.before C (.act i run x)) = byCode test C k i run (fun _ => {}) x m := by
  cases x <;> first | exact h.elim | rfl
variable {u} in
theorem machine_lower (X : Fin R → Full Γ) (y) (h : Even y) (a : u.Allows C n Qr R₀ y) :
    machine test C n Qr R₀ 1 X y (lower u ω T) = down ω T <$> machine test C n Qr R₀ 2 X y u := by
  have e : answer test C 1 X y ((lower u ω T).before C y) = down ω T <$> answer test C 2 X y (u.before C y) := by
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
    · rfl
    · exact read_lower _ _ _ h
    · exact ask_lower ..
    · rcases h with h | ⟨z, rfl, h⟩
      · rw [answer_flat _ _ _ _ _ h, answer_flat _ _ _ _ _ h]; exact byCode_lower _ _ _ _ _ _ _ h
      · exact read_lower _ _ _ h
  rw [machine_of test a, machine_of test ((allows_lower u ω T y).2 a), e]
  simp only [Functor.map_map, down, after_lower]
variable {u} in
theorem machine_core (X : Fin R → Full Γ) (y) (h : Even y) (a : u.Allows C n Qr R₀ y) :
    Leaves (fun r => core r.2 = moved (core u) y) (machine test C n Qr R₀ 2 X y u) := by
  have e : Leaves (fun r => core r.2 = core u) (answer test C 2 X y (u.before C y)) := by
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
    · exact any _ fun _ => rfl
    · exact read_core _ h
    · exact any _ fun _ => rfl
    · rcases h with h | ⟨z, rfl, h⟩
      · rw [answer_flat _ _ _ _ _ h]; exact byCode_core _ _ _ _ _ h
      · exact read_core _ h
  rw [machine_of test a]
  refine leaves_map e fun ⟨b, m⟩ e => ?_
  rw [← e]
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  rcases h with h | ⟨z, rfl, h⟩
  · cases x
    all_goals first | exact h.elim | rfl | (simp only [Mach.after]; split <;> rfl) | (cases b <;> rfl)
  · rfl

/-! ## The calls that draw a string -/
/-- The state after a run starts. -/
def started (L : Loaded Γ) (c : B32) (d : Dig) (m : Mach Γ R) : Mach Γ R :=
  Mach.after { m with secrets := update m.secrets (i, run) { coin := c }, keys := update m.keys i L } (.act i run .toss) d
variable {m} in
theorem machine_toss (k X) (a : m.Allows C n Qr R₀ (.act i run .toss)) : machine test C n Qr R₀ k X (.act i run .toss) m =
    sample (Common.unif B32) >>= fun c => (fun r => (r.1, started i run (m.keys i) c r.1 r.2)) <$>
      low C k i (fun _ => {}) (.inl (.inr (.coin i c))) m := by
  rw [machine_of test a]
  simp only [answer, byCode, operate₅, serve_seq, serve_sample, serve_map, ora₅, serve_call, _root_.bind_map_left, _root_.map_bind, Functor.map_map]
  rfl
theorem started_lower (L c c' d) : started i run L c d (lower u ω T) =
    lower (started i run L c' d u) (update (update ω (.fresh (i, run)) 0) (.coin (i, run)) c) T := by
  have : update (lower u ω T).secrets (i, run) { coin := c } = fun p =>
      hide (update (update ω (.fresh (i, run)) 0) (.coin (i, run)) c) p (update u.secrets (i, run) { coin := c' } p) :=
    funext fun p => by by_cases e : p = (i, run) <;> simp [e, lower, hide]
  simp only [started, this]; rfl
theorem core_started (L c d) : core (started i run L c d u) = (core u).toss i run d :=
  Core.ext rfl rfl rfl rfl rfl rfl (part_update ..) rfl
abbrev Prep (Γ : Setting) := Deal Γ.ρ × (Party Γ.ρ → B32) × Part
/-- The code of a commitment up to its fresh string. -/
def prep (salt : Dig) (A : Mat) (seeds : SeedList Γ.ρ) : Calls₅ Γ (Prep Γ) := do
  let p ← across fun U => (seeds U).elim (pure 0) fun x => ora₅ (.piece x salt U)
  let e ← across fun G => if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do
    (∑ U with Disjoint U.1 G, p U + ·) <$> ora₅ (.noise (← ora₅ (.noiseKey G (among seeds G))) salt G)
  let pair ← each _ fun l => ora₅ (.pairKey (min i l) (max i l) (among seeds {i, l}) salt)
  let ψ ← sample (ownNoise Γ.ρ); let σ := ∑ U with Deals i U, p U
  let r ← forMembers (univ.erase i) 0 fun l => ask₅ (.mask (t.step 1) l)
  pure (⟨p, e⟩, pair, trim Γ.ρ ((modPair (σ + ψ), image A σ) + signed univ i r))
theorem prep_quiet (salt A seeds) : (prep i t salt A seeds).Calls mine 0 := by
  refine .bind (b := 0) (calls_across fun U => ?_) fun p => .bind (b := 0) (calls_across fun G => .ite (.pure ..)
    (.bind (b := 0) (.call_zero rfl 0) fun _ => .map (.call_zero rfl 0))) fun e => .bind (a := 0) (b := 0) ?_ fun pair =>
    .sample_bind fun ψ => .bind (a := 0) (b := 0) ?_ fun _ => .pure ..
  · cases seeds U
    exacts [.pure .., .call_zero rfl 0]
  · exact (Prog.Calls.each (a := 0) fun _ => by exact .call_zero rfl 0).mono (by simp)
  · exact (Prog.Calls.each (a := 0) fun _ => by exact .ite (.call_zero rfl 0) (.pure ..)).mono (by simp)
variable (C) in
/-- The call that commits, up to the fresh string. -/
def front (k : ℕ) (salt : Dig) (A : Mat) (m : Mach Γ R) : OnHash Γ ((Prep Γ × Secrets Γ.ρ × Loaded Γ) × Mach Γ R) :=
  m.read (.salt (t.step 1) (m.coins (t.step 1))) >>= fun r => r.2.read (.matrix r.1.2) >>= fun r' =>
    let m' := { r'.2 with seed := update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) }.halt (salt ≠ r.1.1 ∨ A ≠ r'.1)
    (fun x => ((x.1, m'.secrets (i, run), m'.keys i), x.2)) <$>
      (prep i t salt A (m'.secrets (i, run)).seeds).serve (low C k i (t.step 1)) m'
/-- The state after a run commits. -/
def sealed (y : Prep Γ × Secrets Γ.ρ × Loaded Γ) (fresh : B32) (d : Dig) (m : Mach Γ R) : Mach Γ R :=
  { m with
    secrets := update m.secrets (i, run) { y.2.1 with key := y.1.1, pair := y.1.2.1, part := y.1.2.2, fresh }
    keys := update m.keys i y.2.2, made := update m.made (t.step 1, i) (some (t, d)) }
variable {m} in
theorem machine_commit {k} (hk : ¬ 4 ≤ k) (X salt A) (a : m.Allows C n Qr R₀ (.act i run (.commit t salt A))) :
    machine test C n Qr R₀ k X (.act i run (.commit t salt A)) m = front C i run t k salt A m >>= fun y =>
      sample (Common.unif B32) >>= fun s => (fun r => (r.1, sealed i run t y.1 s r.1 r.2)) <$>
        low C k i (t.step 1) (.inl (.inr (.commit i t y.1.1.2.2 s))) y.2 := by
  have e (s) : operate₅ test i run (.commit t salt A) s = prep i t salt A s.1.seeds >>= fun y => sample (Common.unif B32) >>= fun fresh =>
      (·, { s.1 with key := y.1, pair := y.2.1, part := y.2.2, fresh }, s.2) <$> ora₅ (.commit i t y.2.2 fresh) := by
    simp only [operate₅, prep, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [machine_of test a]
  simp only [answer, if_neg hk, byCode, e, front, serve_seq, serve_sample, serve_map, ora₅, serve_call, _root_.bind_map_left, _root_.map_bind,
    Functor.map_map, LawfulMonad.bind_assoc]
  rfl
theorem front_lower (salt A) : front C i run t 1 salt A (lower u ω T) =
    (fun r => ((r.1.1, hide ω (i, run) r.1.2.1, r.1.2.2), lower r.2 ω T)) <$> front C i run t 2 salt A u := by
  simp only [front, read_lower _ ω T (z := .salt ..) (by simp [own]), read_lower _ ω T (z := .matrix _) (by simp [own]), down,
    _root_.bind_map_left, _root_.map_bind, Functor.map_map]
  refine congrArg _ (funext fun r => congrArg _ (funext fun r' => ?_))
  refine (congrArg (_ <$> ·) (serve_lower ({ r'.2 with seed := update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) }.halt (salt ≠ r.1.1 ∨ A ≠ r'.1))
    ω T i _ (prep_quiet ..))).trans ?_
  rw [Functor.map_map]; rfl
theorem front_core (salt A) : Leaves (fun r => core r.2 = core u) (front C i run t 2 salt A u) :=
  leaves_bind (read_core _ (by simp [own])) fun _ a => leaves_bind (read_core _ (by simp [own])) fun _ b =>
    leaves_map (serve_core ..) fun _ c => c.trans (b.trans a)
theorem sealed_lower (y : Prep Γ) (s L c c' d) : sealed i run t (y, hide ω (i, run) s, L) c d (lower u ω T) =
    lower (sealed i run t (y, s, L) c' d u) (update ω (.fresh (i, run)) c) T := by
  have : update (lower u ω T).secrets (i, run) { hide ω (i, run) s with key := y.1, pair := y.2.1, part := y.2.2, fresh := c } = fun p =>
      hide (update ω (.fresh (i, run)) c) p (update u.secrets (i, run) { s with key := y.1, pair := y.2.1, part := y.2.2, fresh := c' } p) :=
    funext fun p => by by_cases e : p = (i, run) <;> simp [e, lower, hide]
  simp only [sealed, this]; rfl
theorem core_sealed (y c d) : core (sealed i run t y c d u) = (core u).commit i run t y.1.2.2 d :=
  Core.ext rfl rfl rfl rfl rfl rfl (part_update ..) rfl

/-! ## The calls that show a string -/
variable (C) in
def numbered (m : Mach Γ R) : Mach Γ R := if h : Due C m v then counted m v ⟨m.count, h.2.2⟩ else m
theorem numbering_eq {k} (hk : ¬ 4 ≤ k) (X) : numbering C k X v m = pure (numbered C v m) := by
  unfold numbered
  by_cases h : Due C m v
  · rw [dif_pos h]; exact (dif_pos h).trans (if_neg hk)
  · rw [dif_neg h]; exact dif_neg h
def opening (c : B32) : Mach Γ R := { m with opened := update m.opened v (update (m.opened v) i (some (c, (m.secrets (i, run)).seeds))) }
variable {m} in
theorem coin_low (X) (a : m.Allows C n Qr R₀ (.act i run (.coin v))) : machine test C n Qr R₀ 1 X (.act i run (.coin v)) m =
    pure ((m.secrets (i, run)).coin, numbered C v (opening m i run v (m.secrets (i, run)).coin)) := by
  rw [machine_of test a]
  simp only [answer, Nat.reduceLeDiff, if_false, LawfulMonad.pure_bind, numbering_eq _ _ (k := 1) (by decide)]; rfl
variable {m} in
theorem coin_high (X) (a : m.Allows C n Qr R₀ (.act i run (.coin v))) : machine test C n Qr R₀ 2 X (.act i run (.coin v)) m =
    (fun c => (c, numbered C v (opening (write m ((i, none), c) (v i).digest) i run v c))) <$> sample (Common.unif B32) := by
  rw [machine_of test a]
  simp only [answer, le_refl, if_true, numbering_eq _ _ (k := 2) (by decide), update_coin]; rfl
/-- The two tables agree at the points of the corrupt parties. -/
def Alike (C : Finset (Party Γ.ρ)) (u : Mach Γ R) (T : Spots Γ.ρ) : Prop := ∀ l ∈ C, ∀ x c, T ((l, x), c) = look u.table ((l, x), c)
variable {u T}
theorem numbered_lower (h : Alike C u T) : numbered C v (lower u ω T) = lower (numbered C v u) ω T := by
  unfold numbered
  by_cases d : Due C u v
  · have : coinsOf (lower u ω T) v = coinsOf u v := funext fun l => by
      unfold coinsOf
      rcases e : u.opened v l with _ | x
      · have this (c) : (lower u ω T).table (.coin l c) = u.table (.coin l c) := h l (by_contra fun b => d.1 l b e) none c
        simp only [show (lower u ω T).opened v l = none from e, this]
      · rw [show (lower u ω T).opened v l = some x from e]; rfl
    rw [dif_pos d, dif_pos (show Due C (lower u ω T) v from d), counted, this]; rfl
  · rw [dif_neg d, dif_neg (show ¬ Due C (lower u ω T) v from d)]
theorem before_lower (h : Alike C u T) : (lower u ω T).before C (.act i run (.open t)) = lower (u.before C (.act i run (.open t))) ω T := by
  have : ∑ l ∈ C, (anyOf fun x : Part × B32 => (lower u ω T).table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0 (trim Γ.ρ ·.1) =
      ∑ l ∈ C, (anyOf fun x : Part × B32 => u.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0 (trim Γ.ρ ·.1) :=
    sum_congr rfl fun l hl => by
      have this (x s) : (lower u ω T).table (.commit l (t.take 4) x s) = u.table (.commit l (t.take 4) x s) := h l hl (some (_, x)) s
      simp only [this]
  simp only [Mach.before, this]; rfl
variable (u)
theorem core_numbered : core (numbered C v u) = core u := by unfold numbered; split <;> rfl
variable {m} in
theorem open_low (X) (a : m.Allows C n Qr R₀ (.act i run (.open t))) : machine test C n Qr R₀ 1 X (.act i run (.open t)) m =
    let x := ((m.secrets (i, run)).part, (m.secrets (i, run)).fresh)
    pure (x, (m.before C (.act i run (.open t))).after (.act i run (.open t)) x) := by
  rw [machine_of test a]
  simp only [answer, Nat.reduceLeDiff, if_false, LawfulMonad.pure_bind]; rfl
variable {m} in
theorem open_high (X) (a : m.Allows C n Qr R₀ (.act i run (.open t))) : machine test C n Qr R₀ 2 X (.act i run (.open t)) m =
    (fun s => let x := ((m.secrets (i, run)).part, s)
      (x, (write (m.before C (.act i run (.open t))) ((i, some (t.take 4, x.1)), s) (t.step 5 i).digest).after (.act i run (.open t)) x)) <$>
      sample (Common.unif B32) := by
  rw [machine_of test a]
  simp only [answer, Nat.reduceLeDiff, if_false, le_refl, if_true, LawfulMonad.pure_bind, update_commit]; rfl

/-! ## A stop stays -/
variable {m} in
theorem machine_stop (X y) (hm : m.stop ∨ ¬ m.Allows C n Qr R₀ y) : Leaves (fun r => r.2.stop) (machine test C n Qr R₀ 1 X y m) := by
  have before : ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y).stop := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact hm
    cases x <;> exact hm
  have e (m : Mach Γ R) (h : m.stop) : Leaves (fun r => r.2.stop) (answer test C 1 X y m) := by
    clear before hm
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
    · exact any _ fun _ => h
    · exact Writing.Stays.read h _
    · exact any _ fun _ => h
    cases x with
    | ora z => exact Writing.Stays.read h _
    | coin v =>
      simp only [answer, Nat.reduceLeDiff, if_false, LawfulMonad.pure_bind, numbering_eq _ _ (k := 1) (by decide), numbered]
      split <;> exact h
    | commit t salt A =>
      simp only [answer, Nat.reduceLeDiff, if_false]
      exact leaves_bind (Writing.Stays.read h _) fun r a => leaves_bind (Writing.Stays.read a _) fun r' b =>
        Writing.Stays.byCode (by exact Or.inl b) 1 i run (t.step 1) (.commit t salt A)
    | «open» t => simp only [answer, Nat.reduceLeDiff, if_false, LawfulMonad.pure_bind]; exact h
    | sign x => exact Writing.Stays.byCode h 1 i run _ (.sign x)
    | check l x => exact Writing.Stays.byCode h 1 i run _ (.check l x)
    | deal v => exact Writing.Stays.byCode h 1 i run _ (.deal v)
    | digests v => exact Writing.Stays.byCode h 1 i run _ (.digests v)
    | test x => exact Writing.Stays.byCode h 1 i run _ (.test x)
    | load x => exact Writing.Stays.byCode h 1 i run _ (.load x)
    | session x y => exact Writing.Stays.byCode h 1 i run _ (.session x y)
    | toss => exact Writing.Stays.byCode h 1 i run _ .toss
  refine leaves_map (e _ before) fun r s => ?_
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact s
  cases x with
  | digests => simp only [Mach.after]; split <;> exact s
  | test => simp only [Mach.after]; split <;> exact s
  | session => obtain ⟨_ | a, m⟩ := r <;> exact s
  | _ => exact s
variable {m} in
theorem run_stop (X) (D : Prog (Inner Γ) Inner.Ans α) (h : m.stop) : Leaves (fun r => r.2.stop) (D.serve (machine test C n Qr R₀ 1 X) m) :=
  leaves_mono (leaves_serve (I := fun m : Mach Γ R => m.stop) (fun y _ s => machine_stop X y (.inl s))
    (leaves_all (P := fun _ => True) _ fun _ => trivial) h) fun _ r => r.2

end Glaze.Game.Generated.Plant.Committing
