import Adaptive.ControlsB
import Adaptive.GuessEnd
/-! Controls: without adaptive corruption, each game is its static game; joins are tested; more plays on the game of the KEM. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical Guess LazyTools
open E2E (Y upd bytesOf unifT)
open E2E.AK
variable {Q σ C X τ F ρ : Type} {W : Num → Com} {w : World σ} {cmd : C → Option (Cmd Q)} {st : St Q σ C τ}

/-- An adversary of a static game with commands C. -/
def raised : Prog C Ans F → Prog (Adaptive C) (Ans ⊕ Loot σ) F
  | .ret o => .ret o
  | .ask c k => .ask (.base c) fun a => match a with | .inl a => raised (k a) | _ => Prog.fail
  | .coin d k => .coin d fun b => raised (k b)
structure Even (cmd : C → Option (Cmd Q)) (st : St Q σ C τ) (W : Num → Com) : Prop where
  keeps : ∀ s c, Owned W s.1 → Rets (fun r => Owned W r.2.1) (st W s c)
  idle : ∀ s c, Owned W s.1 → (¬ ∀ p ∈ (cmd c).bind s.1.actor, Honest W p) → st W s c = .ret (.seen [], s)
/-- **Without corruption, adaptive cmd st is the game st W.** -/
theorem raised_case (h : Even cmd st W) (o : Step ρ Q Y) {fin : F × State σ τ → Prog Q Y Bool} {fin' : F × World σ × τ → Prog Q Y Bool}
    (e : ∀ a s, Owned W s.1 → fin (a, W, s) = fin' (a, s)) (A : Prog C Ans F) : ∀ s x, Owned W s.1 →
    ((((raised A).via (adaptive cmd st) (W, s)).bind fin).run o x).Pr (·.1) = (((A.via (st W) s).bind fin').run o x).Pr (·.1) := by
  unfold Pr
  induction A with
  | ret a => intro s x k; simp only [raised, Prog.via, Prog.bind, e a s k]
  | coin d k ih => intro s x z; simp only [raised, Prog.via, Prog.bind, Prog.run, E_bind]; exact E_congr _ fun b => ih b s x z
  | ask c k ih =>
    intro s x z
    rw [raised, Prog.via, Prog.via, Orc.bind_bind, Orc.bind_bind, adaptive]
    split
    · rw [Orc.map_bind', Prog.E_run_bind, Prog.E_run_bind]
      exact bind_rets (β := Unit) o (h.keeps s c z) (fun r u => ih r.1.1 r.1.2 r.2 u) x
    · next n => rw [h.idle s c z n]; exact ih _ s x z
theorem owned_start : Owned W (start σ) := ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
theorem step_idle (m : Machine Q σ) (h : Owned W w) {c : Cmd Q} (n : ¬ ∀ p ∈ w.actor c, Honest W p) : step m W w c = .ret (.seen [], w) := by
  have b := late_base m h c
  simp only [stepA, adaptive, Option.bind_some, if_neg n] at b
  generalize step m W w c = T at b
  cases T <;> simp [Prog.map, Prog.bind] at b
  rw [b.1, b.2]
theorem owns (h : Owned W w) (j : Nat) : ∀ p ∈ w.procs[j]?.map (·.who), Honest W p := fun p z => by
  obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 z; exact h.2 P (List.mem_of_getElem? a)
theorem even0 (m : Machine Q σ) : Even some (step0 m) W :=
  ⟨fun _ c h => (owned_step m h c).map fun _ => id, fun _ _ h n => by rw [step0, step_idle m h n]; rfl⟩
theorem evenL (m : Machine Q σ) : Even some (stepL m) W :=
  ⟨fun _ c h => (owned_step m h c).map fun _ => id, fun _ c h n => by
    rw [stepL, step_idle m h n]; cases c <;> first | rfl | exact absurd (owns h _) n⟩
theorem evenT (m : Machine Q σ) (K : Clock) : Even Timed.cmd (stepT m · K) W := by
  refine ⟨fun s c h => ?_, fun s c h n => ?_⟩
  · simp only [stepT_eq, ticking]
    split
    · exact h
    · exact (owned_step m h _).map fun _ => id
  · cases c with
    | tick d => exact absurd (fun _ e => nomatch e) n
    | base c =>
      cases c with
      | call j => exact absurd (owns h j) n
      | copy j => exact absurd (owns h j) n
      | start => simp only [stepT]; rw [step_idle m h (by exact n)]; simp only [Prog.map, Prog.bind, if_true]
      | hear => simp only [stepT]; rw [step_idle m h (by exact n)]; rfl
      | _ => exact absurd (fun _ e => nomatch e) n
theorem Even.vouch (h : Even cmd st W) : Even cmd (vouch cmd st) W :=
  ⟨fun s c z => by unfold Guess.vouch; split; exact h.keeps s c z; exact z, fun s c z n => by unfold Guess.vouch; split; exact h.idle s c z n; rfl⟩
theorem Even.on {st : X → St Q σ C τ} (h : ∀ x, Even cmd (st x) W) : Even (fun c : C × X => cmd c.1) (fun W s c => st c.2 W s c.1) W :=
  ⟨fun s c => (h c.2).keeps s c.1, fun s c => (h c.2).idle s c.1⟩
/-- The games with the clock and with the record. -/
theorem static_clock (m : Machine XQ σ) (K : Clock) (v) (A : Prog (Timed XQ) Ans Forgery) :
    chance (stepTA m K) (W, start σ, {}) (fun o s => wonT m s.1 K v o s.2) (raised A) =
      (((A.via (stepT m W K) (start _, {})).bind fun s => wonT m W K v s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) :=
  raised_case (evenT m K) _ (fun _ _ _ => rfl) A _ _ owned_start
theorem static_record (m : Machine XQ σ) (fin : End XQ σ (List (Past σ)) F) (A : Prog (Cmd XQ) Ans F) :
    chance (stepLA m) (W, start σ, []) (fun o s => fin s.1 o s.2) (raised A) = chance (stepL m W) (start σ, []) (fin W) A :=
  raised_case (evenL m) _ (fun _ _ _ => rfl) A _ _ owned_start
/-- play is the static game with the test at join. -/
theorem static_play (h : Even cmd st W) (t : τ) {fin : End Q σ τ F} (f : ∀ o s, s.1.flag = true → fin W o s = .ret true) (A : Prog C Ans F) :
    play cmd st t fin W some (raised A) =
      (((A.via (vouch cmd st W) (start σ, t)).bind fun r => fin W r.1 r.2).run (lazy (MM.univ Y)) []).Pr (·.1) :=
  raised_case h.vouch _ (fun a s z => by
    have l : lasting W s.1 = s.1 := by unfold lasting; rw [List.filter_eq_self.2 fun P y => decide_eq_true (z.2 P y)]
    show (if s.1.flag then _ else fin W a (lasting W s.1, s.2)) = fin W a s
    split
    · next u => exact (f a s u).symm
    · rw [l]) A _ _ owned_start
def isJoin : Cmd Q → Nat | .start _ .join .. => 1 | _ => 0
theorem no_join {α : Type} (o : Step ρ Q Y) (g : (α × World σ × τ) × ρ → Rat) (A : Prog C Ans α) : ∀ s x, A.Budget (fun c => ((cmd c).map isJoin).getD 0) 0 →
    ((A.via (vouch cmd st W) s).run o x).E g = ((A.via (st W) s).run o x).E g := by
  induction A with
  | ret a => exact fun _ _ _ => rfl
  | coin d k ih => intro s x b; simp only [Prog.via, Prog.run, E_bind]; exact E_congr_supp fun y z => ih y s x (b y z)
  | ask c k ih =>
    intro s x b
    have v : ∀ q ∈ cmd c, Vouched W s.1 q := fun q e => by
      have : ((cmd c).map isJoin).getD 0 ≤ 0 := b.1
      rw [show cmd c = some q from e] at this
      cases q <;> first | trivial | (rintro rfl; cases this)
    rw [Prog.via, Prog.via, vouch, if_pos v, Prog.E_run_bind, Prog.E_run_bind]
    exact E_congr _ fun r => ih _ _ _ ((b.2 _).mono (Nat.sub_le ..))
/-- **Without corruption and joins, play is the game of Secure, and of SecureT.** -/
theorem play_succ (m : Machine XQ σ) (v) (A : Moulin.Adv XQ) (h : A.Budget isJoin 0) :
    play some (step0 m) () (fun W o s => won m W s.1 v o) W some (raised A) = succ m W v A := by
  rw [static_play (even0 m) () (fun _ _ u => if_pos u), ← static_plain]
  unfold static Pr
  rw [Prog.E_run_bind, Prog.E_run_bind]
  exact no_join _ _ A _ _ h
theorem play_clock (m : Machine XQ σ) (K : Clock) (v) (A : Prog (Timed XQ) Ans Forgery) (h : A.Budget (fun c => (c.cmd.map isJoin).getD 0) 0) :
    play Timed.cmd (stepT m · K) {} (wonT m · K v) W some (raised A) =
      (((A.via (stepT m W K) (start _, {})).bind fun s => wonT m W K v s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  rw [static_play (evenT m K) {} (fun _ _ u => if_pos u), ← static_timed]
  unfold static Pr
  rw [Prog.E_run_bind, Prog.E_run_bind, timed_st]
  exact no_join _ _ A _ _ h
/-- The oracles are read as in the static statements. -/
theorem asLate_raised {α : Type} (up : Cmd XQ → C) (U : Prog XQ Y α) : asLate (σ := σ) up U = raised ((asXof U).mapQ up) := by
  induction U with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask p k ih =>
    rw [asLate, asXof, Prog.mapQ, raised]
    refine congrArg (Prog.ask _) (funext fun a => ?_)
    rcases a with (y | l) | l
    · exact ih y
    · exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
    · rfl
/-- A join is refused on one stored share, which step admits, and makes a process on two. -/
theorem join_tested : let c : Cmd XQ := .start (0, 2) .join 0 0 0 [3] []
    vouch some (step0 toy) (W3 []) (ran w3 0, ()) c = .ret (.seen [], ran w3 0, ()) ∧ Rets (·.2.procs.length = 2) (step toy (W3 []) (ran w3 0) c) ∧
    ∃ r, vouch some (step0 toy) (W3 []) (ran (ran w3 0) 1, ()) c = .ret r ∧ r.2.1.procs.length = 3 := by
  have k : ∀ j, j < 3 → w3.ek (0, j) = some [2] := fun j z => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp [w3, made, upd]
  have r : w3.comDescr (W3 []) 0 = some (head (W3 []) 0 ++ [2, 2, 2]) := by
    simp only [World.comDescr, show List.range (W3 [] 0).N = [0, 1, 2] from rfl, List.mapM_cons, k 0 (by decide), k 1 (by decide), k 2 (by decide)]
    rfl
  have go : ∀ u : World Bytes, u.ek = w3.ek → (∃ y ∈ u.files, y.2.1 = [3]) →
      ∃ x, step toy (W3 []) u (.start (0, 2) .join 0 0 0 [3] []) = .ret x ∧ x.2.procs.length = u.procs.length + 1 := fun u e ⟨y, a, b⟩ => by
    have n : ¬ (u.files.filter fun x => x.2.1.take 64 = (Octets.nat [3]).take 64) = [] := fun z =>
      List.filter_eq_nil_iff.1 z y a (decide_eq_true (by rw [b]; rfl))
    simp only [step, e, k 2 (by decide), World.input, if_neg n, show u.comDescr (W3 []) 0 = w3.comDescr (W3 []) 0 by unfold World.comDescr; rw [e], r,
      Option.bind_some, Option.map_some, if_pos (hon (i := 2) (by decide))]
    exact ⟨_, rfl, List.length_append⟩
  refine ⟨if_neg fun z => ?_, ?_, ?_⟩
  · have := z _ rfl rfl
    simp [Has, W3, ran, w3, made, start, Octets.nat] at this
    revert this; decide
  · obtain ⟨x, a, b⟩ := go (ran w3 0) rfl ⟨_, List.mem_cons_self, rfl⟩
    rw [a]; exact b
  · obtain ⟨x, a, b⟩ := go (ran (ran w3 0) 1) rfl ⟨_, List.mem_cons_self, rfl⟩
    refine ⟨(x.1, x.2, ()), (if_pos fun _ e => ?_).trans (by rw [step0, a]; rfl), b⟩
    cases e
    simp [Vouched, Has, W3, ran, w3, made, start, Octets.nat]
    decide
/-- Parties that are corrupt from the start use up f; with f of them one set is left. -/
theorem spare_values : Com.spare ⟨17, 8, 25, 17, []⟩ = 8 ∧ Com.spare ⟨17, 8, 25, 17, [3, 3, 30]⟩ = 7 ∧ Com.spare ⟨3, 1, 5, 3, [2]⟩ = 0 ∧
    ∀ n, sets n 0 = 1 := ⟨by decide, by decide, by decide, fun n => by cases n <;> rfl⟩
/-- With the empty list the statement says that no call faults. -/
theorem no_fault (W A γ q n k r g) (h : Given some (fun f _ => A.Budget f) W (among W []) γ q n k r g) :
    play some (step0 (codeMachine JCode.entry)) () (won0 JCode.entry) W (among W []).read A ≤ 0 :=
  let ⟨_, a, _⟩ := Guess.secure W _ A γ q n k r g h; a

attribute [local irreducible] unifT
/-- After one ciphertext c the call q c, then the program k on c and the answer. -/
def after1 {α : Type} (q : Ky → OQ bare) (k : Ky → OA bare → Prog (OQ bare) (OA bare) α) : Prog (OQ bare) (OA bare) α :=
  .ask (.enc (0, 0)) fun a => match a with | .ct _ c _ => .ask (q c) (k c) | _ => Prog.fail
def names (c : Ky) (_ : OA bare) : Prog (OQ bare) (OA bare) Unit := .ask (.test c (bytesOf (n := 32) c)) fun _ => .ret ()
/-- **A ciphertext for a corrupted party wins nothing; the corruption of another party keeps the win, unless it names the ciphertext; no mass is lost.** -/
theorem open_more : advOpen bare 1 1 (.ask (.corruption (0, 0) []) fun _ => tries none) = 0 ∧ advOpen bare 2 1 (after1 (fun _ => .corruption (0, 1) []) names) = 1 ∧
    ((after1 (fun c => .corruption (0, 1) [c]) names).run (kemO bare 2 1).step {}).Pr (!·.2.won) = 1 ∧
    ((after1 (fun _ => .corruption (0, 0) []) names).run (kemO bare 1 1).step {}).Pr (!·.2.won) = 1 := by
  have z : ¬ (((0, 0) : Nat × Fin 128) = (0, 1)) := by decide
  have z' : ¬ ((0, 1) = ((0, 0) : Nat × Fin 128)) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [z, z', advOpen, after1, names, tries, Pr, Prog.run, kemO, E2E.RO.withKey, bare, upd, E2E.PF.E_one E2E.PF.unifT_mass, E_zero]
/-- dec gives no key for a shut ciphertext. -/
theorem dec_shut : ((after1 (fun c => .dec (0, 0) c) fun _ a => .ret (match a with | .ok => true | _ => false)).run (kemO bare 1 1).step {}).Pr (·.1) = 1 := by
  simp [after1, Pr, Prog.run, kemO, E2E.RO.withKey, bare, upd, E2E.PF.E_one E2E.PF.unifT_mass]
/-- One ciphertext and one key. -/
noncomputable def dull : E2E.RO.Kem1 where
  EK := Unit
  DK := Unit
  CT := Unit
  gen := .pure ((), ())
  ok _ := true
  enc _ := (unifT Ky).map fun _ => ((), fun _ => 0)
  dec _ _ := fun _ => 0
  encI _ _ := ((), fun _ => 0)
  enc_eq _ := rfl
/-- A test before the encapsulation counts. -/
theorem test_first : advOpen dull 1 1 (.ask (.test () (bytesOf (n := 32) fun _ => 0)) fun _ => .ask (.enc (0, 0)) fun _ => .ret ()) = 1 ∧
    advOpen dull 1 1 (.ask (.enc (0, 0)) fun _ => .ret ()) = 0 := by
  constructor <;> simp [advOpen, Pr, Prog.run, kemO, E2E.RO.withKey, dull, upd, E2E.PF.E_one E2E.PF.unifT_mass, E_zero]
end Threshold.Moulin.Control
