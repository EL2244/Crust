import Glaze.Game.Proof.Lifted.Lazy
/-! # The controls over the argument: a pool as code with no parties -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {G : Table₄ Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32}

variable (κ P k d id)
def contentCode (Q : Plan Γ) (δ : Pad 10) (y : B32 × Block Γ Run.Drawn) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Dig := do
  let ora (z : Ora Γ) := call (R := Hashes Γ) (.inr z)
  let cms ← forMembers P.C (← ora (.padCommit id P.i 0 y.1)) fun l => ora (.padCommit id l 0 0)
  let own : Block Γ (Pad 10) ← each _ fun n => ora (.cellPad id P.i 0 y.1 n)
  let pads : Party Γ.ρ → Block Γ (Pad 10) ← forMembers P.C 0 fun l => each _ fun n => ora (.cellPad id l 0 0 n)
  ora (.content id Q.t 0 (← digest (world Γ).hash Q.k.pk P.M) (fun j => if j ∈ P.S then some (cms j) else none)
    fun n => cells (image Q.k.1.2 (y.2 n).2) + own n + ∑ l, pads l n + δ)
/-- Pick and score of a turn, and the result over the check. -/
def resultCode (δ : Pad 10) (Q : Plan Γ) (y : Run.Drawn) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Option Heard) := do
  let e := Q.e P.i (number 0 P.n)
  let p ← steered Γ.rules (world Γ).hash Q.k (← digest (world Γ).hash Q.k.pk P.M) (cells (image Q.k.1.2 y.2) + δ)
  let θ ← sample (p.elim (pure 0) fun p => scored Γ.ρ (Γ.Δ.rest Q.d P.S P.i) e.1.κ y.1.2 p.c)
  pure (p.bind fun p => if (κ.window → κ.proofs → Γ.ρ.InWindow (Q.u (number 0 P.n) P.i + (θ - (Γ.ρ.T - 1) * Γ.ρ.half : ℤ))) ∧
    e.1.Proves Γ.ρ (Q.ω (number 0 P.n) P.i) p.c y.1.1 θ then some (p.c, modq y.2.1 + scale p.c (modq Q.d.secret.1)) else none)
abbrev Tail (Γ : Setting) := Mades Γ → Plan Γ → B32 × Block Γ Run.Drawn → Run.Code₄ Γ (Option Heard)
/-- One turn, which gives up on an opening that shows nothing if `guard` holds. -/
def turnCode (guard : Prop) (δ : Pad 10) : Tail Γ := fun made Q y => lowered (resultCode κ P δ Q (y.2 P.n)) >>= fun r => r.elim (pure none) fun h =>
  lowered (contentCode P id Q δ y) >>= fun ct => shownCode P id made Q.t ct h.1 >>= fun o => pure (if guard ∧ ∃ l, ∃ x ∈ o l, Bare x then none else some h)
def twiceCode (guard : Prop) (δ : Pad 10) : Tail Γ := fun made Q y => turnCode κ P id guard 0 made Q y >>= fun o => o.elim (pure none) fun h =>
  turnCode κ P id guard δ made Q y >>= fun o' => pure (o'.map (h - ·))
theorem spot : number 0 P.n < 1 * Γ.ρ.K := number_lt (J := job P 0) one_pos P.n
abbrev Tossed (Γ : Setting) := Fin (1 * Γ.ρ.K) → Twist Γ.R
def planWith (seed : Dig) (e : Fin (1 * Γ.ρ.K) → Run.Listed) (x : Fin (1 * Γ.ρ.K) → Coin) (ω : Tossed Γ) : Plan Γ :=
  ⟨k, d, 0, seed, fun _ n => (numbered e n).getD (blank, 0), fun n _ => (numbered ω n).getD (ω ⟨_, spot P⟩), fun n _ => (coinAt x n).1⟩
/-- The pool, where `toss` gives the twists of the honest member for a seed. -/
def poolCode (toss : Dig → Run.Code₄ Γ (Tossed Γ)) (tail : Tail Γ) (tr : Bytes) : Run.Code₄ Γ (Option Heard) :=
  madeCode κ P id >>= fun made => sample (each _ fun _ => Γ.ρ.values) >>= fun x =>
    sample (each _ fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d P.S P.i))) >>= fun e => if ∀ n, (e n).1.Fits then
      argued (commitPool id P.i 1 (leafAt (J := job P id) (coinAt x) e)) >>= fun m => sample (Common.unif B32) >>= fun s =>
        forMembers P.S 0 (fun l => poolCall (.tossCommit id l (update (0 : Party Γ.ρ → B32) P.i s l))) >>= fun cms =>
          poolCall (.toss tr id (listAt P made m.tree.top s cms)) >>= fun seed => toss seed >>= fun ω =>
            sample ((Common.unif B32).bind fun sd => (nonces (job P id) (planWith P k d seed e x ω) P.i 0).map (sd, ·)) >>= tail made (planWith P k d seed e x ω)
    else pure none
def twistPoint (seed : Dig) (n : Fin (1 * Γ.ρ.K)) : Point Γ := .inr (.inl (.inr (.tossOut seed P.i n)))
def twistCalls (seed : Dig) : Run.Code₄ Γ (Tossed Γ) :=
  each _ fun n => (fun v : Hashes₃ Γ (twistPoint P seed n) => (v : Twist Γ.R)) <$> call (R := Hashes₃ Γ) (twistPoint P seed n)
def twistDraws (_ : Dig) : Run.Code₄ Γ (Tossed Γ) := sample (each _ fun _ => Γ.R.twist)
variable {κ P k d id}

/-! ## At a table -/
theorem bind_same {p : PMF α} {f f' : α → PMF β} (h : ∀ a, f a = f' a) : p.bind f = p.bind f' := congrArg _ (funext h)
theorem bind_drop {p : PMF α} {f : α → PMF β} {q} (h : ∀ a, f a = q) : p.bind f = q := (bind_same h).trans (PMF.bind_const ..)
theorem fixed_content (g : Table Γ) (Q δ y) : fixed g (contentCode P id Q δ y) = .pure (contentAt P id g Q δ y) := by
  have r := reads_fixed g
  refine r.bind (a := g.G (.padCommit id P.i 0 y.1)) rfl ?_
  refine r.bind (r.members (v := fun l => g.G (.padCommit id l 0 0)) fun _ _ => rfl) ?_
  refine r.bind (r.each (v := fun n => g.G (.cellPad id P.i 0 y.1 n)) fun _ => rfl) ?_
  refine r.bind (r.members (v := fun l n => g.G (.cellPad id l 0 0 n)) fun _ _ => r.each fun _ => rfl) ?_
  exact r.bind (r.digest (H := g.H) (hash := (world Γ).hash) (fun _ => rfl) Q.k.pk P.M) rfl
theorem fixed_result (g : Table Γ) (δ) (Q : Plan Γ) (y) : fixed g (resultCode κ P δ Q y) = (scoreFor P g Q.k Q.d δ (Q.e P.i (number 0 P.n)) y).map
    (result κ P g Q.k Q.d δ (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (Q.u (number 0 P.n) P.i) y) := by
  refine (fixed_bind g (digest ..) _).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind]
  exact fixed_steered ..
theorem fixed_guarded (δ made Q y) : fixed G (turnCode κ P id True δ made Q y) = turnLaw κ P G id δ made Q y := by
  rw [turnCode, fixed_bind, fixed_lowered, fixed_result, PMF.bind_map, turnLaw]
  refine congrArg _ (funext fun θ => ?_)
  rw [Function.comp]
  cases result κ P G.two.low Q.k Q.d δ (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (Q.u (number 0 P.n) P.i) (y.2 P.n) θ with
  | none => rfl
  | some h =>
    rw [Option.elim_some, Option.elim_some, fixed_bind, fixed_lowered, fixed_content, PMF.pure_bind, fixed_bind]
    simp only [true_and]
    rfl
theorem fixed_free (δ made Q y) : fixed G (turnCode κ P id False δ made Q y) = fixed G.two.low (resultCode κ P δ Q (y.2 P.n)) := by
  rw [turnCode, fixed_bind, fixed_lowered]
  refine (congrArg _ (funext fun r => ?_)).trans (PMF.bind_pure _)
  cases r with
  | none => rfl
  | some h =>
    rw [Option.elim_some, fixed_bind, fixed_lowered, fixed_content, PMF.pure_bind, fixed_bind]
    simp only [false_and, if_false]
    exact PMF.bind_const ..
/-- The two plans agree where a turn reads them. -/
def Alike (P : Probe Γ) (Q Q' : Plan Γ) : Prop := Q.k = Q'.k ∧ Q.d = Q'.d ∧ Q.t = Q'.t ∧ Q.e P.i (number 0 P.n) = Q'.e P.i (number 0 P.n) ∧
  Q.ω (number 0 P.n) P.i = Q'.ω (number 0 P.n) P.i ∧ Q.u (number 0 P.n) P.i = Q'.u (number 0 P.n) P.i
theorem turn_alike {Q Q'} (h : Alike P Q Q') (guard δ made y) : turnCode κ P id guard δ made Q y = turnCode κ P id guard δ made Q' y := by
  obtain ⟨a, b, c, e, ω, u⟩ := h
  unfold turnCode resultCode contentCode
  dsimp only
  rw [a, b, c, e, ω, u]
theorem fixed_seed (made root s) {f : Dig → Run.Code₄ Γ α} : fixed G (forMembers P.S 0 (fun l => poolCall (.tossCommit id l (update (0 : Party Γ.ρ → B32) P.i s l))) >>=
    fun cms => poolCall (.toss (trOf G.two k) id (listAt P made root s cms)) >>= f) = fixed G (f (seedOf P G k id made root s)) := by
  rw [fixed_bind, (reads_fixed G).members (v := fun l => G.two.G (.tossCommit id l (update (0 : Party Γ.ρ → B32) P.i s l))) fun _ _ => rfl, PMF.pure_bind]
  refine congrArg (fun l => fixed G (f (G.two.G (.toss _ _ l)))) (funext fun l => ?_)
  by_cases h : l ∈ P.S <;> simp only [listAt, onSet, h, if_true, if_false]
theorem fixed_twists (t) : fixed G (twistCalls P t) = .pure fun n => G.two.G (.tossOut t P.i n) := (reads_fixed G).each fun _ => rfl
theorem fixed_called {tail : Tail Γ} (same : ∀ (made : Mades Γ) (Q Q' : Plan Γ) (y : B32 × Block Γ Run.Drawn), Alike P Q Q' → tail made Q y = tail made Q' y) :
    fixed G (poolCode κ P k d id (twistCalls P) tail (trOf G.two k)) = drawLaw κ P G k d K id fun made Q y => fixed G (tail made Q y) := by
  unfold poolCode drawLaw
  dsimp only
  rw [fixed_bind]
  refine bind_same fun made => bind_same fun x => bind_same fun e => ?_
  change fixed G (ite ..) = _
  split_ifs; swap; · rfl
  rw [fixed_bind, fixed_argued]
  refine bind_same fun m => bind_same fun s => ?_
  refine (fixed_seed made m.tree.top s (f := fun t => twistCalls P t >>= fun ω => sample ((Common.unif B32).bind fun sd =>
    (nonces (job P id) (planWith P k d t e x ω) P.i 0).map (sd, ·)) >>= tail made (planWith P k d t e x ω))).trans ?_
  rw [fixed_bind, fixed_twists, PMF.pure_bind]
  generalize seedOf P G k id made m.tree.top s = t
  change PMF.bind _ (fun y => fixed G _) = _
  have ω (n) (lt : n < 1 * Γ.ρ.K) : (planWith P k d t e x fun n => G.two.G (.tossOut t P.i n)).ω n P.i = (plan G k d K t e x).ω n P.i := by
    simp only [planWith, plan, numbered, dif_pos lt, Option.getD_some]
  have same' : nonces (job P id) (planWith P k d t e x fun n => G.two.G (.tossOut t P.i n)) P.i 0 = nonces (job P id) (plan G k d K t e x) P.i 0 :=
    congrArg (each _) (funext fun n => by rw [ω _ (number_lt (J := job P id) one_pos n)]; rfl)
  rw [same']
  exact bind_same fun y => congrArg _ (same _ _ _ _ ⟨rfl, rfl, rfl, rfl, ω _ (spot P), rfl⟩)
theorem fixed_drawn {tail : Tail Γ} {F : Run.Listed → Twist Γ.R → Score → Run.Drawn → PMF (Option Heard)} (tr)
    (h : ∀ made (Q : Plan Γ) y, Q.k = k → Q.d = d → fixed G (tail made Q y) = F (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (Q.u (number 0 P.n) P.i) (y.2 P.n)) :
    fixed G (poolCode κ P k d id twistDraws tail tr) = (each Γ.ρ.K fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d P.S P.i))).bind fun e =>
      Γ.R.twist.bind fun t => Γ.ρ.coin.bind fun E => (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e P.n) t).bind fun y =>
        if ∀ m, (e m).1.Fits then F (e P.n) t E.1 y else .pure none := by
  let L (e : Run.Listed) (E : Score) := Γ.R.twist.bind fun t => (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) e t).bind (F e t E)
  have left : fixed G (poolCode κ P k d id twistDraws tail tr) = (each _ fun _ => Γ.ρ.values).bind fun x =>
      (each (1 * Γ.ρ.K) fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d P.S P.i))).bind fun e =>
        if ∀ n, (e n).1.Fits then L (e ⟨_, spot P⟩) (x ⟨_, spot P⟩).1 else .pure none := by
    rw [poolCode, fixed_bind]
    refine bind_drop fun made => bind_same fun x => bind_same fun e => ?_
    change fixed G (ite ..) = _
    split_ifs; swap; · rfl
    rw [fixed_bind]
    refine bind_drop fun m => bind_drop fun s => ?_
    change fixed G (forMembers _ _ _ >>= _) = _
    refine (fixed_bind ..).trans (bind_drop fun cms => ?_)
    simp only [L]
    rw [← bind_coord (fun _ : Fin (1 * Γ.ρ.K) => Γ.R.twist) ⟨_, spot P⟩]
    refine bind_same fun ω => ?_
    refine (PMF.bind_bind ..).trans (bind_drop fun sd => ?_)
    rw [PMF.bind_map]
    refine (bind_same fun y => h _ _ _ rfl rfl).trans ((bind_coord _ P.n _).trans ?_)
    simp only [planWith, numbered, coinAt, dif_pos (spot P), Option.getD_some]
  have coin (f : Score → PMF (Option Heard)) : (Γ.ρ.values.bind fun x => f x.1) = Γ.ρ.coin.bind fun E => f E.1 := by
    change PMF.bind (PMF.bind _ fun E => PMF.bind _ fun μ => PMF.bind _ fun Δ => PMF.pure _) _ = _
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  rw [left, PMF.bind_comm, each_cast (one_mul Γ.ρ.K) (listed _), PMF.bind_map]
  refine congrArg _ (funext fun e => ?_)
  have fits : (∀ m, ((e ∘ Fin.cast (one_mul Γ.ρ.K).symm) m).1.Fits) ↔ ∀ m, (e m).1.Fits := ⟨fun f m => f (Fin.cast (one_mul _) m), fun f m => f _⟩
  have en : (e ∘ Fin.cast (one_mul Γ.ρ.K).symm) P.n = e ⟨_, spot P⟩ := congrArg e (Fin.ext (by simp [number]))
  simp only [Function.comp_apply (f := fun e : Fin Γ.ρ.K → Run.Listed => _), fits, en]
  split_ifs
  · exact (bind_coord (fun _ => Γ.ρ.values) ⟨_, spot P⟩ fun x => L _ x.1).trans ((coin _).trans (PMF.bind_comm ..))
  · simp only [PMF.bind_const]

/-! ## Under random oracles -/
variable {l : List B32} {N : Game.Start Γ → Prop} {D : Finset Dig} {ε η : ℝ≥0∞}
theorem only_turn (guard δ made Q y) : Only (¬ Twisting P ·) (turnCode κ P id guard δ made Q y) :=
  only_bind (only_lowered (by rintro (_ | _) <;> exact _root_.id) _) fun _ => only_elim trivial fun _ =>
    only_bind (only_lowered (by rintro (_ | _) <;> exact _root_.id) _) fun _ => only_bind
      (only_shown (fun _ h => (mem_C.1 h).1) _root_.id fun _ _ => _root_.id) fun _ => trivial
theorem only_twice (guard δ made Q y) : Only (¬ Twisting P ·) (twiceCode κ P id guard δ made Q y) :=
  only_bind (only_turn _ _ _ _ _) fun _ => only_elim only_pure fun _ => only_bind (only_turn _ _ _ _ _) fun _ => only_pure
attribute [local irreducible] steered digest in
theorem result_shape (δ) (Q : Plan Γ) (y) : Leaves (fun o => ∀ h ∈ o, h.2 = modq y.2.1 + scale h.1 (modq Q.d.secret.1)) (resultCode κ P δ Q y) := by
  refine leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun p => ?_))
  intro θ h e
  obtain ⟨p, -, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e
  cases e; rfl
theorem leaves_lowered {T : α → Prop} {p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α} (h : Leaves T p) : Leaves T (lowered p) :=
  Witness.leaves_via (Witness.leaves_via h _) _
attribute [local irreducible] lowered resultCode in
/-- One turn. Either the work on the challenge is new, or giving up changes nothing. -/
theorem turn_near {δ made Q y T} {f f' : Option Heard → Run.Code₄ Γ β} (h : Clear P l N D T)
    (c : ∀ o T, (∀ h ∈ o, h.2 = modq (y.2 P.n).2.1 + scale h.1 (modq Q.d.secret.1)) →
      Clear P l (fun t => N t ∧ ¬ (t.1.1 = id ∧ ∃ h ∈ o, t.2.1.2.2.1 = h.1)) D T → Near laws₃ ε (f o) (f' o) T)
    (new : ∀ c, (∀ t, t.1.1 = id → t.2.1.2.2.1 = c → N t) ∨ ∀ T, let h := (c, modq (y.2 P.n).2.1 + scale c (modq Q.d.secret.1))
      Clear P l (fun t => N t ∧ ¬ (t.1.1 = id ∧ t.2.1.2.2.1 = c)) D T → Near laws₃ ε (f (some h)) (f' none) T) :
    Near laws₃ (Γ.ρ.N * tiny + ε) (turnCode κ P id False δ made Q y >>= f) (turnCode κ P id True δ made Q y >>= f') T := by
  have low {γ : Type} (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) γ) : Only (¬ Saved P l N D ·) (lowered p) := only_lowered (by rintro (_ | _) <;> exact _root_.id) p
  simp only [turnCode, LawfulMonad.bind_assoc]
  rw [← zero_add (_ + ε)]
  refine near_mostly (E := fun r => Clear P l N D r.2 ∧ ∀ h ∈ r.1, h.2 = modq (y.2 P.n).2.1 + scale h.1 (modq Q.d.secret.1))
    (Mostly.of_all fun r hr => ⟨h.keeps (low _) r hr, ?_⟩) ?_
  · refine lawWith_leaves (P := fun o => ∀ h ∈ o, h.2 = modq (y.2 P.n).2.1 + scale h.1 (modq Q.d.secret.1)) (leaves_lowered (result_shape δ Q _)) _ r hr
  rintro ⟨_ | ⟨ch, z⟩, T⟩ - ⟨h, shape⟩
  · exact (c none T nofun (h.mono (fun _ => _root_.id) (fun _ => And.left) subset_rfl)).mono le_add_self
  obtain rfl : z = modq (y.2 P.n).2.1 + scale ch (modq Q.d.secret.1) := shape _ rfl
  simp only [Option.elim_some, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, false_and, if_false, true_and]
  refine h.after (low _) fun ct T h => ?_
  have keeps := (h.mono (N' := fun t => N t ∧ ¬ (t.1.1 = id ∧ t.2.1.2.2.1 = ch)) (fun _ => _root_.id) (fun _ => And.left) subset_rfl).keeps
    (only_shown (made := made) (seed := Q.t) (ct := ct)
    (fun _ h e => (mem_C.1 h).1 e.1) _root_.id fun y e => by cases y <;> first | exact _root_.id | exact fun s => s.2 e)
  have yes (T) (h : Clear P l (fun t => N t ∧ ¬ (t.1.1 = id ∧ t.2.1.2.2.1 = ch)) D T) :=
    c (some (ch, modq (y.2 P.n).2.1 + scale ch (modq Q.d.secret.1))) T shape (by simpa using h)
  rcases new ch with new | new
  · refine near_mostly (shown_mostly (h.mono (by simp) (fun t e => new t e.1 e.2) subset_rfl)) fun r hr calm => ?_
    rw [if_neg fun ⟨j, x, m, b⟩ => calm j x m b]
    exact yes _ (keeps r hr)
  · refine (near_mostly (Mostly.of_all keeps) fun r _ h => ?_).mono (add_le_add zero_le le_rfl)
    split_ifs
    exacts [new _ h, yes _ h]
/-- The pools named in the list. -/
abbrev Named (l : List B32) (t : Game.Start Γ) : Prop := t.1.1 ∈ l
theorem only_front {X : Point Γ → Prop} (a : ∀ y, Run.Reading (fun _ => False) y → X (.inr (.inr y))) : Only X (madeCode κ P id) := only_every fun _ => by
  split_ifs
  exacts [only_map (only_argued a (named_commit ..)), trivial, trivial]
theorem only_pool {tail : Tail Γ} (h : ∀ made Q y, Only (¬ Twisting P ·) (tail made Q y)) (tr) : Only (¬ Twisting P ·) (poolCode κ P k d id twistDraws tail tr) := by
  refine only_bind (only_front fun _ _ => _root_.id) fun _ _ _ _ _ => ?_
  change Only _ (ite ..)
  split_ifs; swap; · trivial
  refine only_bind (only_argued (fun _ _ => _root_.id) (Run.only_all _)) fun _ => only_bind only_sample fun _ => only_bind (only_every fun _ => ?_) fun _ =>
    only_bind (only_call _root_.id) fun _ => only_bind only_sample fun _ => only_bind only_sample fun _ => h ..
  split_ifs; exacts [only_call _root_.id, trivial]
/-- One pool under a new name. -/
theorem pool_near {tail tail' : Tail Γ} {tr T} {f f' : Option Heard → Run.Code₄ Γ β} (new : id ∉ l) (h : Clear P (id :: l) (Named (id :: l)) D T)
    (only : ∀ made Q y, Only (¬ Twisting P ·) (tail made Q y)) (hf : ∀ o, Only (¬ Twisting P ·) (f o))
    (c : ∀ s o T, Clear P l (Named l) (insert s D) T → Near laws₃ ε (f o) (f' o) T)
    (last : ∀ s made Q y T, Clear P l (Named (id :: l)) (insert s D) T → Near laws₃ (η + ε) (tail made Q y >>= f) (tail' made Q y >>= f') T) :
    Near laws₃ (#D / 2 ^ 512 + (η + ε)) (poolCode κ P k d id twistDraws tail tr >>= f) (poolCode κ P k d id (twistCalls P) tail' tr >>= f') T := by
  simp only [poolCode, LawfulMonad.bind_assoc]
  refine h.after (only_front fun y h => by cases y <;> first | exact _root_.id | exact h.elim) fun made T h => near_draw fun x => near_draw fun e => ?_
  split_ifs; swap
  · exact (c 0 none T (h.mono (List.subset_cons_self ..) (fun _ => List.mem_cons_of_mem _) (subset_insert ..))).mono (le_add_left le_add_self)
  simp only [LawfulMonad.bind_assoc]
  refine h.after (only_commit ..) fun m T h => near_draw fun s => h.after (only_every fun _ => ?_) fun cms T h => ?_
  · split_ifs; exacts [only_call _root_.id, trivial]
  have empty := h (.inr (.inl (.inr (.toss tr id (listAt P made m.tree.top s cms))))) List.mem_cons_self
  refine near_mostly (E := fun r => r.1 ∉ D ∧ Clear P l (Named (id :: l)) D r.2) ?_ ?_
  · rw [poolCall, lawWith_call, ro_none _ empty]
    refine Mostly.map ((mean_ind_mono _ fun s _ e => ?_).trans (?_ : mean (Common.unif Dig) (fun s => ind (s ∈ D)) ≤ _))
    · exact not_not.1 fun out => e ⟨out, by
        dsimp only
        exact Clear.keep _ (.inr (.inl (.inr (.toss tr id _)))) s new (h.mono (List.subset_cons_self ..) (fun _ => _root_.id) subset_rfl)⟩
    · refine (mean_ind_mono _ fun s _ e => ⟨s, e, rfl⟩).trans ((mean_ind_exists_le D _ fun a s => s = a).trans ?_)
      simp only [mean_ind_eq, PMF.uniformOfFintype_apply, card_Dig, sum_const, nsmul_eq_mul, div_eq_mul_inv, le_refl]
  rintro ⟨seed, T⟩ - ⟨out, h⟩
  refine near_fresh (I := Clear P l (Named (id :: l)) (insert seed D)) Clear.keep (z := twistPoint P seed) (fun a b e => ?_) _ (fun _ => PMF.map_id _)
    (fun _ e => e.2 (mem_insert_self ..)) (X := Twisting P) (fun _ => rfl) (fun ω => only_bind only_sample fun _ => only_bind (only ..) hf) (fun n => h _ ⟨rfl, out⟩)
    (h.mono (fun _ => _root_.id) (fun _ => _root_.id) (subset_insert ..)) fun ω T h => near_draw fun y => last _ _ _ _ _ h
  simp only [twistPoint, Sum.inr.injEq, Sum.inl.injEq, Ora₂.tossOut.injEq, true_and] at e
  exact Fin.ext e

end Glaze.Game.Untested.Proof.Lift
