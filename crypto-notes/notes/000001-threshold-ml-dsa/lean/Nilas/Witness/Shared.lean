import Nilas.Proof.SharedLevel
import Nilas.Witness.Honest
/-! # Nilas in the common game: a network reaches a signature, and the goal can be won

`reaches` prints a network that relays one key generation and one session, and shows that an honest coordinator's run then
notes a valid signature on a live request. The list has two places and threshold 2. One key is an honest machine's. No
machine carries the other, so it is the adversary's: the committee holds as many unclean parties as it bears, and the
network runs that party's steps honestly.

Its limits: shares and nonces are zero, so no hint is needed and the chance of failure is 0. At the rows that chance is
computed outside Lean. The identity scheme takes every vouch, the hash functions are fixed (any functions), and the
network computes the coordinator's steps of `Nilas.Statement.Coordinator` and hands the result to the coordinator's run.
In this setting the goal alone tests nothing of Nilas: a network that runs no session meets it too, by the forgery of the
control below. What the witness shows is that this network gets through, and it gives up unless each step of the machine,
Finish with its vouch among them, gives the reply that it waits for. No witness tests a vouch that could fail.

`shortIsWon` is a control: under the same identity scheme a forger that asks no machine wins `short` for sure, in every model. -/
noncomputable section
namespace Nilas.Shared.Witness
open Common ShortLived ShortLived.Witness Classical Function Nilas.Witness

/-- An identity scheme that binds nothing. Its key generation gives the key `true`, so `false` is no machine's key. -/
abbrev tags : SigScheme Bytes fun _ => Out :=
  ⟨Bool, Unit, Unit, pure (true, ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- Two places and threshold 2. -/
def pair : Committee Bool := ⟨2, 2, 0, [true, false]⟩
def terms₀ : Terms := ⟨0, 0, []⟩
variable (P : Params)
/-- Adaptive corruption of all but one party. -/
abbrev model : Threshold.Model (scheme P tags 1) := .adaptive fun c => c.T - 1
abbrev Net := Prog (Threshold.Move (scheme P tags 1)) Threshold.Move.Reply
abbrev Goal := Threshold.Session (types tags 1) × Threshold.Request (types tags 1)
variable {P}
/-- An input to the machine, in one of its runs. -/
def send (run : ℕ) (x : Threshold.Command (types tags 1) ⊕ Input P tags) : Net P (Option (Spoken P tags 1)) :=
  call (R := Threshold.Move.Reply) (Threshold.Move.step (S := scheme P tags 1) (0 : Fin 1) run x)
/-- The coordinator's run is run 2. -/
def named (q : Threshold.Request (types tags 1)) : Goal := (⟨holding tags 1 pair, (0 : Fin 1), 2⟩, q)
def gaveUp (a : Rho × Mat) : Net P Goal := pure (named (request tags 1 pair ⟨[], PK.of a 0, terms₀, [], []⟩))
variable (O : Oracles Bool P.b) (Bd : Bounds) (M : Bytes) (a : Rho × Mat)
/-- The session on the key `k`. The network's own party commits to the nonce 0 under the opening 0. -/
def session (k : KeyState) : Net P Goal := do
  let q := request tags 1 pair ⟨[1, 2], PK.of a k.t, terms₀, [], M⟩
  match ← send 0 (.inr (.commit 0)) with
  | some (.nonce c, _) =>
    let own : Dig × Pad P.b := O (.nonce k.kid 2 0)
    match k.reveal P O a [c, (own.1, enc P.b (image a.2 0) + own.2)] 0 [] M with
    | .ok (e, _, ds, sum) => do
      let _ ← send 1 (.inl (.sign q))
      match ← send 1 (.inr (.reveal 0 0 0 ds sum)) with
      | some (.opening op, _) => match Session.answer P O a k e [op, 0] with
        | .ok (asked, _) => do
          match ← send 1 (.inr (.answer [op, 0])) with
          | some (.response z, _) =>
            match (k.combine P a Bd asked [z, response asked.g (O (.turn k.kid)) asked.c 0 0 1]).2 with
            | .ok (some σ) => do
              let _ ← send 2 (.inl (.coordinate q))
              let _ ← send 2 (.inr (.result ([(), ()], σ)))
              pure (named q)
            | _ => gaveUp a
          | _ => gaveUp a
        | _ => gaveUp a
      | _ => gaveUp a
    | _ => gaveUp a
  | _ => gaveUp a
/-- Key generation, then the session. The network's own party offers the share 0 under the opening 0. -/
def relayed : Net P Goal := do
  match ← send 0 (.inl (.keygen (committee tags 1 pair) (.place 1))) with
  | some (.share x, _) =>
    let own : Dig × Vec 6 Fq := O (.share (O (.list pair)) 2 0)
    match Opening.new P O pair [1, 2] [x, (own.1, image a.2 0 + own.2)] 0 terms₀ with
    | .ok (o, _, ds, _, sum) => do
      match ← send 0 (.inr (.open 0 [1, 2] ds 0 sum terms₀)) with
      | some (.opening op, _) => match o.finish P O pair [op, 0] with
        | .ok (k, _) => do
          match ← send 0 (.inr (.finish 0 [op, 0])) with
          | some (.vouch _, _) => session O Bd M a k
          | _ => gaveUp a
        | _ => gaveUp a
      | _ => gaveUp a
    | _ => gaveUp a
  | _ => gaveUp a
/-- The network. -/
def network : Forger P tags 1 Goal := fun i => relayed O Bd M i.1.1
/-- **The network reaches a signature**, for sure, under any fixed hash functions. -/
def Reaches : Prop := ∀ (P : Params) (O : Oracles Bool P.b) (Bd : Bounds) (M : Bytes), P.T = 2 → 0 < P.cap → 2402 ≤ P.B →
  P.share = pure 0 → P.nonce = pure 0 → (model P).Reaches (.fixed O) ∅ (network O Bd M) 0

/-- A forger that certifies the key vector 0, under which anyone signs. -/
def forger (P : Params) : Forger P tags 1 (Claim tags 1) := fun i => do
  let σ ← zeroSig (fun x => call (R := Threshold.Move.Reply) (Threshold.Move.oracle (S := scheme P tags 1) (.h x))) i.1.1
    (formatted [] [])
  pure ⟨holding tags 1 pair, ⟨[1, 2], PK.of i.1.1 0, terms₀, [], []⟩, [(), ()], [σ]⟩
/-- **Control:** if the identity scheme binds nothing, the forger wins for sure. -/
def ShortIsWon : Prop := ∀ (P : Params) (M : Threshold.Model (scheme P tags 1)), P.T = 2 → adv M (short M) (forger P) = 1

/-! ## The game with one machine -/
def cfg (evs : List (Threshold.Event (scheme P tags 1))) (m : Machine P tags 1) : Threshold.Config (scheme P tags 1) :=
  ⟨⟨(a, [true]), evs⟩, fun _ => m, ()⟩
def book₀ : Book tags 1 := ⟨fun _ => none, fun _ => none⟩
theorem play_eq {α : Type} (N : Threshold.Model (scheme P tags 1)) (A : Forger P tags 1 α) :
    N.play ∅ A = sample (unif (Rho × Mat)) >>= fun a =>
      (A ((a, [true]), fun _ => none)).serve N.answer (cfg a [] ⟨a, (true, ()), [], book₀⟩) := by
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  show Prog.serve N.answer (A ((a, [true]), fun i => if i ∈ (∅ : Finset (Fin 1)) then _ else none)) ⟨⟨_, (∅ : Finset (Fin 1)).toList.map _⟩, _, _⟩ = _
  simp only [Finset.notMem_empty, if_false, Finset.toList_empty, List.map_nil]
  congr 2
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl
theorem given_pair : holding tags 1 pair = holding tags 1 (holding tags 1 pair).key ∧ (holding tags 1 pair).key.keys.Nodup :=
  ⟨rfl, by simp [holding, pair]⟩
theorem signers_pair : signers (I := tags) pair [1, 2] = Finset.univ := by
  ext x; cases x <;> simp [signers, pair, Committee.key]
theorem parties_pair : (committee tags 1 pair).parties = Finset.univ := by
  ext x; cases x <;> simp [committee, pair]
theorem passes (t : Vec 6 Fq) (σ : Sig) (hT : P.T = 2)
    (h : fixed O (accepts hashH 55 (PK.of a t) (formatted [] M) σ : Code Bool P.b Prop) = .pure True) :
    fixed O (check (I := tags) P a pair ⟨[1, 2], PK.of a t, terms₀, [], M⟩ [(), ()] [σ]) = .pure True := by
  have pk : (output (I := tags) pair ⟨[1, 2], PK.of a t, terms₀, [], M⟩ [(), ()] [σ]).c.pk a = PK.of a t := by
    simp [output, Certificate.pk, PK.of]
  simp only [check, verifier, pk, fixed_map]
  rw [if_neg (by simp [output, hT])]
  simp only [fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure]
  rw [fixed_all O (fun x hx => by
    simp only [output, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl), PMF.pure_bind,
    fixed_all O (fun x hx => by rw [List.mem_singleton.1 hx]; exact h), PMF.pure_bind, PMF.pure_bind]
  congr 1
  refine eq_true ⟨⟨⟨by simp [output, pair, Committee.Ok], hT.symm, hT.symm, by simp [output], by simp [output, pair],
    hT.symm, by simp⟩, by simp [output, terms₀], by simp [output], by simp⟩, fun _ => rfl⟩

theorem shortIsWon : ShortIsWon := fun P N hT => by
  unfold adv Threshold.Model.adv Env.Pr
  rw [Ladder.law_random]
  refine sure _ fun g => ?_
  have e : ∀ x, fixed g (hashH x : Code Bool P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have win : ∀ a : Rho × Mat, fixed g (short N ⟨holding tags 1 pair, ⟨[1, 2], PK.of a 0, terms₀, [], []⟩, [(), ()],
      [zeroAt (fun x => g (.h x)) a (formatted [] [])]⟩ (cfg a [] ⟨a, (true, ()), [], book₀⟩)) = .pure True := fun a => by
    simp only [short, fixed_bind, fixed_pure]
    erw [passes g [] a 0 _ hT (accepts_zero e a _), PMF.pure_bind]
    congr 1
    refine eq_true ⟨trivial, List.nodup_singleton _, given_pair, true, ?_, ⟨⟨0, rfl, trivial⟩, ?_⟩, ?_⟩
    · show true ∈ signers (I := tags) pair [1, 2]
      simp [signers_pair]
    · rintro ⟨i, -, h, -⟩; cases h
    · rw [approvals, Set.eq_empty_of_forall_notMem (s := {u : Fin 1 × ℕ | _}) (by rintro u ⟨-, ⟨o, l, h⟩, -⟩; cases h), Set.ncard_empty]
      exact one_pos
  rw [Threshold.Model.game, play_eq]
  exact (congrArg (PMF.bind (unif (Rho × Mat))) (funext win)).trans (PMF.bind_const ..)

/-! ## The network's run -/
/-- Each result that can occur meets `Φ`. -/
def Sure {α : Type} (p : Code Bool P.b α) (Φ : α → Prop) : Prop := ∀ y ∈ (fixed O p).support, Φ y
theorem serve_link {α : Type} (bad) (i : Fin 1) (p : Code Bool P.b α) :
    (Threshold.onOracles p).serve ((scheme P tags 1).link bad i) () = (·, ()) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem update_one {β : Type} {d : DecidableEq (Fin 1)} (f : Fin 1 → β) (v : β) : @update _ _ d f 0 v = fun _ => v :=
  funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact @update_self _ _ d _ _ _
theorem pure_inj {β : Type} {x y : β} (h : PMF.pure x = PMF.pure y) : x = y :=
  (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff x x).2 rfl)
theorem accepts_of {pk msg σ} (h : Passes O (accepts call 55 pk msg σ)) :
    fixed O (accepts hashH 55 pk msg σ : Code Bool P.b Prop) = .pure True := by
  have e₁ : ∀ x, fixed O (hashH x : Code Bool P.b Out) = .pure (hashOf O x) := fun _ => rfl
  have e₂ : ∀ x, fixed (V := fun _ => Out) (hashOf O) (call x) = .pure (hashOf O x) := fun _ => rfl
  unfold Passes at h
  simp only [accepts, verify, fixed_bind, fixed_recompute e₁, e₁, fixed_recompute e₂, e₂, PMF.pure_bind, fixed_pure] at h ⊢
  exact h
abbrev Ev (P : Params) := Threshold.Event (scheme P tags 1)
/-- The machine is not corrupt, and a command starts a new run. -/
def Free (evs : List (Ev P)) (run : ℕ) (x : Threshold.Command (types tags 1) ⊕ Input P tags) : Prop :=
  .corrupt (0 : Fin 1) ∉ evs ∧ (x.isLeft → ∀ t o l, .step (0 : Fin 1) run (.inl t) o l ∉ evs)
variable {O a}
theorem sure_send {Φ : Goal × Threshold.Config (scheme P tags 1) → Prop} {k : Option (Spoken P tags 1) → Net P Goal} {run x evs m}
    (free : Free evs run x) (h : ∀ y ∈ (fixed O (act 0 run x m)).support,
      Sure O ((k (some y.1)).serve (model P).answer (cfg a (.step (0 : Fin 1) run x y.1.1 y.1.2 :: evs) y.2)) Φ) :
    Sure O ((send run x >>= k).serve (model P).answer (cfg a evs m)) Φ := by
  have e : fixed O ((model P).answer (.step (0 : Fin 1) run x) (cfg a evs m)) = (fixed O (act 0 run x m)).bind fun y =>
      .pure (some y.1, cfg a (.step (0 : Fin 1) run x y.1.1 y.1.2 :: evs) y.2) := by
    unfold Threshold.Model.answer
    dsimp only
    rw [if_pos ⟨free.1, trivial, fun hx t ⟨o, l, mem⟩ => free.2 hx t o l mem⟩]
    simp only [fixed_bind, fixed_sample]
    erw [PMF.pure_bind, serve_link, fixed_map, PMF.bind_bind]
    refine congrArg _ (funext fun y => ?_)
    erw [PMF.pure_bind]
    exact congrArg (fun s => PMF.pure (some y.1, (⟨(cfg a evs m).log.add (.step (0 : Fin 1) run x y.1.1 y.1.2), s, ()⟩ :
      Threshold.Config (scheme P tags 1)))) (update_one _ _)
  intro z hz
  have e' : fixed O ((send run x >>= k).serve (model P).answer (cfg a evs m)) =
      (fixed O ((model P).answer (.step (0 : Fin 1) run x) (cfg a evs m))).bind fun r =>
        fixed O ((k r.1).serve (model P).answer r.2) := fixed_bind O _ _
  rw [e', e, PMF.bind_bind] at hz
  obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  rw [PMF.pure_bind] at hz
  exact h y hy z hz
theorem sure_given {Φ : Goal × Threshold.Config (scheme P tags 1) → Prop} {k : Option (Spoken P tags 1) → Net P Goal}
    {run x evs m y} (free : Free evs run x) (e : fixed O (act 0 run x m) = .pure y)
    (h : Sure O ((k (some y.1)).serve (model P).answer (cfg a (.step (0 : Fin 1) run x y.1.1 y.1.2 :: evs) y.2)) Φ) :
    Sure O ((send run x >>= k).serve (model P).answer (cfg a evs m)) Φ :=
  sure_send free fun y' hy => by rw [e, PMF.mem_support_pure_iff] at hy; exact hy ▸ h
/-- The machine with one key. -/
def one (a : Rho × Mat) (r : Run Bool P.b) (b : Book tags 1) : Machine P tags 1 := ⟨a, (true, ()), [r], b⟩
theorem fixed_onKey {α : Type} {r : Run Bool P.b} {b} {f : Run Bool P.b → Code Bool P.b (Result Bool P.b α)} {x}
    (h : Gives O (f r) x) : fixed O (onKey (I := tags) (one a r b) 0 f) = .pure (x.1, one a x.2 b) := by
  show fixed O (_ <$> f r) = _
  rw [fixed_map, show fixed O (f r) = .pure x from h, PMF.pure_bind]; rfl
theorem of_gives {α : Type} {p : Code Bool P.b α} {X : α → Prop} (l : Leaves X p) {x} (h : Gives O p x) : X x :=
  Split.fixed_leaves O l x (by rw [show fixed O p = .pure x from h]; simp)
theorem open_terms (S ds salt sum τ) (r : Run Bool P.b) : Leaves
    (fun x => x.2.L = r.L ∧ (x.1.isOk → ∃ o ∈ x.2.opened, o.terms = τ)) («open» P S ds salt sum τ r) := by
  unfold «open»
  split_ifs
  all_goals first | exact fun _ _ => ⟨rfl, fun _ => ⟨_, rfl, rfl⟩⟩ | exact ⟨rfl, fun h => by cases h⟩
theorem finish_terms (ops) (r : Run Bool P.b) : Leaves (fun x => x.2.L = r.L ∧ x.2.opened = r.opened) (finish P a ops r) := by
  unfold finish
  split
  · split_ifs
    · exact ⟨rfl, rfl⟩
    · exact leaves_after _ fun _ => by split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem commit_terms (y op) (r : Run Bool P.b) :
    Leaves (fun x => x.2.L = r.L ∧ x.2.opened = r.opened ∧ x.2.key = r.key) (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact fun _ => ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- A log in which the machine approved the request in run 1 and coordinated it in run 2, and did nothing else of note. -/
structure Served (evs : List (Ev P)) (q : Threshold.Request (types tags 1)) (s : List Unit × Sig) : Prop where
  clean : .corrupt (0 : Fin 1) ∉ evs
  asked : ∃ o l, .step (0 : Fin 1) 1 (.inl (.sign q)) o l ∈ evs
  led : ∃ o l, .step (0 : Fin 1) 2 (.inl (.coordinate q)) o l ∈ evs
  stays : ∀ i run h c aux o l, .step i run (.inl (.reshare h c aux)) o l ∉ evs
  keeps : ∀ i run x o l h, .step i run x o l ∈ evs → .erased h ∉ l
  notes : ∀ pub, Threshold.Log.notes (S := scheme P tags 1) ⟨pub, evs⟩ (0 : Fin 1) 2 = [.signature s]
theorem delivered {evs : List (Ev P)} {m : Machine P tags 1} {t : Vec 6 Fq} {σ : Sig} (hT : P.T = 2)
    (sv : Served evs (request tags 1 pair ⟨[1, 2], PK.of a t, terms₀, [], M⟩) ([(), ()], σ))
    (h : fixed O (accepts hashH 55 (PK.of a t) (formatted [] M) σ : Code Bool P.b Prop) = .pure True) :
    fixed O ((model P).delivered (named (request tags 1 pair ⟨[1, 2], PK.of a t, terms₀, [], M⟩)) (cfg a evs m)) = .pure True := by
  have zero : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have clean : (cfg a evs m).log.Clean true := ⟨⟨0, rfl, trivial⟩, fun ⟨i, _, h⟩ => sv.clean (zero i ▸ h)⟩
  have few (X : Bool → Prop) (hX : ¬ X true) (D : Finset Bool) (hD : ∀ x ∈ D, X x) : D.card < 2 ∧ D.card ≤ 2 - 1 := by
    have : D.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
      cases x <;> cases y <;> first | rfl | exact (hX (hD _ hx)).elim | exact (hX (hD _ hy)).elim
    omega
  have live : (model P).Live (cfg a evs m).log true ⟨holding tags 1 pair, (0 : Fin 1), 2⟩
      (request tags 1 pair ⟨[1, 2], PK.of a t, terms₀, [], M⟩) := by
    refine ⟨sv.clean, sv.led, ⟨?_, ?_, fun c _ hc => ⟨.inl given_pair, ?_, ?_, ?_⟩, .inl rfl⟩, ?_, ⟨.inl given_pair, ?_⟩, .first⟩
    · exact signers_sub (I := tags) pair [1, 2]
    · show 2 ≤ (signers (I := tags) pair [1, 2]).card
      rw [signers_pair]; rfl
    · rintro ⟨i, -, run, x, o, l, mem, hl⟩
      exact sv.keeps i run x o l _ mem hl
    · obtain ⟨i, hi, -⟩ := hc.1
      exact ⟨i, hi, 1, zero i ▸ sv.asked⟩
    · intro x hx; cases hx
    · exact few (fun x => ¬ (cfg a evs m).log.Clean x) (not_not.2 clean) _ fun x hx => (Finset.mem_filter.1 hx).2
    · intro h reach
      have : h = holding tags 1 pair := by
        induction reach with
        | first => rfl
        | next _ ag _ =>
          obtain ⟨aux, c, -, i, -, run, o, l, mem⟩ := ag
          exact (sv.stays _ _ _ _ _ _ _ mem).elim
      subst this
      exact few (fun x => ¬ (model P).Honest (cfg a evs m).log (holding tags 1 pair) x)
        (not_not.2 ⟨clean.1, fun ⟨i, hi, h, _⟩ => clean.2 ⟨i, hi, h⟩⟩) _ fun x hx => (Finset.mem_filter.1 hx).2
  simp only [Threshold.Model.delivered, named, Threshold.Log.signed, cfg, sv.notes, List.mapM_cons, List.mapM_nil, fixed_bind,
    fixed_pure, PMF.pure_bind]
  erw [passes O M a t σ hT h]
  simp only [PMF.pure_bind]
  congr 1
  exact eq_true ⟨live, True, by simp, trivial⟩

/-- The openings: the machine's at place 1, and 0 at the network's place. -/
def ops (op : Seed) (i : ℕ) : Seed := if i = 1 then op else 0
/-- What the last test asks. -/
def Done (O : Oracles Bool P.b) (y : Goal × Threshold.Config (scheme P tags 1)) : Prop :=
  fixed O ((model P).delivered y.1 y.2) = .pure True

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem session_done (hT : P.T = 2) (hcap : 0 < P.cap) (hB : 2402 ≤ P.B) (hy : P.nonce = pure 0) {k : KeyState}
    {r₂ : ℕ → Run Bool P.b} (hS : k.S = [1, 2]) (hl : k.ledger = 0)
    (hkt : k.t = turned (O (.turn k.kid)) (k.S.map fun _ => image a.2 0))
    (h4 : ∀ i ∈ k.S, Holds O k i 0 (r₂ i) ∧ (r₂ i).made = 0 ∧ (r₂ i).count = 0 ∧ (r₂ i).answered = 0 ∧ (r₂ i).ledger = 0)
    (hL : (r₂ 1).L = pair) (hτ : ∃ o ∈ (r₂ 1).opened, o.terms = terms₀) {x₁ x₂ x₃ o₁ o₂ o₃}
    (n₁ : ∀ h c aux, x₁ ≠ Threshold.Command.reshare h c aux) :
    Sure O ((session O Bd M a k).serve (model P).answer (cfg a [.step (0 : Fin 1) 0 (.inr x₃) o₃ [], .step (0 : Fin 1) 0 (.inr x₂) o₂ [],
      .step (0 : Fin 1) 0 (.inl x₁) o₁ []] (one a (r₂ 1) book₀))) (Done O) := by
  have m1 : 1 ∈ k.S := by simp [hS]
  have m2 : 2 ∈ k.S := by simp [hS]
  unfold session
  refine sure_send ⟨by simp, by simp⟩ fun y hy' => ?_
  obtain ⟨op, hy'⟩ : ∃ op, y ∈ (fixed O ((fun x => ((say .nonce x.1, []), x.2)) <$>
      onKey (I := tags) (one a (r₂ 1) book₀) 0 (commit P a 0 op))).support := by
    simp only [act, fixed_bind, fixed_sample, hy] at hy'
    erw [PMF.pure_bind] at hy'
    obtain ⟨op, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy'
    exact ⟨op, h⟩
  obtain ⟨cm, e, ds', sum', q, r₃, r₄, r₅, h5, h6, h7, h8, h9, hop, hκ, hw⟩ :=
    honestSession _ P O a k (fun _ => 0) (fun _ => 0) (ops op) 0 [] M r₂ (by simp [hS, hT]) (by simp [hS]) (by simp) fun i hi => by
      obtain ⟨hh, e1, e2, e3, -⟩ := h4 i hi
      exact ⟨hh, e1 ▸ hcap, e2 ▸ hcap, by omega⟩
  have hq : q.c = sampleInBall (hashOf O q.ct) := by
    simp only [Session.answer] at h8
    split_ifs at h8
    split at h8
    · cases h8
    · cases h8; dsimp only
  have hch : ∀ j, charge q.c j ≤ P.B * 2 ^ 32 := fun j =>
    (hq ▸ (chargeBounds _ j).2).trans (Nat.mul_le_mul_right _ hB)
  have hW : ShortLived.dec (turned q.g q.opened) = 0 := by simp only [hop, image_zero, enc_zero, turned_zero, dec_zero]
  have hE : noise a.2 q.c q.g (O (.turn k.kid)) k.S (fun _ => 0) (fun _ => 0) (ShortLived.dec (turned q.g q.opened)) = 0 := by
    simp only [noise, hW, image_zero, Prod.snd_zero, modq_zero, turned_zero, low_zero, scale_zero, sub_zero, add_zero]
  have hz : (responses q.g (O (.turn k.kid)) q.c k.S (fun _ => 0) fun _ => 0).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp only [response, Prod.fst_zero, rot, scale_zero, add_zero]
  obtain ⟨σ, hσ, hp⟩ := sessionSigns _ P O a Bd k _ 0 [] M e _ _ _ q (fun _ => 0) (fun _ => 0) k.ledger h6 h8 hkt hκ hw
    (fun j => by rw [hl]; simpa using hch j) (by rw [hE, centred_zero]; exact (size_lt_iff (by norm_num)).2 fun _ => by simp)
    (by
      rw [hz, zero_add]
      exact (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun i => by simp only [unit]; split_ifs <;> norm_num))
    (by rw [hE, sub_zero, hw, steered, ← hκ]; simp [weight, hintsFor])
  obtain ⟨⟨-, -, key1, o1, ho1, hS1, -⟩, made1, c1, a1, l1⟩ := h4 1 m1
  obtain ⟨⟨i2, -, -, o2, ho2, -, kid2, -⟩, made2, -⟩ := h4 2 m2
  -- the network's own commitment is that of an honest party
  have own : cm 2 = ((O (.nonce k.kid 2 0)).1, enc P.b (image a.2 0) + (O (.nonce k.kid 2 0)).2) := by
    have := h5 2 m2
    simp only [Gives, commit, Option.mem_def.1 ho2, made2, hcap, if_true, fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure,
      ops] at this
    have := congrArg Prod.fst (pure_inj this)
    rw [← kid2]
    have e : cm 2 = ((O (.nonce o2.kid (r₂ 2).i 0)).1, enc P.b (image a.2 0) + (O (.nonce o2.kid (r₂ 2).i 0)).2) := by
      simpa using this.symm
    exact e.trans (congrArg (fun j : ℕ => (((O (.nonce o2.kid j 0)).1,
      enc P.b (image a.2 0) + (O (.nonce o2.kid j 0)).2) : Dig × Pad P.b)) i2)
  have h5' : Gives O (commit P a 0 op (r₂ 1)) (.ok (cm 1), r₃ 1) := h5 1 m1
  rw [fixed_map, fixed_onKey h5', PMF.pure_bind, PMF.mem_support_pure_iff] at hy'
  subst hy'
  simp only [hS, List.map_cons, List.map_nil, own] at h6 h8
  simp only [say, h6]
  refine sure_given (y := ((.nothing, []), one a (r₃ 1) ⟨update book₀.asked 1 (some _), book₀.bound⟩)) ⟨by simp, by simp⟩ rfl ?_
  have kept : (r₃ 1).L = (r₂ 1).L ∧ (r₃ 1).opened = (r₂ 1).opened ∧ (r₃ 1).key = (r₂ 1).key :=
    of_gives (commit_terms (a := a) 0 op (r₂ 1)) h5'
  have fits : Fits (P := P) (I := tags) a (r₃ 1) (request tags 1 pair ⟨[1, 2], PK.of a k.t, terms₀, [], M⟩) := by
    obtain ⟨o, ho, hτ⟩ := hτ
    obtain rfl : o1 = o := Option.some.inj ((Option.mem_def.1 ho1).symm.trans ho)
    refine ⟨by rw [kept.1, hL]; rfl, ?_⟩
    simp only [Run.vouch, kept.2.1, kept.2.2, Option.mem_def.1 ho1, key1, hS1, hS, hτ, request]
  have h7' := h7 1 m1
  rw [made1] at h7'
  refine sure_given (y := ((.opening op, []), one a (r₄ 1) (Book.revealed ⟨update book₀.asked 1
    (some (request tags 1 pair ⟨[1, 2], PK.of a k.t, terms₀, [], M⟩)), book₀.bound⟩ 1 0 0 (.ok op)))) ⟨by simp, by simp⟩ ?_ ?_
  · simp only [act, one, update_self]
    erw [if_pos ⟨r₃ 1, rfl, fits⟩, fixed_map, fixed_onKey h7', PMF.pure_bind]
    rfl
  have h8' : Session.answer P O a k e [op, 0] = .ok (q, [op, 0]) := h8
  simp only [h8']
  have h9' := (h9 (1, 0) (by simp [hS])).1
  simp only [hS, List.map_cons, List.map_nil] at h9'
  rw [made1, if_pos fun j => by rw [c1, a1, l1]; simpa using hch j] at h9'
  refine sure_given (y := ((.response (response q.g (O (.turn k.kid)) q.c 0 0 0), [.release ()]), one a (r₅ 1)
    (Book.revealed ⟨update book₀.asked 1 (some (request tags 1 pair ⟨[1, 2], PK.of a k.t, terms₀, [], M⟩)), book₀.bound⟩
      1 0 0 (.ok op))))
    ⟨by simp, by simp⟩ ?_ ?_
  · simp only [act, one, Book.revealed, update_self]
    rw [fixed_map]
    erw [fixed_onKey h9', PMF.pure_bind]
    rfl
  have hσ' : (k.combine P a Bd q [response q.g (O (.turn k.kid)) q.c 0 0 0, response q.g (O (.turn k.kid)) q.c 0 0 1]).2 =
      .ok (some σ) := by
    have e : responses q.g (O (.turn k.kid)) q.c k.S (fun _ => 0) (fun _ => 0) =
        [response q.g (O (.turn k.kid)) q.c 0 0 0, response q.g (O (.turn k.kid)) q.c 0 0 1] := by rw [hS]; rfl
    rw [← e]; exact hσ
  simp only [hσ']
  refine sure_given (y := ((.nothing, []), _)) ⟨by simp, by simp⟩ rfl ?_
  refine sure_given (y := ((.nothing, [.signature ([(), ()], σ)]), _)) ⟨by simp, by simp⟩ rfl ?_
  intro z hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
  dsimp only
  refine delivered (σ := σ) M hT ⟨by simp, by simp, by simp, fun _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ h => ?_, fun _ => ?_⟩ ?_
  · simp at h; exact n₁ _ _ _ h.2.2.1.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> cases h <;> simp
  · simp [Threshold.Log.notes]
  · exact accepts_of O hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem relayed_done (hT : P.T = 2) (hcap : 0 < P.cap) (hB : 2402 ≤ P.B) (hs : P.share = pure 0) (hy : P.nonce = pure 0) :
    Sure O ((relayed O Bd M a).serve (model P).answer (cfg a [] ⟨a, (true, ()), [], book₀⟩)) (Done O) := by
  let r₀ (op : Seed) (i : ℕ) : Run Bool P.b := ⟨0, pair, O (.list pair), i, 0, ops op i,
    (O (.share (O (.list pair)) i (ops op i))).1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  let offers (op : Seed) (i : ℕ) : Dig × Vec 6 Fq := ((O (.share (O (.list pair)) i (ops op i))).1,
    image a.2 0 + (O (.share (O (.list pair)) i (ops op i))).2)
  unfold relayed
  refine sure_send ⟨by simp, by simp⟩ fun y hy' => ?_
  obtain ⟨op, rfl⟩ : ∃ op, y = ((.share (offers op 1), []), one a (r₀ op 1) book₀) := by
    simp only [act] at hy'
    rw [if_pos ⟨rfl, by simp [committee, pair, Committee.Ok], hT.symm, rfl⟩] at hy'
    simp only [fixed_bind, fixed_sample, hs] at hy'
    erw [PMF.pure_bind] at hy'
    obtain ⟨op, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy'
    erw [PMF.pure_bind] at h
    exact ⟨op, (PMF.mem_support_pure_iff _ _).1 h⟩
  obtain ⟨o, ds, sum, k, r₁, r₂, h1, h2, h3, h4, hS, -, hl, hkt, -⟩ :=
    honestKey _ P O a pair [1, 2] (fun _ => 0) (fun _ => 0) (ops op) 0 terms₀ (r₀ op) (offers op) hT.symm
      (by simp [Rising, pair]) (by simp [Terms.Fit, terms₀]) fun _ _ => rfl
  have h1' : Opening.new P O pair [1, 2] [offers op 1, ((O (.share (O (.list pair)) 2 0)).1,
      image a.2 0 + (O (.share (O (.list pair)) 2 0)).2)] 0 terms₀ = .ok (o, [1, 2], ds, 0, sum) := h1
  simp only [h1']
  have h2' : Gives O («open» P [1, 2] ds 0 sum terms₀ (r₀ op 1)) (.ok op, r₁ 1) := h2 1 (by simp)
  refine sure_given (y := ((.opening op, []), one a (r₁ 1) book₀)) ⟨by simp, by simp⟩ ?_ ?_
  · simp only [act]
    rw [fixed_map, fixed_onKey h2', PMF.pure_bind]
    rfl
  have h3' : o.finish P O pair [op, 0] = .ok (k, [op, 0]) := h3
  simp only [h3']
  have h4' : Gives O (finish P a [op, 0] (r₁ 1)) (.ok (k.vouchString O a pair), r₂ 1) := (h4 1 (by simp)).1
  refine sure_given (y := ((.vouch (), []), one a (r₂ 1) book₀)) ⟨by simp, by simp⟩ ?_ ?_
  · simp only [act, fixed_bind]
    erw [fixed_onKey h4', PMF.pure_bind]
    rfl
  have k₁ := of_gives (open_terms [1, 2] ds 0 sum terms₀ (r₀ op 1)) h2'
  have k₂ := of_gives (finish_terms (a := a) [op, 0] (r₁ 1)) h4'
  exact session_done Bd M hT hcap hB hy hS hl (by rw [hS]; exact hkt) (fun i hi => (h4 i (hS ▸ hi)).2) (k₂.1.trans k₁.1)
    (k₂.2 ▸ k₁.2 rfl) fun _ _ _ h => by cases h

theorem reaches : Reaches := fun P O Bd M hT hcap hB hs hy => by
  have sure : fixed O ((model P).game ∅ (model P).delivered (network O Bd M)) = .pure True := by
    rw [Threshold.Model.game, play_eq, fixed_bind, fixed_bind, fixed_sample, PMF.bind_bind]
    refine (congrArg (PMF.bind _) (funext fun a => ?_)).trans (PMF.bind_const _ _)
    refine Eq.trans ?_ (PMF.bind_const (fixed O ((relayed O Bd M a).serve (model P).answer
      (cfg a [] ⟨a, (true, ()), [], book₀⟩))) (PMF.pure True))
    ext v
    simp only [PMF.bind_apply]
    refine tsum_congr fun y => ?_
    by_cases h : y ∈ (fixed O ((relayed O Bd M a).serve (model P).answer (cfg a [] ⟨a, (true, ()), [], book₀⟩))).support
    · exact congrArg₂ _ rfl (congrArg (fun p : PMF Prop => p v) (relayed_done Bd M hT hcap hB hs hy y h))
    · have z := (PMF.apply_eq_zero_iff _ _).2 h
      erw [z]; simp
  unfold Threshold.Model.Reaches Threshold.Model.adv Env.Pr
  rw [Ladder.law_fixed, sure]
  simp
end Nilas.Shared.Witness
