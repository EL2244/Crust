import SeedEngine.Setup.Proof.Asked
/-! Moving all copies of hidden keys by a fixed function of name and set changes no message and no decision. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open SeedEngine.Keyed (answering)
open scoped ENNReal
variable {G : Setting} {L O α : Type}

/-! ## The honest parties on a whole table -/

/-- The honest parties on fixed answers. -/
def onFn (f : Fn G L) (c : G.Call L) (s : G.State L) : PMF (c.Ans × G.State L) := fixed f (honest c s)

theorem fixed_seq {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
theorem fixed_serve {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve k s) = lawWith (fun c s => fixed g (k c s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask c f ih => simp only [Prog.serve, fixed_seq, lawWith, ih]
theorem fixed_plain (g : (y : O × G.Plain) → y.2.Ans) (p : G.Code (G.Link O) α) : fixed g (p.via plain) = fixed (pull g) p := by
  induction p with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.via, fixed, ih]
  | ask y f ih =>
    have : fixed g (plain y) = .pure (pull g y) := by unfold plain reach pull; split_ifs <;> rfl
    simp only [Prog.via, fixed_seq, this, PMF.pure_bind, fixed, ih]

instance [Fintype O] : ∀ y : O × G.Plain, Fintype y.2.Ans := fun y => Label.fin G y.2.label
instance : ∀ y : O × G.Plain, Nonempty y.2.Ans := fun y => Label.some G y.2.label

/-- The middle game on a table that is drawn whole. -/
theorem mid_eager [Fintype O] (A : Player G O α) (ψ : α × G.State (G.Link O) → ℝ≥0∞) :
    mean (lawWith mid A (blank G _, fun _ => none)) (fun r => ψ (r.1, r.2.1)) =
      mean (unif ((y : O × G.Plain) → y.2.Ans)) fun g => mean (lawWith (onFn (pull g)) A (blank G _)) ψ := by
  have := mean_lawWith_serve (ro fun y : O × G.Plain => unif y.2.Ans) (fun c s => (honest c s).via plain) A (blank G _)
    (fun _ => none) fun r => ψ r.1
  refine this.symm.trans ((ro_eager _ _ ψ).trans (mean_congr _ fun g _ => ?_))
  rw [fill_none, fixed_serve]
  simp only [fixed_plain]; rfl

/-- A move that draws no salt is the answer of the honest parties. -/
theorem Move.onFn {f : Fn G L} {s c a s' W} (h : Move f s c a s' W) (n : ∀ m i τ, c = .inl (.start m i τ) → ¬ Acts s c) :
    onFn f c s = .pure (a, s') := by
  rcases honest_move s c with ⟨m, i, τ, e, k⟩ | ⟨nd, k⟩
  · exact absurd k (n m i τ e)
  refine (fixed_eval (g := f) nd).trans ?_
  have k := k f
  generalize {y | y ∈ asked f (honest c s)} = W' at k
  generalize eval f (honest c s) = u at k ⊢
  obtain ⟨b, t⟩ := u
  dsimp only at k
  congr 1
  cases h with
  | idle _ i =>
    cases k with
    | idle => rfl
    | start _ _ _ _ a b c => exact absurd ⟨a, b, c⟩ i
    | name _ _ _ _ e | deal _ _ _ _ _ e => exact absurd ⟨_, _, e⟩ i
    | echo _ _ _ _ e | finish _ _ _ e | result _ _ e => exact absurd ⟨_, e⟩ i
    | read _ _ _ _ e d => exact absurd ⟨_, e, d⟩ i
  | start m i τ _ h1 h2 h3 => exact absurd ⟨h1, h2, h3⟩ (n m i τ rfl)
  | name _ _ _ _ e =>
    cases k with
    | idle _ i => exact absurd ⟨_, _, e⟩ i
    | name _ _ _ _ d => cases e.symm.trans d; rfl
  | deal _ _ _ _ _ e q =>
    cases k with
    | idle _ i => exact absurd ⟨_, _, e⟩ i
    | deal _ _ _ _ _ d q' => cases e.symm.trans d; rw [q, q']
  | echo _ _ _ _ e q =>
    cases k with
    | idle _ i => exact absurd ⟨_, e⟩ i
    | echo _ _ _ _ d q' => cases e.symm.trans d; rw [q, q']
  | finish _ _ _ e =>
    cases k with
    | idle _ i => exact absurd ⟨_, e⟩ i
    | finish _ _ _ d => cases e.symm.trans d; rfl
  | result _ _ e =>
    cases k with
    | idle _ i => exact absurd ⟨_, e⟩ i
    | result _ _ d => cases e.symm.trans d; rfl
  | read _ _ _ _ e q =>
    cases k with
    | idle _ i => exact absurd ⟨_, e, q⟩ i
    | read _ _ _ _ d => cases e.symm.trans d; rfl

/-! ## The moved tables and states -/
section Move
variable (δ : G.Dg → G.S → G.K)

/-- The amount by which copies of the key of a set move. -/
def lift (x : G.Named) (U : G.S) : G.K := if Hidden x.1 U then δ (G.hashName x) U else 0
/-- The amounts at the sets that hold both parties. -/
def mask (x : G.Named) (j l : G.H) : G.S → G.K := fun U => if U ∈ common x.1 j l then lift δ x U else 0

theorem lift_neg (x : G.Named) (U) : lift (-δ) x U = -lift δ x U := by unfold lift; split_ifs <;> simp
theorem mask_neg (x : G.Named) (j l) : mask (-δ) x j l = -mask δ x j l := by
  funext U; simp only [mask, Pi.neg_apply, lift_neg]; split_ifs <;> simp
theorem mask_comm (x : G.Named) (j l) : mask δ x j l = mask δ x l j := by unfold mask; rw [common_comm]
theorem lift_open {x : G.Named} {U j l} (hj : j ∈ G.members x.1 U) (hl : l ∈ G.members x.1 U) (q : ¬ Quiet s(j, l)) :
    lift δ x U = 0 := if_neg fun h => q fun a ha => by
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  exacts [h _ hj, h _ hl]
theorem mask_open {x : G.Named} {j l} (q : ¬ Quiet s(j, l)) : mask δ x j l = 0 := by
  funext U; unfold mask; split_ifs with h
  · simp only [common, mem_filter] at h; exact lift_open δ h.2.1 h.2.2 q
  · rfl

/-- The answer for a use in the set-up. -/
def own (g : (y : O × G.Plain) → y.2.Ans) (o : O) (x : G.Named) (a : Sym2 G.H) (w : G.Own (G.S → G.K)) : G.K := g (o, x, a, .inl w)

/-- The moved answer for a use in the set-up. -/
def turnOwn (g : (y : O × G.Plain) → y.2.Ans) (o : O) (x : G.Named) (a : Sym2 G.H) : G.Own (G.S → G.K) → G.K
  | .key U => own g o x a (.key U) + lift δ x U
  | .send U j v => own g o x a (.send U j v) - lift δ x U
  | .echo j v c => own g o x a (.echo j v (c - mask δ x j v))

/-- The moved table. -/
def turn (g : (y : O × G.Plain) → y.2.Ans) : (y : O × G.Plain) → y.2.Ans
  | (o, x, a, .inl w) => turnOwn δ g o x a w
  | (o, x, a, .inr y) => g (o, x, a, .inr y)

theorem own_turn (g : (y : O × G.Plain) → y.2.Ans) (o x a w) : own (turn δ g) o x a w = turnOwn δ g o x a w := rfl
theorem turn_neg (g : (y : O × G.Plain) → y.2.Ans) : turn (-δ) (turn δ g) = g := by
  funext ⟨o, x, a, w⟩
  rcases w with w | y
  · show turnOwn (-δ) (turn δ g) o x a w = own g o x a w
    cases w <;> simp [turnOwn, own_turn, lift_neg, mask_neg]
  · rfl
/-- The move of tables is one to one. -/
def turnEquiv : Equiv.Perm ((y : O × G.Plain) → y.2.Ans) :=
  ⟨turn δ, turn (-δ), turn_neg δ, fun g => by simpa using turn_neg (-δ) g⟩

/-- A run with the keys at the sets `P` moved. -/
def lifted (r : G.Live L) (P : G.S → Prop) : G.Live L :=
  ⟨r.party, r.named, r.links, fun U => r.keys U + if P U then lift δ r.named U else 0⟩
/-- A run that holds all its keys, moved. -/
abbrev whole (r : G.Live L) : G.Live L := lifted δ r fun U => r.party ∈ G.members r.named.1 U
/-- The moved run. -/
def liftRun : G.Run L → G.Run L
  | .dealt r => .dealt (lifted δ r fun U => Derives r.named.1 U r.party)
  | .echoed r => .echoed (whole δ r)
  | .stored r => .stored (whole δ r)
  | .failed r => .failed (whole δ r)
  | u => u
/-- The moved state. -/
def liftAll (s : G.State L) : G.State L := fun m => liftRun δ (s m)

theorem liftAll_update (s : G.State L) (m u) : liftAll δ (update s m u) = update (liftAll δ s) m (liftRun δ u) :=
  comp_update (liftRun δ) s m u
theorem heads_lift (s : G.State L) : heads (liftAll δ s) = heads s := by
  funext m; simp only [heads, liftAll]; cases s m <;> rfl
theorem acts_lift {s : G.State L} {c : G.Call L} (h : Acts (liftAll δ s) c) : Acts s c := by
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, _⟩ | ⟨m, _⟩ | ⟨m, _⟩) | (m | ⟨m, l, y⟩) <;>
    simp only [Acts, liftAll] at h ⊢ <;> cases e : s m <;> simp_all [liftRun]
  exact h

variable (g : (y : O × G.Plain) → y.2.Ans) (r : G.Live (G.Link O)) (P : G.S → Prop)

theorem get_quiet {l} (q : Quiet s(r.party, l)) (w) : get (pull g) r l w = own g (r.links l).1 r.named s(r.party, l) w := if_pos q
theorem get_open {l} (q : ¬ Quiet s(r.party, l)) (w) :
    get (pull g) r l w = (r.links l).2 (G.hashName r.named, s(r.party, l), .inl (w.hashed r.named)) := if_neg q
theorem get_key {l U} (hj : r.party ∈ G.members r.named.1 U) (hl : l ∈ G.members r.named.1 U) :
    get (pull (turn δ g)) r l (.key U) = get (pull g) r l (.key U) + lift δ r.named U := by
  by_cases q : Quiet s(r.party, l)
  · rw [get_quiet _ _ q, get_quiet _ _ q]; rfl
  · rw [get_open _ _ q, get_open _ _ q, lift_open δ hj hl q, add_zero]
theorem get_send {l U a b} (hj : r.party ∈ G.members r.named.1 U) (hl : l ∈ G.members r.named.1 U) :
    get (pull (turn δ g)) r l (.send U a b) = get (pull g) r l (.send U a b) - lift δ r.named U := by
  by_cases q : Quiet s(r.party, l)
  · rw [get_quiet _ _ q, get_quiet _ _ q]; rfl
  · rw [get_open _ _ q, get_open _ _ q, lift_open δ hj hl q, sub_zero]
theorem get_echo {l a b c} (e : mask δ r.named a b = mask δ r.named r.party l) :
    get (pull (turn δ g)) r l (.echo a b (c + mask δ r.named r.party l)) = get (pull g) r l (.echo a b c) := by
  by_cases q : Quiet s(r.party, l)
  · rw [get_quiet _ _ q, get_quiet _ _ q, own_turn, turnOwn, e, add_sub_cancel_right]
  · rw [get_open _ _ q, get_open _ _ q, mask_open δ q, add_zero]
theorem get_lifted (f : Fn G L) (r : G.Live L) (l w) : get f (lifted δ r P) l w = get f r l w := rfl
theorem both_whole (r : G.Live L) (l) : (whole δ r).both l = r.both l + mask δ r.named r.party l := by
  funext U
  simp only [Live.both, lifted, mask, Pi.add_apply]
  split_ifs with a b
  · rfl
  · simp only [common, mem_filter] at a; exact absurd a.2.1 b
  · simp

variable (ok : G.Ok)
include ok
theorem partner_mem {τ U i} (h : Derives τ U i) : partner τ U i ∈ G.members τ U := by
  obtain ⟨a, b, -⟩ := (ok τ U).2 ⟨_, h.1⟩
  unfold partner; split_ifs <;> assumption
theorem derived_turn (i x links) : derived (pull (turn δ g)) ⟨i, x, links, 0⟩ =
    lifted δ (derived (pull g) ⟨i, x, links, 0⟩) fun U => Derives x.1 U i := by
  simp only [derived, lifted, Live.mk.injEq, true_and]
  funext U
  split_ifs with h
  · exact get_key δ g _ h.1 (partner_mem ok h)
  · simp
theorem padded_turn : padded (pull (turn δ g)) (lifted δ r fun U => Derives r.named.1 U r.party) = padded (pull g) r := by
  funext v U
  by_cases h : r.party = G.maker r.named.1 U ∧ Gets r.named.1 U v
  · have d : Derives r.named.1 U r.party := ⟨h.1 ▸ ((ok _ U).2 ⟨_, h.2.1⟩).1, .inl h.1⟩
    refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    show r.keys U + (if Derives r.named.1 U r.party then lift δ r.named U else 0) + get _ r v (.send U r.party v) = _
    rw [if_pos d, get_send δ g r d.1 h.2.1]; abel
  · exact (if_neg h).trans (if_neg h).symm
theorem taken_turn (got) : taken (pull (turn δ g)) (lifted δ r fun U => Derives r.named.1 U r.party) got =
    whole δ (taken (pull g) r got) := by
  refine congrArg (Live.mk r.party r.named r.links) (funext fun U => ?_)
  show (if Gets r.named.1 U r.party then got U - get (pull (turn δ g)) r (G.maker r.named.1 U) (.send U (G.maker r.named.1 U) r.party)
    else r.keys U + if Derives r.named.1 U r.party then lift δ r.named U else 0) =
    (if Gets r.named.1 U r.party then got U - get (pull g) r (G.maker r.named.1 U) (.send U (G.maker r.named.1 U) r.party)
      else r.keys U) + @ite _ (r.party ∈ G.members r.named.1 U) (propDecidable _) (lift δ r.named U) 0
  by_cases h : Gets r.named.1 U r.party
  · rw [if_pos h, if_pos h, if_pos h.1, get_send δ g r h.1 ((ok _ U).2 ⟨_, h.1⟩).1]; abel
  · rw [if_neg h, if_neg h]
    by_cases k : r.party ∈ G.members r.named.1 U
    · rw [if_pos k, if_pos ⟨k, by_contra fun n => h ⟨k, fun e => n (.inl e), fun e => n (.inr e)⟩⟩]
    · rw [if_neg k, if_neg fun d : Derives .. => k d.1]
omit ok
theorem tags_turn : tags (pull (turn δ g)) (whole δ r) = tags (pull g) r := by
  funext l
  simp only [tags, both_whole, get_lifted]
  exact if_congr Iff.rfl (get_echo δ g r rfl) rfl
theorem passes_turn (macs) : Passes (pull (turn δ g)) (whole δ r) macs = Passes (pull g) r macs := by
  simp only [Passes, both_whole, get_lifted]
  exact propext (forall₂_congr fun l _ => by rw [← get_echo δ g r (mask_comm ..)]; rfl)
theorem result_whole (r : G.Live L) : (whole δ r).result = moved (δ r.head.name) r.result := by
  simp only [Live.result, moved, Result.mk.injEq]
  refine ⟨rfl, funext fun U => ?_⟩
  simp only [lifted, lift, Live.head]
  split_ifs <;> simp_all

/-- The call with its result moved. -/
abbrev once (c : G.Call L) : Prog (G.Call L) Call.Ans c.Ans := (moving c).via (answering δ)

theorem law_once (h : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L)) (c : G.Call L) (s) (n : ∀ m, c ≠ .inr (.result m)) :
    lawWith h (once δ c) s = h c s := by
  rcases c with c | (m | ⟨m, l, y⟩)
  · exact lawWith_call h _ s
  · exact absurd rfl (n m)
  · exact lawWith_call h _ s
theorem law_step (h : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L)) (c : G.Step L) (s) :
    lawWith h (once δ (.inl c)) s = h (.inl c) s := law_once δ h _ s nofun
theorem law_read (h : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L)) (m l y s) :
    lawWith h (once δ (.inr (.read m l y))) s = h (.inr (.read m l y)) s := law_once δ h _ s nofun
theorem law_result (h : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L)) (m s) :
    lawWith h (once δ (.inr (.result m))) s =
      (h (.inr (.result m)) s).map fun r => (Option.map (fun a : G.Result => moved (δ a.name) a) r.1, r.2) := by
  refine congrArg (h (.inr (.result m)) s).bind (funext fun r => ?_)
  obtain ⟨_ | a, t⟩ := r <;> rfl

include ok in
/-- One call on the moved table and state. -/
theorem step_turn (c : G.Call (G.Link O)) (s : G.State (G.Link O)) :
    (lawWith (onFn (pull g)) (once δ c) s).map (fun r => (r.1, liftAll δ r.2)) = onFn (pull (turn δ g)) c (liftAll δ s) := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨nd, k⟩
  · have a' : liftAll δ s m = .unused := by rw [liftAll, a]; rfl
    rw [law_step, onFn, onFn, honest_start a b d, honest_start a' b d]
    show PMF.map _ (PMF.bind _ _) = PMF.bind _ _
    simp only [PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    show PMF.map _ (PMF.pure _) = PMF.pure _
    rw [PMF.pure_map, liftAll_update]; rfl
  have e : onFn (pull g) c s = .pure (eval (pull g) (honest c s)) := fixed_eval _ nd
  have k := k (pull g)
  generalize {y | y ∈ asked (pull g) (honest c s)} = W at k
  generalize eval (pull g) (honest c s) = u at k e
  obtain ⟨b, t⟩ := u
  dsimp only at k
  cases k with
  | idle _ i =>
    rw [(Move.idle c fun h => i (acts_lift δ h)).onFn fun _ _ _ _ h => i (acts_lift δ h)]
    by_cases n : ∃ m, c = .inr (.result m)
    · obtain ⟨m, rfl⟩ := n
      rw [law_result, e, PMF.pure_map, PMF.pure_map]; rfl
    · rw [law_once _ _ _ _ fun m h => n ⟨m, h⟩, e, PMF.pure_map]
  | start m i τ a h1 h2 h3 =>
    rw [honest_start h1 h2 h3] at nd; exact nd.elim
  | name m salts i τ h =>
    rw [law_step, e, PMF.pure_map, liftAll_update,
      (Move.name m salts i τ (by rw [liftAll, h]; rfl)).onFn nofun]; rfl
  | deal m links i x r h q =>
    rw [law_step, e, PMF.pure_map, liftAll_update,
      (Move.deal m links i x _ (by rw [liftAll, h]; rfl) rfl).onFn nofun, derived_turn δ g ok, q]
    exact congrArg (fun a => PMF.pure (some a, _)) (padded_turn δ g _ ok).symm
  | echo m got u r h q =>
    rw [law_step, e, PMF.pure_map, liftAll_update,
      (Move.echo m got _ _ (by rw [liftAll, h]; rfl) rfl).onFn nofun, taken_turn δ g u ok, tags_turn, q]; rfl
  | finish m macs r h =>
    rw [law_step, e, PMF.pure_map, liftAll_update,
      (Move.finish m macs _ (by rw [liftAll, h]; rfl)).onFn nofun, passes_turn]
    split_ifs <;> rfl
  | result m r h =>
    rw [law_result, e, PMF.pure_map, PMF.pure_map, (Move.result m _ (by rw [liftAll, h]; rfl)).onFn nofun, result_whole]; rfl
  | read m l y r h q =>
    rw [law_read, e, PMF.pure_map, (Move.read m l y (whole δ r) (by rw [liftAll, h]; rfl) q).onFn nofun]; rfl
end Move

/-- **Moving hidden keys by a fixed function changes nothing.** -/
theorem shift [Fintype O] (ok : G.Ok) : Shift G O := fun α A δ φ => by
  rw [mid_eager A fun r => φ r.1 (heads r.2), mid_eager (movedBy δ A) fun r => φ r.1 (heads r.2),
    ← mean_unif_equiv (turnEquiv δ)]
  refine mean_congr _ fun g _ => ?_
  have := lawWith_abs (h := fun c s => lawWith (onFn (pull g)) (once δ c) s) (liftAll δ) (step_turn δ g ok) A (blank G _)
  rw [movedBy, via_via, lawWith_via]
  refine (congrArg (mean · _) this.symm).trans ?_
  simp only [mean_map, heads_lift]

end SeedEngine.Setup.Proof
