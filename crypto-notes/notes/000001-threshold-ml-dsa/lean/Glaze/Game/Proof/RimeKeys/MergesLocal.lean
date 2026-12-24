import Glaze.Game.Statement.RimeKeysClaims
import Glaze.Game.Proof.Sessions.Runs
/-! # A step of a session reads and writes one pool and one run -/
noncomputable section
namespace Glaze.Game.RimeKeys.Merging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
variable {Γ : Setting}

theorem serve_on {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} {ok : Q → Prop} (e : ∀ x s, ok x → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    {P : α → Prop} {p : Prog Q R α} (hp : Runs ok P p) (s : σ) : p.serve h' (abs s) = (fun r => (r.1, abs r.2)) <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind]; exact congrArg _ (funext fun b => ih b (hp b) s)
  | hc x k ih =>
    simp only [serve_seq, serve_call, ← e x s hp.1, bind_map_left, map_bind]; exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
theorem done {Q α : Type} {R : Q → Type} {ok : Q → Prop} {a : α} : Runs ok (fun _ => True) (pure a : Prog Q R α) := trivial
theorem andThen {Q α β : Type} {R : Q → Type} {ok : Q → Prop} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Runs ok (fun _ => True) p)
    (hf : ∀ a, Runs ok P (f a)) : Runs ok P (p >>= f) := h.bind fun a _ => hf a
theorem mapped {Q α β : Type} {R : Q → Type} {ok : Q → Prop} {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Runs ok (fun _ => True) p)
    (hf : ∀ a, P (f a)) : Runs ok P (f <$> p) := h.bind fun a _ => hf a
theorem runs_members {Q α : Type} {R : Q → Type} {ok : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Runs ok (fun _ => True) (f l)) : Runs ok (fun _ => True) (forMembers S d f) :=
  (Runs.each (P := fun _ _ => True) fun l => Runs.ite (fun _ => h l) fun _ => done).mono (fun _ => id) fun _ _ => trivial
theorem runs_each {Q α : Type} {R : Q → Type} {ok : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α}
    (h : ∀ l, Runs ok (fun _ => True) (f l)) : Runs ok (fun _ => True) (each n f) :=
  (Runs.each (P := fun _ _ => True) h).mono (fun _ => id) fun _ _ => trivial

/-! ## Grafts: the parts of the second state for one pool and one run, in the first state -/
variable (id : B32) (run : ℕ)
def graftL (l l' : Ledger Γ) : Ledger Γ := ⟨update l.approved run (l'.approved run), update l.pools id (l'.pools id)⟩
def pick {β : Type} (f f' : B32 × ℕ → β) (z : B32 × ℕ) : β := if z.1 = id then f' z else f z
def graftV (v v' : Vault Γ) : Vault Γ := ⟨v'.key, v'.pair, pick id v.listed v'.listed, pick id v.drawn v'.drawn, pick id v.seed v'.seed⟩
def graftR (s s' : Rounds Γ) : Rounds Γ := update s id (s' id)
def graftK (k : Kept) (k' : Kept × Option Opening) : Kept × Option Opening := ((update k.1 id (k'.1.1 id), update k.2 id (k'.1.2 id)), k'.2)
def graft₂ (s s' : State₂ Γ) : State₂ Γ := ((s'.1.1, graftL id run s.1.2.1 s'.1.2.1, graftV id s.1.2.2 s'.1.2.2), graftR id s.2 s'.2)
def graft (s s' : (scheme₃ Γ).State) : (scheme₃ Γ).State := (graft₂ id run s.1 s'.1, (graftK id s.2 (s'.2, none)).1)

/-! ## The checks -/
def inPool : In Γ → B32
  | .join id .. | .ready id | .commit id _ | .reveal id .. | .score id .. | .prove id .. | .answer id _ => id
def opOk : Op Γ → Prop
  | .hash _ | .ora _ => True
  | .join id' .. | .tag id' | .commit id' .. | .open id' .. | .score id' .. | .prove id' .. | .check id' _ | .respond id' .. => id' = id
variable {id run} (l l' : Ledger Γ)
theorem pools_graft : (graftL id run l l').pools id = l'.pools id := update_self ..
theorem approved_graft : (graftL id run l l').approved run = l'.approved run := update_self ..
theorem put_graft (a) : { graftL id run l l' with pools := update (graftL id run l l').pools id a } =
    graftL id run l { l' with pools := update l'.pools id a } := by simp only [graftL, update_idem, update_self]
theorem staged_graft (p b s) : (graftL id run l l').staged id p b s = graftL id run l (l'.staged id p b s) := put_graft ..
theorem control_graft (k : Public) (i : Party Γ.ρ) (x : In Γ) (e : inPool x = id) :
    control k i run (.inr x) (graftL id run l l') = (fun r => (r.1, graftL id run l r.2)) <$> control k i run (.inr x) l' := by
  cases x <;> cases e <;> simp only [inPool, control, pools_graft, approved_graft, put_graft, staged_graft]
  · split
    · simp only [map_bind]; refine congrArg _ (funext fun b => ?_); split <;> rfl
    · rfl
  · split
    · simp only [map_bind, map_pure]; refine congrArg _ (funext fun b => ?_); split <;> rfl
    · rfl
  · split
    · split
      · simp only [map_bind, map_pure]
      · rfl
    · rfl
  · split
    · split
      · simp only [map_bind, map_pure]
      · rfl
    · rfl
  · split
    · split
      · simp only [map_bind]; refine congrArg _ (funext fun b => ?_); split
        · simp only [map_bind, map_pure]
        · rfl
      · rfl
    · rfl
  · split
    · split
      · split
        · split
          · simp only [map_bind]; refine congrArg _ (funext fun b => ?_); split <;> rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · split
    · split
      · simp only [map_bind]; refine congrArg _ (funext fun b => ?_); split
        · simp only [map_bind, map_pure]
        · rfl
      · rfl
    · rfl
theorem runs_digest (k M) : Runs (opOk (Γ := Γ) id) (fun _ => True) (digest (fun x => op (.hash x)) k M) := ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem runs_steer (k mu x) : Runs (opOk (Γ := Γ) id) (fun _ => True) (steer k mu x) := by
  unfold steer challenges
  exact andThen (runs_each fun _ => .call trivial) fun _ => andThen (runs_each fun _ => mapped (.call trivial) fun _ => trivial) fun _ => done
theorem runs_op (x : Op Γ) (h : opOk id x) : Runs (opOk id) (fun _ => True) (op x) := .call h
theorem control_runs (k : Public) (i : Party Γ.ρ) (x : In Γ) (e : inPool x = id) : Runs (opOk id) (fun _ => True) (control k i run (.inr x) l) := by
  cases x <;> cases e <;> simp only [inPool, control] <;>
    repeat' first
      | with_reducible exact done | with_reducible exact runs_digest .. | with_reducible exact runs_steer ..
      | with_reducible refine runs_members fun _ => ?_ | with_reducible refine runs_each fun _ => ?_ | with_reducible refine mapped ?_ fun _ => trivial
      | with_reducible refine andThen ?_ fun _ => ?_ | split
      | exact runs_op _ trivial | exact runs_op _ rfl | exact Runs.elim (fun _ => done) fun _ _ => runs_op _ rfl

/-! ## The secrets -/
def askOk (id : B32) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inl _ => True | .inr x => x.pool = id
theorem pick_at {β : Type} (f f' : B32 × ℕ → β) (n) : pick id f f' (id, n) = f' (id, n) := if_pos rfl
theorem operate_graft (k : Public) (i : Party Γ.ρ) (v : Vault Γ) (x : Op Γ) (v' : Vault Γ) (e : opOk id x) :
    (fun r => (r.1, graftV id v r.2)) <$> operate k i x v' = operate k i x (graftV id v v') := by
  cases x with
  | join id' S B =>
    cases e
    simp only [operate, graftV, map_bind]
    refine congrArg _ (funext fun b => ?_)
    split
    · simp only [map_bind]
      refine congrArg _ (funext fun d => ?_)
      split
      · simp only [map_bind, map_pure]
        refine congrArg _ (funext fun _ => congrArg (fun a => pure (true, Vault.mk _ _ a _ _)) (funext fun z => ?_))
        simp only [pick]; split <;> rfl
      · rfl
    · rfl
  | commit id' S b =>
    cases e
    simp only [operate, graftV, map_bind, map_pure, pick_at]
    refine congrArg _ (funext fun sd => congrArg _ (funext fun cm => congrArg _ (funext fun r => congrArg (fun a => pure (_, a)) ?_)))
    congr 1 <;> funext z <;> simp only [pick]
    · by_cases c : z.1 = id
      · simp only [c, if_true]
      · rw [if_neg c, dif_neg (by rintro ⟨n, rfl⟩; exact c rfl), if_neg c]
    · by_cases c : z = (id, b)
      · subst c; simp
      · simp only [update_of_ne c, pick]
  | score id' S n c =>
    cases e
    simp only [operate, graftV, map_bind, pick_at]
    refine congrArg _ (funext fun b => ?_)
    split
    · simp only [Functor.map_map]
    · rfl
  | respond id' S n ct c os => cases e; simp only [operate, map_bind, map_pure, graftV, pick_at]
  | «open» id' b w => cases e; simp only [operate, map_pure, graftV, pick_at]
  | prove id' n ct c o => cases e; simp only [operate, Functor.map_map, graftV]; rw [pick_at]
  | _ => simp only [operate, Functor.map_map]
theorem runs_ask (x : Ask Γ) (h : x.pool = id) : Runs (askOk id) (fun _ => True) (ask x) := .call h
theorem runs_ora (z : Ora Γ) : Runs (askOk id) (fun _ => True) (ora z) := .call trivial
theorem operate_runs (k : Public) (i : Party Γ.ρ) (x : Op Γ) (v : Vault Γ) (e : opOk id x) :
    Runs (askOk id) (fun r => r.2.key = v.key ∧ r.2.pair = v.pair) (operate k i x v) := by
  cases x <;> (try cases e) <;> simp only [operate, masks] <;>
    repeat' first
      | with_reducible exact done | with_reducible exact Runs.pure ⟨rfl, rfl⟩ | with_reducible exact runs_ora _ | with_reducible exact Runs.sample _
      | with_reducible refine runs_members fun _ => ?_ | with_reducible refine runs_each fun _ => ?_ | with_reducible refine mapped ?_ fun _ => trivial
      | with_reducible refine mapped ?_ fun _ => ⟨rfl, rfl⟩ | with_reducible refine andThen ?_ fun _ => ?_ | split
      | exact runs_ora _ | exact runs_ask _ rfl | exact Runs.call trivial

/-! ## The answers to the calls of the check -/
def boardOk (id : B32) : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop
  | .inr (.take id' ..) | .inr (.commit id' _) => id' = id
  | .inr (.prove r ..) | .inr (.verify r _) => r.1 = id
  | _ => True
theorem rounds_graft (s s' : Rounds Γ) : graftR id s s' id = s' id := update_self ..
theorem round_graft (s s' : Rounds Γ) (a) : update (graftR id s s') id a = graftR id s (update s' id a) := by
  simp only [graftR, update_idem, update_self]
theorem adapt_graft (i : Party Γ.ρ) (pair sent) (s : Rounds Γ) (x) (s' : Rounds Γ) (e : askOk id x) :
    (fun r => (r.1, graftR id s r.2)) <$> adapt i pair sent x s' = adapt i pair sent x (graftR id s s') := by
  rcases x with (x | z) | x
  · simp only [adapt, Functor.map_map]
  · simp only [adapt, Functor.map_map]
  cases x with
  | join id' S B =>
    cases e
    simp only [adapt, map_bind, Ask.pool, round_graft]
    refine congrArg _ (funext fun o => ?_)
    cases o
    · rfl
    · simp only [map_bind, map_pure]
  | check id' y =>
    cases e
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [adapt, Ask.pool, rounds_graft]
    generalize s' _ = r; cases r
    · rfl
    · dsimp only; cases sent l
      · rfl
      · simp only [Option.elim_some, map_bind, Functor.map_map]
  | toss => simp only [adapt]; rfl
  | _ =>
    cases e
    simp only [adapt, Ask.pool, rounds_graft, round_graft]
    generalize s' _ = r; cases r
    all_goals first | rfl | simp only [map_bind, map_pure, Functor.map_map, round_graft]
theorem runs_ask₂ (x : Ask₂ Γ) (h : boardOk id (.inr x)) : Runs (boardOk id) (fun _ => True) (ask₂ x) := .call h
theorem runs_ora₂ (z : Ora₂ Γ) : Runs (boardOk id) (fun _ => True) (ora₂ z) := .call trivial
theorem adapt_runs (i : Party Γ.ρ) (pair sent x) (s : Rounds Γ) (e : askOk id x) : Runs (boardOk id) (fun _ => True) (adapt i pair sent x s) := by
  rcases x with (x | z) | x
  · exact mapped (.call trivial) fun _ => trivial
  · exact mapped (.call trivial) fun _ => trivial
  cases x with
  | join id' S B =>
    cases e
    refine andThen (runs_ask₂ _ rfl) fun o => ?_
    cases o
    exacts [done, andThen (runs_each fun _ => runs_members fun _ => runs_ora₂ _) fun _ => done]
  | check id' y =>
    cases e
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [adapt, Ask.pool]
    generalize s _ = r; cases r
    exacts [done, Runs.elim (fun _ => done) fun _ _ => andThen (runs_ora₂ _) fun _ => mapped (runs_ask₂ _ rfl) fun _ => trivial]
  | toss => simp only [adapt]; exact done
  | _ =>
    cases e
    simp only [adapt, Ask.pool]
    generalize s _ = r; cases r <;> dsimp only <;> repeat' first
      | with_reducible exact done | with_reducible exact Runs.sample _ | with_reducible refine mapped ?_ fun _ => trivial
      | with_reducible refine andThen ?_ fun _ => ?_ | exact runs_ora₂ _ | exact runs_ask₂ _ rfl

/-! ## A step over the check -/
/-- The parts that no step changes. -/
def fixedPart (s : State₂ Γ) : Public × Deal Γ.ρ × (Party Γ.ρ → B32) := (s.1.1, s.1.2.2.key, s.1.2.2.pair)
theorem served_runs (k : Public) (i : Party Γ.ρ) (x : In Γ) (e : inPool x = id) (l) (v : Vault Γ) :
    Runs (askOk id) (fun r => r.2.key = v.key ∧ r.2.pair = v.pair) ((control k i run (.inr x) l).serve (operate k i) v) :=
  (Runs.serve (J := fun w : Vault Γ => w.key = v.key ∧ w.pair = v.pair) (fun y w ok h => (operate_runs k i y w ok).mono (fun _ => _root_.id)
    fun _ a => ⟨a.1.trans h.1, a.2.trans h.2⟩) (control_runs l k i x e) ⟨rfl, rfl⟩).mono (fun _ => _root_.id) fun _ a => a.2
theorem inner_graft (i : Party Γ.ρ) (sent) (x : In Γ) (e : inPool x = id) (s s' : State₂ Γ) :
    inner i run sent (.inr x) (graft₂ id run s s') = (fun r => (r.1, graft₂ id run s r.2)) <$> inner i run sent (.inr x) s' := by
  simp only [inner, graft₂, control_graft _ _ _ _ x e, serve_map, Functor.map_map]
  rw [serve_on (graftV id s.1.2.2) (operate_graft _ i _) (control_runs _ _ i x e), serve_map,
    show (graftV id s.1.2.2 s'.1.2.2).pair = s'.1.2.2.pair from rfl, serve_on (graftR id s.2) (adapt_graft i _ sent _) (served_runs _ i x e ..)]
  simp only [Functor.map_map]
theorem inner_runs (i : Party Γ.ρ) (sent) (x : In Γ) (e : inPool x = id) (s : State₂ Γ) :
    Runs (boardOk id) (fun r => fixedPart r.2 = fixedPart s) (inner i run sent (.inr x) s) := by
  refine .map ((Runs.serve (J := fun _ => True) (P := fun r : _ × (scheme Γ).State => fixedPart (r.2, s.2) = fixedPart s)
    (fun y w ok _ => adapt_runs i _ sent y w ok) (.map ?_) trivial).mono (fun _ => _root_.id) fun _ a => a.1)
  exact (served_runs _ i x e ..).mono (fun _ => _root_.id) fun _ a => Prod.ext rfl (Prod.ext a.1 a.2)

/-! ## A step over the board -/
theorem received_graft (i : Party Γ.ρ) (s s' : State₂ Γ) (b replies) : received i (graft₂ id run s s') id b replies = received i s' id b replies := by
  funext l; simp only [received, graft₂, rounds_graft, pools_graft]
theorem graft_put (s s' : State₂ Γ) (a) : ((graft₂ id run s s').1, update (graft₂ id run s s').2 id a) = graft₂ id run s (s'.1, update s'.2 id a) := by
  simp only [graft₂, round_graft]
theorem step₂_graft (i : Party Γ.ρ) (z : In₂ Γ) (e : poolOf z = id) (s s' : State₂ Γ) :
    step₂ i run (.inr z) (graft₂ id run s s') = (fun r => (r.1, graft₂ id run s r.2)) <$> step₂ i run (.inr z) s' := by
  have own : (graft₂ id run s s').2 id = s'.2 id := rounds_graft ..
  cases z with
  | pool7 id' x =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_bind, via_via, via_call, via_map, via_self, map_bind]
    rw [own]
    generalize s'.2 _ = o; cases o
    · simp only [Option.elim, pure_bind, Functor.map_map]; rw [inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map]
    · simp only [Option.elim_some, bind_assoc, bind_map_left]
      refine congrArg _ (funext fun a => congrArg _ (funext fun r => ?_))
      rcases r with _ | r
      · simp only [Option.elim, Functor.map_map]; rw [inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map]
      · simp only [Option.elim, Functor.map_map]; rw [show ((graft₂ _ run s s').1, _) = _ from graft_put s s' _, inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map]
  | pool2 id' x | pool3 id' x | pool4 id' x | pool5 id' x | pool6 id' x =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_via, via_call, via_self]
    rw [own]
    generalize s'.2 _ = o; cases o
    · rfl
    · simp only [Option.elim_some, map_bind, Functor.map_map]
      refine congrArg _ (funext fun a => congrArg (· <$> _) (funext fun r => ?_))
      cases r
      · rfl
      · exact congrArg _ (graft_put ..)
  | pool1 id' S B =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_map, via_call, Functor.map_map]
    rw [inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => by rw [show (graft₂ _ run s r.2).2 _ = _ from rounds_graft ..])
  | prove id' b k os =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_map, via_call, Functor.map_map]
    rw [inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map, own]
  | answer id' b replies =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_map, via_call, Functor.map_map]
    rw [received_graft, inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map]
  | commit id' _ | reveal id' _ _ _ | score id' _ _ =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_map, via_call, Functor.map_map]
    rw [inner_graft (id := id') _ _ _ (by exact rfl), Functor.map_map]
theorem next_runs (tr pair) (i : Party Γ.ρ) (p : Round Γ) (z : In₂ Γ) : Runs (boardOk id) (fun _ => True) (p.next tr pair i z) := by
  cases z <;> simp only [Round.next] <;> repeat' first
    | with_reducible exact done | with_reducible exact Runs.sample _ | with_reducible refine runs_members fun _ => ?_
    | with_reducible refine runs_each fun _ => ?_ | with_reducible refine andThen ?_ fun _ => ?_ | split | exact runs_ora₂ _ | exact runs_ask₂ _ trivial
theorem step₂_runs (i : Party Γ.ρ) (z : In₂ Γ) (e : poolOf z = id) (s : State₂ Γ) :
    Runs (boardOk id) (fun r => fixedPart r.2 = fixedPart s) (step₂ i run (.inr z) s) := by
  have pool (z : In₂ Γ) : Runs (boardOk id) (fun r => fixedPart r.2 = fixedPart s) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i z) :=
    .elim (fun _ => rfl) fun _ _ => andThen (mapped (.call trivial) fun _ => trivial) fun _ => mapped (next_runs ..) fun r => by cases r <;> rfl
  cases z with
  | pool7 id' x =>
    obtain rfl : id' = id := e
    simp only [step₂, outer, via_bind, via_via, via_call, via_map, via_self]
    exact (pool _).bind fun r a => .map ((inner_runs (id := id') i _ _ (by exact rfl) _).mono (fun _ => _root_.id) fun _ b => b.trans a)
  | pool2 id' x | pool3 id' x | pool4 id' x | pool5 id' x | pool6 id' x => obtain rfl : id' = id := e; simp only [step₂, outer, via_via, via_call, via_self]; exact pool _
  | pool1 id' _ _ | commit id' _ | reveal id' _ _ _ | score id' _ _ | prove id' _ _ _ | answer id' _ _ =>
    obtain rfl : id' = id := e; simp only [step₂, outer, via_map, via_call]; exact .map (inner_runs (id := id') i _ _ (by exact rfl) _)

/-! ## A step of the whole protocol -/
theorem argue_graft (i : Party Γ.ρ) (os) (k : Kept) (y) (k' : Kept × Option Opening) (e : boardOk id y) :
    (fun r => (r.1, graftK id k r.2)) <$> argue (Γ := Γ) i os y k' = argue i os y (graftK id k k') := by
  rcases y with (x | z) | x
  · simp only [argue, Functor.map_map]
  · simp only [argue, Functor.map_map]
  cases x with
  | take id' S B =>
    cases e
    simp only [argue, Functor.map_map, graftK]
    refine congrArg (· <$> _) (funext fun r => ?_)
    split <;> simp only [update_idem, update_self]
  | commit id' f => cases e; simp only [argue, Functor.map_map, graftK, update_idem, update_self]
  | prove r c radius => cases e; simp only [argue, Functor.map_map, graftK, update_self]
  | verify r c =>
    cases e; simp only [argue, graftK, update_self]
    cases os r.2.1
    · rfl
    · simp only [Option.elim_some, Functor.map_map]
  | _ => rfl
theorem step_graft (i : Party Γ.ρ) (z : In₂ Γ) (os) (e : poolOf z = id) (s s' : (scheme₃ Γ).State) :
    (scheme₃ Γ).step i run (.inr (z, os)) () (graft id run s s') = (fun r => (r.1, graft id run s r.2)) <$> (scheme₃ Γ).step i run (.inr (z, os)) () s' := by
  dsimp only
  split
  · rfl
  · rw [show (graft id run s s').1 = graft₂ id run s.1 s'.1 from rfl, Sum.map_inr, step₂_graft i z e, serve_map,
      show ((graft id run s s').2, none) = graftK id s.2 (s'.2, none) from rfl, serve_on (graftK id s.2) (argue_graft i _ _) (step₂_runs i z e _)]
    simp only [Functor.map_map]; rfl
theorem step_fixed (i : Party Γ.ρ) (z : In₂ Γ) (os) (s : (scheme₃ Γ).State) :
    Runs (fun _ => True) (fun r => fixedPart r.2.1 = fixedPart s.1) ((scheme₃ Γ).step i run (.inr (z, os)) () s) := by
  dsimp only
  exact .ite (fun _ => rfl) fun _ => .map ((Runs.serve (J := fun _ => True) (fun _ _ _ _ => Runs.all _) (step₂_runs i z rfl _) trivial).mono
    (fun _ => _root_.id) fun _ a => a.1)

end Glaze.Game.RimeKeys.Merging
