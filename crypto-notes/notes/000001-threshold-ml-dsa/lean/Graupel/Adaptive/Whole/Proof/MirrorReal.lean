import Graupel.Adaptive.Whole.Proof.MirrorReply
/-! # The real parties' steps at fixed tables -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory Dealt At Live Content Fixed Seeds)
variable {E : Evaluator} {α β γ : Type} {n : ℕ}

/-! ## Steps with a given string -/
/-- The step of Protocol with the given string in place of the draw of step B1. -/
def stepWith (s : State E) (r : ℕ) (x : Input) (string : Seed) : Code E (Output × State E) :=
  let p := s.secrets
  match s.run r, x with
  | .idle, .start t => if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N then do
      let tid ← hash (.task p.handle t)
      let o ← coins p string .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid p.id o)
      pure (.coinCommitment c.1, s.put r (.coinCommitted t string tid o c.1))
    else pure (.refused, s)
  | _, _ => step s r x
section
variable (q : Secrets) (S : Finset Party)
theorem noDraw_pad (m x) : NoDraw (pad (E := E) q S m x) :=
  noDraw_map _ (noDraw_each fun _ => by split_ifs; exacts [noDraw_call _, trivial])
theorem noDraw_forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ a v, NoDraw (f a v)) : NoDraw (forEach L f) :=
  noDraw_each fun a => by cases L a; exacts [trivial, noDraw_map _ (h a _)]
theorem noDraw_mapM {f : β → Code E γ} (h : ∀ b, NoDraw (f b)) (l : List β) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact noDraw_bind (h b) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, NoDraw (commit j o)) (L o) :
    NoDraw (openAll S commit L o) := noDraw_map _ (noDraw_each fun _ => by split_ifs; exacts [noDraw_map _ (h _ _), trivial])
theorem noDraw_pick (A μ x) : NoDraw (pickChallenge (E := E) A μ x) := by
  have sh (y) : NoDraw (shake (E := E) y) := noDraw_call _
  delta pickChallenge
  with_reducible refine noDraw_bind (noDraw_each fun _ => sh _) fun _ => ?_
  with_reducible exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (sh _)) fun _ => noDraw_pure _
theorem noDraw_commitW (s rid a b) : NoDraw (commitW (E := E) q S s rid a b) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_pad ..) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_shareValue (view a k) : NoDraw (shareValue (E := E) q S view a k) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_pad ..)
theorem noDraw_shareResponse (rid view a k) : NoDraw (shareResponse (E := E) q S rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine noDraw_bind (by first | exact noDraw_call _ | exact noDraw_pad .. | exact noDraw_each fun _ => noDraw_call _) fun _ => ?_
theorem noDraw_gated (view r) : NoDraw (gated (E := E) q S view r) :=
  noDraw_bind (noDraw_forEach fun _ _ => noDraw_call _) fun _ => noDraw_bind (noDraw_forEach fun _ _ => noDraw_call _) fun _ =>
    noDraw_map _ (noDraw_forEach fun _ _ => noDraw_map _ (noDraw_call _))
theorem noDraw_digest (pk m) : NoDraw (digest (shake (E := E)) pk m) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
end
theorem noDraw_step (s : State E) (r) {x} (h : ∀ t, s.run r = .idle → x ≠ .start t) : NoDraw (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : NoDraw a) (h' : NoDraw b) : NoDraw (ite c a b) := by
    split_ifs <;> assumption
  have hash (y) : NoDraw (Graupel.hash (E := E) y) := noDraw_call _
  have ask (y) : NoDraw (oracle (E := E) y) := noDraw_call _
  unfold step
  dsimp only
  split
  · rename_i e; exact (h _ e rfl).elim
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible exact noDraw_digest ..
    | with_reducible exact noDraw_gated ..
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine noDraw_forEach fun _ _ => ?_
    | with_reducible refine noDraw_each fun _ => ?_
    | with_reducible refine noDraw_mapM (fun _ => ?_) _
    | with_reducible refine noDraw_openAll _ (fun _ _ => ?_) ..
    | with_reducible exact hash _
    | with_reducible exact ask _
    | with_reducible exact noDraw_commitW ..
    | with_reducible exact noDraw_shareValue ..
    | with_reducible exact noDraw_shareResponse ..
    | with_reducible exact noDraw_pick ..
    | split
    | exact trivial
theorem stepWith_cases (s : State E) (r x) : (∃ t, s.run r = .idle ∧ x = .start t) ∨
    ((∀ t, s.run r = .idle → x ≠ .start t) ∧ ∀ string, stepWith s r x string = step s r x ∧ redo s r x string = Prod.snd <$> step s r x) := by
  by_cases h : ∃ t, s.run r = .idle ∧ x = .start t
  · exact .inl h
  refine .inr ⟨fun t a b => h ⟨t, a, b⟩, fun string => ⟨?_, ?_⟩⟩
  · unfold stepWith; dsimp only; split
    · rename_i e; exact (h ⟨_, e, rfl⟩).elim
    · rfl
  · unfold redo; dsimp only; split
    · rename_i e; exact (h ⟨_, e, rfl⟩).elim
    · rfl
theorem noDraw_stepWith (s : State E) (r x string) : NoDraw (stepWith s r x string) := by
  rcases stepWith_cases s r x with ⟨t, e, rfl⟩ | ⟨h, e⟩
  · simp only [stepWith, e]; split_ifs
    exacts [fun _ _ _ => trivial, trivial]
  · rw [(e string).1]; exact noDraw_step s r h
theorem redo_eq (s : State E) (r x string) : redo s r x string = Prod.snd <$> stepWith s r x string := by
  rcases stepWith_cases s r x with ⟨t, e, rfl⟩ | ⟨h, e⟩
  · simp only [stepWith, redo, e]; split_ifs <;> rfl
  · rw [(e string).1, (e string).2]
theorem noDraw_history (p : Secrets) : ∀ l, NoDraw (history (E := E) p l)
  | [] => trivial
  | _ :: l => noDraw_bind (noDraw_history p l) fun _ => noDraw_map _ (redo_eq .. ▸ noDraw_map _ (noDraw_stepWith ..))
/-- The inputs of the hash that code lists, the last one first. -/
def hashes (g : (x : Call E) → x.Ans) (p : Code E α) : List (HashInput E) := (asked g p).filterMap fun | .hash y => some y | _ => none
variable {g : (x : Call E) → x.Ans} {y : HashInput E}
theorem hashes_bind (p : Code E α) (f : α → Code E β) : hashes g (p >>= f) = hashes g (f (eval g p)) ++ hashes g p := by
  simp only [hashes, asked_bind, List.filterMap_append]
theorem hashed_first {p : Code E α} (f : α → Code E β) (h : y ∈ hashes g p) : y ∈ hashes g (p >>= f) := by
  rw [hashes_bind]; exact List.mem_append_right _ h
theorem hashed_later (p : Code E α) {f : α → Code E β} (h : y ∈ hashes g (f (eval g p))) : y ∈ hashes g (p >>= f) := by
  rw [hashes_bind]; exact List.mem_append_left _ h
theorem hashed_map {p : Code E α} (f : α → β) (h : y ∈ hashes g p) : y ∈ hashes g (f <$> p) := hashed_first _ h
theorem hashed_hash (y : HashInput E) : y ∈ hashes g (hash y) := List.mem_singleton_self _
theorem hashed_each {f : Fin n → Code E α} (i : Fin n) (h : y ∈ hashes g (f i)) : y ∈ hashes g (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact hashed_first _ h
    | succ i => exact hashed_later _ (hashed_first _ (ih i h))
theorem hashed_forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} {i v} (e : L i = some v) (h : y ∈ hashes g (f i v)) :
    y ∈ hashes g (forEach L f) := hashed_each i (by rw [e]; exact hashed_map _ h)
theorem hashed_mapM {f : β → Code E γ} {b} : ∀ {l : List β}, b ∈ l → y ∈ hashes g (f b) → y ∈ hashes g (l.mapM f)
  | c :: l, m, h => by
    rw [List.mapM_cons]
    rcases List.mem_cons.1 m with rfl | m
    exacts [hashed_first _ h, hashed_later _ (hashed_first _ (hashed_mapM m h))]
theorem eval_forEach (g : (x : Call E) → x.Ans) (L : Fin n → Option β) (f : Fin n → β → Code E γ) :
    eval g (forEach L f) = fun k => (L k).map fun v => eval g (f k v) := by
  rw [forEach, eval_each]; funext k; cases L k
  exacts [rfl, eval_map ..]
theorem eval_mapM {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (f : β → Prog Q R γ) (l : List β) :
    eval g (l.mapM f) = l.map fun b => eval g (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.mapM_cons, eval_bind, eval_bind, ih]; rfl

/-! ## The data of a simulation -/
/-- The primitives, the committee, the count, the tables and the dealt secrets. -/
structure World (E : Evaluator) where (F : Primitives E) (T N : ℕ) (rel : Bool) (D : Data) (κ : Dealt)
namespace World
variable (G : World E)
abbrev P : Setting E := ⟨G.F, G.T, G.N, table G.κ⟩
abbrev sec (j : Party) : Secrets := secrets G.F G.T G.N G.D G.κ j
/-- The answers to the calls of party j. -/
def code (j : Party) (x : Call E) : x.Ans := eval G.D.query (answers G.F (G.sec j).keys x)
theorem fixed_listed (j : Party) {p : Code E α} (h : NoDraw p) (l) :
    fixed G.D.query (p.serve (listing G.F (G.sec j).keys) l) = .pure (eval (G.code j) p, hashes (G.code j) p ++ l) := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih =>
    have e : hashes (G.code j) (.ask x k) = hashes (G.code j) (k (G.code j x)) ++ hashes (G.code j) (call x) := hashes_bind (call x) k
    rw [e, List.append_assoc]
    cases x <;> exact ih _ (h _) _
/-- A step of the real game. -/
theorem fixed_step (j : Party) (s : State E) (r x l) : fixed G.D.query ((step s r x).serve (listing G.F (G.sec j).keys) l) =
    (unif Seed).map fun string => (eval (G.code j) (stepWith s r x string), hashes (G.code j) (stepWith s r x string) ++ l) := by
  rcases stepWith_cases s r x with ⟨t, e, rfl⟩ | ⟨h, e⟩
  · simp only [stepWith, step, e]; split_ifs
    · rename_i c
      refine congrArg (unif Seed).bind (funext fun string => ?_)
      have := G.fixed_listed j (noDraw_stepWith s r (.start t) string) l
      simp only [stepWith, e, if_pos c] at this
      exact this
    · exact (PMF.map_const ..).symm
  · simp only [fun string => (e string).1]
    exact (G.fixed_listed j (noDraw_step s r h) l).trans (PMF.map_const ..).symm
variable (j : Party)
theorem eval_hash (y) : eval (G.code j) (hash y) = G.F.hash y := rfl
theorem eval_coins (s u x) : eval (G.code j) (coins (G.sec j) s u x) = G.D.rd ⟨j, s, u, x⟩ := by
  show G.D.prf (G.D.K (min j j, max j j)) _ = _
  rw [min_self, max_self]; rfl
theorem eval_pad (S k x) : eval (G.code j) (pad (G.sec j) S k x) = G.D.pad k x S j := by
  simp only [pad, eval_map, eval_each, eval_ite]; rfl
theorem share_eq (S) : phaseShare (G.sec j) S = phaseShare (Sums.holding G.P.T j (G.κ.2 j)) S := rfl
theorem lock_eq (S) : lockValues (G.sec j) S = lockValues (Sums.holding G.P.T j (G.κ.2 j)) S := rfl
/-- The part of the nonce that a party keeps. -/
def kept (s : Seed) (rid : Digest) (S : Finset Party) (a : Attempt) (b : E.Block) : Kept E :=
  ⟨s, b, modq fun i => smudge E .wide q (Sums.nonceShare E G.P.T S b a j (G.κ.2 j) (i.castAdd _)) (G.D.rd ⟨j, s, .wideNoise, ⟨rid, a, 0⟩⟩ i),
    G.D.opW j s rid a⟩
theorem eval_commitW (s : Seed) (B : Fixed E) (a b) : eval (G.code j) (commitW (G.sec j) B.t.signers s (B.rid G.P) a b) =
    (G.kept j s (B.rid G.P) B.t.signers a b, G.D.fixes G.κ G.P ⟨j, s, B, a, b⟩) := by
  simp only [commitW, eval_bind, eval_pure, share_eq, Data.fixes, Data.nonce, At.nonce, kept]
  erw [eval_coins, eval_coins, eval_coins, eval_pad]
  rfl
theorem eval_openAll (S : Finset Party) (st : Party → Wide.Stem) (f : Digest × Rounded → β) {commit : Party → Opener → Code E (Digest × β)}
    (h : ∀ k o, eval (G.code j) (commit k o) = ((G.D.seal (st k) o).1, f (G.D.seal (st k) o).2)) {L : ByParty Digest}
    (full : ∀ k ∈ S, (L k).isSome) (r : ByParty Opener) : eval (G.code j) (openAll S commit L r) =
      let t (k : Party) := G.D.passes (st k) ((L k).getD 0) ((r k).getD 0)
      if ∀ k ∈ S, (t k).isSome then some fun k => if k ∈ S then some (f ((t k).getD 0)) else none else none := by
  have e (k) (m : k ∈ S) : (G.D.passes (st k) ((L k).getD 0) ((r k).getD 0)).isSome ↔ some (G.D.seal (st k) ((r k).getD 0)).1 = L k := by
    obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (full k m)
    simp [Data.passes, e]
  simp only [openAll, eval_map, eval_each, eval_ite, eval_pure, h]
  rw [if_congr (forall₂_congr e) rfl rfl, if_congr (forall₂_congr fun k m => by rw [if_pos m]) rfl rfl]
  simp only [Option.map_some]
  split_ifs with a
  · refine congrArg some (funext fun k => ?_)
    split_ifs with m
    · have := (e k m).2 (a k m)
      unfold Data.passes at this ⊢
      split_ifs at this ⊢ <;> simp_all
    · rfl
  · rfl
theorem eval_gated (S d) (I : Finset Attempt) (r : Attempt → Opener) :
    eval (G.code j) (gated (G.sec j) S d fun a => if a ∈ I then some (r a) else none) = G.D.gated d j S I r := by
  have e (t : Party → Party) : eval (G.code j) (forEach (fun k => if k ∈ S.erase (G.sec j).id then some () else none) fun k _ =>
      call (Call.prf k (.gate (min (G.sec j).id k) (max (G.sec j).id k) d (t k)))) =
      fun k => if k ∈ S.erase j then some (G.D.value ((min j k, max j k), d, t k)) else none := by
    rw [eval_forEach]; funext k; show Option.map _ (if k ∈ S.erase j then _ else _) = _; split_ifs <;> rfl
  simp only [gated, eval_bind, eval_map]
  rw [e, e, eval_forEach]
  refine Prod.ext (funext fun a => ?_) (funext fun k => ?_)
  · show Option.map _ _ = ite _ _ _
    split_ifs <;> rfl
  · show ite _ _ _ = ite _ (some (G.D.value ((min k j, max k j), d, k))) _
    rw [min_comm, max_comm]; rfl
theorem eval_pick (μ w) : eval (G.code j) (pickChallenge G.P.T.A μ w) = G.D.steer G.P μ w := by
  simp only [pickChallenge, Data.steer, Up.steer, Sign.balls, eval_bind, eval_map, eval_each, eval_pure]; rfl
theorem eval_streams (coin nb) : eval (G.code j) (each (nb.val + 1) fun b => oracle (.blockId coin (b.castLE nb.2)) >>= fun id =>
    oracle (.streams id)) = G.D.streams coin nb := by
  simp only [Data.streams, Up.streams, eval_each]; rfl
variable (y : Live E) (same : y.W.toFixed = y.B)
/-- What a party keeps for a live attempt. -/
def held : Kept E × Pick := (G.kept y.j y.s (y.B.rid G.P) y.B.t.signers y.a y.b, y.pick)
include same
theorem eval_shareValue : eval (G.code y.j) (shareValue (G.sec y.j) y.B.t.signers (y.W.told G.P y.o) y.a (G.held y)) =
    G.D.told G.κ G.P y := by
  have e : y.W.t = y.B.t := congrArg (·.t) same
  simp only [shareValue, eval_bind, eval_map, Data.told, e, share_eq, Live.value]
  erw [eval_coins, eval_pad]
  rfl
theorem eval_shareResponse (v' l') : eval (G.code y.j) (shareResponse (G.sec y.j) y.B.t.signers (y.B.rid G.P) (y.W.last G.P y.o v') y.a
    (G.held y, l')) = G.D.closed G.κ G.P y v' l' := by
  have e : y.W.t = y.B.t := congrArg (·.t) same
  simp only [shareResponse, held, eval_bind, eval_pure, Data.closed, e, Live.lock, Live.response, Up.multipliers, eval_each,
    share_eq, lock_eq, At.nonce]
  erw [eval_coins, eval_coins, eval_coins, eval_pad, eval_pad]
  refine Prod.ext (funext fun π => ?_) (funext fun i => ?_)
  · simp only [Wide.cut]
    split_ifs with h
    · simp only [Pi.add_apply, if_pos h]; rfl
    · rfl
  · rfl
omit same
theorem hashed_value (d) : .ciphertext (E.valueAt y.j G.P.T y.b y.a.position y.pick.2) ∈
    hashes (G.code y.j) (shareValue (G.sec y.j) y.B.t.signers d y.a (G.held y)) := hashed_first _ (hashed_hash _)
theorem hashed_response (rid d l') : let l := hashes (G.code y.j) (shareResponse (G.sec y.j) y.B.t.signers rid d y.a (G.held y, l'))
    let ct := E.valueAt y.j G.P.T y.b y.a.position y.pick.2
    .ciphertext ct ∈ l ∧ (∀ k, .half (y.products G.P l' k).2 ∈ l) ∧
      .lock (G.F.hash (.ciphertext ct)) (fun k => G.F.hash (.half (y.products G.P l' k).2)) ∈ l ∧
      .ciphertext (G.P.T.ctResponse y.pick.2) ∈ l := by
  refine ⟨hashed_first _ (hashed_hash _), fun k => hashed_later _ (hashed_first _ (hashed_each k (hashed_hash _))),
    hashed_later _ (hashed_later _ (hashed_first _ ?_)), hashed_later _ (hashed_later _ (hashed_later _ (hashed_first _ (hashed_hash _))))⟩
  rw [eval_each]; exact hashed_hash _
end World
end Graupel.Falls.Mirror
