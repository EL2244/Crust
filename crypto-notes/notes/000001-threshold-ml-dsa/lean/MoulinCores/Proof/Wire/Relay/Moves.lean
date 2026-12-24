import MoulinCores.Proof.Wire.Relay.Shape
import MoulinCores.Proof.Wire.Matches

/-! # One move on each side, in parts -/
noncomputable section
namespace MoulinCores.Wire.Relay
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} {α : Type} (g : Bytes → Out) (C C' : Finset p.Party) (N : Counts) (key : Key)

/-! ## The made-up message -/
/-- The message before wrap and lock. -/
def msgOf (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label) (sχ : R.Secrets × R.Weights) (u : l.Msg R) : l.Msg R :=
  l.hide (l.gather σ.crew j fun O => if (O \ C).erase j ⊆ M.who l then
    M.total C' σ sχ l - ∑ i ∈ O ∩ C, term C' σ 0 0 sχ i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
/-- A uniform message. -/
def anyMsg : (l : Label) → PMF (l.Msg R) | .top .. | .stage .. | .release .. => unif _
/-- The draws of `fake`, for a rule `mk` that gives the message before wrap and lock. -/
def draws {Q : Type} {A : Q → Type} (σ : Setting R) (j : p.Party) (l : Label) (mk : R.Secrets × R.Weights → l.Msg R → l.Msg R) :
    With (R := R) Q A (l.Msg R × l.Msg R × R.Secrets × R.Weights) := do
  let sχ ← secretsOf l
  let u : l.Msg R ← sample (anyMsg l)
  let out ← if j = R.keeper σ.crew (apart (R := R) C' σ.crew) then pure (mk sχ u) else cover C' σ sχ.1 j l (mk sχ u)
  pure (out, mk sχ u, sχ)
/-- The notes after a message. -/
def noted (M : Notes R) (j : p.Party) (l : Label) (m : l.Msg R) : Notes R :=
  { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }
theorem fake_eq {Q : Type} {A : Q → Type} (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label) :
    fake (Q := Q) (A := A) C C' σ M j l = (fun r => (r.1, noted M j l r.2.1, r.2.2)) <$> draws C' σ j l (msgOf C C' σ M j l) := by
  simp only [fake, draws, _root_.map_bind, map_pure]
  refine congrArg _ (funext fun sχ => congrArg₂ _ (by cases l <;> rfl) (funext fun u => ?_))
  split_ifs <;> simp only [_root_.map_bind, map_pure] <;> rfl
theorem draws_via {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q ⊕ Table R) → With (R := R) Q' A' (Two A Table.Val x))
    (hh : ∀ z, h (.inr z) = look z) (σ : Setting R) (j : p.Party) (l : Label) (mk) :
    (draws (Q := Q) (A := A) C' σ j l mk).via h = draws C' σ j l mk := by
  have e (z : Table R) : (look (Q := Q) (A := A) z).via h = look z := (via_call h _).trans (hh z)
  have s : (secretsOf (Q := Q) (A := A) l).via h = secretsOf l := by cases l <;> simp only [secretsOf, via_bind, via_pure, e]
  have c (s m) : (cover (Q := Q) (A := A) C' σ s j l m).via h = cover C' σ s j l m := by
    cases l <;> simp only [cover, via_pure]
    split_ifs
    · exact (via_bind h _ _).trans (congrArg₂ _ (e _) (funext fun _ => (via_bind h _ _).trans (congrArg₂ _ (e _) rfl)))
    · rfl
  simp only [draws, via_bind, via_pure, via_sample, via_ite, s, c]
theorem draws_congr {Q : Type} {A : Q → Type} {σ σ' : Setting R} (hc : σ.crew = σ'.crew) (hm : σ.marks = σ'.marks) (j l mk) :
    draws (Q := Q) (A := A) C' σ j l mk = draws C' σ' j l mk := by
  obtain ⟨c, h, m, d⟩ := σ
  obtain ⟨c', h', m', d'⟩ := σ'
  obtain rfl : c = c' := hc
  obtain rfl : m = m' := hm
  cases l <;> rfl
/-- The distribution of these draws, with the table of the oracles. -/
def drawn (σ : Setting R) (j : p.Party) (l : Label) (mk : R.Secrets × R.Weights → l.Msg R → l.Msg R) (T : Tab (Table.Val (R := R))) :=
  lawWith (ro Table.law) ((draws (Q := Empty) (A := fun _ => Unit) C' σ j l mk).via fun | .inl e => e.elim | .inr z => call z) T
theorem lawWith_draws {Q τ : Type} {A : Q → Type} (G : (x : Q) → τ → PMF (A x × τ)) (σ : Setting R) (j l mk) (u) :
    lawWith (both Table.law G) (draws C' σ j l mk) u = (drawn C' σ j l mk u.1).map fun r => (r.1, r.2, u.2) := by
  rw [drawn, ← lawWith_table Table.law G, via_via, draws_via C' _ fun z => via_call _ _]

/-! ## The hosts below the two sides -/
theorem below_post (z : Bytes) (t) : lawWith (below (R := R) g C C') (post (.inl z)) t = .pure (g z, t) :=
  (lawWith_call ..).trans (below_hash g C C' z t)
theorem below_early (c : Code p α) (V : Vault p) (t) :
    lawWith (below (R := R) g C C') (c.serve (early (fun z => post (.inl z)) key) V) t =
      (lawWith (withG g (half key)) c V).map (·, t) := by
  induction c using Prog.induction_do generalizing V with
  | hp a => simp only [serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [serve_seq, serve_call, lawWith_seq, lawWith_call_seq, PMF.map_bind]
    rcases z with z | z
    · simp only [early, lawWith_map]; erw [below_post]; simp only [withG, PMF.pure_map, PMF.pure_bind]; exact ih _ _
    · simp only [early, withG, half]
      split_ifs
      · simp only [lawWith_sample, PMF.bind_map, comp_def, ih]
      · simp only [lawWith_pure, PMF.pure_bind, ih]
theorem above_hash (z : Bytes) (u) : lawWith (above (R := R) g C N key) (pass (.inl z)) u = .pure (g z, u) := by
  simp only [pass, lawWith_call, above, both, oneHost, fixed_map, fixed_call, PMF.pure_map]
theorem above_call (x : Call p) (u) : lawWith (above (R := R) g C N key) (pass (.inr x)) u =
    (lawWith (withG g (Vault.answer key)) (Book.step C N x u.2.1) u.2.2).map fun o => (o.1.1, u.1, o.1.2, o.2) := by
  have e : (fun x s => fixed (V := fun _ => Out) g (keeper (p := p) key x s)) = withG g (Vault.answer key) := by
    funext x s
    rcases x with x | x
    · simp only [keeper, fixed_map, fixed_call, PMF.pure_map, withG]
    · exact fixed_sample _ _
  simp only [pass, lawWith_call, above, both, oneHost, whole, fixed_map, fixed_lawWith, e, PMF.map_comp]; rfl
theorem above_echo (x : Call p) (r : x.Reply) (c : Code p α) (u) :
    lawWith (above (R := R) g C N key) (c.via fun | .inl z => pass (.inl z) | .inr z => pure (echo x r z)) u =
      (lawWith (withG g (echoed x r)) c ()).map fun o => (o.1, u) := by
  induction c using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [via_bind, via_call, lawWith_seq, lawWith_call_seq]
    rcases z with z | z
    · erw [above_hash]; simp only [withG, PMF.pure_bind]; exact ih _
    · simp only [lawWith_pure, withG, echoed, PMF.pure_bind]; exact ih _

/-! ## The rest of a move -/
/-- The message that a step sends, with its request. -/
def toSend (B : Book p) (sends : Option (p.Party × Label)) := sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·)
def restL (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (x : Call p) (named : ℕ → R.Holds) (marks : R.Marks)
    (o : (x.Reply × Book p) × Vault p) : Caller R ((x.Reply × Option (Message R)) × State (R := R)) := do
  let y' := noiseAfter V o.2 y x; let W' := W.note named marks o.1.2 x o.1.1
  let _ : Unit ← match rounds x o.1.1 with | some a => post (.inr (.fix a (fixedOf key W'.1 o.2 a))) | none => pure ()
  match toSend o.1.2 W'.2 with
  | some ((j, l), req) => (fun m => ((o.1.1, some ⟨l, m⟩), W'.1, o.2, y')) <$> post (.inr (.send j l (jobOf key W'.1 o.2 y' req l)))
  | none => pure ((o.1.1, none), W'.1, o.2, y')
def asking (P : Prop) (M : Notes R) (σ : Setting R) (sχ : R.Secrets × R.Weights) : Label → Relay R (Notes R)
  | .release a v => if P then (fun z : Option (Option (Vec 5 Fq)) => M.unlock C C' σ sχ a v z.join) <$> pass (.inr (.act a.1 (.ask a.2)))
    else pure M
  | _ => pure M
def restR (W : Desk R) (M : Notes R) (x : Call p) (named : ℕ → R.Holds) (marks : R.Marks) (r' : x.Reply) (o : x.Reply × Book p) :
    Relay R ((x.Reply × Option (Message R)) × Desk R × Notes R) :=
  let r := if Call.Late x then o.1 else r'; let W' := W.note named marks o.2 x r
  match toSend o.2 W'.2 with
  | some ((j, l), req) => do
    let (m, M, sχ) ← fake C C' (W'.1.setting req l) (M.learn x r') j l
    (fun M => ((r, some ⟨l, m⟩), W'.1, M)) <$> asking C C' (Call.Agreed x r') M (W'.1.setting req l) sχ l
  | none => pure ((r, none), W'.1, M.learn x r')

variable {W : Desk R} {x : Call p} (named : ℕ → R.Holds) (marks : R.Marks)
theorem outerMove_eq (hx : W.Admits N x) (V y) : outerMove C N key (.call x named marks) (W, V, y) =
    (Book.step C N x W.book).serve (early (fun z => post (.inl z)) key) V >>= restL key W V y x named marks := by
  rw [outerMove, if_pos hx]
  refine congrArg₂ _ (by congr 1) (funext fun ⟨⟨r, B⟩, V'⟩ => ?_)
  cases x with
  | act n x => cases x <;> cases r <;> rfl
  | _ => rfl
theorem relay_eq (hx : W.Admits N x) (M) : relay C C' N (.call x named marks) (W, M) = pass (.inr x) >>= fun r' =>
    ((Book.step C N x W.book).via fun | .inl z => pass (.inl z) | .inr z => pure (echo x r' z)) >>= restR C C' W M x named marks r' := by
  rw [relay, if_pos hx]
  refine congrArg _ (funext fun r' => congrArg _ (funext fun ⟨r, B⟩ => ?_))
  simp only [restR, toSend]
  split
  · next j l req e =>
    simp only [e]
    refine congrArg _ (funext fun ⟨m, M, sχ⟩ => ?_)
    cases l <;> first | rfl | (simp only [asking]; split_ifs <;> rfl)
  · next e => simp only [e]

theorem hostL_call (hx : W.Admits N x) (V y t) : hostL g C C' N key (.inr (.call x named marks)) ((W, V, y), t) =
    (lawWith (withG g (half key)) (Book.step C N x W.book) V).bind fun o =>
      (lawWith (below g C C') (restL key W V y x named marks o) t).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [hostL, under, outerHost, outerMove_eq C N key named marks hx, lawWith_seq, below_early, PMF.bind_map, PMF.map_bind, comp_def]
theorem hostR_call (hx : W.Admits N x) (M T B V) : hostR g C C' N key (.inr (.call x named marks)) ((W, M), T, B, V) =
    (lawWith (withG g (Vault.answer key)) (Book.step C N x B) V).bind fun o =>
      (lawWith (withG g (echoed x o.1.1)) (Book.step C N x W.book) ()).bind fun m =>
        (lawWith (above g C N key) (restR C C' W M x named marks o.1.1 m.1) (T, o.1.2, o.2)).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [hostR, under, relayHost, relay_eq C C' N named marks hx, lawWith_seq, above_echo, PMF.bind_map, PMF.map_bind, comp_def]
  erw [above_call]; rw [PMF.bind_map]; rfl

theorem below_fix (a : Name) (f : Fixed) (Bd : Board R) (h : Bd.fixed a = none) (u) :
    lawWith (below g C C') (post (.inr (.fix a f))) (Bd, u) = .pure ((), { Bd with fixed := update Bd.fixed a (some f) }, u) := by
  simp only [post, lawWith_call, below, under, boardHost, lockBoard, board, Board.Allows, h, if_true, lawWith_pure, PMF.pure_map]
/-- The notes of the last board after a message. -/
def afterSend (J : Job R) (M : Notes R) (sχ : R.Secrets × R.Weights) : Label → Notes R
  | l@(.release a v) => if p.signers J.setting.crew \ C ⊆ M.who l ∧ J.True v then M.unlock C C' J.setting sχ a v (J.verdict C v) else M
  | _ => M
theorem below_send (j l) (J : Job R) (Bd : Board R) (h : Bd.Allows C (.send j l J)) (T) :
    lawWith (below g C C') (post (.inr (.send j l J))) (Bd, T, ()) =
      (drawn C' J.setting j l (msgOf C C' J.setting (J.notes Bd.toNotes l) j l) T).map fun r => (r.1.1, { Bd with
        toNotes := afterSend C C' J (noted (J.notes Bd.toNotes l) j l r.1.2.1) r.1.2.2 l, jobs := update Bd.jobs l (some J) }, r.2, ()) := by
  simp only [post, lawWith_call, below, under, boardHost, lockBoard, board, if_pos h, fake_eq, bind_map_left, bind_pure_comp, lawWith_map,
    lawWith_draws, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  cases l <;> rfl

end MoulinCores.Wire.Relay
