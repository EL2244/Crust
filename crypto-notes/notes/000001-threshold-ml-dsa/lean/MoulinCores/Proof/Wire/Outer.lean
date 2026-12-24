import MoulinCores.Proof.Wire.Kept
import MoulinCores.Proof.Counts

/-! # The game on messages is the signer beside the real board -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (N : Counts) (key : Key)

/-! ## The two moves, written in one form -/
/-- The call that fixes a rounded attempt. -/
def fixing (W : Desk R) (V : Vault p) : Option Name → Caller R Unit
  | some a => post (.inr (.fix a (fixedOf key W V a))) | none => pure ()
/-- The sender and label of a message, with the request of its batch. -/
def target (B : Book p) (sends : Option (p.Party × Label)) : Option ((p.Party × Label) × Request p) :=
  sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·)
/-- The call for a message. -/
def posting {β : Type} (r : β) (s : State (R := R)) :
    Option ((p.Party × Label) × Request p) → Caller R ((β × Option (Message R)) × State (R := R))
  | some ((j, l), req) => (fun m => ((r, some ⟨l, m⟩), s)) <$> post (.inr (.send j l (jobOf key s.1 s.2.1 s.2.2 req l)))
  | none => pure ((r, none), s)
theorem outerMove_call (x named marks W V y) : outerMove (R := R) C N key (.call x named marks) (W, V, y) =
    if W.Admits N x then (Book.step C N x W.book).serve (early (fun z => post (.inl z)) key) V >>= fun o =>
      let W' := W.note named marks o.1.2 x o.1.1
      fixing key W'.1 o.2 (rounds x o.1.1) >>= fun _ => posting key o.1.1 (W'.1, o.2, noiseAfter V o.2 y x) (target o.1.2 W'.2)
    else pure ((Call.refuse x, none), W, V, y) := by
  rw [outerMove]
  refine if_congr Iff.rfl (congrArg₂ _ (congrArg (fun g => Prog.serve g (Book.step C N x W.book) V) (funext₂ ?_)) (funext fun o => ?_)) rfl
  · rintro (x | x) s <;> rfl
  · obtain ⟨⟨r, B⟩, V'⟩ := o
    cases x with
    | act n x => cases x <;> cases r <;> rfl
    | _ => rfl
/-- A call of `H` beside the further oracles. -/
def hashWith (z : Bytes) : With (R := R) Bytes (fun _ => Out) Out := call (R := Two (fun _ => Out) Table.Val) (.inl z)
/-- The message itself. -/
def sending {β : Type} (r : β) (s : State (R := R)) :
    Option ((p.Party × Label) × Request p) → With (R := R) Bytes (fun _ => Out) ((β × Option (Message R)) × State (R := R))
  | some ((j, l), req) => (fun m => ((r, some ⟨l, m⟩), s)) <$>
      send C C' (s.1.setting req l) (values key s.1 s.2.1 l.attempt l.kit) (s.2.2 l.attempt j) j l
  | none => pure ((r, none), s)
theorem move_call (x named marks W V y) : move (R := R) C C' N key (.call x named marks) (W, V, y) =
    if W.Admits N x then (Book.step C N x W.book).serve (early hashWith key) V >>= fun o =>
      let W' := W.note named marks o.1.2 x o.1.1
      sending C C' key o.1.1 (W'.1, o.2, noiseAfter V o.2 y x) (target o.1.2 W'.2)
    else pure ((Call.refuse x, none), W, V, y) := by
  rw [move]
  refine if_congr Iff.rfl (congrArg₂ _ (congrArg (fun g => Prog.serve g (Book.step C N x W.book) V) (funext₂ ?_)) (funext fun o => ?_)) rfl
  · rintro (x | x) s <;> rfl
  · obtain ⟨⟨r, B⟩, V'⟩ := o
    cases x with
    | act n x => cases x <;> cases r <;> rfl
    | _ => rfl

/-- The host of a caller: `H` passes on, and the board answers the rest. -/
def hostOf (h : Host R) : (z : Bytes ⊕ Post R) → Board R →
    With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Post.Reply z × Board R)
  | .inl z, B => (·, B) <$> hashWith z
  | .inr x, B => h x B
theorem run_eq (h : Host R) (D : Caller R Prop) : run h D = Prod.fst <$> aside Table.law (D.serve (hostOf h) {}) := by
  rw [run]
  refine congrArg (fun g => Prod.fst <$> aside Table.law (Prog.serve g D ({} : Board R))) (funext₂ ?_)
  rintro (x | x) s <;> rfl
theorem early_served (h : Host R) (c : Code p α) (V : Vault p) (B : Board R) :
    (c.serve (early (fun z => post (.inl z)) key) V).serve (hostOf h) B = (·, B) <$> c.serve (early hashWith key) V := by
  induction c using Prog.induction_do generalizing V with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, serve_map, _root_.map_bind, bind_map_left, ih]
  | hc x k ih =>
    rcases x with x | x
    · have : (post (R := R) (.inl x)).serve (hostOf h) B = (·, B) <$> hashWith x := serve_call ..
      simp only [serve_seq, serve_call, early, serve_map, this, _root_.map_bind, bind_map_left, Functor.map_map, ih]
    · simp only [serve_seq, serve_call, early]
      split_ifs
      · simp only [serve_sample, _root_.map_bind, bind_map_left, ih]
      · simp only [serve_pure, pure_bind, ih]

/-! ## The job gives the message of the game -/
theorem cell_lt (κ : Kit) : κ.cell < 64 := by unfold Kit.cell; omega
theorem send_top {σ σ' : Setting R} {o o' : R.Values} (y y' j a m) (e : σ.crew = σ'.crew) (e₁ : σ.holds.top = σ'.holds.top) (e₂ : o.top = o'.top) :
    send C C' σ o y j (.top a m) = send C C' σ' o' y' j (.top a m) := by
  simp only [send, cover, term, Rings.weighted, Rings.Outputs.zip, e, e₁, e₂]
theorem send_stage {σ σ' : Setting R} {o o' : R.Values} (y y' j a s v) (hs : s ≠ p.last) (e : σ.crew = σ'.crew)
    (e₁ : σ.holds.point = σ'.holds.point) (e₂ : σ.holds.s₂ = σ'.holds.s₂) (e₃ : o.point = o'.point) (e₄ : o.s₂ = o'.s₂) :
    send C C' σ o y j (.stage a s v) = send C C' σ' o' y' j (.stage a s v) := by
  simp only [send, cover, term, Label.gather, if_neg hs, Rings.weighted, Rings.Outputs.zip, Rings.Outputs.low, Prod.fst_add, e, e₁, e₂, e₃, e₄]
theorem send_job (W : Desk R) (V : Vault p) (y r j l) :
    send C C' (jobOf key W V y r l).setting (jobOf key W V y r l).values ((jobOf key W V y r l).noise j) j l =
      send C C' (W.setting r l) (values key W V l.attempt l.kit) (y l.attempt j) j l := by
  by_cases hm : l.Masks (p := p)
  · have e₁ : (jobOf key W V y r l).setting = W.setting r l := if_pos hm
    have e₂ : (jobOf key W V y r l).values = values key W V l.attempt l.kit := by
      have := cell_lt (V.kits l.kit)
      simp only [jobOf, if_pos hm, Job.values, values, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt this]
    rw [e₁, e₂]; rfl
  · have e₁ : (jobOf key W V y r l).setting = { W.setting r l with holds := { (W.setting r l).holds with mask := default, cells := default } } :=
      if_neg hm
    rw [e₁]
    cases l with
    | top a m => exact send_top C C' _ _ _ _ _ rfl rfl (.trans (b := fun e => R.upTop (R.digitsOf (W.lead a) (V.tries a).arc e)) rfl rfl)
    | stage a s v =>
      exact send_stage C C' _ _ _ _ _ _ hm rfl rfl rfl (.trans (b := fun i => R.upLow ((V.tries a).point i)) rfl rfl)
        (.trans (b := fun i => R.upLow (key.2.2 i)) rfl rfl)
    | release a v => exact (hm trivial).elim

/-! ## One move -/
/-- The adversary's host in `outer`. -/
def outerHost : (x : Bytes ⊕ Move R) → State (R := R) → Caller R (Two (fun _ => Out) Move.Reply x × State (R := R))
  | .inl z, s => (·, s) <$> post (.inl z)
  | .inr x, s => outerMove C N key x s
/-- The adversary's host in the game. -/
def wireHost : (x : Bytes ⊕ Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × State (R := R))
  | .inl z, s => (·, s) <$> hashWith z
  | .inr x, s => move C C' N key x s
/-- The invariant beside the real board. -/
def Tied (u : State (R := R) × Board R) : Prop :=
  Kept C N u.1.1 u.1.2.1 u.1.2.2 ∧ Matches key u.1.1 u.1.2.1 u.1.2.2 u.2 ∧ ∀ z, u.2.set z = none

variable {C N key}
theorem tail_real {β : Type} {W W' : Desk R} {V V' y y' Bd round sends} (r : β) (t : Tied C N key ((W, V, y), Bd)) (k' : Kept C N W' V' y')
    (st : Still W V y W' V' y') (ch : Change W.book W'.book round sends) :
    let c := (fixing key W' V' round >>= fun _ => posting key r (W', V', y') (target W'.book sends)).serve (hostOf (realBoard C C')) Bd
    Prod.fst <$> c = sending C C' key r (W', V', y') (target W'.book sends) ∧ Ends (fun o => Tied C N key (o.1.2, o.2)) c := by
  obtain ⟨k, m, z⟩ := t
  have fx : (fixing key W' V' round).serve (hostOf (realBoard C C')) Bd = pure ((), afterFix key W' V' Bd round) := by
    cases round with
    | none => rfl
    | some a =>
      simp only [fixing, post, serve_call, hostOf, realBoard, board]
      exact if_pos (m.unfixed ch rfl)
  intro c
  simp only [c, serve_seq, fx, pure_bind]
  rcases sends with _ | ⟨j, l⟩
  · exact ⟨rfl, k', m.quiet k st ch, fun x => (congrFun (congrArg Notes.set afterFix_notes) x).trans (z x)⟩
  · obtain ⟨rfl, req, hr, al, m'⟩ := m.send k k' st ch
    have e : target W'.book (some (j, l)) = some ((j, l), req) := by simp [target, show W'.book.requests[l.attempt.1]? = _ from hr]
    simp only [e, posting, sending, post, serve_map, serve_call, hostOf, realBoard, board, afterFix, if_pos al, Functor.map_map, send_job]
    exact ⟨trivial, (Ends.map_iff _ _).2 (Ends.all (fun _ => ⟨k', m' _ rfl, z⟩) _)⟩

theorem step_real (ok : p.Ok) (hC : #C ≤ p.f) (x : Bytes ⊕ Move R) (u : State (R := R) × Board R) (t : Tied C N key u) :
    let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (outerHost C N key x u.1).serve (hostOf (realBoard C C')) u.2
    ((fun r => (r.1, r.2.1)) <$> c).Same (wireHost C C' N key x u.1) ∧ Ends (fun r => Tied C N key r.2) c := by
  obtain ⟨⟨W, V, y⟩, Bd⟩ := u
  intro c
  rcases x with z | z | ⟨x, named, marks⟩
  · simp only [c, outerHost, wireHost, post, serve_map, serve_call, hostOf, Functor.map_map]
    exact ⟨.refl _, (Ends.map_iff _ _).2 (Ends.all (fun _ => t) _)⟩
  · have : Bd.set z = none := t.2.2 z
    simp only [c, outerHost, wireHost, outerMove, move, post, serve_map, serve_call, hostOf, realBoard, board, t.2.1.answers, this,
      Option.elim_none]
    split_ifs
    · simp only [Functor.map_map]
      exact ⟨.refl _, (Ends.map_iff _ _).2 (Ends.all (fun _ => t) _)⟩
    · exact ⟨.refl _, t⟩
  · simp only [c, outerHost, wireHost, outerMove_call, move_call]
    split_ifs with ad
    · have en := (t.1.step (key := key) ok hC x ad named marks).ends (hashWith (R := R))
      simp only [serve_seq _ (Prog.serve ..), early_served, bind_map_left, _root_.map_bind, Functor.map_map]
      refine ⟨en.same fun o h => .of_eq ?_, (Ends.seq_iff _ _).2 (en.mono fun o h => (Ends.map_iff _ _).2 ?_)⟩
      · obtain ⟨e, k', st, ch⟩ := h
        rw [← e] at ch
        have := (tail_real C' o.1.1 t k' st ch).1
        rwa [e] at this
      · obtain ⟨e, k', st, ch⟩ := h
        rw [← e] at ch
        have := (tail_real C' o.1.1 t k' st ch).2
        rwa [e] at this
    · exact ⟨.refl _, t⟩

end MoulinCores.Wire.Outer
