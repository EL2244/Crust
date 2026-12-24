import MoulinCores.Proof.Wire.Ends.Follows

/-! # The game of the first kind is the caller beside the real board -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} {α β : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts) (key : Key)

def hashWith (z : Bytes) : Code R Out := call (R := Two (fun _ => Out) Table.Val) (.inl z)
def hostOf (h : Host R) : (z : Bytes ⊕ Post R) → Board R → Code R (Two (fun _ => Out) Post.Reply z × Board R)
  | .inl z, B => (·, B) <$> hashWith z
  | .inr x, B => h x B
theorem run_eq (h : Host R) (D : Caller R Prop) : run h D = Prod.fst <$> aside Table.law (D.serve (hostOf h) ({}, {}, 0)) := by
  rw [run]
  refine congrArg (fun g => Prod.fst <$> aside Table.law (Prog.serve g D (({}, {}, 0) : Board R))) (funext₂ ?_)
  rintro (x | x) s <;> rfl
theorem early_served (h : Host R) (c : MoulinCores.Code p α) (V : Vault p) (B : Board R) :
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
theorem values_at (s : State R) (c a ν κ) : (jobAt key s.desk s.vault s.noise c a ν κ).base.values = values key s a ν κ := by
  have := cell_lt (s.vault.kits κ)
  simp only [jobAt, Job.base, Wire.Job.values, values, Wire.values, fixedOf, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt this]
theorem send_top {m m' : Named R} {o o' : R.Values} (c y ν j a msg) (e₁ : m.holds.top = m'.holds.top) (e₂ : o.top = o'.top) :
    send panel C C' c m o y ν j (.top a msg) = send panel C C' c m' o' y ν j (.top a msg) := by
  simp only [send, cover, term, Rings.weighted, Rings.Outputs.zip, e₁, e₂]
theorem send_stage {m m' : Named R} {o o' : R.Values} (c y ν j a s v) (hs : s ≠ p.last)
    (e₁ : m.holds.point = m'.holds.point) (e₂ : m.holds.s₂ = m'.holds.s₂) (e₃ : o.point = o'.point) (e₄ : o.s₂ = o'.s₂) :
    send panel C C' c m o y ν j (.stage a s v) = send panel C C' c m' o' y ν j (.stage a s v) := by
  simp only [send, cover, term, Label.gather, if_neg hs, Rings.weighted, Rings.Outputs.zip, Rings.Outputs.low, Prod.fst_add, e₁, e₂, e₃, e₄]
theorem bare_values (J : Job R) : (bare J).base.values.top = J.base.values.top ∧ (bare J).base.values.point = J.base.values.point ∧
    (bare J).base.values.s₂ = J.base.values.s₂ := ⟨rfl, rfl, rfl⟩
theorem send_job (s : State R) (r j l) : let J := jobOf key s.desk s.vault s.noise r l
    send panel C C' J.crew J.named J.base.values (J.noise j) J.nonce j l = s.send panel C C' key r j l := by
  intro J
  rw [State.send, ← values_at key s (s.desk.crew r l)]
  by_cases hm : Masks l
  · rw [show J = _ from if_pos hm]; rfl
  · rw [show J = _ from if_neg hm]
    cases l with
    | top a m => exact send_top panel C C' _ _ _ _ _ _ rfl (bare_values _).1
    | stage a s v => exact send_stage panel C C' _ _ _ _ _ _ _ hm rfl rfl (bare_values _).2.1 (bare_values _).2.2
    | _ => exact (hm trivial).elim

/-! ## One move -/
/-- The message or the test itself. -/
def sending (r : β) (s : State R) (reply : Tag R) : Option ((p.Party × Label R) × Request p) → Option (Name × p.Party × View) →
    Code R ((β × Option ((l : Label R) × l.Msg) × Prop) × State R)
  | some ((j, l), req), _ => (fun m => ((r, some ⟨l, l.shown j m⟩, False), { s with kept := keep s.kept j l m })) <$> s.send panel C C' key req j l
  | none, some (a, j, v) => (fun K : p.Party → R.Weights =>
      let ok := reply + s.kept a j = tagOf (tagKey C' (s.desk.at' none 0).tagKey K j) (fun e => R.upTop (R.digitsOf (s.desk.lead a) v.top e))
        fun i => R.upLow (v.low i)
      ((r, none, ok), { s with desk := check s.desk a j ok })) <$> look .tagKeys
  | none, none => pure ((r, none, False), s)
theorem sending_test (r : β) (s : State R) (reply : Tag R) (a j v) : sending panel C C' key r s reply none (some (a, j, v)) = (do
    let K : p.Party → R.Weights ← look .tagKeys
    let ok := reply + s.kept a j = tagOf (tagKey C' (s.desk.at' none 0).tagKey K j) (fun e => R.upTop (R.digitsOf (s.desk.lead a) v.top e))
        fun i => R.upLow (v.low i)
    pure ((r, none, ok), { s with desk := { s.desk with checked := if ok then insert (a, j) s.desk.checked else s.desk.checked } })) := by
  simp only [sending, check, ← bind_pure_comp]
  congr!
theorem sending_send (r : β) (s : State R) (reply : Tag R) (j l q ts) : sending panel C C' key r s reply (some ((j, l), q)) ts = (do
    let m ← s.send panel C C' key q j l
    let kept := match l, m with | .stage a .., m => update s.kept a (update (s.kept a) j (m.2.2 j)) | _, _ => s.kept
    pure ((r, some ⟨l, l.shown j m⟩, False), { s with kept })) := by
  simp only [sending, ← bind_pure_comp]
  refine congrArg _ (funext fun m => ?_)
  cases l <;> rfl
theorem move_call (x named pool reply) (s : State R) : move panel C C' N key (.call x named pool reply) s =
    if s.desk.Admits N x then (Book.step C N x s.desk.book).serve (early hashWith key) s.vault >>= fun o =>
      let W' := s.desk.note named pool o.1.2 x o.1.1
      sending panel C C' key o.1.1 ⟨W'.1, o.2, noiseAfter s.vault o.2 s.noise x, s.kept⟩ reply (toSend o.1.2 W'.2) (testing o.1.2 x o.1.1)
    else pure ((Call.refuse x, none, False), s) := by
  rw [move]
  refine if_congr Iff.rfl (congrArg₂ _ (congrArg (fun g => Prog.serve g (Book.step C N x s.desk.book) s.vault) (funext₂ ?_)) (funext fun o => ?_)) rfl
  · rintro (x | x) s <;> rfl
  · obtain ⟨⟨r, B⟩, V'⟩ := o
    simp only [toSend]
    generalize s.desk.note named pool B x r = W', testing B x r = ts
    rcases W'.2.bind _ with _ | ⟨⟨j, l⟩, q⟩
    · rcases ts with _ | ⟨a, j, v⟩ <;> (try rw [sending_test]) <;> cases x <;> first | rfl | (rename_i n x; cases x <;> rfl)
    · rw [sending_send]
      cases x with
      | act n x => cases x <;> rfl
      | _ => rfl
def gameHost : (x : Bytes ⊕ Move R) → State R → Code R (Two (fun _ => Out) Move.Reply x × State R)
  | .inl z, s => (·, s) <$> hashWith z
  | .inr x, s => move panel C C' N key x s
/-- The state of the game. -/
def abs (u : St R × Board R) : State R := ⟨u.1.1, u.1.2.1, u.1.2.2, u.2.2.2⟩
/-- The invariant beside a board. -/
def Tied (u : St R × Board R) : Prop := Held C N u.1.1 u.1.2.1 u.1.2.2 ∧ Follows key u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1.who

variable {panel C N key}
theorem toSend_some {B : Book p} {j} {l : Label R} {r} (hr : B.At l.attempt.1 r) : toSend B (some (j, l)) = some ((j, l), r) := by
  simp [toSend, show B.requests[l.attempt.1]? = _ from hr]
theorem tail_real {W W' : Desk R} {V V' y y'} {Bd : Board R} {round sends test} (r : β) (reply : Tag R) (t : Tied C N key ((W, V, y), Bd))
    (mv : Moved C N W V y W' V' y' round sends test) :
    let c := (fixing key W' V' round >>= fun _ => posting key r (W', V', y') reply (toSend W'.book sends) test).serve
      (hostOf (realBoard panel C C')) Bd
    (fun o => (o.1.1, abs (o.1.2, o.2))) <$> c = sending panel C C' key r ⟨W', V', y', Bd.2.2⟩ reply (toSend W'.book sends) test ∧
      Outer.Ends (fun o => Tied C N key (o.1.2, o.2)) c := by
  obtain ⟨k, m⟩ := t
  obtain ⟨Bd, M, kept⟩ := Bd
  have fx : (fixing key W' V' round).serve (hostOf (realBoard panel C C')) (Bd, M, kept) = pure ((), afterFix key W' V' Bd round, M, kept) := by
    cases round with
    | none => rfl
    | some a =>
      simp only [fixing, post, serve_call, hostOf, realBoard, board]
      exact if_pos (m.unfixed mv rfl)
  intro c
  simp only [c, serve_seq, fx, pure_bind]
  rcases sends with _ | ⟨j, l⟩
  · rcases test with _ | ⟨a, j, v⟩
    · exact ⟨rfl, mv.held, m.quiet k mv⟩
    · obtain ⟨rfl, -, al, m'⟩ := m.tests (panel := panel) k mv reply
      have ld : ((Bd.fixed a).map (·.lead)).getD 0 = W'.lead a := by
        obtain ⟨-, -, -, v₀, ph₀, -⟩ := mv.test a j v rfl
        obtain ⟨pa, ⟨q, tr⟩, -⟩ := k.sound.phase j a _ _ ph₀
        rw [show Bd.fixed a = _ from (m.quiet k mv).fixed a, if_pos ((mv.change.rounded _).2 (.inl ((k.sound.passed j _ pa).2 _ q tr)))]; rfl
      have nm : Bd.named a j = (W'.at' none 0).tagKey := by
        obtain ⟨-, -, -, v₀, ph₀, -⟩ := mv.test a j v rfl
        have m₁ : Follows key W' V' y' Bd M.who := m.quiet k mv
        have o : W'.book.opens a p.last j = some v₀ := Follows.still mv (l := .stage a p.last v₀) (k.sound.phase j a _ _ ph₀).2.2.2.1
        obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (m₁.filed _ j ((m₁.sent (.stage a p.last v₀) j trivial).2 o))
        obtain ⟨-, r, -, hr, rfl⟩ := m₁.jobs _ J hJ
        simp only [Record.named, (m₁.last a j).trans o, Option.bind_some, hJ, Option.map_some, Option.getD_some, jobOf]
        split_ifs <;> rfl
      simp only [toSend, Option.bind_none, posting, sending, post, serve_map, serve_call, hostOf, realBoard, board, afterFix, if_pos al,
        Functor.map_map, ld, nm]
      exact ⟨rfl, (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => ⟨mv.held.check .., m' _⟩) _)⟩
  · obtain ⟨rfl, req, hr, al, m'⟩ := m.send (panel := panel) k mv
    have e := send_job panel C C' key ⟨W', V', y', kept⟩ req j l
    simp only [toSend_some hr, posting, sending, post, serve_map, serve_call, hostOf, realBoard, board, afterFix, if_pos al, Functor.map_map]
    rw [e]
    exact ⟨rfl, (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun m => ⟨mv.held, m' (l.shown j m)⟩) _)⟩

theorem step_real (ok : p.Ok) (hC : #C ≤ p.f) (x : Bytes ⊕ Move R) (u : St R × Board R) (t : Tied C N key u) :
    let c := (fun r => (r.1.1, r.1.2, r.2)) <$> (outerHost panel C N key x u.1).serve (hostOf (realBoard panel C C')) u.2
    ((fun r => (r.1, abs r.2)) <$> c).Same (gameHost panel C C' N key x (abs u)) ∧ Outer.Ends (fun r => Tied C N key r.2) c := by
  obtain ⟨⟨W, V, y⟩, Bd, M, kept⟩ := u
  intro c
  rcases x with z | z | ⟨x, named, pool, reply⟩ | ⟨j, z, named⟩ | ⟨a, j, e⟩
  · simp only [c, outerHost, gameHost, post, serve_map, serve_call, hostOf, Functor.map_map]
    exact ⟨.refl _, (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => t) _)⟩
  · simp only [c, outerHost, gameHost, outerMove, move, post, serve_map, serve_call, hostOf, realBoard, board, Record.Allows, if_true,
      Functor.map_map]
    exact ⟨.refl _, (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun _ => t) _)⟩
  · simp only [c, outerHost, gameHost, outerMove, move_call]
    by_cases ad : W.Admits N x
    · have en := (t.1.step (key := key) ok hC x ad named pool).ends (hashWith (R := R))
      rw [if_pos ad, if_pos (show (abs ((W, V, y), Bd, M, kept)).desk.Admits N x from ad)]
      simp only [serve_seq _ (Prog.serve ..), early_served, bind_map_left, _root_.map_bind, Functor.map_map, restL]
      refine ⟨en.same fun o h => .of_eq ?_, (Outer.Ends.seq_iff _ _).2 (en.mono fun o h => (Outer.Ends.map_iff _ _).2 ?_)⟩
      · have := (tail_real (panel := panel) C' o.1.1 reply t h.2).1
        rwa [h.1] at this
      · have := (tail_real (panel := panel) C' o.1.1 reply t h.2).2
        rwa [h.1] at this
    · rw [if_neg ad, if_neg (show ¬ (abs ((W, V, y), Bd, M, kept)).desk.Admits N x from ad)]
      exact ⟨.refl _, t⟩
  · simp only [c, outerHost, gameHost, outerMove, move]
    by_cases h : ∃ c, W.Deposits panel C j z c
    · obtain ⟨k', al, m'⟩ := t.2.give (key := key) t.1 named h.choose_spec
      have e := values_at key ⟨gave W j z named, V, y, kept⟩ h.choose 0 (lotNames W z).1 (lotNames W z).2
      rw [dif_pos h, dif_pos (show ∃ c, (abs ((W, V, y), Bd, M, kept)).desk.Deposits panel C j z c from h)]
      simp only [post, serve_map, serve_call, hostOf, realBoard, board, if_pos al, Functor.map_map]
      rw [e]
      exact ⟨.of_eq (by cases z <;> rfl), (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun d => ⟨k', m' d⟩) _)⟩
    · rw [dif_neg h, dif_neg (show ¬ ∃ c, (abs ((W, V, y), Bd, M, kept)).desk.Deposits panel C j z c from h)]
      exact ⟨.refl _, t⟩
  · show ((fun r => (r.1, abs r.2)) <$> c).Same (move panel C C' N key (.answer a j e) ⟨W, V, y, kept⟩) ∧ _
    simp only [c, outerHost, outerMove, move]
    rcases h : W.book.releases a j with _ | v
    · exact ⟨.refl _, t⟩
    rcases hr : W.book.requests[a.1]? with _ | r
    · exact ⟨.refl _, t⟩
    dsimp only
    by_cases hn : (a, j) ∈ W.answered
    · rw [if_pos hn, if_pos hn]; exact ⟨.refl _, t⟩
    · rw [if_neg hn, if_neg hn]
      obtain ⟨al, m'⟩ := t.2.answer (panel := panel) t.1 e h hr hn rfl
      have e' := send_job panel C C' key ⟨W, V, y, kept⟩ r j (.answer a v e)
      simp only [post, serve_map, serve_call, hostOf, realBoard, board, if_pos al, Functor.map_map, bind_pure_comp]
      rw [e']
      exact ⟨.refl _, (Outer.Ends.map_iff _ _).2 (Outer.Ends.all (fun m => ⟨t.1.answered .., m' m⟩) _)⟩

/-! ## The whole game -/
variable (panel C N)
theorem hashes_served (h : Host R) (c : P α) (B : Board R) :
    (c.via fun z => post (R := R) (.inl z)).serve (hostOf h) B = (·, B) <$> c.via hashWith := by
  rw [serve_via, ← serve_still]
  exact congrArg (fun g => Prog.serve g c B) (funext₂ fun z B => serve_call ..)
theorem hashes_kept (c : P α) (T) : (c.via (hashWith (R := R))).serve (keeps Table.law) T = (·, T) <$> c := by
  rw [serve_via]
  conv_rhs => rw [← via_self c, ← serve_still]
  exact congrArg (fun g => Prog.serve g c T) (funext₂ fun z B => serve_call ..)
theorem aside_then (c : Code R α) (g : α → P β) : aside Table.law (c >>= fun a => (g a).via hashWith) = aside Table.law c >>= g := by
  simp only [aside, serve_seq, hashes_kept, _root_.map_bind, bind_map_left, Functor.map_map, id_map']
theorem game_eq (A : Player R (Bytes × Sig)) : game panel C C' N A = sample (ideal Stock.key) >>= fun key =>
    aside Table.law (A.serve (gameHost panel C C' N key) {}) >>= fun r => won key r.1 r.2.desk.book := by
  rw [game]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) (funext fun r => ?_))
  · rintro (x | x) s <;> rfl
  · rw [won, ← bind_pure_comp]
theorem run_outer (h : Host R) (A : Player R (Bytes × Sig)) : run h (outer panel C N A) = sample (ideal Stock.key) >>= fun key =>
    aside Table.law ((fun r => (r.1.1, abs (r.1.2, r.2))) <$> (A.serve (outerHost panel C N key) ({}, {}, 0)).serve (hostOf h) ({}, {}, 0)) >>=
      fun r => won key r.1 r.2.desk.book := by
  rw [run_eq, outer]
  simp only [← aside_then]
  simp only [aside, serve_seq, serve_sample, serve_map, hashes_served, _root_.map_bind, bind_map_left, Functor.map_map]
  rfl
theorem game_le (ok : p.Ok) (hC : #C ≤ p.f) (A : Player R (Bytes × Sig)) :
    Pr (game panel C C' N A) ≤ Pr (run (realBoard panel C C') (outer panel C N A)) := by
  have : (run (realBoard panel C C') (outer panel C N A)).Same (game panel C C' N A) := by
    rw [run_outer, game_eq]
    refine Prog.Same.right _ fun key => Prog.Same.left (Prog.Same.map (Prog.Same.serve ?_ _ _) _) _
    rw [serve_serve_pair, Functor.map_map]
    exact serve_abs_inv abs (Tied C N key) (step_real C' ok hC) A (({}, {}, 0), {}, {}, 0) ⟨Held.first ok hC, Follows.first⟩
  rw [← World.rom_pr, ← World.rom_pr]; exact (this.pr _).ge

end MoulinCores.Wire.First.Ends
