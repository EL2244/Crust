import MoulinCores.Proof.Wire.Ends.Real
import MoulinCores.Proof.Wire.Relay

/-! # The last board and the translator under a fixed function in place of the hash -/
noncomputable section
namespace MoulinCores.Wire.First.Ends
open Common Common.KeyOnly Finset Function Classical Outer
open Relay (both byG mean_aside lawWith_table fixed_true spent_zero last withG half echoed)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type} (g : Bytes → Out) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)

abbrev Tb (R : Rings p) := Tab (Table.Val (R := R))
def relayHost : (x : Bytes ⊕ Move R) → Desk R × Notes R → First.Relay R (Two (fun _ => Out) Move.Reply x × Desk R × Notes R)
  | .inl z, s => (·, s) <$> pass (.inl z)
  | .inr x, s => relay panel C C' N x s
/-- What answers the calls of `outer`. -/
def below : (x : Bytes ⊕ Post R) → Board R × Tb R × Unit → PMF (Two (fun _ => Out) Post.Reply x × Board R × Tb R × Unit) :=
  under (both Table.law (byG g)) (hostOf (lockBoard (R := R) panel C C'))
/-- What answers the calls of the translator. -/
def above (key : Key) := both (Table.law (R := R)) fun x s => fixed (V := fun _ => Out) g (oneHost C N key x s)
abbrev Left (R : Rings p) := St R × Board R × Tb R × Unit
abbrev Right (R : Rings p) := (Desk R × Notes R) × Tb R × Book p × Vault p
def hostL (key : Key) : (x : Bytes ⊕ Move R) → Left R → PMF (Two (fun _ => Out) Move.Reply x × Left R) :=
  under (below (R := R) g panel C C') (outerHost panel C N key)
def hostR (key : Key) : (x : Bytes ⊕ Move R) → Right R → PMF (Two (fun _ => Out) Move.Reply x × Right R) :=
  under (above (R := R) g C N key) (relayHost panel C C' N)

theorem below_hash (z : Bytes) (t) : below (R := R) g panel C C' (.inl z) t = .pure (g z, t) := by
  simp only [below, under, hostOf, hashWith, lawWith_map, lawWith_call, both, byG, PMF.pure_map]
theorem lawWith_onHash (c : P α) (t) :
    lawWith (below (R := R) g panel C C') (c.via fun z => post (.inl z)) t = (fixed (V := fun _ => Out) g c).map (·, t) := by
  induction c using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, fixed_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, ih]
  | hc z k ih => simp only [via_bind, via_call, post, lawWith_call_seq, below_hash, PMF.pure_bind, fixed_bind, fixed_call]; exact ih _
theorem won_eq (key : Key) (a) (B : Book p) : won key a B = MoulinCores.won key a (B, {}) := by
  rw [won, MoulinCores.won, ← bind_pure_comp]

theorem left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (lockBoard panel C C') (outer panel C N A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (hostL g panel C C' N key) A (({}, {}, 0), ({}, {}, 0), fun _ => none, ())) fun r =>
      last g key r.1 r.2.1.1.book := by
  rw [fixed_true, run_eq, mean_lawWith_map, mean_aside, mean_lawWith_serve, outer, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (below g panel C C') (outerHost panel C N key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (lawWith_onHash g panel C C' _ _)).trans ?_
  rw [mean_map, last, ← mean_ind_true, won_eq]
theorem right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (MoulinCores.game C N (translate panel C C' N A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (hostR g panel C C' N key) A (({}, {}), fun _ => none, {}, {})) fun r =>
      last g key r.1 r.2.2.2.1 := by
  have e : translate panel C C' N A = Prod.fst <$> aside Table.law (A.serve (relayHost panel C C' N) ({}, {})) := by
    unfold translate; congr 3
  rw [game_whole]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun key _ => ?_
  rw [fixed_lawWith, e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl
/-- A relation between the states of the two hosts that each move keeps gives the step. -/
theorem of_coupled (A : Player R (Bytes × Sig)) (Rel : Key → Left R → Right R → Prop)
    (first : ∀ key, Rel key (({}, {}, 0), ({}, {}, 0), fun _ => none, ()) (({}, {}), fun _ => none, {}, {}))
    (step : ∀ g key x s t, Rel key s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel key r.2 r'.2) 1 0 (hostL (R := R) g panel C C' N key x s) (hostR g panel C C' N key x t))
    (ends : ∀ key s t, Rel key s t → s.1.1.book.key = t.2.2.1.key ∧ s.1.1.book.signed = t.2.2.1.signed) :
    Pr (run (lockBoard panel C C') (outer panel C N A)) ≤ Pr (MoulinCores.game C N (translate panel C C' N A)) := by
  have h := Whole.lift (fun _ : Bytes => unif Out) (run (lockBoard panel C C') (outer panel C N A))
    (MoulinCores.game C N (translate panel C C' N A)) (pure False) (pure False) 1 0 fun g => by
    simp only [fixed_false, add_zero, one_mul, left, right]
    refine mean_mono _ fun key _ => ?_
    have c := Coupled.run (Inv := fun _ => Rel key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
      (fun x s t n _ r => (step g key x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A) (first key)
    have := c (fun r => last g key r.1 r.2.1.1.book) (fun r => last g key r.1 r.2.2.2.1) (fun _ => PMF.coe_le_one _ _)
      fun r r' ⟨e, _, i⟩ => by simp only [last, MoulinCores.won, e, (ends key _ _ i).1, (ends key _ _ i).2, le_refl]
    rwa [pow_zero, one_mul, mul_zero, add_zero] at this
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at h
  simp only [← Ladder.law_eq_lazy] at h
  exact ENNReal.toReal_mono (law_top _) h

/-! ## The made-up message -/
abbrev Deposits (R : Rings p) := (p.Party → (Lot.pool 0).Msg R) × (p.Party → (Lot.kit 0).Msg R) × (p.Party → (Lot.nonce 0).Msg R)
def aidOf (c : p.Crew) (m : Named R) (d : Deposits R) : Products R :=
  let sum (y : Lot) (d : p.Party → y.Msg R) : y.Msg R := ∑ j ∈ panel c \ p.signers c,
    if j ∈ C then (products C' (panel c) m (blank m) 0 j).part y else d j
  joined (sum (.pool 0) d.1) (sum (.kit 0) d.2.1) (sum (.nonce 0) d.2.2)
def opensOf (c : p.Crew) (m : Named R) (M : Notes R) (x : Products R) : Label R → Prop
  | .answer a v e => v.mask = M.mask a ∧ e.1 = (M.opening panel C C' c m x a v).1 | _ => False
/-- The message before wrap and lock. -/
def msgOf (c : p.Crew) (lead : High) (m : Named R) (M : Notes R) (j : p.Party) (l : Label R) (d : Deposits R) (ξ : p.Party → Twin R)
    (u : l.Msg) : l.Msg :=
  let x := aidOf panel C C' c m d
  l.gather c j fun O => if (O \ C).erase j ⊆ M.who l then
    l.hide C (opensOf panel C C' c m M x l) (M.total C lead m x ξ l - known panel C C' c m l O - ∑ i ∈ (O \ C).erase j, M.sent l i) u else u
def anyMsg : (l : Label R) → PMF l.Msg | .top .. | .stage .. | .open .. | .answer .. => unif _
section Draws
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type}
def keysOf : Label R → With (R := R) Q A (p.Party → Twin R) | .answer a v e => look (.keys a v e) | _ => pure 0
/-- The draws of `fake`, for a rule `mk` that gives the message before wrap and lock. -/
def draws (c : p.Crew) (ν : Name) (j : p.Party) (l : Label R) (mk : Deposits R → (p.Party → Twin R) → l.Msg → l.Msg) :
    With (R := R) Q A (l.Msg × l.Msg × Deposits R × (p.Party → Twin R)) := do
  let d₁ ← deposit (.pool l.kit.1); let d₂ ← deposit (.kit l.kit); let d₃ ← deposit (.nonce ν)
  let ξ ← keysOf l
  let u : l.Msg ← sample (anyMsg l)
  let out ← if j = apart C c j then pure (mk (d₁, d₂, d₃) ξ u) else cover c (ξ j) j l (mk (d₁, d₂, d₃) ξ u)
  pure (l.shown j out, mk (d₁, d₂, d₃) ξ u, (d₁, d₂, d₃), ξ)
def noted (M : Notes R) (j : p.Party) (l : Label R) (m : l.Msg) : Notes R :=
  { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }
theorem fake_eq (c lead m ν) (M : Notes R) (j : p.Party) (l : Label R) :
    fake (Q := Q) (A := A) panel C C' c lead m ν M j l = (fun r => (r.1, noted M j l r.2.1, aidOf panel C C' c m r.2.2.1, r.2.2.2,
      opensOf panel C C' c m M (aidOf panel C C' c m r.2.2.1) l)) <$> draws C c ν j l (msgOf panel C C' c lead m M j l) := by
  simp only [fake, aid, draws, _root_.map_bind, map_pure, bind_map_left, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun d₁ => congrArg _ (funext fun d₂ => congrArg _ (funext fun d₃ => ?_)))
  cases l with
  | answer a v e =>
    simp only [keysOf]
    refine congrArg _ (funext fun ξ => congrArg _ (funext fun u => ?_))
    by_cases h : j = apart C c j
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, _root_.map_bind]; rfl
  | _ =>
    simp only [keysOf, pure_bind]
    refine congrArg _ (funext fun u => ?_)
    by_cases h : j = apart C c j
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
theorem draws_via (h : (x : Q ⊕ Table R) → With (R := R) Q' A' (Two A Table.Val x)) (hh : ∀ z, h (.inr z) = look z) (c ν j l mk) :
    (draws (Q := Q) (A := A) C c ν j l mk).via h = draws C c ν j l mk := by
  have e (z : Table R) : (look (Q := Q) (A := A) z).via h = look z := (via_call h _).trans (hh z)
  have d (y : Lot) : (deposit (R := R) (Q := Q) (A := A) y).via h = deposit y := (via_map ..).trans (congrArg _ (e _))
  have s : (keysOf (Q := Q) (A := A) l).via h = keysOf l := by
    cases l with
    | answer => exact e _
    | _ => rfl
  have cv (s m) : (cover (Q := Q) (A := A) c s j l m).via h = cover c s j l m := by
    cases l with
    | answer => exact (via_bind h _ _).trans (congrArg₂ _ (e _) (funext fun _ => (via_bind h _ _).trans (congrArg₂ _ (e _) rfl)))
    | _ => rfl
  simp only [draws, via_bind, via_pure, via_sample, via_ite, d, s, cv]
end Draws
/-- The distribution of these draws, with the table of the oracles. -/
def drawn (c : p.Crew) (ν : Name) (j : p.Party) (l : Label R) (mk : Deposits R → (p.Party → Twin R) → l.Msg → l.Msg) (T : Tb R) :=
  lawWith (ro Table.law) ((draws (Q := Empty) (A := fun _ => Unit) C c ν j l mk).via fun | .inl e => e.elim | .inr z => call z) T
theorem lawWith_draws {Q τ : Type} {A : Q → Type} (G : (x : Q) → τ → PMF (A x × τ)) (c ν j) (l : Label R) (mk) (u) :
    lawWith (both Table.law G) (draws C c ν j l mk) u = (drawn C c ν j l mk u.1).map fun r => (r.1, r.2, u.2) := by
  rw [drawn, ← lawWith_table Table.law G, via_via, draws_via C _ fun z => via_call _ _]

/-! ## The hosts below the two sides -/
variable (key : Key)
theorem below_post (z : Bytes) (t) : lawWith (below (R := R) g panel C C') (post (.inl z)) t = .pure (g z, t) :=
  (lawWith_call ..).trans (below_hash g panel C C' z t)
theorem below_early (c : MoulinCores.Code p α) (V : Vault p) (t) :
    lawWith (below (R := R) g panel C C') (c.serve (early (fun z => post (.inl z)) key) V) t =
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
theorem above_echo (x : Call p) (r : x.Reply) (c : MoulinCores.Code p α) (u) :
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

/-! ## The rest of a call -/
/-- The test of the translator. -/
def okOf (W : Desk R) (M : Notes R) (B : Book p) (reply : Tag R) (a : Name) (j : p.Party) (v : View) : Prop :=
  ∃ req v₀, B.requests[a.1]? = some req ∧ B.opens a p.last j = some v₀ ∧
    M.Checks panel C C' req.crew (W.lead a) (W.points a (req.nonce a.2) v.kit) a j v₀ v reply
def faking {β : Type} (r : β) (W : Desk R) (M : Notes R) (B : Book p) (reply : Tag R) : Option ((p.Party × Label R) × Request p) →
    Option (Name × p.Party × View) → First.Relay R ((β × Option ((l : Label R) × l.Msg) × Prop) × Desk R × Notes R)
  | some ((j, l), req), _ => (fun o => ((r, some ⟨l, o.1⟩, False), W, o.2.1)) <$>
      fake panel C C' (W.crew req l) (W.lead l.attempt) (W.points l.attempt (req.nonce l.attempt.2) l.kit) (req.nonce l.attempt.2) M j l
  | none, some (a, j, v) => pure ((r, none, okOf panel C C' W M B reply a j v), check W a j (okOf panel C C' W M B reply a j v), M)
  | none, none => pure ((r, none, False), W, M)
def restR (W : Desk R) (M : Notes R) (x : Call p) (named : ℕ → Named R) (pool : ℕ) (reply : Tag R) (r' : x.Reply) (o : x.Reply × Book p) :
    First.Relay R ((Move.call x named pool reply).Reply × Desk R × Notes R) :=
  let r := if Call.Late x then o.1 else r'; let W' := W.note named pool o.2 x r
  faking panel C C' r W'.1 (M.learn x r') o.2 reply (toSend o.2 W'.2) (testing o.2 x r)
variable {W : Desk R} {x : Call p} (named : ℕ → Named R) (pool : ℕ) (reply : Tag R)
theorem relay_eq (hx : W.Admits N x) (M) : relay panel C C' N (.call x named pool reply) (W, M) = pass (.inr x) >>= fun r' =>
    ((Book.step C N x W.book).via fun | .inl z => pass (.inl z) | .inr z => pure (echo x r' z)) >>=
      restR panel C C' W M x named pool reply r' := by
  rw [relay, if_pos hx]
  refine congrArg _ (funext fun r' => congrArg _ (funext fun ⟨r, B⟩ => ?_))
  simp only [restR, toSend]
  generalize W.note named pool B x _ = W', testing B x _ = ts
  rcases W'.2.bind _ with _ | ⟨⟨j, l⟩, q⟩
  · rcases ts with _ | ⟨a, j, v⟩ <;> rfl
  · simp only [faking, ← bind_pure_comp]
theorem hostL_call (hx : W.Admits N x) (V y t) : hostL g panel C C' N key (.inr (.call x named pool reply)) ((W, V, y), t) =
    (lawWith (withG g (half key)) (Book.step C N x W.book) V).bind fun o =>
      (lawWith (below g panel C C') (restL key W V y x named pool reply o) t).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [hostL, under, outerHost, outerMove, if_pos hx, lawWith_seq, below_early, PMF.bind_map, PMF.map_bind, comp_def]
theorem hostR_call (hx : W.Admits N x) (M T B V) : hostR g panel C C' N key (.inr (.call x named pool reply)) ((W, M), T, B, V) =
    (lawWith (withG g (Vault.answer key)) (Book.step C N x B) V).bind fun o =>
      (lawWith (withG g (echoed x o.1.1)) (Book.step C N x W.book) ()).bind fun m =>
        (lawWith (above g C N key) (restR panel C C' W M x named pool reply o.1.1 m.1) (T, o.1.2, o.2)).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [hostR, under, relayHost, relay_eq panel C C' N named pool reply hx, lawWith_seq, above_echo, PMF.bind_map, PMF.map_bind, comp_def]
  erw [above_call g C N key x]
  simp only [PMF.bind_map, comp_def]

theorem below_fix (a : Name) (f : Fixed) (Bd : Board R) (h : Bd.1.fixed a = none) (u) :
    lawWith (below g panel C C') (post (.inr (.fix a f))) (Bd, u) = .pure ((), (Bd.1.note (.fix a f) (), Bd.2), u) := by
  simp only [post, lawWith_call, below, under, hostOf, lockBoard, board, Record.Allows, h, if_true, map_pure, lawWith_pure, PMF.pure_map]
theorem below_test (a j v t) (Bd : Record R) (M kept) (h : Bd.Allows panel C M.who (.test a j v t)) (u) :
    lawWith (below g panel C C') (post (.inr (.test a j v t))) ((Bd, M, kept), u) =
      let ok := ∃ v₀ J, Bd.last a j = some v₀ ∧ Bd.jobs (.stage a p.last v₀) = some J ∧
        (J.notes M (.stage a p.last v₀)).Checks panel C C' J.crew J.fixed.lead J.named a j v₀ v t
      .pure (ok, (Bd.note (.test a j v t) ok, M, kept), u) := by
  simp only [post, lawWith_call, below, under, hostOf, lockBoard, board, if_pos h, map_pure, lawWith_pure, PMF.pure_map]
/-- The notes of the last board after a message. -/
def afterSend (J : Job R) (M : Notes R) (x : Products R) (ξ : p.Party → Twin R) (opens : Prop) (j : p.Party) : Label R → PMF (Notes R)
  | .answer a v e => if p.signers J.crew \ C ⊆ M.who (.answer a v e) ∧ opens then
      (unif _).map (M.ends panel C C' J.crew J.named x ξ a v e (apart C J.crew j) (J.base.verdict C v)) else .pure M
  | _ => .pure M
theorem below_send (j l) (J : Job R) (Bd : Record R) (M kept) (h : Bd.Allows panel C M.who (.send j l J)) (T) :
    lawWith (below g panel C C') (post (.inr (.send j l J))) ((Bd, M, kept), T, ()) =
      (drawn C J.crew J.nonce j l (msgOf panel C C' J.crew J.fixed.lead J.named (J.notes M l) j l) T).bind fun r =>
        let x := aidOf panel C C' J.crew J.named r.1.2.2.1
        (afterSend panel C C' J (noted (J.notes M l) j l r.1.2.1) x r.1.2.2.2 (opensOf panel C C' J.crew J.named (J.notes M l) x l) j l).map
          fun M' => (r.1.1, (Bd.note (.send j l J) r.1.1, M', kept), r.2, ()) := by
  simp only [post, lawWith_call, below, under, hostOf, lockBoard, board, if_pos h, fake_eq, bind_map_left, lawWith_map, lawWith_seq,
    lawWith_draws, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  cases l with
  | answer a v e =>
    simp only [comp_apply, afterSend]
    split_ifs <;> simp only [lawWith_seq, lawWith_map, lawWith_sample, lawWith_pure, PMF.pure_bind, PMF.pure_map, PMF.map_comp, PMF.bind_map,
      PMF.map_bind, ← PMF.bind_pure_comp, PMF.bind_bind, comp_def]
  | _ => simp only [comp_apply, afterSend, pure_bind, lawWith_pure, PMF.pure_map, PMF.pure_bind]

end MoulinCores.Wire.First.Ends
