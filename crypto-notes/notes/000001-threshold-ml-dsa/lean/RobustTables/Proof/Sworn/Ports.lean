import RobustTables.Proof.Sworn.Tower

/-! # The ports under fixed functions -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g g' : Fns Y C}

theorem law_byFun {Z α : Type} {V : Z → Type} (f : (z : Z) → V z) (c : Prog Z V α) (u : Unit) : lawWith (byFun f) c u = (fixed f c).map (·, ()) := by
  rw [fixed_eq_lawWith, PMF.map_comp]
  exact (PMF.map_id _).symm
theorem gives_fixed {Z α : Type} {V : Z → Type} {f : (z : Z) → V z} {c : Prog Z V α} {v} (h : fixed f c = .pure v) : Gives (byFun f) c v := fun u => by
  rw [law_byFun, h, PMF.pure_map]
theorem law_foldlM {Z σ β γ : Type} {V : Z → Type} {H : (z : Z) → σ → PMF (V z × σ)} {f : β → γ → Prog Z V β} {F : β → γ → β} {t : σ}
    (h : ∀ b c, lawWith H (f b c) t = .pure (F b c, t)) (l : List γ) (b : β) : lawWith H (l.foldlM f b) t = .pure (l.foldl F b, t) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => rw [List.foldlM_cons, lawWith_seq, h, PMF.pure_bind]; exact ih _
theorem foldl_masks (r : X.Dispute → Sym2 p.Party → X.Both) (l : List X.Dispute) (W : X.World) :
    l.foldl (fun (W : X.World) d => { W with masks := update W.masks d (r d) }) W = { W with masks := fun d => if d ∈ l then r d else W.masks d } := by
  induction l generalizing W with
  | nil => simp
  | cons d l ih =>
    rw [List.foldl_cons, ih]
    congr 1
    funext e
    by_cases a : e ∈ l <;> by_cases b : e = d <;> simp [a, b]

/-! ## Honest parties -/
theorem true_extra (z : Y.Extra C) : Gives (byFun g) (extra z) (g (.inr z)) := gives_fixed rfl
theorem true_more (k : Linked g g') {z : Y.More C} (h : ∀ l e u, z ≠ .pad l e u) : Gives (byFun g) (extra (.inl z)) (more g' z) :=
  (true_extra (.inl z)).of_eq (k.rest z h)
theorem true_early (k : Linked g g') (z : X.Early) : Gives (byFun g) (routed (early z)) (low g' (.inr (.inl z))) :=
  (gives_fixed (v := low g (.inr (.inl z))) rfl).of_eq (k.base _ (by rintro ⟨l, e | e⟩ <;> cases e))
theorem true_late (k : Linked g g') {z : X.Late} (h : ∀ l, z ≠ .known l) : Gives (byFun g) (routed (lift (asked z))) (latesOf (low g') (.inl z)) := by
  refine Gives.of_eq (v := low g (.inl (.inr (.inl z)))) ?_ (k.base _ ?_)
  · cases z with
    | known l => exact (h l rfl).elim
    | _ => exact gives_fixed rfl
  · rintro ⟨l, e | e⟩ <;> cases e
    exact h l rfl
theorem true_statement (k : Linked g g') (s : X.State) (F j c) :
    Gives (byFun g) (statement (truePorts (Y := Y) (C := C) key s).early (truePorts key s).late F j c) (statementOf Y (low g') F j c) := by
  rcases c with (_ | _) | _ | _
  exacts [(true_early k _).map _, .pure _, (true_late k (z := .lanes ..) fun _ => nofun).map _, (true_late k (z := .weights _) fun _ => nofun).map _]
/-- The values of one more item. -/
def adding (key : Key) (a : All X) (V : Vault p) (W : X.World) : Item → X.World := let o : Values X.R := values key V; fun
  | .attempt n => { W with
      keys := update W.keys n (a (.inr (.inr n))), nonce := update W.nonce n (V.nonces n).x, vault := { W.vault with nonces := update W.vault.nonces n (V.nonces n) }
      values := { W.values with μ := update W.values.μ n (o.μ n), second := update W.values.second n (o.second n) } }
  | .kit κ => { W with
      kit := update W.kit κ (wiresOf a (.kitKeys κ)), vault := { W.vault with kits := update W.vault.kits κ (V.kits κ) }
      values := { W.values with mask := update W.values.mask κ (o.mask κ), bit := update W.values.bit κ (o.bit κ) } }
  | .coin n => { W with
      coin := update W.coin n (wiresOf a (.coinKeys n)), vault := { W.vault with coins := update W.vault.coins n (V.coins n) }
      values := { W.values with toss := update W.values.toss n (o.toss n) } }
theorem update_ite {β : Type} {P P' : Name → Prop} {_ : DecidablePred P} {_ : DecidablePred P'} (f f' : Name → β) (n : Name) (h : ∀ k, P' k ↔ k = n ∨ P k) :
    update (fun k => if P k then f k else f' k) n (f n) = fun k => if P' k then f k else f' k := funext fun k => by
  by_cases e : k = n <;> simp [e, h]
theorem foldl_adding (a : All X) (t : PairKeys X) (F : X.Front) (V : Vault p) (src : X.Sources) (side) (l l' : List Item) :
    l.foldl (adding key a V) { worldOf key a t F V ⟨l', []⟩ side with named := (named F src side).named, points := (named F src side).points } =
      { worldOf key a t F V ⟨l.reverse ++ l', []⟩ side with named := (named F src side).named, points := (named F src side).points } := by
  induction l generalizing l' with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append, ← ih]
    congr 1
    cases y <;> simp only [adding, worldOf, List.mem_cons, reduceCtorEq, false_or, Item.attempt.injEq, Item.kit.injEq, Item.coin.injEq] <;>
      congr 1 <;> (try congr 1) <;> exact update_ite _ _ _ fun _ => .rfl
theorem true_world (k : Linked g g') (s : X.State) (src side) :
    Gives (byFun g) (trueWorld key s src side) (worldOf key (low g') (keysIn g') s.1 s.2.2 src side) := fun u => by
  have base (z) (h : ¬ IsPad z) (c : Y.Code C _) (e : fixed g c = .pure (low g z)) : Gives (byFun g) c (low g' z) := (gives_fixed e).of_eq (k.base z h)
  rw [trueWorld, (true_extra (.inr ())).seq, lawWith_seq, law_foldlM (F := adding key (low g') s.2.2), PMF.pure_bind,
    law_foldlM (F := fun W d => { W with masks := update W.masks d (latesOf (low g') (.inr d)) }), foldl_masks]
  · have := foldl_adding (key := key) (low g') (keysIn g') s.1 s.2.2 src side src.items []
    rw [← k.keys] at this ⊢
    refine congrArg (fun W => PMF.pure (W, u)) ?_
    simp only [worldOf, List.not_mem_nil, if_false, List.append_nil, List.mem_reverse] at this ⊢
    erw [this]
    rfl
  · exact fun W d => (base (.inl (.inr (.inr d))) (by rintro ⟨l, e | e⟩ <;> cases e) _ rfl).map _ u
  · rintro W (n | n | n)
    · exact (base (.inr (.inr n)) (by rintro ⟨l, e | e⟩ <;> cases e) _ rfl).map _ u
    · exact (base (.inl (.inl (.inr (.kitKeys n)))) (by rintro ⟨l, e | e⟩ <;> cases e) _ rfl).map _ u
    · exact (base (.inl (.inl (.inr (.coinKeys n)))) (by rintro ⟨l, e | e⟩ <;> cases e) _ rfl).map _ u

/-! ## The simulator -/
variable (C' Q key g) (N : Note Y C) (s : X.State)
theorem inner_play (x : X.Move) : lawWith (inner C' Q key g) (play x) (N, s, ()) = (fixed (low g) (move C C' Q key x s)).map fun r => (r.1, N, r.2, ()) := by
  refine (lawWith_call (inner C' Q key g) (.inl (.inr x)) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, law_byFun, Pairs.fixed_lift, PMF.map_comp]; rfl
theorem inner_still {x : X.Move} {v} (h : fixed (low g) (move C C' Q key x s) = .pure (v, s)) :
    lawWith (inner C' Q key g) (play x) (N, s, ()) = .pure (v, N, s, ()) := by rw [inner_play, h, PMF.pure_map]
theorem inner_hash (z : Bytes) : lawWith (inner C' Q key g) (lift (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z))) (N, s, ()) =
    .pure (g (.inl (.inl (.inl (.inl z)))), N, s, ()) := by
  refine (lawWith_call (inner C' Q key g) (.inl (.inl z)) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, byFun, PMF.pure_map]
theorem inner_more (z : Y.More C) : lawWith (inner C' Q key g) (own (V := Extra.Val) (.inl z)) (N, s, ()) = .pure (more g z, noted z (more g z) N, s, ()) := by
  refine (lawWith_call (inner C' Q key g) (.inr (.inl z)) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inl z) (), PMF.pure_map]; rfl
theorem inner_keys : lawWith (inner C' Q key g) (own (V := Extra.Val) (.inr ())) (N, s, ()) = .pure (keysIn g, N, s, ()) := by
  refine (lawWith_call (inner C' Q key g) (.inr (.inr ())) _).trans ?_
  simp only [inner, under, noting, playing, lawWith_map, lawWith_call, true_extra (g := g) (.inr ()) (), PMF.pure_map]; rfl
theorem false_early (z : X.Early) : lawWith (inner C' Q key g) (play (.ask z)) (N, s, ()) = .pure (low g (.inr (.inl z)), N, s, ()) :=
  inner_still C' Q key g N s rfl
theorem false_late (z : X.Late) : lawWith (inner C' Q key g) (play (.late (.ask z))) (N, s, ()) = .pure (latesOf (low g) (.inl z), N, s, ()) :=
  inner_still C' Q key g N s rfl
theorem false_statement {F F' : X.Front} (e : F'.names = F.names) (j c) : lawWith (inner C' Q key g)
    (statement (falsePorts (Y := Y) (C := C) F').early (falsePorts F').late F' j c) (N, s, ()) = .pure (statementOf Y (low g) F j c, N, s, ()) := by
  rcases c with (_ | _) | _ | _
  on_goal 2 => rfl
  all_goals simp only [statement, falsePorts, lawWith_map, statementOf, Front.at', e]
  · erw [false_early]; exact PMF.pure_map _ _
  · erw [false_late]; exact PMF.pure_map _ _
  · erw [false_late]; exact PMF.pure_map _ _
theorem false_world (F : X.Front) (src side) : lawWith (inner C' Q key g) ((falsePorts F).world src side) (N, s, ()) =
    .pure (falseOf (low g) (keysIn g) C F src side, N, s, ()) := by
  simp only [falsePorts]
  rw [lawWith_seq, inner_keys, PMF.pure_bind,
    law_foldlM (F := fun W d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (low g) (.inr d) e else 0 }), foldl_masks]
  · rfl
  · intro W d
    rw [lawWith_map, inner_still C' Q key g N s (x := .late (.masks d)) rfl, PMF.pure_map]
    rfl
variable {s} in
theorem false_told (h : Kept C C' key (low g) s) {j} (hj : j ∉ C) (F c) :
    lawWith (inner C' Q key g) ((falsePorts F).told j c) (N, s, ()) = .pure (Told s j c, N, s, ()) := by
  obtain ⟨F₀, W, V⟩ := s
  rcases c with c | c
  · refine inner_still C' Q key g N _ (x := .judge j c) ?_
    by_cases e : c ∈ F₀.told j
    · rw [Firm.move, fixed_map, (h.whole.2.told j c e).2]
      exact (PMF.pure_map _ _).trans (congrArg (fun x => PMF.pure (x, F₀, W, V)) (by simp [Told, e]))
    · obtain ⟨t, u⟩ : ∃ t, fixed (low g) (c.holds C' F₀ V j) = .pure t := by cases c <;> exact ⟨_, rfl⟩
      rw [Firm.move, fixed_map, u]
      exact (PMF.pure_map _ _).trans (congrArg (fun x => PMF.pure (x, F₀, W, V)) (by simp [Told, e, hj]))
  · refine inner_still C' Q key g N _ (x := .late (.judge j c)) ?_
    show fixed _ ((fun r => (r.1, F₀, r.2)) <$> lift (step C C' Q key (.judge j c) (W, V))) = _
    rw [fixed_map, Pairs.fixed_rear, step, (After.gives_holds C' key _ _ _ W.desk V j c).law_map, PMF.pure_map, PMF.pure_map]
    refine congrArg (fun x => PMF.pure (x, F₀, W, V)) (propext ⟨fun e => e.2.resolve_left hj, fun e => ⟨(h.whole.1.told j c e).2, .inr e⟩⟩)
/-- The party holds the list, and has answered on it with a sketch toward `l`. -/
def Holding (j : p.Party) (n : Name) (l : p.Party) : Prop := ∃ a ∈ s.2.1.answered j n, (j, n) ∈ s.2.1.holds ∧ l ∈ a.1.view.list.signers.erase j
theorem fixed_sign (j n l) : ∃ S, fixed (low g) (move C C' Q key (.late (.sign j n l)) s) = .pure (Holding s j n l, s.1, { s.2.1 with signed := S }, s.2.2) := by
  obtain ⟨F, W, V⟩ := s
  show ∃ S, PMF.pure (_, F, _) = _
  simp only [Holding]
  cases W.answered j n with
  | none => exact ⟨W.signed, by simp⟩
  | some a =>
    simp only [Option.elim_some]
    split_ifs with e
    · exact ⟨_, congrArg (fun x => PMF.pure (x, F, _, V)) (eq_true ⟨a, rfl, e⟩).symm⟩
    · exact ⟨W.signed, congrArg (fun x => PMF.pure (x, F, W, V)) (eq_false fun ⟨b, u, w⟩ => e (Option.some.inj u ▸ w)).symm⟩

end RobustTables.Sworn
