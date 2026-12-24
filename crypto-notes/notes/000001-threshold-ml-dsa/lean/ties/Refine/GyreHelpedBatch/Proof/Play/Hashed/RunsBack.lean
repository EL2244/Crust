import Refine.GyreHelpedBatch.Proof.Play.Hashed.RunsApart
import GyreHelped.Engine.Proof.Carry.Step.Local
/-! # The model's side of a path -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α β : Type} {u : (s : Spot c) → s.V} {τ : Bool} {t t' t'' : Trace c} {w : Where c} {T T' : Tab c}
  {ω ω' : Table c.p lock} {s s' : Rec c} {C C' : Cells c} {g : F11}

/-! ## The table of the oracles -/
theorem _root_.Refine.GyreHelpedBatch.Play.Tab.Le.refl (T : Tab c) : T.Le T := fun _ _ h => h
theorem _root_.Refine.GyreHelpedBatch.Play.Tab.Le.trans {T'' : Tab c} (h : T.Le T') (h' : T'.Le T'') : T.Le T'' := fun _ _ e => h' _ _ (h _ _ e)
/-- One call of an oracle: the value is in the table, or it comes from the places of the request. -/
theorem go_cached {x : Oracle c.p lock} {v} : Go u τ (cached w (.inr x) T) t (v, T') t' ↔
    (∃ y, T x = some y ∧ v = cook x y ∧ T' = T ∧ t' = t) ∨ (T x = none ∧ ∃ y, Go u τ (w.raw x) t y t' ∧ v = cook x y ∧ T' = update T x (some y)) := by
  simp only [cached]
  rcases e : T x with _ | y
  · rw [go_map]
    exact ⟨fun ⟨y, g, e⟩ => by cases e; exact .inr ⟨rfl, y, g, rfl, rfl⟩, fun h => h.elim (fun ⟨_, e, _⟩ => by cases e)
      fun ⟨_, y, g, e1, e2⟩ => ⟨y, g, by rw [e1, e2]⟩⟩
  · rw [go_pure]
    exact ⟨fun ⟨e, e'⟩ => by cases e; exact .inl ⟨y, rfl, rfl, rfl, e'.symm⟩, fun h => h.elim
      (fun ⟨_, e, e1, e2, e3⟩ => by cases e; exact ⟨by rw [e1, e2], e3.symm⟩) fun ⟨e, _⟩ => by cases e⟩
theorem cached_le {x : Oracle c.p lock} {v} (h : Go u τ (cached w (.inr x) T) t (v, T') t') : T.Le T' ∧ ∃ y, T' x = some y ∧ v = cook x y := by
  rcases go_cached.1 h with ⟨y, e, rfl, rfl, -⟩ | ⟨e, y, -, rfl, rfl⟩
  · exact ⟨.refl _, y, e, rfl⟩
  · refine ⟨fun z v hz => ?_, y, update_self .., rfl⟩
    by_cases m : z = x
    · subst m; rw [e] at hz; cases hz
    · rwa [update_of_ne m]
/-- A program of the model runs under the table that it leaves. -/
theorem cached_under {P : Host c α} {a} (h : Go u τ (serveT (cached w) P T) t (a, T') t') : T.Le T' ∧ Under T' P a := by
  induction P generalizing T t with
  | ret b => obtain ⟨rfl, rfl, -⟩ := serves_pure.1 h; exact ⟨.refl _, rfl⟩
  | draw l k ih => obtain ⟨v, h⟩ := serves_draw.1 h; exact ⟨(ih v h).1, v, (ih v h).2⟩
  | ask x k ih =>
    obtain ⟨v, T₁, t₁, h1, h2⟩ := serves_ask.1 h
    rcases x with y | x
    · exact y.elim
    · obtain ⟨le, y, e, rfl⟩ := cached_le h1
      exact ⟨le.trans (ih _ h2).1, y, (ih _ h2).1 _ _ e, (ih _ h2).2⟩
/-- The program asks only oracles that `ok` allows. -/
def AsksOnly (ok : Oracle c.p lock → Prop) : Host c α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, AsksOnly ok (k b)
  | .ask (.inl _) _ => True
  | .ask (.inr x) k => ok x ∧ ∀ v, AsksOnly ok (k v)
theorem AsksOnly.bind {ok} {P : Host c α} {f : α → Host c β} (h : AsksOnly ok P) (h' : ∀ a, AsksOnly ok (f a)) : AsksOnly ok (P >>= f) := by
  induction P with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with y | x; exacts [trivial, ⟨h.1, fun v => ih v (h.2 v)⟩]
theorem AsksOnly.map {ok} {P : Host c α} (f : α → β) (h : AsksOnly ok P) : AsksOnly ok (f <$> P) := h.bind (f := fun a => pure (f a)) fun _ => trivial
theorem AsksOnly.mono {ok ok'} {P : Host c α} (h : AsksOnly ok P) (i : ∀ x, ok x → ok' x) : AsksOnly ok' P := by
  induction P with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with y | x; exacts [trivial, ⟨i _ h.1, fun v => ih v (h.2 v)⟩]
theorem asksOnly_all (P : Host c α) : AsksOnly (fun _ => True) P := by
  induction P with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => rcases x with y | x; exacts [trivial, ⟨trivial, ih⟩]
/-- What each filling of an allowed oracle keeps, the program keeps. -/
theorem cached_keep {ok} (I : Tab c → Trace c → Prop)
    (keep : ∀ x T t y t', ok x → T x = none → I T t → Go u τ (w.raw x) t y t' → I (update T x (some y)) t')
    {P : Host c α} {a} (al : AsksOnly ok P) (i : I T t) (h : Go u τ (serveT (cached w) P T) t (a, T') t') : I T' t' := by
  induction P generalizing T t with
  | ret b => obtain ⟨-, rfl, rfl⟩ := serves_pure.1 h; exact i
  | draw l k ih => obtain ⟨v, h⟩ := serves_draw.1 h; exact ih v (al v) i h
  | ask x k ih =>
    obtain ⟨v, T₁, t₁, h1, h2⟩ := serves_ask.1 h
    rcases x with y | x
    · exact y.elim
    · rcases go_cached.1 h1 with ⟨y, -, -, rfl, rfl⟩ | ⟨e, y, g, -, rfl⟩
      exacts [ih v (al.2 v) i h2, ih v (al.2 v) (keep x T t y t₁ al.1 e i g) h2]
/-- Each value of the new table is old, or came from the places of the request on the way. -/
theorem cached_fill {K} (S : Steady u K) (W : Steady.Places u τ K w) {P : Host c α} {a} (h : Go u τ (serveT (cached w) P T) t (a, T') t') :
    ∀ x y, T' x = some y → T x = some y ∨ (T x = none ∧ ∃ t₁ t₂, K t t₁ ∧ Go u τ (w.raw x) t₁ y t₂ ∧ K t₂ t') :=
  (cached_keep (fun T₁ t₁ => K t t₁ ∧ T.Le T₁ ∧ ∀ x y, T₁ x = some y → T x = some y ∨ (T x = none ∧ ∃ a b, K t a ∧ Go u τ (w.raw x) a y b ∧ K b t₁))
    (fun x T₁ t₁ y t₂ _ e ⟨k, le, old⟩ g => by
      have k' := S.raw W x _ _ _ g
      refine ⟨S.trans k k', fun z v hz => ?_, fun z v hz => ?_⟩
      · have := le z v hz
        by_cases m : z = x
        · subst m; rw [e] at this; cases this
        · rwa [update_of_ne m]
      · by_cases m : z = x
        · subst m; rw [update_self] at hz; cases hz
          refine .inr ⟨?_, t₁, t₂, k, g, S.refl _⟩
          rcases o : T z with _ | v'
          · rfl
          · rw [le z v' o] at e; cases e
        · rw [update_of_ne m] at hz
          exact (old z v hz).imp_right fun ⟨n, a, b, h1, h2, h3⟩ => ⟨n, a, b, h1, h2, S.trans h3 k'⟩)
    (asksOnly_all P) ⟨S.refl t, .refl T, fun _ _ e => .inl e⟩ h).2.2

/-! ## Tables that agree where the record reads -/
def Cells.Le (C C' : Cells c) : Prop := ∀ ρ t u a b v, C ρ t u a b = some v → C' ρ t u a b = some v
theorem Cells.Le.refl (C : Cells c) : C.Le C := fun _ _ _ _ _ _ h => h
theorem Cells.Le.trans {C'' : Cells c} (h : C.Le C') (h' : C'.Le C'') : C.Le C'' := fun _ _ _ _ _ _ e => h' _ _ _ _ _ _ (h _ _ _ _ _ _ e)
/-- The tables agree on key generation, and on the streams of each process that has joined with honest helpers. -/
structure Same (ω ω' : Table c.p lock) (s : Rec c) : Prop where
  keys : ∀ r, KeyAgree r ω ω'
  batch : ∀ (n : ℕ) x j ns, s.batches[n]? = some x → x.party = .inl j → x.nonces = some ns → ∀ k b, b ∉ c.Ch →
    ω.streams x.run (.inl (x.task, ns)) k (.inl j) (.inl b) = ω'.streams x.run (.inl (x.task, ns)) k (.inl j) (.inl b) ∧
    ω.streams x.run (.inl (x.task, ns)) k (.inl b) (.inl j) = ω'.streams x.run (.inl (x.task, ns)) k (.inl b) (.inl j)
/-- Each process that has joined has its streams with honest helpers. -/
def Filled (C : Cells c) (s : Rec c) : Prop := ∀ (n : ℕ) x j ns, s.batches[n]? = some x → x.party = .inl j → x.nonces = some ns →
  ∀ k u b, b ∉ c.Ch → (C ⟨x.run, x.task, ns⟩ k u j b).isSome ∧ (C ⟨x.run, x.task, ns⟩ k u b j).isSome
theorem keyAgree_tableOf (r) : KeyAgree r (tableOf ω C) (tableOf ω C') := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem keyAgree_base (r) : KeyAgree r ω (tableOf ω C) := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Filled.same (h : Filled C s) (le : C.Le C') : Same (tableOf ω C) (tableOf ω C') s := by
  refine ⟨keyAgree_tableOf, fun n x j ns h1 h2 h3 k b hb => ?_⟩
  have one (a a' : Fin c.M) (f : ∀ k u, (C ⟨x.run, x.task, ns⟩ k u a a').isSome) : (tableOf ω C).streams x.run (.inl (x.task, ns)) k (.inl a) (.inl a') =
      (tableOf ω C').streams x.run (.inl (x.task, ns)) k (.inl a) (.inl a') := by
    funext y
    unfold Table.streams
    split_ifs with lt
    swap; · rfl
    simp only [tableOf]
    split_ifs with m
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (f ⟨k, m.1⟩ ⟨_, m.2⟩)
      rw [le _ _ _ _ _ _ e, e]
    · rfl
  exact ⟨one _ _ fun k u => (h n x j ns h1 h2 h3 k u b hb).1, one _ _ fun k u => (h n x j ns h1 h2 h3 k u b hb).2⟩
theorem Filled.mono (h : Filled C s) (le : C.Le C') : Filled C' s := fun n x j ns h1 h2 h3 k u b hb => by
  obtain ⟨⟨v, e⟩, v', e'⟩ := And.imp Option.isSome_iff_exists.1 Option.isSome_iff_exists.1 (h n x j ns h1 h2 h3 k u b hb)
  rw [le _ _ _ _ _ _ e, le _ _ _ _ _ _ e']; exact ⟨rfl, rfl⟩
theorem Same.before (h : Same ω ω' s') (e : Extends s s') : Same ω ω' s := ⟨h.keys, fun n x j ns h1 h2 h3 => by
  obtain ⟨x', h1', G⟩ := e.batches n x h1
  have := h.batch n x' j ns h1' (G.same.1.trans h2) (G.nonces ns h3)
  rwa [G.same.2.1, G.same.2.2.1] at this⟩
section Process
variable (h : Same ω ω' s) {n : ℕ} {x : Proc c.p c.k} {j ns} (h1 : s.batches[n]? = some x) (h2 : x.party = .inl j) (h3 : x.nonces = some ns)
include h h1 h2 h3
theorem Same.near (dn) (k : ℕ) : let y : Proc c.p c.k := { x with dealNamed := dn }
    Out (g := c.g) j (y.streams ω (.inl (x.task, ns)) k) (y.streams ω' (.inl (x.task, ns)) k) ∧
      Into (g := c.g) j (y.streams ω (.inl (x.task, ns)) k) (y.streams ω' (.inl (x.task, ns)) k) := by
  refine ⟨fun b u i _ => ?_, fun b u i _ => ?_⟩ <;> simp only [Proc.streams, Proc.stream, h2] <;> split_ifs with e1 e2 <;> first
    | rfl
    | exact congrFun (h.batch n x j ns h1 h2 h3 k b fun m => e2 ⟨trivial, m⟩).1 _
    | exact congrFun (h.batch n x j ns h1 h2 h3 k b fun m => e1 ⟨trivial, m⟩).2 _
theorem Same.held (V k) : x.held ω (.inl (x.task, ns)) V k = x.held ω' (.inl (x.task, ns)) V k := by
  obtain ⟨o, i⟩ := h.near h1 h2 h3 x.dealNamed k
  unfold Proc.held
  rw [h2]
  dsimp only
  split_ifs
  · exact Prod.ext (o.tape i _) (o.covers i _ _)
  · rfl
theorem Same.signAt : x.signAt GyreHelped.expand ω = x.signAt GyreHelped.expand ω' := by
  funext V
  unfold Proc.signAt Proc.signPlan
  simp only [h2, h3, h.held h1 h2 h3]
end Process
theorem Same.procStep {Q R} (h : Same ω ω' s) (mv n) : procStep (Q := Q) (R := R) GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv n s =
    procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω' mv n s := by
  rcases n with n | n
  · unfold Engine.procStep
    rcases h1 : s.batches[n]? with _ | x <;> simp only [h1]
    split
    · rename_i j ns h2 h3
      have e (k nm cnt) : Deal.sent c.p.toGeometry cnt (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) k) j =
          Deal.sent c.p.toGeometry cnt (Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) k) j :=
        (h.near h1 h2 h3 _ k).1.sent cnt
      simp only [e, h.held h1 h2 h3, h.signAt h1 h2 h3]
    · rfl
  · rcases h1 : s.keys[n]? with _ | x
    · unfold Engine.procStep; simp only [h1]
    · exact (h.keys x.run).procStep_eq' _ _ mv h1 rfl fun _ _ => rfl
theorem Same.answer {Q R} (h : Same ω ω' s) (mv) : answer (Q := Q) (R := R) H GyreHelped.expand slots ω mv s = answer H GyreHelped.expand slots ω' mv s := by
  have hk (j r) := (h.keys r).helperKey_eq GyreHelped.expand slots s j
  have hh (s i r) := (h.keys r).holderKey_eq GyreHelped.expand slots s i
  have ke (r) := (h.keys r).key_eq
  cases mv with
  | handoff n rq named =>
    simp only [Engine.answer, answerWith, hk]
    rcases h1 : s.batches[n]? with _ | x <;> simp only []
    split
    · rename_i a ns h2 h3; rw [h.signAt h1 h2 h3]
    · rfl
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n => exact h.procStep _ n
  | _ => simp only [Engine.answer, answerWith, hk, hh, ke]
theorem answerAt_eq {mv : Move c.p lock} (h : third mv = false) : answerAt g ω mv s = answer H GyreHelped.expand slots ω mv s := by
  cases mv <;> first | rfl | cases h
theorem Same.answerAt (h : Same ω ω' s) (mv) : answerAt g ω mv s = answerAt g ω' mv s := by
  cases mv with
  | round3 a j psi psi' => simp only [Play.answerAt, (h.keys _).holderKey_eq GyreHelped.expand slots s j, (h.keys _).key_eq]
  | _ => rw [answerAt_eq rfl, answerAt_eq rfl, h.answer]
theorem Same.reach (h : Same ω ω' s) (r : Reach ω s) : Reach ω' s := by
  induction r with
  | refl => exact .refl
  | @tail a b _ n ih =>
    have h' := h.before (Next.extends _ _ _ _ n)
    obtain ⟨mv, v, p⟩ := n
    exact (ih h').tail ⟨mv, v, h'.answer mv ▸ p⟩

/-! ## A move on the model's side -/
variable {B B' : Back c}
/-- The record is reached under the table, and each process that has joined has its streams. -/
structure Solid (ω : Table c.p lock) (B : Back c) : Prop where
  reach : Reach (tableOf ω B.C) B.s
  filled : Filled B.C B.s
theorem solid_empty : Solid ω .empty := ⟨.refl, fun _ _ _ _ h => by simp [Back.empty, State.empty] at h⟩
theorem Solid.later (h : Solid ω B) (le : B.C.Le C') : Reach (tableOf ω C') B.s := (h.filled.same le).reach h.reach
/-- The places of the streams between helper `j` and the honest helpers. -/
def cellsOf (j : Fin c.M) : List (Fin 2 × Fin 3 × Fin c.M × Fin c.M) :=
  (univ : Finset (Fin 2 × Fin 3 × Fin c.M × Fin c.M)).toList.filter fun x => (x.2.2.1 = j ∨ x.2.2.2 = j) ∧ x.2.2.1 ∉ c.Ch ∧ x.2.2.2 ∉ c.Ch
def cellInp (rid : Bytes) (x : Fin 2 × Fin 3 × Fin c.M × Fin c.M) : Inp :=
  (label "deal", [zeroKey, rid, [.ofNat 256 (x.1 + 1), .ofNat 256 x.2.1], le 4 x.2.2.1, le 4 x.2.2.2])
def Cells.put (C : Cells c) (ρ : Rid c.p) (x : Fin 2 × Fin 3 × Fin c.M × Fin c.M) (v : Stream) : Cells c :=
  fun ρ' t u a b => if (ρ', t, u, a, b) = (ρ, x) then some v else C ρ' t u a b
/-- What each new stream keeps, the taking of all streams keeps, and each place is then filled. -/
theorem takeCells_keep {run ρ j rid} (I : Cells c → Trace c → Prop)
    (keep : ∀ x ∈ cellsOf j, ∀ C t v t', C ρ x.1 x.2.1 x.2.2.1 x.2.2.2 = none → I C t → Go u τ (hidden run (cellInp rid x)) t v t' → I (C.put ρ x v) t')
    (i : I C t) (h : Go u τ (takeCells run ρ j rid C) t C' t') :
    I C' t' ∧ C.Le C' ∧ ∀ x ∈ cellsOf j, (C' ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome := by
  unfold takeCells at h
  change Go u τ (List.foldlM _ C (cellsOf j)) t C' t' at h
  generalize cellsOf j = l at h keep
  induction l generalizing C t with
  | nil => obtain ⟨rfl, rfl⟩ := go_pure.1 h; exact ⟨i, .refl _, nofun⟩
  | cons x l ih =>
    obtain ⟨C₁, t₁, h1, h2⟩ := go_bind.1 h
    have step : I C₁ t₁ ∧ C.Le C₁ ∧ (C₁ ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome := by
      rcases go_ite.1 h1 with ⟨f, e⟩ | ⟨f, e⟩
      · obtain ⟨rfl, rfl⟩ := go_pure.1 e; exact ⟨i, .refl _, f⟩
      · obtain ⟨v, e₁, rfl⟩ := go_map.1 e
        have no := Option.not_isSome_iff_eq_none.1 f
        refine ⟨keep x List.mem_cons_self C t v t₁ no i e₁, fun ρ' a b d e' y hy => ?_, by simp⟩
        dsimp only
        split_ifs with m
        · cases m; rw [no] at hy; cases hy
        · exact hy
    obtain ⟨a, b, d⟩ := ih step.1 h2 fun y hy => keep y (List.mem_cons_of_mem _ hy)
    refine ⟨a, step.2.1.trans b, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 step.2.2; rw [b _ _ _ _ _ _ e]; rfl
    · exact d y hy
theorem mem_cellsOf {j : Fin c.M} {x} : x ∈ cellsOf j ↔ (x.2.2.1 = j ∨ x.2.2.2 = j) ∧ x.2.2.1 ∉ c.Ch ∧ x.2.2.2 ∉ c.Ch := by simp [cellsOf]
def isJoin : Move c.p lock → Bool | .join .. => true | _ => false
/-- A move other than a join or round 3. -/
theorem go_back {mv : Move c.p lock} (h1 : isJoin mv = false) (h3 : third mv = false) {v} : Go u τ (back ω w mv B) t (v, B') t' ↔
    B'.C = B.C ∧ Go u τ (serveT (cached w) (answer H GyreHelped.expand slots (tableOf ω B.C) mv B.s) B.T) t ((v, B'.s), B'.T) t' := by
  have : back ω w mv B = (do
      let y ← serveT (cached w) (answer H GyreHelped.expand slots (tableOf ω B.C) mv B.s) B.T
      pure (y.1.1, ⟨y.1.2, y.2, B.C⟩)) := by cases mv <;> first | rfl | (cases h1; done) | (cases h3; done)
  rw [this, go_bind]
  exact ⟨fun ⟨_, _, g, e⟩ => by obtain ⟨e, rfl⟩ := go_pure.1 e; cases e; exact ⟨rfl, g⟩,
    fun ⟨e, g⟩ => ⟨_, _, g, go_pure.2 ⟨by rw [← e], rfl⟩⟩⟩
theorem go_join {n ns v} (h : Go u τ (back ω w (.join n ns) B) t (v, B') t') :
    B'.T = B.T ∧ Under B.T (answer H GyreHelped.expand slots (tableOf ω B.C) (.join n ns) B.s) (v, B'.s) ∧
      ((∃ x j ns', B'.s.batches[n]? = some x ∧ x.party = .inl j ∧ x.nonces = some ns' ∧ ∃ rid t₁, Go u τ w.rid t rid t₁ ∧
        Go u τ (takeCells w.run ⟨x.run, x.task, ns'⟩ j rid B.C) t₁ B'.C t') ∨
      (B'.C = B.C ∧ t' = t ∧ ∀ x j ns', B'.s.batches[n]? = some x → x.party = .inl j → x.nonces ≠ some ns')) := by
  obtain ⟨⟨⟨a, s₁⟩, T₁⟩, t₁, g, e⟩ := go_bind.1 h
  obtain ⟨e1, rfl, rfl⟩ := serves_pure.1 g
  dsimp only at e
  split at e
  · rename_i j r tk ns' _ _ _ _ _ _ _ hx
    obtain ⟨rid, t₂, g1, e⟩ := go_bind.1 e
    obtain ⟨C₁, t₃, g2, e⟩ := go_bind.1 e
    obtain ⟨e, rfl⟩ := go_pure.1 e
    cases e
    exact ⟨rfl, e1, .inl ⟨_, j, ns', hx, rfl, rfl, rid, t₂, g1, g2⟩⟩
  · rename_i no
    obtain ⟨e, rfl⟩ := go_pure.1 e
    cases e
    refine ⟨rfl, e1, .inr ⟨rfl, rfl, fun x j ns' hx h1 h2 => ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := x
    cases h1; cases h2
    exact no _ _ _ _ _ _ _ _ _ _ _ hx
theorem go_third {a j psi psi' v} (h : Go u τ (back ω w (.round3 a j psi psi') B) t (v, B') t') : B'.C = B.C ∧ ∃ g t₁,
    Go u τ (serveT (cached w) (answerAt g (tableOf ω B.C) (.round3 a j psi psi') B.s) B.T) t₁ ((v, B'.s), B'.T) t' ∧
    ((Goes (tableOf ω B.C) B.s a j psi psi' ∧ ∃ d t₂ y t₃, Go u τ w.link t d t₂ ∧ Go u τ (hidden w.run (label "draw", [zeroKey, d, le 4 j])) t₂ y t₃ ∧
      g = elem (fun b => flat y b) ∧ t₁ = { t₃ with bad := t₃.bad ∨ (w.run.isSome ∧ ¬ t₃.twice ∧ Spot.front (lockInp d j g) ∈ t₃.read) }) ∨
    (¬ Goes (tableOf ω B.C) B.s a j psi psi' ∧ g = 0 ∧ t₁ = t)) := by
  have fin {g t₁} (e : Go u τ (do
      let y ← serveT (cached w) (answerAt g (tableOf ω B.C) (.round3 a j psi psi') B.s) B.T
      pure (y.1.1, (⟨y.1.2, y.2, B.C⟩ : Back c))) t₁ (v, B') t') : B'.C = B.C ∧
      Go u τ (serveT (cached w) (answerAt g (tableOf ω B.C) (.round3 a j psi psi') B.s) B.T) t₁ ((v, B'.s), B'.T) t' := by
    obtain ⟨_, _, g, e⟩ := go_bind.1 e
    obtain ⟨e, rfl⟩ := go_pure.1 e; cases e; exact ⟨rfl, g⟩
  unfold back at h
  dsimp only at h
  rcases go_ite.1 h with ⟨f, h⟩ | ⟨f, h⟩
  · obtain ⟨d, t₂, g1, h⟩ := go_bind.1 h
    obtain ⟨y, t₃, g2, h⟩ := go_bind.1 h
    obtain ⟨_, t₄, g3, h⟩ := go_bind.1 h
    obtain ⟨_, _, g4, h⟩ := go_bind.1 h
    obtain ⟨rfl, rfl⟩ := go_pure.1 g4
    exact ⟨(fin h).1, _, _, (fin h).2, .inl ⟨f, d, t₂, y, t₃, g1, g2, rfl, go_flag.1 g3⟩⟩
  · obtain ⟨_, _, g4, h⟩ := go_bind.1 h
    obtain ⟨rfl, rfl⟩ := go_pure.1 g4
    exact ⟨(fin h).1, _, _, (fin h).2, .inr ⟨f, rfl, rfl⟩⟩
/-- Each move grows the tables, and is a move of the model under the table before it. -/
theorem back_under {mv : Move c.p lock} {v} (h : Go u τ (back ω w mv B) t (v, B') t') :
    B.T.Le B'.T ∧ B.C.Le B'.C ∧ ∃ g, Under B'.T (answerAt g (tableOf ω B.C) mv B.s) (v, B'.s) := by
  by_cases h1 : isJoin mv
  · cases mv <;> try cases h1
    obtain ⟨e, un, r⟩ := go_join h
    refine ⟨e ▸ .refl _, ?_, 0, e ▸ un⟩
    rcases r with ⟨_, _, _, -, -, -, _, _, -, g⟩ | ⟨e, -⟩
    exacts [(takeCells_keep (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial) trivial g).2.1, e ▸ .refl _]
  by_cases h3 : third mv
  · cases mv <;> try cases h3
    obtain ⟨e, g, _, r, -⟩ := go_third h
    exact ⟨(cached_under r).1, e ▸ .refl _, g, (cached_under r).2⟩
  obtain ⟨e, r⟩ := (go_back (by simpa using h1) (by simpa using h3)).1 h
  exact ⟨(cached_under r).1, e ▸ .refl _, 0, answerAt_eq (g := 0) (by simpa using h3) ▸ (cached_under r).2⟩
/-- A process that has joined after a move had joined before, or the move is its join. -/
theorem joined_before {mv : Move c.p lock} {v} (h : Under T (answerAt g ω mv s) (v, s')) {n : ℕ} {x ns} (h1 : s'.batches[n]? = some x)
    (h3 : x.nonces = some ns) : (∃ y, s.batches[n]? = some y ∧ y.party = x.party ∧ y.run = x.run ∧ y.task = x.task ∧ y.nonces = x.nonces) ∨
      ∃ ns', mv = .join n ns' := by
  let P (s' : Rec c) : Prop := ∀ x, s'.batches[n]? = some x → x.nonces = some ns →
    ∃ y, s.batches[n]? = some y ∧ y.party = x.party ∧ y.run = x.run ∧ y.task = x.task ∧ y.nonces = x.nonces
  have same {s' : Rec c} (e : s'.batches = s.batches) : P s' := fun x h _ => ⟨x, e ▸ h, rfl, rfl, rfl, rfl⟩
  have proc {mv m v} (u : Under T (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv m s) (v, s')) : P s' := by
    rcases m with m | m
    swap; · exact same (u.leaves (keyStep_untouched mv m)).batches
    refine u.leaves (P := fun y => P y.2) ?_
    unfold procStep
    dsimp only
    split
    swap; · exact same rfl
    rename_i y hy
    split
    swap; · exact same rfl
    refine leaves_map _ (leaves_mono (stepPlan_ok _ ⟨fun _ => rfl, by simp⟩ _ _ _ _ _ _ _) fun z hz x hx _ => ?_)
    by_cases e : m = n
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy).1] at hx
      cases hx
      exact ⟨y, hy, hz.2.1.symm, hz.1.same.2.1.symm, hz.1.same.2.2.1.symm, hz.2.2.1.symm⟩
    · rw [List.getElem?_set_ne e] at hx; exact ⟨x, hx, rfl, rfl, rfl, rfl⟩
  have un := h.answer
  by_cases jn : ∃ ns', mv = .join n ns'
  · exact .inr jn
  refine .inl ((?_ : P s') x h1 h3)
  cases mv with
  | deal m _ | take m _ _ | send m | shown m _ | echo m | pass m | lists m _ | sealed m _ | toss m => exact proc un
  | start j r tk =>
    simp only [answer, answerWith, under_pure] at un
    split at un
    · split_ifs at un <;> cases un
      · intro x hx hn
        rcases lt_or_ge n s.batches.length with lt | ge
        · rw [List.getElem?_append_left lt] at hx; exact ⟨x, hx, rfl, rfl, rfl, rfl⟩
        · rw [List.getElem?_append_right ge] at hx
          obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hx)
          cases hn
      · exact same rfl
    · cases un; exact same rfl
  | join m ns' =>
    simp only [answer, answerWith, under_pure] at un
    obtain ⟨-, rfl⟩ := Prod.mk.inj un
    split
    · split_ifs
      · intro x hx _
        rw [List.getElem?_set_ne fun e => jn ⟨ns', by rw [e]⟩] at hx; exact ⟨x, hx, rfl, rfl, rfl, rfl⟩
      · exact same rfl
    · exact same rfl
  | _ =>
    refine same (un.leaves (P := fun y => y.2.batches = s.batches) ?_)
    simp only [answer, answerWith]
    repeat' first
      | exact rfl
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split
      | (show (ite _ _ _ : _ × Rec c).2.batches = _; split_ifs)
theorem Solid.back (S : Solid ω B) {mv : Move c.p lock} {v} (h : Go u τ (back ω w mv B) t (v, B') t') : Solid ω B' ∧ Extends B.s B'.s := by
  obtain ⟨-, le, g, un⟩ := back_under h
  have nx := ((S.filled.same le).answerAt mv ▸ un : Under _ (answerAt g (tableOf ω B'.C) mv B.s) _).next
  have r := (S.later le).tail nx
  refine ⟨⟨r, fun n x j ns h1 h2 h3 => ?_⟩, Next.extends _ _ _ _ nx⟩
  rcases joined_before un h1 h3 with ⟨y, e1, e2, e3, e4, e5⟩ | ⟨ns', rfl⟩
  · have := S.filled.mono le n y j ns e1 (e2.trans h2) (e5.trans h3)
    rwa [e3, e4] at this
  · obtain ⟨j', e, good, -⟩ := (Reached.basic r).batches n x h1
    obtain rfl : j = j' := Sum.inl.inj (h2.symm.trans e)
    rcases (go_join h).2.2 with ⟨x', j', ns', e1, e2, e3, _, _, -, g⟩ | ⟨-, -, no⟩
    · obtain rfl : x = x' := Option.some.inj (h1.symm.trans e1)
      obtain rfl : j = j' := Sum.inl.inj (h2.symm.trans e2)
      obtain rfl : ns = ns' := Option.some.inj (h3.symm.trans e3)
      have all := (takeCells_keep (fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial) trivial g).2.2
      exact fun k u b hb => ⟨all (k, u, j, b) (mem_cellsOf.2 ⟨.inl rfl, good, hb⟩), all (k, u, b, j) (mem_cellsOf.2 ⟨.inr rfl, hb, good⟩)⟩
    · exact (no x j ns h1 h2 h3).elim
/-- Moves of the reduction are served by the model's side. -/
theorem serve_moves (p : Moves c α) (B : Back c) : serveT (serve ω w) (moves p) B = serveT (Hashed.back ω w) p B := by
  rw [moves, serveT_via]
  congr 1; funext mv B
  exact bind_pure (m := StateT (Trace c) (Reads c)) _
theorem serves_play {mv : Move c.p lock} {v} : Go u τ (serveT (serve ω w) (play mv) B) t (v, B') t' ↔ Go u τ (back ω w mv B) t (v, B') t' := serves_call
theorem serves_own {x v} : Go u τ (serveT (serve ω w) (call (R := Two Move.Reply (Own c)) (.inr x)) B) t (v, B') t' ↔ B' = B ∧ Go u τ (own x) t v t' :=
  serves_call.trans (go_map.trans ⟨fun ⟨_, g, e⟩ => by cases e; exact ⟨rfl, g⟩, fun ⟨e, g⟩ => ⟨_, g, by rw [e]⟩⟩)
/-- Moves with no round 3 are moves of the model under each later table. -/
theorem did_moves {p : Moves c α} (no : p.Calls third 0) (S : Solid ω B) {a} (h : Go u τ (serveT (Hashed.back ω w) p B) t (a, B') t') :
    Solid ω B' ∧ B.T.Le B'.T ∧ B.C.Le B'.C ∧ ∀ g T C, B'.T.Le T → B'.C.Le C → Did g (tableOf ω C) T p B.s a B'.s := by
  induction p generalizing B t with
  | ret b => obtain ⟨rfl, rfl, -⟩ := serves_pure.1 h; exact ⟨S, .refl _, .refl _, fun _ _ _ _ _ => did_pure.2 ⟨rfl, rfl⟩⟩
  | draw l k ih => obtain ⟨v, h⟩ := serves_draw.1 h; obtain ⟨a, b, d, e⟩ := ih v (no v) S h; exact ⟨a, b, d, fun g T C x y => ⟨v, e g T C x y⟩⟩
  | ask mv k ih =>
    obtain ⟨v, B₁, t₁, h1, h2⟩ := serves_ask.1 h
    have h3 : third mv = false := by have := no.1; cases e : third mv <;> simp_all
    obtain ⟨l1, l2, g₀, un⟩ := back_under h1
    obtain ⟨a1, a2, a3, a4⟩ := ih v (by simpa using no.2 v) (S.back h1).1 h2
    refine ⟨a1, l1.trans a2, l2.trans a3, fun g T C x y => under_bind.2 ⟨(v, B₁.s), ?_, a4 g T C x y⟩⟩
    rw [← (S.filled.same (l2.trans (a3.trans y))).answerAt, answerAt_eq h3, ← answerAt_eq (g := g₀) h3]
    exact un.mono (a2.trans x)
end Refine.GyreHelpedBatch.Play.Hashed
