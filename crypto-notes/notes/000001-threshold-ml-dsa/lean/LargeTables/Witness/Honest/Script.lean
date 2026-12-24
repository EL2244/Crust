import LargeTables.Witness.Honest.SignMove

/-! # Calls that a script answers, and moves on messages beside corrupt holders -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine
open LargeTables.Wire hiding quiet
open LargeTables.Wire.Calm LargeTables.Wire.Clerk
open MoulinTables (Name Item Shares lookUp)
open Common.LowBits (fixed_map fixed_bind fixed_sample)
open LargeTables.Signer.Honest (enter enter_apply)

section Script
variable {Q α σ σ' : Type} {R : Q → Type}
/-- The calls that meet T take their answers from the script. All others are handed on. -/
def scripted (T : Q → Prop) (x : Q) (s : List ((x : Q) × R x)) : Prog Q R (R x × List ((x : Q) × R x)) := match s with
  | ⟨x', y⟩ :: rest => if h : T x ∧ x' = x then pure (h.2 ▸ y, rest) else (·, s) <$> call x
  | [] => (·, s) <$> call x
theorem scripted_off {T : Q → Prop} {x : Q} (h : ¬ T x) (s) : scripted (R := R) T x s = (·, s) <$> call x := by
  rcases s with _ | ⟨⟨x', y⟩, s⟩
  exacts [rfl, dif_neg fun c => h c.1]
theorem lift_path {T E : Q → Prop} {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {Rel : ℕ → σ → σ' → Prop} {Bad : σ → Prop}
    (step : ∀ x s s' n, E x → (o x).toNat ≤ n → Rel n s s' → ∀ y ∈ (h x s).support, Bad y.2 ∨ T x ∧ Rel (n - (o x).toNat) y.2 s' ∨
      ¬ T x ∧ ∃ t, (y.1, t) ∈ (h' x s').support ∧ Rel (n - (o x).toNat) y.2 t)
    (stay : ∀ x s, Bad s → ∀ y ∈ (h x s).support, Bad y.2) {m : Prog Q R α} (only : Only E m) {n : ℕ} (count : Law.Calls o m n) {s s'} (rel : Rel n s s') :
    ∀ z ∈ (lawWith h m s).support, Bad z.2 ∨ ∃ l t n', (∀ rest, ((z.1, rest), t) ∈ (lawWith h' (m.serve (scripted T) (l ++ rest)) s').support) ∧ Rel n' z.2 t := by
  induction m generalizing s s' n with
  | ret a => intro z hz; obtain rfl := mem_lawWith_pure.1 hz; exact .inr ⟨[], s', n, fun _ => mem_lawWith_pure.2 rfl, rel⟩
  | draw p k ih =>
    intro z hz
    obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    exact (ih b (only b hb) (count b hb) rel z hz).imp id fun ⟨l, t, n', a, r⟩ => ⟨l, t, n', fun rest => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, a rest⟩, r⟩
  | ask x k ih =>
    intro z hz
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    rcases step x s s' n only.1 count.1 rel y hy with bad | ⟨mine, r⟩ | ⟨other, t, ht, r⟩
    · exact .inl (lawWith_inv stay _ bad z hz)
    · refine (ih y.1 (only.2 _) (count.2 _) r z hz).imp id fun ⟨l, t, n', a, r⟩ => ⟨⟨x, y.1⟩ :: l, t, n', fun rest => ?_, r⟩
      exact mem_lawWith_seq.2 ⟨((y.1, l ++ rest), s'), by rw [List.cons_append, scripted, dif_pos ⟨mine, rfl⟩]; exact mem_lawWith_pure.2 rfl, a rest⟩
    · refine (ih y.1 (only.2 _) (count.2 _) r z hz).imp id fun ⟨l, t', n', a, r⟩ => ⟨l, t', n', fun rest => ?_, r⟩
      exact mem_lawWith_seq.2 ⟨((y.1, l ++ rest), t), by rw [scripted_off other]; exact mem_lawWith_map.2 ⟨_, by rw [lawWith_call]; exact ht, rfl⟩, a rest⟩
end Script

variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C : Finset p.Party} {N : ℕ} {ν : Shares → PMF Pair} {pk : Public}
/-! ## Tables of H₊ -/
/-- Each entry of T is one of T'. -/
def Under (T T' : Shifts p) : Prop := ∀ x y, T x = some y → T' x = some y
theorem look_lifts {T T' : Shifts p} (u : Under T' T) {x r} (h : r ∈ (lookUp T x).support) : ∃ S, (r.1, S) ∈ (lookUp T' x).support ∧ Under S r.2 := by
  obtain ⟨a, b⟩ := mem_lookUp.1 h
  refine ⟨enter T' x r.1, mem_lookUp.2 ⟨fun y e => a y (u _ _ e), rfl⟩, fun z y e => ?_⟩
  rw [b, enter_apply]; rw [enter_apply] at e
  split_ifs at e ⊢
  exacts [e, u _ _ e]
theorem calm_lifts {α : Type} (m : Code p α) {T T' : Shifts p} (u : Under T' T) : ∀ r ∈ (lawWith (calm H) m T).support,
    Under T r.2 ∧ ∃ S, (r.1, S) ∈ (lawWith (calm H) m T').support ∧ Under S r.2 := by
  induction m generalizing T T' with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ _ => id, T', mem_lawWith_pure.2 rfl, u⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b u r hr).imp id fun ⟨S, a, c⟩ => ⟨S, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, a⟩, c⟩
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨grow, S, a, c⟩ : Under T y.2 ∧ ∃ S, (y.1, S) ∈ (calm H z T').support ∧ Under S y.2 := by
      by_cases e : ∃ κ l i, z = .inr (.plus κ l i)
      · obtain ⟨κ, l, i, rfl⟩ := e
        exact ⟨grows_lookUp hy, look_lifts u hy⟩
      · have pure' (U) : ∃ v, calm H z U = PMF.pure (v, U) ∧ ∀ U', calm H z U' = PMF.pure (v, U') := by
          rcases z with z | z
          · exact ⟨_, rfl, fun _ => rfl⟩
          · cases z <;> first | exact ⟨_, rfl, fun _ => rfl⟩ | exact absurd ⟨_, _, _, rfl⟩ e
        obtain ⟨v, e₁, e₂⟩ := pure' T
        rw [e₁] at hy
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨fun _ _ => id, T', by rw [e₂]; exact (PMF.mem_support_pure_iff ..).2 rfl, u⟩
    obtain ⟨more, S', a', c'⟩ := ih y.1 c r hr
    exact ⟨fun x v e => more x v (grow x v e), S', (PMF.mem_support_bind_iff ..).2 ⟨(y.1, S), a, a'⟩, c'⟩

/-! ## Desks -/
/-- The honest holders have the same marks, values w*, lists and views in both books. -/
def Own (C : Finset p.Party) (B B' : Book p) : Prop := ∀ j ∉ C, B'.mark j = B.mark j ∧ B'.took j = B.took j ∧ B'.lists j = B.lists j ∧ B'.called j = B.called j
/-- The desk W of the game with no corrupt holder, and the desk V of the game with C. At most n calls are left. -/
structure Desks (C : Finset p.Party) (N : ℕ) (pk : Public) (n : ℕ) (W V : Desk R) : Prop where
  key : W.book.key = some pk ∧ V.book.key = some pk
  own : Own C W.book V.book
  mine : ∀ j ∉ C, V.mine j = W.mine j ∧ ∀ a, (j, a) ∈ V.committed ↔ (j, a) ∈ W.committed
  kept : (∀ j a, (j, a) ∈ W.committed → a ∈ W.book.committed) ∧ ∀ j a, (j, a) ∈ V.committed → a ∈ V.book.committed
  tries : W.book.tries + n ≤ N ∧ V.book.tries + n ≤ N
  shifts : Under V.shifts W.shifts
  signed : ∀ m ∈ W.book.signed, m ∈ V.book.signed
  done : ∀ l : Listing p, (l.signers \ C).Nonempty → V.book.Agreed C { list := l } → l.msg ∈ V.book.signed
/-- A step of holder j that keeps the key, the commits and the signed messages, and adds no first view of a list. -/
structure Quietly (j : p.Party) (B B' : Book p) : Prop where
  rest : B'.key = B.key ∧ B'.committed = B.committed ∧ B'.tries = B.tries ∧ B'.signed = B.signed
  others : ∀ i ≠ j, B'.mark i = B.mark i ∧ B'.took i = B.took i ∧ B'.lists i = B.lists i ∧ B'.called i = B.called i
  views : ∀ l : Listing p, { list := l } ∈ B'.called j → { list := l } ∈ B.called j
variable {n : ℕ} {W V : Desk R} {j : p.Party}
theorem Desks.less (h : Desks C N pk n W V) : Desks C N pk (n - 1) W V := { h with tries := by have := h.tries; omega }
theorem Desks.theirs (h : Desks C N pk n W V) (hj : j ∈ C) {B T} (q : Quietly j W.book B) (u : Under W.shifts T) : Desks C N pk (n - 1) { W with book := B, shifts := T } V :=
  { h.less with
    key := ⟨q.rest.1.trans h.key.1, h.key.2⟩
    own := fun i hi => by have := q.others i (by rintro rfl; exact hi hj); have := h.own i hi; simp_all only [and_self]
    kept := ⟨fun i a x => q.rest.2.1 ▸ h.kept.1 i a x, h.kept.2⟩
    tries := q.rest.2.2.1 ▸ h.less.tries
    shifts := fun x y e => u x y (h.shifts x y e)
    signed := q.rest.2.2.2 ▸ h.signed }
theorem Desks.ours (h : Desks C N pk n W V) {B B' T T'} (q : Quietly j W.book B) (q' : Quietly j V.book B') (u : Under T' T)
    (e : B'.mark j = B.mark j ∧ B'.took j = B.took j ∧ B'.lists j = B.lists j ∧ B'.called j = B.called j) :
    Desks C N pk (n - 1) { W with book := B, shifts := T } { V with book := B', shifts := T' } :=
  { h.less with
    key := ⟨q.rest.1.trans h.key.1, q'.rest.1.trans h.key.2⟩
    own := fun i hi => by
      by_cases c : i = j
      · exact c ▸ e
      · have := q.others i c; have := q'.others i c; have := h.own i hi; simp_all only [and_self]
    kept := ⟨fun i a x => q.rest.2.1 ▸ h.kept.1 i a x, fun i a x => q'.rest.2.1 ▸ h.kept.2 i a x⟩
    tries := q.rest.2.2.1 ▸ q'.rest.2.2.1 ▸ h.less.tries
    shifts := u
    signed := q.rest.2.2.2 ▸ q'.rest.2.2.2 ▸ h.signed
    done := fun l ne all => q'.rest.2.2.2 ▸ h.done l ne fun i hi => by
      by_cases c : i = j
      · exact c ▸ q'.views l (c ▸ all i hi)
      · exact (q'.others i c).2.2.2 ▸ all i hi }
theorem Quietly.refl (B : Book p) : Quietly j B B := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => id⟩
theorem quietly_leave (B : Book p) (m keep) : Quietly j B (B.leave j m keep) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun i c => by simp [Book.leave, Book.setMarks, c], fun _ => id⟩
theorem quietly_send (B : Book p) (m) {o : Open p} (h : o.view.toss ≠ none) : Quietly j B (B.send j m o) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun i c => by simp [Book.send, c], fun l x => by
    simp only [Book.send, update_self, Set.mem_insert_iff] at x
    exact x.resolve_left fun e => h (e ▸ rfl)⟩
theorem Quietly.trans {B B' B'' : Book p} (a : Quietly j B B') (b : Quietly j B' B'') : Quietly j B B'' :=
  ⟨by have := a.rest; have := b.rest; simp_all only [and_self], fun i c => by have := a.others i c; have := b.others i c; simp_all only [and_self],
    fun l x => a.views l (b.views l x)⟩

variable (H g C N ν) in
/-- A move under fixed oracles. -/
def fixedMove (W : Desk R) (x : Move R) : PMF (x.Reply × Desk R) := fixed (oracles H g) (W.move C N Wire.hashed ν x)
/-- The holder of a move. -/
def mover : Move R → Option p.Party
  | .commit j _ | .release j .. | .show j .. | .late (.list j _) | .late (.number j ..) | .late (.take j ..) => some j | _ => none
/-- The moves of the coordinator, but calls of H₊. -/
def Usual : Move R → Prop | .hash _ | .commit .. | .release .. | .show .. | .late (.list ..) | .late (.number ..) | .late (.take ..) => True | _ => False
theorem msg_flat (flat : (∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) (m : Mine R) (j chals A y l) : msgOf g C m j chals A y l = msgOf g ∅ m j chals A y l := by
  have mac (D : Finset p.Party) (v y) : macsOf g D v j y = 0 := funext fun k => by simp [macsOf, flat.2]
  have shut : shutOf g C m j chals l = shutOf g ∅ m j chals l := by cases l <;> simp only [shutOf, mac]
  simp only [msgOf, shut, flat.1, Pi.zero_apply, SeedEngine.Proof.Pad.signed_zero, sum_const_zero]
theorem mapM_still {α β : Type} {f : α → Code p β} {c : β} {T : Shifts p} (h : ∀ x, lawWith (calm H) (f x) T = PMF.pure (c, T)) (L : List α) :
    lawWith (calm H) (L.mapM f) T = PMF.pure (L.map fun _ => c, T) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.mapM_cons, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]; rfl
theorem number_tail (B : Book p) (m : Name) (o : Open p) (l : Listing p) (toss : p.Toss) (T : Shifts p) : ∃ D r, lawWith (calm H)
    ((B.records m).elim (pure (some (o, none), B)) fun r => if B.Agreed C o.view then do
      let D : List Long ← (l.positions.zip o.chals).mapM fun x => vault (.number x.1.attempt x.1.kit x.2)
      pure (some (o, some D), B.note m { r with numbers := o.chals.zip D, true := toss = r.toss })
    else pure (some (o, none), B) : Code p (Option (Open p × Option (List Long)) × Book p)) T = PMF.pure ((some (o, D), { B with records := r }), T) := by
  cases B.records m with
  | none => exact ⟨none, B.records, rfl⟩
  | some r =>
    simp only [Option.elim_some]
    split_ifs
    · have all := mapM_still (H := H) (T := T) (β := Long) (f := fun x : MoulinTables.Position × MoulinCores.Chal => vault (p := p) (.number x.1.attempt x.1.kit x.2))
        (c := 0) (fun _ => lawWith_call ..) (l.positions.zip o.chals)
      exact ⟨_, _, (lawWith_seq ..).trans ((congrArg (PMF.bind · _) all).trans (PMF.pure_bind ..))⟩
    · exact ⟨none, B.records, rfl⟩
section Laws
variable (W : Desk R) (j : p.Party)
theorem moved_hash (z) : fixedMove H g C N ν W (.hash z) = PMF.pure (g (.hash z), W) := by rw [fixedMove, Desk.move, fixed_map]; exact PMF.pure_map ..
theorem moved_commit (a) : fixedMove H g C N ν W (.commit j a) = if W.Waits N j a then (ν ((W.mine j).shares j a)).map fun y =>
    (some ⟨.commit a, msgOf g C (W.mine j) j [] W.matrix y (.commit a)⟩, W.commits j a) else PMF.pure (none, W) := by
  rw [fixedMove, Desk.move]
  split_ifs
  · simp only [fixed_map, fixed_bind, fixed_sample, send_fixed, PMF.pure_map]; rfl
  · rfl
theorem moved_release (m D c π) : fixedMove H g C N ν W (.release j m D c π) = PMF.pure ((W.book.next j m D c).elim (none, W) fun o =>
    if j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1 → holdsOf g C π o.view j ((W.mine j).numbers o.chals o.view) then
      (some ⟨.release o.view, msgOf g C (W.mine j) j o.chals W.matrix 0 (.release o.view)⟩, { W with book := still C N W.book (.release j m D c) }) else (none, W)) := by
  rw [fixedMove, Desk.move]
  cases W.book.next j m D c with
  | none => rfl
  | some o =>
    simp only [Option.elim_some]
    by_cases k : j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1
    · simp only [k, and_self, if_true, fixed_bind, holds_fixed, PMF.pure_bind, true_imp_iff]
      split_ifs
      · simp only [fixed_map, send_fixed, PMF.pure_map]
      · rfl
    · simp only [k, if_false, pure_bind, if_true, false_imp_iff, fixed_map, send_fixed, PMF.pure_map]
theorem moved_show (m i k) : fixedMove H g C N ν W (.show j m i k) = PMF.pure ((W.shown j m i).elim (False, W) fun v =>
    if k = keyAt g .lock v i j then (True, { W with book := W.book.free j m i }) else (False, W)) := by
  rw [fixedMove, Desk.move]
  cases W.shown j m i with
  | none => rfl
  | some v => simp only [Option.elim_some, fixed_bind]; exact PMF.pure_bind ..
theorem moved_list (l) : fixedMove H g C N ν W (.late (.list j l)) = (lawWith (calm H) (Book.step C N (.list j l) W.book) W.shifts).map fun r =>
    (r.1.1.map fun _ => ⟨.list l, msgOf g C (W.mine j) j [] (Desk.matrix { W with book := r.1.2 }) 0 (.list l)⟩, { W with book := r.1.2, shifts := r.2 }) := by
  rw [fixedMove, Desk.move, fixed_bind, booked_law, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | a, B⟩, T⟩
  · rfl
  · simp only [comp, Option.isSome_some, if_true, fixed_map, send_fixed, PMF.pure_map]; rfl
theorem moved_number (m κ) : fixedMove H g C N ν W (.late (.number j m κ)) = (lawWith (calm H) (Book.step C N (.number j m κ) W.book) W.shifts).map fun r =>
    (r.1.1.map fun o => ⟨.number o.1.view, msgOf g C (W.mine j) j o.1.chals (Desk.matrix { W with book := r.1.2 }) 0 (.number o.1.view)⟩,
      { W with book := r.1.2, shifts := r.2 }) := by
  rw [fixedMove, Desk.move, fixed_bind, booked_law, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | a, B⟩, T⟩
  · rfl
  · simp only [comp, Option.elim_some, fixed_map, send_fixed, PMF.pure_map]; rfl
end Laws
theorem still_take {B : Book p} (k : B.key = some pk) (a w) : still C N B (.take j a w) = if B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed then
    { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) } else B := by
  simp only [still, Book.step, k, Book.act]; rfl
theorem still_release {B : Book p} (k : B.key = some pk) {m D c o} (e : B.next j m D c = some o) : ∃ r, still C N B (.release j m D c) =
    if p.chain then { B.send j m o with records := r } else Book.leave { B.send j m o with records := r } j m fun _ => False := by
  simp only [still, Book.step, k, Book.act, e, Option.elim_some]
  cases (B.send j m o).records m with
  | none => exact ⟨_, rfl⟩
  | some r => simp only [Option.elim_some]; split_ifs <;> exact ⟨_, rfl⟩
theorem next_toss {B : Book p} {m D c o} (e : B.next j m D c = some o) : o.view.toss ≠ none := by
  obtain ⟨o', -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split_ifs at e with c <;> cases e <;> exact c.1
theorem quietly_note {B B' : Book p} (q : Quietly j B B') (r) : Quietly j B { B' with records := r } := ⟨q.rest, q.others, q.views⟩
/-- The book after the first step of a list. -/
def afterList (B : Book p) (j : p.Party) (l : Listing p) : Book p :=
  (B.setMarks j fun y => if y ∈ l.all then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }
def MayList (B : Book p) (j : p.Party) (l : Listing p) : Prop := #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.most ∧ l.items.Nodup ∧
  (∀ y ∈ l.all, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit
theorem list_law {B : Book p} (k : B.key = some pk) (l T) : ∃ a r, lawWith (calm H) (Book.step C N (.list j l) B) T = PMF.pure (if MayList B j l then
    (some a, { afterList B j l with records := r, signed := if (afterList B j l).Agreed C { list := l } then l.msg :: B.signed else B.signed }) else (none, B), T) := by
  simp only [Book.step, k, Book.act]
  by_cases c : MayList B j l
  · simp only [if_pos c]
    unfold MayList at c
    rw [if_pos c]
    by_cases d : (afterList B j l).Agreed C { list := l }
    · simp only [if_pos d]
      unfold afterList at d
      rw [if_pos d, lawWith_map, vault, lawWith_call]; exact ⟨_, _, PMF.pure_map ..⟩
    · simp only [if_neg d]
      unfold afterList at d
      rw [if_neg d]; exact ⟨_, _, rfl⟩
  · simp only [if_neg c]
    unfold MayList at c
    rw [if_neg c]; exact ⟨none, B.records, rfl⟩
variable (H g C N ν pk n V) in
/-- A move of a corrupt holder leaves V, and each other move has the same reply on V. -/
def Moved (x : Move R) (y : x.Reply × Desk R) : Prop := (∃ j ∈ mover x, j ∈ C) ∧ Desks C N pk (n - 1) y.2 V ∨
  ¬ (∃ j ∈ mover x, j ∈ C) ∧ ∃ V', (y.1, V') ∈ (fixedMove H g C N ν V x).support ∧ Desks C N pk (n - 1) y.2 V'
theorem by_holder {x : Move R} {y j} (e : mover x = some j) (a : j ∈ C → Desks C N pk (n - 1) y.2 V)
    (b : j ∉ C → ∃ V', (y.1, V') ∈ (fixedMove H g C N ν V x).support ∧ Desks C N pk (n - 1) y.2 V') : Moved H g C N ν pk n V x y := by
  by_cases c : j ∈ C
  exacts [.inl ⟨⟨j, e, c⟩, a c⟩, .inr ⟨fun ⟨i, u, v⟩ => c (Option.some.inj (e.symm.trans u) ▸ v), b c⟩]
theorem list_lifts (flat : (∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) (few : #C < p.T) {l} (h : Desks C N pk n W V) : ∀ y ∈ (fixedMove H g ∅ N ν W (.late (.list j l))).support,
    Moved H g C N ν pk n V (.late (.list j l)) y := by
  intro y hy
  have mx : V.matrix = W.matrix := by simp only [Desk.matrix, h.key.1, h.key.2]
  have one {β : Type} {a : β} : a ∈ (PMF.pure a).support := (PMF.mem_support_pure_iff ..).2 rfl
  obtain ⟨a, r, e⟩ := list_law (H := H) (C := ∅) (N := N) (j := j) h.key.1 l W.shifts
  obtain ⟨a', r', e'⟩ := list_law (H := H) (C := C) (N := N) (j := j) h.key.2 l V.shifts
  rw [moved_list, e, PMF.pure_map] at hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  have ne (c : #l.signers = p.T) : (l.signers \ C).Nonempty := sdiff_nonempty.2 fun s => by have := card_le_card s; omega
  refine by_holder rfl (fun hj => ?_) fun hj => ?_
  · by_cases c : MayList W.book j l
    · have off (i) (hi : i ∉ C) : i ≠ j := by rintro rfl; exact hi hj
      simp only [if_pos c]
      refine { h.less with own := fun i hi => by simpa [afterList, Book.send, Book.setMarks, off i hi] using h.own i hi, signed := fun m hm => ?_ }
      dsimp only at hm
      split_ifs at hm with d
      · refine (List.mem_cons.1 hm).elim (fun e => e ▸ h.done l (ne c.1) fun i hi => ?_) (h.signed m)
        have := d i (by simpa using (mem_sdiff.1 hi).1)
        rw [(h.own i (mem_sdiff.1 hi).2).2.2.2]
        simpa [afterList, Book.send, Book.setMarks, off i (mem_sdiff.1 hi).2] using this
      · exact h.signed m hm
    · simp only [if_neg c]; exact h.less
  · obtain ⟨o₁, o₂, o₃, o₄⟩ := h.own j hj
    have iff : MayList V.book j l ↔ MayList W.book j l := by simp only [MayList, o₁, o₂]
    rw [moved_list, e', PMF.pure_map]
    by_cases c : MayList W.book j l
    · simp only [if_pos c, if_pos (iff.2 c)]
      have own : Own C (afterList W.book j l) (afterList V.book j l) := fun i hi => by
        by_cases u : i = j
        · subst u; simp [afterList, Book.send, Book.setMarks, o₁, o₂, o₃, o₄]
        · simpa [afterList, Book.send, Book.setMarks, u] using h.own i hi
      have done (l' : Listing p) (ne' : (l'.signers \ C).Nonempty) (all : (afterList V.book j l).Agreed C { list := l' }) :
          l'.msg ∈ if (afterList V.book j l).Agreed C { list := l } then l.msg :: V.book.signed else V.book.signed := by
        by_cases u : l' = l
        · subst u; rw [if_pos all]; exact List.mem_cons_self
        · have : l'.msg ∈ V.book.signed := h.done l' ne' fun i hi => by
            have := all i hi
            by_cases v : i = j
            · subst v; simpa [afterList, Book.send, Book.setMarks, u] using this
            · simpa [afterList, Book.send, Book.setMarks, v] using this
          split_ifs; exacts [List.mem_cons_of_mem _ this, this]
      refine ⟨_, (PMF.mem_support_pure_iff ..).2 (Prod.ext ?_ rfl), h.key, own, h.mine, h.kept, h.less.tries, h.shifts, fun m hm => ?_, done⟩
      · simp only [Option.map_some, (h.mine j hj).1, msg_flat flat (C := C)]
        exact congrArg (fun A => (some ⟨.list l, msgOf g ∅ (W.mine j) j [] A 0 (.list l)⟩ : Option (Message R))) mx.symm
      · have old (m) (x : m ∈ W.book.signed) : m ∈ if (afterList V.book j l).Agreed C { list := l } then l.msg :: V.book.signed else V.book.signed := by
          split_ifs; exacts [List.mem_cons_of_mem _ (h.signed m x), h.signed m x]
        dsimp only at hm
        split_ifs at hm with d
        · exact (List.mem_cons.1 hm).elim (fun e => e ▸ done l (ne c.1) fun i hi => (own i (mem_sdiff.1 hi).2).2.2.2 ▸ d i (by simpa using (mem_sdiff.1 hi).1)) (old m)
        · exact old m hm
    · simp only [if_neg c, if_neg (mt iff.1 c)]; exact ⟨_, one, h.less⟩
theorem number_lifts (flat : (∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) {m κ} (h : Desks C N pk n W V) : ∀ y ∈ (fixedMove H g ∅ N ν W (.late (.number j m κ))).support,
    Moved H g C N ν pk n V (.late (.number j m κ)) y := by
  intro y hy
  have mx : V.matrix = W.matrix := by simp only [Desk.matrix, h.key.1, h.key.2]
  have one {β : Type} {a : β} : a ∈ (PMF.pure a).support := (PMF.mem_support_pure_iff ..).2 rfl
  rw [moved_number] at hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  simp only [Book.step, h.key.1, Book.act] at hr
  have refused (hr : r = ((none, W.book), W.shifts)) (e : j ∉ C → lawWith (calm H) (Book.step C N (.number j m κ) V.book) V.shifts = PMF.pure ((none, V.book), V.shifts)) : Moved H g C N ν pk n V (.late (.number j m κ)) (r.1.1.map fun o => ⟨.number o.1.view, msgOf g ∅ (W.mine j) j o.1.chals (Desk.matrix { W with book := r.1.2 }) 0 (.number o.1.view)⟩,
      { W with book := r.1.2, shifts := r.2 }) :=
    by_holder (j := j) rfl (fun _ => by subst hr; exact h.less) fun hj => ⟨V, by subst hr; rw [moved_number, e hj, PMF.pure_map]; exact one, by subst hr; exact h.less⟩
  cases e : W.book.lists j m with
  | none =>
    rw [e] at hr
    exact refused (mem_lawWith_pure.1 hr) fun hj => by simp only [Book.step, h.key.2, Book.act, (h.own j hj).2.2.1, e]; rfl
  | some o =>
    simp only [e, Option.elim_some] at hr
    split_ifs at hr with c
    swap
    · exact refused (mem_lawWith_pure.1 hr) fun hj => by simp only [Book.step, h.key.2, Book.act, (h.own j hj).2.2.1, e, Option.elim_some, if_neg c]; rfl
    obtain ⟨q, hq, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨grow, S, hS, under⟩ := calm_lifts _ h.shifts q hq
    by_cases d : none ∈ q.1
    · rw [if_pos d] at hr
      obtain rfl := mem_lawWith_pure.1 hr
      refine by_holder rfl (fun hj => h.theirs hj (quietly_leave ..) grow) fun hj => ?_
      obtain ⟨o₁, o₂, o₃, o₄⟩ := h.own j hj
      refine ⟨_, ?_, h.ours (T := q.2) (T' := S) (quietly_leave W.book m fun _ => False) (quietly_leave V.book m fun _ => False) under (by simp [Book.leave, Book.setMarks, o₁, o₂, o₃, o₄])⟩
      rw [moved_number]
      simp only [Book.step, h.key.2, Book.act, o₃, e, Option.elim_some, if_pos c]
      refine (PMF.mem_support_map_iff ..).2 ⟨((none, V.book.leave j m fun _ => False), S), mem_lawWith_seq.2 ⟨(q.1, S), hS, ?_⟩, rfl⟩
      dsimp only
      rw [if_pos d]; exact mem_lawWith_pure.2 rfl
    · rw [if_neg d] at hr
      let o' : Open p := ⟨{ list := o.view.list, toss := some κ }, q.1.filterMap id⟩
      obtain ⟨D, t, a⟩ := number_tail (H := H) (C := ∅) (W.book.send j m o') m o' o.view.list κ q.2
      obtain ⟨D', t', b⟩ := number_tail (H := H) (C := C) (V.book.send j m o') m o' o.view.list κ S
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (fun μ : PMF _ => r ∈ μ.support) a).mp hr)
      have quiet (B : Book p) (t) := quietly_note (quietly_send (j := j) B m (o := o') nofun) t
      refine by_holder rfl (fun hj => h.theirs hj (quiet ..) grow) fun hj => ?_
      obtain ⟨o₁, o₂, o₃, o₄⟩ := h.own j hj
      refine ⟨_, ?_, h.ours (T := q.2) (T' := S) (quiet _ t) (quiet _ t') under (by simp [Book.send, o₁, o₂, o₃, o₄])⟩
      rw [moved_number]
      simp only [Book.step, h.key.2, Book.act, o₃, e, Option.elim_some, if_pos c]
      refine (PMF.mem_support_map_iff ..).2 ⟨((some (o', D'), { V.book.send j m o' with records := t' }), S), mem_lawWith_seq.2 ⟨(q.1, S), hS, ?_⟩, ?_⟩
      · dsimp only
        rw [if_neg d]; exact (congrArg (fun μ : PMF _ => _ ∈ μ.support) b).mpr one
      rw [(h.mine j hj).1]
      refine Prod.ext ?_ rfl
      simp only [Option.map_some, msg_flat flat (C := C)]
      exact congrArg (fun A => (some ⟨.number o'.view, msgOf g ∅ (W.mine j) j o'.chals A 0 (.number o'.view)⟩ : Option (Message R))) mx
theorem move_lifts (flat : (∀ l, g (.pads l) = 0) ∧ ∀ v i j y, g (.mac v i j y) = 0) (few : #C < p.T) (h : Desks C N pk n W V) (pos : 1 ≤ n) {x : Move R} (hx : Usual x) :
    ∀ y ∈ (fixedMove H g ∅ N ν W x).support, Moved H g C N ν pk n V x y := by
  intro y hy
  have mx : V.matrix = W.matrix := by simp only [Desk.matrix, h.key.1, h.key.2]
  have one {β : Type} {a : β} : a ∈ (PMF.pure a).support := (PMF.mem_support_pure_iff ..).2 rfl
  have same {T : Shifts p} : Under T T := fun _ _ => id
  rcases x with z | ⟨j, a⟩ | ⟨j, m, D, c, π⟩ | ⟨j, m, i, k⟩ | x
  · rw [moved_hash] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact .inr ⟨by simp [mover], V, by rw [moved_hash]; exact one, h.less⟩
  · rw [moved_commit] at hy
    have grow (U : Desk R) : (U.commits j a).book.tries ≤ U.book.tries + 1 ∧ (∀ b ∈ U.book.committed, b ∈ (U.commits j a).book.committed) ∧
        a ∈ (U.commits j a).book.committed ∧ (U.commits j a).book.key = U.book.key ∧ (U.commits j a).book.signed = U.book.signed ∧
        Own ∅ U.book (U.commits j a).book := by
      simp only [Desk.commits]; split_ifs with c
      exacts [⟨by omega, fun _ => id, c, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨le_rfl, fun _ => .inr, .inl rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩]
    have kept {U : Desk R} (k : ∀ j a, (j, a) ∈ U.committed → a ∈ U.book.committed) (i b) (e : (i, b) ∈ (U.commits j a).committed) : b ∈ (U.commits j a).book.committed := by
      rcases e with e | e
      exacts [(Prod.mk.inj e).2 ▸ (grow U).2.2.1, (grow U).2.1 b (k i b e)]
    obtain ⟨w₁, -, -, w₄, w₅, w₆⟩ := grow W
    obtain ⟨v₁, -, -, v₄, v₅, v₆⟩ := grow V
    have t := h.tries
    refine by_holder rfl (fun hj => ?_) fun hj => ?_
    · split_ifs at hy
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ⟨⟨w₄.trans h.key.1, h.key.2⟩, fun i hi => by have := w₆ i (by simp); have := h.own i hi; simp_all only [and_self],
          fun i hi => ⟨(h.mine i hi).1, fun b => ((h.mine i hi).2 b).trans (by simp [Desk.commits, show i ≠ j by rintro rfl; exact hi hj])⟩,
          ⟨kept h.kept.1, h.kept.2⟩, by dsimp only; omega, h.shifts, w₅ ▸ h.signed, h.done⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h.less
    · have iff : V.Waits N j a ↔ W.Waits N j a := by
        simp only [Desk.Waits, (h.own j hj).1, (h.mine j hj).2, show V.book.tries < N by omega, show W.book.tries < N by omega, or_true]
      rw [moved_commit]
      split_ifs at hy with c
      · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        refine ⟨V.commits j a, by rw [if_pos (iff.2 c), (h.mine j hj).1, mx]; exact (PMF.mem_support_map_iff ..).2 ⟨u, hu, by rw [msg_flat flat]⟩,
          ⟨w₄.trans h.key.1, v₄.trans h.key.2⟩, fun i hi => by have := w₆ i (by simp); have := v₆ i (by simp); have := h.own i hi; simp_all only [and_self],
          fun i hi => ⟨(h.mine i hi).1, fun b => by simp only [Desk.commits, Set.mem_insert_iff, (h.mine i hi).2]⟩,
          ⟨kept h.kept.1, kept h.kept.2⟩, by dsimp only; omega, h.shifts, w₅ ▸ v₅ ▸ h.signed, fun l ne all => v₅ ▸ h.done l ne fun i hi => (v₆ i (by simp)).2.2.2 ▸ all i hi⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨V, by rw [if_neg (mt iff.1 c)]; exact one, h.less⟩
  · rw [moved_release] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have calm {B : Book p} (k : B.key = some pk) (E) {o} (e : B.next j m D c = some o) : Quietly j B (still E N B (.release j m D c)) := by
      obtain ⟨r, e'⟩ := still_release (C := E) (N := N) k e
      have q := quietly_note (quietly_send (j := j) B m (next_toss e)) r
      rw [e']; split_ifs; exacts [q, q.trans (quietly_leave ..)]
    refine by_holder rfl (fun hj => ?_) fun hj => ?_
    · cases e : W.book.next j m D c with
      | none => exact h.less
      | some o => simp only [Option.elim_some]; split_ifs; exacts [h.theirs hj (calm h.key.1 _ e) same, h.less]
    · obtain ⟨o₁, o₂, o₃, o₄⟩ := h.own j hj
      have nx : V.book.next j m D c = W.book.next j m D c := by simp only [Book.next, o₃]
      rw [moved_release, nx]
      cases e : W.book.next j m D c with
      | none => exact ⟨V, one, h.less⟩
      | some o =>
        have test : holdsOf g C π o.view j ((V.mine j).numbers o.chals o.view) ↔ holdsOf g ∅ π o.view j ((W.mine j).numbers o.chals o.view) := by
          simp only [holdsOf, flat.2, ite_self, (h.mine j hj).1]
        simp only [Option.elim_some, test]
        split_ifs
        · refine ⟨_, by rw [(h.mine j hj).1, mx, msg_flat flat]; exact one, h.ours (calm h.key.1 _ e) (calm h.key.2 _ (nx.trans e)) h.shifts ?_⟩
          obtain ⟨r, a⟩ := still_release (C := ∅) (N := N) h.key.1 e
          obtain ⟨r', b⟩ := still_release (C := C) (N := N) h.key.2 (nx.trans e)
          rw [a, b]; split_ifs <;> simp [Book.send, Book.leave, Book.setMarks, o₁, o₂, o₃, o₄]
        · exact ⟨V, one, h.less⟩
  · rw [moved_show] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    refine by_holder rfl (fun hj => ?_) fun hj => ?_
    · cases W.shown j m i with
      | none => exact h.less
      | some v => simp only [Option.elim_some]; split_ifs; exacts [h.theirs hj (quietly_leave ..) same, h.less]
    · obtain ⟨o₁, o₂, o₃, o₄⟩ := h.own j hj
      rw [moved_show, show V.shown j m i = W.shown j m i by simp only [Desk.shown, o₃]]
      cases W.shown j m i with
      | none => exact ⟨V, one, h.less⟩
      | some v =>
        simp only [Option.elim_some]
        split_ifs
        · exact ⟨_, one, h.ours (B := W.book.free j m i) (B' := V.book.free j m i) (quietly_leave ..) (quietly_leave ..) h.shifts (by simp [Book.free, Book.leave, Book.setMarks, o₁, o₂, o₃, o₄])⟩
        · exact ⟨V, one, h.less⟩
  cases x <;> try exact hx.elim
  case take j a w =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have calm {B : Book p} (k : B.key = some pk) (E) : Quietly j B (still E N B (.take j a w)) := by
      rw [still_take k]; split_ifs
      exacts [⟨⟨rfl, rfl, rfl, rfl⟩, fun i c => by simp [Book.setMarks, c], fun _ => id⟩, .refl _]
    refine by_holder rfl (fun hj => ?_) fun hj => ?_
    · dsimp only; split_ifs; exacts [h.theirs hj (calm h.key.1 _) same, h.less]
    · obtain ⟨o₁, o₂, o₃, o₄⟩ := h.own j hj
      refine ⟨_, one, ?_⟩
      simp only [(h.mine j hj).2]
      split_ifs with c
      · refine h.ours (calm h.key.1 _) (calm h.key.2 _) h.shifts ?_
        rw [still_take h.key.1, still_take h.key.2]
        simp only [o₁, h.kept.1 j a c, h.kept.2 j a (((h.mine j hj).2 a).2 c), and_true]
        split_ifs <;> simp [Book.setMarks, o₁, o₂, o₃, o₄]
      · exact h.less
  case list => exact list_lifts flat few h y hy
  case number => exact number_lifts flat h y hy

end LargeTables.Witness.Honest
