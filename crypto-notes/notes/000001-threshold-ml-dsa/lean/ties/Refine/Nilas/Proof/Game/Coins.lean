import Refine.Nilas.Statement.Game
import Nilas.Proof.Fits
import Nilas.Proof.Quantum
import Common.Tools.Prog
/-! # The forger for a party never shows the coins of that party -/
noncomputable section
namespace Refine.Nilas.Code
open Common Function Classical Nilas.FitsProof

/-! ## Two runs side by side -/
section Twin
variable {Q Q' α β α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {A : (x : Q) → R x → R x → Prop}
  {A' : (x : Q') → R' x → R' x → Prop} {E : α → β → Prop} {E' : α' → β' → Prop}
/-- Both programs draw and call alike while the answers meet `A`, and their results meet `E`. -/
inductive Twin (A : (x : Q) → R x → R x → Prop) (E : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : E a b → Twin A E (.ret a) (.ret b)
  | draw {γ : Type} (l : PMF γ) {k k'} : (∀ c, Twin A E (k c) (k' c)) → Twin A E (.draw l k) (.draw l k')
  | ask (x) {k k'} : (∀ r r', A x r r' → Twin A E (k r) (k' r')) → Twin A E (.ask x k) (.ask x k')
theorem Twin.bind {p p'} (h : Twin A E p p') {f : α → Prog Q R α'} {f' : β → Prog Q R β'}
    (k : ∀ a b, E a b → Twin A E' (f a) (f' b)) : Twin A E' (p >>= f) (p' >>= f') := by
  induction h with
  | ret e => exact k _ _ e
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem Twin.map {p p'} (h : Twin A E p p') {f : α → α'} {f' : β → β'} (k : ∀ a b, E a b → E' (f a) (f' b)) :
    Twin A E' (f <$> p) (f' <$> p') := h.bind fun a b e => .ret (k a b e)
theorem Twin.serve {p p'} (h : Twin A E p p') {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {g' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    {J : σ → τ → Prop} (k : ∀ x s t, J s t → Twin A' (fun r r' => A x r.1 r'.1 ∧ J r.2 r'.2) (g x s) (g' x t)) :
    ∀ s t, J s t → Twin A' (fun r r' => E r.1 r'.1 ∧ J r.2 r'.2) (p.serve g s) (p'.serve g' t) := by
  induction h with
  | ret e => exact fun _ _ j => .ret ⟨e, j⟩
  | draw l _ ih => exact fun s t j => .draw l fun c => ih c s t j
  | ask x _ ih => exact fun s t j => (k x s t j).bind fun r r' e => ih _ _ e.1 _ _ e.2
theorem Twin.via {p p'} (h : Twin A E p p') {g g' : (x : Q) → Prog Q' R' (R x)} (k : ∀ x, Twin A' (A x) (g x) (g' x)) :
    Twin A' E (p.via g) (p'.via g') := by
  induction h with
  | ret e => exact .ret e
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact (k x).bind ih
theorem Twin.self {F : α → Prop} {p : Prog Q R α} (l : Leaves F p) : Twin (fun _ => Eq) (fun a b => a = b ∧ F a) p p := by
  induction p with
  | ret a => exact .ret ⟨rfl, l⟩
  | draw d k ih => exact .draw d fun c => ih c (l c)
  | ask x k ih => exact .ask x fun r _ e => e ▸ ih r (l r)
theorem Twin.refl (p : Prog Q R α) : Twin (fun _ => Eq) Eq p p := by
  simpa using (Twin.self (leaves_true p)).map (E' := Eq) (f := id) (f' := id) fun _ _ e => e.1
theorem Twin.one (x : Q) : Twin A (A x) (call x) (call x) := .ask x fun _ _ => .ret
theorem Twin.ite {c : Prop} [Decidable c] {p q p' q'} (h : Twin A E p p') (h' : Twin A E q q') :
    Twin A E (if c then p else q) (if c then p' else q') := by split <;> assumption
theorem Twin.eq {p p' : Prog Q R α} (h : Twin (fun _ => Eq) Eq p p') : p = p' := by
  induction h with
  | ret e => rw [e]
  | draw l _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact congrArg _ (funext fun r => ih r r rfl)
end Twin

/-! ## No step of the model changes the party of a run -/
section Party
variable {IK : Type} (P : Nilas.Params) (a : Rho × Mat) (r : Nilas.Run IK P.b)
theorem party_open (S ds salt sum τ) : Leaves (·.2.p = r.p) (Nilas.open P S ds salt sum τ r) := by
  unfold Nilas.open; split_ifs <;> first | exact fun _ _ => rfl | exact rfl
theorem party_finish (ops) : Leaves (·.2.p = r.p) (Nilas.finish P a ops r) := by
  unfold Nilas.finish; split
  · split_ifs
    · exact rfl
    · refine leaves_any _ _ fun _ => ?_; split_ifs <;> exact rfl
  · exact rfl
theorem party_commit (y op) : Leaves (·.2.p = r.p) (Nilas.commit P a y op r) := by
  unfold Nilas.commit; split
  · split_ifs <;> first | exact fun _ => rfl | exact rfl
  · exact rfl
theorem party_reveal (n salt ds sum ctx M) : Leaves (·.2.p = r.p) (Nilas.reveal P a n salt ds sum ctx M r) := by
  unfold Nilas.reveal; split
  · split_ifs <;> first | exact rfl | exact leaves_any _ _ fun _ => leaves_any _ _ fun _ => rfl
  · exact rfl
theorem party_answer (n ops) : Leaves (·.2.p = r.p) (Nilas.answer P a n ops r) := by
  have ite {α : Type} {E : α → Prop} {c : Prop} [Decidable c] {u v : Nilas.Code IK P.b α} (h : Leaves E u) (h' : Leaves E v) :
      Leaves E (if c then u else v) := by split <;> assumption
  unfold Nilas.answer; split
  · exact ite rfl (ite rfl (leaves_any _ _ fun _ => ite rfl (leaves_any _ _ fun _ => ite rfl rfl)))
  · exact rfl
end Party

variable {Y : Setting} (p : ℕ) (a : Rho × Mat)
/-- Two signatures that differ at most in their coins. -/
def Veiled (σ σ' : Option Bytes) : Prop := σ.map (·.drop 32) = σ'.map (·.drop 32)
/-- The answers below the model's game: those of the signer of `p` may differ in their coins. -/
def Below.ans : (x : Nilas.Point Bytes Y.P.b ⊕ ℕ × Bytes) → Two Nilas.Point.Ans (fun _ => Option Bytes) x →
    Two Nilas.Point.Ans (fun _ => Option Bytes) x → Prop
  | .inl _ => Eq
  | .inr (q, _) => fun σ σ' => if q = p then Veiled σ σ' else σ = σ'
/-- The model's state keeps its count of runs and their parties. -/
def Same (m m' : Nilas.State Y.P Y.I) : Prop := m'.next = m.next ∧ ∀ j, (m'.runs j).map (·.p) = (m.runs j).map (·.p)
theorem twin_lift {α : Type} {F : α → Prop} {c : Nilas.Code Bytes Y.P.b α} (l : Leaves F c) :
    Twin (Below.ans p) (fun u v => u = v ∧ F u) (Nilas.lift Y.P Y.I c) (Nilas.lift Y.P Y.I c) :=
  (Twin.self l).via fun x => Twin.one (A := Below.ans p) (.inl x)
theorem twin_onRun {α : Type} (ℓ : ℕ) (m : Nilas.State Y.P Y.I) {f : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b
    (Nilas.Result Bytes Y.P.b α)} (l : ∀ r, Leaves (·.2.p = r.p) (f r)) :
    Twin (Below.ans p) (fun u v => u = v ∧ Same m u.2 ∧ (u.1.isOk → (m.runs ℓ).isSome)) (Nilas.onRun Y.P Y.I ℓ m f)
      (Nilas.onRun Y.P Y.I ℓ m f) := by
  unfold Nilas.onRun
  split
  · next r e =>
    split_ifs
    · exact .ret ⟨rfl, ⟨rfl, fun _ => rfl⟩, nofun⟩
    · refine (twin_lift p (l r)).bind fun u v h => .ret ⟨by rw [h.1], ⟨rfl, fun j => ?_⟩, fun _ => by rw [e]; rfl⟩
      by_cases c : j = ℓ
      · subst c; simp only [update_self, e, Option.map_some, h.2]
      · simp only [update_of_ne c]
  · exact .ret ⟨rfl, ⟨rfl, fun _ => rfl⟩, nofun⟩

/-- The notes differ at most in the coins of `p`, and their runs have the parties of the model's runs. -/
def Near (u v : Notes × Nilas.State Y.P Y.I) : Prop := (∃ c, v.1 = { u.1 with coins := c } ∧
  c.filter (·.1 ≠ p) = u.1.coins.filter (·.1 ≠ p)) ∧ v.2 = u.2 ∧ u.1.next = u.2.next ∧
  ∀ j, (u.1.runs j).map (·.p) = (u.2.runs j).map (·.p)
/-- A piece of the reduction, served by the forger's host. -/
abbrev Served {α : Type} (k k' : Below Y (α × Notes)) (m : Nilas.State Y.P Y.I) : Prop :=
  Twin (Below.ans p) (fun r r' => r.1.1 = r'.1.1 ∧ Near p (r.1.2, r.2) (r'.1.2, r'.2))
    (k.serve (Nilas.Layers.eufHost Y.P Y.I p a) m) (k'.serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
variable {p a}
theorem Near.update {t c m m'} (h : Near p (t, m) ({ t with coins := c }, m)) (s : Same m m') {ℓ y y'}
    (e : t.runs ℓ = some y) (e' : y'.p = y.p) : Near (Y := Y) p ({ t with runs := update t.runs ℓ (some y') }, m')
      ({ t with runs := update t.runs ℓ (some y'), coins := c }, m') := by
  obtain ⟨⟨c', e1, e2⟩, -, h2, h3⟩ := h
  cases e1
  refine ⟨⟨c, rfl, e2⟩, rfl, h2.trans s.1.symm, fun j => Eq.trans ?_ ((h3 j).trans (s.2 j).symm)⟩
  by_cases d : j = ℓ
  · subst d; simp only [update_self, e, Option.map_some, e']
  · simp only [update_of_ne d]
theorem served_note {t c m} (h : Near p (t, m) ({ t with coins := c }, m)) (ℓ fits)
    {f f' : Note → Below Y (Said × Notes)} (k : ∀ y, t.runs ℓ = some y → Served p a (f y) (f' y) m) :
    Served p a (onNote ℓ t fits f) (onNote ℓ { t with coins := c } fits f') m := by
  unfold onNote
  dsimp only
  split
  · next y e => split_ifs; exacts [k y e, .ret ⟨rfl, h⟩]
  · exact .ret ⟨rfl, h⟩
theorem served_refuse {t c m} (h : Near p (t, m) ({ t with coins := c }, m)) {ℓ y y'} (e : t.runs ℓ = some y) (e' : y'.p = y.p)
    (k) : Served (Y := Y) p a (refuse ℓ t k y') (refuse ℓ { t with coins := c } k y') m :=
  .ret ⟨rfl, h.update ⟨rfl, fun _ => rfl⟩ e e'⟩
theorem served_pass {t c m} (h : Near p (t, m) ({ t with coins := c }, m)) {ℓ y yes no} (e : t.runs ℓ = some y) {α : Type}
    {k : Below Y (Except Nilas.Abort α)} {enc} (e1 : yes.p = y.p) (e2 : ∀ w, (no w).p = y.p)
    (hk : Twin (Below.ans p) (fun u v => u = v ∧ Same m u.2) (k.serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
      (k.serve (Nilas.Layers.eufHost Y.P Y.I p a) m)) :
    Served p a (pass ℓ t k enc yes no) (pass ℓ { t with coins := c } k enc yes no) m := by
  unfold Served pass
  rw [serve_seq, serve_seq]
  refine hk.bind fun u v w => ?_
  obtain ⟨rfl, s⟩ := w
  obtain ⟨_ | _, m'⟩ := u
  exacts [.ret ⟨rfl, h.update s e (e2 _)⟩, .ret ⟨rfl, h.update s e e1⟩]
theorem twin_signBy (q : ℕ) (m : Bytes) : Twin (Below.ans (Y := Y) p) (fun σ σ' => if q = p then Veiled σ σ' else σ = σ')
    (Nilas.signBy Y.P Y.I q m) (Nilas.signBy Y.P Y.I q m) := Twin.one (A := Below.ans p) (.inr (q, m))
theorem Near.signed {t c m} (h : Near (Y := Y) p (t, m) ({ t with coins := c }, m)) {q : ℕ} {v v' : Bytes}
    (e : if q = p then Veiled (some v) (some v') else some v = some v') :
    (t.signed q v).1 = (Notes.signed { t with coins := c } q v').1 ∧
      Near p ((t.signed q v).2, m) ({ (t.signed q v).2 with coins := (q, Rust.fix 32 v') :: c }, m) := by
  obtain ⟨⟨c', e1, e2⟩, -, h2, h3⟩ := h
  cases e1
  split_ifs at e with d
  · exact ⟨Option.some.inj e, ⟨_, rfl, by simpa [Notes.signed, d] using e2⟩, rfl, h2, h3⟩
  · cases e; exact ⟨rfl, ⟨_, rfl, by simpa [Notes.signed, d] using e2⟩, rfl, h2, h3⟩
theorem coinsOf_near {q : ℕ} (d : q ≠ p) {c c' : List (ℕ × Coins)} (e : c.filter (·.1 ≠ p) = c'.filter (·.1 ≠ p)) :
    coinsOf q c = coinsOf q c' := by
  have one (l : List (ℕ × Coins)) : l.filter (·.1 = q) = (l.filter (·.1 ≠ p)).filter (·.1 = q) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases w : x.1 = q <;> simp [w, d]
  rw [coinsOf, coinsOf, one, e, ← one]

theorem served_relay (x : Move Y) {t c m} (h : Near p (t, m) ({ t with coins := c }, m)) :
    Served p a (relay x t) (relay x { t with coins := c }) m := by
  have weak : ∀ {α : Type} {F : α × Nilas.State Y.P Y.I → Prop} {k k' : Nilas.Full Y.P Y.I (α × Nilas.State Y.P Y.I)},
      Twin (Below.ans p) (fun u v => u = v ∧ Same m u.2 ∧ F u) k k' → Twin (Below.ans p) (fun u v => u = v ∧ Same m u.2)
        (k >>= pure) (k' >>= pure) := fun h => h.bind fun _ _ e => .ret ⟨e.1, e.2.1⟩
  cases x with
  | point x =>
    exact ((twin_lift p (leaves_true (call x))).bind (E' := fun u v => u = v ∧ u.2 = m) fun _ _ e => .ret ⟨by rw [e.1], rfl⟩).bind
      fun u v e => by obtain ⟨rfl, rfl⟩ := e; exact .ret ⟨rfl, h⟩
  | offer q l i =>
    simp only [relay]
    split_ifs
    swap; · exact .ret ⟨rfl, h⟩
    refine .draw _ fun seed => ?_
    have : Twin (Below.ans p) (fun u v => u = v ∧ match u.1 with
        | .ok _ => u.2.next = m.next + 1 ∧ ∀ j, (u.2.runs j).map (·.p) = update (fun j => (m.runs j).map (·.p)) m.next (some q) j
        | .error _ => u.2 = m) (Nilas.host Y.P Y.I a (.offer q (listOf (Rust.bytes l.val)).1 i.val) m)
        (Nilas.host Y.P Y.I a (.offer q (listOf (Rust.bytes l.val)).1 i.val) m) := by
      simp only [Nilas.host]
      split
      · split_ifs
        swap; · exact .ret ⟨rfl, rfl⟩
        refine .draw _ fun s => .draw _ fun op => (twin_lift p (F := fun v : Nilas.Run Bytes Y.P.b × _ => v.1.p = q)
          (c := Nilas.offer Y.P a q (listOf (Rust.bytes l.val)).1 i.val s op) fun _ _ => rfl).bind fun u v e =>
          .ret ⟨by rw [e.1], rfl, fun j => ?_⟩
        by_cases d : j = m.next
        · subst d; simp only [update_self, Option.map_some, e.2]
        · simp only [update_of_ne d]
      · exact .ret ⟨rfl, rfl⟩
    refine this.bind fun u v e => ?_
    obtain ⟨rfl, e⟩ := e
    obtain ⟨_ | _, m'⟩ := u
    · cases e; exact .ret ⟨rfl, h⟩
    obtain ⟨⟨c', e1, e2⟩, -, h2, h3⟩ := h
    cases e1
    refine .ret ⟨rfl, ⟨c, rfl, e2⟩, rfl, (congrArg (· + 1) h2).trans e.1.symm, fun j => Eq.trans ?_ (e.2 j).symm⟩
    dsimp only at h2 h3 ⊢
    by_cases d : j = m.next
    · subst d; simp only [h2, update_self, Option.map_some]
    · simp only [h2, update_of_ne d, h3]
  | «open» ℓ r τ =>
    refine served_note h _ _ fun y e => ?_
    dsimp only; split; · exact served_refuse h e (by rfl) _
    split; · exact served_refuse h e (by rfl) _
    split; · exact served_refuse h e (by rfl) _
    exact served_pass h e (by rfl) (fun _ => by rfl) (weak (twin_onRun p ℓ m fun r => party_open _ r ..))
  | commit ℓ =>
    exact served_note h _ _ fun y e => .draw _ fun _ => served_pass h e (by rfl) (fun _ => by rfl)
      (.draw _ fun _ => .draw _ fun _ => weak (twin_onRun p ℓ m fun r => party_commit _ a r ..))
  | finish ℓ r =>
    refine served_note h _ _ fun y e => ?_
    split; · exact served_refuse h e (by rfl) _
    next ops _ =>
    have : Twin (Below.ans p) (fun u v => v.2 = u.2 ∧ Same m u.2 ∧ (u.1 = v.1 ∧ ¬ u.1.isOk ∨ ∃ w w', u.1 = .ok w ∧ v.1 = .ok w' ∧
        if y.p = p then Veiled (some w) (some w') else some w = some w')) (Nilas.host Y.P Y.I a (.finish ℓ ops) m)
        (Nilas.host Y.P Y.I a (.finish ℓ ops) m) := by
      refine (twin_onRun p ℓ m fun r => party_finish _ a r ops).bind fun u v w => ?_
      obtain ⟨rfl, s, -⟩ := w
      obtain ⟨_ | mm, m'⟩ := u
      · exact .ret ⟨rfl, s, .inl ⟨rfl, nofun⟩⟩
      have q : (m.runs ℓ).elim 0 (·.p) = y.p := by
        have := h.2.2.2 ℓ
        rw [e] at this
        obtain ⟨z, ez, ep⟩ := Option.map_eq_some_iff.1 this.symm
        exact (congrArg (Option.elim · 0 _) ez).trans ep
      dsimp only
      rw [q]
      refine (twin_signBy y.p mm).bind fun σ σ' w => .ret ⟨rfl, s, ?_⟩
      rcases σ with _ | σ <;> rcases σ' with _ | σ'
      · exact .inl ⟨rfl, nofun⟩
      · split_ifs at w <;> cases w
      · split_ifs at w <;> cases w
      · exact .inr ⟨σ, σ', rfl, rfl, w⟩
    refine this.bind fun ⟨u, m'⟩ ⟨v, _⟩ w => ?_
    dsimp only at w
    obtain ⟨rfl, s, ⟨rfl, n⟩ | ⟨w, w', rfl, rfl, d⟩⟩ := w
    · rcases u with k | _
      · exact .ret ⟨rfl, h.update s e (by rfl)⟩
      · exact absurd rfl n
    · obtain ⟨d1, d2⟩ := h.signed d
      exact .ret ⟨congrArg (fun b => some (Aeneas.Std.core.result.Result.Ok b)) d1, d2.update s e (by rfl)⟩
  | reveal ℓ n r ctx M =>
    refine served_note h _ _ fun y e => ?_
    dsimp only; split; · exact served_refuse h e (by rfl) _
    split; · exact served_refuse h e (by rfl) _
    refine served_pass h e (by rfl) (fun _ => by rfl) (weak (F := fun _ => True)
      ((twin_onRun p ℓ m fun r => party_reveal _ a r ..).bind fun u v w => .ret ⟨by rw [w.1], ?_, trivial⟩))
    dsimp only; split <;> exact w.2.1
  | answer ℓ n r =>
    refine served_note h _ _ fun y e => ?_
    dsimp only; split; · exact served_refuse h e (by rfl) _
    exact served_pass h e (by rfl) (fun _ => by split <;> rfl) (weak (twin_onRun p ℓ m fun r => party_answer _ a r ..))
  | other q ctx M =>
    have : Twin (Below.ans p) (fun u v => u.2 = m ∧ v.2 = m ∧ if q = p then Veiled u.1 v.1 else u.1 = v.1)
        (Nilas.host Y.P Y.I a (.other q (Rust.bytes ctx.val) (Rust.bytes M.val)) m)
        (Nilas.host Y.P Y.I a (.other q (Rust.bytes ctx.val) (Rust.bytes M.val)) m) := by
      have none : if q = p then Veiled none none else (none : Option Bytes) = none := by split_ifs <;> rfl
      simp only [Nilas.host]
      cases m.keys[q]?
      swap
      · exact Twin.ite ((twin_signBy q _).map fun _ _ w => ⟨rfl, rfl, w⟩) (.ret ⟨rfl, rfl, none⟩)
      · exact Twin.ret ⟨rfl, rfl, none⟩
    refine this.bind fun ⟨u, _⟩ ⟨v, _⟩ w => ?_
    dsimp only at w
    obtain ⟨rfl, rfl, d⟩ := w
    rcases u with _ | u <;> rcases v with _ | v
    · exact .ret ⟨rfl, h⟩
    · split_ifs at d <;> cases d
    · split_ifs at d <;> cases d
    · exact .ret ⟨congrArg some (h.signed d).1, (h.signed d).2⟩
  | corrupt q =>
    obtain ⟨⟨c', e1, e2⟩, -, h2, h3⟩ := id h
    cases e1
    show Twin _ _ (Prog.bind (Nilas.Layers.eufHost Y.P Y.I p a (.corrupt q) m) _)
      (Prog.bind (Nilas.Layers.eufHost Y.P Y.I p a (.corrupt q) m) _)
    simp only [Nilas.Layers.eufHost, Nilas.host]
    split_ifs with d
    · exact .ret ⟨rfl, h⟩
    split
    · exact .draw _ fun ds => .ret ⟨by dsimp only; rw [coinsOf_near d e2], ⟨c, rfl, e2⟩, rfl, h2, fun j =>
        Eq.trans (by simp only [Notes.showing, Option.map_map]; rfl) (h3 j)⟩
    · exact .ret ⟨rfl, h⟩

/-! ## The forger -/
/-- The answers to a forger, and to a forger with private points. -/
def Asked.ans : (x : Bytes ⊕ Bytes) → Two (fun _ => Out) (fun _ => Option Bytes) x → Two (fun _ => Out) (fun _ => Option Bytes) x → Prop
  | .inl _ => Eq | .inr _ => Veiled
def Inner.ans {Z : Type} {V : Z → Type} : (x : (Bytes ⊕ Bytes) ⊕ Z) → Two (Two (fun _ => Out) fun _ => Option Bytes) V x →
    Two (Two (fun _ => Out) fun _ => Option Bytes) V x → Prop
  | .inl x => Asked.ans x | .inr _ => Eq
theorem twin_toEuf_of (n p : ℕ) (B : Nilas.Adversary Y.P Y.I)
    (hB : ∀ a i (m : Nilas.State Y.P Y.I), m.next = 0 → (∀ j, m.runs j = none) →
      Twin (Below.ans (Y := Y) p) (fun r r' => r.1 = r'.1) ((B i).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
        ((B i).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)) (pk : Bytes) :
    Twin Asked.ans Eq (Nilas.toEuf Y.P Y.I n p B pk) (Nilas.toEuf Y.P Y.I n p B pk) := by
  have onH {α : Type} (c : Common.P α) : Twin (Inner.ans (V := Nilas.Point.Ans (IK := Bytes) (b := Y.P.b))) Eq
      (c.via fun y => call (.inl (.inl y))) (c.via fun y => call (.inl (.inl y))) :=
    (Twin.refl c).via fun y => Twin.one (A := Inner.ans) (.inl (.inl y))
  have keeps : ∀ x T T', T = T' → Twin Asked.ans (fun r r' => Inner.ans x r.1 r'.1 ∧ r.2 = r'.2)
      (Common.keeps (Nilas.Point.law (IK := Bytes) (b := Y.P.b)) x T) (Common.keeps Nilas.Point.law x T') := by
    rintro (x | z) T _ rfl
    · exact (Twin.one x).map fun _ _ e => ⟨e, rfl⟩
    · rw [Common.keeps]; split
      exacts [.ret ⟨rfl, rfl⟩, .draw _ fun _ => .ret ⟨rfl, rfl⟩]
  refine (Twin.serve (E := Eq) ?_ keeps _ _ rfl).map fun _ _ e => e.1
  refine .draw _ fun a => ?_
  show Twin _ _ (each n _ >>= _) (each n _ >>= _)
  refine Twin.bind (E := Eq) ?_ fun made _ e => ?_
  · induction n with
    | zero => exact .ret rfl
    | succ n ih => exact (onH _).bind fun _ _ e => ih.bind fun _ _ e' => .ret (by rw [e, e'])
  subst e
  refine Twin.bind (E := fun r r' => r.1 = r'.1) (Twin.via (A := Below.ans p) ?_ ?_) fun r r' e => ?_
  · exact hB a _ _ rfl fun _ => rfl
  · rintro (x | ⟨q, m⟩)
    · cases x <;> exact .ask _ fun _ _ e => .ret e
    · simp only [Nilas.byOracle, Below.ans]
      split_ifs
      · exact Twin.one (A := Inner.ans) (.inl (.inr m))
      · split
        exacts [onH _, .ret rfl]
  · obtain ⟨o, _⟩ := r
    obtain ⟨_, _⟩ := r'
    cases e
    exact .ask _ fun v v' (w : v = v') => w ▸ .ret rfl

theorem coinsUnseen_of (n p : ℕ) (B : Nilas.Adversary Y.P Y.I)
    (hB : ∀ a i (m : Nilas.State Y.P Y.I), m.next = 0 → (∀ j, m.runs j = none) →
      Twin (Below.ans (Y := Y) p) (fun r r' => r.1 = r'.1) ((B i).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
        ((B i).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)) (E : Env Bytes fun _ => Out) :
    Y.I.euf E (Nilas.toEuf Y.P Y.I n p B) = Y.bare.euf E (blind (Nilas.toEuf Y.P Y.I n p B)) := by
  refine congrArg E.Pr (congrArg _ (funext fun k => Twin.eq ?_))
  rw [blind, serve_via]
  refine (Twin.serve (J := fun l l' => l.map Prod.fst = l'.map Prod.fst) (twin_toEuf_of n p B hB k.1) ?_ _ _ rfl).bind ?_
  · rintro (y | m) l l' j
    · exact .ask y fun _ _ e => .ret ⟨e, j⟩
    · refine .draw _ fun rnd => ?_
      obtain ⟨pk, seed, _ | sk, lasting⟩ := k
      · exact .ret ⟨rfl, congrArg (m :: ·) j⟩
      · show Twin _ _ (Prog.bind (Prog.bind (Y.K.sign sk m rnd) _) _)
          (Prog.bind (Prog.bind (Prog.bind (Y.K.sign sk m rnd) _) _) _)
        rw [Law.bind_assoc, Law.bind_assoc, Law.bind_assoc]
        refine (Twin.refl _).bind fun σ _ e => .ret ⟨?_, congrArg (m :: ·) j⟩
        subst e
        cases σ
        · rfl
        · simp [Asked.ans, Veiled]
  · rintro ⟨⟨m, s⟩, l⟩ ⟨_, l'⟩ ⟨rfl, j⟩
    exact (Twin.refl _).bind fun _ _ e => .ret (by dsimp only at j; rw [e, j])

theorem coinsUnseen : CoinsUnseen := fun Y mat n p A E => by
  refine coinsUnseen_of n p _ (fun a i m h0 h1 => ?_) E
  simp only [toModel, serve_map, serve_serve_pair]
  refine Twin.map (Twin.map (E' := fun r r' => r.1.1 = r'.1.1) (Twin.serve (J := Near p) (Twin.refl _) ?_ _ _
    ⟨⟨_, rfl, rfl⟩, rfl, h0.symm, fun j => by rw [h1 j]; rfl⟩) fun _ _ e => e.1) fun _ _ e => by dsimp only; rw [e]
  rintro x ⟨t, m⟩ ⟨t', m'⟩ j
  obtain ⟨⟨c, e1, -⟩, e2, -⟩ := id j
  cases e1; cases e2
  exact (served_relay x j).map fun _ _ e => e
end Refine.Nilas.Code
