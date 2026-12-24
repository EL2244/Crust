import Ogive.Proof.Pairs.KeepFlagsLive
/-! # Flags at a party of B: the dead places, the fill and the start -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ ℓ' : Trace slots Γ}
  {σ : State slots Γ} {t₀ t : Shadow (.pairs slots) Γ} {O : Hd slots Γ → Prop}
  {d d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} {coin : Fin 2 → Key} {lv : List Bool}
/-- The single reads of the party i under d: pads below the depth N, covers below the depth N', and the fill if F holds. -/
def Reads (i : Γ.Party) (d : Hash) (N N' : ℕ) (F : Prop) : Hd slots Γ → Prop
  | .bod _ S d' e p _ => S p = i ∧ d' = d ∧ e.size < N | .slo _ S d' (.inr e) _ p _ => S p = i ∧ d' = d ∧ e.size < N'
  | .str _ _ (.fill d' i' _) => d' = d ∧ i' = i ∧ F | _ => False
theorem Reads.mono {i N N' M M' F F'} {y : Hd slots Γ} (h : Reads i d N N' F y) (b : N ≤ M) (b' : N' ≤ M') (f : F → F') : Reads i d M M' F' y := by
  rcases y with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ <;> try exact h
  exacts [⟨h.1, h.2.1, f h.2.2⟩, ⟨h.1, h.2.1, h.2.2.trans_le b⟩, ⟨h.1, h.2.1, h.2.2.trans_le b'⟩]
/-- Earlier single reads of the party under d lie below the depth N. -/
def Earlier (ℓ : Trace slots Γ) (i : Γ.Party) (d : Hash) (N : ℕ) : Prop := (∀ pid S e p x, .once (.bod pid S d e p x) ∈ ℓ → S p = i → e.size < N) ∧
  ∀ pid S e k p x, .once (.slo pid S d (.inr e) k p x) ∈ ℓ → S p = i → e.size < N
theorem Earlier.mono {i N M} (h : Earlier ℓ i d N) (b : N ≤ M) : Earlier ℓ i d M :=
  ⟨fun _ _ _ _ _ m e => (h.1 _ _ _ _ _ m e).trans_le b, fun _ _ _ _ _ _ m e => (h.2 _ _ _ _ _ _ m e).trans_le b⟩
/-- At a dead place the chain value is shut. -/
theorem Chained.dead {k c node sym gone} (h : Chained a s rest g v ℓ d₁ r l lv k c node sym gone) (L : Lives a s rest g v d₁ r l lv) (b : k < l.length)
    (n : ¬ (c.coin = trueCoin g v d₁ r ∧ k < lv.length)) : ∃ e, node = some e := by
  cases node with
  | some e => exact ⟨e, rfl⟩
  | none =>
    obtain ⟨h₁, -, h₃⟩ := h.open rfl
    have q : lv.length ≤ k := Nat.le_of_not_lt fun q => n ⟨h₁, q⟩
    have := L.size.1
    exact (h₃ _ (by omega) (L.last (q.trans_lt b))).elim
theorem Chained.bury {k c e sym gone f} {z : Kept} (h : Chained a s rest g v ℓ d₁ r l lv k c (some e) sym gone) (p : (pickAt a s rest g d₁ r l c.coin k).isSome)
    (home : Has ℓ (.home c.d r.pid r.S)) (step : Has ℓ (.step c.d e k)) (made : .make (.ch r.pid r.S c.d e) ∈ ℓ) :
    Chained a s rest g v ℓ d₁ r l lv (k + 1) c (some (.next e f k)) (update sym k (some (.inr e))) (update gone k (some z)) := by
  obtain ⟨-, o₂, o₃⟩ := h.shut e rfl
  refine ⟨h.piece, nofun, fun n m => ?_, fun j x m => ?_, fun j x m => ?_⟩
  · cases m; exact ⟨⟨home, step, made⟩, o₂.next p f, fun q => (o₃ q).trans k.le_succ⟩
  · obtain ⟨q, m⟩ := h.kept j x m
    rw [update_of_ne q.ne]; exact ⟨q.trans k.lt_succ_self, m⟩
  · by_cases q : j = k
    · subst q; exact ⟨j.lt_succ_self, .inr e, update_self .., home, step, made⟩
    · simp only [update_of_ne q] at m ⊢
      exact ⟨(h.gone j x m).1.trans k.lt_succ_self, (h.gone j x m).2⟩
theorem Trail.dead (I : Inv a s rest g v ℓ₀ σ t₀) {p x w ps n N m F} {R : Run} (e : groupOf p = hidden Γ)
    (cv : Covers (pickAt a s rest g d₁ r l coin) n ps N) (late : ∀ y ∈ ps, ¬ (coin = trueCoin g v d₁ r ∧ y.1 < lv.length))
    (seats : ∀ y ∈ ps, Has ℓ (.seat y.2.1.pid r.S)) (old : Earlier ℓ₀ (r.S p) d (R.node.elim 0 Node.size))
    (h : Trail a s rest g v ℓ₀ σ t₀ (Reads (r.S p) d (R.node.elim 0 Node.size) (R.node.elim 0 Node.size) F) ℓ t)
    (G : Ground a s rest g v ℓ d d₁ r l coin lv) (hd : R.c.d = d) (hc : R.c.coin = coin) (ch : Chained a s rest g v ℓ d₁ r l lv n R.c R.node R.sym R.gone) :
    Firm a s g v (Sym.dead r.pid r.S p x w ps m R t) ℓ fun z ℓ' =>
      Trail a s rest g v ℓ₀ σ t₀ (Reads (r.S p) d (z.1.node.elim 0 Node.size) (z.1.node.elim 0 Node.size) F) ℓ' z.2 ∧ ℓ ⊆ ℓ' ∧ z.1.c = R.c ∧
      Chained a s rest g v ℓ' d₁ r l lv N R.c z.1.node z.1.sym z.1.gone ∧ ∀ e, R.node = some e → ∃ e', z.1.node = some e' ∧ e.size ≤ e'.size := by
  induction cv generalizing m R t ℓ with
  | nil b z => exact ⟨h, List.Subset.refl _, rfl, ch.skip b (hc ▸ z), fun e k => ⟨e, k, le_rfl⟩⟩
  | @cons n y ps N b z q cv ih =>
    subst hd hc
    replace ch := ch.skip b z
    obtain ⟨c, nd⟩ := ch.dead G.lives (pick_lt q) (late y List.mem_cons_self)
    have seat := seats y List.mem_cons_self
    rw [nd] at ch h old
    simp only [Option.elim_some] at h old
    obtain ⟨o₁, o₂, -⟩ := ch.shut c rfl
    rw [Sym.dead, nd]
    dsimp only [Option.getD_some]
    refine tri_codeBind.2 <| h.check rfl fun _ h₁ i₁ => tri_codeBind.2 <| h₁.op (.make ..) trivial ⟨nofun, o₁.mono i₁, trivial⟩ fun _ h₂ i₂ m₂ =>
      tri_codeBind.2 <| h₂.step I (G.coined.mono fun _ m => i₂ (i₁ m)) q o₂ fun ℓ₃ h₃ i₃ m₃ => ?_
    have i : ℓ ⊆ ℓ₃ := fun _ m => i₃ (i₂ (i₁ m))
    replace m₂ := i₃ m₂
    refine tri_codeBind.2 <| h₃.op (.look _) trivial ⟨trivial, fun y j => ?_, trivial⟩ fun _ h₄ i₄ _ => tri_codeBind.2 <|
      h₄.op (.look _) trivial ⟨trivial, fun y j => ?_, trivial⟩ fun ℓ₅ h₅ i₅ _ => ?_
    · simp only [Look.reads, List.mem_cons, List.not_mem_nil, or_false] at j
      rcases j with rfl | rfl <;> exact i seat
    · obtain rfl := List.mem_singleton.1 j; exact i₄ (i seat)
    have i' : ℓ₃ ⊆ ℓ₅ := fun _ m => i₅ (i₄ m)
    refine tri_codeBind.2 <| h₅.once (O' := Reads (r.S p) R.c.d (c.size + 1) c.size F) trivial ⟨i' (i G.home), i' m₂⟩
      (fun m => lt_irrefl _ (old.1 _ _ _ _ _ m rfl)) (fun m => lt_irrefl _ m.2.2) (fun _ k => k.mono c.size.le_succ le_rfl id) ⟨rfl, rfl, c.size.lt_succ_self⟩
      fun _ h₆ i₆ => tri_codeBind.2 <| h₆.via G.seated e fun key t₇ ℓ₇ h₇ i₇ => ?_
    have j : ℓ₃ ⊆ ℓ₇ := fun _ m => i₇ (i₆ (i' m))
    have next {R' : Run} {ℓ' f z} (h' : Trail a s rest g v ℓ₀ σ t₀ (Reads (r.S p) R.c.d (c.size + 1) (c.size + 1) F) ℓ' t₇) (j' : ℓ₃ ⊆ ℓ')
        (e₁ : R'.c = R.c) (e₂ : R'.node = some (.next c f y.1)) (e₃ : R'.sym = update R.sym y.1 (some (.inr c))) (e₄ : R'.gone = update R.gone y.1 (some z)) :
        Firm a s g v (Sym.dead r.pid r.S p x w ps (m + 1) R' t₇) ℓ' fun z ℓ'' =>
          Trail a s rest g v ℓ₀ σ t₀ (Reads (r.S p) R.c.d (z.1.node.elim 0 Node.size) (z.1.node.elim 0 Node.size) F) ℓ'' z.2 ∧ ℓ ⊆ ℓ'' ∧ z.1.c = R.c ∧
          Chained a s rest g v ℓ'' d₁ r l lv N R.c z.1.node z.1.sym z.1.gone ∧ ∀ e, some c = some e → ∃ e', z.1.node = some e' ∧ e.size ≤ e'.size := by
      have k : ℓ ⊆ ℓ' := List.Subset.trans i j'
      refine (ih (m := m + 1) (R := R') (fun y k => late y (List.mem_cons_of_mem _ k)) (fun y o => k (seats y (List.mem_cons_of_mem _ o)))
        (by rw [e₂]; exact old.mono c.size.le_succ) (by rw [e₂]; exact h') (G.mono k) (by rw [e₁]) (by rw [e₁])
        (by rw [e₁, e₂, e₃, e₄]; exact (ch.mono k).bury (by rw [q]; rfl) (k G.home) (j' m₃) (j' m₂))).mono fun z ℓ'' o => ?_
      obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := o
      obtain ⟨e', o₅, o₆⟩ := o₅ _ e₂
      exact ⟨o₁, List.Subset.trans k o₂, o₃.trans e₁, e₁ ▸ o₄, fun _ u => by cases u; exact ⟨e', o₅, c.size.le_succ.trans o₆⟩⟩
    refine tri_ite.2 ⟨fun _ => tri_codeBind.2 ?_, fun _ => next (h₇.weaken fun _ k => k.mono le_rfl c.size.le_succ id) j rfl rfl rfl rfl⟩
    exact h₇.once (y := .slo _ _ _ (.inr _) _ _ _) trivial ⟨j (i G.home), j m₃, j m₂⟩ (fun m => lt_irrefl _ (old.2 _ _ _ _ _ _ m rfl))
      (fun m => lt_irrefl _ m.2.2) (fun _ k => k.mono le_rfl c.size.le_succ id) ⟨rfl, rfl, c.size.lt_succ_self⟩
      fun _ h₈ i₈ => next h₈ (List.Subset.trans j i₈) rfl rfl rfl rfl
namespace Trail
variable {pid : Hash} {S : Seats slots Γ} {p : Fin 4} {x : Key}
theorem fillOf {w n P} (sol : Solves g v) (b : groupOf p = hidden Γ) (h : Trail a s rest g v ℓ₀ σ t₀ (fun _ => False) ℓ t) (seat : Has ℓ (.seat pid S))
    (old : .once (.str pid S (.fill d (S p) x)) ∉ ℓ₀) (k : ∀ y ℓ', Trail a s rest g v ℓ₀ σ t₀ (Reads (S p) d 0 0 (w ≠ 0)) ℓ' t → ℓ ⊆ ℓ' →
      eval g (filled pid S p x d n w) = y → P (y, t) ℓ') : Firm a s g v (Sym.fillOf pid S p x w d n t) ℓ P :=
  tri_ite.2 ⟨fun e => k _ _ (h.weaken nofun) (List.Subset.refl _) (by rw [filled, if_pos e]; rfl), fun e => tri_codeMap.2 <|
    h.once (y := .str _ _ (.fill ..)) trivial seat old id nofun ⟨rfl, rfl, e⟩ fun _ h' i => k _ _ h' i (by rw [filled, if_neg e, eval_map, b, ← sol.str])⟩
theorem seats (I : Inv a s rest g v ℓ₀ σ t₀) {ps : List Place} (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) (w : ∀ y ∈ ps, Pooled g ℓ y.2.1.pid S) :
    Firm a s g v ((ps.forM fun y => mark (.seat y.2.1.pid S)) t) ℓ fun z ℓ' =>
      Trail a s rest g v ℓ₀ σ t₀ O ℓ' z.2 ∧ ℓ ⊆ ℓ' ∧ ∀ y ∈ ps, Has ℓ' (.seat y.2.1.pid S) := by
  induction ps generalizing ℓ with
  | nil => exact ⟨h, List.Subset.refl _, nofun⟩
  | cons y ps ih =>
    refine tri_codeBind.2 <| h.seat I (w y List.mem_cons_self) fun _ h₁ i₁ m₁ =>
      (ih h₁ fun z m => (w z (List.mem_cons_of_mem _ m)).mono i₁).mono fun _ _ k => ⟨k.1, List.Subset.trans i₁ k.2.1, fun z m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [k.2.1 m₁, k.2.2 z m]
theorem hash' {z : Point slots Γ} {P} (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t)
    (k : ∀ y t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' → Heard ℓ' z → g (onH z) = y → P (y, t') ℓ') : Firm a s g v (Sym.run (H z) t) ℓ P :=
  h.hash fun _ _ h' i m => k _ _ _ h' i m rfl
theorem run' {α : Type} {q : Pairs.Code slots Γ α} {P} (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) (n : NoDraw q) (o : Only Askable q)
    (k : ∀ y t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' → eval g q = y → P (y, t') ℓ') : Firm a s g v (Sym.run q t) ℓ P :=
  h.run n o fun _ _ h' i _ => k _ _ _ h' i rfl
/-- The first request of a list that has opened. -/
theorem enterB (I : Inv a s rest g v ℓ₀ σ t₀) {node} {P : Option (Option (Key × Key) × Chain × Option Node) × Shadow (.pairs slots) Γ → Trace slots Γ → Prop} {sym gone}
    (h : Trail a s rest g v ℓ₀ σ t₀ O ℓ t) (L : Listing a s rest g ℓ d₁ r l) (home : Has ℓ (.home d₁ r.pid r.S)) (o : Has ℓ (.opened d₁))
    (e : groupOf p = hidden Γ) (empty : ∀ k, gone k = none) (no : ∀ t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → P (none, t') ℓ')
    (k : ∀ f c node' t' ℓ', Trail a s rest g v ℓ₀ σ t₀ O ℓ' t' → ℓ ⊆ ℓ' → Coined a s rest g ℓ' c.d d₁ r l c.coin → Has ℓ' (.home c.d r.pid r.S) →
      c.done = 0 → node'.elim 0 Node.size = 0 → Chained a s rest g v ℓ' d₁ r l lv 0 c node' sym gone → P (some (f, c, node'), t') ℓ') :
    Firm a s g v ((Sym.enterB r.pid r.S p x d₁ node none (some coin)).run t) ℓ P := by
  rw [Sym.enterB]
  refine tri_liftBind.2 <| h.pieceOf home o fun _ h₁ i₁ => tri_test.2 ⟨fun _ => no _ _ h₁, fun q => tri_lift.2 <| tri_codeBind.2 <| h₁.hash' fun (d : Hash) _ _ h₂ i₂ m₂ ed =>
    tri_codeBind.2 <| h₂.run' (noDraw_coinOf _ _ _ _) (wide_askable.coinOf (askable_other L.pool.1) _) fun κ _ ℓ₃ h₃ i₃ ef => ?_⟩
  have i : ℓ ⊆ ℓ₃ := fun _ m => i₃ (i₂ (i₁ m))
  have c : Coined a s rest g ℓ₃ d d₁ r l coin := ⟨L.mono i, i₃ m₂, ed⟩
  have seat := h₃.clean.sound.seat_of_home (i home)
  replace ef : κ = pieceA g d₁ r := by rw [← ef, pieceA]
  refine tri_codeBind.2 <| h₃.home I c seat fun _ h₄ i₄ m₄ => tri_codeBind.2 <| h₄.side I (c.mono i₄) (by rw [← ef]) fun _ h₅ i₅ m₅ => tri_codeBind.2 <|
    h₅.get (y := .str _ _ (.mate ..)) trivial (i₅ (i₄ seat)) trivial fun _ h₆ i₆ => tri_codeBind.2 <| h₆.via L.pool.1 e fun _ t₇ ℓ₇ h₇ i₇ => ?_
  have j : ℓ₃ ⊆ ℓ₇ := fun _ m => i₇ (i₆ (i₅ (i₄ m)))
  replace m₄ := i₇ (i₆ (i₅ m₄))
  replace m₅ := i₇ (i₆ m₅)
  have kept (c : Chain) (z : ∀ k, c.kept k = none) {Q : ℕ → Kept → Prop} : ∀ k y, c.kept k = some y → Q k y := fun k y m => by rw [z] at m; cases m
  have gone' {Q : ℕ → Kept → Prop} : ∀ k y, gone k = some y → Q k y := fun k y m => by rw [empty] at m; cases m
  refine tri_ite.2 ⟨fun fit => ?_, fun fit => ?_⟩
  · rw [fit] at m₅
    replace fit : coin (hidden Γ + 1) = pieceA g d₁ r := (of_decide_eq_true fit).trans ef
    refine tri_codeBind.2 <| h₇.get (y := .str _ _ (.mate ..)) trivial (j seat) trivial fun _ h₈ i₈ => tri_codeBind.2 <|
      h₈.get (y := .str _ _ (.mate ..)) trivial (i₈ (j seat)) trivial fun _ h₉ i₉ => tri_codeBind.2 <|
      h₉.pairOf (u := .start d) (i₉ (i₈ m₄)) (fun _ => .inr (.inr (i₉ (i₈ m₅)))) fun _ h' i' => tri_codeBind.2 <| h'.hash fun _ ℓ'' h'' i'' m'' => ?_
    have u : ℓ₇ ⊆ ℓ'' := fun _ m => i'' (i' (i₉ (i₈ m)))
    refine k _ ⟨coin, d, _, 0, fun _ => none⟩ none _ _ h'' (fun _ m => u (j (i m))) (c.mono fun _ m => u (j m)) (u m₄) rfl rfl
      ⟨q, fun _ => ⟨?_, by rw [picked_self]; exact .first m'' rfl, nofun⟩, nofun, kept _ fun _ => rfl, gone'⟩
    exact (coinWith_self coin).symm.trans (congrArg₂ _ fit q)
  · rw [Bool.eq_false_iff.2 fit] at m₅
    replace fit : coin (hidden Γ + 1) ≠ pieceA g d₁ r := fun z => fit (decide_eq_true (z.trans ef.symm))
    refine k _ ⟨coin, d, 0, 0, fun _ => none⟩ (some .first) _ _ h₇ (fun _ m => j (i m)) (c.mono j) m₄ rfl rfl
      ⟨q, nofun, fun _ u => ?_, kept _ fun _ => rfl, gone'⟩
    cases u
    exact ⟨⟨m₄, m₅⟩, at_first, fun z => (fit ((congrFun z _).trans (coinWith_other ..))).elim⟩
end Trail
end Ogive.Pairs.Sym
