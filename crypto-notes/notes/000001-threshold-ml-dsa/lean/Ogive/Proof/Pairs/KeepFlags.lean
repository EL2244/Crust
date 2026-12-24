import Ogive.Proof.Pairs.KeepFlagsEnter
import Ogive.Proof.Pairs.KeepCallBase
/-! # Flags at a party of B -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ ℓ' : Trace slots Γ}
  {σ : State slots Γ} {t₀ t : Shadow (.pairs slots) Γ} {σ₀ : Pairs.State slots Γ}
  {d d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} {coin : Fin 2 → Key} {lv : List Bool}
/-- Both loops, with their values. -/
theorem Trail.loops (sol : Solves g v) (I : Inv a s rest g v ℓ₀ σ t₀) {p x w n N F} {ps : List Place} {R : Run} (e : groupOf p = hidden Γ) (c : Prop) [Decidable c]
    (hc : c ↔ R.c.coin = trueCoin g v d₁ r) (cv : Covers (pickAt a s rest g d₁ r l R.c.coin) n ps N) (seats : ∀ y ∈ ps, Has ℓ (.seat y.2.1.pid r.S))
    (old : Earlier ℓ₀ (r.S p) R.c.d (R.node.elim 0 Node.size)) (h : Trail a s rest g v ℓ₀ σ t₀ (Reads (r.S p) R.c.d 0 0 F) ℓ t)
    (G : Ground a s rest g v ℓ R.c.d d₁ r l R.c.coin lv) (ch : Chained a s rest g v ℓ d₁ r l lv n R.c R.node R.sym R.gone) {P}
    (k : ∀ (R' : Run) t' ℓ', Trail a s rest g v ℓ₀ σ t₀ (Reads (r.S p) R.c.d (R'.node.elim 0 Node.size) (R'.node.elim 0 Node.size) F) ℓ' t' → ℓ ⊆ ℓ' →
      R'.c.d = R.c.d → R'.c.coin = R.c.coin → Chained a s rest g v ℓ' d₁ r l lv N R'.c R'.node R'.sym R'.gone →
      (∀ e, R.node = some e → ∃ e', R'.node = some e' ∧ e.size ≤ e'.size) →
      eval g (bodies r.pid r.S p x w (fun y => tested r.S a.2 (piecesOf Γ s rest) (groupOf p) y.2.1 y.2.2.c) ps 0 R.used R.out (R.read v r.pid r.S)) =
        (R'.out, R'.read v r.pid r.S) → P (R', t') ℓ') :
    Firm a s g v (Sym.alive a.2 rest r.pid r.S p x w lv (ps.filter fun y => c ∧ y.1 < lv.length) 0 R t) ℓ fun z ℓ' =>
      Firm a s g v (Sym.dead r.pid r.S p x w (ps.drop (ps.filter fun y => c ∧ y.1 < lv.length).length) (ps.filter fun y => c ∧ y.1 < lv.length).length z.1 z.2) ℓ' P := by
  obtain ⟨h₁, h₂, M, h₃, h₄⟩ := cv.split c lv.length
  have live : ∀ y ∈ ps.filter fun y => c ∧ y.1 < lv.length, R.c.coin = trueCoin g v d₁ r ∧ y.1 < lv.length := fun y m =>
    (of_decide_eq_true (List.mem_filter.1 m).2).imp_left hc.1
  generalize (ps.filter fun y => c ∧ y.1 < lv.length) = l₁ at h₁ h₂ h₃ h₄ live ⊢
  have sub : ∀ y ∈ ps.drop l₁.length, y ∈ ps := fun _ => List.mem_of_mem_drop
  generalize ps.drop l₁.length = l₂ at h₁ h₂ h₄ sub ⊢
  have how (y : Place) (q : pickAt a s rest g d₁ r l R.c.coin y.1 = some y.2) : eval g (tested r.S a.2 (piecesOf Γ s rest) (groupOf p) y.2.1 y.2.2.c) =
      ((Look.flag y.2.1.pid r.S y.2.1.j y.2.2.c).view a.2 s v, (Look.resp y.2.1.pid r.S y.2.1.j y.2.2.c).view a.2 s v) := by
    rw [e]; exact sol.tested a.2 s r.S _ (update_self ..) (G.taken q).1 _
  have w₀ := reach_noCommit (slots := slots) r.S
  have e₀ : ∀ z, answers a.2 s g v (.pub z) = g z := fun _ => rfl
  refine ((h.alive I e h₃ live G rfl rfl ch).add (Tri.exact ((w₀.alive e₀ ..).1 t))).mono ?_
  rintro ⟨R₁, t₁⟩ ℓ₁ ⟨⟨k₁, i₁, d₁', c₁, ch₁, s₁, n₁⟩, v₁, u₁⟩
  dsimp only at k₁ d₁' c₁ ch₁ s₁ n₁
  have val₁ := (sol.agrees a.2 s).alive rest r.pid r.S x w t e lv (fun y => tested r.S a.2 (piecesOf Γ s rest) (groupOf p) y.2.1 y.2.2.c) (fun _ _ _ => sol _) l₁ 0 R
    (fun y m => by
      have q := (h₃.mem y m).2.2
      have f := G.lives.flag y.1 (live y m).2
      rw [← (live y m).1, q, Option.elim_some, flagB] at f
      rw [how y q]; exact ⟨by simp only [f], fun _ => by simp only [answers]⟩)
    fun q m => k₁.clean.sound.check (u₁ ▸ List.mem_append_left _ m)
  rw [← v₁] at val₁
  dsimp only at val₁
  have late : ∀ y ∈ l₂, ¬ (R.c.coin = trueCoin g v d₁ r ∧ y.1 < lv.length) := fun y m q => h₂ y m (q.imp_left hc.2)
  refine ((Trail.dead I e h₄ late (fun y m => i₁ (seats y (sub y m))) (old.mono s₁) (k₁.weaken fun _ o => o.mono (Nat.zero_le _) (Nat.zero_le _) id)
    (G.mono i₁) d₁' c₁ ch₁).add (Tri.exact ((w₀.dead e₀ ..).1 t₁))).mono ?_
  rintro ⟨R₂, t₂⟩ ℓ₂ ⟨⟨k₂, i₂, c₂, ch₂, n₂⟩, v₂, -⟩
  dsimp only at k₂ c₂ ch₂ n₂
  have val₂ := (sol.agrees a.2 s).dead r.pid r.S x w t₁ e sol (fun _ => rfl) (fun y => tested r.S a.2 (piecesOf Γ s rest) (groupOf p) y.2.1 y.2.2.c) l₂ l₁.length R₁
    (fun y m => how y (h₄.mem y m).2.2)
    (fun y m => Option.eq_none_iff_forall_ne_some.2 fun z q => by have := (ch₁.kept _ z q).1; have := (h₄.mem y m).1; omega) fun q => by
      cases h₄ with
      | nil => exact (q rfl).elim
      | cons b z o _ =>
        obtain ⟨_, n⟩ := (ch₁.skip b (c₁ ▸ z)).dead G.lives (pick_lt o) (c₁ ▸ late _ List.mem_cons_self)
        rw [n]; rfl
  rw [← v₂] at val₂
  dsimp only at val₂
  refine k R₂ t₂ ℓ₂ k₂ (List.Subset.trans i₁ i₂) (c₂ ▸ d₁') (c₂ ▸ c₁) (c₂ ▸ ch₂) (fun e q => n₂ e (n₁ e q)) ?_
  rw [h₁, eval_bodies_append, val₁.1, ← val₁.2.1, Nat.zero_add]
  exact val₂.1
theorem acts_one {A : Keeper slots Γ → Act slots Γ → Prop} {k k' : Keeper slots Γ} (m : Act slots Γ) (o : m.Ok k) (e : k' = k.act m) (h : A k m) : Acts A k k' :=
  e ▸ .one o h
theorem slots_of {w : ℕ} (h : (Form.pairs slots).Slots w) (n : w ≠ 0) : slots = true := by
  cases slots
  exacts [(n h).elim, rfl]
theorem flagsB_ends (sol : Solves g v) (G : Good a s g v σ₀ (σ, t) ℓ) (cl : Clean ℓ g v) (key : σ.key = some rest) {i} (b : InB i) (d₁ start n told) :
    Firm a s g v (flagsB false a.2 (sumOf a s rest) rest i (σ.keepers i) (σ.live d₁) d₁ start n told t) ℓ
      (Ends a s g v σ₀ σ i (eval g (flags a.2 (vector a.2 (piecesOf Γ s rest)) (piecesOf Γ s rest) (σ₀.keepers i) d₁ start n told))) := by
  have I := G.inv rest key
  have k₀ : σ₀.keepers i = (σ.keepers i).map (After.read v) := by rw [G.read]; rfl
  have u : vector a.2 (piecesOf Γ s rest) = sumOf a s rest := by
    rw [vector, sumOf, ← image_add, piecesOf]
    generalize hidden Γ = c
    fin_cases c <;> simp [Fin.sum_univ_two, add_comm]
  rw [u]
  have shut {ℓ' t'} (h : Trail a s rest g v ℓ σ t (fun _ => False) ℓ' t') (z : ∀ L P, (σ.keepers i).lists d₁ = some L → (σ.keepers i).pools L.pid = some P →
      InTurn slots L L.more.chain start n → eval g (enter L.pid P.S P.p (P.more.string.getD 0) d₁ (L.more.read v).chain told).run = none) :
      Ends a s g v σ₀ σ i (eval g (flags a.2 (sumOf a s rest) (piecesOf Γ s rest) (σ₀.keepers i) d₁ start n told)) ((none, (σ.keepers i).setList d₁ none), t') ℓ' := by
    refine ⟨?_, h.good G cl key (.one (m := .shut d₁) trivial trivial) nofun rfl⟩
    rw [k₀, eval_flags_none, map_shut]
    intro L P e e' q
    obtain ⟨L', e₁, rfl⟩ := Option.map_eq_some_iff.1 e
    refine z L' P e₁ e' ⟨q.1.trans ?_, q.2⟩
    rw [After.read_eq]; cases L'.more.chain <;> rfl
  have h₀ : Trail a s rest g v ℓ σ t (fun _ => False) ℓ t := .start cl G.table
  refine tri_orElse.2 (tri_need.2 ⟨fun e => shut h₀ fun _ _ e' => (by rw [e] at e'; cases e'), fun L e => tri_need.2
    ⟨fun e' => shut h₀ fun _ _ e₁ e₂ => (by cases e.symm.trans e₁; rw [e'] at e₂; cases e₂), fun P e' => ?_⟩⟩)
  replace shut {ℓ' t'} h (z : InTurn slots L L.more.chain start n → eval g (enter L.pid P.S P.p (P.more.string.getD 0) d₁ (L.more.read v).chain told).run = none) :=
    shut (ℓ' := ℓ') (t' := t') h fun _ _ e₁ e₂ => by cases e.symm.trans e₁; cases e'.symm.trans e₂; exact z
  obtain ⟨r, j, K, h₁, mu, hw, h₂, h₃, -⟩ := I.lists.held i d₁ L e
  obtain ⟨pl, cp, -⟩ := I.pools.pool i _ P e'
  have eS : P.S = r.S := pl.unique cl (h₁ ▸ K.pool)
  have hp : groupOf P.p = hidden Γ := (seated_inB pl.1).1 (cp ▸ b)
  obtain ⟨-, -, -, home, -⟩ := I.lists.entry _ j
  rw [After.read_eq, h₂, h₃, h₁, eS] at shut
  have some₀ := fun z first c => eval_flags_some (g := g) (A := a.2) (u := sumOf a s rest) (s' := piecesOf Γ s rest) (k := σ₀.keepers i) (d₁ := d₁) (start := start)
    (n := n) (told := told) (L := L.map (After.read v)) (P := P) (first := first) (c := c) (by rw [k₀, map_lists, e]; rfl) (by rw [k₀]; exact e') z
  simp only [After.read_eq, h₂, h₃, h₁, eS] at some₀
  rw [eS] at cp
  rw [h₁, eS]
  generalize P.more.string.getD 0 = x at shut some₀ ⊢
  generalize P.p = p at shut some₀ cp hp ⊢
  refine tri_liftBind.2 <| tri_codeBind.2 <| h₀.check ⟨cp, cp ▸ seated_inB K.pool.1⟩ fun _ k₁ i₁ => k₁.seat I (K.pool.mono i₁) fun ℓ₂ k₂ i₂ seat => ?_
  rcases live : σ.live d₁ with _ | lv
  · have none₀ : L.more.chain = none := by
      rcases ec : L.more.chain with _ | c
      · rfl
      · obtain ⟨lv, q, -⟩ := (I.chains.chain i d₁ L c r e ec j).2.2.2 b
        rw [live] at q; cases q
    rcases told with _ | coin
    · exact shut k₂ fun _ => by rw [none₀]; rfl
    obtain ⟨q₁, q₂, -, q₃⟩ := I.lists.quiet d₁ live
    have old {y} (m : y ∈ ℓ₂) (n : ¬ Soft y) : y ∈ ℓ := by
      rcases k₂.new y m with m | m | ⟨_, _, m⟩
      exacts [m, (n m.1).elim, m.elim]
    refine tri_optionBind.2 <| tri_liftBind.2 <| tri_codeBind.2 <| k₂.op (.test _) trivial ⟨trivial, fun y m => ?_, fun u m _ _ _ _ o => ?_, fun m => q₁ (old m nofun), ?_⟩
      fun _ k₃ _ m₃ => ?_
    · simp only [Test.uses, Hd.pieces, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      exacts [seat, seat, ⟨group_inA_ne 0, k₂.sub home, .inl rfl⟩, ⟨group_inA_ne 1, k₂.sub home, .inl rfl⟩]
    · exact q₂ _ _ _ _ (cl.sound.made_of_unlock (old m nofun) o).2
    · have := q₃ _ j rfl
      simp only [AllListed, not_forall] at this
      obtain ⟨y, y₁, y₂⟩ := this
      exact ⟨y, y₁, fun m => let ⟨r', m⟩ := I.lists.listed _ _ (old m nofun); y₂ ⟨_, m, rfl, rfl⟩⟩
    have fails := k₃.clean.tests _ m₃
    refine k₃.check (decide_eq_false fails) fun _ k₄ _ => shut k₄ fun _ => ?_
    rw [none₀, Option.map_none, enter]
    simp only [eval_optionBind, eval_up, Option.bind_some, eval_test, hp, ← sol.keeps.piece]
    rw [if_neg (show ¬ coin (hidden Γ) = piece v r.pid r.S d₁ from fails)]; rfl
  refine tri_optionBind.2 <| tri_optionPure.2 <| tri_test.2 ⟨fun z => shut k₂ fun z' => (z z').elim, fun z => tri_optionBind.2 <|
    (k₂.begun sol I b e j live z hp (K.mono k₂.sub)).mono ?_⟩
  rintro ⟨_ | ⟨first, c, node⟩, t₃⟩ ℓ₃ ⟨k₃, B, val⟩
  · exact shut k₃ fun _ => val.symm
  obtain ⟨i₃, B⟩ := B first c node rfl
  obtain ⟨-, r', l', K', -, lives, placed⟩ := I.lists.live d₁ lv live
  obtain ⟨rfl, rfl⟩ := K.unique cl K'
  refine tri_lift.2 <| tri_codeBind.2 <| k₃.run' (noDraw_picks _ _ _ _ _ _ _) (wide_askable.picks (fun _ _ _ => trivial) ..) fun ps _ _ k₄ i₄ eps => ?_
  have cv : Covers (pickAt a s rest g d₁ r L.places c.coin) start ps (start + n) := by rw [← eps, picks_eq mu]; exact .range ..
  have Gr : Ground a s rest g v ℓ₃ c.d d₁ r L.places c.coin lv := ⟨B.coined, B.home, lives, fun k q y o => k₃.sub (placed k q y o)⟩
  refine tri_codeBind.2 <| (k₄.seats I fun y m => ((Gr.taken (cv.mem y m).2.2).pooled).mono i₄).mono fun ⟨_, _⟩ _ ⟨k₅, i₅, seats⟩ => tri_codeBind.2 <|
    k₅.run' (noDraw_coinOf _ _ _ _) (wide_askable.coinOf (askable_other K.pool.1) _) fun κ _ _ k₆ i₆ eκ => tri_codeBind.2 <|
    k₆.pieceOf (k₆.sub home) (k₆.sub (I.lists.live _ _ live).1) fun _ k₇ i₇ => tri_codeBind.2 <|
    k₇.fillOf sol hp (i₇ (i₆ (i₅ (i₄ (i₃ seat))))) (cp ▸ B.fill _ _ _) fun fill ℓ₈ k₈ i₈ efill => ?_
  have i' : ℓ₃ ⊆ ℓ₈ := fun _ m => i₈ (i₇ (i₆ (i₅ (i₄ m))))
  refine tri_codeBind.2 <| (Trail.loops (R := ⟨0, fill, c, node, L.more.sym, L.more.gone⟩) sol I hp _ (by rw [trueCoin, pieceA, eκ]) cv
    (fun y m => i₈ (i₇ (i₆ (seats y m)))) (cp ▸ B.early) k₈ (Gr.mono i') (B.chain.mono i') fun R t' ℓ' k₉ i₉ e₁ e₂ ch size val' => ?_).mono
      fun _ _ o => tri_ite.2 ⟨fun q => absurd q Bool.false_ne_true, fun _ => tri_codeBind.2 o⟩
  have C : Coined a s rest g ℓ' R.c.d d₁ r L.places R.c.coin := by rw [e₁, e₂]; exact B.coined.mono (List.Subset.trans i' i₉)
  show Ends a s g v σ₀ σ i _ ((some (first, R.out), (σ.keepers i).setList d₁ (some ⟨r.pid, L.mu, L.places, { L.more with
    chain := some { R.c with done := start + n }, node := R.node, sym := R.sym, gone := R.gone }⟩)), t') ℓ'
  refine ⟨?_, k₉.good G cl key (acts_one (.onList d₁ L { L.more with chain := some { R.c with done := start + n }, node := R.node, sym := R.sym, gone := R.gone }) e
    (by simp only [Keeper.act, h₁]) ⟨⟨rfl, rfl, rfl⟩, fun q => (q.elim (Option.some_ne_none _) fun q => q b).elim, fun c' r' y j' => ?_, fun c₀ y => ?_⟩)
    (fun y o => ?_) rfl⟩
  · refine .symm ((some₀ ⟨z.1.trans (by cases L.more.chain <;> rfl), z.2⟩ first _ val.symm ((congrArg _ (picks_congr _ _ _ rfl rfl ..)).trans eps) efill val').trans ?_)
    simp only [map_setList, k₀, Option.map_some, Listed.map, After.read_eq, h₂, h₃]; rfl
  · cases y
    obtain ⟨-, -, -, -, ⟨_, K'', -⟩, -⟩ := I.lists.entry _ j'
    obtain ⟨rfl, -⟩ := K''.unique cl K
    exact ⟨C, e₁ ▸ i₉ (i' B.home), fun q => (q b).elim, fun _ => ⟨lv, live, ch.done⟩⟩
  · obtain ⟨rfl, rfl⟩ := B.old c₀ y
    refine ⟨_, rfl, e₁, ?_, size⟩
    have := z.1; rw [y] at this
    exact this ▸ Nat.le_add_right _ _
  · have used {Q : Listed (After slots Γ) → Chain → Prop} (q : Q ⟨r.pid, L.mu, L.places, { L.more with
        chain := some { R.c with done := start + n }, node := R.node, sym := R.sym, gone := R.gone }⟩ { R.c with done := start + n }) :
        Used g ℓ' { σ with keepers := update σ.keepers i ((σ.keepers i).setList d₁ (some ⟨r.pid, L.mu, L.places, { L.more with
          chain := some { R.c with done := start + n }, node := R.node, sym := R.sym, gone := R.gone }⟩)) } i c.d Q :=
      ⟨d₁, r, R.c.coin, j, C.2.1, C.2.2.trans e₁, fun l' m => by
        simp only [update_self, setList, Option.some.injEq] at m; subst m; exact ⟨_, rfl, e₁, q⟩⟩
    have deep {m : ℕ} (q : m < R.node.elim 0 Node.size) : ∃ e', R.node = some e' ∧ m < e'.size := by
      rcases hn : R.node with _ | e' <;> rw [hn] at q
      exacts [(Nat.not_lt_zero _ q).elim, ⟨e', rfl, q⟩]
    rcases y with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ <;> try exact o.elim
    · obtain ⟨rfl, rfl, o⟩ := o
      exact cp.symm ▸ used ((z.2.2.2 (slots_of K.slots (hw ▸ o))).ge.trans (Nat.le_add_left _ _))
    · obtain ⟨o₁, rfl, o⟩ := o
      exact (o₁.trans cp).symm ▸ used (deep o)
    · obtain ⟨o₁, rfl, o⟩ := o
      exact (o₁.trans cp).symm ▸ used (deep o)
theorem keepsFlags : KeepsFlags := by
  rintro slots Γ a s g v sol (z | m) σ₀ ⟨σ, t⟩ ℓ b G cl
  · exact b.elim
  cases m with
  | flags i d₁ start n coin => exact stays_keyed G (fun rest => if_pos b) fun rest key => flagsB_ends sol G cl key b d₁ start n coin
  | _ => exact b.elim
end Ogive.Pairs.Sym
