import Block.Active.Free.Proof.PathTake
import Block.Active.Keyed.Proof.Path
/-! # The path of the relay behind the reduction and the screen -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Keyed.Lone
open MoulinUnaided.Active.Keyed (Fine any map_congr)
open MoulinUnaided (Octets Bits)
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined MoulinUnaided.Played
open Block.Active.Played (G₃ trio caps limits made Moves Codes inEngine resource oracle go need fine0 origin0 handing)
open Block.Active.Bought (loaded opening block keygen sign request)
open Block.Active.Bought.Freed (takes soft Soft soft_keygen soft_sign soft_oracles taken_handing)
open MoulinBlock.EngineWire.Counted (tailOk session_tail starting)
open MoulinBlock.EngineWire.Played (nonces crowd turn)
open MoulinBlock.EngineWire.Apart (leaves_state leaves_map leaves_mono)
open MoulinUnaided.EngineWire.Apart.Witness (walk_leaves walk_unvia)
open IdealSigner (Oracle)
variable [Params] {T : Tools G₃} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → Fin 3} {w : Known T σ} {g : Cfg caps T limits 4}

def Later (T : Tools G₃) (t : Job trio {2} 256) : Prop := ∃ old, t = loaded old ∧ T.name old = (first T).1
/-- The moves of the relay in the engine, in key generation (`b`) or after it. -/
def engineOk (T : Tools G₃) (b : Bool) : Asked caps T.engine → Prop
  | .inl (.start j t) => j ≠ (2 : Fin 3) ∧ if b then t = made else Later T t
  | .inl (.begin k ns) => k < 2 → ns = nonces made 0
  | .inl (.pass k v _) => k < 2 → T.name v.2.sid = (first T).1
  | _ => True
def moveOk (T : Tools G₃) (b : Bool) : Move (Real (closed caps T limits 4) T.suite) → Prop
  | .ideal c (.inl (.engine y)) => c = none ∧ engineOk T b y
  | .step _ _ (.inr (_, .passed ..)) => False
  | _ => True
structure Seen (b : Bool) (m : ℕ) (w : Known T σ) : Prop where
  keyed : ∀ c, (w.keyed (first T, c)).isSome
  runs : ∀ k, ∀ y ∈ w.runs[k]?, y.1 ≠ (2 : Fin 3) ∧ (y.2 = made ∧ k < 2 ∨ Later T y.2)
  nonces : ∀ k < 2, ∀ ns ∈ w.nonces k, ns = nonces made 0
  room : b → w.runs.length + m ≤ 2
theorem Seen.ready {b m} (h : Seen b m w) (k) : w.Ready k := fun y e ns n j m o => by
  obtain ⟨i, t⟩ := y
  obtain ⟨i₂, q⟩ := h.runs k _ e
  have j₂ : j ≠ 2 := fun x => o (by rw [x]; exact Finset.mem_singleton_self _)
  have mm : min i j = 0 ∧ max i j = 1 := by
    have := (Finset.mem_erase.1 m).1
    exact (by decide : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → j ≠ i → min i j = 0 ∧ max i j = 1) i j i₂ j₂ this
  refine ⟨(first T, decide (i = 1)), h.keyed _, ?_⟩
  rw [mm.1, mm.2]
  rcases q with ⟨rfl, l⟩ | ⟨old, rfl, name⟩
  · cases h.nonces k l ns n; exact ⟨_, rfl, rfl⟩
  · exact ⟨((T.name old, 0, 1), true), rfl, by rw [name]⟩
theorem Seen.serves {b m} (h : Seen b m w) {k} {v : ℕ × Entry} (o : k < 2 → T.name v.2.sid = (first T).1) : ∀ x ∈ w.echoed k v, w.Serves x := by
  rintro _ ⟨y, e, coin, rfl⟩ i hi j hj ci cj ne
  generalize hs : (named v y.2).sid = sid at hi hj ⊢
  have key {t : Task} (sub : members t ⊆ {0, 1, 2}) (hi : i ∈ members t) (hj : j ∈ members t)
      {d} (root : (sessions T).root (keyFor T ((sid, t), min 0 1, max 0 1)) = some (first T, d)) :
      ∃ s, (w.keyed s).isSome ∧ later s i ((sid, t), min i j, max i j) := by
    have : min i j = 0 ∧ max i j = 1 := by
      have a := sub hi; have b := sub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at a b ci cj; omega
    rw [this.1, this.2]; exact ⟨_, h.keyed _, _, root, rfl⟩
  have all (S : Finset (Fin 3)) : S.image trio.card ⊆ {0, 1, 2} := fun x m => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 m
    exact (by decide : ∀ z : Fin 3, z.val ∈ ({0, 1, 2} : Finset ℕ)) z
  obtain ⟨y, t⟩ := y
  obtain ⟨-, ⟨rfl, l⟩ | ⟨old, rfl, name⟩⟩ := h.runs k _ e
  · refine key (d := false) (Finset.union_subset (all _) (all _)) hi hj ?_
    rw [keyFor_at (T := T) (t := taskOf v.2.key coin made) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name sid, _), false) = _
    rw [← hs, show (named v made).sid = v.2.sid from rfl, o l]; rfl
  · refine key (d := true) (Finset.union_subset (all _) (Finset.empty_subset _)) hi hj ?_
    rw [keyFor_at (T := T) (t := taskOf v.2.key coin (loaded old)) (a := 0) (b := 1) (seated 0) (seated 1)]
    show some ((T.name old, _), true) = _
    rw [name]; rfl

set_option maxHeartbeats 1000000 in
attribute [local irreducible] Known.Ready Known.Serves played in
theorem lift {B : Host _ Unit} {b : Bool} (p : Moves T β) {m} (ok : Fine (moveOk T b) any (fun _ => True) p) (few : b → p.Calls starts m) {t : Table T κ σ}
    (I : Inv w g) (A : Agree w t) (S : Seen b m w) {a g' t'} (l : ¬ t'.2)
    (r : Walk B (played (X := X) party (p.via fun y => .ask (.inl y) .ret) g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played (X := X) party ((p.via fun y => .ask (.inl y) .ret).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () ∧
      Inv w' g' ∧ Agree w' t'.1 ∧ t'.2 = False ∧ Seen b 0 w' := by
  induction p generalizing w g t m with
  | ret x =>
    erw [played_ret] at r
    cases r; exact ⟨w, by erw [played_ret]; exact .ret _ _, I, A, rfl, S.keyed, S.runs, S.nonces, fun h => (Nat.le_add_right _ m).trans (S.room h)⟩
  | draw d k ih =>
    erw [played_draw] at r
    cases r with | draw c hc r => exact (ih c (ok c) (fun h => few h c) I A S r).imp fun _ q => ⟨by erw [played_draw]; exact .draw c hc q.1, q.2⟩
  | ask x k ih =>
    rw [Prog.ask_eq, via_bind, via_call, played_bind, show (Prog.ask (.inl x) .ret : Prog (Moved caps T limits 4 κ σ X) Moved.Ans _) =
      call (R := Moved.Ans) (Sum.inl x) from rfl] at r
    rw [Prog.ask_eq, via_bind, via_call, serve_seq, played_bind, show (Prog.ask (.inl x) .ret : Prog (Moved caps T limits 4 κ σ X) Moved.Ans _) = call (R := Moved.Ans) (Sum.inl x) from rfl,
      serve_call]
    obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
    have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
    suffices ∃ w₁, Walk B (played (X := X) party (screen party (.inl x) w) g (t, False)) () (((y, w₁), g₁), t₁, l₁) () ∧
        Seen b (m - (starts x).toNat) w₁ by
      obtain ⟨w₁, q, S₁⟩ := this
      obtain ⟨I₁, A₁, rfl⟩ := walk_leaves q (screen_leaves I A _)
      exact (ih y (ok.2 y trivial) (fun h => (few h).2 y) I₁ A₁ S₁ r₂).imp fun _ u => ⟨q.bind u.1, u.2⟩
    have pass (f : x.Reply → Known T σ) : Walk B (played (X := X) party (.ask (.inl x) fun r => .ret (r, f r)) g (t, False)) () (((y, f y), g₁), t₁, l₁) () := by
      rw [Prog.ask_eq, played_bind]; exact r₁.bind (by erw [played_ret]; exact .ret _ _)
    have o := ok.1
    rcases x with z | ⟨i, n, x | ⟨x, _ | _ | _ | _⟩⟩ | _ | ⟨c, (_ | _ | _ | ((_ | ⟨j, u⟩ | ⟨n, ns⟩ | ⟨n, r, held, sum, tags⟩ | ⟨n, v, tags⟩ | _ | _) | _) | _) | _⟩
    any_goals first | exact ⟨w, pass fun _ => w, S⟩ | exact o.elim
    · refine ⟨_, pass _, ?_⟩
      have room (h : b) : w.runs.length + (m - 1) + 1 ≤ 2 := by have := S.room h; have := (few h).1; simp only [starts, Bool.toNat_true] at this; omega
      split_ifs
      swap; · exact ⟨S.keyed, S.runs, S.nonces, fun h => (Nat.le_succ _).trans (room h)⟩
      refine ⟨S.keyed, fun k y e => ?_, S.nonces, fun h => by have := room h; simp only [List.length_append, List.length_singleton, starts, Bool.toNat_true]; omega⟩
      rcases lt_or_ge k w.runs.length with q | q
      · exact S.runs k y ((List.getElem?_append_left q).symm.trans e)
      · replace e := (List.getElem?_append_right q).symm.trans e
        rw [List.getElem?_singleton] at e
        split_ifs at e; cases e
        refine ⟨o.2.1, ?_⟩
        cases b
        exacts [.inr o.2.2, .inl ⟨o.2.2, by have := room rfl; omega⟩]
    · refine ⟨_, pass _, ?_⟩
      split_ifs
      swap; · exact S
      refine ⟨S.keyed, S.runs, fun k q ns' e => ?_, S.room⟩
      by_cases x : k = n
      · subst x; cases (update_self ..).symm.trans e; exact o.2 q
      · exact S.nonces k q ns' ((update_of_ne x ..).symm.trans e)
    · simp only [screen, if_pos (S.ready n)]
      refine ⟨_, pass _, ?_⟩
      split_ifs; exacts [⟨S.keyed, S.runs, S.nonces, S.room⟩, S]
    · have sv := S.serves (k := n) (v := v) o.2
      have rd := S.ready n
      by_cases nm : n ∈ w.moved
      · simp only [screen]
        rw [if_pos ⟨rd, nm, sv⟩]
        exact ⟨_, pass _, S.keyed, S.runs, S.nonces, S.room⟩
      simp only [screen, nm, false_and, and_false, if_false]
      obtain rfl := o.1
      obtain ⟨⟨e, e₁⟩, e₂⟩ := walk_leaves r₁ (idle_leaves I nm v tags (t, False))
      cases e; cases e₁; cases e₂; cases eq_false nl
      exact ⟨w, by erw [played_ret]; exact .ret _ _, S⟩

theorem lift_two {B : Host _ Unit} {γ : Type} (p : Moves T β) (f : β → Moves T γ) {P : β → Prop} (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2)
    (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x)) {t : Table T κ σ} (I : Inv w g) (A : Agree w t) (S : Seen true 2 w) {a g' t'} (l : ¬ t'.2)
    (r : Walk B (played (X := X) party ((p >>= f).via fun y => .ask (.inl y) .ret) g (t, False)) () ((a, g'), t') ()) :
    ∃ w', Walk B (played (X := X) party (((p >>= f).via fun y => .ask (.inl y) .ret).serve (screen party) w) g (t, False)) () (((a, w'), g'), t') () := by
  rw [via_bind, played_bind] at r
  rw [via_bind, serve_seq, played_bind]
  obtain ⟨⟨⟨y, g₁⟩, t₁, l₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ l₁ := fun q => l (walk_leaves r₂ (played_lost _ _ q))
  obtain ⟨w₁, q, I₁, A₁, rfl, S₁⟩ := lift p (ok.mono fun _ _ => trivial) (fun _ => few) I A S nl r₁
  have py : P y := walk_leaves r₁ (EngineWire.Apart.leaves_serve (P := fun r : β × _ => P r.1) (EngineWire.Apart.leaves_via
    (EngineWire.Apart.leaves_serve (EngineWire.Apart.leaves_via (EngineWire.Apart.leaves_via (ok.weaken (ok₂ := fun _ => True) fun _ _ => trivial).ends _) _) _ _) _) _ _)
  obtain ⟨w₂, q', -⟩ := lift (m := 0) (f y) (ok' y py) nofun I₁ A₁ ⟨S₁.keyed, S₁.runs, S₁.nonces, nofun⟩ l r₂
  exact ⟨w₂, q.bind q'⟩
attribute [local irreducible] played game beside in
theorem screened_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win'}
    (e : ∀ a w, (logged win a w).via (forget T) = Flat.logged win' a (across w)) {γ : Type} (p : Moves T γ) (f : γ → Moves T α) {P : γ → Prop}
    (ok : Fine (moveOk T true) any P p) (few : p.Calls starts 2) (ok' : ∀ x, P x → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : Block.Active.Played.Reaches Block.Witness.table (Flat.logged win').onWire (p >>= f)) :
    0 < chance party F₀ Ψ win (Block.Active.Played.handing a b (p >>= f)) := by
  obtain ⟨u, hu, da, db⟩ := MoulinUnaided.Crossed.right_of a b hf
  have ne : σ.host a ≠ σ.host b := fun q => by rw [q, hb] at ha; cases ha
  have r := walk_unvia (MoulinUnaided.Crossed.walk_at (π := plan T) (party := party) (s := first T) F₀ Ψ.prf ha hb ne u da db fun ct G =>
    ⟨2, Block.Active.Played.active_walk MoulinBlock.EngineWire.Join.forgets named_readers e h ct G⟩)
  obtain ⟨⟨v, t'⟩, _, r, q⟩ := Walk.split (f := fun r : Prop × Table T κ σ × Prop => pure (r.1 ∧ ¬ r.2.2)) r
  have q : v ∧ ¬ t'.2 := by generalize hx : True = x at q; cases q; exact hx ▸ trivial
  obtain rfl := eq_true q.1
  refine MoulinUnaided.Active.Keyed.unvoided_pos (t := t') (o := Block.Witness.table) (fun z => by cases z <;> exact Block.Witness.mem_unif _) hu ?_
  replace r := Eq.mp (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) r
  refine Eq.mpr (congrArg (Walk _ · _ _ _) (game_split (Z := trio) party _ _ _)) ?_
  obtain ⟨⟨s, _⟩, _, r₀, r⟩ := r.split
  obtain ⟨I, rfl⟩ := walk_leaves r₀ (start_inv (Q := caps) (Z := trio) (T := T) (L := limits) (n := 4) (X := X) (κ := κ) party)
  obtain ⟨⟨⟨x, g'⟩, t₁⟩, _, r₁, r₂⟩ := r.split
  have nl : ¬ t₁.2 := fun l => q.2 (by unfold beside at r₂; exact walk_leaves r₂ (lost_stays _ _ l))
  refine r₀.bind (Walk.bind (a := ((x, g'), t₁)) ?_ r₂)
  dsimp only [screened]
  rw [played_fst]
  refine (?_ : ∃ w', Walk _ _ () (((x, w'), g'), t₁) ()).elim fun _ m => m.map _
  refine ask_lift rfl I (fun _ => rfl) r₁ fun c g₁ t₁ I A r => ask_lift rfl I A r fun c' g₁ t₁ I A r => ask_lift rfl I A r fun _ g₁ t₁ I A r =>
    ask_lift rfl I A r fun _ g₁ t₁ I A r => lift_two p f ok few ok' I A ?_ nl r
  have f₀ : (⟨fun _ => none, [], fun _ => none, ∅, ∅⟩ : Known T σ).Free party (first T, false) a (σ.host b) := ⟨rfl, hb, ha, ne, nofun⟩
  rw [if_pos f₀, if_pos]
  · refine ⟨fun c => ?_, nofun, nofun, fun _ => le_rfl⟩
    cases c <;> simp
  · refine ⟨by simp, ha, hb, ne.symm, fun s' => ?_⟩
    by_cases x : s' = (first T, false)
    · subst x; simp only [update_self, ne_eq, Option.some.injEq]; exact fun q => ne (congrArg _ q)
    · simp [update_of_ne x]

/-! ## The moves of the relay behind the reduction -/
theorem soft_ok (b) (y) (h : soft (T := T) y) : moveOk T b y ∧ starts y = false := by
  rcases y with _ | ⟨i, k, _ | ⟨_, _ | _ | _ | _⟩⟩ | _ | ⟨e, (_ | _ | _ | _ | _) | _⟩ <;> first | exact ⟨trivial, rfl⟩ | exact h.elim | exact (h.2.2 _ _ _ _ rfl).elim
theorem takes_ok {b} (y z) (h : moveOk T b y) : Fine (moveOk T b) any (fun _ => True) (takes y z) ∧ (takes y z).Calls starts (1 * (starts y).toNat) := by
  have one : Fine (moveOk T b) any (fun _ => True) (Prog.ask y fun r => .ret (r, z) : Moves T _) ∧
      (Prog.ask y fun r => .ret (r, z) : Moves T _).Calls starts (1 * (starts y).toNat) := ⟨⟨h, fun _ _ => trivial⟩, (one_mul _).ge, fun _ => trivial⟩
  rcases y with _ | ⟨i, k, x⟩ | _ | ⟨e, (_ | _ | _ | ((_ | ⟨j, t⟩ | _ | ⟨c, r, u, x, t⟩ | ⟨c, v, t⟩ | _ | _) | _) | _) | _⟩
  · exact one
  · exact ⟨.ite (fun _ => trivial) fun _ => one.1, .ite trivial one.2⟩
  iterate 5 exact one
  · show Fine _ _ _ (Block.Active.Bought.Freed.starts e j t z (Free.cited j t)) ∧ (Block.Active.Bought.Freed.starts e j t z (Free.cited j t)).Calls _ _
    cases Free.cited j t
    · exact ⟨⟨h, fun _ _ => trivial⟩, le_rfl, fun _ => trivial⟩
    · exact ⟨.ite (fun _ => ⟨trivial, fun _ _ => .ite (fun _ => ⟨h, fun _ _ => trivial⟩) fun _ => trivial⟩) fun _ => trivial,
        .ite ⟨Nat.zero_le _, fun _ => .ite ⟨le_rfl, fun _ => trivial⟩ trivial⟩ trivial⟩
  · exact one
  · exact ⟨.ite (fun _ => one.1) fun _ => trivial, .ite one.2 trivial⟩
  · exact ⟨⟨h, fun _ _ => trivial⟩, le_rfl, fun _ => trivial⟩
  all_goals exact one
theorem behind {b} {p : Moves T β} {P} (h : Fine (moveOk T b) any P p) (z) : Fine (moveOk T b) any (P ·.1) (p.serve takes z) :=
  (Fine.serve (I := fun _ => True) (fun y z o _ => (takes_ok y z o).1.mono fun _ _ => ⟨trivial, trivial⟩) h trivial).mono fun _ q => q.1
theorem behind_few {b} {p : Moves T β} {P m} (h : Fine (moveOk T b) any P p) (few : p.Calls starts m) (z) : (p.serve takes z).Calls starts m := by
  induction p generalizing m z with
  | ret => trivial
  | draw _ _ ih => exact fun x => ih x (h x) (few x) z
  | ask y k ih => exact Prog.Calls.bind_le (takes_ok y z h.1).2 (fun r => ih r.1 (h.2 r.1 trivial) (few.2 r.1) r.2) (by have := few.1; omega)
theorem of_soft {b} {p : Moves T β} {P} (h : Fine soft any P p) : Fine (moveOk T b) any P p ∧ p.Calls starts 0 := by
  refine ⟨h.weaken fun y o => (soft_ok b y o).1, ?_⟩
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun x => ih x (h x)
  | ask y k ih => exact ⟨by rw [(soft_ok b y h.1).2]; rfl, fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r trivial)⟩
theorem in_engine {b} {p : MoulinBlock.EngineWire.Played.Player (face caps trio {2} 256) T.engine β} (h : Fine (engineOk T b) any (fun _ => True) p) :
    Fine (moveOk T b) any (fun _ => True) (OptionT.lift (p.via inEngine) : Block.Active.Played.Net T β).run := Fine.bind (P := fun _ => True) (Fine.via (fun y o => by
  refine ⟨⟨rfl, o⟩, fun r _ => ?_⟩
  show MoulinUnaided.Active.Keyed.Fine _ _ _ (Option.elim _ _ _)
  cases r.join; exacts [fun _ => trivial, trivial]) h) fun _ _ => trivial
theorem session_ok {b t o} (ht : if b then t = made else Later T t) (hn : o < 2 → nonces t o = nonces made 0) (s n) {v : Engine.Piece → ℕ × Entry}
    (hv : ∀ d, o < 2 → T.name (v d).2.sid = (first T).1) :
    Fine (engineOk T b) any (fun _ => True) (MoulinBlock.EngineWire.Played.session (F := face caps trio {2} 256) T.wider t o s (rules 4) n v) := by
  obtain ⟨f, e, h⟩ := MoulinBlock.EngineWire.Counted.session_tail (F := face caps trio {2} 256) (Φ := T.wider) (s := s) (ρ := rules 4) t o n v
  rw [e]
  refine Fine.bind (Fine.mapM fun x m => ?_) fun _ _ => (h _).weaken ?_
  · have m := List.fst_mem_of_mem_zipIdx m
    generalize x.1 = j at m
    refine ⟨⟨?_, ht⟩, fun _ _ => trivial⟩
    rintro rfl; exact (Finset.mem_sdiff.1 (MoulinBlock.EngineWire.Played.mem_crowd.1 m)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩)
  · rintro ((_ | _ | _ | _ | _ | _ | _) | _) q <;> first | trivial | exact q.elim | skip
    · exact fun l => q.2.trans (hn (q.1.trans_lt l))
    · obtain ⟨rfl, d, rfl⟩ := q; exact hv d
theorem net_bind {b} {γ : Type} {p : Block.Active.Played.Net T β} {f : β → Block.Active.Played.Net T γ} {P : Option γ → Prop} (h₀ : P none)
    (hp : Fine (moveOk T b) any (fun _ => True) p.run) (hf : ∀ x, Fine (moveOk T b) any P (f x).run) : Fine (moveOk T b) any P (p >>= f).run :=
  Fine.bind hp fun | some x, _ => hf x | none, _ => h₀
attribute [local irreducible] keygen MoulinBlock.EngineWire.Played.session in
theorem opening_ok {num} (c : Codes T num) : Fine (moveOk T true) any (fun r => ∀ x ∈ r, T.name x.2.1 = (first T).1) (opening T num).run :=
  net_bind nofun (p := .mk (resource _)) (by exact ⟨trivial, fun _ _ => trivial⟩) fun _ =>
    net_bind nofun (in_engine (session_ok (b := true) (t := made) (o := 0) rfl (fun _ => rfl) _ _ fun _ _ => (c ..).1)) fun _ =>
      net_bind nofun (p := need _) trivial fun _ => net_bind nofun (of_soft (soft_keygen ..)).1 fun _ => by rintro _ ⟨⟩; exact (c ..).1
theorem opening_few {num} : Prog.Calls starts (opening T num).run 2 := by
  refine Block.Active.Played.Few.bind (p := .mk (resource _)) (a := 0) ⟨le_rfl, fun _ => trivial⟩ fun s => Block.Active.Played.Few.bind (p := .lift _) (a := 2) (b := 0)
    (Prog.Calls.bind (b := 0) ((Prog.Calls.via (k := 1) (m := 2) (o := fun y => starts (.ideal none (.inl (.engine y)))) (fun y =>
      Prog.Calls.bind (p := resource _) (b := 0) ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) ?_)) fun _ => trivial)
    fun _ => .need fun _ => Block.Active.Played.Few.bind (a := 0) (b := 0) (of_soft (b := true) (soft_keygen ..)).2 fun _ => by trivial
  obtain ⟨f, e, h⟩ := Keyed.session_tail (T := T) made 0 s 21 fun d => (0, ⟨num (made, nonces made 0) 1 d, keyOf 0 0, 0, 0⟩)
  rw [e]
  refine Prog.Calls.bind (a := 2) (b := 0) (MoulinBlock.EngineWire.Played.calls_turn (k := 1) (n := 2) (fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩)
    Block.Active.Played.crowd_made.le) fun x => ?_
  have := h x
  generalize f x = p at this
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (this b)
  | ask y _ ih =>
    refine ⟨?_, fun r => by rw [Nat.zero_sub]; exact ih r (this.2 r trivial)⟩
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact this.1.elim
theorem taken_pos [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b}
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win'}
    (e : ∀ a w, (logged win a w).via (forget T) = Flat.logged win' a (across w)) {num} (c : Codes T num) {p : Moves T α} {f} (hp : p = (opening T num).run >>= f)
    (ok : ∀ x, (∀ y ∈ x, T.name y.2.1 = (first T).1) → Fine (moveOk T false) any (fun _ => True) (f x))
    (h : Block.Active.Played.Reaches Block.Witness.table (Flat.logged win').onWire (Prod.fst <$> p.serve takes (0, 0))) :
    0 < chance party F₀ Ψ win (Free.taken (handing a b p)) := by
  have s : Prod.fst <$> p.serve takes (0, 0) = (opening T num).run.serve takes (0, 0) >>= fun r => Prod.fst <$> (f r.1).serve takes r.2 := by
    rw [hp, serve_seq, _root_.map_bind]
  rw [taken_handing, s]
  rw [s] at h
  exact screened_pos F₀ Ψ ha hb hf e _ _ (behind (opening_ok c) _) (behind_few (opening_ok c) opening_few _) (fun r q => Fine.map (behind (ok _ q) _)) h
theorem signed_eq (a) (w : Log (heard caps T limits 4).onBoard) :
    (logged (Free.signed _) a w).via (forget T) = Flat.logged (Free.signed _) a (across w) := by
  simp only [logged, Flat.logged, onLog, Free.signed, started_eq w]
  split_ifs
  swap; · rfl
  simp only [Log.signed, via_bind, via_pure, MoulinUnaided.Active.via_mapM, notes_eq, (alike w).answered, corrupt_eq w, Log.Born, (alike w).party, (alike w).given, started_eq w, noted_eq w]
  refine congrArg (· >>= _) (congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun y => ?_)))
  cases y <;> first | rfl | exact forget_inner _
theorem early_eq (a) (w : Log (heard caps T limits 4).onBoard) :
    (logged (Plain.early _) a w).via (forget T) = Flat.logged (Plain.early _) a (across w) := by
  simp only [logged, Flat.logged, onLog, Plain.early, Plain.Unsigned, via_bind, via_pure, forget_inner, (alike w).answered, corrupt_eq w, Log.Born,
    (alike w).party, (alike w).given, started_eq w, noted_eq w]
attribute [local irreducible] keygen Block.Active.Bought.sign MoulinBlock.EngineWire.Played.session opening chance digest in
theorem both (hA : Accepts MoulinTracked.Signer.row (2 ^ 41) 0) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
    (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b num} (msg) (c : Codes T num)
    (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0) (hf : κ.failure < 1 / 2) :
    0 < chance party F₀ Ψ (Free.signed _) (Free.taken (handing a b (Free.relay T num msg))) ∧
      0 < chance party F₀ Ψ (Plain.early _) (Free.taken (handing a b (Free.forger T num msg))) := by
  have path := Block.Active.Bought.Freed.paths MoulinBlock.EngineWire.Played.plays c (fine0 hA msg) Block.Active.Bought.values origin0
  refine ⟨taken_pos F₀ Ψ ha hb hf signed_eq c (Prog.bind_assoc ..) ?_ path.1, taken_pos F₀ Ψ ha hb hf early_eq c rfl (fun _ _ => ?_) path.2⟩
  · rintro (_ | ⟨key, old, s, sh, sq⟩) h
    · trivial
    exact Fine.bind (P := fun _ => True) (net_bind trivial (p := .lift (sample _)) (fun _ => trivial) fun _ => net_bind trivial (p := .lift (sample _)) (fun _ => trivial) fun _ =>
      net_bind trivial (in_engine (session_ok (b := false) (o := 2) ⟨old, rfl, h _ rfl⟩ nofun _ _ fun _ => nofun)) fun _ =>
        net_bind trivial (p := need _) trivial fun _ => net_bind trivial (p := need _) trivial fun _ =>
          net_bind trivial (of_soft (soft_sign ..)).1 fun _ => by trivial) fun _ _ => trivial
  · refine ⟨trivial, fun _ _ => ?_⟩
    show MoulinUnaided.Active.Keyed.Fine _ _ _ (Prog.via _ (digest _ _ _) >>= _)
    exact Fine.bind (of_soft (soft_oracles _)).1 fun _ _ => ⟨trivial, fun _ _ => trivial⟩
end MoulinBlock.Active.Keyed.Lone
