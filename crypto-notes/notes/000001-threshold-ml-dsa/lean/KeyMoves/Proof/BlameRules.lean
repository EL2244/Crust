import KeyMoves.Proof.BlameBase

/-! # Rules for the stages of a resharing, and the premise of each stage -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} (D : Design T) (C : Picks T) (A : Cheats T X) (S : Prop) (z : Move T) (y : Talk T) (b : Board T)

/-- The code is a course of acts, and from `Inv` it ends well. -/
abbrev Move.Ends (q : ℕ) (c : Led T X (Outcome T)) (Inv : (Pos T → Val T) → Stage T X → Prop) : Prop :=
  Enacts D C q (fun _ => True) c Inv fun _ => z.Closed D C A S
namespace Move
structure AtBind (seed : ℕ → Key T) (dealOf : ℕ → Role → List (Cell T) × T.B) (t : Pos T → Val T) (w : Stage T X) : Prop extends z.Base D C A S y w where
  dealt : z.Dealt D y t seed dealOf
  runs : z.Runs D S y y.cast (fun j r => r.th = r.rid ∧ r.step = if j.new then 2 else 3) w.2.1
structure Bound (t : Pos T → Val T) (w : Stage T X) : Prop extends z.Base D C A S y w where
  (dealt : z.Dealt D y t b.seed b.dealOf) (sealed : z.Sealed D y t b w.2.1)
structure AtCoin (t : Pos T → Val T) (w : Stage T X) : Prop extends z.Bound D C A S y b t w where
  runs : z.Runs D S y y.cast (fun j r => r.step = 4 ∧ r.th = z.th₂ D y b.seed ∧ z.Vals D y t b j r ∧
    (j.new = true → r.seals = [(j.index, listed (z.K'.all.erase j.index) (b.hash j.index))])) w.2.1
  heard : z.Heard D y 3 (z.th₂ D y b.seed) y.cast (fun i _ => if i.new then .seals (listed (z.K'.all.erase i.index) (b.hash i.index)) else .empty) w.2.1
structure AtComb (shares : ℕ → T.B) (c₄ : List T.B) (t : Pos T → Val T) (w : Stage T X) : Prop extends z.Bound D C A S y b t w where
  runs : z.Runs D S y y.cast (fun j r => r.step = 5 ∧ r.th = D.H (.seals (z.th₂ D y b.seed) (z.seals y b)) ∧ r.seals = z.seals y b ∧ z.Vals D y t b j r) w.2.1
  (own : ∀ i ∈ y.S, i ∈ z.G → shares i = z.share D y t b (old i)) (len : c₄.length = z.K.f + 1) (fits : ∀ i ∈ y.S, shares i = poly c₄ ((z.ring D).pt i))
structure AtReplay (shares : ℕ → T.B) (lists : Option (T.B × (Role → List T.B))) (t : Pos T → Val T) (w : Stage T X) : Prop extends z.Bound D C A S y b t w where
  runs : z.Runs D S y y.cast (fun _ r => r.step < 7) w.2.1
  own : ∀ i ∈ y.S, i ∈ z.G → shares i = z.share D y t b (old i)
  said : ∀ x ∈ lists, ∀ j ∈ y.cast, z.good j = true → x.2 j = (z.row D y t b j).map ((z.ring D).Comb x.1)
  fault : S → ¬ ((∀ i ∈ y.S, shares i = z.shareOf D y (z.clear D t b.seed · (old i))) ∧
    ∀ x ∈ lists, ∀ j ∈ y.cast, x.2 j = (z.rowOf D y j (z.clear D t b.seed · j)).map ((z.ring D).Comb x.1))
structure AtCommit (c₄ c₅ : List T.B) (rows : ℕ → List T.B) (w : Stage T X) : Prop extends z.Base D C A S y w where
  runs : z.Runs D S y y.cast (fun j r => r.step = 6 ∧ r.th = D.H (.coins (D.H (.seals (z.th₂ D y b.seed) (z.seals y b))) c₄) ∧ r.seals = z.seals y b ∧
    r.coin = c₄.headD 0 ∧ if j.new then rows j.index = r.row.map ((z.ring D).Comb r.coin) else poly c₅ ((z.ring D).pt j.index) = (z.ring D).Comb r.coin r.mask) w.2.1
  (len : c₅.length = z.K.f + 1) (lens : ∀ j ∈ y.S', (rows j).length = z.K'.f + 1)
  sym : ∀ j ∈ y.S', ∀ u ∈ y.S', poly (rows j) ((z.ring D).pt u) = poly (rows u) ((z.ring D).pt j)
  zero : (z.ring D).through (least (z.K'.f + 1) y.S') (fun j => (rows j).headD 0) 0 = c₅.headD 0
structure AtShare (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (w : Stage T X) : Prop extends z.Base D C A S y w where
  (runs : z.Runs D S y y.cast (fun _ => z.Fixed y b th γ rows) w.2.1) (heard : z.Heard D y 6 th y.cast (fun _ _ => .empty) w.2.1)
structure AtEcho (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (c : List T.V) (w : Stage T X) : Prop extends z.Base D C A S y w where
  (news : z.Runs D S y (roles ∅ y.S') (fun _ => z.Fixed y b th γ rows) w.2.1) (len : c.length = z.K.f + 1)
  runs : z.Runs D S y y.olds (fun j r => r.step = 8 ∧ r.th = th ∧ r.point - r.mask.1 = poly c ((z.ring D).pt j.index)) w.2.1
  heard : z.Heard D y 7 th y.olds (fun i l => .vec ((z.ring D).spread (z.K.f + 1) (poly c ((z.ring D).pt i.index)) l.index)) w.2.1
structure AtPass (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (c : List T.V) (w : Stage T X) : Prop extends z.Base D C A S y w where
  news : z.Runs D S y (roles ∅ y.S') (fun _ => z.Fixed y b th γ rows) w.2.1
  runs : z.Runs D S y y.olds (fun j r => r.step = 9 ∧ r.th = th ∧ r.opening = (z.ring D).spread (z.K.f + 1) (c.headD 0) j.index) w.2.1
  heard : z.Heard D y 8 th y.olds (fun i _ => .vec ((z.ring D).spread (z.K.f + 1) (c.headD 0) i.index)) w.2.1
structure AtStore (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (o : T.V) (w : Stage T X) : Prop extends z.Base D C A S y w where
  news : z.Runs D S y (roles ∅ y.S') (fun _ => z.Fixed y b th γ rows) w.2.1
  runs : z.Runs D S y y.olds (fun _ r => r.step = 10 ∧ r.th = th ∧ r.offset = o) w.2.1
end Move

variable {D C A S z y b} {q q' n : ℕ} {Inv : (Pos T → Val T) → Stage T X → Prop} {c : Led T X (Outcome T)}
theorem Move.Ends.imp {Inv'} (h : z.Ends D C A S q c Inv) (e : ∀ t w, Inv' t w → Inv t w) : z.Ends D C A S q c Inv' :=
  h.mono le_rfl (fun _ h => h) (fun t w _ => e t w) fun _ _ _ h => h
theorem Move.Ends.le (h : z.Ends D C A S q c Inv) (e : q ≤ q') : z.Ends D C A S q' c Inv := h.mono e (fun _ h => h) (fun _ _ _ h => h) fun _ _ _ h => h
/-- The run stops on a finding. -/
theorem Move.Ends.stopIf {out : Found} {i} (fair : ∀ t w, Inv t w → z.Base D C A S y w ∧ Just S A z.good y.cast out) (h : out = [] → z.Ends D C A S q c Inv) :
    z.Ends D C A S q (@ite _ (out ≠ []) i (y.stop out) c) Inv :=
  .ite (fun ne => .pure fun t w _ a => (fair t w a).1.stop (fair t w a).2 (by simp [ne])) fun e => h (not_not.1 e)
/-- One round, with the turn of the adversary. What follows reads what is seen of the state. -/
theorem Move.Ends.round (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {l x} (acts : Acted D C n (fun _ => True) (doAll D C A z.good l x))
    {f : List (Role × Option (List (Val T))) → State T × X → Led T X (Outcome T)} (seen : ∀ r s m, f r (s, m) = f r (s.seen, m))
    {Mid : List (Role × Option (List (Val T))) → (Pos T → Val T) → Stage T X → Prop}
    (go : ∀ t w r w₁ w₂, Inv t w → Goes (On t) (doAll D C A z.good l x) w r w₁ →
      Goes (On t) (gap D C A z.invite z.good (fun j => some (y.num j)) r) w₁ () w₂ → SharesTrue D w₁.2.1 → Mid r t w₂)
    (h : ∀ r s m, z.Ends D C A S q' (f r (s, m)) fun t w => Mid r t w ∧ w.2.1.seen = s) :
    z.Ends D C A S (n + (q + q')) (doAll D C A z.good l x >>= fun r => z.turn D C A y r >>= f r) Inv := by
  refine Enacts.bind (Mid := fun _ _ => True) (acts.shows (Post := fun t r w₁ => ∃ w, Inv t w ∧ Goes (On t) (doAll D C A z.good l x) w r w₁ ∧
    SharesTrue D w₁.2.1) fun t w r w₁ _ a e g => ⟨w, a, e, g⟩) (fun _ _ _ _ _ => trivial) fun r => ?_
  simp only [Move.turn, bind_assoc, pure_bind]
  refine Enacts.bind (Mid := fun _ _ => True) ((Acted.gap hA).shows (Post := fun t _ w => Mid r t w) fun t w₁ _ w₂ _ ⟨w, a, e, g⟩ e' _ => go t w r w₁ w₂ a e e' g)
    (fun _ _ _ _ _ => trivial) fun _ => .now (fun w _ => congrFun (seen r _ _) w) fun s => .memory fun m => ?_
  exact (h r s m).mono le_rfl (fun _ _ => trivial) (fun t w p a => ⟨a, p.1.2⟩) fun _ _ _ h => h
/-- Complaints of the old roles on tags under the label `n`. -/
theorem Move.Ends.blame (hH : Injective D.H) {s : State T} {m : X} {th} {from_ : List Role} {e : Role → Role → Entry T} {bad : Role → Role → Bool} {i : (x : Found) → Decidable (x ≠ [])}
    (form : ∀ l i, i ∈ y.cast → (bad l i = true ↔ i ∈ from_ ∧ i ≠ l ∧ y.valid D A z.good s m n th i l (e i l) = false)) (sub : ∀ i ∈ from_, i ∈ y.cast)
    (pre : ∀ t w, Inv t w → z.Base D C A S y w ∧ w.2.1.logs = s.logs ∧ z.Runs D S y y.olds (fun _ r => r.Waits) w.2.1 ∧ ∀ i ∈ from_, z.good i = true →
      ∀ l ∈ y.olds, i ≠ l → ((y.leaf l i).tagKey, D.H (.tag n i l th (y.leaf i l).ct (e i l))) ∈ w.2.1.logs.tags)
    (h : z.Ends D C A S q c fun t w => Inv t w ∧ z.Heard D y n th from_ e w.2.1) :
    z.Ends D C A S q (complaints D C A z.invite z.good y y.olds bad >>= fun blamed => @ite _ (blamed ≠ []) (i blamed) (y.stop blamed) c) Inv := by
  refine Move.Ends.le (Enacts.bind (Mid := fun _ _ => True) (Acted.complaints.shows (Post := fun t out w => (z.Base D C A S y w ∧ Just S A z.good y.cast out) ∧
    (out = [] → Inv t w ∧ z.Heard D y n th from_ e w.2.1)) fun t w out w' _ a g _ => ?_) (fun _ _ _ _ _ => trivial) fun out =>
      Move.Ends.stopIf (fun _ _ a => a.1) fun e => h.imp fun _ _ a => a.2 e) (by omega)
  obtain ⟨base, logs, runs, tags⟩ := pre t w a
  have valid {i l} : y.valid D A z.good s m n th i l (e i l) = y.valid D A z.good w.2.1 m n th i l (e i l) := by
    simp only [Talk.valid, State.Tagged, State.Knows, logs]
  obtain ⟨a₁, a₂, a₃, a₄⟩ := g.complaints hH base.reached base.apart (roles_nodup ..) (fun l h => (mem_olds.1 h).2)
    (fun l h g => ⟨(mem_olds.1 h).1, fun i hi c => base.peer hi ((form l i hi).1 c).2.1 (.inr (mem_olds.1 h).1), runs l h g⟩) fun l h i hi g =>
      Bool.eq_false_iff.2 fun c => let ⟨u, v, x⟩ := (form l i hi).1 c; by rw [valid, (Talk.valid_good g).2 (tags i u g l h v)] at x; cases x
  refine ⟨⟨base.calm a₁ a₂, a₃⟩, fun c => ?_⟩
  obtain ⟨rfl, no⟩ := a₄ c
  refine ⟨a, fun l h g i hi ne => Talk.valid_tagged (valid.symm.trans (by_contra fun c => ?_))⟩
  cases (no l h g i (sub i hi)).symm.trans ((form l i (sub i hi)).2 ⟨hi, ne, Bool.eq_false_iff.2 c⟩)

end KeyMoves
