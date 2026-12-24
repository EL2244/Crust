import KeyMoves.Proof.Course
import KeyMoves.Proof.Algebra

/-! # Secrets that move with the table

If the table moves by `δ` and the secrets of the places by a `Shift`, then under the linear conditions `Compat` each step gives the same values and tests. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (C : Picks T)

/-! ## Values of the code that reads the table -/
section Values
variable (t : Pos T → Val T)
def dealtV (R : Rings T) (seed : Key T) (f f' : ℕ) (l : Role) : List (Cell T) × T.B :=
  let x := R.pt l.index; let coef (a b : ℕ) := (t (some seed, D.H (.coef (min a b) (max a b)))).1
  if l.new then ((List.range (f' + 1)).map fun b => poly ((List.range (f' + 1)).map (coef · b)) x, 0) else
    ([poly (coef 0 0 :: (List.range f).map fun a => (t (some seed, D.H (.low a))).1) x],
      poly ((List.range (f + 1)).map fun a => (t (some seed, D.H (.coin a))).1.2) x)
def Run.padsV (r : Run T) (l i j : Role) (c : ℕ) : List (Cell T) × T.B :=
  ((List.range c).map fun h => (t (some (r.key D l), D.H (.deal r.rid i j h))).1, (t (some (r.key D l), D.H (.coinPad r.rid i j))).1.2)
variable {M : Type} [AddCommGroup M]
def Setup.drawnV [Module T.A M] (s : Setup T) (R : Rings T) (su : T.Name) (y : Layout) (j : ℕ) (use : Use T) (part : Val T → M) : M :=
  ((y.members.filter (j ∉ ·)).map fun U => R.off U j • part (t (some (s.node U), D.H (.seed su U use)))).sum
def Setup.paddingV (s : Setup T) (su : T.Name) (P : List ℕ) (j : ℕ) (use : PairUse T) (part : Val T → M) : M :=
  ((P.filter (· ≠ j)).map fun l => let v := part (t (some (s.pair l), D.H (.link su (min j l) (max j l) use))); if j < l then v else - v).sum
end Values

variable (T) in
/-- The amounts by which keys and secrets move. -/
structure Shift where
  key : ℕ → T.V := 0
  (point : Place → ℕ → T.V := 0) (mask : Place → ℕ → Cell T := 0) (share : Place → ℕ → T.B := 0) (row : Place → ℕ → ℕ → Cell T := 0)
  (first stored : Place → T.Name → T.V := 0) (cells filed : Place → T.Name → ℕ → Cell T := 0)
  bound : Key T → Cell T := 0
  (wire : Place → T.Name → T.V := 0) (own : Place → T.Name → T.B := 0)
variable (σ : Shift T)
def Run.shift (r : Run T) (p n : ℕ) : Run T := { r with
  point := r.point + σ.point p n, mask := if 4 ≤ r.step then r.mask + σ.mask p n else r.mask
  share := if 4 ≤ r.step then r.share + σ.share p n else r.share, row := r.row.mapIdx fun h c => c + σ.row p n h }
def Stored.shift (x : Stored T) (p : ℕ) (name : T.Name) : Stored T :=
  ⟨x.point + σ.stored p name, x.row.map fun y => (fun u => y.1 u + σ.cells p name u, y.2)⟩
def Local.shift (x : Local T) (p : ℕ) : Local T := { x with
  runs := fun n => (x.runs n).map (·.shift σ p n), firsts := fun name => (x.firsts name).map fun y => (y.1, y.2 + σ.first p name)
  rows := x.rows.map fun y => (y.1, y.2.shift σ p y.1)
  loads := fun name => (x.loads name).map fun l => { l with wire := l.wire + σ.wire p name, last := l.last.map fun y => (y.1, y.2 + σ.own p name) }
  cells := fun name j => (x.cells name j).map fun c => (c.1 + σ.filed p name j, c.2) }
def State.shift (st : State T) : State T :=
  { st with place := fun p => (st.place p).shift σ p, bound := st.bound.map fun y => (y.1, y.2 + σ.bound y.1) }

variable (k : ℕ → T.V) (t δ : Pos T → Val T) (st : State T)
/-- The conditions for one act. Those under `acc` are needed only if the act is taken. -/
def Compat (x : Act T) : Prop := let acc := (val t (step D C k x st)).isSome = true
  match x with
  | .invite p v new => acc → σ.point p (st.place p).count = match v with | .rows _ _ R .. => if new then 0 else σ.stored p R | _ => 0
  | .roots p n _ => acc → σ.mask p n = 0 ∧ σ.share p n = 0
  | .deal p n => acc → ∀ r ∈ (st.place p).runs n, ∀ old new, (∃ S R S' ticket, r.invite = .rows old S R new S' ticket) → ∀ l ∈ r.others ++ roles ∅ r.sets.2,
      let a := dealtV D δ (D.at p) (.seed p n) old.f new.f l; let b := r.padsV D δ l r.me l a.1.length
      (∀ c ∈ List.zipWith (· + ·) a.1 b.1, c = 0) ∧ (l.new = false → a.2 + b.2 = 0)
  | .bind p n _ _ => acc → ∀ r ∈ (st.place p).runs n, ∀ old new, (∃ S R S' ticket, r.invite = .rows old S R new S' ticket) →
      let R := D.at p; let S := r.sets.1; let w := #S - old.f; let c := if r.me.new then new.f + 1 else 1
      let clear (i : ℕ) : List (Cell T) × T.B := if (⟨false, i⟩ : Role) = r.me then dealtV D δ R (.seed p n) old.f new.f r.me else
        let y := r.padsV D δ ⟨false, i⟩ ⟨false, i⟩ r.me c; (y.1.map (- ·), - y.2)
      let row (h : ℕ) := R.joinCell w (R.outputs S w fun i => (clear i).1.getD h 0)
      if r.me.new then (∀ h < c, σ.row p n h = row h) ∧ σ.mask p n = 0 ∧ σ.share p n = 0 ∧
        ∀ u ∈ new.all.erase r.me.index, σ.bound (saltOf D p r.rid new u) = poly ((List.range c).map (σ.row p n)) (R.pt u)
      else σ.mask p n = row 0 ∧ σ.share p n = R.joinCoin w (R.outputs S w fun i => (clear i).2)
  | .openCoin p n _ => acc → ∀ r ∈ (st.place p).runs n, r.me.new = false → σ.share p n = 0
  | .combine p n c => ∀ r ∈ (st.place p).runs n, r.step = 5 → (r.me.new = false → σ.share p n = 0) ∧
      (acc → (∀ h < r.row.length, (D.at p).Comb (c.headD 0) (σ.row p n h) = 0) ∧ (D.at p).Comb (c.headD 0) (σ.mask p n) = 0)
  | .commit p n _ _ => ∀ r ∈ (st.place p).runs n, r.step = 6 →
      (∀ h < r.row.length, (D.at p).Comb r.coin (σ.row p n h) = 0) ∧ (D.at p).Comb r.coin (σ.mask p n) = 0
  | .openShare p n => acc → σ.point p n = (σ.mask p n).1
  | .echoShare p n _ => ∀ r ∈ (st.place p).runs n, r.step = 8 → σ.point p n = (σ.mask p n).1
  | .store p n offset _ => acc → ∀ r ∈ (st.place p).runs n, ∀ old new, (∃ S R S' ticket, r.invite = .rows old S R new S' ticket) → ∀ G ∈ (st.place p).gen,
      let name := D.H (.sheet ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩)
      (∀ u, σ.cells p name u = poly ((List.range r.row.length).map (σ.row p n)) ((D.at p).pt u)) ∧ σ.stored p name = (σ.cells p name 0).1
  | .answer p q => acc → ∀ K j, (st.place p).seat = some (K, j) → q.asker ≠ j → (K.line q.asker).isSome → ∀ y ∈ (st.place p).rows, y.1 ∈ q.names →
      y.2.row.isSome → let ct := (st.place p).toward p K q.asker; (δ (some ct.secret, D.H (.cellPad q p y.1 ct))).1 = - σ.cells p y.1 q.asker
  | .file p n a => acc → ∀ q j K u, (st.place p).asked n = some (q, j) → (st.place p).seat = some (K, u) → q.K = K → ∀ ct ∈ a.ct, ∀ y ∈ a.cells,
      y.1 ∈ q.names → σ.filed p y.1 j = - (δ (some (ct.open p), D.H (.cellPad q q.ct.target y.1 ct))).1
  | .mend p s X Q => ∀ K u G, (st.place p).seat = some (K, u) → (st.place p).gen = some G → let name := D.H (.sheet s)
      s.key = G.key → K.f + 1 ≤ #X → (∀ j ∈ X, (K, j, name, G.key) ∈ (st.place p).claims) →
      (∀ j ∈ Q, ∀ c ∈ (st.place p).cells name j, (D.at p).Comb s.coin (σ.filed p name j) = 0 ∧
        (∀ salt ∈ c.2, s.meets (st.shift σ) j u salt (c.1 + σ.filed p name j) = s.meets st j u salt c.1) ∧
        s.meets (st.shift σ) u j (saltOf D p s.rid K j) (c.1 + σ.filed p name j) = s.meets st u j (saltOf D p s.rid K j) c.1) ∧
      (acc → (∀ y, σ.cells p name y = (D.at p).through Q (σ.filed p name) ((D.at p).pt y)) ∧ σ.stored p name = (σ.cells p name 0).1)
  | .keepFirst p g => acc → ∀ b ∈ st.births g, ∀ K j, (st.place p).seat = some (K, j) →
      σ.first p (b.kid D g) = (D.rings K.setting.profile).off (if b.dealer then C.plus K else C.star D K b.kind b.L) j • σ.key g
  | .badPoint _ g j => acc → ∀ b ∈ st.births g, (D.rings b.K.setting.profile).off (if b.dealer then C.plus b.K else C.star D b.K b.kind b.L) j • σ.key g = 0
  | .takeGenesis p => acc → ∀ G ∈ st.gens (D.home p).1, ((st.place p).firsts G.kid).isSome → σ.stored p G.kid = σ.first p G.kid
  | .bare p R su | .vouch p R su _ => ∀ s ∈ (st.place p).setups su, ∀ K j, (st.place p).seat = some (K, j) → s.admitted = true → s.kind = .whole →
      ((st.place p).rows.lookup R).isSome → σ.stored p R = s.drawnV D δ (D.at p) su (D.forest s.K s.kind s.L) j (.shift R) (·.1.1)
  | .sendTerm p o => acc → ∀ s ∈ (st.place p).setups o.su, ∀ K j, (st.place p).seat = some (K, j) → let name := D.H (.order o)
      σ.wire p name = σ.stored p o.source - s.drawnV D δ (D.at p) o.su (D.forest s.K s.kind s.L) j (.mask name) (·.1.1) ∧
      (D.at p).weight o.preparers.toFinset j 0 • σ.wire p name + s.paddingV D δ o.su o.preparers j (.pad name) (·.1.1) = 0
  | .sendVerdict p name e => acc → ∀ l ∈ (st.place p).loads name, ∀ s ∈ (st.place p).setups l.order.su, ∀ K j, (st.place p).seat = some (K, j) →
      let R := D.at p; let g := D.H (.chain name e); let α := (t (some .common, D.H (.weights g))).2; let y := D.forest s.K s.kind s.L
      let z := R.weigh α (l.wire - e); let P := l.order.preparers
      (δ (some .common, D.H (.weights g))).2 = 0 ∧ ∀ v, v ∈ P ∨ v = j →
        let b := s.drawnV D t R l.order.su y j (.blind name v) (·.1.2); let b' := s.drawnV D δ R l.order.su y j (.blind name v) (·.1.2)
        R.weight P.toFinset j 0 • ((b + b') * (z + R.weigh α (σ.wire p name)) - b * z) + s.paddingV D δ l.order.su P j (.verdict g v) (·.1.2) =
          if v = j then σ.own p name else 0
  | .testVerdict p name _ => acc → σ.own p name = 0
  | .look key w => acc → δ (some key, D.H w) = 0
  | .openSeal salt => acc → σ.bound salt = 0
  | .weights o e => acc → δ (some .common, D.H (.weights (D.H (.chain (D.H (.order o)) e)))) = 0
  | .testCell p s X j => ∀ K u G, (st.place p).seat = some (K, u) → (st.place p).gen = some G → let name := D.H (.sheet s)
      s.key = G.key → K.f + 1 ≤ #X → (∀ j ∈ X, (K, j, name, G.key) ∈ (st.place p).claims) →
      ∀ c ∈ (st.place p).cells name j, (D.at p).Comb s.coin (σ.filed p name j) = 0 ∧
        (∀ salt ∈ c.2, s.meets (st.shift σ) j u salt (c.1 + σ.filed p name j) = s.meets st j u salt c.1) ∧
        s.meets (st.shift σ) u j (saltOf D p s.rid K j) (c.1 + σ.filed p name j) = s.meets st u j (saltOf D p s.rid K j) c.1
  | .point p R => acc → σ.stored p R = 0
  | .piece p kid U => acc → ∀ w ∈ (st.place p).works kid, ∀ s ∈ (st.place p).setups w.su, (δ (some (s.node U), D.H (.seed w.su U w.use))).1.1 = 0
  | .stream p su U use => acc → ∀ s ∈ (st.place p).setups su, δ (some (s.node U), D.H (.seed su U use)) = 0
  | .link p su l n => acc → ∀ s ∈ (st.place p).setups su, ∀ K j, (st.place p).seat = some (K, j) →
      δ (some (s.pair l), D.H (.link su (min j l) (max j l) (.other n))) = 0
  | _ => True
/-- The conditions in the worlds that answer reads from what was named. -/
def CompatMid (x : Act T) : Prop := match x with
  | .point p name => ∀ K j G, (st.place p).seat = some (K, j) → (st.place p).gen = some G → ∀ row ∈ (st.place p).rows.lookup name,
      namedPoints D C (st.shift σ) K G (row.shift σ p name) = namedPoints D C st K G row
  | .piece p kid _ => ∀ w ∈ (st.place p).works kid, ∀ s ∈ (st.place p).setups w.su, s.admitted = true → ∀ X, X ≠ C.star D s.K s.kind s.L → ∀ key,
      (δ (some key, D.H (.seed w.su X w.use))).1.1 = 0
  | .stream p su U use => ∀ s ∈ (st.place p).setups su, s.admitted = true → Readable D C s U use → ∀ key, δ (some key, D.H (.seed su U use)) = 0
  | x => Compat D C σ k t δ st x
end KeyMoves
