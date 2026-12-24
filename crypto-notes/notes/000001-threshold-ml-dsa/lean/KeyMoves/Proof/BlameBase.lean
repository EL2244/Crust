import KeyMoves.Proof.BlameCode
import KeyMoves.Proof.BlameActed
import KeyMoves.Proof.LeadTalk
import KeyMoves.Proof.LeadDecode

/-! # What holds between the rounds of a resharing -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} (D : Design T) (C : Picks T) (A : Cheats T X) (S : Prop) (z : Move T) (y : Talk T) (t : Pos T → Val T)

namespace Move
/-- What rounds 0 and 1 have left. The premise of the move holds if `S` does, and at most `f` invited old lines are not good. -/
structure Start (w : Stage T X) : Prop where
  (nodup : y.cast.Nodup) (invited : ∀ l ∈ y.cast, l ∈ z.invite.invited) (apart : Apart z.invite z.good y.cast y.num)
  (fair : Just S A z.good z.invite.invited y.found) (split : ∀ l ∈ z.invite.invited, l ∈ y.cast ↔ l ∉ y.found.map (·.1))
  (many : z.K.threshold ≤ #y.S) (many' : z.K'.threshold ≤ #y.S') (reached : Reached D C w.2) (ready : S → z.Ready w.2.1)
  steady : S → A.faults = false
  few : z.K.Admissible D → #(z.I \ z.G) ≤ z.K.f
  sides : ∀ j ∈ y.cast, z.good j = true → (∀ b, (z.invite.side b).Admissible D) ∧ ∀ l ∈ z.invite.invited, ((z.invite.side l.new).line l.index).isSome
/-- The same after the task, which all good roles have taken. -/
structure Base (w : Stage T X) : Prop extends z.Start D C A S y w where
  ring : ∀ {j}, j ∈ y.cast → z.good j = true → D.at (z.invite.owner j) = z.ring D
/-- The end of a run. -/
def Closed (r : Outcome T) (w : Stage T X) : Prop := Reached D C w.2 ∧ (S → z.Ready w.2.1) ∧ Just S A z.good z.invite.invited r.1 ∧
  (S → match r.2 with | some R => ∀ j ∈ z.G', ⟨true, j⟩ ∉ r.1.map (·.1) → Stores w.2.1 z.K' R j | none => A.Timely → r.1 ≠ [])
/-- The run of the role meets `P`. It is alive, or it has ended and `S` fails. -/
def Has (j : Role) (P : Run T → Prop) (s : State T) : Prop := ∃ r, Alive D S (z.invite.owner j) (y.num j) r s ∧ y.Plays D z.invite (z.task y) j r ∧ P r
def Runs (l : List Role) (P : Role → Run T → Prop) (s : State T) : Prop := ∀ j ∈ l, z.good j = true → z.Has D S y j (P j) s
/-- Each good old role has valid tags from the other roles in the list. -/
def Heard (n : ℕ) (th : T.Name) (from_ : List Role) (e : Role → Role → Entry T) (s : State T) : Prop := ∀ l ∈ y.olds, z.good l = true → ∀ i ∈ from_, i ≠ l →
  s.Tagged D (y.leaf l i).tagKey (.tag n i l th (y.leaf i l).ct (e i l))
/-- The values of a seed, the pads, and what a role takes from a dealer. -/
abbrev clear (seed : ℕ → Key T) (i : ℕ) (l : Role) := dealtV D t (z.ring D) (seed i) z.K.f z.K'.f l
abbrev pad (i : ℕ) (l : Role) := (z.form D y (old i)).padsV D t l (old i) l (z.size l)
def taken (seed : ℕ → Key T) (dealOf : ℕ → Role → List (Cell T) × T.B) (l : Role) (i : ℕ) : List (Cell T) × T.B := if old i = l then z.clear D t seed i l else
  (List.zipWith (· - ·) (dealOf i l).1 (z.pad D y t i l).1, (dealOf i l).2 - (z.pad D y t i l).2)
abbrev rowOf (l : Role) (c : ℕ → List (Cell T) × T.B) : List (Cell T) :=
  (List.range (z.size l)).map fun h => (z.ring D).joinCell (#y.S - z.K.f) ((z.ring D).outputs y.S (#y.S - z.K.f) fun i => (c i).1.getD h 0)
abbrev shareOf (c : ℕ → List (Cell T) × T.B) : T.B := (z.ring D).joinCoin (#y.S - z.K.f) ((z.ring D).outputs y.S (#y.S - z.K.f) fun i => (c i).2)
/-- All deals have their form, and those of good roles are true. -/
structure Dealt (seed : ℕ → Key T) (dealOf : ℕ → Role → List (Cell T) × T.B) : Prop where
  len : ∀ i ∈ y.S, ∀ l ∈ y.cast, l ≠ old i → (dealOf i l).1.length = z.size l
  own : ∀ i ∈ y.S, i ∈ z.G → seed i = .seed (z.invite.owner (old i)) (y.num (old i))
  deal : ∀ i ∈ y.S, i ∈ z.G → ∀ l ∈ y.cast, l ≠ old i → (dealOf i l).1 = List.zipWith (· + ·) (z.clear D t seed i l).1 (z.pad D y t i l).1 ∧
    (l.new = false → (dealOf i l).2 = (z.clear D t seed i l).2 + (z.pad D y t i l).2)
variable (b : Board T)
abbrev row (l : Role) := z.rowOf D y l (z.taken D y t b.seed b.dealOf l)
abbrev share (l : Role) := z.shareOf D y (z.taken D y t b.seed b.dealOf l)
/-- All honest hashes were sent, and good roles have bound their rows. -/
structure Sealed (s : State T) : Prop where
  sent : ∀ j ∈ y.S', ∀ u ∈ z.K'.all.erase j, ∀ k, b.hash j u = .honest k → k ∈ s.bound.map Prod.fst
  own : ∀ j ∈ y.S', j ∈ z.G' → ∀ u ∈ z.K'.all.erase j, let salt := saltOf D (z.K'.owner j) (z.form D y ⟨true, j⟩).rid z.K' u
    b.hash j u = .honest salt ∧ (salt, poly (z.row D y t b ⟨true, j⟩) ((z.ring D).pt u)) ∈ s.bound
def Vals (j : Role) (r : Run T) : Prop := if j.new then r.row = z.row D y t b j else [r.mask] = z.row D y t b j ∧ r.share = z.share D y t b j
/-- The public values of a run from the commit point on. -/
def Fixed (th : T.Name) (γ : T.B) (rows : ℕ → List T.B) (r : Run T) : Prop :=
  r.step = 7 ∧ r.th = th ∧ r.seals = z.seals y b ∧ r.coin = γ ∧ r.rows = listed (least (z.K'.f + 1) y.S') rows
end Move

variable {D C A S z y t} {s s' : State T} {w w' w₁ w₂ : Stage T X} {i j : Role} {ok : Pos T → Val T → Prop} {P P' : Role → Run T → Prop} {l : List Role}
theorem mem_S {i : ℕ} : i ∈ y.S ↔ old i ∈ y.cast := by
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨(by rintro ⟨⟨_ | _, i⟩, ⟨a, b⟩, rfl⟩ <;> first | exact a | cases b), fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
theorem mem_S' {i : ℕ} : i ∈ y.S' ↔ ⟨true, i⟩ ∈ y.cast := by
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨(by rintro ⟨⟨_ | _, i⟩, ⟨a, b⟩, rfl⟩ <;> first | exact a | cases b), fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩
theorem mem_cast : j ∈ roles y.S y.S' ↔ j ∈ y.cast := by obtain ⟨_ | _, j⟩ := j <;> simp only [mem_roles, mem_S, mem_S'] <;> rfl
theorem mem_olds : j ∈ y.olds ↔ j.new = false ∧ j ∈ y.cast := by obtain ⟨_ | _, j⟩ := j <;> simp [mem_roles, mem_S, old, - List.mem_toFinset]
theorem mem_news : j ∈ roles ∅ y.S' ↔ j.new = true ∧ j ∈ y.cast := by obtain ⟨_ | _, j⟩ := j <;> simp [mem_roles, mem_S', - List.mem_toFinset]
theorem good_old {i : ℕ} : z.good (old i) = true ↔ i ∈ z.G := by simp [old]
theorem good_new {i : ℕ} : z.good ⟨true, i⟩ = true ↔ i ∈ z.G' := by simp
theorem Move.Ready.invited (h : z.Ready s) (g : z.good j = true) : j ∈ z.invite.invited := by
  obtain ⟨_ | _, j⟩ := j
  exacts [mem_roles.2 (h.2.2.1 (good_old.1 g)), mem_roles.2 (h.2.2.2.1 (good_new.1 g))]
theorem Move.Ready.calm {num} (h : z.Ready s) (c : Calm z.invite z.good num s s') : z.Ready s' := by
  have a {i} (hi : i ∈ z.G) := c.kept (old i) (h.invited (good_old.2 hi)) (good_old.2 hi)
  have b {i} (hi : i ∈ z.G') := c.kept ⟨true, i⟩ (h.invited (good_new.2 hi)) (good_new.2 hi)
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩, c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := h
  refine ⟨⟨a₁, fun i hi => ⟨c.seat _ _ (a₂ i hi).1, (a hi).stays.trans (a₂ i hi).2⟩, a₃, fun i hi => let ⟨G, u, v⟩ := a₄ i hi; ⟨G, c.gen _ _ u, v⟩⟩,
    ⟨b₁, fun i hi => ⟨c.seat _ _ (b₂ i hi).1, (b hi).stays.trans (b₂ i hi).2⟩, b₃, fun i hi => let ⟨G, u, v⟩ := b₄ i hi; ⟨G, c.gen _ _ u, v⟩⟩,
    c₁, c₂, c₃, c₄, c₅, c₆, fun i hi => ?_⟩
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (c₇ i hi)
  exact Option.isSome_iff_exists.2 ⟨x, (a hi).rows _ _ e⟩
theorem Move.Start.still {num} (h : z.Start D C A S y w) (r : Reached D C w'.2) (c : Still D S z.invite z.good num w.2.1 w'.2.1) : z.Start D C A S y w' :=
  { h with reached := r, ready := fun s => (h.ready s).calm (c.calm s) }
theorem Move.Start.calm {num} (h : z.Start D C A S y w) (r : Reached D C w'.2) (c : Calm z.invite z.good num w.2.1 w'.2.1) : z.Start D C A S y w' := h.still r c.still
theorem Move.Base.still {num} (h : z.Base D C A S y w) (r : Reached D C w'.2) (c : Still D S z.invite z.good num w.2.1 w'.2.1) : z.Base D C A S y w' :=
  ⟨h.toStart.still r c, h.ring⟩
theorem Move.Base.calm {num} (h : z.Base D C A S y w) (r : Reached D C w'.2) (c : Calm z.invite z.good num w.2.1 w'.2.1) : z.Base D C A S y w' := h.still r c.still
theorem Move.Start.halt {out} (h : z.Start D C A S y w) (f : Just S A z.good y.cast out) (ne : S → A.Timely → y.found ++ out ≠ []) :
    z.Closed D C A S (y.found ++ out, none) w := ⟨h.reached, h.ready, h.fair.append (f.mono h.invited), ne⟩
theorem Move.Base.stop {out} (h : z.Base D C A S y w) (f : Just S A z.good y.cast out) (ne : y.found ++ out ≠ []) : z.Closed D C A S (y.found ++ out, none) w :=
  h.halt f fun _ _ => ne
/-- On timely links all good roles go on. -/
theorem Move.Start.goes (h : z.Start D C A S y w) (s : S) (t : A.Timely) (g : z.good j = true) : j ∈ y.cast :=
  (h.split j ((h.ready s).invited g)).2 fun c => let ⟨u, a, b⟩ := List.mem_map.1 c; let ⟨x, i, e⟩ := ((h.fair u a).2 (b ▸ g)).2 s; nomatch e.symm.trans (t x i)
theorem Move.Has.lasts {P : Run T → Prop} (h : z.Has D S y j P s) (k : Lasts D S (z.invite.owner j) (some (y.num j)) s s') : z.Has D S y j P s' :=
  let ⟨r, a, b⟩ := h; ⟨r, a.lasts k, b⟩
theorem Move.Has.kept {P : Run T → Prop} (h : z.Has D S y j P s) (k : Kept (z.invite.owner j) (some (y.num j)) s s') : z.Has D S y j P s' := h.lasts k.lasts
theorem Move.Has.imp {P P' : Run T → Prop} (h : z.Has D S y j P s) (e : ∀ r, P r → P' r) : z.Has D S y j P' s := let ⟨r, a, b, c⟩ := h; ⟨r, a, b, e r c⟩
theorem Move.Runs.imp (h : z.Runs D S y l P s) (e : ∀ j ∈ l, z.good j = true → ∀ r, P j r → P' j r) : z.Runs D S y l P' s := fun j a g => (h j a g).imp (e j a g)
theorem Move.Heard.before {n th e} (h : z.Heard D y n th l e s) (c : Before s s') : z.Heard D y n th l e s' := fun l a g i b n => c.tagged (h l a g i b n)
theorem Move.Sealed.before {b} (h : z.Sealed D y t b s) (c : Before s s') : z.Sealed D y t b s' :=
  ⟨fun j a u e k f => (c.bound.map _).subset (h.sent j a u e k f), fun j a g u e => (h.own j a g u e).imp_right (c.bound.subset ·)⟩
theorem Move.Start.peer (h : z.Start D C A S y w) (hi : i ∈ y.cast) (ne : i ≠ j) (nn : i.new = false ∨ j.new = false) : i ∈ z.invite.peers j :=
  mem_peers.2 ⟨h.invited i hi, ne, fun c => by rcases nn with e | e <;> simp [e] at c⟩

/-- What the premise gives of both committees. -/
theorem Move.Start.sizes (h : z.Start D C A S y w) (s : S) : z.K.Ok D ∧ z.K'.Ok D ∧ y.S ⊆ z.K.all ∧ y.S' ⊆ z.K'.all ∧ z.G ⊆ z.K.all ∧ z.G' ⊆ z.K'.all := by
  obtain ⟨tr, r⟩ := h.reached
  obtain ⟨⟨⟨i, hi⟩, a₂, -⟩, ⟨⟨j, hj⟩, b₂, -⟩, c₁, c₂, -, -, c₅, c₆, -⟩ := h.ready s
  have u {i} (hi : i ∈ z.I) : i ∈ z.K.all := let ⟨_, e⟩ := Option.isSome_iff_exists.1 (c₅ i hi); Com.mem_all_of_line e
  have v {i} (hi : i ∈ z.I') : i ∈ z.K'.all := let ⟨_, e⟩ := Option.isSome_iff_exists.1 (c₆ i hi); Com.mem_all_of_line e
  exact ⟨(r.seat_ok (.head _) (a₂ i hi).1).2.2.2.1, (r.seat_ok (.head _) (b₂ j hj).1).2.2.2.1, fun i hi => u (mem_roles.1 (h.invited _ (mem_S.1 hi))),
    fun i hi => v (mem_roles.1 (h.invited _ (mem_S'.1 hi))), fun i hi => u (c₁ hi), fun i hi => v (c₂ hi)⟩
/-- What one good role that goes on gives of the old committee. -/
theorem Move.Start.olds (h : z.Start D C A S y w) (hj : j ∈ y.cast) (g : z.good j = true) : z.K.Ok D ∧ y.S ⊆ z.K.all ∧ #(y.S \ z.G) ≤ z.K.f :=
  let ⟨a, b⟩ := h.sides j hj g
  ⟨(a false).1, fun i hi => let ⟨_, e⟩ := Option.isSome_iff_exists.1 (b _ (h.invited _ (mem_S.1 hi))); Com.mem_all_of_line e,
    (card_le_card (sdiff_subset_sdiff (fun _ hi => mem_roles.1 (h.invited _ (mem_S.1 hi))) Subset.rfl)).trans (h.few (a false))⟩
theorem Talk.Plays.rows {r} (a : y.Plays D z.invite (z.task y) j r) : r.Rows z.K z.K' ∧ r.sets = (y.S, y.S') ∧ r.others = y.olds.filter (· ≠ j) :=
  ⟨⟨_, _, _, _, a.invite⟩, a.sets, by rw [Run.others, a.sets, a.me]; rfl⟩

/-- One round: an act for each good role in the list, and the turn of the adversary. A run that has acted is alive before this turn. -/
theorem Move.Base.roundAt (hH : Injective D.H) (h : z.Base D C A S y w) {x r u r'} (e₁ : Goes ok (doAll D C A z.good l x) w r w₁)
    (e₂ : Goes ok (gap D C A z.invite z.good (fun j => some (y.num j)) r') w₁ u w₂) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ y.cast)
    (acts : ∀ j, Aims (x j) (z.invite.owner j) (y.num j)) {F : State T → Prop} {Q : Role → List (Val T) → Run T → Prop} {G : Role → State T → Prop}
    (runs : ∀ j ∈ l, z.good j = true → A.late w.1 j = false → z.Has D S y j (P j) w.2.1) (now : F w.2.1) (keepF : ∀ s s', Before s s' → F s → F s')
    (keepG : ∀ j s s', Before s s' → G j s → G j s')
    (one : ∀ j ∈ l, z.good j = true → ∀ k s r, F s → s.Live D (z.invite.owner j) (y.num j) r → y.Plays D z.invite (z.task y) j r → P j r →
      Sure (step D C k (x j) s) ∧ ∀ o s', Leads ok (step D C k (x j) s).run (some (o, s')) → ∃ r', (s'.place (z.invite.owner j)).runs (y.num j) = some r' ∧
        r.Next D s (z.invite.owner j) (y.num j) (x j) r' ∧ Q j o r' ∧ G j s')
    (hit : ∀ j, (x j).Touches (z.invite.owner j) (y.num j) ∧ (x j).fault = false := by exact fun _ => ⟨⟨rfl, rfl⟩, rfl⟩) :
    z.Base D C A S y w₂ ∧ Before w.2.1 w₂.2.1 ∧ Just S A z.good y.cast (refused r) ∧
      (∀ j ∈ y.cast, j ∉ l → z.good j = true → Lasts D S (z.invite.owner j) (some (y.num j)) w.2.1 w₂.2.1) ∧
      ∀ j ∈ l, z.good j = true → (sentBy r j = none ∧ refused r ≠ [] ∧ (S → ∃ x j, A.late x j = true)) ∨
        ∃ o, sentBy r j = some o ∧ ∃ r', w₁.2.1.Live D (z.invite.owner j) (y.num j) r' ∧
          Alive D S (z.invite.owner j) (y.num j) r' w₂.2.1 ∧ y.Plays D z.invite (z.task y) j r' ∧ Q j o r' ∧ G j w₂.2.1 := by
  obtain ⟨a₁, -, a₂, a₃, a₄⟩ := e₁.doAllIf (S := S) hH h.reached h.apart nd sub acts (P := fun j s => F s ∧ z.Has D S y j (P j) s)
    (Q := fun j o s => (∃ r', s.Live D (z.invite.owner j) (y.num j) r' ∧ y.Plays D z.invite (z.task y) j r' ∧ Q j o r') ∧ G j s)
    (fun j a g b => ⟨now, runs j a g b⟩) (fun j s s' k a => ⟨keepF _ _ k.toBefore a.1, a.2.kept k⟩)
    (fun j o s s' k ⟨⟨r', a, b⟩, c⟩ => ⟨⟨r', k.live a, b⟩, keepG _ _ _ k.toBefore c⟩) fun j a g k s tr trace ⟨f, r, alive, plays, p⟩ =>
      ⟨fun s => (one j a g k _ r f (alive.live s) plays p).1, fun o s' e =>
        have live := alive.resolve_right fun c => let ⟨_, l⟩ := (Can.did e.can).touched (hit j).1 (hit j).2; c.2.not_live l
        let ⟨r', run, next, u, v⟩ := (one j a g k s r f live plays p).2 o s' e
        ⟨⟨r', ((Can.did e.can).kept hH trace (n := none) ⟨by rw [(acts j).2.1]; nofun, nofun⟩).lives live run, plays.next next, u⟩, v⟩⟩
  obtain ⟨b₁, b₂⟩ := e₂.gapMay hH a₁ h.steady
  refine ⟨h.still b₁ (a₂.none.still.trans b₂.none), a₂.toBefore.trans b₂.toBefore, a₃.mono sub, fun j a n g => ?_, fun j a g => ?_⟩
  · have := a₂.kept j (h.invited j a) g
    rw [if_pos ⟨a, fun c => n c.1⟩] at this
    exact this.lasts.trans (b₂.lasts j (h.invited j a) g)
  · obtain ⟨e, m, late⟩ | ⟨o, e, ⟨r', u, v, p⟩, q⟩ := a₄ j a g
    · exact .inl ⟨by rw [sentBy, e]; rfl, List.ne_nil_of_mem m, late⟩
    · exact .inr ⟨o, by rw [sentBy, e]; rfl, r', u, Alive.lasts (.inl u) (b₂.lasts j (h.invited j (sub j a)) g), v, p, keepG _ _ _ b₂.toBefore q⟩
theorem Move.Base.round (hH : Injective D.H) (h : z.Base D C A S y w) {x r u r'} (e₁ : Goes ok (doAll D C A z.good l x) w r w₁)
    (e₂ : Goes ok (gap D C A z.invite z.good (fun j => some (y.num j)) r') w₁ u w₂) (nd : l.Nodup) (sub : ∀ j ∈ l, j ∈ y.cast)
    (acts : ∀ j, Aims (x j) (z.invite.owner j) (y.num j)) {F : State T → Prop} {Q : Role → List (Val T) → Run T → Prop} {G : Role → State T → Prop}
    (runs : ∀ j ∈ l, z.good j = true → A.late w.1 j = false → z.Has D S y j (P j) w.2.1) (now : F w.2.1) (keepF : ∀ s s', Before s s' → F s → F s')
    (keepG : ∀ j s s', Before s s' → G j s → G j s')
    (one : ∀ j ∈ l, z.good j = true → ∀ k s r, F s → s.Live D (z.invite.owner j) (y.num j) r → y.Plays D z.invite (z.task y) j r → P j r →
      Sure (step D C k (x j) s) ∧ ∀ o s', Leads ok (step D C k (x j) s).run (some (o, s')) → ∃ r', (s'.place (z.invite.owner j)).runs (y.num j) = some r' ∧
        r.Next D s (z.invite.owner j) (y.num j) (x j) r' ∧ Q j o r' ∧ G j s')
    (hit : ∀ j, (x j).Touches (z.invite.owner j) (y.num j) ∧ (x j).fault = false := by exact fun _ => ⟨⟨rfl, rfl⟩, rfl⟩) :
    z.Base D C A S y w₂ ∧ Before w.2.1 w₂.2.1 ∧ Just S A z.good y.cast (refused r) ∧
      (∀ j ∈ y.cast, j ∉ l → z.good j = true → Lasts D S (z.invite.owner j) (some (y.num j)) w.2.1 w₂.2.1) ∧
      ∀ j ∈ l, z.good j = true → (sentBy r j = none ∧ refused r ≠ [] ∧ (S → ∃ x j, A.late x j = true)) ∨
        ∃ o, sentBy r j = some o ∧ z.Has D S y j (Q j o) w₂.2.1 ∧ G j w₂.2.1 :=
  let ⟨a, b, c, d, e⟩ := h.roundAt hH e₁ e₂ nd sub acts runs now keepF keepG one hit
  ⟨a, b, c, d, fun j m g => (e j m g).imp_right fun ⟨o, u, r', _, v, p, q, f⟩ => ⟨o, u, ⟨r', v, p, q⟩, f⟩⟩

end KeyMoves
