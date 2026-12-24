import Glaze.Finer.Game.Proof.Engine.RelayWire
-- A copy of `Glaze.Game.Proof.Engine.RelayLoop` for cells of 11 bits and more signers.
/-! # Rounds of the relay of a batch -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness.Batch
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew echoAt Deaf Ahead Keeps together_round common_congr held_congr)
variable {G : Setup} {δ : Type} {X : Later G δ} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {α β γ : Type} {y₀ : Finset (Party G) × ℕ × ℕ × ℕ}
attribute [local irreducible] ZMod

/-- The first `n` messages deal nothing. -/
def Bare : ℕ → PartyProg G α → Prop
  | _, .ret _ => True
  | n, .coin _ k => ∀ i, Bare n (k i)
  | n, .ask (.draw _) k => ∀ z, Bare n (k z)
  | 0, .ask (.send _) _ => True
  | n + 1, .ask (.send m) k => m.dealing = 0 ∧ ∀ r, Bare n (k r)
theorem Bare.zero (p : PartyProg G α) : Bare 0 p := by
  induction p with
  | ret => trivial
  | coin _ _ ih => exact ih
  | ask x k ih => cases x; exacts [ih, trivial]
theorem Bare.next {c : ℕ} {m} {k : Got G → PartyProg G α} (h : Bare (2 - c) (.ask (.send m) k)) (r) : Bare (2 - (c + 1)) (k r) := by
  rcases c with _ | _ | c
  exacts [h.2 r, h.2 r, by rw [show 2 - (c + 1 + 1 + 1) = 0 by omega]; exact .zero _]
theorem Bare.hops {n} {p : PartyProg G α} {m k} (h : Bare n p) (hp : Hops p (.inr (m, k))) : Bare n (.ask (.send m) k) := by
  generalize e : (Sum.inr (m, k) : Stop G α) = r at hp
  induction hp with
  | ret => cases e
  | coin i _ ih => cases n <;> exact ih (h i) e
  | draw z _ _ ih => cases n <;> exact ih (h z) e
  | fly => cases e; exact h
theorem no_four {r : Stop G (Option (Kept G))} {old n j l Post} (h : r.Obeys old (List.map (echoAt (batch y₀) n j) l) Post) :
    echoOf r ≠ some .four := by
  rcases r with _ | ⟨m, k⟩
  · nofun
  obtain ⟨es, e, -⟩ := h
  obtain _ | ⟨i, l⟩ := l
  · cases e
  rw [echoOf, ← (List.cons.inj e).1, echoAt]
  split_ifs with _ q <;> first | exact nomatch q.1 | nofun
abbrev order (y₀ : Finset (Party G) × ℕ × ℕ × ℕ) := (batch y₀).old.sort (· ≤ ·)
/-- Run `c` of party `j` holds the replies `cs`, stopped at `r` and sent `y`. -/
def Placed (y₀ : Finset (Party G) × ℕ × ℕ × ℕ) (cs : List (Common G)) (giv : Dealt) (r : Stop G (Option (Kept G))) (y : Option (Message Γ)) (st : Spot Γ) (c : ℕ)
    (j : Party G) : Prop :=
  (∃ a, st.2.1.runs[c]? = some (landed a r) ∧ a.party = j ∧ a.dg = (batch y₀, cs) ∧ a.given = giv) ∧
    st.1.nonces c = some (nonces (batch y₀)) ∧ (echoOf r = some .one → st.2.1.own c = (sentOf r).dealing j) ∧
    ∃ x, y = some (expected Γ (batch y₀, cs) j r x) ∧ st.1.listed c = x ∧ (echoOf r = some .final → x = []) ∧ (cs = [] → ∀ k, x.getD k 0 = 0)
theorem Placed.keep {cs giv r y c j} {st st' : Spot Γ} (h : Placed y₀ cs giv r y st c j) (h1 : st'.2.1.runs[c]? = st.2.1.runs[c]?)
    (h2 : st'.1.nonces c = st.1.nonces c) (h3 : st'.2.1.own c = st.2.1.own c) (h4 : st'.1.listed c = st.1.listed c) :
    Placed y₀ cs giv r y st' c j := by unfold Placed; rwa [h1, h2, h3, h4]
def Past (y₀ : Finset (Party G) × ℕ × ℕ × ℕ) (n : ℕ) (h : Party G) (k : ℕ) (e : Echo) : Prop := ∃ i < k, echoAt (batch y₀) n h i = some e
structure Board (y₀ : Finset (Party G) × ℕ × ℕ × ℕ) (n : ℕ) (h : Party G) (cs : List (Common G)) (giv : Party G → Dealt) (r : Party G → Stop G (Option (Kept G)))
    (y : Party G → Option (Message Γ)) (st : Spot Γ) : Prop where
  passed : st.2.1.passed = []
  flat : Flat st.2.2 fun e _ => Past y₀ n h cs.length e
  zero : ∀ j ∈ (batch y₀).old, ∀ k, (cs.getLast?.elim [] (·.aux j)).getD k 0 = 0
  seat : ∀ c j, (order y₀)[c]? = some j → Placed y₀ cs (giv j) (r j) (y j) st c j
theorem seat_of {j} (hj : j ∈ (batch y₀).old) : ∃ c : ℕ, (order y₀)[c]? = some j := List.mem_iff_getElem?.1 ((mem_sort _).2 hj)
theorem echo_same {n} {i j : Party G} (hi : i ∈ (batch y₀).old) (hj : j ∈ (batch y₀).old) (k) :
    echoAt (batch y₀) n i k = echoAt (batch y₀) n j k := by simp only [echoAt, hi, hj]
theorem echo_once {n} {h : Party G} {i k e} (h1 : echoAt (batch y₀) n h i = some e) (h2 : echoAt (batch y₀) n h k = some e) : i = k := by
  unfold echoAt at h1 h2
  split_ifs at h1 h2 <;> cases h1 <;> cases h2 <;> omega
theorem expected_body (d j r x) : (expected Γ d j r x).body = (sentOf r).body ∧ (expected Γ d j r x).listed = x := by
  unfold expected; split <;> exact ⟨rfl, rfl⟩
theorem Board.tags {n h cs giv r y st} (B : Board (Γ := Γ) y₀ n h cs giv r y st) {i j e} (hi : i ∈ (batch y₀).old) (hj : j ∈ (batch y₀).old.erase i)
    (he : echoOf (r j) = some e) : tagsFor (batch y₀) y i j =
      (flatStream Γ (.inl (e, j, i, between j i (batch y₀, cs), (y j).elim [] (·.listed)))).1 := by
  obtain ⟨c, hc⟩ := seat_of (mem_of_mem_erase hj)
  obtain ⟨-, -, -, x, e', -⟩ := B.seat c j hc
  have ne := (ne_of_mem_erase hj).symm
  simp only [tagsFor, e', Option.elim_some, expected, he]
  exact entryFor_map (mem_erase.2 ⟨ne, mem_union_left _ hi⟩) _ _
theorem play_round {Ly n h cs giv r r' y st g} (hC : Disjoint (batch y₀).old G.C) (hS : #(batch y₀).old ≤ 256)
    (hh : (order y₀).head? = some h) (B : Board (Γ := Γ) y₀ n h cs giv r y st)
    (hr : ∀ j ∈ (batch y₀).old, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt (batch y₀) n j cs.length ∧ Deaf (j ∈ (batch y₀).old) m.echo k ∧
      Hops (k (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none ∧ echoOf (r' j) ≠ some .four ∧
      (cs.length = 1 → m.dealing = 0)) (i₀) :
    ∃ y' st', Mv X ρ s L (round (batch y₀) y X.K.face Ly i₀) st y' st' ∧ Board y₀ n h (answerTo (batch y₀) y Ly :: cs)
      (fun j => if cs.length = 1 then (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) j).given else giv j) r' y' st' := by
  have ho : h ∈ (batch y₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hb : ∀ j ∈ (batch y₀).old ∪ (batch y₀).new, bodies y j = (sentOf (r j)).body := fun j hj => by
    obtain ⟨c, hc⟩ := seat_of ((mem_union.1 hj).elim id nofun)
    obtain ⟨-, -, -, x, e, -⟩ := B.seat c j hc
    rw [bodies, e]; exact (expected_body ..).1
  let v : Coins G × Coin := (((order y₀).head?.bind fun i => (sentOf (r i)).coin).getD (0, 0, 1, 0), g)
  let P (e : Echo) (v' : Coins G × Coin) : Prop := Past y₀ n h cs.length e ∨ echoAt (batch y₀) n h cs.length = some e ∧ v' = v
  set b := answerTo (batch y₀) y Ly
  refine Exists.elim (play_turn (X := X) (ρ := ρ) (s := s) (L := L) (l := order y₀) (sort_nodup ..) none (fun c i => call (Move.reply c b
      (Engine.Witness.held (batch y₀) Ly (bodies y) i) (sumFor (batch y₀) y i) (tagsFor (batch y₀) y i)))
    (fun c st' => st'.2.1.passed = [] ∧ Flat st'.2.2 P ∧ ∀ c' ≥ c, ∀ j, (order y₀)[c']? = some j → Placed y₀ cs (giv j) (r j) (y j) st' c' j)
    (fun c y' st' => ∀ j, (order y₀)[c]? = some j → Placed y₀ (b :: cs) (if cs.length = 1 then
      (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st' c j)
    (st := st) ?_ ⟨B.passed, ⟨B.flat.com, B.flat.vowed, B.flat.done, fun s m v e => .inl (B.flat.toss s m v e)⟩, fun c _ => B.seat c⟩) ?_
  swap
  · rintro y' ⟨st', h1, ⟨i1, i2, -⟩, h3⟩
    refine ⟨y', st', h1, i1, ⟨i2.com, i2.vowed, i2.done, fun s m v e => ?_⟩, fun j hj k => ?_, fun c j hc => h3 c j hc j hc⟩
    · rcases i2.toss s m v e with ⟨i, hi, e⟩ | ⟨e, -⟩
      exacts [⟨i, by simp; omega, e⟩, ⟨_, by simp, e⟩]
    · rcases cs with _ | ⟨c₀, cs⟩
      · obtain ⟨c, hc⟩ := seat_of hj
        obtain ⟨-, -, -, x, e, -, -, z⟩ := B.seat c j hc
        simpa [b, answerTo, e, (expected_body ..).2] using z rfl k
      · simpa [List.getLast?_cons_cons] using B.zero j hj k
  rintro c j ⟨D, p, z⟩ hc ⟨i1, i2, i3⟩
  have hj : j ∈ (batch y₀).old := (mem_sort _).1 (List.mem_of_getElem? hc)
  obtain ⟨m, k, e, hm, hd, hk, hne, h4, -⟩ := hr j hj
  obtain ⟨⟨a, ha, rfl, hdg, hgiv⟩, hn, hown, x, hy, hx, -⟩ := i3 c le_rfl _ hc
  have eo (i) (hi : i ∈ (batch y₀).old) : echoOf (r i) = m.echo := by
    obtain ⟨m', k', e', hm', -⟩ := hr i hi
    rw [e', echoOf, hm', hm, echo_same hi hj]
  rw [e] at ha
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have key := play_reply (X := X) (ρ := ρ) (s := s) (L := L) (D := D) (h := p) (r := b) (cs := cs)
    (held := Engine.Witness.held (batch y₀) Ly (bodies y) a.party) (sum := sumFor (batch y₀) y a.party) (tags := tagsFor (batch y₀) y a.party)
    (r' := r' a.party) (giv := if cs.length = 1 then (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) a.party).given else giv a.party)
    i2 hC hS ha rfl hdg hj hn rfl rfl (by simp only [b, answerTo, landed, hy, Option.elim_some, (expected_body ..).2]; exact hx.symm)
    v
    (fun e' he i hi => by rw [show (landed a (.inr (m, k))).dg = _ from hdg]; exact (B.tags hj hi ((eo i (mem_of_mem_erase hi)).trans he)))
    (fun e' i q => ?_) (fun e' he => ⟨fun v' q => ?_, .inr ⟨by rw [echo_same ho hj, ← hm]; exact he, rfl⟩⟩) ?_ h4 ?_ hne
  · obtain ⟨x', D', y₁, z', p1, p2, p3, p4, p5, p6⟩ := key
    refine ⟨_, (D', _, z'), mv_call p6, ⟨i1, p4, fun c' hc' i hi => (i3 c' (by omega) i hi).keep ?_ (by rw [p2]) ?_ ?_⟩, fun j hj' => ?_,
      fun c' hc' y' hq j hj => (hq j hj).keep ?_ (by rw [p2]) ?_ ?_⟩
    any_goals first | exact List.getElem?_set_ne (by omega) | exact update_of_ne (by omega) .. | exact (congrFun p3 _).trans (update_of_ne (by omega) ..)
    obtain rfl := Option.some.inj (hc.symm.trans hj')
    exact ⟨⟨_, List.getElem?_set_self lt, rfl, rfl, rfl⟩, p2 ▸ hn, fun q => (update_self ..).trans (p5 q), x', rfl,
      (congrFun p3 _).trans (update_self ..), p1, nofun⟩
  · rw [show (landed a (.inr (m, k))).dg = _ from hdg, show view e' (batch y₀, cs) = (batch y₀, cs) from ite_self _]
    exact (congrArg Nat.cast (B.zero i q _)).trans Nat.cast_zero
  · rcases q with ⟨i, hi, q⟩ | q
    · exact absurd (echo_once q (by rw [echo_same ho hj, ← hm]; exact he)) hi.ne
    · exact q.2
  · simp only [landed, hm, Engine.Witness.Enter.echoAt_one, hgiv]
    split_ifs with q
    · refine sum_eq_zero fun i hi => ?_
      obtain ⟨m', k', e', -, -, -, -, -, z⟩ := hr i hi
      simp only [e', sentOf, Sum.elim_inr, z q]; rfl
    · rfl
  · have := hd.apply (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) a.party)
      (c := if m.echo ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0))
      (x := if cs.length = 1 then (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) a.party).given else giv a.party)
      (fun q => if_pos (Engine.Witness.Enter.echoAt_one.1 (hm ▸ q))) fun _ h2 h3 => by
        obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
        have : e' ≠ .final := by rintro rfl; rw [hm, echoAt] at he; split_ifs at he <;> cases he
        rw [if_pos (by rw [he] at h3 ⊢; revert this h3; cases e' <;> simp)]
        simp [Engine.Witness.relay, e, he, v, show (sentOf (.inr (m, k))).echo = m.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' a.party)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, by simp [Engine.Witness.relay, e, sentOf, v], rfl⟩
theorem play_loop {Ly n g k h} (hC : Disjoint (batch y₀).old G.C) (hS : #(batch y₀).old ≤ 256) (hh : (order y₀).head? = some h)
    (hk : ∀ j ∈ (batch y₀).old ∪ (batch y₀).new, (k j).isSome) (ls : List ℕ) : ∀ cs (past : Party G → List (Got G)) r y st,
    Board (Γ := Γ) y₀ n h cs (fun j => (past j)[1]?.elim 0 (·.given)) r y st → Ahead (batch y₀) Ly g k r →
    (∀ j ∈ (batch y₀).old, (past j).length = cs.length ∧ (r j).Obeys (j ∈ (batch y₀).old)
      ((List.range' cs.length ls.length).map (echoAt (batch y₀) n j)) fun rs => Keeps (past j ++ rs)) →
    (∀ j ∈ (batch y₀).old, ∀ m k', r j = .inr (m, k') → Bare (2 - cs.length) (.ask (.send m) k')) →
    ∃ y' st' cs' giv r', Mv X ρ s L (ls.foldlM (fun y => round (batch y₀) y X.K.face Ly) y) st y' st' ∧
      Board y₀ n h cs' giv r' y' st' ∧ ∀ j ∈ (batch y₀).old, r' j = .inl (k j) := by
  have ho : h ∈ (batch y₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have up {j} (hj : j ∈ (batch y₀).old) : j ∈ (batch y₀).old ∪ (batch y₀).new := mem_union_left _ hj
  induction ls with
  | nil =>
    intro cs past r y st B hA hO hB
    rcases hA with hA | hA
    · exact ⟨y, st, cs, _, r, .pure _ _, B, fun j hj => hA j (up hj)⟩
    · have h1 := hA.1 h (up ho)
      have h2 := (hO h ho).2
      rcases e : r h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
      · cases h1
      · obtain ⟨_, e, -⟩ := h2; cases e
  | cons i ls ih =>
    intro cs past r y st B hA hO hB
    obtain ⟨hS', n', hn'⟩ := hA.resolve_left fun hA => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h (up ho))
      have := (hO h ho).2
      rw [hA h (up ho)] at this
      simpa [List.range'] using (this a ha).1
    obtain ⟨r', h1, h2⟩ := together_round ⟨h, up ho⟩ hn' hk
    have h3 : ∀ j ∈ (batch y₀).old, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt (batch y₀) n j cs.length ∧ Deaf (j ∈ (batch y₀).old) m.echo k' ∧
        Hops (k' (Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) j)) (r' j) ∧
        (r' j).Obeys (j ∈ (batch y₀).old) ((List.range' (cs.length + 1) ls.length).map (echoAt (batch y₀) n j)) fun rs =>
          Keeps (past j ++ Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) j :: rs) := by
      intro j hj
      have g1 := hS' j (up hj)
      have g2 := (hO j hj).2
      have g3 := h1 j (up hj)
      rcases e : r j with o | ⟨m, k'⟩
      · simp [e] at g1
      rw [e] at g2
      simp only [e, Sum.elim_inr] at g3
      obtain ⟨es, e', hd, ho⟩ := g2
      obtain ⟨e1, rfl⟩ := List.cons.inj e'
      exact ⟨m, k', rfl, e1.symm, hd, g3, (ho _).hops g3⟩
    obtain ⟨y', st', p1, B'⟩ := play_round (X := X) (ρ := ρ) (s := s) hC hS hh B (fun j hj =>
      (h3 j hj).imp fun m => Exists.imp fun k' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Ahead.ne h2 hk (up hj), no_four h.2.2.2.2,
        fun q => by have := hB j hj m k' h.1; rw [q] at this; exact this.1⟩) i
    have B'' : Board y₀ n h (answerTo (batch y₀) y Ly :: cs) (fun j => (past j ++
        [Engine.Witness.relay (batch y₀) Ly g (fun i => sentOf (r i)) j])[1]?.elim 0 (·.given)) r' y' st' := by
      refine ⟨B'.passed, B'.flat, B'.zero, fun c j hc => ?_⟩
      convert B'.seat c j hc using 1
      have hl := (hO j ((mem_sort _).1 (List.mem_of_getElem? hc))).1
      rcases hp : past j with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [← hl, hp]
    obtain ⟨y₂, st₂, cs₂, giv, r₂, p2, q⟩ := ih _ _ r' y' st' B'' h2 (fun j hj => by
      obtain ⟨m, k', e, hm, -, -, ho⟩ := h3 j hj
      exact ⟨by simp [(hO j hj).1], by simpa using ho⟩) fun j hj m' k'' e' => by
      obtain ⟨m, k', e, -, -, hp, -⟩ := h3 j hj
      exact ((hB j hj m k' e).next _).hops (e' ▸ hp)
    exact ⟨y₂, st₂, cs₂, giv, r₂, by rw [List.foldlM_cons]; exact p1.bind p2, q⟩
end MoulinUnaided.EngineWire.Witness.Batch
