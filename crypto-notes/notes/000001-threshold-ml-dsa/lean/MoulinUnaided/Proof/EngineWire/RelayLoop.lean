import MoulinUnaided.Proof.EngineWire.RelayWire
import MoulinUnaided.Proof.EngineWitness.EnterLoop
/-! # Rounds of the relay -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew echoAt Deaf Ahead Keeps together_round common_congr held_congr)
variable {G : Setup} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {β γ : Type}
attribute [local irreducible] ZMod

abbrev Spot (Γ : Suite G) := Desk G × Parties G × Tosses.State Γ.plan
variable (ρ s L) in
def Mv (p : Player (Fc G) Γ β) (a : Spot Γ) (y : β) (b : Spot Γ) : Prop := Go ρ s (p.serve (wire L s.W) a.1) a.2.1 a.2.2 (y, b.1) b.2.1 b.2.2
theorem Mv.pure (y : β) (a : Spot Γ) : Mv ρ s L (pure y) a y a := Go.pure _
theorem Mv.bind {p : Player (Fc G) Γ β} {f : β → Player (Fc G) Γ γ} {a b c y y'} (h : Mv ρ s L p a y b) (h' : Mv ρ s L (f y) b y' c) :
    Mv ρ s L (p >>= f) a y' c := by unfold Mv; rw [serve_seq]; exact Go.bind h h'
theorem mv_call {x : Move (Fc G) Γ} {a b : Spot Γ} {y} (h : Go ρ s (wire L s.W x a.1) a.2.1 a.2.2 (y, b.1) b.2.1 b.2.2) :
    Mv ρ s L (call x) a y b := Go.bind h (Go.pure _)
theorem play_turn {l : List (Party G)} (hl : l.Nodup) (d : β) (f : ℕ → Party G → Player (Fc G) Γ β) (I : ℕ → Spot Γ → Prop)
    (Q : ℕ → β → Spot Γ → Prop) (step : ∀ c j st, l[c]? = some j → I c st → ∃ y st', Mv ρ s L (f c j) st y st' ∧
      I (c + 1) st' ∧ Q c y st' ∧ ∀ c' < c, ∀ y', Q c' y' st → Q c' y' st') {st} (h0 : I 0 st) :
    ∃ r st', Mv ρ s L (turn l d f) st r st' ∧ I l.length st' ∧ ∀ c j, l[c]? = some j → Q c (r j) st' := by
  have aux : ∀ (l₂ : List (Party G)) n st, (∀ k, l₂[k]? = l[n + k]?) → n + l₂.length = l.length → I n st → ∃ ys st',
      Mv ρ s L ((l₂.zipIdx n).mapM fun x => f x.2 x.1) st ys st' ∧ I l.length st' ∧
      ys.length = l₂.length ∧ (∀ k y, ys[k]? = some y → Q (n + k) y st') ∧ ∀ c' < n, ∀ y', Q c' y' st → Q c' y' st' := by
    intro l₂
    induction l₂ with
    | nil => exact fun n st _ hn h => ⟨[], st, .pure _ _, by simpa using hn ▸ h, rfl, by simp, fun _ _ _ => id⟩
    | cons j l₂ ih =>
      intro n st hk hn h
      obtain ⟨y, st₁, h1, h2, h3, h4⟩ := step n j st (by simpa using (hk 0).symm) h
      obtain ⟨ys, st₂, g1, g2, g3, g4, g5⟩ := ih (n + 1) st₁ (fun k => by simpa [add_assoc, add_comm 1] using hk (k + 1))
        (by simp at hn; omega) h2
      refine ⟨y :: ys, st₂, ?_, g2, by simp [g3], fun k y' hy => ?_, fun c' hc y' hq => g5 c' (by omega) y' (h4 c' hc y' hq)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact h1.bind (g1.bind (.pure _ _))
      · cases k with
        | zero => obtain rfl := Option.some.inj hy; exact g5 n (by omega) _ h3
        | succ k => simpa [add_assoc, add_comm 1] using g4 k y' (by simpa using hy)
  obtain ⟨ys, st', h1, h2, h3, h4, -⟩ := aux l 0 st (by simp) (by simp) h0
  refine ⟨_, st', h1.bind (.pure _ _), h2, fun c j hj => ?_⟩
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := h4 c (ys[c]'(h3 ▸ hc)) (by simp)
  simpa [hl.idxOf_getElem, List.getD, h3, hc] using this

abbrev order (L : Limits) (G : Setup) := (made L G).old.sort (· ≤ ·)
/-- Run `c` of party `j` holds the replies `cs`, stopped at `r` and sent `y`. -/
def Placed (L : Limits) (cs : List (Common G)) (giv : Dealt) (r : Stop G (Option (Kept G))) (y : Option (Message Γ)) (st : Spot Γ) (c : ℕ)
    (j : Party G) : Prop :=
  (∃ a, st.2.1.runs[c]? = some (landed a r) ∧ a.party = j ∧ a.dg = (made L G, cs) ∧ a.given = giv) ∧
    st.1.nonces c = some (nonces (made L G)) ∧ (echoOf r = some .one → st.2.1.own c = (sentOf r).dealing j) ∧
    ∃ x, y = some (expected Γ (made L G, cs) j r x) ∧ st.1.listed c = x ∧ (echoOf r = some .final → x = []) ∧ (cs = [] → ∀ k, x.getD k 0 = 0)
theorem Placed.keep {cs giv r y c j} {st st' : Spot Γ} (h : Placed L cs giv r y st c j) (h1 : st'.2.1.runs[c]? = st.2.1.runs[c]?)
    (h2 : st'.1.nonces c = st.1.nonces c) (h3 : st'.2.1.own c = st.2.1.own c) (h4 : st'.1.listed c = st.1.listed c) :
    Placed L cs giv r y st' c j := by unfold Placed; rwa [h1, h2, h3, h4]
def Past (n : ℕ) (h : Party G) (k : ℕ) (e : Echo) : Prop := ∃ i < k, echoAt (made L G) n h i = some e
structure Board (L : Limits) (n : ℕ) (h : Party G) (cs : List (Common G)) (giv : Party G → Dealt) (r : Party G → Stop G (Option (Kept G)))
    (y : Party G → Option (Message Γ)) (st : Spot Γ) : Prop where
  passed : st.2.1.passed = []
  flat : Flat st.2.2 fun e _ => Past (L := L) n h cs.length e
  zero : ∀ j ∈ (made L G).old, ∀ k, (cs.getLast?.elim [] (·.aux j)).getD k 0 = 0
  seat : ∀ c j, (order L G)[c]? = some j → Placed L cs (giv j) (r j) (y j) st c j
theorem seat_of {j} (hj : j ∈ (made L G).old) : ∃ c : ℕ, (order L G)[c]? = some j := List.mem_iff_getElem?.1 ((mem_sort _).2 hj)
theorem echo_same {n} {i j : Party G} (hi : i ∈ (made L G).old) (hj : j ∈ (made L G).old) (k) :
    echoAt (made L G) n i k = echoAt (made L G) n j k := by simp only [echoAt, hi, hj]
theorem echo_once {n} {h : Party G} {i k e} (h1 : echoAt (made L G) n h i = some e) (h2 : echoAt (made L G) n h k = some e) : i = k := by
  unfold echoAt at h1 h2
  split_ifs at h1 h2 <;> cases h1 <;> cases h2 <;> omega
theorem expected_body (d j r x) : (expected Γ d j r x).body = (sentOf r).body ∧ (expected Γ d j r x).listed = x := by
  unfold expected; split <;> exact ⟨rfl, rfl⟩
theorem Board.tags {n h cs giv r y st} (B : Board (Γ := Γ) L n h cs giv r y st) {i j e} (hi : i ∈ (made L G).old) (hj : j ∈ (made L G).old.erase i)
    (he : echoOf (r j) = some e) : tagsFor (made L G) y i j =
      (flatStream Γ (.inl (e, j, i, between j i (made L G, cs), (y j).elim [] (·.listed)))).1 ∧ (e = .one → (y j).elim 0
      (fun m => entryFor (made L G).new j i m.sealed 0) = (sentOf (r j)).dealing i + (flatStream Γ (.inr (nameOf (made L G, cs), j, i))).2) := by
  obtain ⟨c, hc⟩ := seat_of (mem_of_mem_erase hj)
  obtain ⟨-, -, -, x, e', -⟩ := B.seat c j hc
  have ne := (ne_of_mem_erase hj).symm
  simp only [tagsFor, e', Option.elim_some, expected, he]
  exact ⟨entryFor_map (mem_erase.2 ⟨ne, mem_union_left _ hi⟩) _ _, fun q => by rw [if_pos q]; exact entryFor_map (mem_erase.2 ⟨ne, hi⟩) _ _⟩
theorem play_round {Ly n h cs giv r r' y st g} (hC : Disjoint (made L G).old G.C) (hS : #(made L G).old ≤ 256)
    (hh : (order L G).head? = some h) (B : Board (Γ := Γ) L n h cs giv r y st)
    (hr : ∀ j ∈ (made L G).old, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt (made L G) n j cs.length ∧ Deaf (j ∈ (made L G).old) m.echo k ∧
      Hops (k (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none) (i₀) :
    ∃ y' st', Mv ρ s L (round (made L G) y (Fc G) Ly i₀) st y' st' ∧ Board L n h (answerTo (made L G) y Ly :: cs)
      (fun j => if cs.length = 1 then (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) j).given else giv j) r' y' st' := by
  have ho : h ∈ (made L G).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hb : ∀ j ∈ (made L G).old ∪ (made L G).new, bodies y j = (sentOf (r j)).body := fun j hj => by
    obtain ⟨c, hc⟩ := seat_of ((mem_union.1 hj).elim id id)
    obtain ⟨-, -, -, x, e, -⟩ := B.seat c j hc
    rw [bodies, e]; exact (expected_body ..).1
  let v : Coins G × Coin := (((order L G).head?.bind fun i => (sentOf (r i)).coin).getD (0, 0, 1, 0), g)
  let P (e : Echo) (v' : Coins G × Coin) : Prop := Past (L := L) n h cs.length e ∨ echoAt (made L G) n h cs.length = some e ∧ v' = v
  set b := answerTo (made L G) y Ly
  refine Exists.elim (play_turn (ρ := ρ) (s := s) (L := L) (l := order L G) (sort_nodup ..) none (fun c i => call (Move.reply c b
      (Engine.Witness.held (made L G) Ly (bodies y) i) (sumFor (made L G) y i) (tagsFor (made L G) y i)))
    (fun c st' => st'.2.1.passed = [] ∧ Flat st'.2.2 P ∧ ∀ c' ≥ c, ∀ j, (order L G)[c']? = some j → Placed L cs (giv j) (r j) (y j) st' c' j)
    (fun c y' st' => ∀ j, (order L G)[c]? = some j → Placed L (b :: cs) (if cs.length = 1 then
      (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st' c j)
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
  have hj : j ∈ (made L G).old := (mem_sort _).1 (List.mem_of_getElem? hc)
  obtain ⟨m, k, e, hm, hd, hk, hne⟩ := hr j hj
  obtain ⟨⟨a, ha, rfl, hdg, hgiv⟩, hn, hown, x, hy, hx, -⟩ := i3 c le_rfl _ hc
  have eo (i) (hi : i ∈ (made L G).old) : echoOf (r i) = m.echo := by
    obtain ⟨m', k', e', hm', -⟩ := hr i hi
    rw [e', echoOf, hm', hm, echo_same hi hj]
  rw [e] at ha
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have key := play_reply (ρ := ρ) (s := s) (L := L) (D := D) (h := p) (r := b) (cs := cs)
    (held := Engine.Witness.held (made L G) Ly (bodies y) a.party) (sum := sumFor (made L G) y a.party) (tags := tagsFor (made L G) y a.party)
    (r' := r' a.party) (giv := if cs.length = 1 then (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) a.party).given else giv a.party)
    i2 hC hS ha rfl hdg hj hn rfl rfl (by simp only [b, answerTo, landed, hy, Option.elim_some, (expected_body ..).2]; exact hx.symm)
    (fun i => (sentOf (r i)).dealing a.party) v
    (fun e' he i hi => by rw [show (landed a (.inr (m, k))).dg = _ from hdg]; exact (B.tags hj hi ((eo i (mem_of_mem_erase hi)).trans he)).1)
    (fun q => by
      rw [show (landed a (.inr (m, k))).dg = _ from hdg]
      exact sum_congr rfl fun i hi => (B.tags hj hi ((eo i (mem_of_mem_erase hi)).trans q)).2 rfl)
    (fun e' i q => ?_) (fun e' he => ⟨fun v' q => ?_, .inr ⟨by rw [echo_same ho hj, ← hm]; exact he, rfl⟩⟩) ?_ ?_ hne
  · obtain ⟨x', D', y₁, z', p1, p2, p3, p4, p5, p6⟩ := key
    refine ⟨_, (D', _, z'), mv_call p6, ⟨i1, p4, fun c' hc' i hi => (i3 c' (by omega) i hi).keep ?_ (by rw [p2]) ?_ ?_⟩, fun j hj' => ?_,
      fun c' hc' y' hq j hj => (hq j hj).keep ?_ (by rw [p2]) ?_ ?_⟩
    any_goals first | exact List.getElem?_set_ne (by omega) | exact update_of_ne (by omega) .. | exact (congrFun p3 _).trans (update_of_ne (by omega) ..)
    obtain rfl := Option.some.inj (hc.symm.trans hj')
    exact ⟨⟨_, List.getElem?_set_self lt, rfl, rfl, rfl⟩, p2 ▸ hn, fun q => (update_self ..).trans (p5 q), x', rfl,
      (congrFun p3 _).trans (update_self ..), p1, nofun⟩
  · rw [show (landed a (.inr (m, k))).dg = _ from hdg, show view e' (made L G, cs) = (made L G, cs) from ite_self _]
    exact (congrArg Nat.cast (B.zero i q _)).trans Nat.cast_zero
  · rcases q with ⟨i, hi, q⟩ | q
    · exact absurd (echo_once q (by rw [echo_same ho hj, ← hm]; exact he)) hi.ne
    · exact q.2
  · simp only [landed, hm, Engine.Witness.Enter.echoAt_one, hgiv]
    split_ifs with q
    · rw [hown (by rw [eo _ hj, hm]; exact Engine.Witness.Enter.echoAt_one.2 q), sum_erase_add _ _ hj]; rfl
    · rfl
  · have := hd.apply (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) a.party)
      (c := if m.echo ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0))
      (x := if cs.length = 1 then (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) a.party).given else giv a.party)
      (fun q => if_pos (Engine.Witness.Enter.echoAt_one.1 (hm ▸ q))) fun _ h2 h3 => by
        obtain ⟨e', he⟩ := Option.ne_none_iff_exists'.1 h2
        have : e' ≠ .final := by rintro rfl; rw [hm, echoAt] at he; split_ifs at he <;> cases he
        rw [if_pos (by rw [he] at h3 ⊢; revert this h3; cases e' <;> simp)]
        simp [Engine.Witness.relay, e, he, v, show (sentOf (.inr (m, k))).echo = m.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' a.party)) ?_).mpr hk
    rw [Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, by simp [Engine.Witness.relay, e, sentOf, v], rfl⟩
theorem play_loop {Ly n g k h} (hC : Disjoint (made L G).old G.C) (hS : #(made L G).old ≤ 256) (hh : (order L G).head? = some h)
    (hk : ∀ j ∈ (made L G).old ∪ (made L G).new, (k j).isSome) (ls : List ℕ) : ∀ cs (past : Party G → List (Got G)) r y st,
    Board (Γ := Γ) L n h cs (fun j => (past j)[1]?.elim 0 (·.given)) r y st → Ahead (made L G) Ly g k r →
    (∀ j ∈ (made L G).old, (past j).length = cs.length ∧ (r j).Obeys (j ∈ (made L G).old)
      ((List.range' cs.length ls.length).map (echoAt (made L G) n j)) fun rs => Keeps (past j ++ rs)) →
    ∃ y' st' cs' giv r', Mv ρ s L (ls.foldlM (fun y => round (made L G) y (Fc G) Ly) y) st y' st' ∧
      Board L n h cs' giv r' y' st' ∧ ∀ j ∈ (made L G).old, r' j = .inl (k j) := by
  have ho : h ∈ (made L G).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have up {j} (hj : j ∈ (made L G).old) : j ∈ (made L G).old ∪ (made L G).new := mem_union_left _ hj
  induction ls with
  | nil =>
    intro cs past r y st B hA hO
    rcases hA with hA | hA
    · exact ⟨y, st, cs, _, r, .pure _ _, B, fun j hj => hA j (up hj)⟩
    · have h1 := hA.1 h (up ho)
      have h2 := (hO h ho).2
      rcases e : r h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
      · cases h1
      · obtain ⟨_, e, -⟩ := h2; cases e
  | cons i ls ih =>
    intro cs past r y st B hA hO
    obtain ⟨hS', n', hn'⟩ := hA.resolve_left fun hA => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h (up ho))
      have := (hO h ho).2
      rw [hA h (up ho)] at this
      simpa [List.range'] using (this a ha).1
    obtain ⟨r', h1, h2⟩ := together_round ⟨h, up ho⟩ hn' hk
    have h3 : ∀ j ∈ (made L G).old, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt (made L G) n j cs.length ∧ Deaf (j ∈ (made L G).old) m.echo k' ∧
        Hops (k' (Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) j)) (r' j) ∧
        (r' j).Obeys (j ∈ (made L G).old) ((List.range' (cs.length + 1) ls.length).map (echoAt (made L G) n j)) fun rs =>
          Keeps (past j ++ Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) j :: rs) := by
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
    obtain ⟨y', st', p1, B'⟩ := play_round (ρ := ρ) (s := s) hC hS hh B (fun j hj =>
      (h3 j hj).imp fun m => Exists.imp fun k' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Ahead.ne h2 hk (up hj)⟩) i
    have B'' : Board L n h (answerTo (made L G) y Ly :: cs) (fun j => (past j ++
        [Engine.Witness.relay (made L G) Ly g (fun i => sentOf (r i)) j])[1]?.elim 0 (·.given)) r' y' st' := by
      refine ⟨B'.passed, B'.flat, B'.zero, fun c j hc => ?_⟩
      convert B'.seat c j hc using 1
      have hl := (hO j ((mem_sort _).1 (List.mem_of_getElem? hc))).1
      rcases hp : past j with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [← hl, hp]
    obtain ⟨y₂, st₂, cs₂, giv, r₂, p2, q⟩ := ih _ _ r' y' st' B'' h2 fun j hj => by
      obtain ⟨m, k', e, hm, -, -, ho⟩ := h3 j hj
      exact ⟨by simp [(hO j hj).1], by simpa using ho⟩
    exact ⟨y₂, st₂, cs₂, giv, r₂, by rw [List.foldlM_cons]; exact p1.bind p2, q⟩
end MoulinUnaided.EngineWire.Witness
