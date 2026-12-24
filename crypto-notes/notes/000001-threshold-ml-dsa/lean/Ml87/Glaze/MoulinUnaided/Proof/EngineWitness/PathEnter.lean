import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterLoop
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.PathMove
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumKo
-- A copy of `MoulinUnaided.Proof.EngineWitness.PathEnter`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter.At
open Classical Finset
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {H : Bytes → Out} {U : Moulin.Engine.Upper F} {ρ : Moulin.Engine.Rules G} {s : Moulin.Engine.Crs G} {w₀ : Moulin.Engine.World G}

def flight (F : Moulin.Engine.Face G) (o : ℕ) (t : Moulin.Engine.Task G) (L : Moulin.Engine.Layout G) (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) (_ : ℕ) : Relay F (Moulin.Engine.Party G → Moulin.Engine.Seen G) :=
  roll (seats t) none fun c j => Coin.call (Moulin.Engine.Move.reply (o + c) (reply o t L y) (held t L (fun j => (y j).elim {} (·.1)) j) 0)
theorem relays_eq (o) (t : Moulin.Engine.Task G) (L n) (v : F.W) : relaysAt o t L n v = (do
    let first ← roll (seats t) none fun _ j => Coin.call (Moulin.Engine.Move.start j t)
    let _ ← (List.range n).foldlM (flight F o t L) first
    Coin.call (Moulin.Engine.Move.pass o v)) := rfl
theorem seats_length (t : Moulin.Engine.Task G) : (seats t).length = #(t.old ∪ t.new) := by
  rw [← List.toFinset_card_of_nodup (seats_nodup t)]
  exact congrArg card (Finset.ext fun j => by rw [List.mem_toFinset, mem_seats])
theorem play_loop {base : U.σ → Moulin.Engine.Tossed G} {coins} (hU : Tosses H U base coins)
    {t : Moulin.Engine.Task G} {L n g k h} (hC : Disjoint (t.old ∪ t.new) G.C) (hh : (t.old.sort (· ≤ ·)).head? = some h)
    (h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ t) (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) (ls : List ℕ) : ∀ cs (past : Moulin.Engine.Party G → List (Moulin.Engine.Got G)) r y l w,
    Board w₀ t cs (fun j => (past j)[1]?.elim 0 (·.given)) r y l w → Ahead t L g k r →
    (∀ j ∈ t.old ∪ t.new, (past j).length = cs.length ∧ (r j).Obeys (j ∈ t.old)
      ((List.range' cs.length ls.length).map (echoAt t n j)) fun rs => Keeps (past j ++ rs)) →
    ∃ y' l' w' cs', ∃ (past' : Moulin.Engine.Party G → List (Moulin.Engine.Got G)), ∃ r',
      Can H U base coins ρ s (ls.foldlM (flight F w₀.runs.length t L) y) (w, l) y' (w', l') ∧
      Board w₀ t cs' (fun j => (past' j)[1]?.elim 0 (·.given)) r' y' l' w' ∧ ∀ j ∈ t.old ∪ t.new, r' j = .inl (k j) ∧
        ∀ a ∈ k j, Keeps (past' j) a := by
  have hP : h ∈ t.old ∪ t.new := mem_union_left _ ((mem_sort _).1 (List.mem_of_mem_head? hh))
  induction ls with
  | nil =>
    intro cs past r y l w B hA hO
    rcases hA with hA | hA
    · refine ⟨y, l, w, cs, past, r, can_pure _ _, B, fun j hj => ⟨hA j hj, fun a ha => ?_⟩⟩
      have := (hO j hj).2
      rw [hA j hj] at this
      simpa using (this a ha).2
    · have h1 := hA.1 h hP
      have h2 := (hO h hP).2
      rcases e : r h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
      · cases h1
      · obtain ⟨_, e, -⟩ := h2; cases e
  | cons i ls ih =>
    intro cs past r y l w B hA hO
    obtain ⟨hS, n', hn'⟩ := hA.resolve_left fun hA => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h hP)
      have := (hO h hP).2
      rw [hA h hP] at this
      simpa [List.range'] using (this a ha).1
    obtain ⟨r', h1, h2⟩ := together_round ⟨h, hP⟩ hn' hk
    have h3 : ∀ j ∈ t.old ∪ t.new, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt t n j cs.length ∧ Deaf (j ∈ t.old) m.echo k' ∧
        Hops (k' (relay t L g (fun i => sentOf (r i)) j)) (r' j) ∧
        (r' j).Obeys (j ∈ t.old) ((List.range' (cs.length + 1) ls.length).map (echoAt t n j)) fun rs =>
          Keeps (past j ++ relay t L g (fun i => sentOf (r i)) j :: rs) := by
      intro j hj
      have g1 := hS j hj
      have g2 := (hO j hj).2
      have g3 := h1 j hj
      rcases e : r j with o | ⟨m, k'⟩
      · simp [e] at g1
      rw [e] at g2
      simp only [e, Sum.elim_inr] at g3
      obtain ⟨es, e', hd, ho⟩ := g2
      obtain ⟨e1, rfl⟩ := List.cons.inj e'
      exact ⟨m, k', rfl, e1.symm, hd, g3, (ho _).hops g3⟩
    obtain ⟨y', l', w', p1, B'⟩ := play_round (ρ := ρ) (s := s) hU hC hh h₀ B fun j hj =>
      (h3 j hj).imp fun m => Exists.imp fun k' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Ahead.ne h2 hk hj⟩
    have B'' : Board w₀ t (reply w₀.runs.length t L y :: cs) (fun j => (past j ++
        [relay t L g (fun i => sentOf (r i)) j])[1]?.elim 0 (·.given)) r' y' l' w' := by
      refine ⟨B'.grown, B'.fresh, fun c j hc => ?_⟩
      convert B'.seat c j hc using 1
      have hl := (hO j (mem_seats.1 (List.mem_of_getElem? hc))).1
      rcases hp : past j with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [← hl, hp]
    obtain ⟨y₂, l₂, w₂, cs₂, past₂, r₂, p2, q⟩ := ih _ _ r' y' l' w' B'' h2 fun j hj => by
      obtain ⟨m, k', e, hm, -, -, ho⟩ := h3 j hj
      exact ⟨by simp [(hO j hj).1], by simpa using ho⟩
    refine ⟨y₂, l₂, w₂, cs₂, past₂, r₂, ?_, q⟩
    rw [List.foldlM_cons]
    exact Can.bind p1 p2

theorem play_starts {base : U.σ → Moulin.Engine.Tossed G} {coins : U.σ → Moulin.Engine.Tossed G → U.σ} {t : Moulin.Engine.Task G}
    {r : Moulin.Engine.Party G → Stop G (Option (Moulin.Engine.Kept G))} {h} (ht : t.Ok) (hC : Disjoint (t.old ∪ t.new) G.C)
    (hh : (t.old.sort (· ≤ ·)).head? = some h)
    (hR : t.to.isSome → w₀.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R) (hn : w₀.runs.length + #(t.old ∪ t.new) ≤ ρ.nb)
    (hr : ∀ j ∈ t.old ∪ t.new, Hops (crew (Moulin.Engine.scene ρ s t) j) (r j) ∧ r j ≠ .inl none) :
    ∃ y w, Can H U base coins ρ s (roll (seats t) none fun _ j => Coin.call (Moulin.Engine.Move.start j t)) (w₀, []) y (w, []) ∧
      Board w₀ t [] (fun _ => 0) r y [] w := by
  have h0 : (seats t)[0]? = some h := by rw [← List.head?_eq_getElem?, seats, List.head?_append, hh]; rfl
  refine Exists.elim (play_roll (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (seats_nodup t) none
    (fun _ j => Coin.call (Moulin.Engine.Move.start j t)) (fun c st => st.2 = [] ∧ Grown w₀ t c st.1 [] ∧ st.1.fours = w₀.fours)
    (fun c y st => ∀ j, (seats t)[c]? = some j → Placed (t, []) 0 (r j) y st.1 (w₀.runs.length + c) j)
    (st := (w₀, [])) ?_ ⟨rfl, ⟨rfl, fun _ _ => rfl, rfl, fun _ => .inl, Nat.zero_le _⟩, rfl⟩) ?_
  rotate_right
  · rintro y ⟨⟨w, l⟩, h1, ⟨rfl, i1, i3⟩, h3⟩
    exact ⟨y, w, h1, i1, fun _ => ⟨i3, rfl⟩, fun c j hc => h3 c j hc j hc⟩
  rintro c j ⟨w, l⟩ hc ⟨rfl, i1, i3⟩
  have hj := mem_seats.1 (List.mem_of_getElem? hc)
  have hl : c < #(t.old ∪ t.new) := seats_length t ▸ (List.getElem?_eq_some_iff.1 hc).1
  have len : w.runs.length = w₀.runs.length + c := i1.len
  obtain ⟨y, x, hy, p⟩ := play_start (H := H) (U := U) (base := base) (coins := coins) (l := []) (w := w) ht
    (mem_sdiff.2 ⟨hj, disjoint_left.1 hC hj⟩) (by omega) (fun e => by
      rw [Moulin.Engine.honest, honest_old hC, hh] at e
      obtain rfl := Option.some.inj e
      refine ⟨(mem_sort _).1 (List.mem_of_mem_head? hh), fun k => ?_⟩
      obtain rfl : c = 0 := by_contra fun hc0 => seat_ne h0 hc hc0 rfl
      rw [show w.runs = w₀.runs from List.ext_getElem? fun i => if hi : i < w₀.runs.length then i1.low i hi else by
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]]
      exact hR k) (hr j hj).1 (hr j hj).2
  refine ⟨_, _, p, ⟨rfl, ⟨by simp [len, add_assoc], fun c' hc' => (List.getElem?_append_left (by omega)).trans (i1.low c' hc'),
    i1.passed, i1.fours, Nat.zero_le _⟩, i3⟩, fun j' hj' => ?_, fun c' hc' y' hq j' hj' => (hq j' hj').keep ?_
    fun e => sealsAt_other (.inl (seat_ne hc hj' hc'.ne)) _ _⟩
  · obtain rfl := Option.some.inj (hc.symm.trans hj')
    exact ⟨⟨⟨j, (t, []), x, 0, none, 0, none, none⟩, by simp [← len], rfl, rfl, rfl, rfl⟩, hy,
      marks_tagged ⟨j, (t, []), x, 0, none, 0, none, none⟩ _ _ _⟩
  · exact List.getElem?_append_left (by omega)
theorem landed_eq (a : Moulin.Engine.Run G) (r) : (landed a r).party = a.party ∧ (landed a r).dg = a.dg := by
  rcases r with _ | _ <;> exact ⟨rfl, rfl⟩
theorem Board.cases {t cs giv r y l w} (B : Board w₀ t cs giv r y l w) {c b} (hb : w.runs[c]? = some b) :
    w₀.runs[c]? = some b ∨ ∃ i, c = w₀.runs.length + i ∧ (seats t)[i]? = some b.party ∧ b.dg = (t, cs) ∧
      ∃ a, b = landed a (r b.party) ∧ a.given = giv b.party := by
  by_cases hc : c < w₀.runs.length
  · exact .inl ((B.grown.low c hc).symm.trans hb)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hc)
  have hl : i < (seats t).length := by have := (List.getElem?_eq_some_iff.1 hb).1; have := B.grown.len; omega
  obtain ⟨⟨a, ha, e1, e2, -, e3⟩, -⟩ := B.seat i _ (List.getElem?_eq_getElem hl)
  obtain rfl := Option.some.inj (hb.symm.trans ha)
  rw [(landed_eq a _).1, (landed_eq a _).2, e1]
  exact .inr ⟨i, rfl, List.getElem?_eq_getElem hl, e2, a, rfl, e3⟩
theorem Board.used {t cs giv r y l w ts κ h} (B : Board w₀ t cs giv r y l w) (u : Used w₀ ts κ)
    (hh : (Moulin.Engine.honest t.old).head? = some h) (p : List ℕ) (hp : ∀ c ∈ p, c < w.runs.length) :
    Used { w with passed := p } (insert t ts) (κ + if t.to.isSome then 1 else 0) := by
  refine ⟨fun b hb => ?_, fun x hx => (B.grown.fours x hx).elim (fun e => .inr (u.fours x e)) .inl, hp, ?_⟩
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    rcases B.cases hc with e | ⟨_, -, -, e, -⟩
    exacts [.inr (u.runs b (List.mem_of_getElem? e)), .inl (congrArg Prod.fst e)]
  have len := B.grown.len
  have e0 : w.runs.take w₀.runs.length = w₀.runs := List.ext_getElem? fun i => by
    rw [List.getElem?_take]
    split_ifs with hi
    exacts [B.grown.low i hi, (List.getElem?_eq_none (by omega)).symm]
  have e1 : (w.runs.drop w₀.runs.length).map (fun a => (a.party, a.dg)) = (seats t).map (·, (t, cs)) := List.ext_getElem? fun i => by
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_drop]
    rcases e : (seats t)[i]? with _ | j
    · rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 e; omega)]; rfl
    · obtain ⟨⟨a, ha, e1, e2, -⟩, -⟩ := B.seat i j e
      rw [ha, Option.map_some, (landed_eq a _).1, (landed_eq a _).2, e1, e2]; rfl
  show w.runs.countP _ ≤ _
  rw [← List.take_append_drop w₀.runs.length w.runs, List.countP_append, e0]
  refine add_le_add u.leads ?_
  have e2 := congrArg (List.countP fun x : Moulin.Engine.Party G × Moulin.Engine.Digest G => decide ((Moulin.Engine.honest x.2.1.old).head? = some x.1 ∧ x.2.1.to.isSome)) e1
  rw [List.countP_map, List.countP_map] at e2
  refine ((List.countP_congr fun a _ => by rw [decide_eq_true_iff, Function.comp_apply, decide_eq_true_iff]; rfl).trans e2).le.trans ?_
  split_ifs with k
  · refine (List.countP_mono_left (q := (· == h)) fun j _ e => ?_).trans (List.nodup_iff_count_le_one.1 (seats_nodup t) h)
    exact beq_iff_eq.2 (Option.some.inj ((of_decide_eq_true e).1.symm.trans hh))
  · exact (List.countP_eq_zero.2 fun j _ e => k (of_decide_eq_true e).2).le

theorem entersAt : EntersAt := by
  intro G F H U base coins ρ s t n g k a out w₀ ts κ hG ht u new hR hn hC hU hL hP D hk ha hout
  have h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ t := fun x hx e => new (e ▸ u.fours x hx)
  obtain ⟨h, hh⟩ : ∃ h, (t.old.sort (· ≤ ·)).head? = some h := by
    obtain ⟨j, hj⟩ : t.old.Nonempty := card_pos.1 (lt_of_lt_of_le two_pos (Sum.card_old (D := D) hG ht).1)
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have ho : h ∈ t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hs : ∀ j ∈ t.old ∪ t.new, (k j).isSome := fun j hj => by rw [ha j hj]; rfl
  obtain ⟨r, h1, h2⟩ := together_round (p := crew D) ⟨h, mem_union_left _ ho⟩ hk hs
  have h3 := fun j hj => (obeys_crew (D := D) hL hP hj).hops (h1 j hj)
  obtain ⟨y, w, p1, B⟩ := play_starts (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (w₀ := w₀) ht hC hh
    (fun e => u.leads.trans_lt (hR e)) hn fun j hj =>
    ⟨h1 j hj, Ahead.ne h2 hs hj⟩
  obtain ⟨y', l', w', cs, past, r', p2, B', q⟩ := play_loop (ρ := ρ) (s := s) (n := n) hU hC hh h₀ hs
    (List.range (n + 7)) [] (fun _ => []) r y _ w B h2 fun j hj => ⟨rfl, by rw [List.length_range]; exact h3 j hj⟩
  have run : ∀ j ∈ t.old ∪ t.new, ∀ p : Moulin.Engine.Run G → Bool, (∀ b, p b → b.party = j ∧ b.dg.1 = t) → (∀ b, b.party = j → b.dg = (t, cs) → p b) →
      ∃ b, w'.runs.find? p = some b ∧ b.kept = some (a j) ∧ b.given = (a j).given := by
    intro j hj p hp' hp
    obtain ⟨c, hc⟩ := place_of hj
    obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat c j hc
    rw [(q j hj).1] at hb
    obtain ⟨b', hb'⟩ : ∃ b', w'.runs.find? p = some b' := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨_, List.mem_of_getElem? hb, hp _ e1 e2⟩
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb')
    obtain ⟨e5, e8⟩ := hp' _ (List.find?_some hb')
    obtain e | ⟨_, -, -, -, b₂, e3, e4⟩ := B'.cases hc'
    · exact absurd (e8 ▸ u.runs _ (List.mem_of_getElem? e)) new
    rw [e5, (q j hj).1, ha j hj] at e3
    obtain ⟨r1, r2, rest, e6, e7⟩ := (q j hj).2 _ (ha j hj)
    exact ⟨_, hb', by rw [e3]; rfl, by rw [e3]; simp [landed, e4, e5, e6, e7]⟩
  have kept (j) (hj : j ∈ t.old) : (w'.run (t, cs) j).bind (·.kept) = some (a j) := by
    obtain ⟨b, hb, e, -⟩ := run j (mem_union_left _ hj) (fun b => b.party = j ∧ b.dg = (t, cs))
      (fun _ h => ⟨(of_decide_eq_true h).1, congrArg Prod.fst (of_decide_eq_true h).2⟩) fun b e e' => decide_eq_true ⟨e, e'⟩
    rw [Moulin.Engine.World.run, hb, Option.bind_some, e]
  have h0' : (seats t)[0]? = some h := by rw [← List.head?_eq_getElem?, seats, List.head?_append, hh]; rfl
  obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat 0 h h0'
  have lt := (List.getElem?_eq_some_iff.1 hb).1
  have old (c) (hc : c ∈ w'.passed) : c < w₀.runs.length := u.passed c (B'.grown.passed ▸ hc)
  have hh' : (Moulin.Engine.honest t.old).head? = some h := by rw [Moulin.Engine.honest, honest_old hC, hh]
  let kp (j : Moulin.Engine.Party G) := (w'.run (t, cs) j).bind (·.kept)
  refine ⟨⟨t, out.told, fun j => out.held.map (D.share j ((kp j).elim 0 (·.σ))), w'.holds (t, cs),
    fun j => (kp j).elim 0 (·.lo.2.2)⟩, l', { w' with passed := w₀.runs.length :: w'.passed }, ⟨rfl, rfl, fun j hj => by simp only [kp, kept j hj]; exact ⟨rfl, rfl⟩,
    fun j hj => ?_⟩, B'.grown.few,
    B'.used u hh' _ fun c hc => (List.mem_cons.1 hc).elim (· ▸ lt) fun hc => (old c hc).trans lt,
    by rw [← seats_length, ← B'.grown.len], fun v z y₂ z' h0 hz => ?_⟩
  · obtain ⟨b, hb, -, e⟩ := run j (mem_union_right _ hj) (fun b => b.party = j ∧ b.dg.rid.near = (Moulin.Engine.Digest.rid (t, cs)).near)
      (fun _ h => ⟨(of_decide_eq_true h).1, (near_task (Moulin.Engine.Digest.rid _)).symm.trans
        ((congrArg Prod.fst (of_decide_eq_true h).2).trans (near_task _))⟩) fun b e e' => decide_eq_true ⟨e, by rw [e']⟩
    show w'.holds (t, cs) j = _
    rw [Moulin.Engine.World.holds, if_pos (show j ∈ t.new from hj), hb, ← e]
    rfl
  rw [(q h (mem_union_left _ ho)).1, ha h (mem_union_left _ ho)] at hb
  have p3 := play_gate (H := H) (U := U) (ρ := ρ) (s := s) (v := v) (y := some y₂) (z := coins z (l' ++ base z))
    (z' := coins z' (l' ++ base z)) hb
    (by simpa [Moulin.Engine.Run.Leads, landed, e1, e2, Moulin.Engine.honest, honest_old hC] using hh) rfl (fun e => (old _ e).false) (fun j hj => by
      have hj : j ∈ t.old ∪ t.new := by simpa [landed, e2, Moulin.Engine.Echo.senders] using (mem_sdiff.1 hj).1
      obtain ⟨c, hc⟩ := place_of hj
      have := (B'.seat c j hc).2.2
      rw [(q j hj).1] at this
      simpa [landed, e2] using sealsAt_tag this)
    (by simp only [Moulin.Engine.World.entry, landed, e2, Option.bind_eq_bind, Option.bind_some, hout h ho]; rfl)
    (by rw [hU.enter]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hz, rfl⟩)
  have p1 := p1 z h0
  rw [List.nil_append, (hU.set z []).2.2] at p1
  have p2 := p2 z h0
  rw [List.nil_append, (hU.set z []).2.2] at p2
  rw [relays_eq, Moulin.Engine.serve_bind]
  refine mid_bind p1 ?_
  rw [Moulin.Engine.serve_bind]
  exact mid_bind p2 p3
end MoulinUnaided.Engine.Witness.Enter.At
