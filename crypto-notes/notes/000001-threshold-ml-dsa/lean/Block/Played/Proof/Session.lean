import Block.Played.Proof.Round
/-! # An honest run is a path of the relay that plays the corrupt parties -/
open _root_.Common Common.Coin MoulinBlock.Engine MoulinBlock.Engine.Witness MoulinBlock.Engine.Witness.Enter
open MoulinBlock.Engine.Witness.Enter.At (Grown landed_eq near_task play_start play_gate)
noncomputable section
namespace Block.Played
open Classical Finset
open Moulin.Engine (Setup Party Dealt Coin Tossed honest family)
variable {G : Setup} {F : Face G} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G} {w₀ : World G}
  {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}

theorem play_loop (hU : Tosses H U base coins) {D : Scene G} {n g k h} (hh : (D.t.old.sort (· ≤ ·)).head? = some h)
    (hh₁ : (honest D.t.old).head? = some h) (h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ D.t) (hk : ∀ j ∈ D.t.old ∪ D.t.new, (k j).isSome) (ls : List ℕ) :
    ∀ cs giv r z l w, Table w₀ D.t cs giv r z l w → Ahead D.t D.L g k r →
    (∀ j ∈ D.t.old ∪ D.t.new, (r j).Obeys (j ∈ D.t.old) ((List.range' cs.length ls.length).map (echoAt D.t n j)) fun _ _ => True) →
    ∃ z' l' w' cs' giv' r', Path H U base coins ρ s (Step w₀.runs.length D.t) (ls.foldlM (round F D w₀.runs.length) z) (w, l) z' (w', l') ∧
      Table w₀ D.t cs' giv' r' z' l' w' ∧ ∀ j ∈ D.t.old ∪ D.t.new, r' j = .inl (k j) := by
  have hP : h ∈ D.t.old ∪ D.t.new := mem_union_left _ ((mem_sort _).1 (List.mem_of_mem_head? hh))
  induction ls with
  | nil =>
    intro cs giv r z l w B hA hO
    rcases hA with hA | hA
    · exact ⟨z, l, w, cs, giv, r, .ret .., B, hA⟩
    · have h1 := hA.1 h hP
      have h2 := hO h hP
      rcases e : r h with o | ⟨m, k⟩ <;> rw [e] at h1 h2
      · cases h1
      · obtain ⟨_, e, -⟩ := h2; cases e
  | cons i ls ih =>
    intro cs giv r z l w B hA hO
    obtain ⟨hS, n', hn'⟩ := hA.resolve_left fun hA => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h hP)
      have := hO h hP
      rw [hA h hP] at this
      simpa [List.range'] using (this a ha).1
    obtain ⟨r', h1, h2⟩ := together_round ⟨h, hP⟩ hn' hk
    have h3 : ∀ j ∈ D.t.old ∪ D.t.new, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt D.t n j cs.length ∧ Deaf (j ∈ D.t.old) m.echo k' ∧
        Hops (k' (relay D.t D.L g (fun i => sentOf (r i)) j)) (r' j) ∧
        (r' j).Obeys (j ∈ D.t.old) ((List.range' (cs.length + 1) ls.length).map (echoAt D.t n j)) fun _ _ => True := by
      intro j hj
      have g1 := hS j hj
      have g2 := hO j hj
      have g3 := h1 j hj
      rcases e : r j with o | ⟨m, k'⟩
      · simp [e] at g1
      rw [e] at g2
      simp only [e, Sum.elim_inr] at g3
      obtain ⟨es, e', hd, ho⟩ := g2
      obtain ⟨e1, rfl⟩ := List.cons.inj e'
      exact ⟨m, k', rfl, e1.symm, hd, g3, (ho _).hops g3⟩
    obtain ⟨b, z', l', w', p1, B'⟩ := play_round (ρ := ρ) (s := s) hU hh hh₁ h₀ B (fun j hj =>
      (h3 j hj).imp fun m => Exists.imp fun k' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Ahead.ne h2 hk hj⟩) i
    obtain ⟨z₂, l₂, w₂, cs₂, giv₂, r₂, p2, q⟩ := ih _ _ r' z' l' w' B' h2 fun j hj => by
      obtain ⟨m, k', e, hm, -, -, ho⟩ := h3 j hj
      exact ho
    refine ⟨z₂, l₂, w₂, cs₂, giv₂, r₂, ?_, q⟩
    rw [List.foldlM_cons]
    exact p1.bind p2
theorem crowd_head {t : Task G} {h} (hh : (honest t.old).head? = some h) : (crowd t)[0]? = some h := by
  rw [← List.head?_eq_getElem?, crowd, List.head?_append, hh]; rfl
theorem play_starts {t : Task G} {r : Party G → Stop G (Option (Kept G))} {h} (ht : t.Ok) (hh : (honest t.old).head? = some h)
    (hR : t.to.isSome → w₀.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R) (hn : w₀.runs.length + (crowd t).length ≤ ρ.nb)
    (hr : ∀ j ∈ t.old ∪ t.new, Hops (crew (scene ρ s t) j) (r j) ∧ r j ≠ .inl none) :
    ∃ y w, Trace H U base coins ρ s (Step w₀.runs.length t) (roll (crowd t) none fun _ j => Coin.call (Move.start j t)) (w₀, []) y (w, []) ∧
      ∀ own : Party G → Stand G, (∀ j ∈ (t.old ∪ t.new) ∩ G.C, own j = r j) → Table w₀ t [] (fun _ => 0) r (y, own) [] w := by
  have h0 := crowd_head hh
  refine Exists.elim (At.play_roll (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (ok := Step w₀.runs.length t) (crowd_nodup t) none
    (fun _ j => Coin.call (Move.start j t)) (fun c st => st.2 = [] ∧ Grown w₀ t c st.1 [] ∧ st.1.fours = w₀.fours)
    (fun c y st => ∀ j, (crowd t)[c]? = some j → Placed (t, []) 0 (r j) y st.1 (w₀.runs.length + c) j)
    (st := (w₀, [])) ?_ ⟨rfl, ⟨rfl, fun _ _ => rfl, rfl, fun _ => .inl, Nat.zero_le _⟩, rfl⟩) ?_
  rotate_right
  · rintro y ⟨⟨w, l⟩, h1, ⟨rfl, i1, i3⟩, h3⟩
    exact ⟨y, w, h1, fun own ho => ⟨i1, fun _ => ⟨i3, rfl⟩, fun c j hc => h3 c j hc j hc, ho⟩⟩
  rintro c j ⟨w, l⟩ hc ⟨rfl, i1, i3⟩
  have hj := mem_crowd.1 (List.mem_of_getElem? hc)
  have hl : c < (crowd t).length := (List.getElem?_eq_some_iff.1 hc).1
  have len : w.runs.length = w₀.runs.length + c := i1.len
  obtain ⟨y, x, hy, p⟩ := play_start (H := H) (U := U) (base := base) (coins := coins) (l := []) (w := w) ht hj (by omega) (fun e => by
      rw [hh] at e
      obtain rfl := Option.some.inj e
      refine ⟨(mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hh))).1, fun k => ?_⟩
      obtain rfl : c = 0 := by_contra fun hc0 => place_ne h0 hc hc0 rfl
      rw [show w.runs = w₀.runs from List.ext_getElem? fun i => if hi : i < w₀.runs.length then i1.low i hi else by
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]]
      exact hR k) (hr j (mem_sdiff.1 hj).1).1 (hr j (mem_sdiff.1 hj).1).2
  refine ⟨_, _, .call ⟨rfl, c, _, len, hc, rfl, congrArg Prod.snd (landed_eq ..).2⟩ p, ⟨rfl, ⟨by simp [len, add_assoc],
    fun c' hc' => (List.getElem?_append_left (by omega)).trans (i1.low c' hc'),
    i1.passed, i1.fours, Nat.zero_le _⟩, i3⟩, fun j' hj' => ?_, fun c' hc' y' hq j' hj' => (hq j' hj').keep ?_
    fun e => sealsAt_other (.inl (place_ne hc hj' hc'.ne)) _ _⟩
  · obtain rfl := Option.some.inj (hc.symm.trans hj')
    exact ⟨⟨⟨j, (t, []), x, 0, none, 0, none, none⟩, by simp [← len], rfl, rfl, rfl, rfl⟩, hy,
      marks_tagged ⟨j, (t, []), x, 0, none, 0, none, none⟩ _ _ _⟩
  · exact List.getElem?_append_left (by omega)
theorem Table.used {t cs giv r z l w ts κ h} (B : Table w₀ t cs giv r z l w) (u : Used w₀ ts κ)
    (hh : (honest t.old).head? = some h) (p : List ℕ) (hp : ∀ c ∈ p, c < w.runs.length) :
    Used { w with passed := p } (insert t ts) (κ + if t.to.isSome then 1 else 0) := by
  have len := B.grown.len
  have e0 : w.runs.take w₀.runs.length = w₀.runs := List.ext_getElem? fun i => by
    rw [List.getElem?_take]
    split_ifs with hi
    exacts [B.grown.low i hi, (List.getElem?_eq_none (by omega)).symm]
  have e1 : (w.runs.drop w₀.runs.length).map (fun a => (a.party, a.dg)) = (crowd t).map (·, (t, cs)) := List.ext_getElem? fun i => by
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_drop]
    rcases e : (crowd t)[i]? with _ | j
    · rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 e; omega)]; rfl
    · obtain ⟨⟨a, ha, e1, e2, -⟩, -⟩ := B.seat i j e
      rw [ha, Option.map_some, (landed_eq a _).1, (landed_eq a _).2, e1, e2]; rfl
  refine ⟨fun b hb => ?_, fun x hx => (B.grown.fours x hx).elim (fun e => .inr (u.fours x e)) .inl, hp, ?_⟩
  · rw [show _ ∈ _ ↔ b ∈ w.runs from .rfl, ← List.take_append_drop w₀.runs.length w.runs, e0] at hb
    refine (List.mem_append.1 hb).elim (fun h => .inr (u.runs b h)) fun h => .inl ?_
    obtain ⟨_, -, e⟩ := List.mem_map.1 (e1 ▸ List.mem_map_of_mem (f := fun a : Run G => (a.party, a.dg)) h)
    exact (congrArg (·.2.1) e).symm
  show w.runs.countP _ ≤ _
  rw [← List.take_append_drop w₀.runs.length w.runs, List.countP_append, e0]
  refine add_le_add u.leads ?_
  have e2 := congrArg (List.countP fun x : Party G × Digest G => decide ((honest x.2.1.old).head? = some x.1 ∧ x.2.1.to.isSome)) e1
  rw [List.countP_map, List.countP_map] at e2
  refine ((List.countP_congr fun a _ => by rw [decide_eq_true_iff, Function.comp_apply, decide_eq_true_iff]; rfl).trans e2).le.trans ?_
  split_ifs with k
  · refine (List.countP_mono_left (q := (· == h)) fun j _ e => ?_).trans (List.nodup_iff_count_le_one.1 (crowd_nodup t) h)
    exact beq_iff_eq.2 (Option.some.inj ((of_decide_eq_true e).1.symm.trans hh))
  · exact (List.countP_eq_zero.2 fun j _ e => k (of_decide_eq_true e).2).le
theorem loose {old es P} {p : PartyProg G (Option (Kept G))} (h : Obeys old p es P) : Obeys old p es fun _ _ => True := by
  induction p generalizing es P with
  | ret a => exact fun x e => ⟨(h x e).1, trivial⟩
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih =>
    cases x with
    | draw l => exact fun z => ih z (h z)
    | send m => obtain ⟨es, e, d, h⟩ := h; exact ⟨es, e, d, fun r => ih r (h r)⟩
/-- An honest run whose least old party `h` is honest is a path up to the final call, which then enters the public values of the run. -/
theorem enters {t : Task G} {n g k} {a : Party G → Kept G} {out ts κ h} (ht : t.Ok) (u : Used w₀ ts κ) (new : t ∉ ts)
    (hR : t.to.isSome → κ < G.R) (hn : w₀.runs.length + (crowd t).length ≤ ρ.nb) (hh : (t.old.sort (· ≤ ·)).head? = some h)
    (hh₁ : (honest t.old).head? = some h) (hU : Tosses H U base coins) (hL : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n)
    (hk : k ∈ (honestRun (scene ρ s t) g fun j => do (scene ρ s t).party j (← drawn j (ρ.lay t).block)).support)
    (ha : ∀ j ∈ t.old ∪ t.new, k j = some (a j)) (hout : ∀ j ∈ t.old, (a j).out = some out) : let o := w₀.runs.length
    ∃ (e : Outputs G) (l : Tossed G) (w : World G) (b : Run G), e.t = t ∧ e.told = out.told ∧ l.length ≤ (if t.to.isSome then 1 else 0) ∧
      Used { w with passed := o :: w.passed } (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w.runs.length = o + (crowd t).length ∧
      Path H U base coins ρ s (Step o t) (rounds F (scene ρ s t) o (n + 7)) (w₀, []) () (w, l) ∧ w.runs[o]? = some b ∧ b.dg.1 = t ∧
      ∀ v z r z', (some r, z') ∈ (distM H (U.enter v e z)).support →
        ((some r, { w with passed := o :: w.passed }), z') ∈ (mid H U (answer ρ s (real ρ s) (.pass o v) w) z).support := by
  intro o
  let D := scene ρ s t
  have h₀ : ∀ x ∈ w₀.fours, x.1.1 ≠ t := fun x hx e => new (e ▸ u.fours x hx)
  have ho : h ∈ t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hs : ∀ j ∈ t.old ∪ t.new, (k j).isSome := fun j hj => by rw [ha j hj]; rfl
  obtain ⟨r, h1, h2⟩ := together_round (p := crew D) ⟨h, mem_union_left _ ho⟩ hk hs
  have h3 := fun j hj => (loose (obeys_crew (D := D) hL hP hj)).hops (h1 j hj)
  obtain ⟨y, w, p1, B⟩ := play_starts (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (w₀ := w₀) ht hh₁
    (fun e => u.leads.trans_lt (hR e)) hn fun j hj => ⟨h1 j hj, Ahead.ne h2 hs hj⟩
  obtain ⟨y', l', w', cs, giv, r', p2, B', q⟩ := play_loop (ρ := ρ) (s := s) (n := n) (D := D) hU hh hh₁ h₀ hs
    (List.range (n + 7)) [] _ r _ _ w (B _ fun j hj => if_pos hj) h2 fun j hj => by rw [List.length_range]; exact h3 j hj
  obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat 0 h (crowd_head hh₁)
  replace e2 : b.dg = (t, cs) := e2
  have lt := (List.getElem?_eq_some_iff.1 hb).1
  have old (c) (hc : c ∈ w'.passed) : c < w₀.runs.length := u.passed c (B'.grown.passed ▸ hc)
  let kp (j : Party G) := (w'.run (t, cs) j).bind (·.kept)
  refine ⟨⟨t, out.told, fun j => out.held.map (D.share j ((kp j).elim 0 (·.σ))), w'.holds (t, cs),
    fun j => (kp j).elim 0 (·.lo.2.2)⟩, l', w', _, rfl, rfl, B'.grown.few,
    B'.used u hh₁ _ fun c hc => (List.mem_cons.1 hc).elim (· ▸ lt) fun hc => (old c hc).trans lt, B'.grown.len,
    (Path.of p1).bind ((Path.onward (D := D) (r := r) fun j hj => mem_of_hops (h1 j (mem_inter.1 hj).1)).bind (p2.bind (.ret ..))), hb,
    by rw [(landed_eq ..).2, e2], fun v z y₂ z' hz => ?_⟩
  rw [q h (mem_union_left _ ho), ha h (mem_union_left _ ho)] at hb
  exact play_gate (H := H) (U := U) (ρ := ρ) (s := s) (v := v) (y := some y₂) hb
    (by simpa [Run.Leads, landed, e1, e2] using hh₁) rfl (fun e => (old _ e).false) (fun j hj => by
      have hj : j ∈ (t.old ∪ t.new) \ G.C := by simpa [landed, e2, Echo.senders] using hj
      obtain ⟨c, hc⟩ := place_in hj
      have := (B'.seat c j hc).2.2
      rw [q j (mem_sdiff.1 hj).1] at this
      simpa [landed, e2] using (show (w'.tag .final (t, cs) j).isSome from sealsAt_tag this))
    (by simp only [World.entry, landed, e2, Option.bind_eq_bind, Option.bind_some, hout h ho]; rfl)
    hz
end Block.Played
