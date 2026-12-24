import MoulinUnaided.Carries.Proof.Honest.EnterRound
import MoulinUnaided.Carries.Witness.EngineGame
import MoulinUnaided.Proof.EngineWitness.EnterLoop
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {H : Bytes → Out} {U : Moulin.Engine.Upper F} {ρ : Moulin.Engine.Rules G} {s : Moulin.Engine.Crs G}

def flightC (F : Moulin.Engine.Face G) (t : Moulin.Engine.Task G) (L : Moulin.Engine.Layout G) (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) (_ : ℕ) : Relay F (Moulin.Engine.Party G → Moulin.Engine.Seen G) :=
  roll (seats t) none fun c j => Coin.call (Moulin.Engine.Move.reply c (replyC t L y) (heldC t L (fun j => (y j).elim {} (·.1)) j) 0)
theorem relays_eqC (t : Moulin.Engine.Task G) (L n) (v : F.W) : relaysC t L n v = (do
    let first ← roll (seats t) none fun _ j => Coin.call (Moulin.Engine.Move.start j t)
    let _ ← (List.range n).foldlM (flightC F t L) first
    Coin.call (Moulin.Engine.Move.pass 0 v)) := rfl
def AheadC (t : Moulin.Engine.Task G) (L : Moulin.Engine.Layout G) (g : Moulin.Engine.Coin) (k : Moulin.Engine.Party G → Option (Moulin.Engine.Kept G)) (r : Moulin.Engine.Party G → Stop G (Option (Moulin.Engine.Kept G))) : Prop :=
  (∀ j ∈ t.old ∪ t.new, r j = .inl (k j)) ∨ (∀ j ∈ t.old ∪ t.new, (r j).isRight) ∧
    ∃ n, k ∈ (Moulin.Engine.lawD false (together (t.old ∪ t.new) (relayC t L g) n fun j => (r j).elim pure fun x =>
      x.2 (relayC t L g (fun i => (r i).elim (fun _ => {}) (·.1)) j))).support
theorem AheadC.ne {t : Moulin.Engine.Task G} {L g k r} (h : AheadC t L g k r) (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) {j}
    (hj : j ∈ t.old ∪ t.new) : r j ≠ .inl none := by
  intro e
  rcases h with h | h
  · have := hk j hj
    rw [← Sum.inl.inj (e.symm.trans (h j hj))] at this
    cases this
  · simpa [e] using h.1 j hj
theorem play_loopC {base : U.σ → Moulin.Engine.Tossed G} {coins takes} (hU : Moulin.Engine.IdealRules H U base coins takes ρ.lay)
    {t : Moulin.Engine.Task G} {L n g k h} (hC : Disjoint (t.old ∪ t.new) G.C) (hh : (t.old.sort (· ≤ ·)).head? = some h)
    (hk : ∀ j ∈ t.old ∪ t.new, (k j).isSome) (ls : List ℕ) : ∀ cs (past : Moulin.Engine.Party G → List (Moulin.Engine.Got G)) r y l w,
    Board t cs (fun j => (past j)[1]?.elim 0 (·.given)) r y l w → AheadC t L g k r →
    (∀ j ∈ t.old ∪ t.new, (past j).length = cs.length ∧ (r j).Obeys (j ∈ t.old)
      ((List.range' cs.length ls.length).map (echoAt t n j)) fun rs => Keeps (past j ++ rs)) →
    ∃ y' l' w' cs', ∃ (past' : Moulin.Engine.Party G → List (Moulin.Engine.Got G)), ∃ r',
      CanC H U base coins ρ s (ls.foldlM (flightC F t L) y) (w, l) y' (w', l') ∧
      Board t cs' (fun j => (past' j)[1]?.elim 0 (·.given)) r' y' l' w' ∧ ∀ j ∈ t.old ∪ t.new, r' j = .inl (k j) ∧
        ∀ a ∈ k j, Keeps (past' j) a := by
  have hP : h ∈ t.old ∪ t.new := mem_union_left _ ((mem_sort _).1 (List.mem_of_mem_head? hh))
  induction ls with
  | nil =>
    intro cs past r y l w B hA hO
    rcases hA with hA | hA
    · refine ⟨y, l, w, cs, past, r, can_pureC _ _, B, fun j hj => ⟨hA j hj, fun a ha => ?_⟩⟩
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
        Hops (k' (relayC t L g (fun i => sentOf (r i)) j)) (r' j) ∧
        (r' j).Obeys (j ∈ t.old) ((List.range' (cs.length + 1) ls.length).map (echoAt t n j)) fun rs =>
          Keeps (past j ++ relayC t L g (fun i => sentOf (r i)) j :: rs) := by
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
    obtain ⟨y', l', w', p1, B'⟩ := play_roundC (s := s) hU hC hh B fun j hj =>
      (h3 j hj).imp fun m => Exists.imp fun k' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, AheadC.ne h2 hk hj⟩
    have B'' : Board t (replyC t L y :: cs) (fun j => (past j ++
        [relayC t L g (fun i => sentOf (r i)) j])[1]?.elim 0 (·.given)) r' y' l' w' := by
      refine ⟨B'.len, B'.passed, B'.fresh, fun c j hc => ?_⟩
      convert B'.seat c j hc using 1
      have hl := (hO j (mem_seats.1 (List.mem_of_getElem? hc))).1
      rcases hp : past j with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [← hl, hp]
    obtain ⟨y₂, l₂, w₂, cs₂, past₂, r₂, p2, q⟩ := ih _ _ r' y' l' w' B'' h2 fun j hj => by
      obtain ⟨m, k', e, hm, -, -, ho⟩ := h3 j hj
      exact ⟨by simp [(hO j hj).1], by simpa using ho⟩
    refine ⟨y₂, l₂, w₂, cs₂, past₂, r₂, ?_, q⟩
    rw [List.foldlM_cons]
    exact CanC.bind p1 p2

theorem play_startsC {base : U.σ → Moulin.Engine.Tossed G} {coins : U.σ → Moulin.Engine.Tossed G → U.σ} {t : Moulin.Engine.Task G} {r : Moulin.Engine.Party G → Stop G (Option (Moulin.Engine.Kept G))} {h} (ht : t.Ok) (hC : Disjoint (t.old ∪ t.new) G.C)
    (hh : (t.old.sort (· ≤ ·)).head? = some h) (hR : 0 < G.R) (hn : G.n ≤ ρ.nb)
    (hr : ∀ j ∈ t.old ∪ t.new, Hops (crewC (Moulin.Engine.scene ρ s t) j) (r j) ∧ r j ≠ .inl none) :
    ∃ y w, CanC H U base coins ρ s (roll (seats t) none fun _ j => Coin.call (Moulin.Engine.Move.start j t)) (⟨[], [], [], []⟩, []) y (w, []) ∧
      Board t [] (fun _ => 0) r y [] w := by
  have h0 : (seats t)[0]? = some h := by rw [← List.head?_eq_getElem?, seats, List.head?_append, hh]; rfl
  refine Exists.elim (play_rollC (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) (seats_nodup t) none
    (fun _ j => Coin.call (Moulin.Engine.Move.start j t)) (fun c st => st.2 = [] ∧ st.1.runs.length = c ∧ st.1.passed = [] ∧ st.1.fours = [])
    (fun c y st => ∀ j, (seats t)[c]? = some j → Placed (t, []) 0 (r j) y st.1 c j)
    (st := (⟨[], [], [], []⟩, [])) ?_ ⟨rfl, rfl, rfl, rfl⟩) ?_
  rotate_right
  · rintro y ⟨⟨w, l⟩, h1, ⟨rfl, i1, i2, i3⟩, h3⟩
    exact ⟨y, w, h1, i1, i2, fun _ => ⟨i3, rfl⟩, fun c j hc => h3 c j hc j hc⟩
  rintro c j ⟨w, l⟩ hc ⟨rfl, i1, i2, i3⟩
  have hj := mem_seats.1 (List.mem_of_getElem? hc)
  have hl : c < ρ.nb := ((List.getElem?_eq_some_iff.1 hc).1.trans_le
    ((seats_nodup t).length_le_card.trans_eq (Fintype.card_fin _))).trans_le hn
  obtain ⟨y, x, hy, p⟩ := play_startC (H := H) (U := U) (base := base) (coins := coins) (l := []) (w := w) ht
    (mem_sdiff.2 ⟨hj, disjoint_left.1 hC hj⟩) (i1 ▸ hl) (fun e => by
      rw [Moulin.Engine.honest, honest_old hC, hh] at e
      obtain rfl := Option.some.inj e
      refine ⟨(mem_sort _).1 (List.mem_of_mem_head? hh), fun _ => ⟨List.eq_nil_of_length_eq_zero ?_, hR⟩⟩
      by_contra hc0
      exact seat_ne h0 hc (fun e => hc0 (i1.trans e)) rfl) (hr j hj).1 (hr j hj).2
  dsimp only at i1
  refine ⟨_, _, p, ⟨rfl, by simp [i1], i2, i3⟩, fun j' hj' => ?_, fun c' hc' y' hq j' hj' => (hq j' hj').keep ?_
    fun e => sealsAt_other (.inl (seat_ne hc hj' hc'.ne)) _ _⟩
  · obtain rfl := Option.some.inj (hc.symm.trans hj')
    exact ⟨⟨⟨j, (t, []), x, 0, none, 0, none, none⟩, by simp [← i1], rfl, rfl, rfl, rfl⟩, hy,
      marks_tagged ⟨j, (t, []), x, 0, none, 0, none, none⟩ _ _ _⟩
  · exact List.getElem?_append_left (i1 ▸ hc')
end MoulinUnaided.Engine.Witness.Enter
