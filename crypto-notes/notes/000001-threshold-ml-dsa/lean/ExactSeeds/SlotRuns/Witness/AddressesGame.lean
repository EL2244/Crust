import ExactSeeds.SlotRuns.Witness.Addresses
import ExactSeeds.SlotRuns.Witness.Labels
/-! # The test on addresses, left out in the game

Three honest holders hold no sharing and make no test. What stands at their addresses then sets the reply to Top. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness.Unheld
open Classical Finset Function Common Engine
open Protocol (State MayStart)
open Shares.Witness (leaves_bind Goes three)
open Shares.Witness.Choices (St)
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Picks G ρ) (H : Bytes → Out) (E : Rho → Mat)
  (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (β : ZMod 2)

/-- Points of a sharing of the bit `β` on each wire of bits. -/
def planted : Dealt G := ⟨fun | .two, _ => β | .short, _ => 0 | .long, _ => 0, 0⟩
/-- The parties of the game with addresses, with no sharing given out and no test. -/
def side : Parties G ρ (.plain H E) :=
  lacking ρ ∅ cap (fun _ _ _ => False) (hashIn G (.plain H E)) a s hid (fun j _ => (planted β).at (some j)) []
theorem none_given (c w n) : ¬ Given (G := G) (fun _ _ _ => False) [] c w n := by
  unfold Given; cases Wire.batch c w <;> simp
theorem side_sends (m j u last st) : (side H E cap a s hid β).sends m j u last st =
    pure (message a.2 (image a.2 s) ((planted β).at (some j)) (hid.mix ∅ (Mem.streams (ρ := ρ) m)) u j, st) := by
  simp only [side, lacking]
  exact congrArg (fun w => pure (message a.2 (image a.2 s) w (hid.mix ∅ (Mem.streams (ρ := ρ) m)) u j, st))
    (funext fun c => funext fun w => funext fun n => if_neg (none_given c w n))
variable {H E cap a s hid} {m : G.Mem ρ} {runs : G.H → List (Option (Bool × G.Sight))} {st : St ρ} {i : Fin 3}
theorem start (l : 2 ≤ G.most) (may : MayStart (three σ) st i x.both) (new : runs i = []) (T) :
    Leaves (fun r => ∃ g st', r.2 (.name (m.naming x.both x.plan)) = some g ∧ (∀ v, T (.name (m.naming x.both x.plan)) = some v → g = v) ∧
      r.1 = (.sent (message a.2 (image a.2 s) ((planted β).at (some i)) (hid.mix ∅ m.streams) (m.first x.both x.plan g) i),
        { m with runs := update runs i [some (true, m.first x.both x.plan g)] }, st') ∧
      ∀ j ≠ i, MayStart (three σ) st j x.both → MayStart (three σ) st' j x.both)
    ((actsOver (.plain H E) (a, image a.2 s) (side H E cap a s hid β) (.inr (.start i x.both x.plan)) ({ m with runs := runs }, st)).serve
      (keeps G.uniform) T) := by
  obtain ⟨st', e, k⟩ := start_keeps (G := G) (cap := cap) (hash := hashIn G (.plain H E)) (a := a) (s := s) (notMem_empty i) may
  have goes (g) : (m.first x.both x.plan g).Goes (image a.2 s) := ⟨nofun, nofun⟩
  have first (g) : Mem.first { m with runs := runs } x.both x.plan g = m.first x.both x.plan g := rfl
  have rules : (side H E cap a s hid β).rules = memory (G := G) ρ ∅ cap (hashIn G (.plain H E)) a s := rfl
  simp only [actsOver, front, rules, e]
  rw [if_pos ⟨l, le_trans (by simp [Picks.both]) l, by simp [Picks.both]⟩]
  simp only [pure_bind, Bool.false_eq_true, false_and, if_false, serve_seq, serve_call, keeps, speaks, side_sends, first, if_pos (goes _), Mem.put,
    new, update_self, update_idem, List.nil_append, List.length_nil, List.set_cons_zero, map_pure, serve_pure]
  split
  · rename_i v e
    exact ⟨v, st', e, fun _ e' => Option.some.inj (e.symm.trans e'), rfl, k.2⟩
  · rename_i e
    exact fun v => ⟨v, st', (update_self (Hash.name (m.naming x.both x.plan)) (some v) T :), fun _ e' => (nomatch e.symm.trans e'), rfl, k.2⟩
variable (H E) in
/-- One batch, three starts, and the sum of the messages at one place of Top. -/
def peek (b : Fin G.most) : G.Caller ρ (.plain H E) (Option (ZMod 2)) :=
  x.prepare _ >>= fun _ => asks _ (.start 0 x.both x.plan) >>= fun o₀ => asks _ (.start 1 x.both x.plan) >>= fun o₁ =>
  asks _ (.start 2 x.both x.plan) >>= fun o₂ => pure ((total o₀ o₁ o₂).map fun e => e b (.plain .two (.top 0 0)))
/-- **Control.** In the game, with no test on addresses, the content of other addresses surely sets the reply to Top. -/
theorem junk_shows (V : G.Valid) (np : ¬ G.packs .two (.top 0 0)) (l : 2 ≤ G.most) (cp : 2 ≤ cap) :
    Leaves (fun y => y.1 = some β) (endsOver (.plain H E) (a, image a.2 s) (side H E cap a s hid β) (peek x H E ⟨0, by omega⟩)) := by
  refine leaves_bind (k := fun r => pure r.1) (?_ : Goes _ _ _ _ _ _) fun _ h => h
  simp only [peek]
  refine x.prepare_goes _ rfl cp (fun m h T new hot => ?_) _
  refine .step (start x β (m := m) (runs := m.runs) l (x.ready_may h 0) (congrFun new 0) T) ?_
  rintro ⟨_, T₀⟩ ⟨g, s₀, e₀, -, rfl, may₀⟩
  refine .step (start x β l (may₀ 1 (by simp) (x.ready_may h 1)) (by simp [new]) T₀) ?_
  rintro ⟨_, T₁⟩ ⟨_, s₁, e₁, same, rfl, may₁⟩
  obtain rfl := (same _ e₀).symm
  refine .step (start x β l (may₁ 2 (by simp) (may₀ 2 (by simp) (x.ready_may h 2))) (by simp [new]) T₁) ?_
  rintro ⟨_, T₂⟩ ⟨_, s₂, -, same, rfl, -⟩
  obtain rfl := (same _ e₁).symm
  have many : (three σ).f < #((m.first x.both x.plan g).senders (image a.2 s) (⟨0, by omega⟩ : Fin G.most) (.plain .two (.top 0 0))) := by
    rw [Sight.senders, if_pos ⟨rfl, by simp [Mem.first, Picks.both], fun _ h => by simp [Mem.first] at h⟩, if_neg (by exact np)]
    exact (V.tops _ _ 0 (subset_univ _) (by simp [Mem.first, Picks.both]) (by simp [Mem.first, Picks.both])).1.2
  have sum := (sum_top (A := a.2) (t₀ := image a.2 s) (t := hid.mix ∅ m.streams) (u := m.first x.both x.plan g) (a := ⟨0, by omega⟩) np
    fun j => (planted β).at (some j)).trans ((congrArg G.prE (own_slot_sum (planted β) _ _ _ many)).trans (V.bits _))
  have whole := (sum_subset (subset_univ _) (fun j _ n => by exact if_neg fun h => n h.1)).symm.trans sum
  rw [Fin.sum_univ_three] at whole
  exact congrArg some whole
/-- **So the content matters.** Two contents give two laws, while with the test all contents give one. -/
theorem no_common_law (V : G.Valid) (np : ¬ G.packs .two (.top 0 0)) (l : 2 ≤ G.most) (cp : 2 ≤ cap) :
    let run (β : ZMod 2) := (World.plain H E).env.law (sample (unif G.Streams) >>= fun hid =>
      Prod.fst <$> endsOver (.plain H E) (a, image a.2 s) (side H E cap a s hid β) (peek x H E ⟨0, by omega⟩))
    run 0 ≠ run 1 := by
  intro run e
  have lv (β : ZMod 2) : Leaves (fun y => y = some β) (sample (unif G.Streams) >>= fun hid =>
      Prod.fst <$> endsOver (.plain H E) (a, image a.2 s) (side H E cap a s hid β) (peek x H E ⟨0, by omega⟩)) := by
    intro hid
    exact Proof.Addr.leaves_over (P := fun y => y = some β) (f := Prod.fst) (junk_shows x β V np l cp)
  have sure (β : ZMod 2) : mean (run β) (fun y => ind (y = some β)) = 1 := mean_leaves (lv β) _
  have not (β : ZMod 2) : mean (run β) (fun y => ind (y ≠ some (β + 1))) = 1 :=
    mean_leaves (P := fun y => y ≠ some (β + 1)) (ExactSeeds.Proof.leaves_mono (lv β) fun y h => by rw [h]; simp) _
  have a1 := sure 1
  have a0 := not 0
  rw [e, zero_add] at a0
  have : mean (run 1) (fun y => ind (y = some 1) + ind (y ≠ some 1)) = 1 := by
    rw [show (fun y : Option (ZMod 2) => ind (y = some 1) + ind (y ≠ some 1)) = fun _ => 1 from funext fun y => by
      by_cases h : y = some 1 <;> simp [ind, h]]
    exact mean_const _ _
  rw [mean_add, a1, a0] at this
  norm_num at this
/-- The premises are met at the design's sizes, on two slots. -/
theorem met : ∃ G : Engine (three design), G.Fits ∅ (least false) ∧ G.Sized ∧ G.kappa = 2 ∧ ¬ G.packs .two (.top 0 0) ∧ 2 ≤ G.most := by
  obtain ⟨G, z, most, -, -, two, -, -, -, -, -, packs, -, -, fits⟩ := Proof.premisesMet (three design) 2 false false false false
    (Shares.Witness.three_valid _) rfl (by decide) (by decide) nofun nofun
  obtain ⟨U, fits⟩ := fits ∅ (by simp)
  exact ⟨_, fits, ⟨z.two, z.short, z.long, z.digest, z.mac, z.most⟩, two, fun p => Bool.false_ne_true ((packs _ _).1 p).1, most ▸ by norm_num⟩
end ExactSeeds.SlotRuns.Witness.Unheld
