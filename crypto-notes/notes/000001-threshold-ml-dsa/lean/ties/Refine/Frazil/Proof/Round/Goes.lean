import Refine.Frazil.Proof.Round.Base
/-! # The next Step of an honest list -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine hiding Fp unpackP pointP
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)

theorem reduce_map {α : Type} : ∀ {l : List (Option α)}, none ∉ l → l = l.reduceOption.map some
  | [], _ => rfl
  | none :: _, h => absurd (List.mem_cons_self ..) h
  | some a :: l, h => by
    rw [List.reduceOption_cons_of_some, List.map_cons, ← reduce_map fun c => h (List.mem_cons_of_mem _ c)]
theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ k : ℕ, ∀ a ∈ l[k]?, f a = r[k]?
  | [], _, _, k, a, h => by simp at h
  | x :: l, r, e, k, a, h => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, e1, r', e2, rfl⟩ := e
    cases k with
    | zero => cases h; exact e1
    | succ k => exact mapM_get e2 k a h

namespace Scene
variable {x : Scene} {b : Board} {m : ℕ → Store} {f : Live}
theorem shown_length : x.shown.length = 64 := by simp [shown, kBytes_len]
theorem pickAt_eq (ready : x.Ready b m) (v : f.positions = x.positions ∧ f.first = x.first ∧ f.shown = x.shown) {i : ℕ} (hi : i < x.positions.length) :
    b.pickAt x.g x.μ f i = (shiftOf x.shown x.first i).map (chosen (matrix x.g) x.μ (x.shared i).held.w) := by
  rw [Board.pickAt, v.1, v.2.1, v.2.2, (ready.items i hi).2, Option.elim_some]
theorem picked_iff (ready : x.Ready b m) (v : f.positions = x.positions ∧ f.first = x.first ∧ f.shown = x.shown) {i : ℕ} (hi : i < x.positions.length)
    {y} : b.pickAt x.g x.μ f i = some (some y) ↔ x.Picked i y := by
  rw [pickAt_eq ready v hi, Option.map_eq_some_iff]; rfl

variable (x) in
/-- The coordinator has read the answers, and the signers hold the lists o after the Step. -/
structure Read (b : Board) (f : Live) (reply : Bytes) (o : ℕ → Opened) (m : ℕ → Store) : Prop where
  ready : x.Ready b m
  view : f.coin = x.coin ∧ f.positions = x.positions ∧ f.first = x.first ∧ f.shown = x.shown
  plain : f.index = false ∧ f.due = []
  order : f.opened ≤ f.named + f.asked ∧ f.named + f.asked ≤ x.positions.length ∧ x.positions.length ≤ 16 ∧
    (¬ Three x.p → f.opened = f.named + f.asked) ∧ f.picks.length = f.named + f.asked
  picks : ∀ i, ∀ y ∈ f.picks[i]?, x.Picked i y
  team : Team x.g x.all x.S x.s f.d o
  reply : reply = if f.named + f.asked = 0 then x.shown else pack 49 ((f.picks.zipIdx.drop f.opened).map fun y => x.number y.2 y.1)
  lists : ∀ j ∈ members x.S, (o j).positions = x.positions ∧ (o j).mu = x.μ ∧ (o j).first = x.first ∧ (o j).points = (x.start j).1.points ∧
    (o j).picks = f.picks.map (·.taken) ∧ (o j).numbers.length = f.named + f.asked ∧ (o j).accept.length = f.opened ∧
    (if f.named + f.asked = 0 then (o j).steps = 0 else (o j).steps ≠ 0 ∧ (o j).shown = x.shown) ∧ (f.opened = 0 → (o j).chain = (x.start j).1.chain)
  numbers : ∀ i, ∀ y ∈ f.picks[i]?, SharesM (m₀ x.p) x.p.f.val x.S (fun j => (o j).numbers[i]!) (x.number i y)
  chains : f.chains = if f.opened = 0 then [] else (rising x.S).map (o · |>.chain)

theorem goes {reply o r counts} (h : x.Read b f reply o m)
    (e : Board.steps x.g { b with run := none, counts } x.S x.μ f reply = some r) : x.Goes b (f.named + f.asked) f.opened o m r := by
  obtain ⟨v1, v2, v3, v4⟩ := h.view
  obtain ⟨o1, o2, o3, o4, o5⟩ := h.order
  have wide := h.ready.task.2
  simp only [Board.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨found, ef, e⟩ := e
  generalize ha : min (if f.opened < f.named + f.asked then b.schedule.ahead.val else b.schedule.width.val)
    (f.positions.length - (f.named + f.asked)) = asked at ef e
  have al : f.named + f.asked + asked ≤ x.positions.length := by rw [← ha, v2]; omega
  have lf : found.length = asked := by simpa using Lists.mapM_length ef
  have each : ∀ k < asked, (shiftOf x.shown x.first (f.named + f.asked + k)).map (chosen (matrix x.g) x.μ (x.shared (f.named + f.asked + k)).held.w) =
      found[k]? := fun k hk => by
    rw [← pickAt_eq h.ready ⟨v2, v3, v4⟩ (by omega)]
    exact mapM_get ef k _ (by simp [hk])
  split at e
  · rename_i c
    refine .inr ⟨counts, { f with named := f.named + f.asked, asked, picks := f.picks ++ found.reduceOption }, v1, v2, rfl, h.plain.2, (Option.some.inj e).symm, ?_⟩
    rcases c with c | c
    · exact .inl (c.trans (congrArg _ v2))
    · obtain ⟨k, hk, ek⟩ := List.getElem_of_mem c
      have := each k (lf ▸ hk)
      rw [List.getElem?_eq_getElem hk, ek, Option.map_eq_some_iff] at this
      exact .inr ⟨_, Nat.le_add_right _ k, by rw [← v2, ha]; omega, this⟩
  rename_i c
  rw [not_or] at c
  have all := reduce_map c.2
  generalize found.reduceOption = ys at e all
  subst all
  rw [List.length_map] at lf
  have open' : f.opened ≠ x.positions.length := v2 ▸ c.1
  cases Option.some.inj e
  have ready : ∀ (o : List Bytes) (r : Option Live), x.Ready { b with run := r, counts, owed := o } m := fun _ _ => ⟨h.ready.key, h.ready.items, h.ready.task⟩
  have take : (f.picks ++ ys).take (f.named + f.asked) = f.picks := List.take_left' o5
  refine .inl ⟨{ f with named := f.named + f.asked, asked, picks := f.picks ++ ys
                        d := stepDigest f.d asked (ys.flatMap (challengeBytes ·.pick)) reply }, reply, rfl, by rw [← v2, ha], rfl, ⟨⟨ready _ _, rfl, ⟨⟨o1, v2 ▸ al, v2 ▸ o3, o4⟩, by simp [o5, lf], ?_, .inr (v4 ▸ shown_length)⟩⟩,
    ⟨v1, v2, v3, v4, ?_⟩, h.plain, fun i y hy => ?_, ⟨f.d, h.team, by rw [List.drop_left' o5]⟩, by rw [take]; exact h.reply,
    fun j hj => by rw [take]; exact h.lists j hj, fun i hi y hy => h.numbers i y ?_, h.chains⟩, by rw [v1]; rfl⟩
  · show f.chains.length = _
    rw [h.chains]; split
    · rfl
    · rw [List.length_map, h.team.signers.1]
  · show 0 < asked + (f.named + f.asked - f.opened)
    rw [← ha, v2]; split <;> omega
  · have hi : i < f.named + f.asked + asked := by
      have := (List.getElem?_eq_some_iff.1 hy).1
      simpa [o5, lf] using this
    refine (picked_iff (ready _ _) ⟨v2, v3, v4⟩ (by omega)).2 ?_
    by_cases c : i < f.named + f.asked
    · exact h.picks i y (by rwa [Option.mem_def, List.getElem?_append_left (by omega)] at hy)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have := each k (by omega)
      rw [Option.mem_def, List.getElem?_append_right (by omega), o5, Nat.add_sub_cancel_left] at hy
      rw [List.getElem?_map, hy, Option.map_some, Option.map_eq_some_iff] at this
      exact this
  · rwa [Option.mem_def, List.getElem?_append_left (by simpa [o5] using hi)] at hy
theorem round_list (team : Team x.g x.all x.S x.s x.first (x.start · |>.1)) (ready : x.Ready b m)
    (run : b.run = some ⟨x.coin, x.positions, x.first, x.first, [], [], [], 0, 0, 0, false, []⟩) : b.round x.g ((rising x.S).map (x.start · |>.2)) =
    Board.steps x.g { b with run := none } x.S x.μ ⟨x.coin, x.positions, x.first, x.first, x.shown, [], [], 0, 0, 0, false, []⟩ x.shown := by
  have coin := (coins_holds x.aes x.g x.all x.S x.s x.μ x.coin x.rid x.positions x.digests).1 _ team
  have sizes : Sizes ((rising x.S).map (x.start · |>.2)) x.p.t.val 64 := ⟨by rw [List.length_map, team.signers.1], fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    simp [Scene.start, starts, padded_length]⟩
  have coin : xorAt ((rising x.S).map (x.start · |>.2)) 0 64 = x.shown := coin
  simp only [Board.round, ready.task.1, run, Live.Cuts, Bool.false_eq_true, false_and, Board.reads, Live.answerBytes, if_true, sizes, not_true_eq_false, if_false, coin, Option.bind_some]
end Scene

theorem begins_holds : Begins := by
  intro x b m r team ready pos len run e
  rw [Scene.round_list team ready run] at e
  refine Scene.goes (f := ⟨x.coin, x.positions, x.first, x.first, x.shown, [], [], 0, 0, 0, false, []⟩) (counts := b.counts) ⟨ready, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨le_rfl, Nat.zero_le _, len, fun _ => rfl, rfl⟩, by simp, team, rfl, fun j hj => ?_, by simp, rfl⟩ e
  exact ⟨rfl, rfl, by simp only [Scene.start, starts, Scene.first, (team.own j hj).1, withForm, team.row.1.bare.pulls, if_false], rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Refine.Frazil.Honest
