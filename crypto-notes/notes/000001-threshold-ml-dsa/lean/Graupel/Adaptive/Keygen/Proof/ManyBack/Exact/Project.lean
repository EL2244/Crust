import Graupel.Adaptive.Keygen.Proof.Many.Step
import Graupel.Adaptive.Keygen.Proof.NetBack.Exact.Engine
/-! # Many key generations on exact draws: the relation of Proof.Many.Project -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many.Exact
open Classical Finset Function Common
open Moulin.Engine (Echo nth)
open Net (Seat Heard World Far Tosses Opens root party_val)
open Net.Exact (Linked)
variable {N : ℕ} {h : Seat N} {m : ℕ} {b : Bool} {w w' : World N} {τ τ' : Tosses N}

/-! ## The relation -/
variable (h m) in
/-- The world w of the game with its tosses τ, the world w' of the layer with its private tosses τ', and the world W of the static
game. -/
structure Beside (w : World N) (τ : Tosses N) (w' : World N) (τ' : Tosses N) (W : Moulin.Engine.World (Far N h)) (b : Bool) : Prop where
  link : Linked h (seen h m τ') (proj h m b w) (seen h m τ) (proj h m b w') W
  tags : w'.tags = w.tags
  runs : ∀ j (i : ℕ), ¬ (j = h ∧ i = m) → (w'.runs j)[i]? = (w.runs j)[i]?
  len : ∀ j, (w'.runs j).length = (w.runs j).length
  nonce : ∀ (i : ℕ) (a : Net.Run N), (w.runs h)[i]? = some a → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i
  rest : ∀ z, ¬ Target N h m z.2 → τ' z = τ z
  passed : w.passed = b ∧ w'.passed = b
variable {W : Moulin.Engine.World (Far N h)} (near : Beside h m w τ w' τ' W b)
include near
theorem Beside.tape {j} (q : j ≠ h) : w'.tape j = w.tape j := (near.link.others j q).2
theorem Beside.others {j} (q : j ≠ h) : w'.runs j = w.runs j := List.ext_getElem? fun i => near.runs j i fun e => q e.1
theorem Beside.tagged_iff (C e d) : w'.Tagged C e d ↔ w.Tagged C e d := by simp only [World.Tagged, near.tags]
theorem Beside.opened_iff (C e d) : w'.Opened C e d ↔ w.Opened C e d := by simp only [World.Opened, World.Sent, near.tags]
/-- A toss on a first reply that names run m, and that h has not tagged, is private on both sides. -/
theorem Beside.free {e d} (g : Target N h m d) (none : ∀ d', (h, e, d') ∈ w.tags → root d' ≠ root d) :
    ¬ Net.Owned h (proj h m b w) (e, root (d.map (renamed N h m))) := fun ⟨d', tag, same⟩ => by
  have e' : root (d'.map (renamed N h m)) = root d := by rw [root_map, same, root_map, twice]
  exact none _ ((mem_proj (target_root.1 (e' ▸ target_root.2 g))).1 (by rwa [twice])) e'
theorem Beside.draw {e d} (g : Target N h m d) (sent : w.Sent h e m) (none : ∀ d', (h, e, d') ∈ w.tags → root d' ≠ root d) (y) :
    Beside h m w (update τ (e, root d) (some y)) w' (update τ' (e, root d) (some y)) W b := by
  refine { near with link := ?_, rest := fun u q => ?_ }
  · rw [seen_update (target_root.2 g), seen_update (target_root.2 g), ← root_map]
    refine near.link.draw (fun r last i nonce => ?_) (near.free g none) y
    obtain rfl : i = 0 := Sum.inl.inj (nonce.symm.trans (g.last r last))
    obtain ⟨d', tag, g'⟩ := sent
    obtain ⟨r', last'⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (mt List.map_eq_nil_iff.1 (Target.ne g')))
    exact ⟨_, (mem_proj g').2 tag, r', last', Target.last g' r' last'⟩
  · have ne : u ≠ (e, root d) := by rintro rfl; exact q (target_root.2 g)
    simp only [update_of_ne ne, near.rest u q]
theorem Beside.takes_iff (C j i d e r) : w'.Takes C j i d e r ↔ w.Takes C j i d e r := by
  simp only [World.Takes, near.len, near.tagged_iff]
theorem Beside.toss {z y} (t : ¬ Target N h m z.2) : Beside h m w (update τ z y) w' (update τ' z y) W b :=
  { near with
    link := by rw [seen_other t, seen_other t]; exact near.link
    rest := fun u q => by
      by_cases e : u = z
      exacts [by subst e; simp only [update_self], by simp only [update_of_ne e, near.rest u q]] }
theorem Beside.tapes (j) (l l' : List ℕ) (e : j ≠ h → l = l') :
    Beside h m { w with tape := update w.tape j l } τ { w' with tape := update w'.tape j l' } τ' W b :=
  { near with link := { near.link with others := fun i q => ⟨(near.link.others i q).1, by
      show update w'.tape j l' i = update w.tape j l i
      by_cases f : i = j
      · subst f; simp only [update_self, e q]
      · simp only [update_of_ne f, near.tape q]⟩ } }
/-- The parts of the relation that a step of any run keeps. -/
theorem Beside.put {j i a a' e τ₂ W₂} (link : Linked h (seen h m τ') (proj h m b (w.put j i a e)) (seen h m τ₂) (proj h m b (w'.put j i a' e)) W₂)
    (dg : a'.dg = a.dg) (same : ¬ (j = h ∧ i = m) → a' = a) (nonce : j = h → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i)
    (rest : ∀ z, ¬ Target N h m z.2 → τ₂ z = τ z) : Beside h m (w.put j i a e) τ₂ (w'.put j i a' e) τ' W₂ b := by
  refine ⟨link, by simp only [World.put, dg, near.tags], fun j' i' q => ?_, fun j' => by simp only [length_put, near.len],
    fun i' a₂ run => ?_, fun z q => (near.rest z q).trans (rest z q).symm, near.passed⟩
  · rw [get_put, get_put, near.len]
    split_ifs with f
    · rw [same fun u => q ⟨f.1.trans u.1, f.2.1.trans u.2⟩]
    · exact near.runs j' i' q
  · rw [get_put] at run
    split_ifs at run with f
    · cases run; exact f.2.1 ▸ nonce f.1.symm
    · exact near.nonce i' a₂ run
theorem Beside.put_other {j i a e} (q : ¬ (j = h ∧ i = m)) (nonce : j = h → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i) :
    Beside h m (w.put j i a e) τ (w'.put j i a e) τ' W b := by
  have t (l : j = h) (e') (_ : e' ∈ e) : ¬ Target N h m a.dg := not_target (fun f => q ⟨l, f⟩) (nonce l)
  exact near.put (by rw [proj_put_other q t, proj_put_other q t]; exact near.link) rfl (fun _ => rfl) nonce fun _ _ => rfl
theorem Beside.fresh {j W₂} (link : Linked h (seen h m τ') (proj h m b (w.fresh j)) (seen h m τ) (proj h m b (w'.fresh j)) W₂) :
    Beside h m (w.fresh j) τ (w'.fresh j) τ' W₂ b := by
  refine ⟨link, near.tags, fun j' i q => ?_, fun j' => ?_, fun i a run => ?_, near.rest, near.passed⟩ <;> simp only [World.fresh] at *
  · by_cases f : j' = j
    · subst f
      simp only [update_self, List.getElem?_append, near.len, near.runs j' i q]
    · simp only [update_of_ne f, near.runs j' i q]
  · by_cases f : j' = j
    · subst f; simp only [update_self, List.length_append, near.len]
    · simp only [update_of_ne f, near.len]
  · by_cases f : h = j
    · subst f
      rw [update_self, List.getElem?_append] at run
      split_ifs at run
      · exact near.nonce i a run
      · cases List.mem_singleton.1 (List.mem_of_getElem? run); nofun
    · exact near.nonce i a (by rwa [update_of_ne f] at run)
theorem Beside.fresh_other {j} (q : ¬ (j = h ∧ (w.runs j).length = m)) : Beside h m (w.fresh j) τ (w'.fresh j) τ' W b :=
  near.fresh (by rw [proj_fresh_other q, proj_fresh_other (near.len j ▸ q)]; exact near.link)
/-- Run m in the game, in the layer and in the static game. -/
theorem Beside.own {a} (run : (w.runs h)[m]? = some a) : ∃ a' b', (w'.runs h)[m]? = some a' ∧ a'.dg = a.dg ∧ W.runs[0]? = some b' ∧
    Net.Exact.Triple h (proj h m b w).tags 0 (moved h m a) (moved h m a') b' := by
  obtain ⟨x, b', run', far, twin⟩ := near.link.each 0 _ (proj_run run)
  obtain ⟨a', e⟩ : ∃ a', (w'.runs h)[m]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (near.len h ▸ (List.getElem?_eq_some_iff.1 run).1)⟩
  cases (proj_run e).symm.trans run'
  exact ⟨a', b', e, by rw [← twice (h := h) (m := m) a'.dg, ← twice (h := h) (m := m) a.dg]; exact congrArg _ twin.dg, far, twin⟩
theorem Beside.ended {d} (g : Target N h m d) (tag : (h, .final, d) ∈ w.tags) : ∃ a, (w.runs h)[m]? = some a ∧ a.dg = d := by
  obtain ⟨-, i, a, run, -, last⟩ := near.link.tagged _ _ ((mem_proj g).2 tag)
  rcases e : (w.runs h)[m]? with _ | a₀
  · simp [proj, e] at run
  · have : a = moved h m a₀ := by simpa [proj, e] using List.mem_of_getElem? run
    refine ⟨a₀, rfl, ?_⟩
    rw [← twice (h := h) (m := m) a₀.dg, ← twice (h := h) (m := m) d]
    exact congrArg _ (this ▸ (last rfl).1 :)
theorem Beside.only {i : ℕ} {a} (run : (w.runs h)[i]? = some a) (g : Target N h m a.dg) : i = m :=
  by_contra fun q => not_target q (near.nonce i a run) g
/-- The layer holds the rows of all parties but h. -/
theorem Beside.rows (hN : N ≤ 128) {d} (g : Target N h m d) (s) : w'.rows s d = update (w.rows s d) h.party 0 := by
  funext i
  unfold World.rows nth
  by_cases q : i = h.party
  · subst q
    rw [update_self, dif_pos ((party_val hN h).trans_lt h.2)]
    simp only [party_val hN, Fin.eta]
    generalize e : (w'.runs h).find? _ = o
    rcases o with _ | a'
    · rfl
    obtain ⟨j, run'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    have dg := List.find?_some e
    rw [decide_eq_true_eq] at dg
    obtain rfl : j = m := by_contra fun l => l (near.only ((near.runs h j fun u => l u.2).symm.trans run') (dg ▸ g))
    obtain ⟨_, _, same, -, -, twin⟩ := near.own (List.getElem?_eq_getElem (near.len h ▸ (List.getElem?_eq_some_iff.1 run').1))
    cases run'.symm.trans same
    rcases k : a'.kept with _ | x
    · simp only [Option.bind_some, k, Option.elim_none]
    · simp only [Option.bind_some, k, Option.elim_some, twin.empty x k, Option.elim_none]
  · rw [update_of_ne q]
    refine dite_congr rfl (fun l => ?_) fun _ => rfl
    simp only [near.others (j := ⟨i, l⟩) fun e => q (Fin.ext ((congrArg Fin.val e).trans (party_val hN h).symm))]
end Graupel.Adaptive.Keygen.Many.Exact
