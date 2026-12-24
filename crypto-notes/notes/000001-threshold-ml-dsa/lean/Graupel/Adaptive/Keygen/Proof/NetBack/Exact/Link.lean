import Graupel.Adaptive.Keygen.Proof.NetBack.Exact.Transport
import Graupel.Adaptive.Keygen.Proof.Net.Moves
/-! # The relation between the three worlds of a cell, on exact draws -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Exact
open Classical Finset Function Common
open Moulin.Engine (Echo Coins Tag nth)
open MoulinUnaided.EngineWire (Shape Echo.rank)
variable {N : ℕ} (h : Seat N)

/-- Run i of h in the game (a), in the layer (a') and in the static game (b). -/
structure Triple (tags : List (Seat N × Echo × Digest N)) (i : ℕ) (a a' : Run N) (b : Moulin.Engine.Run (Far N h)) : Prop where
  dg : a'.dg = a.dg
  digest : b.dg = named N h a.dg
  party : b.party = h
  given : b.given = 0
  echo : a'.wait.map (·.1) = a.wait.map (·.1)
  empty : ∀ k ∈ a'.kept, k.out = none
  nonce : ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i
  live : ∀ e k, a.wait = some (e, k) → (∀ e' ∈ e, Opens e' ∧ (h, e', a.dg) ∈ tags) ∧
    ∃ k', b.wait = some (e, k') ∧ ∀ r r', Replies r r' → Sim Ended (k r).run (k' r').run
  kept : ∀ k, a.kept = some k → Ended (some k) b.kept
/-- The world w of the game with its tosses τ, the world w' of the layer with its own tosses p, and the world W of the static game. -/
structure Linked (p : Spare N) (w : World N) (τ : Tosses N) (w' : World N) (W : Moulin.Engine.World (Far N h)) : Prop where
  tags : w'.tags = w.tags
  passed : w'.passed = w.passed
  others : ∀ j, j ≠ h → w'.runs j = w.runs j ∧ w'.tape j = w.tape j
  len : (w'.runs h).length = (w.runs h).length ∧ W.runs.length = (w.runs h).length
  each : ∀ i a, (w.runs h)[i]? = some a → ∃ a' b, (w'.runs h)[i]? = some a' ∧ W.runs[i]? = some b ∧ Triple h w.tags i a a' b
  tagged : ∀ e d, (h, e, d) ∈ w.tags → d ≠ [] ∧ ∃ (i : ℕ) (a : Run N), (w.runs h)[i]? = some a ∧ d <:+ a.dg ∧
    (e = .final → a.dg = d ∧ a.kept.isSome ∧ a.wait = none)
  source : ∀ x ∈ W.tags, ∃ d, (h, x.echo, d) ∈ w.tags ∧ Stands h τ x d
  back : ∀ e d, (h, e, d) ∈ w.tags → ∃ x ∈ W.tags, x.echo = e ∧ x.dg = named N h d
  fresh : ∀ z, τ z ≠ none → Spent h w z
  new : w.passed = false → W.passed = []
  spare : ∀ z, ¬ Owned h w z → p z = τ z
  order : ∀ (i : ℕ) b e k, W.runs[i]? = some b → b.wait = some (e, k) →
    ∃ m n, (∀ r, Shape m n (k r).run) ∧ ∀ e', w.Sent h e' i → Echo.rank e' ≤ n
variable {h}

theorem Triple.mono {tags tags' i a a' b} (e : Triple h tags i a a' b) (sub : tags ⊆ tags') : Triple h tags' i a a' b :=
  { e with live := fun x k q => ⟨fun e' m => ⟨((e.live x k q).1 e' m).1, sub ((e.live x k q).1 e' m).2⟩, (e.live x k q).2⟩ }
variable {p : Spare N} {w w' : World N} {τ : Tosses N} {W : Moulin.Engine.World (Far N h)} (net : Linked h p w τ w' W)
include net
/-- A tag that the static game finds stands for the tag of h on this digest. -/
theorem Linked.found {e d x} (q : W.tag e (named N h d) h = some x) : x.echo = e ∧ (h, e, d) ∈ w.tags ∧ Stands h τ x d := by
  obtain ⟨d', m, st⟩ := net.source x (List.mem_of_find?_eq_some q)
  have found := List.find?_some (show W.tags.find? _ = some x from q)
  obtain ⟨-, rfl, same⟩ := of_decide_eq_true found
  rw [held_named _ (by rw [st.dg]; rfl), held_named _ rfl, st.dg] at same
  obtain rfl := named_injective same
  exact ⟨rfl, m, st⟩
theorem Linked.tag_iff {e d} : (W.tag e (named N h d) h).isSome ↔ (h, e, d) ∈ w.tags := by
  refine ⟨fun q => (net.found (Option.some_get q).symm).2.1, fun m => ?_⟩
  obtain ⟨x, mem, rfl, dg⟩ := net.back e d m
  obtain ⟨d', -, st⟩ := net.source x mem
  exact List.find?_isSome.2 ⟨x, mem, decide_eq_true ⟨st.party, rfl, by rw [dg]⟩⟩
variable (hN : N ≤ 128)
include hN in
/-- The toss of the game is the coin that h drew in the static game. -/
theorem Linked.coin {e d} (o : Opens e) (m : (h, e, d) ∈ w.tags) : τ (e, root d) = some (coins (W.coin e (named N h d))) := by
  obtain ⟨x, q⟩ := Option.isSome_iff_exists.1 (net.tag_iff.2 m)
  obtain ⟨rfl, -, st⟩ := net.found q
  obtain ⟨y, c, t⟩ := st.coin o
  rw [t, Moulin.Engine.World.coin, show (Moulin.Engine.honest (named N h d).1.old).head? = some h from head hN, Option.bind_some, q,
    Option.bind_some, c]
  rfl
include hN in
theorem Linked.coin_final (d) : W.coin .final (named N h d) = (0, 0, 1, 0) := by
  rw [Moulin.Engine.World.coin, show (Moulin.Engine.honest (named N h d).1.old).head? = some h from head hN, Option.bind_some]
  rcases q : W.tag .final (named N h d) h with _ | x
  · rfl
  · obtain ⟨e, -, st⟩ := net.found q
    rw [Option.bind_some, st.final e]; rfl
/-- The nonce of h names the run of a digest. -/
theorem Linked.index {i i' : ℕ} {a a' : Run N} (run : (w.runs h)[i]? = some a) (run' : (w.runs h)[i']? = some a') {d : Digest N}
    (ne : d ≠ []) (s : d <:+ a.dg) (s' : d <:+ a'.dg) : i = i' := by
  obtain ⟨_, _, -, -, t⟩ := net.each i a run
  obtain ⟨_, _, -, -, t'⟩ := net.each i' a' run'
  have last {l : Digest N} (s : d <:+ l) : d.getLast ne ∈ l.getLast? := by
    obtain ⟨u, rfl⟩ := s
    rw [List.getLast?_append, List.getLast?_eq_some_getLast ne]; rfl
  exact Sum.inl.inj ((t.nonce _ (last s)).symm.trans (t'.nonce _ (last s')))
/-- The digest after a new reply has no tag of h. -/
theorem Linked.unused {i : ℕ} {a : Run N} (run : (w.runs h)[i]? = some a) {r : Heard N} (nonce : a.dg = [] → r.nonces h = .inl i) (e) :
    (h, e, r :: a.dg) ∉ w.tags := fun m => by
  obtain ⟨-, i', a', run', s, -⟩ := net.tagged e _ m
  have : i' = i := by
    by_cases q : a.dg = []
    · obtain ⟨_, _, -, -, t'⟩ := net.each i' a' run'
      obtain ⟨u, e'⟩ := s
      exact Sum.inl.inj ((t'.nonce r (by rw [← e', q, List.getLast?_append]; rfl)).symm.trans (nonce q))
    · exact net.index run' run q ((List.suffix_cons ..).trans s) List.suffix_rfl
  subst this
  cases run.symm.trans run'
  simpa using s.length_le
theorem Linked.length (j : Seat N) : (w'.runs j).length = (w.runs j).length := by
  by_cases q : j = h
  exacts [q ▸ net.len.1, congrArg _ (net.others j q).1]
theorem Linked.tagged_iff (C e d) : w'.Tagged C e d ↔ w.Tagged C e d := by simp only [World.Tagged, net.tags]
theorem Linked.opened_iff (C e d) : w'.Opened C e d ↔ w.Opened C e d := by simp only [World.Opened, World.Sent, net.tags]
theorem Linked.takes_iff (C j i d e r) : w'.Takes C j i d e r ↔ w.Takes C j i d e r := by
  simp only [World.Takes, net.length, net.tagged_iff]

/-! ## Steps that keep the relation -/
theorem Linked.tape (c : List ℕ) : Linked h p { w with tape := update w.tape h c } τ w' W :=
  { net with others := fun j q => ⟨(net.others j q).1, (net.others j q).2.trans (update_of_ne q ..).symm⟩ }
theorem Linked.tape_other (j : Seat N) (c : List ℕ) :
    Linked h p { w with tape := update w.tape j c } τ { w' with tape := update w'.tape j c } W :=
  { net with others := fun i q => ⟨(net.others i q).1, by
      by_cases e : i = j
      exacts [by subst e; simp only [update_self], by simp only [update_of_ne e, (net.others i q).2]]⟩ }
theorem Linked.runs_other {j : Seat N} (q : j ≠ h) (l : List (Run N)) (x : List (Echo × Digest N)) :
    Linked h p { w with runs := update w.runs j l, tags := x.map (j, ·) ++ w.tags } τ
      { w' with runs := update w'.runs j l, tags := x.map (j, ·) ++ w'.tags } W := by
  have mem (y) : (h, y) ∈ x.map (j, ·) ++ w.tags ↔ (h, y) ∈ w.tags := by simp [q]
  refine ⟨by rw [net.tags], net.passed, fun i e => ⟨?_, (net.others i e).2⟩, ?_, ?_, ?_, ?_, ?_, ?_, net.new, ?_, ?_⟩ <;>
    simp only [update_of_ne q.symm, mem, Spent, Owned, World.Sent]
  · by_cases e' : i = j
    exacts [by subst e'; simp only [update_self], by simp only [update_of_ne e', (net.others i e).1]]
  · exact net.len
  · exact fun i a run => let ⟨a', b, x, y, t⟩ := net.each i a run; ⟨a', b, x, y, t.mono (List.subset_append_right ..)⟩
  exacts [net.tagged, net.source, net.back, net.fresh, net.spare, net.order]
theorem Linked.put_other {j : Seat N} (q : j ≠ h) (i a e) : Linked h p (w.put j i a e) τ (w'.put j i a e) W := by
  have := net.runs_other q ((w.runs j).set i a) (e.toList.map (·, a.dg))
  rw [List.map_map] at this
  unfold World.put
  rw [(net.others j q).1]
  exact this
theorem Linked.fresh_other {j : Seat N} (q : j ≠ h) : Linked h p (w.fresh j) τ (w'.fresh j) W := by
  unfold World.fresh
  rw [(net.others j q).1]
  exact net.runs_other q _ []
theorem Linked.fresh_own (x) : Linked h p (w.fresh h) τ (w'.fresh h) { W with runs := W.runs ++ [opened (G := Far N h) h (task _) x] } := by
  refine ⟨net.tags, net.passed, fun j q => ?_, ?_, fun i a run => ?_, fun e d m => ?_, net.source, net.back, net.fresh, net.new, net.spare,
    fun i b e k run wait => ?_⟩ <;> simp only [World.fresh, update_self] at *
  · simpa only [update_of_ne q] using net.others j q
  · simp only [List.length_append, net.len.1, net.len.2, List.length_singleton, and_self]
  · by_cases l : i < (w.runs h).length
    · rw [List.getElem?_append_left l] at run
      rw [List.getElem?_append_left (net.len.1 ▸ l), List.getElem?_append_left (net.len.2 ▸ l)]
      exact net.each i a run
    · rw [List.getElem?_append_right (not_lt.1 l)] at run
      rw [List.getElem?_append_right (net.len.1 ▸ not_lt.1 l), List.getElem?_append_right (net.len.2 ▸ not_lt.1 l), net.len.1, net.len.2]
      rcases e : i - (w.runs h).length with _ | m <;> rw [e] at run <;> cases run
      exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, nofun, nofun, nofun⟩
  · obtain ⟨ne, i, a, run, rest⟩ := net.tagged e d m
    exact ⟨ne, i, a, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 run).1, run], rest⟩
  · by_cases l : i < W.runs.length
    · exact net.order i b e k ((List.getElem?_append_left l).symm.trans run) wait
    · rw [List.getElem?_append_right (not_lt.1 l)] at run
      rcases q : i - W.runs.length with _ | m <;> rw [q] at run <;> cases run
      cases wait
/-- Run i of h moves on from a to a₂, with the tag e if there is one. -/
theorem Linked.put_own {i : ℕ} {a a₂ a₂' : Run N} {b₂ e} {τ₂ : Tosses N} {X : List (Tag (Far N h))} (run : (w.runs h)[i]? = some a)
    (unfinished : a.kept = none ∨ a.wait.isSome) (suffix : a.dg <:+ a₂.dg)
    (twin : Triple h ((e : Option Echo).toList.map (h, ·, a₂.dg) ++ w.tags) i a₂ a₂' b₂)
    (tag : ∀ e' ∈ e, a₂.dg ≠ [] ∧ (e' = .final → a₂.kept.isSome ∧ a₂.wait = none))
    (step : ∀ z, τ₂ z = τ z ∨ z.1 ∈ e ∧ z.2 = root a₂.dg ∧ τ z = none)
    (shape : ∀ x k, b₂.wait = some (x, k) → ∃ m n, (∀ r, Shape m n (k r).run) ∧ ∀ e', e' ∈ e ∨ w.Sent h e' i → Echo.rank e' ≤ n)
    (stands : ∀ x ∈ X, x.echo ∈ e ∧ Stands h τ₂ x a₂.dg) (all : ∀ e' ∈ e, ∃ x ∈ X, x.echo = e') :
    Linked h p (w.put h i a₂ e) τ₂ (w'.put h i a₂' e) { W with runs := W.runs.set i b₂, tags := X ++ W.tags } := by
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have mem (e' d) : (h, e', d) ∈ e.toList.map (h, ·, a₂.dg) ++ w.tags ↔ e' ∈ e ∧ d = a₂.dg ∨ (h, e', d) ∈ w.tags := by
    cases e <;> simp [eq_comm]
  have fresh (z) (q : τ₂ z ≠ none) : Spent h (w.put h i a₂ e) z := by
    rcases step z with u | u
    · exact fun r m i e => sent_mono (fun y m => (mem y.1 y.2).2 (.inr m)) (net.fresh z (u ▸ q) r m i e)
    · exact Owned.spent ⟨a₂.dg, (mem ..).2 (.inl ⟨u.1, rfl⟩), u.2.1.symm⟩
  have spare (z) (q : ¬ Owned h (w.put h i a₂ e) z) : p z = τ₂ z := by
    rcases step z with u | u
    · exact (net.spare z fun ⟨d, m, r⟩ => q ⟨d, (mem ..).2 (.inr m), r⟩).trans u.symm
    · exact (q ⟨a₂.dg, (mem ..).2 (.inl ⟨u.1, rfl⟩), u.2.1.symm⟩).elim
  have order (i' : ℕ) (b x k) (run' : (W.runs.set i b₂)[i']? = some b) (wait : b.wait = some (x, k)) :
      ∃ m n, (∀ r, Shape m n (k r).run) ∧ ∀ e', (w.put h i a₂ e).Sent h e' i' → Echo.rank e' ≤ n := by
    by_cases q : i = i'
    · subst q
      rw [List.getElem?_set_self (net.len.2 ▸ lt)] at run'
      cases run'
      obtain ⟨m, n, s, l⟩ := shape x k wait
      exact ⟨m, n, s, fun e' ⟨d, u, r⟩ => l e' (((mem ..).1 u).imp And.left fun u => ⟨d, u, r⟩)⟩
    · obtain ⟨m, n, s, l⟩ := net.order i' b x k ((List.getElem?_set_ne q).symm.trans run') wait
      refine ⟨m, n, s, fun e' ⟨d, u, r, last, named⟩ => l e' ⟨d, ((mem ..).1 u).resolve_left fun v => ?_, r, last, named⟩⟩
      exact q (Sum.inl.inj ((twin.nonce r (v.2 ▸ last)).symm.trans named))
  refine ⟨?_, net.passed, fun j q => ?_, ?_, fun i' a' run' => ?_, fun e' d m => ?_, fun x m => ?_, fun e' d m => ?_,
    fresh, net.new, spare, order⟩ <;> clear fresh spare order <;> simp only [World.put, update_self, mem] at *
  · rw [twin.dg, net.tags]
  · simpa only [update_of_ne q] using net.others j q
  · simpa only [List.length_set] using net.len
  · by_cases q : i = i'
    · subst q
      rw [List.getElem?_set_self lt] at run'
      cases run'
      exact ⟨_, _, List.getElem?_set_self (net.len.1 ▸ lt), List.getElem?_set_self (net.len.2 ▸ lt), twin⟩
    · simp only [List.getElem?_set_ne q] at run' ⊢
      obtain ⟨x, y, p, p', t⟩ := net.each i' a' run'
      exact ⟨x, y, p, p', t.mono (List.subset_append_right ..)⟩
  · rcases m with ⟨m, rfl⟩ | m
    · exact ⟨(tag e' m).1, i, a₂, List.getElem?_set_self lt, List.suffix_rfl, fun q => ⟨rfl, (tag e' m).2 q⟩⟩
    obtain ⟨ne, i', a', run', s, last⟩ := net.tagged e' d m
    by_cases q : i = i'
    · subst q
      cases run.symm.trans run'
      refine ⟨ne, i, a₂, List.getElem?_set_self lt, s.trans suffix, fun f => ?_⟩
      obtain ⟨-, k, stop⟩ := last f
      rcases unfinished with u | u <;> simp [u, stop] at k u
    · exact ⟨ne, i', a', (List.getElem?_set_ne q).trans run', s, last⟩
  · rcases List.mem_append.1 m with m | m
    · exact ⟨_, .inl ⟨(stands x m).1, rfl⟩, (stands x m).2⟩
    · obtain ⟨d, m', st⟩ := net.source x m
      exact ⟨d, .inr m', { st with coin := fun o => let ⟨y, c, t⟩ := st.coin o
        ⟨y, c, (step _).elim (·.trans t) fun q => nomatch t.symm.trans q.2.2⟩ }⟩
  · rcases m with ⟨m, rfl⟩ | m
    · obtain ⟨x, p, rfl⟩ := all e' m
      exact ⟨x, List.mem_append_left _ p, rfl, (stands x p).2.dg⟩
    · obtain ⟨x, p, rest⟩ := net.back e' d m
      exact ⟨x, List.mem_append_right _ p, rest⟩
theorem Linked.pass (i : ℕ) : Linked h p { w with passed := true } τ { w' with passed := true } { W with passed := [i] } :=
  { net with passed := rfl, new := nofun }
theorem Linked.up {α : Type} {l : List α} (len : l.length = (w.runs h).length) {j : ℕ} {b} (e : l[j]? = some b) :
    ∃ a, (w.runs h)[j]? = some a := ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
/-- A toss that h will never tag is drawn on both sides. -/
theorem Linked.draw {e d} (open' : ∀ r ∈ d.getLast?, ∀ i, r.nonces h = .inl i → w.Sent h e i) (free : ¬ Owned h w (e, root d)) (y) :
    Linked h (update p (e, root d) (some y)) w (update τ (e, root d) (some y)) w' W := { net with
  source := fun x m => let ⟨d', tag, st⟩ := net.source x m
    ⟨d', tag, { st with coin := fun o => let ⟨v, c, t⟩ := st.coin o
      ⟨v, c, (update_of_ne (fun q => free ⟨d', (congrArg Prod.fst q :) ▸ tag, congrArg Prod.snd q⟩) ..).trans t⟩ }⟩
  fresh := fun z q => by
    by_cases u : z = (e, root d)
    · subst u; exact fun r m => open' r (Option.mem_toList.1 m)
    · exact net.fresh z (by rwa [update_of_ne u] at q)
  spare := fun z q => by
    by_cases u : z = (e, root d)
    exacts [by subst u; simp only [update_self], by simp only [update_of_ne u, net.spare z q]] }
include hN in
/-- The layer holds the rows of all parties but h. -/
theorem Linked.rows (s d) : w'.rows s d = update (w.rows s d) h.party 0 := by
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
    obtain ⟨a, run⟩ := net.up net.len.1 run'
    obtain ⟨_, _, same, -, twin⟩ := net.each j a run
    cases run'.symm.trans same
    rcases k : a'.kept with _ | x
    · simp only [Option.bind_some, k, Option.elim_none]
    · simp only [Option.bind_some, k, Option.elim_some, twin.empty x k, Option.elim_none]
  · rw [update_of_ne q]
    refine dite_congr rfl (fun l => ?_) fun _ => rfl
    simp only [(net.others ⟨i, l⟩ fun e => q (Fin.ext ((congrArg Fin.val e).trans (party_val hN h).symm))).1]
end Graupel.Adaptive.Keygen.Net.Exact
