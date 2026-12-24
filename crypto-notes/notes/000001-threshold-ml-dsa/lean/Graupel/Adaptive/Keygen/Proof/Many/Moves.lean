import Graupel.Adaptive.Keygen.Proof.Many.Sessions
/-! # Many key generations: each move keeps the relation until h falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins scene nth)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Whole.Mirror (with_left map_same)
open Net (Seat Base World Far Tosses Tables Opens Stat Transports far state tables later string law_later party_val)
open Plays (Real Lone Tied)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}

/-! ## Rows -/
section
variable (hN : N ≤ 128) {w w' : World N} {τ τ' : Tosses N} {W : Moulin.Engine.World (Far N h)} {b : Bool} (near : Beside h m w τ w' τ' W b)
include near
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
include hN
/-- The layer holds the rows of all parties but h. -/
theorem Beside.rows {d} (g : Target N h m d) (s) : w'.rows s d = update (w.rows s d) h.party 0 := by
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
end
/-- The static game hands the rows of h to the game with one party. -/
theorem Beside.passes (hN : N ≤ 128) {w w' : World N} {τ τ' W} (near : Beside h m w τ w' τ' W false) {d} (g : Target N h m d)
    (tag : (h, .final, d) ∈ w.tags) (s : Crs (Far N h)) (z : Lone T N F) (t : Answers) :
    far T N F c 1 h (.pass 0 ()) (state 1 s W false z t) = .pure (some (), state 1 s { W with passed := [0] } true
      (z.1, { z.2.1 with held := w.rows (string s) d h.party, round := 22 }, z.2.2) t) := by
  obtain ⟨a, run, rfl⟩ := near.ended g tag
  obtain ⟨a', -, run', dg, -⟩ := near.own run
  have e := near.link.passes (c := c) (n := 1) hN ((mem_proj g).2 tag) rfl s z t
  have zero : ((proj h m false w').runs h).findIdx (·.dg = a.dg.map (renamed N h m)) = 0 := by
    simp [proj, run', moved, dg, List.findIdx_cons]
  have one := (Net.first_of (p := (·.dg = a.dg)) run (decide_eq_true rfl) fun j x e q => near.only e (of_decide_eq_true q ▸ g)).1
  have rows : (proj h m false w).rows (string s) (a.dg.map (renamed N h m)) h.party = w.rows (string s) a.dg h.party := by
    unfold World.rows nth
    rw [dif_pos ((party_val hN h).trans_lt h.2), dif_pos ((party_val hN h).trans_lt h.2)]
    simp only [party_val hN, Fin.eta, one]
    simp [proj, run, moved]
  dsimp only at e
  rwa [zero, rows] at e

/-! ## The answers of the game -/
abbrev Stand (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) := Stage N (Real T N D F)
variable (loads c n) in
def plainly (s : Crs (Base N)) (x : Move T N F) (u : Stand T N D F) : Net.Code N (x.Ans T N D F × Stand T N D F) :=
  answer T N loads D F c n s x u
variable (h m) in
def Used (S : List (Net.Digest N × Real T N D F)) : Prop := ∃ u ∈ S, Target N h m u.1
variable (loads c n h m) in
/-- The answers of the game, where the first session of run m starts from the state a. -/
def planted (s : Crs (Base N)) (a : Real T N D F) : (x : Move T N F) → Stand T N D F → Net.Code N (x.Ans T N D F × Stand T N D F)
  | .pass d, (w, L, S) => if (d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d) ∧ Target N h m d ∧ ¬ Used h m S then
      pure (some (replay L a).1, w, L, S ++ [(d, entered (w.rows s d) (replay L a).2)]) else plainly loads c n s (.pass d) (w, L, S)
  | x, u => plainly loads c n s x u
section
variable (s : Crs (Base N)) (w : World N) (L : List Party) (S : List (Net.Digest N × Real T N D F))
theorem plainly_ask (z) : plainly loads c n s (.ask z) (w, L, S) = (·, w, L, S) <$> later N (call z) := by rw [later, via_call]; rfl
theorem plainly_fall (i) : plainly loads c n s (.fall i) (w, L, S) = pure (if Falls T N L i then
    (some (S.map fun u => (fell i u.2).1), w, L ++ [i], S.map fun u => (u.1, (fell i u.2).2)) else (none, w, L, S)) := by
  have e : plainly loads c n s (.fall i) (w, L, S) = if Falls T N L i then (fun y => (some (y.map (·.1)), w, L ++ [i], y.map (·.2))) <$>
      S.mapM fun u => (fun r => (r.1, u.1, r.2)) <$> later N (Plays.real loads c (.fall i) u.2) else pure (none, w, L, S) := rfl
  have f (u : Net.Digest N × Real T N D F) : (fun r => (r.1, u.1, r.2)) <$> later N (Plays.real loads c (.fall i) u.2) =
      pure ((fell i u.2).1, u.1, (fell i u.2).2) := by rw [real_fall]; rfl
  rw [e, funext f, map_pure']
  split_ifs
  · rw [map_pure, List.map_map, List.map_map]; rfl
  · rfl
theorem plainly_within (k x) : plainly loads c n s (.within k x) (w, L, S) = (S[k]?.filter fun _ => ∀ i, x ≠ .fall i).elim
    (pure (none, w, L, S)) fun u => (fun r => (some r.1, w, L, S.set k (u.1, r.2))) <$> later N (Plays.real loads c x u.2) := rfl
theorem plainly_coin (e d) : plainly loads c n s (.coin e d) (w, L, S) = if Opens e ∧ w.Opened L.toFinset e d then
    (fun x => (some x, w, L, S)) <$> (call (Sum.inr (e, Net.root d)) : Net.Code N _) else pure (none, w, L, S) := rfl
theorem plainly_pass (d) : plainly loads c n s (.pass d) (w, L, S) = if d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d then
    (fun r : _ × Real T N D F => (some r.1, w, L, S ++ [(d, r.2)])) <$> later N (opening T N loads D F c L (w.rows s d)) else pure (none, w, L, S) := rfl
end
theorem set_fst {α β : Type} (S : List (α × β)) (k : ℕ) (lt : k < S.length) (y : β) : (S.set k (S[k].1, y)).map (·.1) = S.map (·.1) :=
  List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_set]
    split_ifs with q
    exacts [by subst q; rfl, rfl]
/-- How a move changes the network, the fallen parties and the digests of the sessions. -/
def Moved (n : ℕ) (u u' : Stand T N D F) : Prop := (Sound n u.1 → u.1.tags ⊆ u'.1.tags ∧ Sound n u'.1) ∧
  (u'.2.1 = u.2.1 ∨ ∃ i, Falls T N u.2.1 i ∧ u'.2.1 = u.2.1 ++ [i]) ∧
  (u'.2.2.map (·.1) = u.2.2.map (·.1) ∨ ∃ d, u.1.Tagged u.2.1.toFinset .final d ∧ u'.2.2.map (·.1) = u.2.2.map (·.1) ++ [d])
theorem plainly_moves {s x} {u : Stand T N D F} {X r} (hr : r ∈ (lawWith (ro (tables N)) (plainly loads c n s x u) X).support) :
    Moved n u r.1.2 := by
  obtain ⟨w, L, S⟩ := u
  have still : Moved n (w, L, S) (w, L, S) := ⟨fun u => ⟨List.Subset.refl _, u⟩, .inl rfl, .inl rfl⟩
  rcases x with z | i | ⟨k, x⟩ | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact still
  · rw [plainly_fall, mem_lawWith_pure] at hr
    subst hr
    split_ifs with q
    exacts [⟨still.1, .inr ⟨i, q, rfl⟩, .inl (List.map_map ..)⟩, still]
  · rw [plainly_within] at hr
    rcases e : S[k]?.filter _ with _ | u <;> rw [e] at hr
    · rw [mem_lawWith_pure.1 hr]; exact still
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 (Option.mem_filter_iff.1 e).1
      exact ⟨still.1, .inl rfl, .inl (set_fst ..)⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨fun u => engine_sound Net.transports u s _ _ X y hy, .inl rfl, .inl rfl⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨fun u => engine_sound Net.transports u s _ _ X y hy, .inl rfl, .inl rfl⟩
  · rw [plainly_coin] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact still
    · rw [mem_lawWith_pure.1 hr]; exact still
  · rw [plainly_pass] at hr
    split_ifs at hr with q
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨still.1, .inl rfl, .inr ⟨d, q.2, List.map_append ..⟩⟩
    · rw [mem_lawWith_pure.1 hr]; exact still
  · rw [mem_lawWith_pure.1 hr]; exact still
theorem planted_moves {s a x} {u : Stand T N D F} {X r} (hr : r ∈ (lawWith (ro (tables N)) (planted loads c n h m s a x u) X).support) :
    Moved n u r.1.2 := by
  rcases x with z | i | ⟨k, x⟩ | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j <;> try exact plainly_moves hr
  obtain ⟨w, L, S⟩ := u
  rw [planted] at hr
  split_ifs at hr with q
  · rw [mem_lawWith_pure.1 hr]; exact ⟨fun u => ⟨List.Subset.refl _, u⟩, .inl rfl, .inr ⟨d, q.1.2, List.map_append ..⟩⟩
  · exact plainly_moves hr
variable (loads c n h m) in
/-- The same, where the toss of a tag of run m is drawn at once. -/
def eager (s : Crs (Base N)) (a : Real T N D F) (x : Move T N F) (u : Stand T N D F) : Net.Code N (x.Ans T N D F × Stand T N D F) :=
  planted loads c n h m s a x u >>= fun r => touch h m r.2.1 >>= fun _ => pure r
theorem eager_stays (s a x) (u : Stand T N D F × Tables N) (lost : h.party ∈ u.1.2.1) :
    ∀ r ∈ (under (ro (tables N)) (eager loads c n h m s a) x u).support, h.party ∈ r.2.1.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨y, hy, rest⟩ := mem_lawWith_seq.1 hy
  obtain ⟨_, -, rest⟩ := mem_lawWith_seq.1 rest
  rw [mem_lawWith_pure.1 rest]
  rcases (planted_moves hy).2.1 with e | ⟨i, -, e⟩ <;> simp only [e]
  exacts [lost, List.mem_append_left _ lost]
end Graupel.Adaptive.Keygen.Many
