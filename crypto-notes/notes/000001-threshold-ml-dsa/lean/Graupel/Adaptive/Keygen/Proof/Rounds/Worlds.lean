import Graupel.Adaptive.Keygen.Proof.Rounds.Towers
import Graupel.Adaptive.Keygen.Proof.Net.Engine
import Graupel.Adaptive.Keygen.Proof.Plays.Ends
/-! # All rounds on real messages: one step of a run of h in the three worlds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins Body)
open Net (Seat Base Far World Linked Opens Next Ends Steps Ended Rises named settled root coins body)
variable {N : ℕ} {h : Seat N}

theorem of_pure {α β : Type} {Rel : α → β → Prop} {a b} (e : Coupled Rel 1 0 (.pure a) (.pure b)) : Rel a b := by
  have := e (fun x => ind (x = a)) (fun y => ind (Rel a y)) (fun _ => ind_le_one _) fun x y r => by
    by_cases q : x = a
    exacts [by rw [ind_pos (q ▸ r : Rel a y)]; exact ind_le_one _, by rw [ind_neg q]; exact zero_le]
  by_contra q
  simp [ind_neg q, ind_pos] at this
variable (h) in
/-- What the layer reads after a step of h. -/
def watched (w' : World N) (i : ℕ) (d : Net.Digest N) (m : Moulin.Engine.Seen (Far N h)) (W : Moulin.Engine.World (Far N h)) :
    Option (Body (Base N)) × World N := m.elim (none, w'.put h i ⟨d, none, none⟩ none) fun m => (some (body m.1),
  if (W.tag .final (named N h d) h).isSome then w'.put h i ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
  else let e := W.runs[i]?.bind fun a => a.wait.bind (·.1); w'.put h i ⟨d, some (e, fun _ => failure), none⟩ e)
/-- The echo that a run sends with its last message. -/
def echo (a : Net.Run N) : Option Echo := if a.kept.isSome then some .final else a.wait.bind (·.1)
theorem tossed_keeps {τ : Net.Tosses N} {d x y z v} (e : τ z = some v) : Net.tossed τ d x y z = some v := by
  unfold Net.tossed
  generalize Option.filter _ _ = o
  rcases o with _ | u
  · exact e
  · simp only [Option.elim_some]
    split_ifs with q
    exacts [(update_of_ne (fun f => by rw [← f, e] at q; cases q) ..).trans e, e]
/-- The results of a step of run i of h, on the digest d, where x is the fresh value for a toss. -/
structure Stepped (w w' : World N) (τ : Net.Tosses N) (i : ℕ) (d : Net.Digest N) (x : Coins (Base N)) (r r' : Option (Body (Base N)) × World N)
    (τ₂ : Net.Tosses N) (W₂ : Moulin.Engine.World (Far N h)) (a a' : Net.Run N) : Prop where
  same : r.1 = r'.1
  net : Linked h (fun _ => none) r.2 τ₂ r'.2 W₂
  runs : r.2.runs h = (w.runs h).set i a ∧ r'.2.runs h = (w'.runs h).set i a'
  tags : r.2.tags = (echo a).toList.map (h, ·, d) ++ w.tags
  dg : a.dg = d
  echoes : echo a' = echo a
  kept : a'.kept.isSome = a.kept.isSome
  fresh : ∀ e ∈ echo a, Opens e → ¬ w.Sent h e i ∧ τ₂ (e, root d) = some x
  old : ∀ z v, τ z = some v → τ₂ z = some v
theorem own_step (hN : N ≤ 128) {w w' τ W} (net : Linked h (fun _ => none) w τ w' W) {i : ℕ} {a : Net.Run N} {d} (run : (w.runs h)[i]? = some a)
    (unfinished : a.kept = none ∨ a.wait.isSome) (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl i)
    (new : ∀ e, (h, e, d) ∉ w.tags) {b : Moulin.Engine.Run (Far N h)} (dg : b.dg = named N h d) (party : b.party = h) (given : b.given = 0)
    {y x y'} (step : Steps Ended (Prod.fst y, x) y') (first : d = [] → ∃ m k, y' = .inr (m, k) ∧ m.echo = none) (rise : Rises w i y')
    {E : Evaluator} (F : Primitives E) : ∃ a₂ a₂', Stepped w w' τ i d x (w.after h i d y)
      (watched h w' i d (settled W i b y').1 (settled W i b y').2) (Net.tossed τ d y.1 x) (settled W i b y').2 a₂ a₂' := by
  have point := Net.own_point (T := 0) (F := F) (c := .opened) (n := 0) (t := fun _ => none) (s := ⟨0, 0, 0, 0, 0, 0, 0⟩)
    (z := Plays.lonely 0 N F ⟨0, 0, 0, 0, 0, 0, 0⟩ 0 0) hN net run unfinished suffix nonce new dg party given step first rise
  rw [Net.law_watch hN] at point
  obtain ⟨same, -, τ₂, W₂, e₁, e₂, linked⟩ := of_pure point
  obtain rfl : Net.tossed τ d y.1 x = τ₂ := funext fun z => congrFun e₁ (.inr z)
  obtain rfl : (settled W i b y').2 = W₂ := congrArg (·.1.2.1) e₂
  have lt : i < W.runs.length := net.len.2 ▸ (List.getElem?_eq_some_iff.1 run).1
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> rcases y' with (_ | k') | ⟨m', k'⟩ <;> try exact step.elim
  · exact ⟨⟨d, none, none⟩, ⟨d, none, none⟩, same, linked, ⟨update_self .., update_self ..⟩, rfl, rfl, rfl, rfl, nofun, fun _ _ => tossed_keeps⟩
  · have tag := linked.tag_iff.2 (List.mem_cons_self (a := (h, Echo.final, d)))
    exact ⟨⟨d, none, some k⟩, ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩, same, linked,
      ⟨update_self .., (congrArg (fun x : World N => x.runs h) (if_pos tag)).trans (update_self ..)⟩, rfl, rfl, rfl, rfl,
      fun e q o => by (cases q; rcases o with o | o | o <;> cases o), fun _ _ => tossed_keeps⟩
  obtain ⟨heads, -⟩ := step
  have tag : ¬ _ := fun q => (List.mem_append.1 (linked.tag_iff (e := .final) (d := d).1 q)).elim (fun q => by
    obtain ⟨e, q, f⟩ := List.mem_map.1 q
    cases f
    rcases heads.opens _ (Option.mem_toList.1 q) with o | o | o <;> cases o) (new _)
  have wait : ((settled W i b (.inr (m', k'))).2.runs[i]?.bind fun a => a.wait.bind (·.1)) = m.echo := by
    simp only [settled, List.getElem?_set_self lt, Option.bind_some, heads.echo]
  refine ⟨⟨d, some (m.echo, k), none⟩, ⟨d, some (m.echo, fun _ => failure), none⟩, same, linked,
    ⟨update_self .., (congrArg (fun x : World N => x.runs h) (if_neg tag)).trans ?_⟩, rfl, rfl, rfl, rfl, fun e q o => ?_, fun _ _ => tossed_keeps⟩
  · rw [wait]; exact update_self ..
  have q : m.echo = some e := q
  have unsent := (rise m' k' rfl).1 e (heads.echo ▸ q)
  have ne : d ≠ [] := fun l => by
    obtain ⟨_, _, q', none⟩ := first l
    cases q'
    rw [heads.echo, q] at none; cases none
  have blank : τ (e, root d) = none := by_contra fun u =>
    have last := List.getLast?_eq_some_getLast ne
    unsent (net.fresh _ u _ (Option.mem_toList.2 last) i (nonce _ last))
  refine ⟨unsent, ?_⟩
  simp only [Net.tossed, Sum.getRight?_inr, Option.bind_some, q, Option.filter_some, o, decide_true, if_true, Option.elim_some, blank,
    update_self]

variable {T : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
theorem law_watch (hN : N ≤ 128) (i d) (w' : World N) (m) (s W b v t) (z : Pot J h) (g : Tags J) :
    lawWith (upper T J loads F c n h) (watch T J loads F c h i d w' m) (z, g, state loads c n s W b v t) =
      .pure (watched h w' i d m W, z, g, state loads c n s W b v t) := by
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((law_static ..).trans ((congrArg (PMF.map _) (remote_look ..)).trans
    (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_))
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((law_static ..).trans ((congrArg (PMF.map _)
    (remote_coin hN s W b v t (e := .final) (fun e => nomatch e) d)).trans (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_))
  refine congrArg (fun x => PMF.pure (x, z, g, state loads c n s W b v t)) ?_
  rcases m with _ | m
  · rfl
  simp only [watched, Option.elim_some, List.getElem?_map, Option.bind_map, comp_def]
  split_ifs with a b <;> first | rfl | simp_all
end Graupel.Adaptive.Keygen.Rounds
