import Graupel.Adaptive.Keygen.Witness.NetRounds
/-! # The claims on the game on the lattice engine, from the last rounds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure May sure_bind sure_map sure_serve_bind sure_all sure_skip chance_one chance_pos)
open Moulin.Engine (Crs Echo Got Steps Coins Scene Quiet)
open Keygen.Whole.Relay (sure_each)
open Keygen.Whole.Relay.Rates (still still_mem mem_indep mem_unif)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {s : Crs (Base N)} {g : Fixed N}

attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws

/-! ## The start -/
variable (T N D F c) in
/-- The first state of the later game. -/
def opening (ω : Party → D.Ω) (x : Party → Party → Keygen.Whole.Point) (K : Party × Party → Key) : Later T N D F c := (ω, .start (D.read ∘ ω) x K, ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])
theorem down_opening (ω x K) : down (opening T N D F c ω x K) = ∅ := eq_empty_of_forall_notMem fun _ m => nomatch mem_down.1 m
/-- Answers on the path: no bits, no weights, and the tosses τ by the echo. -/
def simple (τ : ℕ → Coins (Base N)) : Fixed N
  | .inl (.inr (.projection _)) => 0 | .inl (.inr (.claims _)) => 0 | .inr z => τ (place z.1)
  | .inl z => (laws Query.law Keygen.Whole.Stream.dist z).support_nonempty.some
theorem simple_mem (τ : ℕ → Coins (Base N)) (z) :
    simple τ z ∈ (laws (laws Query.law Keygen.Whole.Stream.dist) (fun _ => unif (Coins (Base N))) z).support := by
  rcases z with (z | _ | _ | _) | z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Set.Nonempty.some_mem _
theorem may_open {P : Prop → Prop} {k : Crs (Base N) → Unit × Later T N D F c → Code N Prop}
    (hs : s ∈ (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))).support)
    (h : ∀ ω, D.read ∘ ω = (fun _ => still) → May g (k s ((), opening T N D F c ω 0 0)) P) :
    May g (Moulin.Engine.draws Moulin.Engine.crs >>= fun s => later N (host T N (fun _ => True) D F c).init >>= k s) P := by
  obtain ⟨ω, m, e⟩ := (PMF.mem_support_map_iff ..).1 (D.fits ▸ still_mem : still ∈ (D.law.map D.read).support)
  exact (may_draws s hs).next ⟨fun _ => ω, mem_indep fun _ => m, 0, mem_unif _, 0, mem_unif _, h _ (funext fun _ => e)⟩
theorem sure_open {P : Prop → Prop} {k : Crs (Base N) → Unit × Later T N D F c → Code N Prop}
    (h : ∀ s ω x K, Sure g (k s ((), opening T N D F c ω x K)) P) :
    Sure g (Moulin.Engine.draws Moulin.Engine.crs >>= fun s => later N (host T N (fun _ => True) D F c).init >>= k s) P :=
  sure_skip fun s ω _ x _ K _ => h s ω x K

/-- A part of a run that leaves the later game alone. -/
theorem may_then {α β : Type} {p : Player T N D F α} {f : α → Player T N D F β} {w} {u : Later T N D F c} {P : α → World N → Prop} {Q}
    (h : May g (p.serve (served c n s) (w, u)) fun y => y.2.2 = u ∧ P y.1 y.2.1)
    (h' : ∀ a w, P a w → May g ((f a).serve (served c n s) (w, u)) Q) : May g ((p >>= f).serve (served c n s) (w, u)) Q :=
  may_serve (may_mono h fun ⟨a, w, _⟩ q => by obtain rfl : u = _ := q.1.symm; exact h' a w q.2)

/-! ## A store is reached -/
theorem reached_of (closes : Closes) (capped : Capped) : Reached := fun T N D E F c n two room most one S ι msg few le => by
  refine ⟨?_, capped T N D E F S ι msg⟩
  obtain ⟨s, hs, r, τ, a, h, d, hd, bit, small, sum⟩ := course (two.trans room) most
  let g : Fixed N := simple τ
  refine chance_pos _ (simple_mem τ) (may_open hs fun ω quiet => may_bind (may_then (may_starts h one (down_opening ..)) fun z w ready => ?_))
  rw [List.range_eq_range']
  refine may_then (may_rounds h (fun _ _ => rfl) (fun j => by rw [down_opening]; simp) ι 0 z w (by omega) ready) fun z w ready => ?_
  refine may_serve (may_mono (may_falls most few rfl ready) fun ⟨⟨x, z⟩, w', u⟩ ⟨e, f, ready, deals⟩ => ?_)
  obtain rfl : w = w' := e.symm
  dsimp only at f ready deals ⊢
  have fell (j) : Seat.party j ∈ down u ↔ j ∈ S := by rw [f.down, (party_inj most).mem_finset_image]
  refine may_then (may_rounds h (fun _ _ => rfl) fell (21 - ι) ι z w (by omega) (Nat.zero_add ι ▸ ready)) fun z w ready => ?_
  rw [Nat.add_sub_cancel' le] at ready
  refine may_serve ?_
  rw [move, serve_call, pass_eq h fell ready]
  obtain ⟨ω', _, k, _⟩ := u
  obtain ⟨e₁, e₂, e₃, events, short⟩ := f
  dsimp only [opening] at e₁ e₂ e₃ events short
  obtain rfl : ω = ω' := e₁.symm
  subst e₂ e₃
  let C := S.image Seat.party
  let P : Keygen.Whole.Public := ⟨d.coin, g.views (.inl (.expandA ((d.coin 0).bytes 10))), (g.views (.inl (.halvesSk ((d.coin 0).bytes 12))),
    g.views (.inl (.halvesOk ((d.coin 0).bytes 12)))), 0, 0, g.views (.inr (.forms (d.coin 3)))⟩
  have points : (fun i => ∑ j ∈ S with j.val < T, x j i) = fun i => ∑ j ∈ C with j.val < T, (0 : Party → Party → Keygen.Whole.Point) j i :=
    funext fun i => (sum_eq_zero fun j m => congrFun (deals j (mem_filter.1 m).1) i).trans (sum_eq_zero fun _ _ => rfl).symm
  have := closes T N D E F c n s g { w with passed := true } C ω (D.read ∘ ω) 0 0 (w.rows s z.d)
    (fun i => Moulin.Engine.nth (fun j => rows N s j (z.own j)) i) k d P msg two room most (card_image_le.trans_lt few)
    (fun j m => by obtain ⟨i, -, rfl⟩ := mem_image.1 m; rw [party_val most]; exact i.2)
    (fun e => (events e).trans (by simp only [C, mem_image, exists_exists_and_eq_and]))
    (short.trans ((card_le_univ S).trans ((Fintype.card_fin N).trans_le most))) hd bit rfl
    (quiet ▸ Keygen.Whole.Relay.Rates.sizes T N C small ..) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  · rw [← points] at this
    have := may_mono (Sure.may this) fun _ => Sure.may
    exact this
  have good : Keygen.Whole.honest N C = (univ \ S).image Seat.party := by
    ext i
    simp only [Keygen.Whole.Relay.mem_honest, C, mem_image, mem_sdiff, mem_univ, true_and]
    refine ⟨fun q => ?_, ?_⟩
    · have e : Seat.party (⟨i, q.1⟩ : Seat N) = i := Fin.ext (party_val most _)
      exact ⟨_, fun m => q.2 ⟨_, m, e⟩, e⟩
    · rintro ⟨j, q, rfl⟩
      exact ⟨by rw [party_val most]; exact j.2, fun ⟨j', m, e⟩ => q (party_inj most e ▸ m)⟩
  rw [good, sum_image (party_inj most).injOn, sum_image (party_inj most).injOn, ← sum, ← sum_sdiff (subset_univ S)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j m => rows_eq most h ready (mem_sdiff.1 m).2) (sum_congr rfl fun j m => ?_)
  rw [party_val most, Moulin.Engine.nth, dif_pos j.2, ready.own j m, h.last]

/-! ## What a fall shows -/
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Quiet Scene.middle Moulin.Engine.Front.back in
/-- A run begins with a message. -/
theorem first_sends {j y} (h : MoulinUnaided.Engine.Witness.Enter.Hops (code N s j) y) : (said N y).isSome := by
  rw [code, Moulin.Engine.run_lift_bind] at h
  obtain ⟨x, -, h⟩ := MoulinUnaided.Engine.Witness.Enter.Hops.quiet_bind (Quiet.drawn (G := Base N) j) h
  unfold Scene.party Scene.front at h
  simp only [LawfulMonad.bind_assoc] at h
  rw [MoulinUnaided.Engine.Witness.Calm.run_fly] at h
  cases h
  rfl
theorem shows : Shows := fun T N D E F c n two room most one j r x => by
  refine chance_one _ fun g => sure_open fun s ω y K => sure_map.2 ?_
  show Sure g (Prog.serve (served c n s) _ (_, opening T N D F c ω y K)) _
  refine sure_serve_bind.2 ?_
  have good : Seat.party j ∉ down (opening T N D F c ω y K) := by rw [down_opening]; exact notMem_empty _
  have bad : Seat.party j ∈ down (fell (opening T N D F c ω y K) (Seat.party j)) := by rw [down_fell]; exact mem_insert_self ..
  rw [move, serve_call, start_eq good one]
  rintro _ m₀
  obtain ⟨y, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
  refine sure_serve_bind.2 ?_
  rw [move, serve_call, tape_eq, if_neg good]
  refine sure_serve_bind.2 ?_
  rw [move, serve_call, fall_eq most good (by rw [down_opening]; exact two)]
  refine sure_serve_bind.2 ?_
  rw [move, serve_call, tape_eq, if_pos bad]
  refine sure_serve_bind.2 ?_
  rw [serve_call, reply_bad bad]
  refine sure_serve_bind.2 ?_
  erw [serve_call, start_bad bad]
  obtain ⟨l, e, leads⟩ := resume_advance m
  refine ⟨first_sends (hops_of_advance m), rfl, rfl, ?_, rfl, rfl⟩
  have : (stepped (World.fresh ⟨fun _ => [], [], fun _ => [], false⟩ j) j 0 [] y).tape j = l.reverse :=
    (update_self ..).trans (e.trans (List.append_nil _))
  erw [this, List.reverse_reverse, Traced.replay (xs := []) leads]
  rfl

/-! ## A toss waits for the tags -/
section
variable {w : World N} {u : Later T N D F c}
theorem mem_stepped {j i d y t} (m : t ∈ (stepped w j i d y).tags) : t ∈ w.tags ∨ t.1 = j ∧ t.2.2 = d :=
  (List.mem_append.1 m).symm.imp_right fun m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, landed_dg ..⟩
theorem sure_start (k : Seat N) : Sure g (served c n s (.start k) (w, u)) fun y => y.2.2 = u ∧ ∀ t ∈ y.2.1.tags, t ∈ w.tags ∨ t.2.2 = [] := by
  by_cases ok : Seat.party k ∉ down u ∧ (w.runs k).length < n
  · rw [start_eq ok.1 ok.2]
    rintro _ m
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨rfl, fun t m => (mem_stepped m).imp_right And.right⟩
  · exact sure_map.2 (Keygen.Whole.Relay.sure_neg ok ⟨rfl, fun _ => .inl⟩)
theorem sure_reply (k : Seat N) (i r x) :
    Sure g (served c n s (.reply k i r x) (w, u)) fun y => y.2.2 = u ∧ ∀ t ∈ y.2.1.tags, t ∈ w.tags ∨ t.1 = k := by
  refine sure_map.2 ?_
  rw [engine]
  rcases (w.runs k)[i]?.filter _ with _ | a
  · exact ⟨rfl, fun _ => .inl⟩
  rw [Option.elim_some]
  rcases a.wait with _ | y
  · exact ⟨rfl, fun _ => .inl⟩
  rw [Option.elim_some]
  split_ifs
  · refine sure_skip fun x => ?_
    rw [goes, settle_eq]
    rintro _ m
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨rfl, fun t m => (mem_stepped m).imp_right And.left⟩
  · exact ⟨rfl, fun _ => .inl⟩
end
theorem waits : Waits := fun T N D E F c n two room most one j => by
  have good ω y K : Seat.party j ∉ down (opening T N D F c ω y K) := down_opening (c := c) ω y K ▸ notMem_empty _
  constructor
  · refine chance_one _ fun g => sure_open fun s ω y K => sure_map.2 ?_
    show Sure g (Prog.serve (served c n s) _ (_, opening T N D F c ω y K)) _
    refine sure_serve_bind.2 (sure_serve_bind.2 ?_)
    let I (_ : ℕ) (z : World N × Later T N D F c) := z.2 = opening T N D F c ω y K ∧ ∀ t ∈ z.1.tags, t.1 = j → t.2.2 = []
    refine (sure_each (I := I) (P := fun _ _ _ => True) (fun k z q => ?_) ⟨rfl, fun _ m => absurd m List.not_mem_nil⟩).mono fun z q => ?_
    · rw [move, serve_call]
      exact (sure_start k).mono fun _ b => ⟨⟨b.1.trans q.1, fun t m e => (b.2 t m).elim (q.2 t · e) id⟩, trivial, fun _ _ _ => id⟩
    refine sure_serve_bind.2 (sure_serve_bind.2 (sure_serve_bind.2
      ((sure_each (I := I) (P := fun _ _ _ => True) (fun k z q => ?_) q.1).mono ?_)))
    · rw [if_neg (notMem_empty k)]
      split_ifs with m
      · rw [serve_map, move, serve_call]
        exact sure_map.2 ((sure_reply ..).mono fun _ b => ⟨⟨b.1.trans q.1, fun t m' e => (b.2 t m').elim (q.2 t · e)
          fun e' => absurd (e'.symm.trans e) (ne_of_mem_erase m)⟩, trivial, fun _ _ _ => id⟩)
      · exact ⟨q, trivial, fun _ _ _ => id⟩
    rintro ⟨m, w, u⟩ ⟨⟨e, tags⟩, -⟩
    obtain rfl : opening T N D F c ω y K = u := e.symm
    refine sure_serve_bind.2 ?_
    dsimp only at tags ⊢
    rw [move, serve_call, coin_shut fun t => by
      obtain ⟨d, tag, r, last, -⟩ := t j (good ω y K) _ rfl 0 rfl
      rw [show d = [] from tags _ tag rfl] at last; cases last]
    exact sure_serve_bind.2 (sure_all _ fun _ => sure_serve_bind.2 (sure_all _ fun _ => rfl))
  · obtain ⟨s, hs, r, τ, a, h, -⟩ := course (two.trans room) most
    refine chance_pos _ (simple_mem τ) (may_open hs fun ω _ => may_bind (may_then (may_starts h one (down_opening ..)) fun z w ready => ?_))
    refine may_then (P := fun z w' => _ ∧ w.tags ⊆ w'.tags)
      (may_round h (by omega) (fun _ _ => rfl) (fun j => by rw [down_opening]; simp) ready) fun z w ⟨ready, _⟩ => ?_
    have go : May (simple τ) ((move T N D F (.base (.fall (Seat.party j))) >>= fun _ => move T N D F (.coin .one z.d) >>=
        fun b => pure (b.isSome = true)).serve (served c n s) (w, opening T N D F c ω 0 0)) fun y => y.1 := by
      refine may_serve ?_
      rw [move, serve_call, fall_eq most (good ω 0 0) (by rw [down_opening]; exact two)]
      refine may_serve ?_
      rw [move, serve_call, coin_open (.inl rfl) (opened_of fun k b => ?_)]
      · rfl
      obtain ⟨m, q, e1, e2, -⟩ := h.next 1 (by omega) k
      refine (ready.sits k (mem_erase.2 ⟨?_, mem_univ k⟩) (notMem_empty k)).tag _ (by rw [e1]; exact e2)
      rintro rfl
      exact b (by rw [down_fell]; exact mem_insert_self ..)
    refine may_serve ?_
    rw [move, serve_call]
    by_cases t : w.Opened (down (opening T N D F c ω 0 0)) .one z.d
    · rw [coin_open (.inl rfl) t]; exact go
    · rw [coin_shut t]; exact go
theorem apart_holds : Apart := fun T N D E F c n two room most one => by
  obtain ⟨s, hs, r, τ, a, h, -⟩ := course (two.trans room) most
  refine chance_pos _ (simple_mem τ) (may_open hs fun ω _ => may_bind (may_then (may_starts h one (down_opening ..)) fun z w ready => ?_))
  have good (j : Seat N) : Seat.party j ∉ down (opening T N D F c ω 0 0) := down_opening (c := c) ω 0 0 ▸ notMem_empty _
  have all : z.m = bodies (r 0) := funext fun j => ready.m j (.inl (mem_univ j))
  have nil : z.d = [] := List.length_eq_zero_iff.1 ready.len
  refine may_serve (may_mono (may_each (I := fun k y => y.2 = opening T N D F c ω 0 0 ∧ (∀ j, (y.1.runs j).length = 1) ∧
      ∀ j : Seat N, k ≤ j.val → y.1.runs j = w.runs j) (P := fun j _ y => y.1.Sent j .one 0) ?_ ⟨rfl, ready.one, fun _ _ => rfl⟩) ?_)
  · rintro j ⟨w', _⟩ ⟨rfl, len, rest⟩
    dsimp only at len rest
    obtain ⟨m, k, e1, e2, go⟩ := h.next 0 (by omega) j
    obtain ⟨m', k', e3, e4, -⟩ := h.next 1 (by omega) j
    rw [← all] at go
    obtain ⟨l, q⟩ := advance_of_hops go (w'.tape j)
    rw [move, serve_call]
    refine may_reply (d := []) (e := m.echo) (k := k) (y := (r 1 j, l)) (good j) ?_ ⟨fun _ => ⟨rfl, fun b v e => ?_⟩, ?_⟩ ?_
      ⟨⟨rfl, fun b => ?_, fun b lt => ?_⟩, ⟨_, tag_stepped _ _ _ (_, l) _ (by rw [e3]; exact e4), _, rfl, rfl⟩,
        fun b _ _ ⟨d, tag, rest⟩ => ⟨d, tags_grow _ _ _ _ tag, rest⟩⟩
    · rw [rest j le_rfl, (ready.sits j (mem_univ j) (notMem_empty j)).run, e1, nil]; rfl
    · cases e; rw [len]; exact Nat.one_pos
    · rw [e2]; nofun
    · rw [e2]; exact q
    · by_cases e : b = j
      · subst e; simp [stepped, World.put, len]
      · exact (congrArg List.length (update_of_ne e ..)).trans (len b)
    · have ne : b ≠ j := fun e => by subst e; omega
      exact (update_of_ne ne ..).trans (rest b (by omega))
  rintro ⟨_, w', _⟩ ⟨⟨rfl, -⟩, sent⟩
  refine may_serve (may_mono (may_each (I := fun _ y => y = (w', opening T N D F c ω 0 0)) (P := fun _ x _ => x.isSome) ?_ rfl) ?_)
  · rintro j _ rfl
    rw [move, serve_call, coin_open (.inl rfl) fun b _ r last i e => by cases last; cases e; exact sent b]
    exact ⟨rfl, rfl, fun _ _ _ => id⟩
  · exact fun y q => ⟨fun i j e => Fin.ext (List.singleton_injective (congrFun (congrArg (·.aux) e) i)), q.2⟩
end Graupel.Adaptive.Keygen.Net.Control
