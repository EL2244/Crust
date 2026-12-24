import Graupel.Adaptive.Keygen.Proof.Many.Joined
/-! # Many key generations: each move keeps the relation until h falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Whole.Mirror (with_left map_same)
open Net (Seat Base World Far Tosses Tables Opens Stat far state tables later string law_later static)
open Plays (Real Lone Tied)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}
section
variable (s : Crs (Base N)) (w : World N) (L : List Party) (S : List (Net.Digest N × Option (Real T N D F))) (k : Desk D) (l : List (Shown D (E := E)))
theorem served_fall (i) : served (h := h) loads c n m s (.fall i) ((w, L, S), k, l) = if Falls T N L i then
    (fun z => (some (S.map fun u => u.2.elim z.1 fun a => (fell i a).1), (w, L ++ [i], S.map fun u => (u.1, u.2.map fun a => (fell i a).2)),
      z.2, l ++ [z.1])) <$> solo' T N F c h (playing T N h.party F loads D (.fall i) k) else pure (none, (w, L, S), k, l) := by
  have e : served (h := h) loads c n m s (.fall i) ((w, L, S), k, l) = if Falls T N L i then
      solo' T N F c h (playing T N h.party F loads D (.fall i) k) >>= fun z =>
      (fun y => (some (y.map (·.1)), (w, L ++ [i], y.map (·.2)), z.2, l ++ [z.1])) <$> S.mapM fun u => u.2.elim (pure (z.1, u)) fun a =>
        (fun r => (r.1, u.1, some r.2)) <$> down T N F c h (Plays.real loads c (.fall i) a) else pure (none, (w, L, S), k, l) := rfl
  have f (z : Shown D (E := E)) (u : Net.Digest N × Option (Real T N D F)) : (u.2.elim (pure (z, u)) fun a =>
      (fun r => (r.1, u.1, some r.2)) <$> down T N F c h (Plays.real loads c (.fall i) a)) =
      pure (u.2.elim z fun a => (fell i a).1, u.1, u.2.map fun a => (fell i a).2) := by
    obtain ⟨d, _ | a⟩ := u
    · rfl
    · rw [Option.elim_some, real_fall]; rfl
  rw [e]
  refine ite_congr rfl (fun _ => congrArg (_ >>= ·) (funext fun z => ?_)) fun _ => rfl
  rw [funext (f z.1), map_pure', map_pure, List.map_map, List.map_map]; rfl
theorem served_within (j x) : served (h := h) loads c n m s (.within j x) ((w, L, S), k, l) =
    (S[j]?.filter fun _ => ∀ i, x ≠ .fall i).elim (pure (none, (w, L, S), k, l)) fun u =>
      u.2.elim ((fun r => (some r.1, (w, L, S), r.2, l)) <$> solo' T N F c h (playing T N h.party F loads D x k)) fun a =>
        (fun r => (some r.1, (w, L, S.set j (u.1, some r.2)), k, l)) <$> down T N F c h (Plays.real loads c x a) := rfl
theorem served_coin (e d) : served (h := h) loads c n m s (.coin e d) ((w, L, S), k, l) = if Opens e ∧ w.Opened L.toFinset e d then
    (fun x => (some x, (w, L, S), k, l)) <$> look T N F c h m w e d else pure (none, (w, L, S), k, l) := rfl
theorem served_pass (d) : served (h := h) loads c n m s (.pass d) ((w, L, S), k, l) = if d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d then
    if Target N h m d then (fun _ => (some l, (w, L, S ++ [(d, none)]),
      { k with run := { k.run with held := w.rows s d, round := fun _ => 22 } }, l)) <$> up T N F c h (static T N F c h (.pass 0 ()))
    else (fun r : _ × Real T N D F => (some r.1, (w, L, S ++ [(d, some r.2)]), k, l)) <$> down T N F c h (opening T N loads D F c L (w.rows s d))
    else pure (none, (w, L, S), k, l) := rfl
end
theorem find_off {α : Type} {p : α → Bool} : ∀ {l l' : List α}, l'.length = l.length →
    (∀ (i : ℕ) a a', l[i]? = some a → l'[i]? = some a' → a' = a ∨ p a = false ∧ p a' = false) → l'.find? p = l.find? p
  | [], [], _, _ => rfl
  | a :: l, a' :: l', len, e => by
    have rest := find_off (p := p) (Nat.succ.inj len) fun i => e (i + 1)
    rcases e 0 a a' rfl rfl with rfl | ⟨u, u'⟩
    · simp only [List.find?_cons, rest]
    · simp only [List.find?_cons, rest, u, u']
theorem joined_step (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) (a₀ : Real T N D F) (x : Move T N F) (u v) (e : Joined n m s a₀ u v) :
    Coupled (fun r r' => h.party ∈ r.2.1.2.1 ∨ r.1 = r'.1 ∧ Joined n m s a₀ r.2 r'.2) 1 0
      (under (ro (tables N)) (eager loads c n h m (string s) a₀) x u) (under (farther T N F c h) (served loads c n m (string s)) x v) := by
  obtain ⟨⟨w, L, S⟩, _⟩ := u
  obtain ⟨⟨⟨w', _, _⟩, k, l⟩, _⟩ := v
  obtain ⟨t, τ, τ', W, z, a, b, rfl, rfl, near, sound, ⟨⟩, tied, held⟩ := e
  dsimp only at near sound tied held
  have hN := fit.2.1
  have safe : h.party ∉ L.toFinset := held.fallen ▸ tied.safe
  have keys : (S.map (masked h m)).map (·.1) = S.map (·.1) := List.map_map ..
  have still {α : Type} (y : α) {t τ τ' w₂ w₂' W₂ b₂ u} (near : Beside h m w₂ τ w₂' τ' W₂ b₂) :
      lawWith (ro (tables N)) (touch h m w₂ >>= fun _ => pure (y, w₂, (u : List Party × List (Net.Digest N × Real T N D F)))) (merge t τ) =
        .pure ((y, w₂, u), merge t τ) := by rw [lawWith_seq, touch_old hN near, PMF.pure_bind]; rfl
  have left {α β : Type} (p : Keygen.Code α) (f : α → β) (g : α → List Party × List (Net.Digest N × Real T N D F)) :
      lawWith (ro (tables N)) (((fun r => (f r, w, g r)) <$> later N p) >>= fun r => touch h m r.2.1 >>= fun _ => pure r) (merge t τ) =
        (lawWith (ro dist) p t).map fun r => ((f r.1, w, g r.1), merge r.2 τ) := by
    rw [bind_map_left, lawWith_seq, law_later, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => still _ near)
  have go (y) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Joined n m s a₀ (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (tables N)) (((fun r => (r.1, r.2, L, S)) <$> Net.leftward n s L.toFinset y w) >>= fun r =>
        touch h m r.2.1 >>= fun _ => pure r) (merge t τ))
      (lawWith (farther T N F c h) ((fun r => (r.1, (r.2, L, S.map (masked h m)), k, l)) <$> rightward T F c n m s L.toFinset y w')
        (τ', state 1 s W b z t)) := by
    have : (((fun r => (r.1, r.2, L, S)) <$> Net.leftward n s L.toFinset y w) >>= fun r => touch h m r.2.1 >>= fun _ => pure r) =
        (fun r => (r.1, r.2, L, S)) <$> touched h m (Net.leftward n s L.toFinset y w) := by
      simp only [touched, bind_map_left, _root_.map_bind, map_pure]
    rw [this, lawWith_map, lawWith_map]
    refine Coupled.map ((with_left (I := fun r => w.tags ⊆ r.1.2.tags ∧ Sound n r.1.2) (engine_went hN near Net.transports safe y)
      fun r hr => ?_).mono ?_ le_rfl le_rfl)
    · obtain ⟨y, hy, rest⟩ := mem_lawWith_seq.1 hr
      obtain ⟨_, -, rest⟩ := mem_lawWith_seq.1 rest
      rw [mem_lawWith_pure.1 rest]
      exact engine_sound Net.transports sound _ _ _ _ y hy
    rintro r r' ⟨⟨sub, sound⟩, e, τ, τ', W, e₁, e₂, near⟩
    exact ⟨e, t, τ, τ', W, z, a, b, e₁, e₂, near, sound, rfl, tied, held.world sub⟩
  have idle {α : Type} (y : α) : Coupled (fun r r' => h.party ∈ r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Joined n m s a₀ (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (tables N)) (pure (y, w, L, S) >>= fun r => touch h m r.2.1 >>= fun _ => pure r) (merge t τ))
      (lawWith (farther T N F c h) (pure (y, (w', L, S.map (masked h m)), k, l)) (τ', state 1 s W b z t)) := by
    rw [pure_bind, still _ near]
    exact Coupled.pure (.inr ⟨rfl, t, τ, τ', W, z, a, b, rfl, rfl, near, sound, rfl, tied, held⟩)
  refine Coupled.map ?_
  dsimp only
  rcases x with y | i | ⟨j, x⟩ | j | ⟨j, i, r, cells⟩ | ⟨e, d⟩ | d | j
  · refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((congrArg (fun p => lawWith _ (p >>= _) _) (plainly_ask ..)).trans
      (left (call y) id fun _ => (L, S))) ((lawWith_map ..).trans ((congrArg (PMF.map _) (law_down ..)).trans (PMF.map_comp ..)))) ?_
    exact map_same _ fun r _ => .inr ⟨rfl, r.2, τ, τ', W, z, a, b, rfl, rfl, near, sound, rfl, tied, held⟩
  · simp only [eager, planted, plainly_fall, served_fall]
    split_ifs with q
    swap
    · exact idle none
    have step := Plays.keeps_all (loads := loads) (c := c) fit (.fall i) a k z t tied
    rw [show (host T N loads D F c).answer (.fall i) a = _ from real_fall i a] at step
    rw [pure_bind, still _ near, lawWith_map, law_solo, PMF.map_comp, ← PMF.pure_map (fun r : (Shown D × Real T N D F) × Answers =>
      ((some (S.map fun u => (fell i u.2).1), w, L ++ [i], S.map fun u => (u.1, (fell i u.2).2)), merge t τ)) (fell i a, t)]
    refine Coupled.map ((with_left step fun r hr => mem_lawWith_pure.1 hr).mono ?_ le_rfl le_rfl)
    rintro _ r' ⟨rfl, lost | ⟨e₁, e₂, tied⟩⟩
    · exact .inl (List.mem_toFinset.1 (fell_fallen held.fallen q ▸ lost))
    dsimp only at e₁ e₂ tied
    refine .inr ⟨congrArg some ?_, t, τ, τ', W, r'.1.2, (fell i a).2, b, rfl, e₂ ▸ rfl, near, sound, congrArg (_, ·) ?_, tied,
      (congrArg (fun y : Shown D (E := E) => Held h m a₀ _ b _ (l ++ [y])) e₁).mp (held.fall q)⟩ <;> rw [List.map_map]
    · refine List.map_congr_left fun u p => ?_
      simp only [comp_apply, masked]
      split_ifs with g
      exacts [by rw [(held.state u p g).1]; exact e₁, rfl]
    · rw [List.map_map]
      refine List.map_congr_left fun u _ => ?_
      simp only [comp_apply, masked]
      split_ifs <;> rfl
  · simp only [eager, planted, plainly_within, served_within, List.getElem?_map]
    rcases run : S[j]? with _ | u
    · exact idle none
    rw [Option.map_some, Option.filter_some, Option.filter_some]
    split_ifs with q
    swap
    · exact idle none
    have q := of_decide_eq_true q
    have mem := List.mem_of_getElem? run
    obtain ⟨lt, nth⟩ := List.getElem?_eq_some_iff.1 run
    simp only [Option.elim_some, masked]
    rw [left (Plays.real loads c x u.2) (fun r => some r.1) fun r => (L, S.set j (u.1, r.2))]
    split_ifs with g
    · rw [Option.elim_none, lawWith_map, law_solo, PMF.map_comp, (held.state u mem g).1]
      refine Coupled.map ((with_left (Plays.keeps_all fit x a k z t tied) fun r hr => real_still q hr).mono ?_ le_rfl le_rfl)
      rintro r r' ⟨same, lost | ⟨e₁, e₂, tied⟩⟩
      · exact absurd (same ▸ lost) tied.safe
      refine .inr ⟨congrArg some e₁, r.2, τ, τ', W, r'.1.2, r.1.2, b, rfl, e₂ ▸ rfl, near, sound, congrArg (_, ·) ?_, tied,
        held.set run (fun _ => rfl) (fun n => absurd g n) (same.trans held.fallen)⟩
      rw [List.map_set, show masked h m (u.1, r.1.2) = (S.map (masked h m))[j]'(by simpa) by simp only [List.getElem_map, nth, masked, g, if_true],
        List.set_getElem_self]
    · rw [Option.elim_some, lawWith_map, law_down, PMF.map_comp]
      refine map_same _ fun r _ => .inr ⟨rfl, r.2, τ, τ', W, z, a, b, rfl, rfl, near, sound, congrArg (_, ·) ?_, tied,
        held.set run (fun n => absurd n g) (fun _ => rfl) held.fallen⟩
      simp only [List.map_set, masked, g, if_false]
  · exact (go (.inl j)).mono (fun _ _ => .inr) le_rfl le_rfl
  · exact (go (.inr (j, i, r, cells))).mono (fun _ _ => .inr) le_rfl le_rfl
  · simp only [eager, planted, plainly_coin, served_coin, near.opened_iff]
    split_ifs with q
    swap
    · exact idle none
    rw [bind_map_left, lawWith_seq, lawWith_map]
    have := (look_both (c := c) (t := t) (s := s) (z := z) hN near q.1 (q.2 h safe)).bind (k₂ := 1) (ε₂ := 0)
      (Rel₂ := fun r r' => h.party ∈ r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Joined n m s a₀ (r.1.2, r.2) (r'.1.2, r'.2))
      (f := fun r => lawWith (ro (tables N)) (touch h m w >>= fun _ => pure (some r.1, w, L, S)) r.2)
      (f' := fun r => .pure ((some r.1, (w', L, S.map (masked h m)), k, l), r.2)) ?_
    · rw [one_mul, add_zero] at this; exact this
    rintro ⟨x, _⟩ ⟨_, _⟩ ⟨⟨⟩, τ, τ', e₁, e₂, near⟩
    dsimp only at e₁ e₂ ⊢
    rw [e₁, e₂, still _ near]
    exact Coupled.pure (.inr ⟨rfl, t, τ, τ', W, z, a, b, rfl, rfl, near, sound, rfl, tied, held⟩)
  · simp only [eager, planted, plainly_pass, served_pass, near.tagged_iff, keys]
    by_cases q : d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d
    swap
    · rw [if_neg fun u => q u.1, if_neg q, if_neg q]; exact idle none
    rw [if_pos q, if_pos q]
    by_cases g : Target N h m d
    · have tag := q.2 h safe
      have unused : ¬ Used h m S := fun ⟨u, p, g'⟩ => q.1 (List.mem_map.2 ⟨u, p, by
        obtain ⟨x, run, e⟩ := near.ended g tag
        obtain ⟨x', run', e'⟩ := near.ended g' (held.state u p g').2
        cases run.symm.trans run'
        exact e'.symm.trans e⟩)
      obtain rfl : b = false := Bool.eq_false_iff.2 fun f => unused (held.used.1 f)
      obtain ⟨rfl, rfl, waits⟩ := held.before rfl
      have next : Beside h m w τ w' τ' { W with passed := [0] } true := { near with link := near.link.pass 0 }
      rw [if_pos ⟨q, g, unused⟩, if_pos g, pure_bind, still _ near, lawWith_map, law_up, static, lawWith_call, near.passes hN g tag,
        PMF.pure_map, PMF.pure_map]
      refine Coupled.pure (.inr ⟨rfl, t, τ, τ', _, _, entered (w.rows (string s) d) (replay L a₀).2, true, rfl, rfl, next, sound,
        congrArg (_, ·) (by simp only [List.map_append, List.map_cons, List.map_nil, masked, g, if_true]), ?_,
        held.append (fun _ => ⟨rfl, rfl, rfl, tag⟩) (fun n => absurd g n) held.fallen⟩)
      rw [near.rows hN g]
      exact Plays.tied_enter fit tied waits _
    · rw [if_neg fun u => g u.2.1, if_neg g]
      have rows : w'.rows (string s) d = w.rows (string s) d := by
        have tag := q.2 h safe
        funext i
        unfold World.rows Moulin.Engine.nth
        refine dite_congr rfl (fun lt => ?_) fun _ => rfl
        by_cases p : (⟨i, lt⟩ : Seat N) = h
        swap
        · simp only [near.others p]
        obtain ⟨_, -, g'⟩ := sound.tags h _ d tag
        simp only [p]
        rw [find_off (near.len h) fun j x x' run run' => ?_]
        by_cases f : j = m
        · subst f
          obtain ⟨_, _, same, dg, -⟩ := near.own run
          cases run'.symm.trans same
          have ne : x.dg ≠ d := fun e => g (e ▸ target_of (e ▸ g'.ne) (near.nonce j x run))
          exact .inr ⟨decide_eq_false ne, decide_eq_false (dg ▸ ne)⟩
        · exact .inl (Option.some.inj (run'.symm.trans ((near.runs h j fun u => f u.2).trans run)))
      rw [rows]
      refine Eq.mpr (congrArg₂ (Coupled _ 1 0) (left (α := _ × Real T N D F) (opening T N loads D F c L (w.rows (string s) d))
        (fun r => some r.1) fun r => (L, S ++ [(d, r.2)]))
        ((lawWith_map ..).trans ((congrArg (PMF.map _) (law_down ..)).trans (PMF.map_comp ..)))) ?_
      exact map_same _ fun r _ => .inr ⟨rfl, r.2, τ, τ', W, z, a, b, rfl, rfl, near, sound,
        congrArg (_, ·) (by simp only [List.map_append, List.map_cons, List.map_nil, masked, g, if_false]), tied,
        held.append (fun n => absurd n g) (fun _ => ⟨rfl, rfl⟩) held.fallen⟩
  · have : (if j.party ∈ L.toFinset then w'.tape j else []) = if j.party ∈ L.toFinset then w.tape j else [] :=
      ite_congr rfl (fun p => near.tape fun q => safe (q ▸ p)) fun _ => rfl
    refine Eq.mpr (congrArg (fun y => Coupled _ 1 0 _ (lawWith _ (pure (y, (w', L, S.map (masked h m)), k, l)) _)) this) (idle _)
end Graupel.Adaptive.Keygen.Many
