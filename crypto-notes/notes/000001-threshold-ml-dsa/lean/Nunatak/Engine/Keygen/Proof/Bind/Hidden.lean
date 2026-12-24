import Nunatak.Engine.Keygen.Proof.Bind.Top
import Nunatak.Engine.Keygen.Statement.Order
/-! # A fresh string that has not been shown

While an instance is silent, no answer of the honest parties reads its fresh string. So the string may be drawn again up to the
ask that shows it. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open scoped ENNReal

/-- A value of the state that each answer either leaves unread, or shows at a moment that fixes a rare set of bad values. -/
theorem hidden_value {Q σ V α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fill : V → σ → σ} {ν : PMF V}
    {W : ℕ → σ → Prop} {E : σ → Prop} {ε : ℝ≥0∞} {o : Q → Bool} (stop : ∀ m s v, W m s → ¬ E (fill v s))
    (step : ∀ x s m, (o x).toNat ≤ m → W m s →
      ((∀ φ : R x × σ → ℝ≥0∞, mean ν (fun v => mean (h x (fill v s)) φ) =
          mean (h x s) fun y => mean ν fun v => φ (y.1, fill v y.2)) ∧ ∀ y ∈ (h x s).support, W (m - (o x).toNat) y.2) ∨
        ∃ (bad : V → Prop) (J : V → σ → Prop), mean ν (fun v => ind (bad v)) ≤ ε ∧
          (∀ v, ∀ y ∈ (h x (fill v s)).support, J v y.2) ∧ (∀ v x t, J v t → ∀ y ∈ (h x t).support, J v y.2) ∧
          ∀ v t, J v t → E t → bad v)
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) {s : σ} (hs : W m s) :
    mean ν (fun v => mean (lawWith h p (fill v s)) fun r => ind (E r.2)) ≤ ε := by
  induction p generalizing s m with
  | ret a => exact mean_le _ fun v _ => (mean_pure _ _).le.trans ((ind_neg (stop m s v hs)).le.trans zero_le)
  | draw l k ih =>
    have e (v : V) : (mean (lawWith h (.draw l k) (fill v s)) fun r => ind (E r.2)) =
        mean l fun b => mean (lawWith h (k b) (fill v s)) fun r => ind (E r.2) := mean_bind _ _ _
    simp only [e]
    rw [mean_comm]
    exact mean_le _ fun b _ => ih b (hp b) hs
  | ask x k ih =>
    have e (v : V) : (mean (lawWith h (.ask x k) (fill v s)) fun r => ind (E r.2)) =
        mean (h x (fill v s)) fun y => mean (lawWith h (k y.1) y.2) fun r => ind (E r.2) := mean_bind _ _ _
    simp only [e]
    rcases step x s m hp.1 hs with ⟨c, w⟩ | ⟨bad, J, b, j₀, j₁, j₂⟩
    · rw [c]
      exact mean_le _ fun y hy => ih y.1 (hp.2 _) (w y hy)
    · refine (mean_mono _ fun v _ => mean_le _ fun y hy => mean_le _ fun z hz => ind_mono fun ez => ?_).trans b
      exact j₂ v _ (lawWith_inv (Inv := J v) (j₁ v) _ (j₀ v y hy) z hz) ez

variable {G : FieldQ} {κ : Kem} {Yb Y α β : Type} {L : ℕ} {c : Party} (k : ℕ) (i : Party) (f : Str32)

/-! ## Another fresh string -/

/-- The run at place `m`, with the fresh string `f` for party `i` if the place is `k`. -/
def tweak (m : ℕ) (r : Run G κ Y) : Run G κ Y :=
  if m = k then { r with run := { r.run with party := update r.run.party i { r.run.party i with fresh := f } } } else r
/-- The runs with the fresh string `f` for party `i` of run `k`. -/
def fill (s : List (Run G κ Y)) : List (Run G κ Y) := s.mapIdx (tweak k i f)
theorem tweak_note (m : ℕ) (r : Run G κ Y) : (tweak k i f m r).note = r.note := by unfold tweak; split <;> rfl
theorem tweak_sent (m : ℕ) (r : Run G κ Y) : (tweak k i f m r).run.sent = r.run.sent := by unfold tweak; split <;> rfl
theorem tweak_coins (m : ℕ) (r : Run G κ Y) : (tweak k i f m r).run.coins = r.run.coins := by unfold tweak; split <;> rfl
theorem tweak_party (m : ℕ) (r : Run G κ Y) (j : Party) :
    ∃ f', (tweak k i f m r).run.party j = { r.run.party j with fresh := f' } := by
  unfold tweak
  split
  · by_cases e : j = i
    · subst e; exact ⟨f, update_self ..⟩
    · exact ⟨_, update_of_ne e _ _⟩
  · exact ⟨_, rfl⟩
theorem tweak_other {m : ℕ} {j : Party} (h : ¬ (m = k ∧ j = i)) (r : Run G κ Y) : (tweak k i f m r).run.party j = r.run.party j := by
  unfold tweak
  split
  next e => exact update_of_ne (fun x => h ⟨e, x⟩) _ _
  · rfl
theorem tweak_fresh (r : Run G κ Y) : ((tweak k i f k r).run.party i).fresh = f := by simp [tweak]
theorem tweak_after {m : ℕ} {j : Party} (h : ¬ (m = k ∧ j = i)) (r : Run G κ Y) (t : ℕ) (o) (n : Note κ) :
    tweak k i f m ⟨r.run.after j t o, n⟩ = ⟨(tweak k i f m r).run.after j t o, n⟩ := by
  unfold tweak
  split
  next e =>
    have x : j ≠ i := fun x => h ⟨e, x⟩
    rcases o with _ | ⟨out, st⟩ <;> simp only [Run.after, update_of_ne x, update_of_ne x.symm, update_comm x]
  · rfl
theorem fill_get (s : List (Run G κ Y)) (m : ℕ) : (fill k i f s)[m]? = (s[m]?).map (tweak k i f m) := List.getElem?_mapIdx
theorem fill_length (s : List (Run G κ Y)) : (fill k i f s).length = s.length := List.length_mapIdx
theorem fill_notes (s : List (Run G κ Y)) : (fill k i f s).map Run.note = s.map Run.note :=
  List.ext_getElem? fun m => by
    rw [List.getElem?_map, List.getElem?_map, fill_get, Option.map_map]
    exact congrArg (Option.map · _) (funext (tweak_note k i f m))
theorem fill_set (s : List (Run G κ Y)) (m : ℕ) (r : Run G κ Y) :
    fill k i f (s.set m r) = (fill k i f s).set m (tweak k i f m r) := List.ext_getElem? fun a => by
  rw [fill_get, List.getElem?_set, List.getElem?_set, fill_get, fill_length]
  split_ifs with x y
  exacts [x ▸ rfl, rfl, rfl]
theorem fill_concat (s : List (Run G κ Y)) (r : Run G κ Y) :
    fill k i f (s ++ [r]) = fill k i f s ++ [tweak k i f s.length r] := List.mapIdx_concat
theorem fill_out {s : List (Run G κ Y)} (h : s.length ≤ k) : fill k i f s = s := List.ext_getElem? fun m => by
  rw [fill_get]
  rcases e : s[m]? with _ | r
  · rfl
  have := (List.getElem?_eq_some_iff.1 e).1
  rw [Option.map_some, tweak, if_neg (by omega)]
theorem named_fill (s : List (Run G κ Y)) (src : Option ℕ) {g : Run G κ Y → Option β} (h : ∀ m r, g (tweak k i f m r) = g r) :
    (named (fill k i f s) src).bind g = (named s src).bind g := by
  rcases src with _ | a
  · rfl
  simp only [named, Option.bind_some, fill_get]
  rcases s[a]? with _ | r
  exacts [rfl, h a r]
theorem checks_fill (s : List (Run G κ Y)) (m : ℕ) (r : Run G κ Y) (j : Party) (d src) :
    Checks c (fill k i f s) (tweak k i f m r) j d src = Checks c s r j d src := by
  unfold Checks
  rw [tweak_note, named_fill k i f s src fun m r => by rw [tweak_note]]
theorem mem_fill {s : List (Run G κ Y)} {u : Run G κ Y} (h : u ∈ fill k i f s) : ∃ m r, s[m]? = some r ∧ u = tweak k i f m r := by
  obtain ⟨m, e⟩ := List.getElem?_of_mem h
  rw [fill_get] at e
  obtain ⟨r, e', x⟩ := Option.map_eq_some_iff.1 e
  exact ⟨m, r, e', x.symm⟩
theorem more_fill (s : List (Run G κ Y)) : More s (fill k i f s) := fun m r e =>
  ⟨_, by rw [fill_get, e]; rfl, by rw [tweak_note]; exact .refl _⟩
theorem inv_fill {s : List (Run G κ Y)} (t : Inv c s) (q : Silent (s.map Run.note) k i) : Inv c (fill k i f s) := by
  intro u hu
  obtain ⟨m, r, e, rfl⟩ := mem_fill k i f hu
  obtain ⟨ti, a⟩ := t r (List.mem_of_getElem? e)
  refine ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨f', p⟩ := tweak_party k i f m r j
    rw [p, tweak_note]
    exact ti j
  · obtain ⟨f', p⟩ := tweak_party k i f m r j
    have g := (a j).1
    refine ⟨?_, ?_, fun h hh => ?_, ?_, ?_, ?_⟩
    any_goals rw [tweak_note]
    any_goals rw [p]
    exacts [g.me, g.gate, by
      rw [tweak_note] at hh
      by_cases x : m = k ∧ j = i
      · obtain ⟨rfl, rfl⟩ := x
        rw [(q _ (at_note e)).1] at hh
        cases hh
      · rw [← p, tweak_other k i f x]
        exact g.fresh h hh, g.sent, g.mine, g.peer]
  · have := (a j).2.more (more_fill k i f s)
    unfold Met at this ⊢
    rwa [tweak_note]

variable (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) [Fintype Yb] [Nonempty Yb]
theorem moves_fill {m : ℕ} {j : Party} (h : ¬ (m = k ∧ j = i)) (s : Runs G κ Yb L) (r bad peer d src xs) :
    moves c C nm Mac F expandA (fill k i f s) (tweak k i f m r) j bad peer d src xs =
      moves c C nm Mac F expandA s r j bad peer d src xs := by
  unfold moves given inboxOf
  rw [tweak_other k i f h, tweak_coins, checks_fill, named_fill k i f s src fun m r => by rw [tweak_sent]]
  simp only [Bool.false_eq_true, false_and, if_false]
/-- The ask shows the fresh string of party `i` in run `k`. -/
def Shows (s : List (Run G κ Y)) : Call G κ ⊕ Ask G κ Yb → Prop
  | .inr (.deliver m j ..) => m = k ∧ j = i ∧ ∃ r, s[k]? = some r ∧ ¬ (r.run.party i).done
  | .inr (.opens m j) => m = k ∧ j = i ∧ k < s.length
  | _ => False
theorem host_fill (s : Runs G κ Yb L) (x) (h : ¬ Shows k i s x) (n : ¬ (isStart x ∧ s.length = k)) :
    hostOn c C nm Mac F expandA dg (fun _ => draws) x (fill k i f s) =
      (fun y => (y.1, fill k i f y.2)) <$> hostOn c C nm Mac F expandA dg (fun _ => draws) x s := by
  have run (m : ℕ) : ((fill k i f s).map Run.run)[m]? = (s[m]?).map fun r => (tweak k i f m r).run := by
    rw [List.getElem?_map, fill_get, Option.map_map]; rfl
  rcases x with x | ρ | ⟨m, j, bad, peer, d, src, xs⟩ | ⟨m, j⟩ | ⟨m, j, p, x⟩ | ⟨m, j⟩ | ⟨m, j⟩
  · simp only [hostOn, Functor.map_map]
  · simp only [hostOn, Functor.map_map, fill_concat, tweak, if_neg fun e => n ⟨rfl, e⟩]
  · simp only [hostOn, fill_get]
    rcases e : s[m]? with _ | r
    · rfl
    obtain ⟨f', p⟩ := tweak_party k i f m r j
    have dn : ((tweak k i f m r).run.party j).done = (r.run.party j).done := by rw [p]; rfl
    simp only [Option.map_some, dn]
    split
    · rfl
    next l =>
    have x : ¬ (m = k ∧ j = i) := fun x => h ⟨x.1, x.2, r, x.1 ▸ e, x.2 ▸ fun a => l (.inr a)⟩
    simp only [moves_fill k i f C nm Mac F expandA x, mark_eq, tweak_other k i f x, checks_fill, tweak_note, map_bind,
      Functor.map_map, fill_set, tweak_after k i f x]
  · simp only [hostOn, shareOf, run, map_pure, List.getElem?_map]
    rcases s[m]? with _ | r
    · rfl
    obtain ⟨f', p⟩ := tweak_party k i f m r j
    simp only [Option.map_some, Option.bind_some, p]
  · simp only [hostOn, batchOf, run, map_pure, List.getElem?_map]
    rcases s[m]? with _ | r
    · rfl
    obtain ⟨f', p⟩ := tweak_party k i f m r j
    simp only [Option.map_some, Option.bind_some, p]
  · simp only [hostOn, linkAt, linkOf, run, map_pure, List.getElem?_map]
    rcases s[m]? with _ | r
    · rfl
    obtain ⟨f', p⟩ := tweak_party k i f m r j
    simp only [Option.map_some, Option.bind_some, p]
  · simp only [hostOn, fill_get]
    rcases e : s[m]? with _ | r
    · rfl
    have x : ¬ (m = k ∧ j = i) := fun x => h ⟨x.1, x.2, x.1 ▸ (List.getElem?_eq_some_iff.1 e).1⟩
    simp only [Option.map_some]
    split
    · rfl
    simp only [map_pure, fill_set, tweak_other k i f x, tweak_coins, tweak_note]
    congr 3
    unfold tweak
    split <;> rfl
theorem host_silent {s : Runs G κ Yb L} (q : Silent (s.map Run.note) k i) (x) (h : ¬ Shows k i s x) :
    Leaves (fun y => Silent (y.2.map Run.note) k i) (hostOn c C nm Mac F expandA dg (fun _ => draws) x s) := by
  have set {m : ℕ} {r r' : Run G κ (Yb × Wire.Link L)} (e : s[m]? = some r)
      (a : m = k → r'.note.own i = r.note.own i ∧ r'.note.opened i = r.note.opened i) : Silent ((s.set m r').map Run.note) k i := by
    intro n hn
    obtain ⟨u, eu, rfl⟩ := note_at hn
    by_cases x : m = k
    · subst x
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at eu
      obtain rfl := Option.some.inj eu
      rw [(a rfl).1, (a rfl).2]
      exact q _ (at_note e)
    · exact q _ (at_note ((List.getElem?_set_ne x).symm.trans eu))
  rcases x with x | ρ | ⟨m, j, bad, peer, d, src, xs⟩ | ⟨m, j⟩ | ⟨m, j, p, x⟩ | ⟨m, j⟩ | ⟨m, j⟩
  · exact fun _ => q
  · refine leaves_map _ (leaves_all (fun w n hn => ?_) _)
    obtain ⟨u, eu, rfl⟩ := note_at hn
    by_cases l : k < s.length
    · exact q _ (at_note ((List.getElem?_append_left l).symm.trans eu))
    · have l' := (List.getElem?_eq_some_iff.1 eu).1
      obtain rfl : k = s.length := by simp at l'; omega
      rw [List.getElem?_concat_length] at eu
      obtain rfl := Option.some.inj eu
      simp [blank]
  · simp only [hostOn]
    rcases e : s[m]? with _ | r
    · exact q
    dsimp only
    split
    · exact q
    next l =>
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
    rw [mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun g => set e fun a => ⟨(noteAfter_ne c bad peer src y.1 (fun x => ?_) _ _ _ g).1, ?_⟩) _)
    · exact h ⟨a, x.symm, r, a ▸ e, x ▸ fun a => l (.inr a)⟩
    · unfold noteAfter
      split_ifs <;> rfl
  iterate 3 exact q
  simp only [hostOn]
  rcases e : s[m]? with _ | r
  · exact q
  dsimp only
  split
  · exact q
  · exact set e fun a => ⟨rfl, update_of_ne (fun x => h ⟨a, x.symm, a ▸ (List.getElem?_eq_some_iff.1 e).1⟩) _ _⟩
theorem host_shown (hi : i ≠ c) {s : Runs G κ Yb L} (t : Inv c s) (q : Silent (s.map Run.note) k i) (x) (h : Shows k i s x) :
    Leaves (fun y => ¬ Silent (y.2.map Run.note) k i) (hostOn c C nm Mac F expandA dg (fun _ => draws) x s) := by
  rcases x with x | ρ | ⟨m, j, bad, peer, d, src, xs⟩ | ⟨m, j⟩ | ⟨m, j, p, x⟩ | ⟨m, j⟩ | ⟨m, j⟩
  case inr.deliver =>
    obtain ⟨rfl, rfl, r, e, live⟩ := h
    have g := ((t r (List.mem_of_getElem? e)).2 j).1
    have z : (r.run.party j).stage = 0 := by_contra fun a => by
      simpa [(q _ (at_note e)).1] using g.sent (by omega)
    simp only [hostOn, e, if_neg (not_or.2 ⟨hi, live⟩)]
    refine leaves_bind (moves_spec c C nm Mac F expandA s r j bad peer d src xs) fun y hy => ?_
    rw [mark_eq, Functor.map_map]
    refine leaves_map _ (leaves_all (fun g' a => ?_) _)
    have := (a _ (at_note (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1))).1
    rw [noteAfter, if_neg (by omega), if_pos z, hy.2.1 z] at this
    dsimp only at this
    rw [update_self, own_zero hi g.me] at this
    cases this
  case inr.opens =>
    obtain ⟨rfl, rfl, l⟩ := h
    simp only [hostOn, List.getElem?_eq_getElem l, if_neg hi]
    exact fun a => (a _ (at_note (List.getElem?_set_self l))).2 (update_self ..)
  all_goals exact h.elim
end Nunatak.Engine.Keygen.Bind
