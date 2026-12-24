import Graupel.Adaptive.Keygen.Witness.RelayTurn
/-! # The coordinator under falls: a whole run, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure)
open Graupel.Keygen.Whole (Held View Reply Message Point Padded honest handed lead follows)
open Graupel.Keygen.Whole.Relay (Path Gives mem_honest moves_pure through_node)
open Plan
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {tests : Tests} {M : Model (scheme F T N)}
  {u : Party → Held} {g : (z : Ask) → z.Ans} {p : Plan} {ω : Party → D.Ω} {bound ι : ℕ} {y : Board D E}
  {own : Board D E → Finset Party} {edit : ℕ → View → Reply → Party → Reply}

/-- What the coordinator changes: t and the digit sums. -/
structure Edits (ρ : Path) (edit : ℕ → View → Reply → Party → Reply) : Prop where
  sums : ∀ v y t x j, edit 24 v (.sums y t x) j = .sums y (t + ρ.δ) x
  digits : ∀ v J j, edit 28 v (.digits J) j = .digits (ρ.sums v J)
  rest : ∀ ι v r j, (∀ y t x, r ≠ .sums y t x) → (∀ J, r ≠ .digits J) → edit ι v r j = r
section
variable {ρ : Path} (h : Edits ρ edit) (ι v j)
include h
theorem Edits.begin : edit ι v .begin j = .begin := h.rest _ _ _ _ nofun nofun
theorem Edits.opened (a b x) : edit ι v (.opened a b x) j = .opened a b x := h.rest _ _ _ _ nofun nofun
theorem Edits.coin (a) : edit ι v (.coin a) j = .coin a := h.rest _ _ _ _ nofun nofun
theorem Edits.lengths (a b x) : edit ι v (.lengths a b x) j = .lengths a b x := h.rest _ _ _ _ nofun nofun
theorem Edits.lists (a b) : edit ι v (.lists a b) j = .lists a b := h.rest _ _ _ _ nofun nofun
theorem Edits.commits (a) : edit ι v (.commits a) j = .commits a := h.rest _ _ _ _ nofun nofun
end
variable (T N p u) in
/-- The shares and the list of commitments of the plan are those of the run. -/
structure Fixed : Prop where
  (one : 1 ≤ T) (most : N ≤ 128) (some : (honest N (p.down N 31)).Nonempty) (coins : p.ρ.P.coin = p.ρ.d.coin)
  (none : p.ρ.e = 0) (lists : p.ρ.lists = fun _ y => y)
  held : p.H = handed N (p.down N 21) (mixed (p.down N 21) 0 u) p.ρ.d.whole
  values : p.c = fun j => if j ∈ p.down N 30 then (p.view T N 30).check (p.H j) else 0
theorem Fixed.lead (h : Fixed T N u p) : lead N (p.down N 21) ∈ honest N (p.down N 21) := by
  obtain ⟨j, m⟩ := h.some
  have : (honest N (p.down N 21)).Nonempty := ⟨j, mem_honest.2 ⟨(mem_honest.1 m).1, fun a => (mem_honest.1 m).2 (down_mono (by omega) a)⟩⟩
  rw [Keygen.Whole.lead, dif_pos this]; exact min'_mem _ _
theorem Fixed.zero (h : Fixed T N u p) {j} (m : j ∈ p.down N 21) : p.H j = 0 := by
  rw [h.held, handed, if_neg fun (e : j = Keygen.Whole.lead N (p.down N 21)) => (mem_honest.1 h.lead).2 (e ▸ m)]
  exact if_pos m
theorem Fixed.sum (h : Fixed T N u p) : ∑ j with j.val < N, p.H j = p.ρ.d.whole := by
  have m : Keygen.Whole.lead N (p.down N 21) ∈ ({j | j.val < N} : Finset Party) := mem_filter.2 ⟨mem_univ _, (mem_honest.1 h.lead).1⟩
  have e (w) : ∀ j ∈ ({j | j.val < N} : Finset Party).erase (Keygen.Whole.lead N (p.down N 21)),
      handed N (p.down N 21) (mixed (p.down N 21) 0 u) w j = mixed (p.down N 21) 0 u (Option.some j) := fun j a => if_neg (ne_of_mem_erase a)
  rw [← add_sum_erase _ _ m, h.held, sum_congr rfl (e _), handed, if_pos rfl,
    show (mixed (p.down N 21) 0 u Option.none : Held) = 0 from rfl, sub_zero, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  refine congrArg _ (sum_congr ?_ fun _ _ => rfl)
  ext j; simp [and_comm]
theorem total_eq (room : T ≤ N) (h : Fixed T N u p) (said : ∀ j, p.Said T N ι j (y.said j)) :
    y.total = (p.view T N ι).share p.ρ.d.whole (p.ρ.own T N ∅) 1 ι := by
  have e : ∑ j : Party with j.val < N, (p.H j, if j.val < T then (p.ρ.f j).own else 0, if j = 0 then (1 : Moulin.Fp) else 0) =
      (p.ρ.d.whole, p.ρ.own T N ∅, 1) := by
    have := h.one
    simp only [← prod_mk_sum, h.sum, ← sum_filter (fun j : Party => j.val < T), sum_ite_eq', Path.own, uploaders_none room, filter_filter]
    rw [if_pos (mem_filter.2 ⟨mem_univ (0 : Party), show 0 < N by omega⟩), filter_congr (q := fun j : Party => j.val < T) fun j _ => by omega]
  have := congrArg (Path.shareHom (p.view T N ι) ι) e
  rw [map_sum] at this
  rw [Board.total, sum_congr rfl fun j _ => (said j).padded, ← sum_filter]
  exact this
theorem sum_uploads {A : Type} [AddCommMonoid A] (room : T ≤ N) {a b : Party → A} {q : Prop} [Decidable q] (hq : q)
    (h : ∀ j, a j = if q ∧ j.val < T then b j else 0) : ∑ j, a j = ∑ j ∈ Keygen.Whole.Relay.uploaders T N ∅, b j := by
  simp only [h, hq, true_and, uploaders_none room, sum_filter]
theorem given_same {b b'} (h : ι ≠ 23) : (p.run T N b (p.level N ι)).given = (p.run T N b' (p.level N (ι + 1))).given :=
  funext fun j => if_congr (by unfold level; omega) rfl rfl
theorem given_early {b} (h : ι ≤ 23) : (p.run T N b (p.level N ι)).given = p.ρ.x := funext fun j => if_neg (by unfold level; omega)
theorem knows_noted (room : T ≤ N) (k : p.Knows T (p.down N 23) (p.run T N false (p.level N 23)).given y) (said : ∀ j, p.Said T N 24 j (y.said j)) :
    p.Knows T (p.down N 23) (p.run T N false (p.level N 24)).given (y.noted T N) := by
  refine ⟨fun j => by dsimp only [Board.noted]; rw [Option.isSome_map]; exact k.some j, fun j x e => ?_⟩
  obtain ⟨z, a, rfl⟩ := Option.map_eq_some_iff.1 e
  have m : j ∈ p.down N 23 := (k.some j).1 (by rw [a]; rfl)
  obtain ⟨a₁, a₂, a₃, a₄⟩ := k.facts j z a
  rw [given_early le_rfl] at a₃ a₄
  refine ⟨a₁, a₂, a₃.trans (if_neg fun c => (level_dealt le_rfl (mem_down.1 m).1).1 c m).symm, fun i out => ?_⟩
  dsimp only
  by_cases lt : i.val < T
  · rw [if_pos lt, show (p.run T N false (p.level N 24)).given i = p.poly T N i from
      (if_pos ((level_dealt le_rfl (lt.trans_le room)).2 out)).trans (dealt_eq lt)]
    split_ifs with f
    · rw [a₄ i out, if_pos lt]; exact (through_node f ..).symm
    · exact (said i).points rfl lt out j m f
  · rw [if_neg lt, a₄ i out, if_neg lt, (said i).idle lt, Pi.zero_apply, ite_self]
theorem seen_elim {C G} (k : p.Knows T C G y) {A : Type} (a : A) (f : Party → Inside D × Adaptive.Control.History E → A) (f' : Party → A)
    (h : ∀ j x, y.seen j = some x → f j x = f' j) (j) :
    (y.seen j).elim a (f j) = if j ∈ C then f' j else a := by
  rcases e : y.seen j with _ | x
  · exact (if_neg fun m => by simpa [e] using (k.some j).2 m).symm
  · rw [if_pos ((k.some j).1 (by rw [e]; rfl))]; exact h j x e
theorem start_eq (h : Fixed T N u p) : ({ Run.start p.ρ.f p.ρ.x p.ρ.K with
    held := handed N (p.down N 21) (mixed (p.down N 21) 0 u) p.ρ.d.whole, round := fun _ => 22 } : Run) = p.run T N false (p.level N 22) := by
  have e : p.level N 22 = fun _ => 22 := funext fun j => by unfold level last; split_ifs <;> omega
  rw [e, ← h.held]
  unfold run Run.start
  dsimp only
  congr 1
  exact funext₂ fun _ _ => (if_neg (by omega)).symm

theorem sure_relay (fit : Fits T N D M p ω bound) (h : Fixed T N u p) (gives : Gives (still g) p.ρ.P) (edits : Edits p.ρ edit)
    (names : ∀ G y, p.Knows T (p.down N 30) G y → own y = p.O)
    (pass : ∀ ι, 22 ≤ ι → ι ≤ 31 → ∀ b, ∀ j ∈ honest N (p.down N ι), ∀ O, (ι = 30 → O = p.O) →
      tests (p.down N ι) (p.run T N b (p.mid N ι j)) j O (p.view T N ι) (p.view T N (ι + 1)) ι) :
    Sure g ((relay T N D F p.when edit own).serve (answers T N D F tests M p.ρ.d u)
        (false, ω, .start p.ρ.f p.ρ.x p.ρ.K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) fun z =>
      ∃ c, z.2 = (true, ω, p.run T N true (p.level N 32), c, []) ∧ fallen T N F c = p.down N 32 ∧ Quiet c.log ∧
        c.log.pub = (p.view T N 31).table ∧ (∀ j ∈ honest N (p.down N 31), c.state j = holding (p.secrets T N j)) ∧
        z.1.view = p.view T N 31 ∧ p.Knows T (p.down N 32) (p.run T N true (p.level N 32)).given z.1 ∧
        ∀ j ∈ due N 32 p.when, z.1.seen j = some ((p.run T N true (p.level N 32)).inside T ω j, c.state j) := by
  have plain (ι) (a : ι ≠ 23 ∧ ι ≠ 24 ∧ ι ≠ 30) (j x O) (e : ∀ s : Run, s.note T N (p.down N ι) j O x = s) : p.Notes T N ι j x O :=
    fun s _ _ => by rw [e, if_neg a.1, if_neg a.2.1, if_neg a.2.2]
  have coin (k) : p.ρ.d.coin k = p.ρ.P.coin k := (congrFun h.coins k).symm
  have nothing : fallen T N F (⟨⟨View.start.table, []⟩, blank T N, ()⟩ : Config (scheme F T N)) = p.down N 20 := by
    ext j; rw [mem_fallen, mem_down]; exact iff_of_false List.not_mem_nil (by omega)
  unfold relay
  refine sure_serve_bind.2 ((sure_fall fit.can _ (fun j _ m => List.not_mem_nil (mem_fallen.1 m)) (by
    rw [nothing, down_succ le_rfl]; exact (card_le_card (down_mono (by omega))).trans fit.few)).mono ?_)
  rintro ⟨y, _⟩ ⟨c, rfl, f, e⟩
  have hc : fallen T N F c = p.down N 21 := by rw [f.fallen, nothing, down_succ le_rfl]
  have quiet : Quiet c.log := f.quiet fun _ m => absurd m List.not_mem_nil
  have view : y.view = p.view T N 22 := congrArg Board.view e
  have knows : p.Knows T (p.down N 21) (p.run T N false (p.level N 22)).given y := by
    rw [given_early (by omega), show y = _ from e, ← down_succ le_rfl]
    exact Knows.fall (s := .start p.ρ.f p.ρ.x p.ρ.K) (C := p.down N 20) ⟨fun j => iff_of_false nofun (by rw [mem_down]; omega), nofun⟩ fit.coins
      fun j m => (h.zero (down_succ (p := p) (ι := 20) le_rfl ▸ mem_union_right _ m)).symm
  refine sure_serve_bind.2 (show Sure g (Prog.serve _ _ (true, ω, { Run.start p.ρ.f p.ρ.x p.ρ.K with
    held := handed N (fallen T N F c) (mixed (fallen T N F c) 0 u) p.ρ.d.whole, round := fun _ => 22 }, c, [])) _ from ?_)
  rw [hc, start_eq h]
  clear e f
  refine sure_serve_bind.2 ((sure_turn (κ := 21) fit le_rfl (by omega) hc view knows fun y' _ _ _ => ?_).mono ?_)
  · simp only [edits.begin]
    exact ⟨fun _ => moves_pure rfl, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 22 le_rfl (by omega) _ j m _ nofun⟩⟩
  clear hc view knows
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 22) fit (by omega) (by omega) hc view knows fun y' _ e k => ?_).mono ?_)
  · have tot : y'.total = (p.ρ.came T N ∅, p.ρ.P.coin 0, 0, 0) := (total_eq fit.room h (e ▸ said)).trans (coin 0 ▸ rfl)
    simp only [edits.opened, tot]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨fun s a b => ?_, pass 23 (by omega) (by omega) _ j m _ nofun⟩⟩
    · show _ = _
      rw [show still g (.inl (.expandA ((p.ρ.P.coin 0).bytes 10))) = _ from gives.a,
        show still g (.inl (.halvesSk ((p.ρ.P.coin 0).bytes 12))) = _ from gives.sk,
        show still g (.inl (.halvesOk ((p.ρ.P.coin 0).bytes 12))) = _ from gives.ok]
      rfl
    · rw [given_early le_rfl] at k
      refine congrArg (fun x => ({ s with given := update s.given j x } : Run)) ?_
      rw [a, b rfl]
      refine congrArg _ (funext fun i => ite_congr rfl (fun o => ?_) fun _ => rfl)
      exact (seen_elim k 0 _ _ (fun i x e => (k.facts i x e).2.2.2 j (mem_honest.1 m).2) i).trans (if_pos o)
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  refine sure_serve_bind.2 ((sure_turn (κ := 23) (y := y.noted T N) fit (by omega) (by omega) hc view (knows_noted fit.room knows said) fun y' _ e k => ?_).mono ?_)
  · have rows := sum_uploads fit.room rfl fun j => (said j).rows
    simp only [edits.sums, e, Board.noted, ← Prod.fst_sum, ← Prod.snd_sum, rows]
    refine ⟨fun _ => moves_pure rfl, fun j m => ⟨fun s _ _ => ?_, pass 24 (by omega) (by omega) _ j m _ nofun⟩⟩
    refine congrArg (fun x => ({ s with extra := update s.extra j x } : Run)) (sum_congr rfl fun i a => ?_)
    have lt := (mem_filter.1 a).2
    have level := level_dealt (p := p) (j := i) (ι := 24) le_rfl (lt.trans_le fit.room)
    rcases e : y'.seen i with _ | x
    · exact (if_neg fun b => by simpa [e] using (k.some i).2 (down_mono (by omega) b)).symm
    rw [Option.elim_some, k.dealing e lt, (k.facts i x e).2.2.1]
    split_ifs with b
    · exact congrArg (fun x : Party → Point => _ - x j) (if_neg fun c => level.1 c b)
    · exact sub_eq_zero.2 (congrFun ((if_pos (level.2 b)).trans (dealt_eq lt)).symm j)
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 24) fit (by omega) (by omega) hc view knows fun y' _ e k => ?_).mono ?_)
  · have tot : y'.total.2.1 = p.ρ.P.coin 1 := (congrArg (·.2.1) (total_eq fit.room h (e ▸ said))).trans (coin 1)
    simp only [edits.coin, tot]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 25 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [gives.bits]; rfl
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 25) fit (by omega) (by omega) hc view knows fun y' _ e k => ?_).mono ?_)
  · have tot := total_eq (y := y') fit.room h (e ▸ said)
    simp only [edits.lengths, tot, e, sum_uploads fit.room rfl fun j => (said j).shown]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 26 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    simp only [View.share, one_smul]; rfl
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 26) fit (by omega) (by omega) hc view knows fun y' _ e k => ?_).mono ?_)
  · have tot : y'.total.2.1 = p.ρ.P.coin 2 := (congrArg (·.2.1) (total_eq fit.room h (e ▸ said))).trans (coin 2)
    simp only [edits.coin, tot]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 27 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [gives.weights]; rfl
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 27) fit (by omega) (by omega) hc view knows fun y' a e k => ?_).mono ?_)
  · have tot := total_eq (y := y') fit.room h (e ▸ said)
    simp only [edits.digits, tot, a, show y.view = _ from view]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 28 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    simp only [View.share, one_smul]; rfl
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 28) fit (by omega) (by omega) hc view knows fun y' _ e k => ?_).mono ?_)
  · have tot : y'.total.2.1 = p.ρ.P.coin 3 := (congrArg (·.2.1) (total_eq fit.room h (e ▸ said))).trans (coin 3)
    have lists : (fun j => (y.said j).list) = p.ρ.lists (p.ρ.v29 T N ∅) (p.ρ.listed T N ∅) := by
      rw [h.lists]
      funext j
      unfold Path.listed
      dsimp only
      rw [(said j).list, if_neg (notMem_empty j), h.none, Pi.zero_apply, add_zero, point_eq fit.room]
      exact if_congr (and_iff_right rfl) rfl rfl
    simp only [edits.lists, tot, e, lists]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 29 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [gives.factors]; rfl
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, said, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 29) fit (by omega) (by omega) hc view knows fun y' a e k => ?_).mono ?_)
  · have values : (fun j => (y'.seen j).elim 0 fun x => y'.view.check x.1.held) = p.c := by
      rw [h.values, a, show y.view = _ from view]
      exact funext (seen_elim k 0 _ _ fun i x e => by rw [(k.facts i x e).2.1])
    simp only [edits.commits, values, names _ _ k]
    exact ⟨fun _ => moves_pure rfl, fun j m => ⟨fun _ _ _ => rfl, pass 30 (by omega) (by omega) _ j m _ fun _ => rfl⟩⟩
  clear hc view knows said f
  rintro ⟨y, _⟩ ⟨c, rfl, f, hc, view, -, knows⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_store fit h.some hc view knows (fun _ _ => edits.rest _ _ _ _ nofun nofun)
    fun b j m O => pass 31 (by omega) le_rfl b j m O nofun).mono ?_)
  clear hc view knows f
  rintro ⟨y, _⟩ ⟨c, rfl, hc, still, pub, states, view, knows⟩
  rw [given_same (b' := true) (by omega)] at knows
  refine (sure_due (κ := 31) fit (by omega) le_rfl rfl hc knows).mono ?_
  rintro ⟨z, _⟩ ⟨c', rfl, f, hc', knows', e⟩
  refine ⟨c', rfl, hc', f.quiet (still quiet), f.pub.trans pub, f.state ▸ states, (congrArg Board.view e).trans view, knows', fun j m => ?_⟩
  rw [show z = _ from e, f.state]
  dsimp only
  rw [shownBy, if_pos (mem_filter.1 m).2]; rfl
end Graupel.Adaptive.Keygen.Control
