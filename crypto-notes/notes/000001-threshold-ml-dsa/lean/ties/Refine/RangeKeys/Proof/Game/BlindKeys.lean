import Refine.RangeKeys.Proof.Game.Yields
/-! # The reduction in key generation -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

variable {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}
/-- The table from which the reduction starts. -/
abbrev blank (Y : Setting) : Table Y.sam := fun _ => Classical.ofNonempty
/-- The reduction gives the reply of the step from x on the call c, and the state for the next one. -/
def Mirrors (W : World (frame Y g)) (κ : Fin Y.U) (l : Fin Y.n) (m m' : Model Y) (O : Oracles) (x x' : Local) (c : Call) : Prop :=
  let y := step O g x c
  ∃ y', Yields W (acts g κ l x' c) m (y', y.2) m' ∧ Blind (W.after κ l x y.1) κ l m' y.1 y'
/-- What the step does in the model. -/
def Told' (W : World (frame Y g)) (κ : Fin Y.U) (l : Fin Y.n) (m m' : Model Y) (O : Oracles) (x : Local) (c : Call) : Prop :=
  let y := step O g x c
  match y.2 with
  | some (.ok reply) => Said W κ l m O m' reply x c y.1
  | _ => Silent W κ l m m' x c y.1

/-- A refusal of a step of key generation, on both sides. -/
theorem mirrors_refused {x x' : Local} {c : Call} {e} (hc : ∀ z, c ≠ .answer z) (h1 : step O g x c = (.gone, some (.error e)))
    (h2 : acts g κ l x' c = pure (.gone, some (.error e))) (t : Told' W κ l m m' O x c) : Mirrors W κ l m m' O x x' c := by
  simp only [Told', h1] at t
  obtain rfl : m' = m := by cases c <;> first | exact t | exact absurd rfl (hc _)
  simp only [Mirrors, h1, h2]
  exact ⟨_, yields_pure _, rfl⟩

theorem blind_eq {x : Dealt} (p : Plain Y g.a O) {req : Bytes} {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.n)
    (hl : x.place g req (g.n + 1) = req.length) (calm : Honest (Y := Y) i → x.verdicts O g req i ≠ .complaint)
    (st : ¬ Honest (Y := Y) i → ∀ se n, stream O x.session.sid i x.session.links.me se n =
      stream (based Y g.a) x.session.sid i x.session.links.me se n) :
    blind (Y := Y) g { x with held := hide Y x.held } req i = match x.verdicts O g req i with
      | .good v key cm hd => .good (if Honest (Y := Y) i then v.map fun _ => 0 else v) key cm hd
      | v => v := by
  have b0 : bodyAt g x.session.shape 0 = g.headerLen + 7219 + 64 * x.session.shape.lots g := by
    simp [bodyAt, cmsAt, Shape.bodyAt, Shape.keyLots]
  have gf := fun v k' c' h' => good_facts (O := O) (v := v) (k := k') (c := c') (h := h') h1 hi hl
  have same : ∀ O', Dealt.verdicts O' g { x with held := hide Y x.held } req i = x.verdicts O' g req i := fun _ => rfl
  have shown : shownIn g { x with held := hide Y x.held } req i = shownIn g x req i := rfl
  by_cases hon : Honest (Y := Y) i
  · have miss : x.verdicts (based Y g.a) g req i = .missing ↔ x.verdicts O g req i = .missing := by
      simp only [Dealt.verdicts, Dealt.verdict, p.authentic_eq]
      split_ifs
      · constructor <;> (intro k; split at k <;> cases k)
      · rfl
      · rfl
    simp only [blind, same, shown, hon, not_true_eq_false, if_false, if_true]
    cases e : x.verdicts O g req i with
    | missing => rw [miss.2 e]
    | complaint => exact absurd e (calm hon)
    | good v key cm hd =>
      have len := (gf _ _ _ _ e).2.1
      have ne := mt miss.1 (e ▸ nofun)
      have : v.map (fun _ => (0 : Fq)) = .replicate (x.session.shape.values g) 0 := by rw [← len]; simp
      simp only [Dealt.verdicts, Dealt.verdict] at e
      split_ifs at e
      split at e <;> cases e
      split
      · contradiction
      · simp only [this, b0, cmsAt, shownIn, p.tagKey_eq, p.headerDig_eq, p.decaps]; rfl
  · have : x.verdicts (based Y g.a) g req i = x.verdicts O g req i := by
      simp only [Dealt.verdicts, Dealt.verdict, receive, p.authentic_eq, p.tagKey_eq, p.headerDig_eq, p.decaps, p.weights_eq, st hon]; rfl
    simp only [blind, same, this, hon, not_false_eq_true, if_true, if_false]
    cases x.verdicts O g req i <;> rfl
theorem yields_takes (es : List (Party Y.G × (Fin Y.G.Λ → Dig))) (h : Takes W κ l es m m') :
    Yields W (es.forM fun e => if e.1 ∈ Y.C then discard (ask κ l (.give e.1 e.2)) else discard (ask κ l (.take e.1))) m () m' := by
  induction es generalizing m with
  | nil => exact (show m' = m from h) ▸ yields_pure _
  | cons e es ih =>
    obtain ⟨m₁, h1, h2⟩ := h
    refine Yields.bind (v := ()) (m₁ := m₁) ?_ (ih h2)
    split at h1 <;> rename_i c
    · show Yields W (if e.1 ∈ Y.C then _ else _) m () m₁
      rw [if_pos c]; exact (yields_ask h1).map _
    · show Yields W (if e.1 ∈ Y.C then _ else _) m () m₁
      rw [if_neg c]; exact (yields_ask h1).map _
theorem mirrors_check (hn : g.n = Y.n) {x : Dealt} (plays : Plays W κ l m (.dealt x)) (p : Plain Y g.a O) {req : Bytes}
    (st : ∀ i, ¬ Honest (Y := Y) i → 1 ≤ i → i ≤ Y.n → ∀ se n, stream O x.session.sid i (l.val + 1) se n =
      stream (based Y g.a) x.session.sid i (l.val + 1) se n)
    (calm : x.place g req (g.n + 1) = req.length → ∀ i ∈ g.parties, Honest (Y := Y) i → x.verdicts O g req i ≠ .complaint) (t : Told' W κ l m m' O (.dealt x) (.check req)) :
    Mirrors W κ l m m' O (.dealt x) (.dealt { x with held := hide Y x.held }) (.check req) := by
  have gate : (∃ e, ∀ O h, Dealt.check O g { x with held := h } req = .error e) ∨ (x.place g req (g.n + 1) = req.length ∧
      ∀ O h, Dealt.check O g { x with held := h } req = .ok (Dealt.settle g { x with held := h } (x.verdicts O g req))) := by
    cases e : x.session.on g with
    | error c => exact .inl ⟨c, fun O h => by simp only [Dealt.check, e]; rfl⟩
    | ok _ =>
      by_cases c : ¬ g.Flagged req ∨ x.place g req (g.n + 1) ≠ req.length
      · exact .inl ⟨_, fun O h => by simp only [Dealt.check, e]; exact if_pos c⟩
      · exact .inr ⟨not_not.1 (not_or.1 c).2, fun O h => by simp only [Dealt.check, e]; exact if_neg c⟩
  obtain ⟨e, h⟩ | ⟨len, h⟩ := gate
  · exact mirrors_refused nofun (congrArg (next _) (h O x.held)) (by simp only [acts, step, Local.sid, h, next]) t
  have h1 : step O g (.dealt x) (.check req) = _ := congrArg (next .checked) (h O x.held)
  have V : ∀ i ∈ g.parties, _ := fun i hi => have rng := List.mem_range'_1.1 hi
    blind_eq (Y := Y) (g := g) p rng.1 (by omega) len (calm len i hi) fun n => plays.1.2 ▸ st i n rng.1 (by omega)
  have mem : ∀ i : Fin Y.n, i.val + 1 ∈ g.parties := fun i => List.mem_range'_1.2 ⟨by omega, by have := i.isLt; omega⟩
  have gs : goods (G := Y.G) (blind (Y := Y) g { x with held := hide Y x.held } req) = goods (x.verdicts O g req) :=
    List.filterMap_congr fun i _ => by rw [V _ (mem i)]; cases x.verdicts O g req (i.val + 1) <;> rfl
  have wg : ∀ {α : Type} [Inhabited α] (old : List α) (f : Bytes → Bytes → Bytes → α), withGood g
      (blind (Y := Y) g { x with held := hide Y x.held } req) old (fun _ => f) = withGood g (x.verdicts O g req) old fun _ => f :=
    fun old f => List.map_congr_left fun i hi => by rw [V _ hi]; cases x.verdicts O g req i <;> rfl
  simp only [Told', Mirrors, h1, next] at t ⊢
  refine ⟨_, ?_, rfl⟩
  simp only [acts, step, Local.sid, h, next, gs]
  refine (yields_takes _ t).bind ?_
  have pts : withGood g (blind (Y := Y) g { x with held := hide Y x.held } req) (hide Y x.held).points (fun v _ _ _ => v) =
      (hide Y { x.held with points := withGood g (x.verdicts O g req) x.held.points fun v _ _ _ => v }).points := by
    refine List.ext_getElem (by simp [withGood, hide]) fun i hi _ => ?_
    have hi : i < Y.n := by simpa [withGood, Group.parties, hn] using hi
    rw [← getElem!_pos _ i (by simpa [withGood, Group.parties, hn] using hi),
      ← getElem!_pos (hide Y _).points i (by simpa [hide, withGood, Group.parties, hn] using hi),
      hide_get, withGood_get _ _ _ (hn ▸ hi), withGood_get _ _ _ (hn ▸ hi), V _ (mem ⟨i, hi⟩), hide_get]
    cases x.verdicts O g req (i + 1) <;> rfl
  have set1 : (Dealt.settle g { x with held := hide Y x.held } (blind (Y := Y) g { x with held := hide Y x.held } req)).1 =
      { (x.settle g (x.verdicts O g req)).1 with held := hide Y (x.settle g (x.verdicts O g req)).1.held } := by
    simp only [Dealt.settle, wg _ fun key _ _ => key, wg _ fun _ _ _ => true, wg _ fun _ c _ => c, wg _ fun _ _ h => h, pts]
    rfl
  have set2 : (Dealt.settle g { x with held := hide Y x.held } (blind (Y := Y) g { x with held := hide Y x.held } req)).2 =
      (x.settle g (x.verdicts O g req)).2 := by
    simp only [Dealt.settle]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_) (List.flatMap_congr fun i hi => ?_)
    · rw [V _ hi]; cases x.verdicts O g req i <;> rfl
    · rw [V _ hi]; cases x.verdicts O g req i <;> rfl
  rw [set1, set2]
  exact yields_pure _

theorem mirrors_echoDeal {x : Checked} (p : Plain Y g.a O) {req : Bytes} (t : Told' W κ l m m' O (.checked x) (.echoDeal req)) :
    Mirrors W κ l m m' O (.checked x) (.checked { x with held := hide Y x.held }) (.echoDeal req) := by
  have e' : Checked.echo (tabled (based Y g.a) (blank Y) κ x.session.sid) g { x with held := hide Y x.held } req =
      (x.echo O g req).map fun y => ({ y.1 with held := hide Y y.1.held }, y.2) := by
    have q := plain_tabled (blank Y) g.a κ x.session.sid
    simp only [Checked.echo, p.dig_eq "range-keys/deal", p.echo_eq, q.dig_eq "range-keys/deal", q.echo_eq, hide_nil]
    cases x.session.on g
    · rfl
    · simp only [Bind.bind, Except.bind]; split_ifs <;> rfl
  cases e : x.echo O g req with
  | error c => exact mirrors_refused nofun (congrArg (next _) e) (by simp only [acts, step, Local.sid, e', e]; rfl) t
  | ok y =>
    have h1 : step O g (.checked x) (.echoDeal req) = (.echoed y.1, some (.ok y.2)) := congrArg (next _) e
    simp only [Told', Mirrors, h1] at t ⊢
    obtain ⟨d, is, sv⟩ := t
    refine ⟨_, ?_, rfl⟩
    have ex : ∃ d, DealIs (F := frame Y g) { y.1 with held := hide Y y.1.held } d := ⟨d, (dealIs_hide ..).2 is⟩
    simp only [acts, step, Local.sid, e', e, Except.map, next, dif_pos ex]
    exact (yields_ask (dealIs_unique is ((dealIs_hide ..).1 ex.choose_spec) ▸ sv)).map _

theorem mirrors_spares (hF : (frame Y g).Ok) {x : DealEchoed} (plays : Plays W κ l m (.echoed x)) (p : Plain Y g.a O) {tags : Bytes}
    (t : Told' W κ l m m' O (.echoed x) (.spares tags)) :
    Mirrors W κ l m m' O (.echoed x) (.echoed { x with held := hide Y x.held }) (.spares tags) := by
  have q := plain_tabled (blank Y) g.a κ x.session.sid
  have gate : (∃ e, ∀ O h, Plain Y g.a O → DealEchoed.spares O g { x with held := h } tags = .error e) ∨
      ∀ O h, Plain Y g.a O → ∃ r, DealEchoed.spares O g { x with held := h } tags = .ok ({ x with held := h }, r) := by
    cases e : x.session.on g with
    | error c => exact .inl ⟨c, fun O h _ => by simp only [DealEchoed.spares, e]; rfl⟩
    | ok _ => cases e2 : x.session.links.hold (based Y g.a) g x.deal tags with
      | error c => exact .inl ⟨c, fun O h p => by simp only [DealEchoed.spares, e, p.hold_eq, e2]; rfl⟩
      | ok _ => exact .inr fun O h p => ⟨_, by simp only [DealEchoed.spares, e, p.hold_eq, e2]; rfl⟩
  obtain ⟨e, h⟩ | h := gate
  · exact mirrors_refused nofun (congrArg (next _) (h O x.held p)) (by simp only [acts, step, Local.sid, h _ _ q, next]) t
  obtain ⟨r, e⟩ := h O x.held p
  obtain ⟨r', e'⟩ := h _ (hide Y x.held) q
  have h1 : step O g (.echoed x) (.spares tags) = (.spared x, some (.ok r)) := congrArg (next _) e
  simp only [Told', Mirrors, h1] at t ⊢
  obtain ⟨rfl, v, σ, s1, s2, S, hS, hr⟩ := t
  obtain ⟨d, ⟨-, got, -, is, -⟩, -⟩ := plays
  refine ⟨_, ?_, rfl⟩
  simp only [acts, step, Local.sid, e', next]
  refine (yields_ask s1).bind ((yields_move s2).bind ?_)
  convert yields_pure _ using 5
  rw [hr, hS, List.flatMap_map, p.spot_eq]
  refine congrArg pack (List.flatMap_congr fun i hi => congrArg _ ?_)
  by_cases c : i ∈ Y.C
  · have hc := ((is.2 i).2.1 ((is.2 i).1.2 (hS ▸ List.mem_map_of_mem hi))).1
    rw [if_pos c, dif_neg fun n => (honest_iff i).1 n.2 c, Nat.add_sub_cancel, hide_get, if_neg fun n => (honest_iff i).1 n c,
      (got i hc).1, held, if_pos c]
  · rw [if_neg c, dif_pos ⟨i.isLt, (honest_iff i).2 c⟩]; rfl

theorem mirrors_echoPlan {x : DealEchoed} (p : Plain Y g.a O) {req : Bytes} (t : Told' W κ l m m' O (.spared x) (.echoPlan req)) :
    Mirrors W κ l m m' O (.spared x) (.spared { x with held := hide Y x.held }) (.echoPlan req) := by
  have e' : DealEchoed.echo (tabled (based Y g.a) (blank Y) κ x.session.sid) g { x with held := hide Y x.held } req =
      (x.echo O g req).map fun y => ({ y.1 with earlier := { y.1.earlier with held := hide Y y.1.earlier.held } }, y.2) := by
    have q := plain_tabled (blank Y) g.a κ x.session.sid
    simp only [DealEchoed.echo, p.dig_eq "range-keys/plan", p.echo_eq, q.dig_eq "range-keys/plan", q.echo_eq]
    cases x.session.on g
    · rfl
    · cases readPlan g x.session.shape x.counted req <;> rfl
  cases e : x.echo O g req with
  | error c => exact mirrors_refused nofun (congrArg (next _) e) (by simp only [acts, step, Local.sid, e', e]; rfl) t
  | ok y =>
    have h1 : step O g (.spared x) (.echoPlan req) = (.planned y.1, some (.ok y.2)) := congrArg (next _) e
    simp only [Told', Mirrors, h1] at t ⊢
    obtain ⟨π, is, pl, sv⟩ := t
    refine ⟨_, ?_, rfl⟩
    have ex : ∃ π : GamePlan (frame Y g), DealIs (F := frame Y g) { y.1.earlier with held := hide Y y.1.earlier.held } π.deal ∧
      PlanIs y.1.plan π := ⟨π, (dealIs_hide ..).2 is, pl⟩
    simp only [acts, step, Local.sid, e', e, Except.map, next, dif_pos ex]
    exact (yields_ask (planIs_unique pl ex.choose_spec.2 (dealIs_unique is ((dealIs_hide ..).1 ex.choose_spec.1)) ▸ sv)).map _

end Refine.RangeKeys.Code
