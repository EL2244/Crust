import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.SpreadsCalm
/-! # Shares that no honest party holds are not read -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names honest)
open Graupel.Keygen.Whole.Mirror (map_same bind_same with_left)
open Graupel.Keygen.Links (Tools Order)
open Graupel.Keygen.Links.Trim (Calm leaves_seq leaves_all leaves_via)
open Wire (Spare Notes)
open Wire.Hide (calm_map calm_ite leaves_map)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare} {y : Tapes}
  {α : Type} {C : Finset Party}

/-! ## The reads of spread -/
theorem reads_spread (k : Wire.Desk Λ) (S x) : Reads (spread T N (toSolo T N F) k S x) := by
  have one (i j) : Reads (Prod.fst <$> k.vault.real N (toSolo T N F) k.fallen (.inr (.point i j true (k.seats i).dealt))) := by
    refine .read (z := .inr (.inl (Wire.turned (k.vault.store.2 i) ((k.vault.store.1.names i j, min i j, max i j), i, j,
      .point (k.seats i).dealt.1 (k.seats i).dealt)))) ?_ fun _ => .ret _
    unfold Wire.turned
    split_ifs <;> trivial
  refine Reads.bind (Reads.each fun i => ?_) fun _ => .ret _
  split_ifs
  · refine Reads.bind (Reads.each fun j => ?_) fun _ => .ret _
    split_ifs; exacts [one .., .ret _]
  · exact .ret _
theorem leaves_spread (k : Wire.Desk Λ) (S x) :
    Leaves (fun v => ∀ j ∈ honest N k.fallen, v j = x j) (spread T N (toSolo T N F) k S x) :=
  leaves_map (leaves_all _) fun _ _ _ m => if_pos m
variable (T N h F) in
/-- The change after these reads, with the shares that they give if b holds. -/
def dress (b : Bool) (k : Wire.Desk Λ) : (x : Call Λ T N F) → Wire.Under T N F Λ (Two (Tamper.Named (Solo.Call.Ans T N F) Names) (Wire.Note.Ans Λ) x)
  | .inl (.inl (.change z)) => spread T N (toSolo T N F) k (· ≠ h) z.shares >>= fun v =>
      Wire.solo' T N F (.change { z with shares := if b then v else z.shares })
  | z => call z
variable (T h) in
def after : (x : Asked Λ T N F) → x.Ans × Wire.Desk Λ → x.Ans × Wire.Desk Λ := fun x r => match x, r with
  | .inl (.order i _), (some m, k') => if i = h then (some m, k') else
    let z := exacted T (y i).1 (k'.seats i) m; (some z.2, { k' with seats := update k'.seats i z.1 })
  | _, r => r
variable (T N h F y) in
def before (x : Asked Λ T N F) (k : Wire.Desk Λ) : Wire.Under T N F Λ Unit := match x with
  | .inl (.order i o) => if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i o else pure ()
  | _ => pure ()
variable (T N h loads F e y) in
def layer (b : Bool) : Layer T N F Λ := fun x k => before T N h F y x k >>= fun _ =>
  after T h (y := y) x <$> (Wire.serving Λ T N h loads F e false x k).via (dress T N h F b k)
theorem taking_eq (x : Asked Λ T N F) (k) : taking T N h loads F e y x k = before T N h F y x k >>= fun _ =>
    after T h (y := y) x <$> Wire.serving Λ T N h loads F e false x k := by
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ <;> try rfl
  unfold taking writing before
  dsimp only
  split_ifs
  exacts [bind_assoc .., rfl]
theorem priming_eq (x : Asked Λ T N F) (k) : priming T N loads F Λ h e y x k = layer T N h loads F e y true x k := by
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ
  on_goal 4 =>
    unfold priming layer before
    dsimp only
    split_ifs
    on_goal 1 => refine congrArg (_ >>= ·) (funext fun _ => ?_)
    all_goals
      refine congrArg₂ Prog.bind (congrArg (Prog.via · _) (funext fun z => ?_)) (funext fun r => ?_)
      · rcases z with ((_ | _ | _ | _ | _ | _) | _) | _ <;> rfl
      · rcases r with ⟨_ | _, _⟩ <;> rfl
  all_goals
    refine congrArg (a₂ := dress T N h F true k) (fun m => after T h (y := y) _ <$> (Wire.serving Λ T N h loads F e false _ k).via m)
      (funext fun z => ?_)
    rcases z with ((_ | _ | _ | _ | _ | _) | _) | _ <;> rfl
theorem padded_layer (x : Asked Λ T N F) (k) : Padded (taking T N h loads F e y x k) (layer T N h loads F e y false x k) := by
  rw [taking_eq]
  refine (Padded.refl _).bind fun _ => (padded_via (fun z => ?_) _).bind fun _ => .refl _
  rcases z with ((_ | _ | _ | _ | _ | z) | _) | _ <;> try exact .refl _
  exact (reads_spread k _ _).before _

/-! ## What the layer keeps -/
theorem good_before (x k) : Calm Good (before T N h F y x k : Wire.Under T N F Λ _) := by
  unfold before
  split
  exacts [calm_ite (good_primed ..) trivial, trivial]
/-- An order to a party outside the committee has no answer. -/
def Mute : (x : Asked Λ T N F) → x.Ans → Prop | .inl (.order i _), a => N ≤ i.val → a = none | _, _ => True
theorem after_kept (x : Asked Λ T N F) {r} (o : Mute x r.1) :
    Kept N r.2 (after T h (y := y) x r).2 := by
  unfold after
  split
  · split_ifs
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact kept_update (not_le.1 fun q => nomatch o q) ⟨rfl, fun _ _ => rfl⟩ _ rfl rfl
  · exact ⟨rfl, fun _ _ => rfl⟩
theorem serving_waits (lh : h.val < N) (x) {k : Wire.Desk Λ} (w : Waits N k) : Leaves (fun r => Waits N (after T h (y := y) x r).2 ∧
    ((∀ j, x ≠ .inl (.fall j)) → (after T h (y := y) x r).2.fallen = k.fallen)) (Wire.serving Λ T N h loads F e false x k) := by
  by_cases f : ∃ j, x = .inl (.fall j)
  · obtain ⟨j, rfl⟩ := f
    refine leaves_ite (fun _ => ⟨w, fun q => (q j rfl).elim⟩) fun q => leaves_seq (leaves_all _) fun u _ => ?_
    cases u
    · exact ⟨w, fun q => (q j rfl).elim⟩
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
        ⟨fun i m => (congrArg _ (update_of_ne (by rintro rfl; exact q m) ..)).trans (w i m), fun q => (q j rfl).elim⟩
  have far : Leaves (fun r => Mute x r.1) (Wire.serving Λ T N h loads F e false x k) := by
    rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ <;> try exact leaves_all _
    refine leaves_ite (fun _ _ => rfl) fun q => Wire.Hide.leaves_mono (leaves_all _) fun _ _ m => ?_
    exact absurd (Plays.mem_honest.1 (not_not.1 q)).1 (not_lt.2 m)
  have kept := kept_serving (loads := loads) (e := e) lh (fun j q => f ⟨j, q⟩) k
  generalize Wire.serving Λ T N h loads F e false x k = p at far kept
  induction p with
  | ret r =>
    have a := after_kept (h := h) (y := y) x far
    exact ⟨fun j m => (congrArg _ ((a.2 j m).trans (kept.2 j m))).trans (w j m), fun _ => a.1.trans kept.1⟩
  | draw μ k ih => exact fun b => ih b (far b) (kept b)
  | ask z k ih => exact fun b => ih b (far b) (kept b)
theorem plain_run (lh : h.val < N) (p : Prog (Asked Λ T N F) Asked.Ans α) {k : Wire.Desk Λ} (w : Waits N k) :
    Calm Plain (p.serve (taking T N h loads F e y) k) := by
  have weak {β : Type} {q : Wire.Under T N F Λ β} (a : Calm Good q) : Calm Plain q := by
    induction q with
    | ret => exact a
    | draw _ _ ih => exact fun b => ih b (a b)
    | ask _ _ ih => exact ⟨a.1.1, fun b => ih b (a.2 b)⟩
  have seq {β γ : Type} {P : β → Prop} {q : Wire.Under T N F Λ β} {f : β → Wire.Under T N F Λ γ} (a : Calm Plain q) (l : Leaves P q)
      (b : ∀ r, P r → Calm Plain (f r)) : Calm Plain (q >>= f) := by
    induction q with
    | ret r => exact b r l
    | draw _ _ ih => exact fun r => ih r (a r) (l r)
    | ask _ _ ih => exact ⟨a.1, fun r => ih r (a.2 r) (l r)⟩
  induction p generalizing k with
  | ret a => trivial
  | draw μ f ih => exact fun b => ih b w
  | ask x f ih =>
    refine seq (P := fun r => Waits N r.2) (q := taking T N h loads F e y x k) ?_ ?_ fun r m => ih r.1 m <;> rw [taking_eq]
    · exact weak (Keygen.Links.Trim.Near.seq (good_before ..) fun _ => calm_map _ (good_serving x w))
    · exact leaves_seq (leaves_all _) fun _ _ => leaves_map (serving_waits lh x w) fun _ m => m.1

/-! ## The two layers side by side -/
def Beside (C : Finset Party) (u u' : Notes Λ × Lone T N F) : Prop := u.1 = u'.1 ∧ Alike C u.2 u'.2
abbrev Went (C : Finset Party) (r r' : α × Notes Λ × Lone T N F) : Prop := r.1 = r'.1 ∧ Beside C r.2 r'.2
theorem both_alike (x : Call Λ T N F) (g : Good x) {u u'} (o : Beside C u u') :
    Coupled (Went C) 1 0 (both T N h F c x u) (both T N h F c x u') := by
  obtain ⟨t, l⟩ := u
  obtain ⟨_, l'⟩ := u'
  obtain ⟨rfl, o⟩ := o
  rcases x with x | (z | ⟨z, a⟩ | ⟨z, a⟩ | z)
  · rw [law_left, law_left]; exact ((single_alike x (g.2 x rfl) o).mono (fun _ _ m => ⟨m.1, rfl, m.2⟩) le_rfl le_rfl).map
  · rcases m : t z with _ | a
    · rw [law_none m, law_none m]; exact map_same _ fun _ _ => ⟨rfl, rfl, o⟩
    · rw [law_some m, law_some m]; exact Coupled.pure ⟨rfl, rfl, o⟩
  · rw [law_write, law_write]; exact Coupled.pure ⟨rfl, rfl, o⟩
  · rw [law_fill, law_fill]; exact Coupled.pure ⟨rfl, rfl, o⟩
  · rw [law_search, law_search]; exact Coupled.pure ⟨rfl, rfl, o⟩
theorem seq_alike {β : Type} {p p' : Wire.Under T N F Λ α} {f f' : α → Wire.Under T N F Λ β} {u u'} {R : _ → _ → Prop}
    (a : Coupled R 1 0 (lawWith (both T N h F c) p u) (lawWith (both T N h F c) p' u')) {S : _ → _ → Prop}
    (b : ∀ r r', R r r' → Coupled S 1 0 (lawWith (both T N h F c) (f r.1) r.2) (lawWith (both T N h F c) (f' r'.1) r'.2)) :
    Coupled S 1 0 (lawWith (both T N h F c) (p >>= f) u) (lawWith (both T N h F c) (p' >>= f') u') := by
  rw [lawWith_seq, lawWith_seq]; simpa using a.bind b
theorem via_alike {m m' : (x : Call Λ T N F) → Wire.Under T N F Λ _} (s : ∀ x, Good x → ∀ u u', Beside C u u' →
    Coupled (Went C) 1 0 (lawWith (both T N h F c) (m x) u) (lawWith (both T N h F c) (m' x) u')) {p : Wire.Under T N F Λ α}
    (g : Calm Good p) {u u'} (o : Beside C u u') :
    Coupled (Went C) 1 0 (lawWith (both T N h F c) (p.via m) u) (lawWith (both T N h F c) (p.via m') u') := by
  induction p generalizing u u' with
  | ret a => exact Coupled.pure ⟨rfl, o⟩
  | draw μ k ih => exact bind_same μ fun b _ => ih b (g b) o
  | ask x k ih => exact seq_alike (s x g.1 u u' o) fun r r' q => q.1 ▸ ih r.1 (g.2 _) q.2
theorem good_alike {p : Wire.Under T N F Λ α} (g : Calm Good p) {u u'} (o : Beside C u u') :
    Coupled (Went C) 1 0 (lawWith (both T N h F c) p u) (lawWith (both T N h F c) p u') := by
  induction p generalizing u u' with
  | ret a => exact Coupled.pure ⟨rfl, o⟩
  | draw μ k ih => exact bind_same μ fun b _ => ih b (g b) o
  | ask x k ih =>
    rw [Prog.ask_eq]
    exact seq_alike (R := Went C) (by rw [lawWith_call, lawWith_call]; exact both_alike x g.1 o) fun r r' q => q.1 ▸ ih r.1 (g.2 _) q.2
theorem Reads.good {p : Wire.Under T N F Λ α} (a : Reads p) : Calm Good p := by
  induction a with
  | ret => trivial
  | read _ _ ih => exact ⟨⟨trivial, nofun⟩, ih⟩
attribute [local irreducible] spread in
theorem dress_alike (k : Wire.Desk Λ) (x) (g : Good x) (u u') (o : Beside k.fallen u u') : Coupled (Went k.fallen) 1 0
    (lawWith (both T N h F c) (dress T N h F false k x) u) (lawWith (both T N h F c) (dress T N h F true k x) u') := by
  by_cases q : ∃ z, x = .inl (.inl (.change z))
  swap
  · have plain (b) : dress T N h F b k x = call x := by
      rcases x with ((_ | _ | _ | _ | _ | z) | _) | _ <;> first | exact (q ⟨z, rfl⟩).elim | rfl
    rw [plain, plain]; exact good_alike (Keygen.Links.Trim.Near.call g) o
  obtain ⟨z, rfl⟩ := q
  rw [dress, dress]
  refine seq_alike (with_left (good_alike (reads_spread k (· ≠ h) z.shares).good o) fun r m =>
    lawWith_leaves (leaves_spread k (· ≠ h) z.shares) u r m) ?_
  rintro ⟨v, t, l⟩ ⟨_, _, l'⟩ ⟨same, rfl, rfl, q⟩
  rw [Wire.solo', Wire.solo', lawWith_call, lawWith_call, law_left, law_left]
  exact ((change_alike (d := z) (d' := { z with shares := v }) rfl rfl same q).mono (fun _ _ m => ⟨m.1, rfl, m.2⟩) le_rfl le_rfl).map
theorem Alike.grow {u u' : Lone T N F} (a : Alike C u u') {D} (d : D ⊆ fallen T N F u.1.2.2.2.1) : Alike D u u' :=
  let ⟨g, q, b⟩ := a; ⟨g, q, b.log, d, b.state⟩
/-- The desk lists only parties that have fallen. -/
theorem fall_listed (k : Wire.Desk Λ) (j) {u u'} (o : Beside k.fallen u u') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Beside r.1.2.fallen r.2 r'.2) 1 0
      (lawWith (both T N h F c) (Wire.serving Λ T N h loads F e false (.inl (.fall j)) k) u)
      (lawWith (both T N h F c) (Wire.serving Λ T N h loads F e false (.inl (.fall j)) k) u') := by
  rw [Wire.serving]
  split_ifs with q
  · exact Coupled.pure ⟨rfl, o⟩
  have served : ∀ r ∈ (lawWith (both T N h F c) (Wire.solo' (Λ := Λ) T N F (.move (.corrupt j))) u).support,
      r.1.isSome → j ∈ fallen T N F r.2.2.1.2.2.2.1 := fun r m => by
    rw [Wire.solo', lawWith_call, law_left] at m
    obtain ⟨a, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact single_fall j _ a m'
  refine seq_alike (with_left (good_alike (good_solo (x := .move (.corrupt j)) (not_le.1 q)) o) served) ?_
  rintro ⟨_ | a, v⟩ ⟨_, v'⟩ ⟨fell, rfl, b⟩
  · exact Coupled.pure ⟨rfl, b⟩
  obtain ⟨g, -, ag⟩ := id b.2
  have b' : Beside (insert j k.fallen) v v' := ⟨b.1, b.2.grow (insert_subset (fell rfl) ag.within)⟩
  refine seq_alike (good_alike (good_solo (x := .point j) trivial) b') ?_
  rintro ⟨x, s⟩ ⟨_, s'⟩ ⟨rfl, d⟩
  refine seq_alike (good_alike (good_shows ..) d) ?_
  rintro ⟨_, s⟩ ⟨_, s'⟩ ⟨rfl, d⟩
  exact Coupled.pure ⟨rfl, d⟩
theorem via_fall (b) (k : Wire.Desk Λ) (j) : (Wire.serving Λ T N h loads F e false (.inl (.fall j)) k).via (dress T N h F b k) =
    Wire.serving Λ T N h loads F e false (.inl (.fall j)) k := by
  have same {β : Type} (p : Wire.Under T N F Λ β) : p.via call = p := by
    induction p with
    | ret => rfl
    | draw μ _ ih => exact congrArg (Prog.draw μ) (funext ih)
    | ask x _ ih => exact congrArg (Prog.ask x) (funext ih)
  let G : Call Λ T N F → Prop := fun | .inl (.inl (.change _)) => False | _ => True
  have calm : Calm G (Wire.serving Λ T N h loads F e false (.inl (.fall j)) k) := by
    refine calm_ite trivial (Keygen.Links.Trim.Near.seq (Keygen.Links.Trim.Near.call trivial) fun u => ?_)
    cases u
    · trivial
    refine Keygen.Links.Trim.Near.seq (Keygen.Links.Trim.Near.call trivial) fun _ => Keygen.Links.Trim.Near.seq ?_ fun _ => trivial
    unfold Wire.Desk.shows
    extract_lets d n u last middle
    have last' (x) : Calm G (last x) := calm_ite (Keygen.Links.Trim.Near.call trivial) trivial
    have middle' (x) : Calm G (middle x) :=
      calm_ite (Keygen.Links.Trim.Near.seq (Keygen.Links.Trim.Near.each fun _ => calm_ite (Keygen.Links.Trim.Near.call trivial) trivial) fun _ => last' ()) (last' ())
    refine calm_ite (Keygen.Links.Trim.Near.seq ?_ middle') (middle' ())
    split_ifs <;> exact Keygen.Links.Trim.Near.call trivial
  refine (calm.via (h' := call) fun x g => ?_).trans (same _)
  rcases x with ((_ | _ | _ | _ | _ | z) | _) | _ <;> first | rfl | exact g.elim
def Tied (u u' : Wire.Desk Λ × Notes Λ × Lone T N F) : Prop := u.1 = u'.1 ∧ Waits N u.1 ∧ Beside u.1.fallen u.2 u'.2
theorem layer_alike (lh : h.val < N) (x : Asked Λ T N F) (u u') (o : Tied u u') : Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Tied r.2 r'.2) 1 0
    (under (both T N h F c) (layer T N h loads F e y false) x u) (under (both T N h F c) (layer T N h loads F e y true) x u') := by
  obtain ⟨k, u⟩ := u
  obtain ⟨_, u'⟩ := u'
  obtain ⟨rfl, w, o⟩ := o
  refine Coupled.map (seq_alike (good_alike (good_before x k) o) fun r r' q => ?_)
  rw [lawWith_map, lawWith_map]
  have waits := lawWith_leaves (h := both T N h F c) (leaves_via (serving_waits (loads := loads) (e := e) (y := y) lh x w) (dress T N h F false k)) r.2
  by_cases f : ∃ j, x = .inl (.fall j)
  · obtain ⟨j, rfl⟩ := f
    rw [via_fall] at waits
    rw [via_fall, via_fall]
    refine ((with_left (fall_listed k j q.2) waits).mono ?_ le_rfl le_rfl).map
    rintro ⟨a, s⟩ ⟨_, s'⟩ ⟨m, rfl, d⟩
    exact .inr ⟨rfl, rfl, m.1, d⟩
  refine ((with_left (via_alike (dress_alike k) (good_serving x w) q.2) waits).mono ?_ le_rfl le_rfl).map
  rintro ⟨a, s⟩ ⟨_, s'⟩ ⟨m, rfl, d⟩
  exact .inr ⟨rfl, rfl, m.1, (m.2 fun j p => f ⟨j, p⟩).symm ▸ d⟩
end Spreading
open Common Spreading in
theorem spreads : Spreads := fun Λ T N h loads E F c A e y fit b _ => by
  have lh := fit.2.2.trans_le fit.1
  have w : Waits N (Wire.Desk.start Λ) := fun _ _ => rfl
  have one := (padded_serve (padded_layer (loads := loads) (e := e) (y := y) (h := h)) (A ()) (.start Λ)).value (h := h) (c := c)
    (φ := fun r l => verdict T N h F c r.1 r.2.fallen l) (plain_run lh _ w) (fun _ => none, (false, b), fun _ => none)
  unfold Spreading.value at one
  rw [mean_lawWith_serve, mean_lawWith_serve] at one
  refine one.trans_le ?_
  rw [worth, show priming T N loads F Λ h e y = layer T N h loads F e y true from funext₂ priming_eq]
  refine (Keygen.Whole.Mirror.run (Lost := fun _ => False) (fun _ _ => False.elim) (layer_alike lh) (A ())
    ⟨rfl, w, rfl, _, rfl, rfl, Finset.empty_subset _, fun _ _ => rfl⟩ _ _ (fun _ => Common.Channels.win_le_one ..) ?_).trans_eq
    (by rw [one_mul, add_zero])
  rintro r r' (q | ⟨a, b, -, d⟩)
  · exact q.elim
  · rw [← a, ← b]; exact verdict_alike d.2 ..
end Graupel.Adaptive.Keygen.RoundsBack.Prime
