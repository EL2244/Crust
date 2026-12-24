import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Bridge
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Others
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Own
import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Stores
/-! # The layer over the code of h, above a host below: all calls and whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide.Veil
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View Draw Padded Halves Public honest handed lead)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Graupel.Keygen.Links (Tools Seat Order Message Peer)
open Graupel.Keygen.Links.Trim (Near Calm)
open RoundsBack (Tapes sheets posed primed exacted)
open scoped ENNReal
open Back.Gather (Low low known)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {U : Back.Under T N F}
  {Pb : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {Y : Tapes} {P : Stand} {f₀ : Draw} {α β : Type}

/-- A coupling of two laws with no loss holds in both directions. -/
theorem flip {R : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) : Coupled (fun b a => R a b) 1 0 q p := fun G G' one le => by
  have a := c (fun a => 1 - min 1 (G' a)) (fun b => 1 - G b) (fun _ => tsub_le_self)
    fun a b r => tsub_le_tsub_left (le_min (one b) (le b a r)) _
  rw [one_mul, add_zero] at a ⊢
  have sum {γ : Type} (μ : PMF γ) (φ : γ → ℝ≥0∞) (u : ∀ x, φ x ≤ 1) : mean μ φ + mean μ (fun x => 1 - φ x) = 1 := by
    rw [← mean_add]; exact (congrArg _ (funext fun x => add_tsub_cancel_of_le (u x))).trans (mean_const μ 1)
  refine le_trans ?_ (mean_mono p fun x _ => min_le_right 1 (G' x))
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one q fun x => tsub_le_self (a := 1) (b := G x)))).1 ?_
  rw [sum q G one]
  exact (sum p _ fun _ => min_le_left ..).ge.trans (add_le_add_right a _)

/-! ## Changes of the relation -/
section
variable {k : Desk Λ} {g g' : Finset Party} {l l' : Option Tamper.Change} {x y : Party → Point} {L} {n m : Bool} {K} {z : Solo} {t t' : Notes Λ}
theorem tied_enter (o : Tied T N h f₀ P (k, g, l) (veiled h k x y L) (n, K, z, g', l') t) (pts : Points N h P k z x L)
    (S : Party → Prop) (u : Party → Keygen.Whole.Held) (waits : ∀ j, S j → (k.seats j).round = 21) 
    (hm : if S h then k.named = false ∧ m = true else m = k.named) :
    Tied T N h f₀ P (entered k m S u, g, l) (veiled h (entered k m S u) x y L)
      (m, K, if S h then { z with held := u h, round := 22 } else z, g', l') t := by
  have s := o.sync; have w := o.order; have G := o.games
  dsimp only at s w
  have onto {j} (a : S j) : (entered k m S u).seats j = { k.seats j with held := u j, round := 22 } := if_pos a
  have off {j} (a : ¬ S j) : (entered k m S u).seats j = k.seats j := if_neg a
  have field {β : Type} (f : Seat Λ → β) (e : ∀ a v, f { a with held := v, round := 22 } = f a) (j) :
      f ((entered k m S u).seats j) = f (k.seats j) := by
    by_cases a : S j
    · rw [onto a, e]
    · rw [off a]
  have late {j} (a : 23 ≤ ((entered k m S u).seats j).round) : ¬ S j := fun b => by rw [onto b] at a; simp at a
  have none {j} (a : S j) (ι) : k.said j ι = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by
    have := w.range j ι v e; have := waits j a; omega
  have fixed : let z' : Solo := if S h then { z with held := u h, round := 22 } else z
      z'.given = z.given ∧ z'.draw = z.draw ∧ z'.lift = z.lift ∧ z'.sent = z.sent ∧ z'.changed = z.changed := by
    dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := fixed
  have unnamed (q : m = false) : ¬ S h ∧ k.named = false := by
    by_cases a : S h
    · rw [if_pos a] at hm; rw [hm.2] at q; cases q
    · rw [if_neg a] at hm; exact ⟨a, hm ▸ q⟩
  refine ⟨o.safe, o.fallen, rfl, o.record, ⟨fun j => (field (·.me) (fun _ _ => rfl) j).trans (w.me j),
      fun q => by rw [off (unnamed q).1]; exact w.waits (unnamed q).2, fun j ι v e => ?_, fun j a b => ?_, fun j e => ?_, fun j hj e => ?_,
      w.dealt, w.out, w.later⟩,
    ⟨x, y, L, rfl, fun j a b => ?_, pts.late, fun j v e => ?_, fun j a b => (field (·.points) (fun _ _ => rfl) j).trans (pts.other j a b),
      fun a b => ?_, fun a => f1.trans (pts.before a), fun a j b => (pts.after a j b).trans (congrFun f1 j).symm⟩,
    ⟨f2.trans s.draw, ?_, f3.trans s.lift, fun q => by rw [off (unnamed q).1, f4]; exact s.fresh (unnamed q).2, f5.trans s.changed, fun e => ?_, fun e => ?_,
      fun a b => ?_, fun a b => ?_, fun v e => (congrFun f4 28).trans (s.list v e), fun v e => ?_,
      fun q => ⟨f1.trans ((s.poly q).1.trans (congrArg _ f1.symm)), (field (·.draw) (fun _ _ => rfl) h).trans (s.poly q).2⟩⟩, G.log, G.after⟩
  · rw [off fun a => nomatch (none a ι).symm.trans e]; exact w.range j ι v e
  · have q := late a; rw [off q] at a b ⊢; exact w.now j a b
  · have q := late (j := j) (e.ge.trans' (by omega)); rw [off q] at e; exact w.stored j e
  · have q := late (j := j) (e.ge.trans' (by omega)); rw [field (·.vow) (fun _ _ => rfl) h]; rw [off q] at e ⊢; exact w.listed j hj e
  · by_cases q : S j
    · exact pts.early j (by rw [waits j q]; omega) (by rw [waits j q]; omega)
    · rw [off q] at a b; exact pts.early j a b
  · have q : ¬ S j := fun q => by rw [pts.early j (by rw [waits j q]; omega) (by rw [waits j q]; omega)] at e; cases e
    rw [off q, f1]; exact pts.got j v e
  · have q := late (j := h) (b.trans' (by omega)); rw [off q] at b ⊢; rw [f1]; exact pts.own a b
  · by_cases q : S h
    · rw [onto q, if_pos q]
    · rw [off q, if_neg q]; exact s.held
  · have q := late e.ge; rw [off q] at e ⊢; exact s.masks e
  · have q := late (j := h) (e.trans' (by omega)); rw [off q] at e ⊢; exact s.errors e
  · by_cases q : S h
    · rw [onto q, if_pos q]
    · rw [off q] at a b ⊢; rw [if_neg q]; exact s.round a b
  · by_cases q : S h
    · rw [if_pos q] at hm
      rw [onto q, if_pos q]
      show ((z.sent 22).getD .start) = (k.seats h).view
      rw [(s.fresh hm.1).1, (s.fresh hm.1).2]; rfl
    · rw [off q] at a b ⊢; rw [if_neg q]; exact s.view a b
  · have q : ¬ S h := fun a => nomatch (none a 31).symm.trans e
    rw [off q, if_neg q]; exact s.last v e
theorem written {W} {α : Type} {p : Base Λ α} (hp : Calm (Writes W) p) (t : Low U × Notes Λ) :
    ∀ r ∈ (lawWith (tables U Pb) p t).support, ∀ z, ¬ W z → r.2.2 z = t.2 z := by
  induction p generalizing t with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) t r hb
  | ask x f ih =>
    intro r hr z hz
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | (_ | ⟨z', v⟩ | _ | _) <;> try exact hp.1.elim
    simp only [tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
    rw [ih y.1 (hp.2 _) y.2 r hb z hz, hy]
    exact update_of_ne (f := t.2) (fun a : z = z' => hz (by rw [a]; exact hp.1)) _
theorem Tied.cells {a k u} (o : Tied T N h f₀ P a k u t) (same : ∀ z, t' (.inl z) = t (.inl z)) : Tied T N h f₀ P a k u t' :=
  { o with sync := { o.sync with last := fun y q => ⟨(o.sync.last y q).1, (o.sync.last y q).2.1, (same _).trans (o.sync.last y q).2.2⟩ } }
/-- The relation reads no draw of another party. -/
theorem tied_draw (o : Tied T N h f₀ P (k, g, l) (veiled h k x y L) (n, K, z, g', l') t) (pts : Points N h P k z x L) {i : Party} (ne : i ≠ h)
    (f : Draw) : let k₁ : Desk Λ := { k with seats := update k.seats i { k.seats i with draw := f } }
    Tied T N h f₀ P (k₁, g, l) (veiled h k₁ x y L) (n, K, z, g', l') t := by
  intro k₁
  have field {γ : Type} (φ : Seat Λ → γ) (s : φ { k.seats i with draw := f } = φ (k.seats i)) (j) : φ (k₁.seats j) = φ (k.seats j) := by
    by_cases q : j = i
    · rw [q, show k₁.seats i = _ from update_self ..]; exact s
    · exact congrArg φ (update_of_ne q ..)
  have own : k₁.seats h = k.seats h := update_of_ne ne.symm ..
  have r := field (·.round) rfl; have w := o.order; have s := o.sync
  dsimp only at w s r
  refine ⟨o.safe, o.fallen, o.named, o.record, ⟨fun j => (field (·.me) rfl j).trans (w.me j), own ▸ w.waits, fun j => r j ▸ w.range j,
    fun j => by rw [r j, field (·.hist) rfl j, field (·.view) rfl j]; exact w.now j, fun j => r j ▸ w.stored j,
    fun j hj => by rw [r j, field (·.vows) rfl j, own]; exact w.listed j hj, w.dealt, w.out, w.later⟩,
    ⟨x, y, L, rfl, fun j => r j ▸ pts.early j, pts.late, fun j => by rw [r j, field (·.points) rfl j, field (·.view) rfl j]; exact pts.got j,
      fun j => field (·.points) rfl j ▸ pts.other j, own ▸ pts.own, pts.before, pts.after⟩,
    ⟨s.draw, own ▸ s.held, s.lift, own ▸ s.fresh, s.changed, own ▸ s.masks, own ▸ s.errors, own ▸ s.round, own ▸ s.view, s.list,
      own ▸ s.last, own ▸ s.poly⟩, o.games.log, o.games.after⟩
end

/-! ## The relation between the two hosts -/
variable (T N h f₀ P U) in
def Rel (u : (Desk Λ × Back.Lone) × Notes Λ × Low U) (v : Desk Λ × Notes Λ × Low U) : Prop :=
  u.2 = v.2 ∧ Tied T N h f₀ P (v.1, v.1.fallen, none) u.1.1 (u.1.2.1, 0, u.1.2.2.1, u.1.2.2.2, none) v.2.1
theorem Tied.rel {a : Mid Λ} {k u n} (o : Tied T N h f₀ P a k u n) :
    Tied T N h f₀ P (a.1, a.1.fallen, none) k (u.1, 0, u.2.2.1, u.2.2.2.1, none) n :=
  { o with fallen := rfl, record := rfl, games := ⟨o.games.log.trans o.fallen.symm, o.games.after⟩ }
theorem post_tied {a : Mid Λ} {k u n} (o : Tied T N h f₀ P a k u n) (i) (m : Option Message) :
    (post T h Y i (m, k)).1 = (post T h Y i (m, a.1)).1 ∧
      Tied T N h f₀ P ((post T h Y i (m, a.1)).2, a.2) (post T h Y i (m, k)).2 u n := by
  obtain ⟨x, y, L, rfl, pts⟩ := o.cover
  obtain ⟨k, g, l⟩ := a
  obtain ⟨n', K, z, g', l'⟩ := u
  rcases m with _ | m
  · exact ⟨rfl, o⟩
  by_cases q : i = h
  · simp only [post, if_pos q]; exact ⟨trivial, o⟩
  have seat : (veiled h k x y L).seats i = { k.seats i with points := x i } := if_neg q
  have go (f : Draw) : Tied T N h f₀ P ({ k with seats := update k.seats i { k.seats i with draw := f } }, g, l)
      { veiled h k x y L with seats := update (veiled h k x y L).seats i { k.seats i with points := x i, draw := f } } (n', K, z, g', l') n := by
    have := tied_draw o pts q f
    dsimp only at this
    rwa [show veiled h { k with seats := update k.seats i { k.seats i with draw := f } } x y L = { veiled h k x y L with
      seats := update (veiled h k x y L).seats i { k.seats i with points := x i, draw := f } } from by
        rw [show ({ k.seats i with points := x i, draw := f } : Seat Λ) = veil h i { k.seats i with draw := f } (x i) from (if_neg q).symm,
          veiled_update, update_eq_self]; rfl] at this
  simp only [post, if_neg q, seat, exacted]
  split_ifs
  exacts [⟨rfl, go _⟩, ⟨rfl, go _⟩, ⟨rfl, go _⟩, ⟨rfl, go _⟩]
abbrev Step (x : RoundsBack.Asked Λ T N F) (u : (Desk Λ × Back.Lone) × Notes Λ × Low U) (v : Desk Λ × Notes Λ × Low U) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Rel T N h U P (Y h).1 r.2 r'.2) 1 0 (under (sheets U) (posed h loads Pb d b o e Y) x u)
    (under (sheets U) (RoundsBack.middle h loads Pb d b o e Y P) x v)
theorem law_flush (c) (n : Notes Λ) (l : Low U) : ∀ r ∈ (lawWith (sheets U) (flush T N F c) (n, l)).support, r.2.1 = n := fun r hr => by
  rcases c with _ | c
  · rw [show r = _ from mem_lawWith_pure.1 hr]
  · rw [flush, Option.elim_some, law_lower] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rfl
theorem step_order (hU : RoundsBack.Retains U) (zero : o.2.2.2 = 0) (fit : Plays.Fit T N h) (keep : P.keep) (point : P.point = none)
    (i r) {u v} (rel : Rel (Λ := Λ) T N h U P (Y h).1 u v) :
    Step (loads := loads) (Pb := Pb) (d := d) (b := b) (o := o) (e := e) (P := P) (Y := Y) (h := h) (.inl (.order i r)) u v := by
  obtain ⟨⟨k', n, z, C⟩, _⟩ := u
  obtain ⟨k, t, l⟩ := v
  obtain ⟨rfl, tied⟩ := rel
  obtain ⟨x, y, L, rfl, pts⟩ := tied.cover
  dsimp only at tied pts
  have same : (primed Y (veiled h k x y L) i r : Base Λ _) = primed Y k i r := by
    unfold primed; rw [veiled_seats, veil_round, veil_hist]
  unfold Step under
  dsimp only
  rw [posed_eq, middle_eq k i r (veiled h k x y L), same]
  refine Coupled.map ?_
  rw [lawWith_seq, lawWith_seq, law_up, law_up, PMF.bind_map, PMF.bind_map]
  refine bind_same _ fun w hw => ?_
  have calm : Calm (Writes (·.isRight)) (if i ∈ honest N k.fallen ∧ i ≠ h then primed Y k i r else pure () : Base Λ _) := by
    refine calm_ite ?_ trivial
    unfold primed; split
    exacts [calm_ite ⟨rfl, fun _ => trivial⟩ trivial, calm_ite ⟨rfl, fun _ => trivial⟩ trivial, trivial]
  have tied' := tied.cells (t' := w.2.2) fun z => written calm _ w hw _ nofun
  have all : Keeps T N h loads F (Y h).1 e P (fun _ => True) i r := fun U Pb d b o a k u t hU zero tied _ => by
    by_cases q : (a.1.seats i).round = 31
    · exact stores Λ T N h loads E F (Y h).1 e P fit keep point i r U Pb d b o a k u t hU zero tied q
    by_cases m : i = h
    · subst m; exact own Λ T N i loads E F (Y i).1 e P fit keep point r U Pb d b o a k u t hU zero tied q
    · exact others Λ T N h loads E F (Y h).1 e P fit keep point i r m U Pb d b o a k u t hU zero tied q
  have core := all U Pb d b o _ _ _ w.2 hU zero tied' trivial
  dsimp only [comp_apply]
  rw [lawWith_seq, lawWith_seq, law_up, law_up, PMF.bind_map, PMF.bind_map]
  refine ((flip core).bind (k₂ := 1) (ε₂ := 0) fun s s' a => ?_).mono (fun _ _ => id) (by simp) (by simp)
  obtain ⟨e₁, e₂, done⟩ := a
  dsimp only [comp_apply]
  rw [lawWith_map, lawWith_map, ← e₂, show s.1.2.2.2.2.2 = s'.1.2.2.2 from done.record]
  refine map_same _ fun c hc => ?_
  have := post_tied (Y := Y) done i s'.1.1
  rw [show s.1.1 = (s'.1.1, s.1.1.2) from Prod.ext e₁.symm rfl]
  refine ⟨this.1, rfl, ?_⟩
  dsimp only
  rw [law_flush _ _ _ c hc]
  exact this.2.rel
theorem step_fall (j) {u v} (rel : Rel (Λ := Λ) T N h U P (Y h).1 u v) (fell : U.fallen v.2.2.2 = v.1.fallen) :
    Step (loads := loads) (Pb := Pb) (d := d) (b := b) (o := o) (e := e) (P := P) (Y := Y) (h := h) (.inl (.fall j)) u v := by
  obtain ⟨⟨k', n, z, C⟩, _⟩ := u
  obtain ⟨k, t, l⟩ := v
  obtain ⟨rfl, tied⟩ := rel
  obtain ⟨x, y, L, rfl, pts⟩ := tied.cover
  dsimp only at tied pts fell
  obtain rfl : C = k.fallen := tied.games.log
  unfold Step under
  dsimp only
  rw [posed_lone, priming_other _ (by rintro _ _ ⟨⟩), serving, RoundsBack.middle]
  dsimp only
  refine Coupled.map ?_
  by_cases lt : N ≤ j.val
  · rw [if_pos lt, if_pos (.inl lt)]; exact Coupled.pure ⟨rfl, rfl, tied⟩
  have first : (naming h (veiled h k x y L) (.inl (.inl (.move (.corrupt j))))).serve (lone h Pb d b o) (n, z, k.fallen) = RoundsBack.lower N
      (if j = h then pure (none, n, z, k.fallen) else (·.elim (none, n, z, k.fallen) fun u =>
        (some (if z.changed then u else blank T N j), n, z, insert j k.fallen)) <$> pass T N F (.corrupt j)) := serve_call ..
  rw [if_neg lt, via_bind, serve_seq, solo', via_call, first]
  by_cases m : j = h
  · rw [if_pos m, if_pos (Or.inr m)]; exact Coupled.pure ⟨rfl, rfl, tied⟩
  rw [if_neg m, if_neg (not_or.2 ⟨lt, m⟩), RoundsBack.lower, via_map, bind_map_left, _root_.map_bind, lawWith_seq, lawWith_seq]
  refine bind_same _ fun g hg => ?_
  rw [← RoundsBack.lower, law_lower, Back.Gather.law_pass, PMF.map_comp] at hg
  obtain ⟨⟨_ | u, l'⟩, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hg
  · exact Coupled.pure ⟨rfl, rfl, tied⟩
  have new : j ∉ k.fallen := fell ▸ ((U.falls j _ _ hu).1.1 rfl).1
  have hj : j ∈ honest N k.fallen := mem_honest.2 ⟨not_le.1 lt, new⟩
  have s := tied.sync; have w := tied.order
  dsimp only at s w pts
  have point : z.point j = z.given j := by rw [Solo.point, s.lift]; exact add_zero _
  have seat : ({ (veiled h k x y L).seats j with points := ((veiled h k x y L).seats j).points + (L j).elim 0 (z.given j - ·) } : Seat Λ) =
      k.seats j := by
    have : x j + (L j).elim 0 (z.given j - ·) = (k.seats j).points := by
      rcases q : L j with _ | y
      exacts [(add_zero _).trans (pts.other j m q).symm, ((pts.got j y q).2.2.1 new).symm]
    rw [veiled_seats, veil_points, this, veil, if_neg m]
  have kept (q : k.handle.isSome) : (if z.changed then u else blank T N j) = u := if_pos (s.changed.trans q)
  have second : (naming h (veiled h k x y L) (.inl (.inl (.point j)))).serve (lone (Λ := Λ) (F := F) h Pb d b o) (n, z, insert j k.fallen) =
      pure (some (z.given j), n, z, insert j k.fallen) := (serve_call ..).trans (by
    show RoundsBack.lower N (Back.alone T N h F Pb d.made b d.whole o (Back.totalOf d) (.inl (.point j)) (n, z, insert j k.fallen)) = _
    rw [Back.alone, if_pos (mem_insert_self ..), point]; rfl)
  have still (p : Base Λ Unit) (q : Calm (Writes fun _ => True) p) : (p.via (lift (toSolo T N F))).via (naming h (veiled h k x y L)) =
      p.via (lift (toSolo T N F)) := by
    rw [via_via]; exact congrArg p.via (funext fun z => by rcases z with (z | z) | z <;> exact via_call ..)
  have calm (k : Desk Λ) (x y K) : Calm (Writes (·.isRight)) (k.shows T N h e j x y K : Base Λ _) := by
    have one (z v) (a : z.isRight) : Calm (Writes (·.isRight)) (note (.write z v) : Base Λ _) := ⟨a, fun _ => trivial⟩
    rw [shows_eq]
    exact Near.seq (calm_ite (calm_ite (one _ _ rfl) (one _ _ rfl)) trivial) fun _ => Near.seq
      (calm_ite (Near.each fun i => calm_ite (one _ _ rfl) trivial) trivial) fun _ => calm_ite (one _ _ rfl) trivial
  dsimp only [comp_apply, Option.elim_some]
  rw [via_bind, serve_seq, solo', via_call, second, pure_bind]
  dsimp only [Option.getD_some]
  rw [via_bind, serve_seq, ← shows_via (toSolo T N F), still _ (calm_mono (calm ..) fun z a => by
      rcases z with _ | (_ | _ | _ | _) <;> first | trivial | exact a.elim), lone_lift, ← shows_via (relay T N F Pb), ← up,
    shows_veiled (x := k.vault.given j) (y := (trim N u.1).secrets.share) (K := (trim N u.1).secrets.keys)
      (fun q => (pts.after q j ⟨not_le.1 lt, m⟩).symm) (fun q _ _ _ => by rw [kept q]) (fun q => by rw [kept (w.stored j q).2]; exact ⟨rfl, rfl⟩),
    bind_map_left, _root_.map_bind, lawWith_seq, lawWith_seq]
  refine bind_same _ fun r hr => Coupled.pure ⟨congrArg some (Prod.ext seat ?_), rfl, ?_⟩
  · show (if ((veiled h k x y L).seats j).round = 32 then _ else _) = _
    rw [veiled_seats, veil_round]
    exact ite_congr rfl (fun q => by rw [kept (w.stored j q).2]) fun _ => rfl
  rw [law_up] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have tied' := tied.cells (t' := r'.2.2) fun z => written (calm ..) _ r' hr' _ nofun
  have sub {i} (hi : i ∈ honest N (insert j k.fallen)) : i ∈ honest N k.fallen := by
    rw [mem_honest, mem_insert, not_or] at hi
    exact mem_honest.2 ⟨hi.1, hi.2.2⟩
  refine ⟨fun q => (mem_insert.1 q).elim (fun q => m q.symm) tied.safe, rfl, tied.named, rfl,
    { w with listed := fun i hi => w.listed i (sub hi), out := fun i => (w.out i).trans (subset_insert ..) },
    ⟨update x j (k.seats j).points, y, L, ?_, pts.early, pts.late, fun i y q => ?_, fun i ne q => ?_, pts.own, pts.before, pts.after⟩,
    { tied'.sync with }, rfl, fun g q i hi => tied.games.after g q i (sub hi)⟩
  · refine congrArg (fun s => ({ veiled h k x y L with fallen := insert j k.fallen, seats := s } : Desk Λ)) ?_
    refine (congrArg (update _ j) (seat.trans (show _ = veil h j (k.seats j) (k.seats j).points by rw [veil, if_neg m]))).trans ?_
    rw [veiled_update, update_eq_self]
  · obtain ⟨a1, a2, a3, a4⟩ := pts.got i y q
    refine ⟨a1, a2, fun u => ?_, a4⟩
    rw [update_of_ne fun v : i = j => u (mem_insert.2 (.inl v))]
    exact a3 fun v => u (mem_insert_of_mem v)
  · by_cases v : i = j
    · rw [v, update_self]
    · rw [update_of_ne v]; exact pts.other i ne q
end Graupel.Adaptive.Keygen.Wire.Hide.Veil
