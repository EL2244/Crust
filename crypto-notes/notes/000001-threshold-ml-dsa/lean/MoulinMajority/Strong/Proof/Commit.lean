import MoulinMajority.Strong.Proof.Ghost
/-! # The link at a commitment -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open Moulin.IdealSigner.Released (draws mean_draws_cons mean_draws_at mean_draws_show draws_update)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first

/-! ## The first passing value of a list -/
variable (g : Bytes → Out)
def ball (o : Out) : Chal := sampleInBall (g (take 48 o))
def lead (o : Fin 16 → Out) : Option (Fin 16) := first (balls g o)
def pickIn (r : Row) (A : Mat) (wt : Digits) (o : Fin 16 → Out) : Option Pick :=
  (lead g o).map fun i => ⟨least r A wt i, take 48 (o i), ball g (o i)⟩
theorem lead_passes (o i) (h : lead g o = some i) : Passes' g (o i) := by
  unfold lead first at h
  exact of_decide_eq_true (List.find?_some (p := fun j => decide (Filter (balls g o j))) h)
theorem find_keep {α : Type} {p q : α → Bool} {a : α} (yes : q a) (same : ∀ b ≠ a, q b = p b) :
    ∀ l : List α, l.find? p = some a → l.find? q = some a
  | b :: l, h => by
    by_cases e : b = a
    · rw [e, List.find?_cons_of_pos yes]
    · have n : ¬ p b = true := fun c => e (Option.some.inj ((List.find?_cons_of_pos c).symm.trans h))
      rw [List.find?_cons_of_neg (same b e ▸ n)]
      exact find_keep yes same l ((List.find?_cons_of_neg n).symm.trans h)
theorem lead_keeps (o i x) (h : lead g o = some i) (e : Passes' g x) : lead g (update o i x) = some i := by
  unfold lead first at h ⊢
  refine find_keep (p := fun j => decide (Filter (balls g o j))) (decide_eq_true ?_) (fun b ne => ?_) (List.finRange 16) h
  · simp only [balls, update_self]; exact e
  · exact decide_eq_decide.2 (by simp only [balls, update_of_ne ne])
theorem pickAt_eq {g' : Bytes → Out} {set : Cover} (h : ∀ o : Out, rd g' set (take 48 o) = g (take 48 o)) (r A wt o) :
    pickAt g' r A set wt o = pickIn g r A wt o := by
  simp only [pickAt, h]; rfl

/-! ## The chances at one commitment -/
variable {g} {k : Moulin.Proof.Class} {A : Mat} (G : Chain.Good k A) (T : W) (τ : Attempt)
  (E : Option (Out × Chal) → Drawn → (Fin 16 → Out) → ℝ≥0∞)
/-- The draws of the first simulator: the 16 values, then the response and the commitment. -/
def early (g : Bytes → Out) (r : Row) (A : Mat) (T : W) (τ : Attempt) : PMF ((Fin 16 → Out) × Drawn) :=
  (unif (Fin 16 → Out)).bind fun o => (spread r A T τ ((lead g o).map fun i => ball g (o i))).map (o, ·)
include G
theorem early_le (ψ : W → (Fin 16 → Out) → ℝ≥0∞) : mean (early g k.row A T τ) (fun u => ψ u.2.2 u.1) ≤
    .ofReal swapped * mean (unif W) fun w => mean (unif (Fin 16 → Out)) (ψ w) := by
  simp only [early, mean_bind, mean_map]
  rw [mean_comm (unif W), ← mean_mul]
  exact mean_mono _ fun o _ => spread_le G T τ _ (ψ · o)
theorem armed_le (idle : ∀ x z o, lead g o = none → E x z o = E none (0, z.2) o) :
    mean (early g k.row A T τ) (fun u => mean (passing g) fun x =>
      (lead g u.1).elim (E none u.2 u.1) fun i => E (some (u.1 i, ball g (u.1 i))) u.2 (update u.1 i x)) ≤
    .ofReal swapped * mean (passing g) fun x => mean (spread k.row A T τ (some (ball g x))) fun z =>
      mean (unif (Fin 16 → Out)) (E (some (x, ball g x)) z) := by
  let ψ (x : Out) (o : Fin 16 → Out) := mean (spread k.row A T τ (some (ball g x))) fun z => E (some (x, ball g x)) z o
  have split : mean (early g k.row A T τ) (fun u => mean (passing g) fun x =>
      (lead g u.1).elim (E none u.2 u.1) fun i => E (some (u.1 i, ball g (u.1 i))) u.2 (update u.1 i x)) ≤
      mean (unif (Fin 16 → Out)) fun o => mean (passing g) (fun x => (lead g o).elim 0 fun i => ψ (o i) (update o i x)) +
        mean (passing g) fun x => (lead g o).elim (.ofReal swapped * ψ x o) fun _ => 0 := by
    simp only [early, mean_bind, mean_map]
    refine mean_mono _ fun o _ => ?_
    rcases e : lead g o with _ | i
    · simp only [Option.elim, Option.map, mean_const, zero_add]
      refine le_mean _ fun x _ => ?_
      simp only [ψ, idle _ _ o e]
      refine le_trans (le_of_eq ?_) (le_spread G T τ _ fun w => E none (0, w) o)
      simp only [spread, Option.elim, mean_bind, mean_map, mean_const]
    · simp only [Option.elim, Option.map, mean_const, add_zero]
      exact (mean_comm ..).le
  refine split.trans ?_
  rw [mean_add, passing, trade _ _ (lead_passes g) (lead_keeps g), mean_comm (unif (Fin 16 → Out)), ← mean_add, ← mean_mul]
  refine mean_mono _ fun x _ => ?_
  rw [← mean_add, mean_comm (spread ..), ← mean_mul]
  refine mean_mono _ fun o _ => ?_
  cases lead g o
  · exact (zero_add _).le
  · exact (add_zero _).trans_le (le_mul_of_one_le_left' one_le)
omit G

/-! ## The owner of the picked point -/
section
variable {own : Owner} {pts : Fin 16 → Bytes} {a : Slot} {V : Verdicts} {S : Cover} {x : Hidden} (new : ∀ y, own y ≠ some a)
  (held : ∀ y b, own y = some b → S y ≠ none) (inj : Injective pts) (free : ∀ i, S (pts i) = none) (o : Fin 16 → Out)
def owning (own : Owner) (pts : Fin 16 → Bytes) (a : Slot) (p : Option (Fin 16)) : Owner := p.elim own fun i => update own (pts i) (some a)
include new held inj free
theorem layers_owning (p : Option (Fin 16)) : upper (owning own pts a p) (update V a x) (S.put pts o) =
      (p.elim (upper own V S) fun i => if x.2.1 then update (upper own V S) (pts i) (some (o i)) else upper own V S) ∧
    under (owning own pts a p) (update V a x) (S.put pts o) =
      (under own V S).put pts (p.elim o fun i => if x.2.1 then update o i x.2.2 else o) := by
  have un (i) : own (pts i) = none := by
    rcases e : own (pts i) with _ | b
    exacts [rfl, (held _ b e (free i)).elim]
  have old (y) (h : ∀ i, pts i ≠ y) : upper own (update V a x) (S.put pts o) y = upper own V S y ∧
      under own (update V a x) (S.put pts o) y = under own V S y := by
    simp only [upper, under, put_off h]
    rcases e : own y with _ | b
    · exact ⟨rfl, rfl⟩
    · simp only [Option.elim, update_of_ne fun c : b = a => new y (c ▸ e), and_self]
  constructor <;> funext y <;> by_cases h : ∃ i, pts i = y
  · obtain ⟨i, rfl⟩ := h
    rcases p with _ | j
    · simp only [owning, upper, un, Option.elim]
    · by_cases c : i = j
      · subst c; cases b : x.2.1 <;> simp [owning, upper, un, b, put_at inj]
      · have := inj.ne c
        cases b : x.2.1 <;> simp [owning, upper, un, update_of_ne this]
  · have off : ∀ i, pts i ≠ y := not_exists.1 h
    rcases p with _ | j
    · exact (old y off).1
    · rw [show upper _ _ _ y = upper own (update V a x) (S.put pts o) y by simp only [upper, owning, Option.elim, update_of_ne (off j).symm],
        (old y off).1]
      cases b : x.2.1 <;> simp [update_of_ne (off j).symm]
  · obtain ⟨i, rfl⟩ := h
    rw [put_at inj]
    rcases p with _ | j
    · simp only [owning, under, un, Option.elim, put_at inj]
    · by_cases c : i = j
      · subst c; cases b : x.2.1 <;> simp [owning, under, b, put_at inj]
      · have := inj.ne c
        cases b : x.2.1 <;> simp [owning, under, un, update_of_ne this, update_of_ne c, put_at inj]
  · have off : ∀ i, pts i ≠ y := not_exists.1 h
    rw [put_off off]
    rcases p with _ | j
    · exact (old y off).2
    · rw [← (old y off).2]; simp only [under, owning, Option.elim, update_of_ne (off j).symm]
end
theorem put_ne {S : Cover} {pts : Fin 16 → Bytes} {o y} (h : S.put pts o y ≠ none) : S y ≠ none ∨ ∃ i, pts i = y :=
  by_contra fun c => h ((put_off (fun i e => c (.inr ⟨i, e⟩)) o).trans (not_not.1 fun e => c (.inl e)))
theorem factor_le (C : Caps) (n) : factor C n ≤ factor C 0 :=
  mul_le_mul_right (pow_le_pow_right₀ one_le (Nat.sub_le ..)) _

theorem point_least (r A mu wt i) : point A mu wt (least r A wt i) = points r A mu wt i := rfl
theorem joint_passes {r y x} (h : Passes' g y) (hx : x ∈ (joint g r).support) : Passes' g x.2.2 := by
  obtain ⟨v, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨b, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  rw [passing, given, dif_pos ⟨y, h, by simp⟩, PMF.mem_support_filter_iff] at ho
  exact ho.1
theorem ahead_eq {g' : Bytes → Out} {pk m U mu} (e : muOf g' pk m U = mu) (h : ∀ o : Out, rd g' U (take 48 o) = g (take 48 o)) (r F) :
    mean (fixed g' (ahead r pk m U)) F = mean (unif Moulin.Fp) fun v => mean (coin (rate r v)) fun b =>
      if b then mean (fixed g (seek (fun _ => none) 4096)) fun o => F (mu, v, b, o) else F (mu, v, b, none) := by
  rw [mean_ahead, e]
  simp only [seek_congr (g := g') (set := U) (g' := g) (set' := fun _ => none) h]
attribute [local irreducible] points point seek spread enc'

variable (C : Caps) (g)
theorem steps_commit (no k m Wq) : Steps C g (.use (.commit no k m Wq)) := fun F F' one one' _ H j I => by
  have refused (h : j.s.named = none ∨ opening C j.s.tries no k = none) (l : mean (fixed g (bookHost C (.use (.commit no k m Wq)) j.left)) F =
      F (none, j.left)) : mean (fixed g (bookHost C (.use (.commit no k m Wq)) j.left)) F ≤ factor C j.s.tries.mus.length *
      mean j.right (fun t => mean (mid C g true (.use (.commit no k m Wq)) t) F') + slack C g j.s.tries.mus.length := by
    have z (V) : mid C g true (.use (.commit no k m Wq)) (j.at V) = .pure (none, j.at V) :=
      mid_refused C g true (s := (j.at V).1) (h.imp_right fun h => (zero_opening C).trans h) ..
    rw [l, mean_right]
    simp only [z, mean_pure]
    exact (H none j I).trans_eq (by rw [mean_right])
  rcases hn : j.s.named with _ | n
  · exact refused (.inl hn) (by rw [mean_book]; simp only [reply, hn, fixed_pure, mean_pure]; rfl)
  rcases h : opening C j.s.tries no k with _ | τ
  · exact refused (.inr h) (by rw [mean_book, mean_reply g _ hn, old_commit, h]; rfl)
  clear refused
  obtain ⟨ha, hs, room⟩ := opening_some h
  have G := I.good n hn
  have out : (no, k) ∉ j.l := fun c => by have := (I.held hn ha · |>.2); obtain ⟨_, _, x, hx, f⟩ := I.inside _ c; rw [Option.some.inj (hx.symm.trans ha), hs] at f; exact f
  have new (y) : j.own y ≠ some (no, k) := fun e => out (I.owned y _ e).1
  have held (y b) (e : j.own y = some b) := (I.owned y b e).2.2
  have short (o : Out) : rd g j.s.set (take 48 o) = g (take 48 o) := by rw [rd, I.short]; rfl
  set mu := muOf g (j.s.pk n.2) m j.s.set with hmu
  let pts (w : W) := points n.1.row j.s.A mu (enc' 14 (w + Wq))
  have inj (w) : Injective (pts w) := Chain.Dither.points_injective G.2 _ _ _
  let Free (w : W) := ∀ i, j.s.set (pts w i) = none
  let ν := early g n.1.row j.s.A j.s.T τ
  let j' (u : (Fin 16 → Out) × Drawn) : Ghost :=
    ⟨{ j.s with
        tries := opened j.s.tries no k { τ with y := u.2.1, stage := .opened mu u.2.2 (pickIn g n.1.row j.s.A (enc' 14 (u.2.2 + Wq)) u.1) } mu
        set := j.s.set.put (pts u.2.2) u.1 },
      { j.B with opened := update j.B.opened (no, k) ((lead g u.1).map (pts u.2.2)) }, (no, k) :: j.l,
      update j.law (no, k) (joint g n.1.row), owning j.own (pts u.2.2) (no, k) (lead g u.1)⟩
  let R (V : Verdicts) (a : Ahead) (z : Drawn) (o : Fin 16 → Out) (p : Option Pick) :=
    let y := after (j.at V).1 (closed j.s.A (zero V j.s.tries) no k τ Wq (upper j.own V j.s.set) a z p)
    F' (y.1, y.2, j.s.tries.mus.length + 1, (under j.own V j.s.set).put (pts z.2) o)
  let E (V v b x) (z : Drawn) (o) := if Free z.2 then R V (mu, v, b, x) z o (pickIn g n.1.row j.s.A (enc' 14 (z.2 + Wq)) o) else 0
  let K (V v b) (x : Option (Out × Chal)) := mean (spread n.1.row j.s.A j.s.T τ (x.map (·.2))) fun z => mean (unif (Fin 16 → Out)) fun o =>
    R V (mu, v, b, x) z o (pickOf (rd g ((under j.own V j.s.set).put (pts z.2) o)) n.1.row j.s.A (upper j.own V j.s.set) mu (enc' 14 (z.2 + Wq)))
  have EK (V v b x) : mean (spread n.1.row j.s.A j.s.T τ (Option.map (·.2) x)) (fun z => mean (unif (Fin 16 → Out)) (E V v b x z)) ≤ K V v b x := by
    refine mean_mono _ fun z _ => mean_mono _ fun o _ => ?_
    simp only [E]; split_ifs with free
    swap; · exact zero_le
    have un (y) (e : j.s.set y = none) : j.own y = none := by
      rcases c : j.own y with _ | b
      exacts [rfl, (held _ b c e).elim]
    refine le_of_eq (congrArg _ (Eq.symm ?_))
    rw [pickOf, pickAt_eq g fun x => ?_]
    · refine congrArg _ (funext fun i => ?_)
      show rd _ _ (pts z.2 i) = _
      simp only [rd, upper, un _ (free i), Option.elim, Option.getD_none, put_at (inj _), Option.getD_some]
    · simp only [rd, upper, un _ (I.short x), Option.elim, Option.getD_none]
      rw [put_off fun i => Chain.Dither.point_ne_take _ _ _ _ i x, under, un _ (I.short x), Option.elim, I.short]; rfl
  have left : mean (fixed g (bookHost C (.use (.commit no k m Wq)) j.left)) F = mean ν fun u => F (some u.2.2, (j' u).left) := by
    rw [mean_book, mean_reply g _ hn, old_commit, h]
    have bl : balls (rd g j.s.set) = balls g := funext fun o => funext fun i => by rw [balls, balls, short]
    simp only [Option.elim, ν, early, mean_bind, mean_map, pickAt_eq g short, bl]
    refine congrArg _ (funext fun o => congrArg _ (funext fun z => congrArg (fun B => F (some z.2, (j' (o, z)).s, B)) ?_))
    simp only [Book.note, opened, show ∀ t : Attempts, ∀ l, Attempts.get { t with mus := l } no k = t.get no k from fun _ _ => rfl,
      get_put, ha, Option.map_some, if_true, pickIn, j']
    cases lead g o <;> simp only [Option.map, point_least, show (j.s.pk n.2).A = j.s.A from rfl]
    rfl
  have right (V) : mean (mid C g true (.use (.commit no k m Wq)) (j.at V)) F' = mean (unif Moulin.Fp) fun v =>
      mean (coin (rate n.1.row v)) fun b => if b then mean (fixed g (seek (fun _ => none) 4096)) (K V v b) else K V v b none := by
    have e : muOf (rd g (under j.own V j.s.set)) (j.s.pk n.2) m (upper j.own V j.s.set) = mu := by rw [muOf, I.seen]; rfl
    exact (mean_mid C g true (s := (j.at V).1) hn G ((zero_opening C).trans h) room ..).trans
      (ahead_eq e (fun o => (congrFun (I.seen V) _).trans (short o)) ..)
  let Φ (V : Verdicts) (x : Hidden) (u : (Fin 16 → Out) × Drawn) := if x.2.1 then (lead g u.1).elim (E V x.1 true none u.2 u.1)
    fun i => E V x.1 true (some (u.1 i, ball g (u.1 i))) u.2 (update u.1 i x.2.2) else E V x.1 false none u.2 u.1
  have each (u) : F (some u.2.2, (j' u).left) ≤ ind (∃ i, j.s.set (pts u.2.2 i) ≠ none) +
      (factor C (j.s.tries.mus.length + 1) * mean (joint g n.1.row) (fun x => mean (draws (0, false, 0) j.law j.l) fun V => Φ V x u) +
        slack C g (j.s.tries.mus.length + 1)) := by
    by_cases c : ∃ i, j.s.set (pts u.2.2 i) ≠ none
    · rw [ind_pos c]; exact (one _).trans le_self_add
    have free : Free u.2.2 := by simpa [Free] using c
    have I' : (j' u).Inv g := by
      refine ⟨I.good, fun o => (put_off (fun i => Chain.Dither.point_ne_take _ _ _ _ i o) _).trans (I.short o), ?_,
        List.nodup_cons.2 ⟨out, I.nodup⟩, fun a ha' => ?_, fun a ha' x hx => ?_, fun y a e => ?_⟩
      · refine (Set.encard_le_encard (t := {x | j.s.set x ≠ none} ∪ Set.range (pts u.2.2)) fun x hx => put_ne hx).trans
          ((Set.encard_union_le ..).trans ?_)
        have : (Set.range (pts u.2.2)).encard ≤ 16 := by rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
        refine (add_le_add I.few this).trans (le_of_eq ?_)
        simp only [j', opened, List.length_cons]; push_cast; ring
      · by_cases e : a = (no, k)
        · subst e
          refine ⟨n, hn, _, (get_put ..).trans (by rw [ha, Option.map_some, if_pos rfl]), ?_⟩
          exact show update j.law (no, k) (joint g n.1.row) (no, k) = _ from update_self ..
        · obtain ⟨n', hn', x, hx, f⟩ := I.inside a ((List.mem_cons.1 ha').resolve_left e)
          refine ⟨n', hn', x, (get_put ..).trans (by rw [hx, Option.map_some, if_neg e]), ?_⟩
          simp only [j', update_of_ne e]
          revert f; cases x.stage <;> try exact id
          exact fun ⟨v, z, b, f⟩ => ⟨v, z, b, by simpa only [update_of_ne e] using f⟩
      · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ((get_put ..).symm.trans hx)
        rw [if_neg fun e : a = (no, k) => ha' (e ▸ List.mem_cons_self)]
        exact I.outside a (fun e => ha' (List.mem_cons_of_mem _ e)) z hz
      · have old (e : j.own y = some a) : a ∈ (j' u).l ∧ (j' u).B.opened a = some y ∧ (j' u).s.set y ≠ none := by
          obtain ⟨b, d, f⟩ := I.owned y a e
          exact ⟨List.mem_cons_of_mem _ b, (update_of_ne (fun z : a = (no, k) => out (z ▸ b)) ..).trans d,
            (put_off (fun i (c : pts u.2.2 i = y) => f (c ▸ free i)) _).trans_ne f⟩
        simp only [j', owning] at e
        rcases c : lead g u.1 with _ | i <;> rw [c] at e
        · exact old e
        by_cases d : y = pts u.2.2 i
        · subst d
          obtain rfl : (no, k) = a := Option.some.inj ((update_self (pts u.2.2 i) _ j.own).symm.trans e)
          exact ⟨List.mem_cons_self, (update_self ..).trans (by rw [c]; rfl), (put_at (T := j.s.set) (inj u.2.2) u.1 i).trans_ne (Option.some_ne_none _)⟩
        · exact old ((update_of_ne d ..).symm.trans e)
    refine le_add_left ((H _ _ I').trans_eq (congrArg (fun z => factor C (j.s.tries.mus.length + 1) * z + slack C g (j.s.tries.mus.length + 1)) ?_))
    rw [mean_right, mean_draws_cons, show (j' u).law = update j.law (no, k) (joint g n.1.row) from rfl, update_self, draws_update _ out]
    refine mean_congr _ fun x hx => congrArg _ (funext fun V => ?_)
    obtain ⟨a, b⟩ := layers_owning (V := V) (x := x) new held (inj _) free u.1 (lead g u.1)
    have st : zero (update V (no, k) x) (j' u).s.tries = opened (zero V j.s.tries) no k (blank x
        { τ with y := u.2.1, stage := .opened mu u.2.2 (pickIn g n.1.row j.s.A (enc' 14 (u.2.2 + Wq)) u.1) }) mu :=
      congrArg (fun t : Attempts => { t with mus := mu :: j.s.tries.mus }) (zero_put x)
    show F' (_, { j.s with
      tries := zero (update V (no, k) x) (j' u).s.tries
      set := upper (owning j.own (pts u.2.2) (no, k) (lead g u.1)) (update V (no, k) x) (j.s.set.put (pts u.2.2) u.1) },
      j.s.tries.mus.length + 1, under (owning j.own (pts u.2.2) (no, k) (lead g u.1)) (update V (no, k) x) (j.s.set.put (pts u.2.2) u.1)) = _
    rw [st, a, b]
    simp only [blank, Φ, E, R, if_pos free]
    obtain ⟨v, _ | _, o'⟩ := x
    · cases lead g u.1 <;> simp only [Bool.false_eq_true, if_false, false_and, Option.elim] <;> rfl
    · rcases c : lead g u.1 with _ | i
      · simp only [if_true, Option.elim, pickIn, c, Option.map, Option.isSome]; rfl
      · simp only [if_true, Option.elim, pickIn, c, lead_keeps g _ _ _ c (joint_passes (lead_passes g _ _ c) hx),
          Option.map, Option.isSome, and_self, after, closed, settle, point_least]; rfl
  rw [left, mean_right, funext right]
  refine (mean_mono _ fun u _ => each u).trans ?_
  have a : mean ν (fun u => ind (∃ i, j.s.set (pts u.2.2 i) ≠ none)) ≤ .ofReal swapped * ((16 * C.opens : ℕ) * .ofReal eCell) := by
    refine (early_le G _ _ fun w _ => ind (∃ i, j.s.set (pts w i) ≠ none)).trans (mul_le_mul_right ?_ _)
    simp only [mean_const]
    exact points_rare _ _ _ _ _ _ (I.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 room.le))
  have b : mean ν (fun u => mean (joint g n.1.row) fun x => mean (draws (0, false, 0) j.law j.l) fun V => Φ V x u) ≤
      .ofReal swapped * (mean (draws (0, false, 0) j.law j.l) (fun V => mean (unif Moulin.Fp) fun v => mean (coin (rate n.1.row v)) fun b =>
        if b then mean (fixed g (seek (fun _ => none) 4096)) (K V v b) else K V v b none) + miss g) := by
    have e (u) : mean (joint g n.1.row) (fun x => mean (draws (0, false, 0) j.law j.l) fun V => Φ V x u) =
        mean (draws (0, false, 0) j.law j.l) fun V => mean (joint g n.1.row) fun x => Φ V x u := mean_comm ..
    simp only [e]
    rw [mean_comm ν, ← mean_add_const, ← mean_mul]
    refine mean_mono _ fun V _ => ?_
    simp only [joint, tested, settled, mean_bind, mean_map]
    rw [mean_comm ν, ← mean_add_const, ← mean_mul]
    refine mean_mono _ fun v _ => ?_
    rw [mean_comm ν, ← mean_add_const, ← mean_mul]
    refine mean_mono _ fun b _ => ?_
    cases b
    · simp only [Φ, Bool.false_eq_true, if_false, mean_const]
      refine (early_le G _ _ fun w o => E V v false none (0, w) o).trans (mul_le_mul_right (le_add_right (le_trans (le_of_eq ?_) (EK V v false none))) _)
      simp only [spread, Option.map, Option.elim, mean_bind, mean_map]
      exact (mean_const ..).symm
    · simp only [Φ, if_true]
      refine le_trans (armed_le G j.s.T τ (E V v true) fun x z o e => ?_) (mul_le_mul_right ?_ _)
      · cases x <;> simp only [E, R, pickIn, e, Option.map, closed, settle]
      · rw [miss_eq]
        generalize 4096 = L
        refine le_trans (mean_mono (passing g) (g' := fun x => K V v true (some (x, ball g x))) fun x _ => ?_) ?_
        · simpa only [Option.map_some] using EK V v true (some (x, ball g x))
        exact passing_le g (K V v true) (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => one' _) L
  have f : factor C (j.s.tries.mus.length + 1) * .ofReal swapped = factor C j.s.tries.mus.length := by
    rw [factor, factor, mul_assoc, ← pow_succ, show C.opens - (j.s.tries.mus.length + 1) + 1 = C.opens - j.s.tries.mus.length by omega]
  rw [mean_add, mean_add_const, mean_mul]
  refine (add_le_add a (add_le_add (mul_le_mul_right b _) le_rfl)).trans ?_
  rw [← mul_assoc (factor ..), f, mul_add (factor ..), add_left_comm, add_assoc]
  refine add_le_add le_rfl ?_
  rw [slack, slack, show C.opens - j.s.tries.mus.length = C.opens - (j.s.tries.mus.length + 1) + 1 by omega, Nat.cast_succ, add_mul _ 1, one_mul,
    ← add_assoc, add_comm]
  exact add_le_add le_rfl (by rw [add_comm]; exact add_le_add le_rfl (mul_le_mul_left (factor_le C _) _))
theorem steps (x : Reduction.Ask) : Steps C g x := by
  rcases x with _ | _ | (_ | _ | _ | _)
  exacts [steps_hash C g _, steps_publish C g _ _, steps_block C g _ _, steps_commit g C _ _ _ _, steps_test C g _ _ _, steps_release C g _ _]
end MoulinMajority.Strong.Spare
