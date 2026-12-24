import Potluck.Tight.Sandwich
import Potluck.Tight.Twin
/-! With real trees, the true block is hit at most 1001/1000 times as often as the decoy (`hit_swap`). The test on
the true block therefore accepts at most 2001/1000 times as often as the test on the decoy (`real_swap`). -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Symmetry
variable {m : Nat}

theorem add_le {a b c e : Rat} (h : a ≤ b) (k : c ≤ e) : a + c ≤ b + e :=
  Rat.le_trans (Rat.add_le_add_right.2 h) (Rat.add_le_add_left.2 k)

/-! ## The weight of a set of points -/

noncomputable def sqn (L : List Query) (H : Fn m) (f : Fn m → Rat) : Rat := Es L (fun G => f G * f G) H

theorem pyth {L S : List Query} (h : ∀ x ∈ S, x ∈ L) (H : Fn m) (f) :
    sqn L H (fun G => f G - Es S f G) = sqn L H f - sqn L H (Es S f) := by
  unfold sqn
  rw [← Es_tower h, ← Es_tower h fun G => f G * f G, ← Es_sub]
  refine Es_congr fun G => ?_
  rw [Es_congr_on (g := fun G' => (f G' - Es S f G) * (f G' - Es S f G)) fun G' s => by simp only [Es_inv f s], Es_sq]
  clear h; grind

theorem sqn_le {L S : List Query} (h : ∀ x ∈ S, x ∈ L) (H : Fn m) (f) : sqn L H (Es S f) ≤ sqn L H f := by
  have : 0 ≤ sqn L H f - sqn L H (Es S f) := pyth h H f ▸ Es_nonneg fun _ => sq_pos _
  clear h; grind

theorem sqn_union {L S T : List Query} (h : ∀ x ∈ S, x ∈ L) (k : ∀ x ∈ T, x ∈ L) (H : Fn m) (f) :
    sqn L H (Es S f) + sqn L H (Es T f) ≤ sqn L H f + sqn L H (Es S (Es T f)) := by
  have := sqn_le k H fun G => f G - Es S f G
  rw [show (Es T fun G => f G - Es S f G) = fun G => Es T f G - Es S (Es T f) G from funext fun G => by rw [Es_sub, Es_comm],
    pyth h, pyth h] at this
  clear h k; grind

section
variable (n : Nat) (H0 : Fn m) (B B' : Query → Bool) (ψ : PState m d)

noncomputable def weight : Rat := pnorm n H0 ψ - pnorm n H0 (miss n B ψ)

theorem pnorm_eq : pnorm n H0 ψ = lsum (List.finRange d) fun w => sqn (pts23 n) H0 (ψ · w) := by
  simp only [pnorm, qnorm_eq, Es_lsum, sqn]

theorem weight_nonneg : 0 ≤ weight n H0 B ψ := by
  have : pnorm n H0 (miss n B ψ) ≤ pnorm n H0 ψ := by
    simp only [pnorm_eq]; exact lsum_mono fun w _ => sqn_le (fun _ h => (List.mem_filter.1 h).1) ..
  unfold weight; grind

theorem miss_none : miss n (fun _ => false) ψ = ψ := by
  rw [miss, List.filter_eq_nil_iff.2 (by simp)]; rfl

theorem weight_none : weight n H0 (fun _ => false) ψ = 0 := by rw [weight, miss_none]; grind

theorem weight_or : weight n H0 (fun q => B q || B' q) ψ ≤ weight n H0 B ψ + weight n H0 B' ψ := by
  have e : miss n (fun q => B q || B' q) ψ = miss n B (miss n B' ψ) := by
    funext H w; exact (Es_set (fun x => by simp [and_or_left]) _ _).trans (Es_append ..)
  have : pnorm n H0 (miss n B ψ) + pnorm n H0 (miss n B' ψ) ≤ pnorm n H0 ψ + pnorm n H0 (miss n B (miss n B' ψ)) := by
    simp only [pnorm_eq, ← lsum_add]
    exact lsum_mono fun w _ => sqn_union (fun _ h => (List.mem_filter.1 h).1) (fun _ h => (List.mem_filter.1 h).1) ..
  unfold weight; rw [e]; grind
end

/-! ## The first hit, session by session -/

theorem pev_mono (p : Prog (RO m) α) (ψ : PState m d) {K K'} (h : ∀ a χ, K a χ ≤ K' a χ) : pev p ψ K ≤ pev p ψ K' := by
  induction p generalizing ψ with
  | pure a => exact h ..
  | unif n k ih => exact avg_mono fun _ => ih ..
  | query q k ih => exact lsum_mono fun _ _ => ih ..

theorem pev_lsum {ι : Type} (l : List ι) (p : Prog (RO m) α) (ψ : PState m d) (K : ι → α → PState m d → Rat) :
    pev p ψ (fun a χ => lsum l fun j => K j a χ) = lsum l fun j => pev p ψ (K j) := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => simp only [pev, ih, avg_lsum]
  | query q k ih => simp only [pev, ih]; exact lsum_comm ..

theorem pev_zero {P : α → Prop} {p : Prog (RO m) α} (hp : All P p) (ψ : PState m d) {K} (h : ∀ a, P a → ∀ χ, K a χ = 0) : pev p ψ K = 0 := by
  induction p generalizing ψ with
  | pure a => exact h a hp ψ
  | unif n k ih => exact (avg_congr fun i => ih i (hp i) _).trans avg_zero
  | query q k ih => exact (lsum_congr fun y _ => ih y (hp y) _).trans (lsum_zero _)

def setAt (cnt : Card C → Query → Bool) (cs : List (Card C)) (i : Nat) (q : Query) : Bool := cs[i]?.any (cnt · q)

abbrev Pay (C : Ctx) (d : Nat) := PState C.P.M d → Rat

section
variable (n : Nat) (pk : PK C.P) (cs : List (Card C))

/-- Inspect some sessions, with `wt i` paid on reaching session `i`. -/
noncomputable def sweep (wt : Nat → Pay C d) (K : Pay C d) : List Nat → Pay C d
  | [], ψ => K ψ
  | i :: l, ψ => wt i ψ + sweep wt K l (miss n (setAt Card.both cs i) ψ)

noncomputable def paid (wt : Nat → Pay C d) : QProg C.PreSig C.P.M d α → Live C → Pay C d
  | .pure _, s, ψ => sweep n cs wt (fun _ => 0) ((List.range cs.length).filter (· ∉ s.used)) ψ
  | .unif _ k, s, ψ => avg fun i => paid wt (k i) s ψ
  | .gate U _ k, s, ψ => paid wt k s fun H => applyGate U (ψ H)
  | .measure b k, s, ψ => paid wt (k true) s (fun H => cut b true (ψ H)) + paid wt (k false) s fun H => cut b false (ψ H)
  | .qquery x put _ k, s, ψ => paid wt k s fun H => answer (seen s H) x put (ψ H)
  | .query q k, s, ψ =>
    sweep n cs wt (fun ψ => pev (oracles C pk (cs.map (·.ses)) q s) ψ fun r χ => paid wt (k r.1) r.2 χ) (visit C s q).toList ψ

theorem sweep_eq (H0 cnt) (K : Pay C d) (l ψ) :
    sweep n cs (fun i => weight n H0 (setAt cnt cs i)) K l ψ = (l.filterMap (cs[·]?)).foldr (inspect C n H0 cnt) K ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    rw [sweep, ih, List.filterMap_cons]; unfold setAt
    cases cs[i]? with
    | none => simp only [Option.any_none, weight_none, miss_none, Rat.zero_add]
    | some c => rfl

theorem pending_eq (u) : pending C cs u = ((List.range cs.length).filter (· ∉ u)).filterMap (cs[·]?) := by
  rw [pending, List.range_eq_range', ← List.zipIdx_map_snd 0 cs, List.filter_map, List.filterMap_map]
  have : ∀ l : List (Card C × Nat), (∀ x ∈ l, cs[x.2]? = some x.1) → l.map (·.1) = l.filterMap ((cs[·]?) ∘ Prod.snd) := fun l h => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.filterMap_cons_some (f := (cs[·]?) ∘ Prod.snd) (h x (.head _)), ← ih fun y m => h y (.tail _ m)]; rfl
  exact this _ fun x h => List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 h).1

theorem firstHit_eq (H0 cnt) (p : QProg C.PreSig C.P.M d α) (s ψ) :
    firstHit C n H0 cnt pk cs p s ψ = paid n pk cs (fun i => weight n H0 (setAt cnt cs i)) p s ψ := by
  induction p generalizing s ψ with
  | query q k ih =>
    simp only [firstHit, paid, ih, sweep_eq]
    cases visit C s q with
    | none => rfl
    | some j => simp only [Option.bind_some, Option.toList_some, List.filterMap_cons]; cases cs[j]? <;> rfl
  | _ => simp only [firstHit, paid, sweep_eq, pending_eq, *]

theorem sweep_mono {wt wt' : Nat → Pay C d} (h : ∀ i ψ, wt i ψ ≤ wt' i ψ) {K K' : Pay C d} (k : ∀ ψ, K ψ ≤ K' ψ) (l ψ) :
    sweep n cs wt K l ψ ≤ sweep n cs wt' K' l ψ := by
  induction l generalizing ψ with
  | nil => exact k ψ
  | cons i l ih => exact add_le (h ..) (ih _)

theorem paid_mono {wt wt' : Nat → Pay C d} (h : ∀ i ψ, wt i ψ ≤ wt' i ψ) (p : QProg C.PreSig C.P.M d α) (s ψ) :
    paid n pk cs wt p s ψ ≤ paid n pk cs wt' p s ψ := by
  induction p generalizing s ψ with
  | pure a => exact sweep_mono n cs h (fun _ => Rat.le_refl) ..
  | unif _ k ih => exact avg_mono fun _ => ih ..
  | query q k ih => exact sweep_mono n cs h (fun _ => pev_mono _ _ fun _ _ => ih ..) ..
  | measure b k ih => exact add_le (ih ..) (ih ..)
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih ..

theorem sweep_lsum {ι : Type} (J : List ι) (wt : ι → Nat → Pay C d) (K : ι → Pay C d) (l ψ) :
    sweep n cs (fun i ψ => lsum J fun j => wt j i ψ) (fun ψ => lsum J fun j => K j ψ) l ψ = lsum J fun j => sweep n cs (wt j) (K j) l ψ := by
  induction l generalizing ψ <;> simp only [sweep, lsum_add, *]

theorem paid_lsum {ι : Type} (J : List ι) (wt : ι → Nat → Pay C d) (p : QProg C.PreSig C.P.M d α) (s ψ) :
    paid n pk cs (fun i ψ => lsum J fun j => wt j i ψ) p s ψ = lsum J fun j => paid n pk cs (wt j) p s ψ := by
  induction p generalizing s ψ with
  | pure a => simp only [paid, ← sweep_lsum, lsum_zero]
  | _ => simp only [paid, avg_lsum, lsum_add, pev_lsum, sweep_lsum, *]

def just (j : Nat) (f : Pay C d) (i : Nat) : Pay C d := fun ψ => if i = j then f ψ else 0

theorem visit_some {s : Live C} {q j} : visit C s q = some j ↔ ∃ msg, q = .fin j msg ∧ j < s.count ∧ j ∉ s.used := by
  cases q <;> simp [visit]; grind

theorem sweep_zero {j l} (h : j ∉ l) (f : Pay C d) {K : Pay C d} (k : ∀ ψ, K ψ = 0) (ψ) : sweep n cs (just j f) K l ψ = 0 := by
  induction l generalizing ψ with
  | nil => exact k ψ
  | cons i l ih => rw [sweep, ih (fun m => h (.tail _ m)), just, ite_eq_right (fun e => h (by simp [e])), Rat.add_zero]

theorem paid_used {j} (f : Pay C d) (p : QProg C.PreSig C.P.M d α) {s : Live C} (h : j ∈ s.used) (ψ) : paid n pk cs (just j f) p s ψ = 0 := by
  induction p generalizing s ψ with
  | pure a => exact sweep_zero n cs (by simp [h]) f (fun _ => rfl) ψ
  | unif _ k ih => exact (avg_congr fun i => ih i h _).trans avg_zero
  | query q k ih => exact sweep_zero n cs (by simp [visit_some, h]) f (fun _ => pev_zero (Sim.used_keeps pk _ q h) _ fun r hr => ih r.1 hr) ψ
  | measure b k ih => rw [paid, ih _ h, ih _ h, Rat.add_zero]
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih h _

theorem paid_visit {j} (hj : j < cs.length) (f : Pay C d) {q s} (h : visit C s q = some j) (k : _ → QProg C.PreSig C.P.M d α) (ψ) :
    paid n pk cs (just j f) (.query q k) s ψ = f ψ := by
  have u : All (fun r => j ∈ r.2.used) (oracles C pk (cs.map (·.ses)) q s) := by
    obtain ⟨msg, rfl, c⟩ := visit_some.1 h
    simp only [oracles, ite_eq_left c, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
    exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => List.mem_cons_self) _)) _)
  simp only [paid, h, Option.toList_some, sweep]
  rw [pev_zero u _ fun r hr => paid_used n pk cs f _ hr, just, ite_eq_left rfl, Rat.add_zero]

theorem setAt_set (cnt) {i j} (h : i ≠ j) (c) : setAt cnt (cs.set j c) i = setAt cnt cs i := by
  unfold setAt; rw [List.getElem?_set_ne (Ne.symm h)]

/-- Until session `j` is inspected, only its public part matters. -/
theorem paid_set {j} (hj : j < cs.length) {c c' : Card C} (e : c.ses.pub = c'.ses.pub) (f : Pay C d) (p : QProg C.PreSig C.P.M d α) (s ψ) :
    paid n pk (cs.set j c) (just j f) p s ψ = paid n pk (cs.set j c') (just j f) p s ψ := by
  induction p generalizing s ψ with
  | pure a =>
    simp only [paid, List.length_set]
    have : ((List.range cs.length).filter (· ∉ s.used)).Nodup := List.nodup_range.filter _
    generalize List.filter _ _ = l at this ⊢
    induction l generalizing ψ with
    | nil => rfl
    | cons i l ih =>
      have h := List.nodup_cons.1 this
      by_cases v : i = j
      · subst v; simp only [sweep, sweep_zero n _ h.1 f fun _ => rfl]
      · simp only [sweep, setAt_set cs _ v, ih _ h.2]
  | query q k ih =>
    by_cases v : visit C s q = some j
    · rw [paid_visit n pk _ (by simpa) f v, paid_visit n pk _ (by simpa) f v]
    have o : oracles C pk ((cs.set j c).map (·.ses)) q s = oracles C pk ((cs.set j c').map (·.ses)) q s := by
      cases q with
      | ro _ | sign _ _ => rfl
      | pre => simp only [oracles, ← List.getElem?_map, List.map_set, e]
      | fin i msg =>
        by_cases u : i < s.count ∧ i ∉ s.used
        · have : j ≠ i := fun x => v (by rw [x]; exact ite_eq_left u)
          simp only [oracles, List.map_set, List.getElem?_set_ne this]
        · simp only [oracles, ite_eq_right u]
    simp only [paid, ih, o]
    generalize visit C s q = x at v
    cases x with
    | none => rfl
    | some i => simp only [Option.toList_some, sweep, setAt_set cs _ fun x => v (congrArg some x)]
  | unif _ _ ih | measure _ _ ih | gate _ _ _ ih | qquery _ _ _ _ ih => simp only [paid, ih]

variable (A : C.QPreForger) (H0 : Fn C.P.M)

noncomputable def total (wt : Nat → Pay C A.d) : Rat :=
  if clash C (cs.map (·.ses.pub)) then 0 else paid n pk cs wt (A.run pk) { prog := cs.flatMap (·.first) } fun _ => qinit A.d

theorem hit_eq (cnt) : hit C n H0 cnt A pk cs = total n pk cs A fun i => weight n H0 (setAt cnt cs i) := by
  rw [hit, firstHit_eq]; rfl

theorem total_mono {wt wt' : Nat → Pay C A.d} (h : ∀ i ψ, wt i ψ ≤ wt' i ψ) : total n pk cs A wt ≤ total n pk cs A wt' := by
  unfold total; split
  · exact Rat.le_refl
  · exact paid_mono n pk cs h ..

theorem total_lsum {ι : Type} (J : List ι) (wt : ι → Nat → Pay C A.d) :
    total n pk cs A (fun i ψ => lsum J fun j => wt j i ψ) = lsum J fun j => total n pk cs A (wt j) := by
  unfold total; split
  · exact (lsum_zero _).symm
  · exact paid_lsum ..

theorem total_zero : total n pk cs A (fun _ _ => 0) = 0 := total_lsum n pk cs A ([] : List Unit) fun _ _ _ => 0

theorem hit_both : hit C n H0 Card.both A pk cs ≤ hit C n H0 (·.has false) A pk cs + hit C n H0 (·.has true) A pk cs := by
  have := total_lsum n pk cs A [false, true] fun b i => weight n H0 (setAt (·.has b) cs i)
  simp only [lsum_cons, lsum_nil, Rat.add_zero] at this
  simp only [hit_eq, ← this]
  refine total_mono n pk cs A fun i ψ => ?_
  rw [show setAt Card.both cs i = fun q => setAt (·.has false) cs i q || setAt (·.has true) cs i q by unfold setAt; cases cs[i]? <;> rfl]
  exact weight_or ..

/-- No session before `j` is hit, and then `B` is. -/
noncomputable def hitAt (j : Nat) (B : Query → Bool) : Rat := total n pk cs A (just j (weight n H0 B))

theorem hitAt_nonneg (j B) : 0 ≤ hitAt n pk cs A H0 j B := by
  rw [← total_zero n pk cs A]
  refine total_mono n pk cs A fun i ψ => ?_
  unfold just; split
  · exact weight_nonneg ..
  · exact Rat.le_refl

theorem hitAt_none (j) : hitAt n pk cs A H0 j (fun _ => false) = 0 := by
  unfold hitAt just; simp only [weight_none, ite_self, total_zero]

theorem hit_sum (cnt) : hit C n H0 cnt A pk cs = lsum (List.range cs.length) fun j => hitAt n pk cs A H0 j (setAt cnt cs j) := by
  simp only [hit_eq, hitAt, ← total_lsum, just]
  congr 1; funext i ψ
  rw [lsum_ite_eq List.nodup_range]
  split
  · rfl
  · unfold setAt; rw [List.getElem?_eq_none (by simp_all)]; exact weight_none ..

def blank (pub : C.Pub) (first : Cache C.P.M) : Card C := ⟨⟨pub, .replicate _ 0, fun _ => .pure (none, [])⟩, first, none⟩

theorem hitAt_set {j} (hj : j < cs.length) (c : Card C) (B) :
    hitAt n pk (cs.set j c) A H0 j B = hitAt n pk (cs.set j (blank c.ses.pub c.first)) A H0 j B := by
  unfold hitAt total
  rw [paid_set n pk cs hj (c := c) (c' := blank c.ses.pub c.first) rfl]
  simp only [List.flatMap_def, List.map_set]; rfl
end

/-! ## Averaging over the sessions -/

theorem draws_hit (n pk) (A : C.QPreForger) (H0) (P : Prog C.O (Card C)) (qp b) :
    draws H0 P qp (hit C n H0 (·.has b) A pk) = lsum (List.range qp) fun j => (vec P qp).ev H0 fun v => P.ev H0 fun c =>
      c.decoy.elim 0 fun a' => hitAt n pk (v.toList.set j (blank c.ses.pub c.first)) A H0 j (block C c.ses.pub.ch2 (if b then a' else c.ses.a)) := by
  rw [← ev_vec_draws]
  simp only [hit_sum, Vector.length_toList, ev_lsum]
  refine lsum_congr fun j hj => ?_
  rw [ev_vec_draws H0 P qp fun l => hitAt n pk l A H0 j (setAt (·.has b) l j), draws_set H0 P qp j, ev_comm]
  refine Sim.ev_congr' fun c => ?_
  rw [← ev_vec_draws]
  refine Sim.ev_congr' fun v => ?_
  have hj : j < v.toList.length := by simpa using hj
  rw [hitAt_set n pk _ A H0 hj]; unfold setAt
  simp only [List.getElem?_set_self hj, Option.any_some, Card.has]
  cases c.decoy with
  | none => exact hitAt_none ..
  | some a' => rfl

theorem hit_swap (G : Good C) (n k pk) (A : C.QPreForger) (H0 qp w l) :
    draws H0 ((card C w l true k pk).lift C.treeReal) qp (hit C n H0 (·.has false) A pk) ≤
      1001 / 1000 * draws H0 ((card C w l true k pk).lift C.treeReal) qp (hit C n H0 (·.has true) A pk) := by
  rw [draws_hit, draws_hit, ← lsum_mul_left]
  refine lsum_mono fun j _ => ?_
  rw [← ev_mul_left]
  exact ev_mono _ _ fun v => card_swap G w l k pk H0
    (f := fun p t a => hitAt n pk (v.toList.set j (blank p t)) A H0 j (block C p.ch2 a)) fun _ _ _ => hitAt_nonneg ..

theorem all_vec {S : Sig} {P : α → Prop} {p : Prog S α} (h : All P p) (n) : All (fun v => ∀ c ∈ v.toList, P c) (vec p n) := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    refine ih.bind fun v hv => h.bind fun a ha c m => ?_
    rw [Vector.toList_push, List.mem_append, List.mem_singleton] at m
    exact m.elim (hv c) (· ▸ ha)

theorem run_swap {A : C.QPreForger} {pk} (hA : (A.run pk).Unitary) {P : Prog C.O (Card C)} (hP : All Card.OK P) (H0 qp)
    (h : ∀ n, draws H0 P qp (hit C n H0 (·.has false) A pk) ≤ 1001 / 1000 * draws H0 P qp (hit C n H0 (·.has true) A pk)) :
    (draws H0 P qp fun cs => val23 C H0 (runOn C false A pk cs)) ≤ 2001 / 1000 * draws H0 P qp fun cs => val23 C H0 (runOn C true A pk cs) := by
  obtain ⟨n, hn⟩ := Late.all ((all_vec hP qp).mono fun v ok => (sandwich hA ok false H0).and (sandwich hA ok true H0))
  have up := ev_mono_on (H := H0) (hn n (Nat.le_refl _)) fun v s => s.1.2
  have low := ev_mono_on (H := H0) (hn n (Nat.le_refl _)) fun v s => s.2.1
  have two := ev_mono H0 (vec P qp) fun v => hit_both n pk v.toList A H0
  have sw := h n
  rw [ev_mul_left] at up low; rw [ev_add] at two
  simp only [← ev_vec_draws] at sw ⊢
  have : ∀ {r r' b x y : Rat}, r ≤ 288 / 625 * b → 288 / 625 * y ≤ r' → b ≤ x + y → x ≤ 1001 / 1000 * y → r ≤ 2001 / 1000 * r' := by
    clear up low two sw h hn; intros; grind
  exact this up low two sw

theorem outer {r r' c : Rat} {P : Prog C.O α} {f g : Fn C.P.M → α → Rat}
    (hr : Late fun n => ∀ L, Covers L n → r = E0 L fun H0 => P.ev H0 fun a => f H0 a)
    (hr' : Late fun n => ∀ L, Covers L n → r' = E0 L fun H0 => P.ev H0 fun a => g H0 a) (k : ∀ H0 a, f H0 a ≤ c * g H0 a) : r ≤ c * r' := by
  obtain ⟨n, hn⟩ := hr.and hr'
  obtain ⟨L, -, hL⟩ := exists_covers n
  have h := hn n (Nat.le_refl _)
  rw [h.1 L hL, h.2 L hL]; unfold E0
  rw [← Es_mul_left]
  refine Es_mono fun H0 => ?_
  rw [← ev_mul_left]
  exact ev_mono _ _ (k H0)

end Symmetry

attribute [local irreducible] Faest.Tight.card Prog.All in
theorem real_swap (G : Good C) {A : Family C d} (hA : ∀ k pk, (A k pk).Unitary) (qp w l) :
    real C A qp w l true false ≤ 2001 / 1000 * real C A qp w l true true :=
  Symmetry.outer (real_eq A qp w l true false) (real_eq A qp w l true true) fun H0 kp =>
    Symmetry.run_swap (A := A.at kp.1) (hA kp.1 kp.2) (card_ok w l true kp.1 kp.2) H0 qp fun n => Symmetry.hit_swap G n kp.1 kp.2 _ H0 qp w l

end Faest.Tight
