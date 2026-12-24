import Potluck.Tight.Basic
import Potluck.Tight.InspectGame
/-! Inspecting a random fraction of the visits. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
variable {C : Ctx} {m d : Nat} {α β : Type}

namespace Damp
open Quantum.Setup (after)

theorem ev_coin (H : Fn m) (k) (P Q : Prog (RO m) α) (f) :
    ((bits k).bind fun coin => if coin = 0 then P else Q).ev H f = 1 / 2 ^ k * P.ev H f + (1 - 1 / 2 ^ k) * Q.ev H f := by
  rw [ev_bind, ev_bits, avg_congr (g := fun c : BitVec k => ind (c = 0) * (P.ev H f - Q.ev H f) + Q.ev H f) fun c => by
    split <;> rename_i h
    · rw [ind_true h]; clear h; grind
    · rw [ind_false h]; clear h; grind]
  rw [avg_add, avg_mul_right, avg_const, avg_ind_eq, show ((Faest.card (BitVec k) : Nat) : Rat) = 2 ^ k by simp]
  generalize (1 / 2 ^ k : Rat) = p; grind

theorem redraw (H : Fn m) (g : α → Prog (RO m) β) {l : List α} {j x} (h : l[j]? = some x) (f) :
    (mapList g l).ev H f = (g x).ev H fun c => (mapList g l).ev H fun cs => f (cs.set j c) := by
  induction l generalizing j f with
  | nil => cases h
  | cons a l ih =>
    simp only [mapList, ev_bind, ev_pure]
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, ev_const]
    | succ j => rw [ev_comm H H (g x)]; exact congrArg _ (funext fun b => ih (j := j) h _)

theorem all_map {γ : Type} {g : α → Prog (RO m) β} {u : β → γ} {v : α → γ} (h : ∀ a, All (u · = v a) (g a)) (l : List α) :
    All (fun cs => cs.map u = l.map v) (mapList g l) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (h a).bind fun b e => ih.bind fun bs k => by simp only [all_pure, List.map_cons, e, k]

theorem choose_all (w k) (x : C.Presig × Cache C.P.M) : All (fun c => c.ses.pub = x.1.pub ∧ c.first = x.2) (choose C w k x) := by
  unfold choose; generalize 2 ^ 32 = n
  refine all_bind.2 (all_of_forall (fun _ => ?_) _)
  split
  · exact all_bind.2 (all_of_forall (fun _ => ⟨rfl, rfl⟩) _)
  · exact ⟨rfl, rfl⟩

theorem weight (n) (H0 : Fn m) (B) (ψ : PState m d) :
    pnorm n H0 ψ - pnorm n H0 (miss n B ψ) = Es (pts23 n) (fun H => dist2 (ψ H) (miss n B ψ H)) H0 :=
  (weight_eq (fun _ h => (List.mem_filter.1 h).1) ψ H0).symm

def Pubs (X : Setup C α) (cs : List (Card C)) : Prop := cs.map (·.ses.pub) = X.ps.map (·.pub)

theorem Pubs.length {X : Setup C α} {cs} (h : Pubs X cs) : cs.length = X.ps.length := by simpa using congrArg List.length h

theorem Pubs.set {X : Setup C α} {cs} (h : Pubs X cs) {j x} (hx : X.ps[j]? = some x) {c : Card C} (e : c.ses.pub = x.pub) : Pubs X (cs.set j c) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  unfold Pubs at h ⊢
  rw [List.map_set, h, e, ← List.map_set (f := fun x : C.Presig => x.pub), List.set_getElem_self]

theorem mix_le {p y W a b u v : Rat} (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : W ≤ p * a + (1 - p) * b) (ha : y + p * a ≤ u) (hb : p * b ≤ v) :
    p * (1 * y + W) ≤ p * u + (1 - p) * v := by
  have := Rat.mul_le_mul_of_nonneg_left h p0
  have := Rat.mul_le_mul_of_nonneg_left ha p0
  have := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 - p by grind)
  grind

/-- By convexity, random inspections find at least what damping does. The map `o` fixes the cards of the finished sessions. -/
theorem link (X : Setup C α) {n} (hBL : ∀ j, X.BL j = (pts23 n).filter (blk X.ps j)) (H0 : Fn C.P.M) {w level} {D : Prog C.O (List (Card C))}
    (hD : All (Pubs X) D) (hR : ∀ j x, X.ps[j]? = some x → ∃ tb, ∀ f,
      D.ev H0 f = (choose C w level (x, tb)).ev H0 fun c => D.ev H0 fun cs => f (cs.set j c))
    (B : QProg C.PreSig C.P.M d α) (s : Live C) (hs : Clear X s.prog s.used) (o : List (Card C) → List (Card C))
    (ho : ∀ cs, Pubs X cs → Pubs X (o cs)) (hu : ∀ j ∉ s.used, ∀ cs, (o cs)[j]? = cs[j]?) (ψ) :
    1 / 2 ^ level * G (pts23 n) H0 X.BL (1 / 2 ^ level) 0 1 (tr X w B s) ψ ≤
      D.ev H0 fun cs => firstHit C n H0 (·.has false) X.pk (o cs) B s ψ := by
  have hp := rate level
  generalize ep : (1 / 2 ^ level : Rat) = p at hp ⊢
  induction B generalizing s o ψ with
  | pure a =>
    simp only [tr, G, F, Rat.zero_mul, Es_const, Rat.mul_zero, firstHit]
    refine ev_nonneg _ _ fun cs => ?_
    induction pending C (o cs) s.used generalizing ψ with
    | nil => exact Rat.le_refl
    | cons c l ih => rw [List.foldr_cons, inspect, weight]; exact Rat.add_nonneg (Es_nonneg fun _ => qnorm_nonneg _) (ih _)
  | unif i k ih =>
    simp only [tr, G, F_unif, Es_avg, firstHit, ev_avg, ← avg_mul_left]
    exact avg_mono fun i => ih i s hs o ho hu ψ
  | gate U _ k ih => simp only [tr, G, F_op, firstHit]; exact ih s hs o ho hu _
  | measure b k ih =>
    simp only [tr, G, F_cut, Es_add, firstHit, ev_add, Rat.mul_add]
    exact add_le (ih _ s hs o ho hu _) (ih _ s hs o ho hu _)
  | qquery x put _ k ih => simp only [tr, G, F_op, firstHit]; exact ih s hs o ho hu _
  | query q k ih =>
    obtain ⟨x, rfl⟩ | ⟨r, c, Q⟩ | ⟨j, msg, x, rfl, v, hx⟩ := kinds X s q
    · simp only [tr_ro, G_ofP, pev_mul, firstHit, visit, Option.bind_none, oracles, pev_bind, pev, ev_pev]
      exact pev_mono (all_of_forall (fun _ => trivial) _) (fun y _ χ => ih y s hs o ho hu χ) _
    · rw [Q.tr']
      refine Rat.le_trans (ih r { s with count := c } hs o ho hu ψ) (ev_mono_on hD fun cs h => ?_)
      have e1 : (visit C s q).bind ((o cs)[·]?) = none := by
        have := Q.1
        cases e : visit C s q with
        | none => rfl
        | some j => simpa [e, (ho cs h).length] using this
      have e2 : oracles C X.pk ((o cs).map (·.ses)) q s = _ := Q.2 _ s.prog (by rw [List.map_map]; exact ho cs h)
      simp only [firstHit, e1, e2, pev]; exact Rat.le_refl
    · have one : ∀ c : Card C, c.ses.pub = x.pub → c.ses.a = x.a → Fits X j c.ses → ∀ B, c.has false = B → c.both = B →
          pnorm n H0 ψ - pnorm n H0 (miss n B ψ) + p * G (pts23 n) H0 X.BL p 0 1
            (ofP (finP X c.ses msg) fun r => tr X w (k (some (x.a, r.1))) (after s j msg r)) (miss n B ψ) ≤
          D.ev H0 fun cs => firstHit C n H0 (·.has false) X.pk (o (cs.set j c)) (.query (.fin j msg) k) s ψ := by
        intro c hpub ha fit B b1 b2
        rw [ev_congr_on hD (g := fun cs => pnorm n H0 ψ - pnorm n H0 (miss n B ψ) + pev (finP X c.ses msg) (miss n B ψ) fun r χ =>
          firstHit C n H0 (·.has false) X.pk (o (cs.set j c)) (k (some (x.a, r.1))) (after s j msg r) χ) fun cs h => ?_]
        · rw [ev_add, ev_const, ev_pev, G_ofP, pev_mul]
          refine add_le Rat.le_refl (pev_mono (clear_fin X fit hs msg) (fun r hr χ => ?_) _)
          refine ih _ _ hr (fun cs => o (cs.set j c)) (fun cs h => ho _ (h.set hx hpub)) (fun i hi cs => ?_) χ
          simp only [after, List.mem_cons, not_or] at hi
          rw [hu i hi.2, List.getElem?_set_ne (Ne.symm hi.1)]
        · have e1 : (o (cs.set j c))[j]? = some c := by
            rw [hu j v.2, List.getElem?_set_self (h.length ▸ (List.getElem?_eq_some_iff.1 hx).1)]
          have e2 := oracles_fin X (ss := (o (cs.set j c)).map (·.ses)) (e := c.ses) v (by rw [List.getElem?_map, e1]; rfl) msg
          simp only [firstHit, visit, ite_eq_left v, Option.bind_some, e1, e2, inspect, pev_bind, pev, b1, b2, ha]
      obtain ⟨tb, e⟩ := hR j x hx
      have am := after_miss X (L := pts23 n) (fun j q h => (List.mem_filter.1 (hBL j ▸ h)).1) (fun _ h => (mem_pts23.1 h).1)
        H0 w w p 0 1 hs v.2 hx msg (fun σ => k (some (x.a, σ))) ψ
      have cv : ∀ T : Tr C.P.M d, G (pts23 n) H0 X.BL p 0 1 T (damp p (X.BL j) ψ) ≤
          p * G (pts23 n) H0 X.BL p 0 1 T (PiS (X.BL j) ψ) + (1 - p) * G (pts23 n) H0 X.BL p 0 1 T ψ := fun T => by
        simp only [G, ← Es_mul_left, ← Es_add]; exact Es_mono (convex _ _ (Rat.le_of_lt hp.1) hp.2 T _ _)
      rw [e, tr_fin X w v hx, G_vis]; unfold choose
      generalize 2 ^ 32 = N at am ⊢
      rw [ev_coin, ep]
      refine mix_le (Rat.le_of_lt hp.1) hp.2 (cv _) ?_ ?_
      · rw [ev_bind]
        refine Rat.le_trans ?_ (ev_mono _ _ fun l => one ⟨fixed C (tokenOf C x l), tb, some x.a⟩ rfl rfl (fits_fixed X hx l) (blk X.ps j)
          (blk_eq hx).symm (by rw [blk_eq hx]; exact funext fun q => Bool.or_self (block C x.pub.ch2 x.a q)))
        rw [ev_add, ev_const, ev_mul_left, weight, miss, ← hBL, am]; exact Rat.le_refl
      · have := one ⟨session C w x, tb, none⟩ rfl rfl (fits_session X hx w) (fun _ => false) rfl rfl
        rwa [show miss n (fun _ => false) ψ = ψ by rw [miss, List.filter_eq_nil_iff.2 (by simp)]; rfl, Rat.sub_self, Rat.zero_add] at this

theorem disjoint {ps : List C.Presig} (h : clash C (ps.map (·.pub)) = false) (i j q) (a : blk ps i q = true) (b : blk ps j q = true) : i = j := by
  have hi := (blk_tag a).2; have hj := (blk_tag b).2
  rw [blk_eq (List.getElem?_eq_getElem hi)] at a; rw [blk_eq (List.getElem?_eq_getElem hj)] at b
  simp only [clash, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h
  have k := List.pairwise_iff_getElem.1 (List.pairwise_map.1 (List.pairwise_map.1 h.2))
  exact Nat.le_antisymm (Nat.le_of_not_lt fun l => k j i hj hi l (block_inj b a).1) (Nat.le_of_not_lt fun l => k i j hi hj l (block_inj a b).1)

theorem cost_nonneg (K k) : 0 ≤ cost K k := by
  have := (rate k).1; unfold cost; generalize (1 / 2 ^ k : Rat) = p at *; grind

theorem join_le {K a b c e f e' f' : Rat} (hK : 0 ≤ K) (h : Close c a (K / 2 + 5 / 4) e) (k : Close c b (K / 2 + 5 / 4) f)
    (he : e ≤ e') (hf : f ≤ f') : a ≤ 2 * b + 2 * (K + 5 / 2) * (e' + (f' + 0)) := by
  have := (h.symm.trans k).le (by grind)
  have := Rat.mul_le_mul_of_nonneg_left (add_le he hf) hK
  grind

end Damp

open Damp in
theorem inspect_le (strong) (A : C.QPreForger) (pk) {xs : List (C.Presig × Cache C.P.M)} (hx : ∀ x ∈ xs, ∀ e ∈ x.2, e.1.tag = .H21)
    {K : Nat} (hK : xs.length ≤ 2 ^ K) (H0) : Late fun n =>
    val23 C H0 (playEarly C false strong A pk xs) ≤ 2 * val23 C H0 (playEarly C true strong A pk xs) +
      2 * ((K : Rat) + 5 / 2) * lsum [false, true] fun w => lsum (List.range (K + 1)) fun k =>
        cost K k * (mapList (choose C w k) xs).ev H0 (hit C n H0 (·.has false) A pk) := by
  obtain ⟨n0, h0⟩ := (val23_eq (playEarly C false strong A pk xs)).and (val23_eq (playEarly C true strong A pk xs))
  refine ⟨n0 + (12 * C.P.lam + 96), fun n hn => ?_⟩
  dsimp only
  rw [(h0 n (by omega)).1, (h0 n (by omega)).2]; clear h0
  have pubs := fun w k => all_map (fun x => (choose_all (C := C) w k x).mono fun _ h => h.1) xs
  have firsts := fun w k => all_map (fun x => (choose_all (C := C) w k x).mono fun _ h => h.2) xs
  cases cl : clash C (xs.map (·.1.pub))
  case true =>
    have e : ∀ w k, (mapList (choose C w k) xs).ev H0 (hit C n H0 (·.has false) A pk) = 0 := fun w k =>
      (ev_congr_on (pubs w k) (g := fun _ => 0) fun cs h => by rw [hit, h, ite_eq_left cl]).trans (ev_const ..)
    have z : ∀ w, acc (playEarly C w strong A pk xs) = fun _ => 0 := fun w => by
      rw [playEarly, ite_eq_left cl]; exact funext fun _ => Rat.zero_mul _
    simp only [e, z, Es_const, Rat.mul_zero, lsum_zero, Rat.add_zero, Rat.le_refl]
  let X : Setup C (Bits × Bits) :=
    { pk := pk, ps := xs.map (·.1), BL := fun j => (pts23 n).filter (blk (xs.map (·.1)) j)
      g := fun r s H => (C.verifyBits' pk r.1 r.2).ev H fun ok => b2r (ok && C.isFresh strong s r.1 r.2)
      g01 := fun _ _ _ => ⟨ev_nonneg _ _ fun _ => (b2r_range _).1, ev_le _ _ fun _ => (b2r_range _).2⟩
      sub := fun j q h => (List.mem_filter.1 h).2
      pts := fun j p hp mu c => List.mem_filter.2 ⟨mem_pts23.2 ⟨rfl, by simp [pt, Ctx.z3']; omega⟩, by rw [blk_eq hp, block_pt]⟩
      disj := disjoint (by rw [List.map_map]; exact cl) }
  have hB : ∀ j, ∀ q ∈ X.BL j, q ∈ pts23 n := fun _ _ h => (List.mem_filter.1 h).1
  have other : ∀ q : Query, q.tag ≠ .H21 → (xs.flatMap (·.2)).lookup q = none := fun q h => lookup_eq_none_iff'.2 fun y k => by
    obtain ⟨x, a, b⟩ := List.mem_flatMap.1 k; exact h (hx x a _ b)
  have hc : Clear X (xs.flatMap (·.2)) [] := fun j _ q h => other q (by rw [tag_of X h]; decide)
  have hV : ∀ w H, X.V w (A.run pk) {} H (qinit _) = acc (play C strong A pk (X.ps.map (session C w))) H := fun w H => by
    simp only [acc, play, run_bind, run_ofProg, wins, ev_bind, ev_pure]
    refine congrArg _ (funext fun r => funext fun χ => ?_)
    rw [ev_lift (ev_askOver _ H)]; rfl
  have start : ∀ w, Es (pts23 n) (acc (playEarly C w strong A pk xs)) H0 =
      G (pts23 n) H0 X.BL 0 1 0 (tr X w (A.run pk) { prog := xs.flatMap (·.2) }) fun _ => qinit _ := fun w => Es_congr fun H => by
    refine Eq.trans ?_ (shift X w 0 1 0 (fun z => other ⟨.H20, z⟩ nofun) (A.run pk) {} (xs.flatMap (·.2)) hc (fun _ => rfl) (fun _ => qinit _) H)
    rw [undamped, hV, playEarly, ite_eq_right (by simp [cl]), acc, Sim.run_overwrite, List.map_map]; rfl
  have lad := fun w => ladder H0 hB (lim_all X w (A.run pk) { prog := xs.flatMap (·.2) }) (fun _ => qinit _) (K := K) (by simpa [X] using hK)
  have l0 := lad false
  rw [damped X hB (fun _ h => (mem_pts23.1 h).1) H0 _ _ hc] at l0
  rw [start, start]
  refine join_le Rat.natCast_nonneg l0 (lad true) ?_ ?_
  all_goals
    refine lsum_mono fun k _ => Rat.mul_le_mul_of_nonneg_left ?_ (Damp.cost_nonneg K k)
    refine Rat.le_trans ?_ (ev_mono_on (f := fun cs => firstHit C n H0 (·.has false) pk cs (A.run pk) { prog := xs.flatMap (·.2) } fun _ => qinit _)
      ((pubs _ k).and (firsts _ k)) fun cs h => ?_)
    · refine link X (fun _ => rfl) H0 ((pubs _ k).mono fun cs h => ?_) (fun j x h => ?_) _ _ hc id (fun _ h => h) (fun _ _ _ => rfl) _
      · unfold Pubs; rw [List.map_map]; exact h
      · rw [List.getElem?_map] at h
        obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨y.2, redraw H0 _ e⟩
    · rw [hit, h.1, ite_eq_right (by simp [cl]), List.flatMap_def (l := cs), h.2]; exact Rat.le_refl

end Faest.Tight
