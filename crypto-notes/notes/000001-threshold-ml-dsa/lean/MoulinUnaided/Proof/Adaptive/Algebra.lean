import MoulinUnaided.Proof.Adaptive.Link
/-! # Sums of messages, and the step at a corruption -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open _root_.Adaptive.Lead (Match left)
variable {c : Committee τ} {l rem : List ℕ} {K : Point} {pt pt' : ℕ → Point} {x x' : Session} {H : Finset ℕ} {tot : BatchShare}
  {top : Elem}

theorem Set'.nonempty (few : Few c l) {S : Finset ℕ} (s : Set' c l rem S H) : (left H rem).Nonempty := by
  obtain ⟨j, hj, hb⟩ := exists_honest (bad := (· ∈ l)) (by convert few.2) s.sub s.big
  exact ⟨j, by rw [s.last]; exact mem_filter.2 ⟨hj, hb⟩⟩
theorem Set'.mem_of {S : Finset ℕ} (s : Set' c l rem S H) {j : ℕ} (hj : j ∈ H) (n : j ∉ left H rem) : j ∈ l := by
  by_contra h
  exact n (by rw [s.last]; exact mem_filter.2 ⟨s.inside hj, h⟩)
theorem Set'.not_mem {S : Finset ℕ} (s : Set' c l rem S H) {j : ℕ} (hj : j ∈ left H rem) : j ∉ l := by
  rw [s.last] at hj; exact (mem_filter.1 hj).2
/-- The weights of the honest parties recover the shared value. -/
theorem Set'.recover {F' V : Type} [_root_.Field F'] [AddCommGroup V] [Module F' V] (hK : Apart F') (few : Few c l)
    {S : Finset ℕ} (s : Set' c l rem S H) (v : V) :
    ∑ j ∈ H, lagrange F' c.parties S j • vanish F' c (· ∈ l) j • v = v := by
  have e := sum_lagrange_vanish_smul (bad := (· ∈ l)) hK few.1 (by convert few.2) s.sub s.big v
  refine Eq.trans (sum_subset (s₁ := left H rem) (_root_.Adaptive.Lead.left_subset _ _) fun j hj n => ?_).symm ?_
  · rw [vanish_bad (bad := (· ∈ l)) hK few.1 (s.sub (s.inside hj)) (s.mem_of hj n), zero_smul, smul_zero]
  · rw [s.last]; convert e

/-- The public constants that the least party of the set adds. -/
def const (k : Size) (first : Bool) : Place → Val
  | .one r => Field.W.of (if first then r.dw r.a else 0)
  | .two r _ p => Field.v.of (if first then vConst k.row p.c r.D.1 else 0)
  | _ => 0
theorem message_split (x : Session) (ps : Finset ℕ) (q : Point) (j : ℕ) (p : Place) :
    x.message ps q j p = lin x.k (x.part j).share (lagrange Fp ps x.S j • q.1) p + const x.k (∀ i ∈ x.S, j ≤ i) p +
      x.own (x.padded ps q j) (x.part j).dithers p := by
  cases p with
  | load => simp only [Session.message, lin, const, Session.own, add_zero]; rw [← BatchShare.first_packed, zero_add]
  | check => simp only [Session.message, lin, const, Session.own, add_zero]
  | one => simp only [Session.message, lin, const, Session.own, add_zero, Attempt.openW]; exact Field.of_add ..
  | two => simp only [Session.message, lin, const, Session.own, add_zero]; exact Field.of_add ..
  | three => simp only [Session.message, lin, const, Session.own, add_zero, Attempt.openCheck]
  | four => simp only [Session.message, lin, const, Session.own, add_zero, Attempt.respond]; rw [add_comm]; exact Field.of_add ..
  | _ => simp only [Session.message, lin, const, Session.own, add_zero]
theorem lin_add (k : Size) (s s' : BatchShare) (h h' : Auth) (p : Place) :
    lin k (s + s') (h + h') p = lin k s h p + lin k s' h' p := by
  cases p with
  | load => simp only [lin]; rw [← BatchShare.first_add, add_zero]
  | check => simp only [lin, BatchShare.check_add]; exact Field.of_add ..
  | one => simp only [lin, Prod.snd_add, Pi.add_apply]; exact Field.of_add ..
  | two => simp only [lin, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, sum_add_distrib]; exact Field.of_add ..
  | three => simp only [lin, Prod.snd_add, Prod.fst_add, Pi.add_apply, Cover.masked_add]; exact Field.of_add ..
  | four => simp only [lin, Prod.snd_add, Prod.fst_add, Pi.add_apply, Cover.shares_cover_add]; exact Field.of_add ..
  | _ => simp only [lin, add_zero]
def linHom (k : Size) (p : Place) : BatchShare × Auth →+ Val := .mk' (fun z => lin k z.1 z.2 p) fun _ _ => lin_add ..
theorem own_congr (hk : x'.k = x.k) (hA : x'.A = x.A) (u : Pads) (e : Fin 8 → Fin 4 → Pair) (p : Place) :
    x'.own u e p = x.own u e p := by
  cases p <;> simp only [Session.own, hk, hA]

/-- The real sum is the reduction's sum, less the own part of the least honest party, plus the message on the totals. -/
theorem Link.sum (few : Few c l) (s : Set' c l rem x.S H) (P : Points c l K pt pt') (L : Link c.parties pt pt' x x' H rem tot top)
    (p : Place) (hp : p.name.1 = false) : ∑ j ∈ H, x.message c.parties (pt j) j p + lin x.k x.rest 0 p =
      ∑ j ∈ H, x'.message c.parties (pt' j) j p + lin x'.k x'.rest 0 p + (lin x.k tot K.1 p + x.own top.1 top.2 p -
        x'.own (x'.padded c.parties (pt' (lead H)) (lead H)) (x'.part (lead H)).dithers p) := by
  have hne := s.nonempty few
  have hh : lead (left H rem) ∈ H := _root_.Adaptive.Lead.left_subset _ _ (_root_.Adaptive.Lead.lead_mem hne)
  have hl : lead H ∈ H := _root_.Adaptive.Lead.lead_mem ⟨_, hh⟩
  have e1 : ∑ j ∈ H, lin x.k (x.part j).share (lagrange Fp c.parties x.S j • (pt j).1) p =
      ∑ j ∈ H, lin x.k (x'.part j).share (lagrange Fp c.parties x.S j • (pt' j).1) p + lin x.k 0 K.1 p := by
    have a : ∀ j ∈ H, lin x.k (x.part j).share (lagrange Fp c.parties x.S j • (pt j).1) p =
        lin x.k (x'.part j).share (lagrange Fp c.parties x.S j • (pt' j).1) p +
          linHom x.k p (0, lagrange Fp c.parties x.S j • vanish Fp c (· ∈ l) j • K.1) := fun j hj => by
      rw [L.share j hj, P j, if_pos (s.sub (s.inside hj)), Prod.fst_add, smul_add]
      conv_lhs => rw [← add_zero (x'.part j).share, lin_add]
      rfl
    rw [sum_congr rfl a, sum_add_distrib, ← map_sum, ← prod_mk_sum, s.recover apart_Fp few, sum_const_zero]; rfl
  have e3 : lin x.k 0 K.1 p + lin x.k x.rest 0 p = lin x.k x'.rest 0 p + lin x.k tot K.1 p := by
    rw [← lin_add, ← lin_add, L.rest, zero_add, zero_add, add_zero]
  have e2 : ∑ j ∈ H, x.own (x.padded c.parties (pt j) j) (x.part j).dithers p =
      ∑ j ∈ H, x.own (x'.padded c.parties (pt' j) j) (x'.part j).dithers p + (x.own top.1 top.2 p -
        x.own (x'.padded c.parties (pt' (lead H)) (lead H)) (x'.part (lead H)).dithers p) := by
    have m := L.elems.sum (fun e : Elem => x.own e.1 e.2 p) hne
    rw [← add_sum_erase _ _ hh, ← add_sum_erase _ _ hl, ← L.top]
    simp only [Session.elem, ← lead_eq] at m ⊢
    rw [m]; abel
  simp only [message_split, sum_add_distrib, L.S, L.k, own_congr L.k L.A]
  rw [e1, e2, show lin x.k x.rest 0 p = lin x.k x'.rest 0 p + lin x.k tot K.1 p - lin x.k 0 K.1 p by rw [← e3]; abel]; abel
theorem check_zero (D : Auth) : (0 : BatchShare).check D = 0 := by
  have := BatchShare.check_add 0 0 D
  rw [add_zero] at this
  exact left_eq_add.1 this
/-- What a party counts at a check. -/
theorem Link.tally (L : Link c.parties pt pt' x x' H rem tot top) (H' : Finset ℕ) (sid : ℕ) (D : Auth) (dw : Slot → Fin 768 → Fp) :
    ∑ j ∈ H', x.message c.parties (pt j) j (.check sid D dw) .masked + x.rest.check D =
      ∑ j ∈ H', x'.message c.parties (pt' j) j (.check sid D dw) .masked + x'.rest.check D + tot.check D := by
  have a : ∀ j ∈ H', x.message c.parties (pt j) j (.check sid D dw) .masked =
      x'.message c.parties (pt' j) j (.check sid D dw) .masked := by
    intro j _
    simp only [Session.message]
    by_cases m : j ∈ H
    · rw [L.share j m]
    · rw [L.shown j m]
  rw [sum_congr rfl a, L.rest, BatchShare.check_add, add_assoc]

/-- `Match` reads the simulator's elements inside `H` alone. -/
theorem match_congr_right {X : Type} {rem : List ℕ} {H : Finset ℕ} {E E' E₂ : ℕ → X} (m : Match rem H E E')
    (hne : (left H rem).Nonempty) (e : ∀ k ∈ H, E₂ k = E' k) : Match rem H E E₂ := by
  induction rem generalizing H with
  | nil => exact fun k hk hl => (m k hk hl).trans (e k hk).symm
  | cons i rem ih =>
    rw [_root_.Adaptive.Lead.left_cons] at hne
    refine ⟨fun hi => (m.1 hi).trans (e _ ?_).symm, ih m.2 hne fun k hk => e k (mem_of_mem_erase hk)⟩
    unfold _root_.Adaptive.Lead.donor
    split_ifs
    · exact mem_of_mem_erase (_root_.Adaptive.Lead.lead_mem (hne.mono (_root_.Adaptive.Lead.left_subset _ _)))
    · exact hi
theorem Part.ext' {a b : Part} (h1 : a.share = b.share) (h2 : a.pads = b.pads) (h3 : a.dithers = b.dithers) : a = b := by
  cases a; cases b; simp_all
/-- The corruption of a party of `H`. -/
theorem Link.give {i : ℕ} (few : Few c l) (s : Set' c l (i :: rem) x.S H) (hl : i ∈ l) (P : Points c l K pt pt')
    (L : Link c.parties pt pt' x x' H (i :: rem) tot top) (hi : i ∈ H) :
    Link c.parties pt pt' x (x'.give c.parties pt' i (donor H i)) (H.erase i) rem tot top := by
  have hne := s.nonempty few
  have lc := _root_.Adaptive.Lead.left_cons H i rem
  have part : ∀ j, j ≠ i → (x'.give c.parties pt' i (donor H i)).part j = x'.part j := fun j hj => update_of_ne hj _ _
  refine ⟨L.old, L.S, L.k, L.A, L.pub, fun j hj => ?_, L.rest, ?_, fun j hj => ?_, by rw [← lc]; exact L.top⟩
  · rw [part j (ne_of_mem_erase hj)]; exact L.share j (mem_of_mem_erase hj)
  · refine match_congr_right L.elems.2 (by rw [← lc]; exact hne) fun k hk => ?_
    simp only [Session.elem, Session.padded, part k (ne_of_mem_erase hk)]; rfl
  · by_cases e : j = i
    · subst e
      have hs : (x.part j).share = (x'.part j).share := L.share j hi
      have hp : pt j = pt' j := by
        rw [P j, if_pos (s.sub (s.inside hi)), vanish_bad (bad := (· ∈ l)) apart_Fp few.1 (s.sub (s.inside hi)) hl,
          vanish_bad (bad := (· ∈ l)) apart_Fq few.1 (s.sub (s.inside hi)) hl, zero_smul, zero_smul]
        exact add_zero _
      have m := L.elems.1 hi
      rw [← donor_eq] at m
      have m1 : x.padded c.parties (pt j) j = x'.padded c.parties (pt' (donor H j)) (donor H j) := congrArg Prod.fst m
      have m2 : (x.part j).dithers = (x'.part (donor H j)).dithers := congrArg Prod.snd m
      show x.part j = update x'.part j _ j
      rw [update_self]
      refine Part.ext' hs ?_ m2
      show _ = _ + _ - _
      rw [← m1, Session.padded, Session.padded, hs, hp, L.S]; abel
    · rw [part j e]; exact L.shown j fun m => hj (mem_erase.2 ⟨e, m⟩)
/-- The corruption of a party outside `H`. -/
theorem Link.skip {i : ℕ} (L : Link c.parties pt pt' x x' H (i :: rem) tot top) (hi : i ∉ H) :
    Link c.parties pt pt' x x' H rem tot top := by
  have lc : left H (i :: rem) = left H rem := by rw [_root_.Adaptive.Lead.left_cons, erase_eq_of_notMem hi]
  refine ⟨L.old, L.S, L.k, L.A, L.pub, L.share, L.rest, ?_, L.shown, by rw [← lc]; exact L.top⟩
  have := L.elems.2
  rwa [erase_eq_of_notMem hi] at this
/-- A gift changes no share, so no check share. -/
theorem give_check (x : Session) (ps : Finset ℕ) (pt : ℕ → Point) (i k j : ℕ) {p : Place} (hp : p.isCheck) (y y' : Point) :
    (x.give ps pt i k).message ps y j p = x.message ps y' j p := by
  have : ((x.give ps pt i k).part j).share = (x.part j).share := by
    by_cases e : j = i
    · subst e; simp only [Session.give, update_self]
    · simp only [Session.give, update_of_ne e]
  cases p <;> simp only [Place.isCheck, Bool.false_eq_true] at hp <;> simp only [Session.message, this]

variable {z z' : Keyed} {kt : KeyingShare} {w : Wide ℤ}
theorem klin_add (gen : Bool) (s s' : KeyingShare) (h h' : Auth) (p : Place) :
    klin gen (s + s') (h + h') p = klin gen s h p + klin gen s' h' p := by
  cases p with
  | first => simp only [klin]; rw [← KeyingShare.first_add, add_zero]
  | seed => exact KeyingShare.seed_add ..
  | seedCheck => simp only [klin, KeyingShare.seedCheck_add]; exact Field.of_add ..
  | opened => exact KeyingShare.opened_add ..
  | lastCheck => simp only [klin, KeyingShare.openedCheck_add]; exact Field.of_add ..
  | _ => simp only [klin, add_zero]
def klinHom (gen : Bool) (p : Place) : KeyingShare × Auth →+ Val := .mk' (fun y => klin gen y.1 y.2 p) fun _ _ => klin_add ..
theorem keyed_split (z : Keyed) (held : Auth) (j : ℕ) (p : Place) :
    z.message held j p = klin z.old.isNone (z.share j) held p + z.own (z.wide j) p := by
  cases p with
  | first => simp only [Keyed.message, klin, Keyed.own]; rw [← KeyingShare.first_add, add_zero, zero_add, add_zero]
  | _ => simp only [Keyed.message, klin, Keyed.own, add_zero]
theorem kown_congr (o : z'.old = z.old) (w : Wide ℤ) (p : Place) : z'.own w p = z.own w p := by
  cases p <;> simp only [Keyed.own, o]
/-- The sum in a key session, where the weighted stored shares differ by `M` in all. -/
theorem KLink.sum (L : KLink z z' H rem kt w) (hne : (left H rem).Nonempty) {held held' : ℕ → Auth} {M : Auth}
    (hM : ∑ j ∈ H, held j = ∑ j ∈ H, held' j + M) (p : Place) :
    ∑ j ∈ H, z.message (held j) j p + klin z.old.isNone z.rest 0 p = ∑ j ∈ H, z'.message (held' j) j p +
      klin z'.old.isNone z'.rest 0 p + (klin z.old.isNone kt M p + z.own w p - z'.own (z'.wide (lead H)) p) := by
  have hh : lead (left H rem) ∈ H := _root_.Adaptive.Lead.left_subset _ _ (_root_.Adaptive.Lead.lead_mem hne)
  have hl : lead H ∈ H := _root_.Adaptive.Lead.lead_mem ⟨_, hh⟩
  have e1 : ∑ j ∈ H, klin z.old.isNone (z.share j) (held j) p + klin z.old.isNone z.rest 0 p =
      ∑ j ∈ H, klin z.old.isNone (z'.share j) (held' j) p + klin z.old.isNone z'.rest 0 p + klin z.old.isNone kt M p := by
    show ∑ j ∈ H, klinHom z.old.isNone p (z.share j, held j) + klinHom z.old.isNone p (z.rest, 0) =
      ∑ j ∈ H, klinHom z.old.isNone p (z'.share j, held' j) + klinHom z.old.isNone p (z'.rest, 0) + klinHom z.old.isNone p (kt, M)
    rw [← map_sum, ← map_sum, ← map_add, ← map_add, ← map_add, ← prod_mk_sum H z.share held, ← prod_mk_sum H z'.share held',
      sum_congr rfl L.share, hM, L.rest]
    exact congrArg _ (Prod.ext (add_assoc ..).symm (add_right_comm ..))
  have e2 : ∑ j ∈ H, z.own (z.wide j) p = ∑ j ∈ H, z.own (z'.wide j) p + (z.own w p - z.own (z'.wide (lead H)) p) := by
    have m := L.elems.sum (fun e : Wide ℤ => z.own e p) hne
    rw [← add_sum_erase _ _ hh, ← add_sum_erase _ _ hl, ← L.top]
    simp only [← lead_eq] at m ⊢
    rw [m]; abel
  simp only [keyed_split, sum_add_distrib, L.old, kown_congr L.old]
  rw [add_right_comm, e1, e2]; abel
theorem Points.held (few : Few c l) {S : Finset ℕ} (s : Set' c l rem S H) (P : Points c l K pt pt') :
    ∑ j ∈ H, lagrange Fp c.parties S j • (pt j).1 = ∑ j ∈ H, lagrange Fp c.parties S j • (pt' j).1 + K.1 := by
  have a : ∀ j ∈ H, lagrange Fp c.parties S j • (pt j).1 = lagrange Fp c.parties S j • (pt' j).1 +
      lagrange Fp c.parties S j • vanish Fp c (· ∈ l) j • K.1 := fun j hj => by
    rw [P j, if_pos (s.sub (s.inside hj)), Prod.fst_add, smul_add]
  rw [sum_congr rfl a, sum_add_distrib, s.recover apart_Fp few]
theorem klin_check {p : Place} (hp : p.isCheck) (gen : Bool) (s : KeyingShare) (h h' : Auth) : klin gen s h p = klin gen s h' p := by
  cases p <;> simp only [Place.isCheck, Bool.false_eq_true] at hp <;> rfl
theorem kown_check {p : Place} (hp : p.isCheck) (z : Keyed) (w : Wide ℤ) : z.own w p = 0 := by
  cases p <;> simp only [Place.isCheck, Bool.false_eq_true] at hp <;> rfl
theorem KLink.tally (L : KLink z z' H rem kt w) (H' : Finset ℕ) {p : Place} (hp : p.isCheck) (held held' : ℕ → Auth) :
    ∑ j ∈ H', z.message (held j) j p .masked + klin z.old.isNone z.rest 0 p .masked =
      ∑ j ∈ H', z'.message (held' j) j p .masked + klin z'.old.isNone z'.rest 0 p .masked + klin z.old.isNone kt 0 p .masked := by
  have a : ∀ j ∈ H', z.message (held j) j p .masked = z'.message (held' j) j p .masked := by
    intro j _
    rw [keyed_split, keyed_split, kown_check hp, kown_check hp, L.old, klin_check hp _ _ (held j) (held' j)]
    by_cases m : j ∈ H
    · rw [L.share j m]
    · rw [(L.shown j m).1]
  rw [sum_congr rfl a, L.rest, L.old, add_assoc, ← Pi.add_apply (klin _ z'.rest 0 p), ← klin_add, add_zero]
theorem KLink.give {i : ℕ} (L : KLink z z' H (i :: rem) kt w) (hne : (left H (i :: rem)).Nonempty) (hi : i ∈ H) :
    KLink z (z'.give i (donor H i)) (H.erase i) rem kt w := by
  have lc := _root_.Adaptive.Lead.left_cons H i rem
  have wide : ∀ j, j ≠ i → (z'.give i (donor H i)).wide j = z'.wide j := fun j hj => update_of_ne hj _ _
  refine ⟨L.old, L.S, L.c, fun j hj => L.share j (mem_of_mem_erase hj), L.rest, ?_, fun j hj => ?_, by rw [← lc]; exact L.top⟩
  · exact match_congr_right L.elems.2 (by rw [← lc]; exact hne) fun k hk => wide k (ne_of_mem_erase hk)
  · by_cases e : j = i
    · subst e
      refine ⟨L.share j hi, ?_⟩
      show z.wide j = update z'.wide j _ j
      rw [update_self]; exact L.elems.1 hi
    · rw [wide j e]; exact L.shown j fun m => hj (mem_erase.2 ⟨e, m⟩)
theorem KLink.skip {i : ℕ} (L : KLink z z' H (i :: rem) kt w) (hi : i ∉ H) : KLink z z' H rem kt w := by
  have lc : left H (i :: rem) = left H rem := by rw [_root_.Adaptive.Lead.left_cons, erase_eq_of_notMem hi]
  refine ⟨L.old, L.S, L.c, L.share, L.rest, ?_, L.shown, by rw [← lc]; exact L.top⟩
  have := L.elems.2
  rwa [erase_eq_of_notMem hi] at this
/-- At a check the message reads the shares alone. -/
theorem keyed_check {p : Place} (hp : p.isCheck) (e : z'.share = z.share) (o : z'.old = z.old) (held held' : Auth) (j : ℕ) :
    z'.message held' j p = z.message held j p := by
  rw [keyed_split, keyed_split, kown_check hp, kown_check hp, e, o, klin_check hp _ _ held' held]
/-- The core's first two messages, taken apart. -/
theorem first_split (gen : Bool) (kt : KeyingShare) (w : Wide ℤ) (M : Auth) :
    update (kt.first gen w M + kt.seed) .seed 0 = kt.first gen 0 M + KeyingShare.first 0 gen w 0 ∧
      Field.seed.of ((kt.first gen w M + kt.seed) .seed) = kt.seed := by
  have h0 : kt.first gen w M .seed = 0 := by
    unfold KeyingShare.first
    rw [Pi.add_apply, Field.of_ne (by simp), add_zero]
    split_ifs
    · rfl
    · exact Field.of_ne (by simp) _
  constructor
  · rw [← KeyingShare.first_add, add_zero, zero_add, add_zero]
    funext f
    by_cases e : f = .seed
    · subst e; rw [update_self, h0]
    · rw [update_of_ne e, Pi.add_apply, KeyingShare.seed, Field.of_ne e, add_zero]
  · rw [Pi.add_apply, h0, zero_add, KeyingShare.seed, Field.of_self]

variable {plan : Option (Weights × Finset ℕ)} {done : Bool} {M : Auth} {v : Wide Fq} {d d' : ℕ → Dealt}
theorem Dealts.points (E : Dealts c l plan done M v d d') (D : Auth) (dq : Vec 5 Fq) :
    Points c l (M, v.1) (fun j => ((d j).1 + D, (d j).2.1 + dq)) fun j => ((d' j).1 + D, (d' j).2.1 + dq) := by
  intro j
  simp only [E j]
  split_ifs
  · exact Prod.ext (add_right_comm ..) (add_right_comm ..)
  · simp only [add_zero]
/-- A corrupt party holds the same points on both sides. -/
theorem Dealts.shown (few : Few c l) (E : Dealts c l plan done M v d d') {j : ℕ} (hl : j ∈ l)
    (hp : done = false → ∀ y ∈ plan, j ∈ c.parties → j ∈ y.2) : d j = d' j := by
  rw [E j]
  split_ifs with m
  · have a := vanish_bad (bad := (· ∈ l)) apart_Fp few.1 m hl
    have b := vanish_bad (bad := (· ∈ l)) apart_Fq few.1 m hl
    have s : listShift c l plan done v j = 0 := by
      rcases plan with _ | ⟨g, C⟩
      · simp only [listShift, b, zero_smul]
      · simp only [listShift, b, zero_smul, sub_zero]
        cases done
        · rw [if_neg (by simp), vanish_bad (bad := (· ∈ C)) apart_Fq few.1 m (hp rfl _ rfl m), zero_smul]
        · rfl
    rw [a, b, s, zero_smul, zero_smul]; exact add_zero _
  · exact add_zero _
theorem listing_split (g : Weights) (x : Wide Fq) : listing g x = listing g (x.1, 0) + x.2 := funext fun l => by
  simp only [listing, Pi.add_apply, Pi.zero_apply, add_zero]
theorem Dealts.list {g : Weights} {C : Finset ℕ} (E : Dealts c l (some (g, C)) true M v d d') (j : ℕ) :
    listing g (d j).2 = listing g (d' j).2 := by
  rw [E j]
  split_ifs
  · rw [Prod.snd_add, listing_add, listing_split g (vanish Fq c (· ∈ l) j • v.1, _)]
    have : listing g (vanish Fq c (· ∈ l) j • v.1, 0) = vanish Fq c (· ∈ l) j • listing g (v.1, 0) := by
      rw [← listing_smul, Prod.smul_mk, smul_zero]
    simp only [listShift, if_true, this, zero_sub, add_neg_cancel, add_zero]
  · rw [add_zero]
theorem vanish_filter (K : Type) [_root_.Field K] (c : Committee τ) (bad : ℕ → Prop) (j : ℕ) :
    vanish K c (· ∈ c.parties.filter bad) j = vanish K c bad j := by
  unfold vanish
  congr 1
  ext i; simp only [mem_filter]; tauto
/-- The lists open. -/
theorem Dealts.raise {g : Weights} {bad : ℕ → Prop} (hc : z'.c = c) (E : Dealts c l (some (g, c.parties.filter bad)) false M v d z'.dealt) :
    Dealts c l (some (g, c.parties.filter bad)) true M v d (z'.raise bad (listing g v)).dealt := by
  intro j
  rw [E j]
  simp only [Keyed.raise, hc]
  split_ifs
  · simp only [listShift, vanish_filter, if_true, Bool.false_eq_true, if_false, add_assoc, Prod.mk_add_mk, zero_add, zero_sub,
      sub_eq_add_neg]
  · exact congrArg (· + 0) (add_zero (z'.dealt j)).symm
theorem raise_zero (z : Keyed) (bad : ℕ → Prop) : z.raise bad 0 = z := by
  have : (fun j => z.dealt j + (0, 0, if j ∈ z.c.parties then vanish Fq z.c bad j • (0 : Fin 21 → Fq) else 0)) = z.dealt :=
    funext fun j => by rw [smul_zero, ite_self]; exact add_zero _
  simp only [Keyed.raise, this]
end MoulinUnaided.Adaptive
