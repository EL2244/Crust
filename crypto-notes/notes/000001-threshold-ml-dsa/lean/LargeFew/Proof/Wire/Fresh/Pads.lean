import LargeFew.Proof.Wire.Fresh.Ends
import SeedEngine.Proof.Pads

/-! # Pads: a padded value is uniform, or completes the sum -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly SeedEngine Finset Function Classical
open SeedEngine.Proof.Pad (signed_add signed_zero signed_signed sum_signed)
open MoulinTables (Name)
open scoped ENNReal

section Pairs
variable {ι A : Type} [LinearOrder ι] [AddCommGroup A] {H W : Finset ι} {τ τ' : Sym2 ι → Option A} {t s s' : ι → A} {j : ι} {f : ι → A}
/-- The pads of j, where f gives those that are new. -/
def padSum (H : Finset ι) (τ : Sym2 ι → Option A) (j : ι) (f : ι → A) : A := ∑ l ∈ H.erase j, signed j l ((τ s(j, l)).getD (f l))
/-- The pads that were read are those of the members that have sent, and the values s are the terms t with these pads. -/
structure Padded (H : Finset ι) (W : Set ι) (τ : Sym2 ι → Option A) (t s : ι → A) : Prop where
  read : ∀ l ∈ H, l ∈ W → ∀ l' ∈ H.erase l, τ s(l, l') ≠ none
  back : ∀ e, τ e ≠ none → ∃ l ∈ W, l ∈ e
  sent : ¬ (∀ l ∈ H, l ∈ W) → ∀ l ∈ H, l ∈ W → s l = t l + padSum H τ l 0
variable {W : Set ι}
theorem Padded.last (h : Padded H W τ t s) (hj : j ∈ H) (new : j ∉ W) (all : ∀ l ∈ H.erase j, l ∈ W) :
    t j + padSum H τ j f = ∑ l ∈ H, t l - ∑ l ∈ H.erase j, s l := by
  have e : padSum H τ j f = padSum H τ j 0 := sum_congr rfl fun l hl => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.read l (mem_of_mem_erase hl) (all l hl) j (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hj⟩))
    rw [Sym2.eq_swap, hy]; rfl
  have z : ∑ l ∈ H, padSum H τ l 0 = 0 := sum_signed H fun e => (τ e).getD 0
  rw [e, sum_congr rfl fun l hl => h.sent (fun a => new (a j hj)) l (mem_of_mem_erase hl) (all l hl), sum_add_distrib, ← add_sum_erase H t hj,
    eq_neg_of_add_eq_zero_left ((add_sum_erase H _ hj).trans z)]
  abel
/-- The part of the pads of j that is new. -/
def newPads (H : Finset ι) (τ : Sym2 ι → Option A) (j : ι) : (ι → A) →+ A :=
  .mk' (fun f => ∑ l ∈ H.erase j, if τ s(j, l) = none then signed j l (f l) else 0) fun f f' => by
    simp only [← sum_add_distrib, Pi.add_apply, signed_add]; exact sum_congr rfl fun l _ => by split_ifs <;> simp
theorem padSum_eq : padSum H τ j f = padSum H τ j 0 + newPads H τ j f := by
  simp only [padSum, newPads, AddMonoidHom.mk'_apply, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by cases τ s(j, l) <;> simp [signed_zero]
theorem Padded.onto (h : Padded H W τ t s) (new : j ∉ W) (some : ¬ ∀ l ∈ H.erase j, l ∈ W) : Surjective (newPads H τ j) := fun y => by
  push Not at some
  obtain ⟨l, hl, out⟩ := some
  have : τ s(j, l) = none := by_contra fun n => by
    obtain ⟨a, ha, m⟩ := h.back _ n
    rcases Sym2.mem_iff.1 m with rfl | rfl; exacts [new ha, out ha]
  refine ⟨Pi.single l (signed j l y), (sum_eq_single_of_mem l hl fun b _ ne => ?_).trans ?_⟩
  · simp [ne, signed_zero]
  · simp [this, signed_signed]
theorem Padded.next (h : Padded H W τ t s) (hj : j ∈ H) (a : ∀ l ∈ H.erase j, τ' s(j, l) = some ((τ s(j, l)).getD (f l)))
    (b : ∀ e, (∀ l ∈ H.erase j, e ≠ s(j, l)) → τ' e = τ e) (c : ∀ l, l ≠ j → s' l = s l) (d : ¬ (∀ l ∈ H.erase j, l ∈ W) → s' j = t j + padSum H τ j f) :
    Padded H (insert j W) τ' t s' := by
  have keep (e y) (q : τ e = some y) : τ' e = some y := by
    by_cases n : ∀ l ∈ H.erase j, e ≠ s(j, l)
    · rw [b e n, q]
    · push Not at n; obtain ⟨l, hl, rfl⟩ := n; rw [a l hl, q]; rfl
  refine ⟨fun l hl m l' hl' => ?_, fun e n => ?_, fun n l hl m => ?_⟩
  · rcases m with rfl | m
    · simp [a l' hl']
    · obtain ⟨y, q⟩ := Option.ne_none_iff_exists'.1 (h.read l hl m l' hl'); simp [keep _ _ q]
  · by_cases q : ∀ l ∈ H.erase j, e ≠ s(j, l)
    · obtain ⟨l, m, hl⟩ := h.back e (b e q ▸ n); exact ⟨l, .inr m, hl⟩
    · push Not at q; obtain ⟨l, -, rfl⟩ := q; exact ⟨j, .inl rfl, Sym2.mem_mk_left ..⟩
  · by_cases q : l = j
    · subst q
      rw [d fun all => n fun l' hl' => (eq_or_ne l' l).imp_right fun ne => all l' (mem_erase.2 ⟨ne, hl'⟩)]
      exact congrArg _ (sum_congr rfl fun l' hl' => by rw [a l' hl']; rfl)
    · have m := m.resolve_left q
      rw [c l q, h.sent (fun all => n fun l' hl' => .inr (all l' hl')) l hl m]
      refine congrArg _ (sum_congr rfl fun l' hl' => ?_)
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (h.read l hl m l' hl')
      rw [keep _ _ e, e]
theorem Padded.away {j} (h : Padded H W τ t s) (hj : j ∉ H) (c : ∀ l, l ≠ j → s' l = s l) : Padded H (insert j W) τ t s' :=
  ⟨fun l hl m => h.read l hl (m.resolve_left fun e => hj (e ▸ hl)), fun e n => let ⟨l, m, hl⟩ := h.back e n; ⟨l, .inr m, hl⟩, fun n l hl m => by
    have q : l ≠ j := fun e => hj (e ▸ hl)
    rw [c l q, h.sent (fun all => n fun l' hl' => .inr (all l' hl')) l hl (m.resolve_left q)]⟩
theorem Padded.congr {t'} (h : Padded H W τ t s) (e : ∀ l ∈ H, l ∈ W → t' l = t l) : Padded H W τ t' s :=
  ⟨h.read, h.back, fun n l hl m => by rw [e l hl m, h.sent n l hl m]⟩
end Pairs

theorem each_unif {A : Type} [Fintype A] [Nonempty A] {n : ℕ} : each n (fun _ => unif A) = unif (Fin n → A) := by
  induction n with
  | zero => exact ext_mean fun φ => by rw [each_zero, mean_pure', show φ = fun _ => φ Fin.elim0 from funext fun f => congrArg φ (Subsingleton.elim ..), mean_const]
  | succ n ih => exact ext_mean fun φ => by rw [each_succ, ih, ← mean_unif_congr (Fin.consEquiv fun _ => A), mean_unif_prod]; simp [Fin.consEquiv]
theorem each_mapP {α β : Type} {n : ℕ} (q : Fin n → PMF α) (f : Fin n → α → β) : each n (fun i => (q i).map (f i)) = (each n q).map fun v i => f i (v i) := by
  induction n with
  | zero => exact ext_mean fun φ => by simp only [each_zero, mean_pure', mean_map]; exact congrArg φ (Subsingleton.elim ..)
  | succ n ih =>
    refine ext_mean fun φ => ?_
    simp only [each_succ, ih, mean_bind', mean_map, mean_pure']
    refine mean_congr _ fun a _ => mean_congr _ fun v _ => congrArg φ (funext fun i => ?_)
    refine Fin.cases rfl (fun _ => rfl) i

variable {p : Profile} {R : Rings p} (g : Outer R) {C : Finset p.Helper} (C' : Finset p.Helper) {Cs : Finset p.Signer} {k : ℕ}
variable (C) in
/-- The terms d_a from uniform values u. -/
def pickTerms (t : p.Req → Name → p.Helper → Vec 6 Fq) (done : Set p.Helper) (Ω : Name → Vec 6 Fq) (a : p.Helper) (x : p.Req)
    (u : Fin p.most → Slot R → Vec 6 Fq) (b : Fin p.most) (s : Slot R) : Vec 6 Fq := let n := nameOf x.attempts b s; let O := (makers C x n).erase a
  if b ∈ x.groups ∧ s.val < x.slots then (if a ∉ makers C x n then 0 else if ∀ l ∈ O, l ∈ done then Ω n - ∑ l ∈ O, t x n l else u b s) else 0
theorem draws_eq (t done Ω a x) : draws (R := R) C t done Ω a x = (unif _).map (pickTerms C t done Ω a x) := by
  have c {α β : Type} (q : PMF α) (y : β) : (pure y : PMF β) = q.map fun _ => y := ext_mean fun φ => by simp
  rw [← each_unif]
  simp only [← each_unif (n := R.κ)]
  refine Eq.trans ?_ (each_mapP _ fun b (w : Slot R → Vec 6 Fq) => pickTerms C t done Ω a x (fun _ => w) b)
  refine congrArg (each p.most) (funext fun b => ?_)
  refine Eq.trans ?_ (each_mapP _ fun s (w : Vec 6 Fq) => pickTerms C t done Ω a x (fun _ _ => w) b s)
  refine congrArg (each R.κ) (funext fun s => ?_)
  simp only [pickTerms]
  split_ifs
  exacts [c _ _, (PMF.map_id _).symm, c _ _, c _ _]
theorem name_inj {b g g' s s' : ℕ} (h : nameOf b g s = nameOf b g' s') : g = g' ∧ s = s' := by simpa [Nat.pair_eq_pair] using h
theorem kept_at (x : p.Req) (d : Fin p.most → Slot R → Vec 6 Fq) (b : Fin p.most) (s : Slot R) :
    ∑ g, ∑ s' with nameOf x.attempts b s = nameOf x.attempts g.val s'.val, d g s' = d b s := by
  rw [sum_eq_single b (fun g _ ne => sum_eq_zero fun s' h => (ne (Fin.ext (name_inj (mem_filter.1 h).2).1.symm)).elim) (by simp),
    sum_eq_single_of_mem s (by simp) fun s' h ne => (ne (Fin.ext (name_inj (mem_filter.1 h).2).2.symm)).elim]
theorem sum_noise {J : Job R} {x : p.Req} (hJ : J.Ok C x) {n} (hn : n ∈ x.allAttempts) :
    ∑ l ∈ makers C x n, noiseOf J x l n = Common.image J.key.1.2 (∑ t, J.vault.noise x n t) := by
  simp only [noiseOf, ← image_sum]
  congr 1
  rw [sum_fiberwise_eq_sum_filter, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with c; rfl
  exact ((hJ n hn t).1 (by simpa [makers] using c)).symm

variable (C Cs) in
structure Tied (h : Full R) (B : Sum.Rec R) (T : Bits R) (M : Sums R) : Prop where
  step : ∀ v, Padded (hon Cs v) (B.who v) (fun e => T ⟨.pad, v, e⟩) (termOf g C (h ⟨.streams, v.list.coin.1⟩) v) (M.sent v)
  hand : ∀ x n, Padded (makers C x n) {l | (l, x) ∈ B.handed ∧ n ∈ x.allAttempts} (fun e => T ⟨.maker, x, n, e⟩)
    (fun l => ((B.jobs x).map fun J => noiseOf J x l n).getD 0) (M.terms x n)
def isPad : Sort' → Prop | .pad | .maker => True | _ => False
theorem via_guardsFor (F : Sort' → Prop) (h : Full R) (a : ¬ F .cover) (b : ¬ F .key) (c : ¬ F .screen) (d : ¬ F .factor) (x : p.Req) :
    (guardsFor x).via (pin (fun z => F z.1) h) = pure (guardsOf x (gdOf h)) := by
  simp only [guardsFor, guardsAt, via_map, via_bind, many_out F h a, many_out F h b, many_out F h c, many_out F h d, pure_bind, via_pure, map_pure]
  congr 1; funext o s
  simp only [curry, guardsOf, gdOf]; split_ifs <;> rfl
variable (C Cs) in
def Pair (h : Full R) (B : Sum.Rec R) (s : Unit × Bits R) (t : St R × Bits R) : Prop := Good C Cs B ∧ t.1.2 = B.jobs ∧ Tied g C Cs h B s.2 t.1.1
theorem pad_hand (ok : Fine R C Cs C') (h : Full R) {B : Sum.Rec R} {a' x J Ω done} {T T' M} (a : B.Allows C Cs k (.hand a' x J Ω done)) (gd : Good C Cs B) (e : Tied g C Cs h B T M) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair g C Cs h (B.after (.hand a' x J Ω done) r.1) r.2 r'.2) 1 0
      (under (ro (fair R)) (fun x s => (padded g C C' Cs x s).via (pin (fun z => isPad z.1) h)) (.hand a' x J Ω done) ((), T))
      (under (ro (fair R)) (fun x s => (board g C Cs (code₁ g C C' Cs) x s).via (pin (fun z => (fun _ => False) z.1) h)) (.hand a' x J Ω done) ((M, B.jobs), T')) := by
  have ga := good_after gd a
  have o₁ {x} := one_out isPad h (k := .streams) id x
  have o₂ {x} := one_out (fun _ => False) h (k := .streams) id x
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, rfl⟩ := id a
  obtain ⟨fill, law, fl⟩ := many_law .maker (Pads (R := R) C a' x) (fun z => (x, nameOf x.attempts z.1 z.2.1, s(a', z.2.2))) (by
    rintro ⟨b, s, l⟩ ⟨b', s', l'⟩ - - q
    obtain ⟨q₀, q₃⟩ := Prod.mk.inj (Prod.mk.inj q).2
    obtain ⟨q₁, q₂⟩ := name_inj q₀
    exact Prod.ext (Fin.ext q₁) (Prod.ext (Fin.ext q₂) (Sym2.congr_right.1 q₃))) T
  simp only [under, padded, board, code₁, via_bind, via_map, via_sample, via_guardsFor isPad h id id id id, via_guardsFor (fun _ => False) h id id id id,
    o₁, o₂, pure_bind, map_pure, many_in isPad h (k := .maker) trivial, _root_.Common.lawWith_map, lawWith_sample, law, draws_eq, PMF.map_comp]
  let τ (n) (e) := T ⟨.maker, x, n, e⟩
  let Free (b : Fin p.most) (s : Slot R) : Prop := let n := nameOf x.attempts b s
    (b ∈ x.groups ∧ s.val < x.slots) ∧ a' ∈ makers C x n ∧ ¬ ∀ l ∈ (makers C x n).erase a', (l, x) ∈ B.handed
  let L : (Fin p.most × Slot R × p.Helper → Vec 6 Fq) →+ Fin p.most → Slot R → Vec 6 Fq := .mk' (fun f b s => let n := nameOf x.attempts b s
    if Free b s then newPads (makers C x n) (τ n) a' fun l => f (b, s, l) else f (b, s, a')) fun f f' => by
      funext b s; simp only [Pi.add_apply]; split_ifs; exacts [map_add (newPads _ _ _) (fun l => f (b, s, l)) _, rfl]
  have onto : Surjective L := fun y => by
    have this (b : Fin p.most) (s : Slot R) : ∃ w : p.Helper → Vec 6 Fq, (if Free b s then newPads (makers C x (nameOf x.attempts b s)) (τ (nameOf x.attempts b s)) a' w else w a') = y b s := by
      split_ifs with c
      · exact (e.hand x _).onto (fun m => a₂ m.1) (fun all => c.2.2 fun l hl => (all l hl).1) _
      · exact ⟨fun _ => y b s, rfl⟩
    choose w hw using this
    exact ⟨fun z => w z.1 z.2.1 z.2.2, funext fun b => funext fun s => hw b s⟩
  let c (b : Fin p.most) (s : Slot R) := let n := nameOf x.attempts b s; noiseOf J x a' n + padSum (makers C x n) (τ n) a' 0
  have tj (n) (hn : n ∈ x.allAttempts) (l) : (((B.jobs x).or (some J)).map fun J => noiseOf J x l n).getD 0 = noiseOf J x l n := by
    cases q : B.jobs x with
    | none => rfl
    | some J' => simp only [Option.some_or, Option.map_some, Option.getD_some, noiseOf, (a₅ J' q).1, ((a₅ J' q).2.2.1 n hn).2]
  have old (n) (hn : n ∈ x.allAttempts) : Padded (makers C x n) {l | (l, x) ∈ B.handed ∧ n ∈ x.allAttempts} (τ n) (noiseOf J x · n) (M.terms x n) :=
    (e.hand x n).congr fun l _ m => by
      obtain ⟨J', q⟩ := Option.ne_none_iff_exists'.1 (gd.handed _ _ m.1).2
      rw [← tj n hn, q]; rfl
  refine Coupled.map ((couple_affine L onto c).mono ?_ le_rfl le_rfl)
  rintro f _ rfl
  have val (b : Fin p.most) (s : Slot R) (hb : b ∈ x.groups ∧ s.val < x.slots) (ha : a' ∈ makers C x (nameOf x.attempts b s)) :
      padTerms C J a' x (got (k := .maker) T (Pads (R := R) C a' x) (fun z => (x, nameOf x.attempts z.1 z.2.1, s(a', z.2.2))) f) b s =
        noiseOf J x a' (nameOf x.attempts b s) + padSum (makers C x (nameOf x.attempts b s)) (τ (nameOf x.attempts b s)) a' fun l => f (b, s, l) := by
    simp only [padTerms, if_pos hb, if_pos ha, padSum]
    exact congrArg _ (sum_congr rfl fun l hl => congrArg _ (if_pos ⟨hb, ha, hl⟩))
  have same : padTerms C J a' x (got (k := .maker) T (Pads (R := R) C a' x) (fun z => (x, nameOf x.attempts z.1 z.2.1, s(a', z.2.2))) f) =
      pickTerms C M.terms {l | l = a' ∨ (l, x) ∈ B.handed} Ω a' x (c + L f) := by
    funext b s
    by_cases hb : b ∈ x.groups ∧ s.val < x.slots; swap; simp only [padTerms, pickTerms, if_neg hb]
    by_cases ha : a' ∈ makers C x (nameOf x.attempts b s); swap; simp only [padTerms, pickTerms, if_neg ha, if_pos ha, ite_self]
    have hn := mem_all hb.1 hb.2
    rw [val b s hb ha, pickTerms, if_pos hb, if_neg (not_not.2 ha)]
    split_ifs with all
    · rw [(old _ hn).last ha (fun m => a₂ m.1) fun l hl => ⟨(all l hl).resolve_left (ne_of_mem_erase hl), hn⟩, sum_noise a₄ hn, a₆ _ hn]
    · rw [padSum_eq, ← add_assoc]
      exact congrArg _ (if_pos ⟨hb, ha, fun q => all fun l hl => .inr (q l hl)⟩).symm
  refine ⟨congrArg (Prod.mk _) same, ga 0, rfl, fun v => ?_, fun x' n => ?_⟩
  · have : (fun z => fill f ⟨.pad, v, z⟩) = fun z => T ⟨.pad, v, z⟩ := funext fun z => (fl f).2 _ fun _ _ => by simp
    exact this ▸ e.step v
  by_cases q : x' = x; swap
  · have : {l | (l, x') ∈ insert (a', x) B.handed ∧ n ∈ x'.allAttempts} = {l | (l, x') ∈ B.handed ∧ n ∈ x'.allAttempts} := by ext l; simp [q]
    have t : (fun z => fill f ⟨.maker, x', n, z⟩) = fun z => T ⟨.maker, x', n, z⟩ := funext fun z => (fl f).2 _ fun _ _ => by simp [q]
    simpa only [comp, Sum.Rec.after, this, noted, update_of_ne q, t] using e.hand x' n
  subst q
  simp only [comp, Sum.Rec.after, noted, update_self]
  by_cases hn : n ∈ x'.allAttempts; swap
  · refine ⟨by simp [hn], fun z m => ?_, by simp [hn]⟩
    rw [(fl f).2 _ fun y hy q => hn (by
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at q; exact q.1 ▸ mem_all hy.1.1 hy.1.2)] at m
    simpa [hn] using (e.hand x' n).back z m
  have set : {l | (l, x') ∈ insert (a', x') B.handed ∧ n ∈ x'.allAttempts} = insert a' {l | (l, x') ∈ B.handed ∧ n ∈ x'.allAttempts} := by
    ext l; simp [hn]
  simp only [set, tj n hn]
  obtain ⟨⟨b, s⟩, hz, rfl⟩ := mem_image.1 hn
  obtain ⟨hb, hs⟩ := mem_product.1 hz
  replace hs := mem_range.1 hs
  obtain ⟨s, rfl⟩ : ∃ s' : Slot R, s'.val = s := ⟨⟨s, hs.trans_le (ok.rings.slots _ _ a₃.1.2).2⟩, rfl⟩
  by_cases ha : a' ∈ makers C x' (nameOf x'.attempts b s)
  · refine (old _ hn).next (f := fun l => f (b, s, l)) ha (fun l hl => ((fl f).1 (b, s, l) ⟨⟨hb, hs⟩, ha, hl⟩).trans (congrArg _ (if_pos ⟨⟨hb, hs⟩, ha, hl⟩)))
      (fun z n => (fl f).2 _ ?_) (fun l ne => update_of_ne ne ..) fun _ => ?_
    · rintro ⟨b', s', l⟩ hy q
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at q
      exact n l (q.1 ▸ hy.2.2) q.2
    · rw [update_self, kept_at, ← same, val b s ⟨hb, hs⟩ ha]
  · have : (fun e => fill f ⟨.maker, x', nameOf x'.attempts b s, e⟩) = τ (nameOf x'.attempts b s) := funext fun z => (fl f).2 _ fun y hy q => by
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at q
      exact ha (q.1 ▸ hy.2.1)
    rw [this]
    exact (old _ hn).away ha fun l ne => update_of_ne ne ..
theorem pad_step (h : Full R) {B : Sum.Rec R} {j v y d} {T T' M} (a : B.Allows C Cs k (.step j v y d)) (gd : Good C Cs B) (e : Tied g C Cs h B T M) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair g C Cs h (B.after (.step j v y d) r.1) r.2 r'.2) 1 0
      (under (ro (fair R)) (fun x s => (padded g C C' Cs x s).via (pin (fun z => isPad z.1) h)) (.step j v y d) ((), T))
      (under (ro (fair R)) (fun x s => (board g C Cs (code₁ g C C' Cs) x s).via (pin (fun z => (fun _ => False) z.1) h)) (.step j v y d) ((M, B.jobs), T')) := by
  have ga := good_after gd a
  have o₁ {x} := one_out isPad h (k := .streams) id x
  have o₂ {x} := one_out (fun _ => False) h (k := .streams) id x
  obtain ⟨a₁, a₂, -, -, -, a₆, ⟨J, hJ, -⟩, -⟩ := id a
  have hJ : B.jobs v.list.coin.1 = some J := hJ
  obtain ⟨fill, law, fl⟩ := many_law .pad (· ∈ (hon Cs v).erase j) (fun l => (v, s(j, l))) (fun _ _ _ _ q => Sym2.congr_right.1 (Prod.mk.inj q).2) T
  have val (f) : ∑ l ∈ (hon Cs v).erase j, signed j l (got (k := .pad) T (· ∈ (hon Cs v).erase j) (fun l => (v, s(j, l))) f l) =
      padSum (hon Cs v) (fun e => T ⟨.pad, v, e⟩) j f := sum_congr rfl fun l hl => congrArg _ (if_pos hl)
  have tied (f m) (q : ¬ (∀ l ∈ (hon Cs v).erase j, l ∈ B.who v) → m = termOf g C (h ⟨.streams, v.list.coin.1⟩) v j + padSum (hon Cs v) (fun e => T ⟨.pad, v, e⟩) j f)
      (r) (m₁ m₂) : Tied g C Cs h (B.after (.step j v y d) r) (fill f) { M with sent := update M.sent v (update (M.sent v) j m), masked := m₁, opened := m₂ } := by
    refine ⟨fun u => ?_, fun x n => ?_⟩; swap
    · have : (fun z => fill f ⟨.maker, x, n, z⟩) = fun z => T ⟨.maker, x, n, z⟩ := funext fun z => (fl f).2 _ fun _ _ => by simp
      exact this ▸ e.hand x n
    by_cases c : u = v
    · subst c
      simp only [Sum.Rec.after, update_self, coe_insert]
      exact (e.step u).next a₁ (fun l hl => ((fl f).1 l hl).trans (congrArg _ (if_pos hl))) (fun z n => (fl f).2 _ fun l hl q => n l hl (by simpa using q))
        (fun l ne => update_of_ne ne ..) fun n => (update_self ..).trans (q n)
    · have : (fun z => fill f ⟨.pad, u, z⟩) = fun z => T ⟨.pad, u, z⟩ := funext fun z => (fl f).2 _ fun _ _ => by simp [c]
      simpa only [Sum.Rec.after, update_of_ne c, this] using e.step u
  cases d with
  | none =>
    have more : ¬ ∀ l ∈ (hon Cs v).erase j, l ∈ B.who v := fun all => a₆.2 all rfl
    simp only [under, padded, board, closed, hJ, Option.isSome_none, Option.filter_some, Bool.false_eq_true, if_false, Option.elim, via_bind, via_map, via_sample,
      o₁, pure_bind, many_in isPad h (k := .pad) trivial, _root_.Common.lawWith_map, lawWith_sample, law, PMF.map_comp]
    refine Coupled.map ((couple_affine _ ((e.step v).onto a₂ more) (termOf g C (h ⟨.streams, v.list.coin.1⟩) v j +
      padSum (hon Cs v) (fun e => T ⟨.pad, v, e⟩) j 0)).mono ?_ le_rfl le_rfl)
    rintro f _ rfl
    exact ⟨by simp only [comp, val, padSum_eq (f := f), add_assoc], ga 0, rfl, tied f _ (fun _ => by rw [padSum_eq (f := f), ← add_assoc]; rfl) _ _ _⟩
  | some d =>
    have all : ∀ l ∈ (hon Cs v).erase j, l ∈ B.who v := a₆.1 nofun
    simp only [under, padded, board, closed, code₁, hJ, Option.isSome_some, Option.filter_some, if_true, Option.elim, via_bind, via_map, o₁, o₂, pure_bind,
      map_pure, many_in isPad h (k := .pad) trivial, _root_.Common.lawWith_map, lawWith_pure, law, PMF.map_comp, PMF.pure_map]
    refine fun F F' _ hF => ?_
    rw [mean_map, mean_pure, one_mul, add_zero]
    exact mean_le _ fun f _ => hF _ _ ⟨by simp only [comp, val, (e.step v).last a₁ a₂ all], ga 0, rfl, tied f _ (fun n => (n all).elim) _ _ _⟩
theorem padded_le (ok : Fine R C Cs C') {D} (fr : Sum.Always C Cs k D {}) : score (fair R) (padded g C C' Cs) () D ≤ run g C Cs (code₁ g C C' Cs) D := by
  refine score_le_of_pin _ (fun z => isPad z.1) (fun z => (fun _ => False) z.1) fun h => sim (Pair g C Cs h) ?_ fr ⟨good_init, rfl, fun v => ?_, fun x n => ?_⟩
  rotate_left
  · exact ⟨by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp⟩
  rintro B x ⟨⟨⟩, T⟩ ⟨⟨M, js⟩, T'⟩ a ⟨gd, rfl, e⟩
  have o₁ {x} := one_out isPad h (k := .streams) id x
  have o₂ {x} := one_out (fun _ => False) h (k := .streams) id x
  cases x with
  | hand a' x J Ω done => exact pad_hand g C' ok h a gd e
  | step j v y d => exact pad_step g C' h a gd e
  | respond j v i =>
    obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (gd.who v j a.1).2.2.2
    simp only [under, padded, board, code₁, hJ, Option.elim, via_map, o₁, o₂, map_pure, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, gd, rfl, e⟩
  | _ =>
    simp only [under, padded, board, via_pure, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, gd, rfl, e⟩

end LargeFew.Wire.Fresh
