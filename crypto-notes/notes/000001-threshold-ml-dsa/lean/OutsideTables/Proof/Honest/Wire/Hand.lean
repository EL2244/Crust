import OutsideTables.Proof.Honest.Wire.Host
import OutsideTables.Proof.Honest.Prefer

/-! # The hand-off and enrolment in an honest run -/
noncomputable section
namespace OutsideTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Common.LowBits (fixed_bind fixed_pure fixed_sample fixed_map fixed_each)
open MoulinTables (Name Item Fp)
open OutsideTables.Honest
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {v : Choices p} {named : p.Helper → KeyPart R} {ν : Named R} {ε ε' : ℝ} {s : State R}

theorem split_sums (f : Fine C C' Cs R ε ε') (ν : Named R) (n : Name) : (ν.split C' n).Sums C n := by
  have one {S V : Type} [CommRing S] [AddCommMonoid V] [One V] (π : Points p.Helper S) {a : S} (h : π.Slot a) (pr : S →+ V) (one : pr 1 = 1)
      {O : Finset p.Helper} (hO : #C' < #O) : ∑ j ∈ O \ C, pr (π.weight a O j * π.phi a C' (π.x j)) = 1 := by
    have e := (Points.Shares.phi π a a Set.univ C').interpolate (P := O) (Set.subset_univ _) hO
    rw [Points.phi_slot h] at e
    rw [← map_sum, sum_subset sdiff_subset fun j hj n => by rw [Points.phi_mem π a (f.sub (by simpa [hj] using n)), mul_zero], e, one]
  obtain ⟨-, -, t₁, t₂⟩ := f.ok.base.sizes
  exact ⟨fun i => one _ (f.rings.apart.2.2.2.1 _) _ f.rings.one.1 (f.card.trans_lt ((Nat.lt_of_succ_le t₁).trans_eq ((f.ok.base.panels n).1 i).symm)),
    fun i => one _ (f.rings.apart.2.2.2.2 _) _ f.rings.one.2 (f.card.trans_lt ((Nat.lt_of_succ_le t₂).trans_eq ((f.ok.base.panels n).2 i).symm))⟩

/-- An attempt counts once, up to the cap. -/
def counted (cap : ℕ) (B : Book p) (i : ℕ) : Book p :=
  if nameOf 0 i ∉ B.committed ∧ B.tries < cap then { B with committed := insert (nameOf 0 i) B.committed, tries := B.tries + 1 } else B
theorem counted_eq (l : List ℕ) (B : Book p) : ∃ c t, l.foldl (counted cap) B = { B with committed := c, tries := t } := by
  induction l generalizing B with
  | nil => exact ⟨_, _, rfl⟩
  | cons i l ih =>
    obtain ⟨c, t, e⟩ := ih (counted cap B i)
    refine ⟨c, t, e.trans ?_⟩
    unfold counted; split_ifs <;> rfl
theorem counted_all {n : ℕ} (hn : n ≤ cap) {B : Book p} (h : (∀ i < n, nameOf 0 i ∈ B.committed) ∨ B.tries = 0) :
    ∀ i < n, nameOf 0 i ∈ ((List.range n).foldl (counted cap) B).committed := by
  suffices k : ∀ k ≤ n, let B' := (List.range k).foldl (counted cap) B
      (∀ i < k, nameOf 0 i ∈ B'.committed) ∧ ((∀ i < n, nameOf 0 i ∈ B'.committed) ∨ B'.tries ≤ k) from (k n le_rfl).1
  intro k hk
  induction k with
  | zero => exact ⟨nofun, h.imp_right le_of_eq⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (counted cap) B = B' at a b
    unfold counted
    split_ifs with c
    · exact ⟨fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun x => .inr (a i x)) fun x => .inl (by rw [x]),
        b.imp (fun b i hi => .inr (b i hi)) Nat.succ_le_succ⟩
    · refine ⟨fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (a i) fun x => by_contra fun m => ?_, b.imp_right fun b => b.trans k.le_succ⟩
      subst x
      rcases b with b | b
      exacts [m (b i hk), c ⟨m, by omega⟩]
theorem fold_commit (V : Vault p) (σ : Name → MoulinTables.Split p.helpers) (hσ : ∀ n, (σ n).Sums C n) (l : List ℕ) {W : Desk R}
    (hk : W.book.key = some key.pub) (hm : ∀ i ∈ l, .attempt (nameOf 0 i) ∈ W.book.made) :
    fixed (oracles H g) (l.foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf 0 i) (σ (nameOf 0 i))) s) (W, V)) =
      .pure ({ W with book := l.foldl (counted cap) W.book }, V) := by
  induction l generalizing W with
  | nil => rfl
  | cons i l ih =>
    have e : fixed (oracles H g) ((·.2) <$> booked C Cs cap key True (.commit (nameOf 0 i) (σ (nameOf 0 i))) (W, V)) =
        .pure ({ W with book := counted cap W.book i }, V) := by
      rw [fixed_map, fixed_booked, step_key hk, Book.act, counted]
      by_cases c : nameOf 0 i ∉ W.book.committed ∧ W.book.tries < cap
      · rw [if_pos ⟨hm i (by simp), c.1, c.2, hσ _⟩, if_pos c, lawWith_map, law_vault]
        show PMF.map _ (PMF.map _ (PMF.map _ (PMF.pure _))) = _
        simp only [PMF.pure_map]
      · rw [if_neg fun x => c ⟨x.2.1, x.2.2.1⟩, if_neg c, lawWith_pure, PMF.pure_map, PMF.pure_map]
    obtain ⟨c, t, x⟩ := counted_eq (cap := cap) [i] W.book
    rw [List.foldlM_cons, fixed_bind, e, PMF.pure_bind]
    exact ih (by rw [show counted cap W.book i = _ from x]; exact hk) fun j hj => by rw [show counted cap W.book i = _ from x]; exact hm j (by simp [hj])

variable (C key v named ν) in
/-- The state before the hand-off of the helper with the number `k`. -/
structure Before (k : ℕ) (s : State R) : Prop where
  (key : s.book.key = some key.pub) (order : s.book.orders 0 = some v.order) (points : s.1.1.key = named)
  made : (∀ i < v.stock, .attempt (nameOf 0 i) ∈ s.book.made) ∧ ∀ i < 2 * v.stock, .kit (nameOf 0 i) ∈ s.book.made
  handed : ∀ a, (a, 0) ∈ s.1.1.handed → a.val < k
  named : s.1.1.named 0 = none ∧ s.book.tries = 0 ∧ (∀ a : p.Helper, a.val < k → a ∈ C) ∨
    s.1.1.named 0 = some (namedOf named ν) ∧ ∀ i < v.stock, nameOf 0 i ∈ s.book.committed
variable (g C' key named ν) in
def pointsOf (I : MoulinTables.Vault p.helpers) (a : p.Helper) : Mine R := (truthAt g key I 0).fill C' (namedOf named ν).slot (namedOf named ν).points a
variable (cap v named ν) in
/-- The state after a hand-off with the noises `u`. -/
def State.handed (s : State R) (a : p.Helper) (u : Fin p.most → Pair) : State R :=
  (({ s.1.1 with book := (List.range v.stock).foldl (counted cap) s.book, named := update s.1.1.named 0 (some (namedOf named ν))
                 handed := insert (a, 0) s.1.1.handed }, s.1.2), fun n => if n.unpair.1 = 0 then s.2 n + beyond u n.unpair.2 else s.2 n)
theorem hand_law (f : Fine C C' Cs R ε ε') (fit : v.order.Fits) (hc : v.stock ≤ cap) {a : p.Helper} (ha : a ∉ C) (h : Before C key v named ν a s) :
    let m := pointsOf g C' key named ν s.1.2.items a
    fixed (oracles H g) (noting C C' Cs cap key (.hand a 0 ν) s) =
      (each p.most fun i => if i < v.stock then m.noise (namedOf named ν) (nameOf 0 i) a else pure 0).map fun u =>
        (some (handAt g C Cs m (namedOf named ν) key.1.2 a u 0 v.order), s.handed cap v named ν a u) := by
  obtain ⟨⟨W, V⟩, y⟩ := s
  have e : W.naming 0 ν = namedOf named ν := by
    rw [Desk.naming, show W.key = named from h.points]
    rcases h.named with x | x <;> rw [show W.named 0 = _ from x.1] <;> rfl
  have rd : W.Ready C a 0 v.order := ⟨ha, by rw [show W.book.key = _ from h.key]; simp, fit, fun x => lt_irrefl _ (h.handed a x), fun z hz hn => by
    rcases z with n | n | n
    · rw [← Nat.pair_unpair n, show n.unpair.1 = 0 from hz.1]; exact h.made.1 _ hz.2
    · rw [← Nat.pair_unpair n, show n.unpair.1 = 0 from hz.1]; exact h.made.2 _ hz.2
    · exact absurd rfl (hn n)⟩
  have all := counted_all (B := W.book) hc (h.named.symm.imp (·.2) (·.2.1))
  obtain ⟨c, t, x⟩ := counted_eq (cap := cap) (List.range v.stock) W.book
  have mx : Desk.matrix { W with book := (List.range v.stock).foldl (counted cap) W.book, named := update W.named 0 (some (namedOf named ν)) } = key.1.2 := by
    rw [Desk.matrix, x]; dsimp only; rw [show W.book.key = _ from h.key]; rfl
  intro m
  simp only [noting, show W.book.orders 0 = _ from h.order, Option.elim_some, if_pos rd]
  rw [e, fixed_bind, show v.order.attempts = v.stock from rfl,
    fold_commit (W := W) V _ (split_sums f _) _ h.key fun i hi => h.made.1 i (List.mem_range.1 hi), PMF.pure_bind]
  dsimp only
  rw [if_pos all]
  simp only [fixed_bind, fixed_points, PMF.pure_bind, fixed_sample, fixed_map, fixed_hand_pure, PMF.pure_map]
  erw [mx]; rfl
theorem hand_refused {a : p.Helper} (ha : a ∈ C) : All (host H g C C' Cs cap key) (play (.hand a 0 ν)) s fun _ t => t = s := by
  obtain ⟨⟨W, V⟩, y⟩ := s
  refine all_play fun r hr => ?_
  simp only [noting] at hr
  cases e : W.book.orders 0 with
  | none => rw [e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | some x => rw [e, Option.elim_some, if_neg fun c => c.1 ha] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
theorem Before.next (hc : v.stock ≤ cap) {a : p.Helper} (h : Before C key v named ν a s) (u) : Before C key v named ν (a + 1) (s.handed cap v named ν a u) := by
  obtain ⟨c, t, x⟩ := counted_eq (cap := cap) (List.range v.stock) s.book
  have b : (s.handed cap v named ν a u).book = { s.book with committed := c, tries := t } := x
  refine ⟨b ▸ h.key, b ▸ h.order, h.points, b ▸ h.made, fun a' ha' => ?_, .inr ⟨by simp [State.handed], counted_all hc (h.named.symm.imp (·.2) (·.2.1))⟩⟩
  rcases ha' with e | e
  · rw [(Prod.mk.inj e).1]; omega
  · exact (h.handed a' e).trans (Nat.lt_succ_self _)
theorem Before.skip {a : p.Helper} (ha : a ∈ C) (h : Before C key v named ν a s) : Before C key v named ν (a + 1) s :=
  ⟨h.key, h.order, h.points, h.made, fun a' e => (h.handed a' e).trans (Nat.lt_succ_self _), h.named.imp_left fun x => ⟨x.1, x.2.1, fun a' lt =>
    (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (x.2.2 a') fun e => by rwa [show a' = a from Fin.ext e]⟩⟩
theorem noise_within {m : Mine R} {ν : Named R} {n a y} (ha : a ∉ C) (h : y ∈ (m.noise ν n a).support) : Within C n a y := by
  obtain ⟨y₁, h₁, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨y₂, h₂, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  refine ⟨fun c => funext fun i => ?_, fun c => funext fun i => ?_⟩
  · have := LowBits.mem_support_each.1 h₁ i
    rw [if_neg fun x => c (mem_sdiff.2 ⟨x, ha⟩)] at this
    exact (PMF.mem_support_pure_iff _ _).1 this
  · have := LowBits.mem_support_each.1 h₂ i
    rw [if_neg fun x => c (mem_sdiff.2 ⟨x, ha⟩)] at this
    exact (PMF.mem_support_pure_iff _ _).1 this
theorem all_enrol (fit : v.order.Fits) (h : Before C key v named ν p.M s) (a : p.Helper) : All (host H g C C' Cs cap key) (play (.enrol a v.signers)) s fun r t =>
    t = s ∧ (a ∉ C → r = some (enrolAt g Cs (pointsOf g C' key named ν s.1.2.items a) a v.signers)) := by
  obtain ⟨⟨W, V⟩, y⟩ := s
  refine all_moved (fun _ _ _ e => by cases e) fun r hr => ?_
  simp only [move] at hr
  by_cases ha : a ∈ C
  · rw [if_neg fun c => c.1 ha] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun c => absurd ha c⟩
  · have e : W.naming 0 = namedOf named ν := by
      rcases h.named with x | x
      · exact absurd (x.2.2 a a.2) ha
      · rw [Desk.naming, show W.key = named from h.points, show W.named 0 = _ from x.1]; rfl
    rw [if_pos ⟨ha, by rw [show W.book.key = _ from h.key]; simp, fit.1⟩, e] at hr
    simp only [fixed_bind, fixed_points, PMF.pure_bind, fixed_map, fixed_enrol, PMF.pure_map] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun _ => rfl⟩
/-- Calls in order, each with a witness whose value adds to a sum. -/
theorem all_each_sum {Q σ α β M : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} [AddCommMonoid M] {μ : σ → M} {φ : β → M} {n : ℕ} (m : ℕ)
    {f : Fin n → Prog Q A α} {Inv : ℕ → σ → Prop} {out : Fin n → α → β → Prop} {s : σ}
    (step : ∀ (i : Fin n) t, Inv (m + i) t → All h (f i) t fun x w => ∃ c, out i x c ∧ Inv (m + i + 1) w ∧ μ w = μ t + φ c) (i : Inv m s) :
    All h (each n f) s fun o t => ∃ c : Fin n → β, (∀ i, out i (o i) (c i)) ∧ Inv (m + n) t ∧ μ t = μ s + ∑ i, φ (c i) := by
  induction n generalizing m s with
  | zero => exact .pure ⟨Fin.elim0, fun i => i.elim0, i, by simp⟩
  | succ n ih =>
    rw [each_succ]
    refine (step 0 s i).bind fun x t ⟨c, a, b, d⟩ => (ih (m + 1) (out := fun i => out i.succ) (fun i t k => ?_) b).bind fun o w ⟨c', a', b', d'⟩ =>
      .pure ⟨Fin.cons c c', Fin.cases a a', by rwa [show m + (n + 1) = m + 1 + n by omega], by rw [d', d, Fin.sum_univ_succ, add_assoc]; rfl⟩
    have e : m + 1 + i.val = m + i.succ.val := by simp; omega
    rw [e] at k ⊢; exact step i.succ t k

end OutsideTables.Wire.Calm
