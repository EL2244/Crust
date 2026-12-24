import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Plan
import Graupel.Adaptive.Whole.Proof.SumFit
/-! # The way back: another split of each share into a shown part and a named part -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (gain known)
namespace Resplit
open Sums
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable {k : Kind} (v w : Party → RQ)

/-! ## Parts that are affine in the share -/
def Affine (y : Family k) : Prop := ∀ i, ∃ x : Opening, x.S = y.S ∧ ∀ j u, x.part j u = y.part j u i
theorem of_reading {ι : Type} {S : Finset Party} {ct : ι → Ciphertext} {f : (ι → RQ) → ZQ} (h : Reads S ct f) (T : Table) :
    ∃ x : Opening, x.S = S ∧ ∀ j u, x.part j u = f fun g => phaseShare (Sums.holding T j u) S (ct g) :=
  (of_reads h T 0 .flood 0 0).imp fun _ a => ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj a.1).2).2).1, a.2.1⟩
section
variable (E : Evaluator) (T : Table) {Y : Type} (h : Sums.Kept Y)
theorem affine_wide (x : Sums.Moment) (b) : Affine (x.wide E T b) := fun i => of_reading ((four_values x.S).1 _ _ (i.castAdd _)) T
theorem affine_narrow (x : Sums.Moment) (b) : Affine (x.narrow E T b) := fun i => of_reading ((four_values x.S).1 _ _ (i.natAdd _)) T
theorem affine_value (j x) : Affine (h.value E T j x) := fun _ => of_reading ((four_values h.x.S).2.1 _ 0) T
theorem affine_response (x) : Affine (h.response T x) := fun _ => of_reading ((four_values h.x.S).2.1 _ _) T
theorem affine_lock (j l' B x) : Affine (h.lock E T j l' B x) := fun π => by
  let ct (g : Fin 5) := E.switch j T g (E.lockInput j T (E.eval T h.α) (Attempt.position h.x.τ.2) h.c l' g)
  by_cases c : π.val < lockPlaces #h.x.S
  · obtain ⟨y, a1, a2⟩ := of_reading ((four_values h.x.S).2.2 B ct π).1 T
    exact ⟨y, a1, fun j s => (a2 j s).trans (((four_values h.x.S).2.2 B ct π).2 _ ▸ (if_pos c).symm)⟩
  · exact ⟨⟨.flood, 0, _, 0, 0, 0, 0⟩, rfl, fun j s => ((zero_add _).trans (ite_self _)).trans (if_neg c).symm⟩
end
theorem linear {M : Type} [AddCommGroup M] [Module ZQ M] (l : M →ₗ[ZQ] ZQ) (c b : ZQ) (u o : M) :
    l (c • (u + o)) + b - (l (c • (0 + o)) + b) = l (c • u) := by rw [smul_add, map_add, zero_add]; abel
theorem summed {M : Type} [AddCommGroup M] [Module ZQ M] {S : Finset Party} {c : Party → ZQ} (v : Party → M) {w : Party → M}
    (z : ∑ j ∈ S, c j • w j = 0) : ∑ j ∈ S, c j • (v + w) j = ∑ j ∈ S, c j • v j := by
  simp only [Pi.add_apply, smul_add, sum_add_distrib, z, add_zero]
theorem gain_eq {y : Family k} (a : Affine y) (z : ∑ j ∈ y.S, lagrange y.S j • w j = 0) : gain (v + w) y = gain v y := by
  funext i
  obtain ⟨x, S, part⟩ := a i
  have e (u : Party → RQ) : ∑ j ∈ y.S, (y.part j (u j) i - y.part j 0 i) = x.ℓ (∑ j ∈ y.S, lagrange y.S j • u j) := by
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← part, ← part, ← S]; exact linear ..
  rw [gain, gain, e, e, summed v z]

/-! ## The state with w moved from the shown parts to the named parts -/
def rechain (a : Chain) : Chain := { a with y := After.shift w a.y }
def turned (s : Sums.Held) : Sums.Held := { s with share := fun j => (s.share j).map (· - w j), chains := s.chains.map (rechain w) }
theorem shift_add (y : Family k) : After.shift (v + w) y = After.shift w (After.shift v y) := by
  simp only [After.shift, Pi.add_apply, add_assoc, add_comm (v _)]
theorem known_eq {y : Family k} (a : Affine y) (z : ∑ j ∈ y.S, lagrange y.S j • w j = 0) (s : Sums.Held) (H) :
    known (v + w) (turned w s) y H = known v s y H := by
  rw [known, known, gain_eq v w a z, shift_add]
  refine congrArg (PMF.map _) (congrArg (PMF.map · _) (funext fun e => congrArg _ (funext fun i => congrArg _ (sum_congr rfl fun j _ => ?_))))
  simp only [turned]
  cases s.share j
  · rfl
  · simp only [Option.map_some, Option.elim_some, After.shift, sub_add_cancel]
theorem draw_eq (y : Family k) (s : Sums.Held) (H e c) :
    (turned w s).draw (After.shift (v + w) y) H e c = (s.draw (After.shift v y) H e c).map fun r => (r.1, turned w r.2) := by
  rw [shift_add, Held.draw, Held.draw, PMF.map_comp]; rfl
variable (E : Evaluator)
theorem link_eq (a : Chain) (j u) : (rechain w a).link E j (u - w j) = (a.link E j u).map fun r => (r.1, rechain w r.2) := by
  have e (i) : (rechain w a).y.part j (u - w j) i = a.y.part j u i := by simp only [rechain, After.shift, sub_add_cancel]
  simp only [Chain.link, e, PMF.map_bind, PMF.map_comp]; rfl
theorem links_eq (j u) : ∀ (l : List Chain) W, Sums.links E j (u - w j) (l.map (rechain w)) W =
    (Sums.links E j u l W).map fun r => (r.1.map (rechain w), r.2)
  | [], _ => Eq.symm (PMF.pure_map ..)
  | a :: l, W => by
    rw [List.map_cons, Sums.links, Sums.links]
    by_cases c : j ∈ a.H ∧ 2 ≤ #a.H
    · rw [if_pos c, if_pos (show j ∈ (rechain w a).H ∧ 2 ≤ #(rechain w a).H from c), link_eq, PMF.map_bind]
      refine (PMF.bind_map ..).trans (congrArg _ (funext fun r => ?_))
      simp only [links_eq j u l, PMF.map_comp]; rfl
    · rw [if_neg c, if_neg (show ¬ (j ∈ (rechain w a).H ∧ 2 ≤ #(rechain w a).H) from c), links_eq j u l, PMF.map_comp, PMF.map_comp]; rfl

/-! ## The parts of the code -/
theorem mapped {Q α β : Type} {R : Q → Type} (p : PMF α) (f : α → β) :
    Twin (fun a b => b = f a) (sample p : Prog Q R α) (sample (p.map f)) := Twin.sample fun F F' _ le => by
  rw [mean_map, one_mul, add_zero]; exact mean_mono _ fun a _ => le a _ rfl
abbrev Turned {β : Type} (r r' : β × Sums.Held) : Prop := r' = (r.1, turned w r.2)
variable {v w}
theorem drawn (y : Family k) (s H e c) : Twin (R := Shown.Lower) (Turned w) (sample (Held.draw s (After.shift v y) H e c))
    (sample ((turned w s).draw (After.shift (v + w) y) H e c)) := by rw [draw_eq]; exact mapped ..
variable (t : Table) {T : ℕ} (zero : ∀ S : Finset Party, T ≤ #S → ∑ j ∈ S, lagrange S j • w j = 0)
include zero
theorem shown_twin (x : Sums.Moment) (b α H s) (n : T ≤ #x.S) : Twin (fun r r' => r' = (r.1, r.2.1, turned w r.2.2))
    ((After.calling E v t).shown x (x.wide E t b) (x.narrow E t b) α H s)
    ((After.calling E (v + w) t).shown x (x.wide E t b) (x.narrow E t b) α H (turned w s)) := by
  simp only [After.calling]
  rw [known_eq v w (affine_wide E t x b) (zero _ n), known_eq v w (affine_narrow E t x b) (zero _ n)]
  refine Twin.same _ fun ⟨e, o⟩ => Twin.same _ fun ⟨e', o'⟩ => (drawn ..).bind ?_
  rintro ⟨y, s⟩ _ rfl
  refine (drawn ..).bind ?_
  rintro ⟨y', s⟩ _ rfl
  exact Twin.same _ fun _ => .ret rfl
section
variable (h : Sums.Kept (Option (Fin P4) × Vec 5 Fq)) (n : T ≤ #h.x.S)
include n
theorem told_twin (j x H s) : Twin (Turned w) ((After.calling E v t).told h (h.value E t j x) j H s)
    ((After.calling E (v + w) t).told h (h.value E t j x) j H (turned w s)) := by
  simp only [After.calling]
  rw [known_eq v w (affine_value E t h j x) (zero _ n)]
  refine Twin.same _ fun ⟨e, o⟩ => (drawn ..).bind ?_
  rintro ⟨y, s⟩ _ rfl
  exact .ret rfl
theorem sealed_twin (x keys H s) : Twin (Turned w) ((After.calling E v t).sealed h (h.response t x) keys H s)
    ((After.calling E (v + w) t).sealed h (h.response t x) keys H (turned w s)) := by
  simp only [After.calling]
  rw [known_eq v w (affine_response t h x) (zero _ n)]
  refine Twin.same _ fun ⟨e, o⟩ => (drawn ..).bind ?_
  rintro ⟨y, s⟩ _ rfl
  exact Twin.same _ fun _ => .ret rfl
theorem locked_twin (j l' B x keys H s) : Twin (Turned w) ((After.calling E v t).locked h (h.lock E t j l' B x) j l' B keys H s)
    ((After.calling E (v + w) t).locked h (h.lock E t j l' B x) j l' B keys H (turned w s)) := by
  simp only [After.calling]
  rw [known_eq v w (affine_lock E t h j l' B x) (zero _ n)]
  refine Twin.same _ fun ⟨e, o⟩ => Twin.same _ fun _ => Twin.same _ fun _ => (drawn ..).bind ?_
  rintro ⟨y, s⟩ _ rfl
  exact .ret rfl
end
omit zero in
theorem fall_twin (x : Party → RQ) (c c' i s) : Twin (Turned w) ((showing (E := E) x c v).fall i s)
    ((showing (E := E) (x - w) c' (v + w)).fall i (turned w s)) := by
  have := mapped (R := Shown.Lower) (Sums.links E i (x i) s.chains s.written) fun r => (r.1.map (rechain w), r.2)
  rw [← links_eq] at this
  refine this.map ?_
  rintro r _ rfl
  refine Prod.ext (by simp only [Pi.sub_apply, Pi.add_apply]; abel) ?_
  simp only [turned, Pi.sub_apply]
  congr 1
  funext j
  by_cases e : j = i
  · subst e; simp only [update_self, Option.map_some]
  · simp only [update_of_ne e]

/-! ## The rules -/
/-- Each attempt that is kept has enough signers. -/
def Many (T : ℕ) (r : Tries (Option (Fin P4) × Vec 5 Fq)) : Prop := ∀ τ, ∀ h ∈ r.kept τ, T ≤ #h.x.S
omit zero in
theorem take_kept {Y : Type} {r r' : Tries Y} {H f} (h : r.take H f = some r') : r'.kept = r.kept := by
  unfold Tries.take at h
  dsimp only at h
  split_ifs at h
  cases h; rfl
theorem serve_twin (x : Party → RQ) (y : Sums.Call) (r) (s : Sums.Held) (many : Many T r) :
    Twin (fun a b => b = (a.1, a.2.1, turned w a.2.2) ∧ Many T a.2.1) ((showing (E := E) x (After.calling E v t) v).serve E t T y (r, s))
      ((showing (E := E) (x - w) (After.calling E (v + w) t) (v + w)).serve E t T y (r, turned w s)) := by
  have no {β : Type} (a : β) : Twin (R := Shown.Lower) (fun a b => b = (a.1, a.2.1, turned w a.2.2) ∧ Many T a.2.1)
      (pure (a, r, s)) (pure (a, r, turned w s)) := .ret ⟨rfl, many⟩
  cases y with
  | ora z => exact Twin.both _ fun _ => ⟨rfl, many⟩
  | more pre nb =>
    exact Twin.ite (fun _ => Twin.same _ fun _ => Twin.same _ fun _ => Twin.both _ fun _ => ⟨rfl, many⟩) fun _ => no _
  | moment m =>
    simp only [Code.serve]
    split
    · rename_i α _
      split
      · refine Twin.ite (fun c => (shown_twin E t zero m _ α _ s c.2.2.2.1).bind ?_) fun _ => no _
        rintro a _ rfl
        refine Twin.same _ fun mu => Twin.same _ fun o => .ret ⟨rfl, fun τ h e => ?_⟩
        by_cases q : τ = m.τ
        · subst q
          simp only [update_self, Option.mem_def] at e
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
          exact c.2.2.2.1
        · simp only [update_of_ne q] at e
          exact many τ h e
      · exact no _
    · exact no _
  | tell τ j m =>
    simp only [Code.serve]
    split
    · rename_i h e
      split
      · rename_i r' e'
        refine Twin.ite (fun _ => (told_twin E t zero h (many τ h e) ..).map ?_) fun _ => no _
        rintro a _ rfl
        exact ⟨rfl, fun τ h u => many τ h (take_kept e' ▸ u)⟩
      · exact no _
    · exact no _
  | «seal» τ m keys =>
    simp only [Code.serve]
    split
    · rename_i h e _
      split
      · rename_i r' e'
        refine (sealed_twin E t zero h (many τ h e) ..).map ?_
        rintro a _ rfl
        exact ⟨rfl, fun τ h u => many τ h (take_kept e' ▸ u)⟩
      · exact no _
    · exact no _
  | lock τ j l' m =>
    simp only [Code.serve]
    split
    · rename_i h keys e _
      split
      · rename_i r' e'
        refine Twin.ite (fun _ => Twin.same _ fun B => (locked_twin E t zero h (many τ h e) j l' B m keys _ s).map ?_) fun _ => no _
        rintro a _ rfl
        exact ⟨rfl, fun τ h u => many τ h (take_kept e' ▸ u)⟩
      · exact no _
    · exact no _
  | fall i =>
    refine Twin.ite (fun _ => (fall_twin E x _ _ i s).map ?_) fun _ => no _
    rintro a _ rfl
    exact ⟨rfl, many⟩
  | look z => exact Twin.ite (fun _ => Twin.both _ fun _ => ⟨rfl, many⟩) fun _ => no _
/-- The two states after the change. -/
def Linked (T : ℕ) (w : Party → RQ) (a b : Shown.Stand) : Prop :=
  ∃ t v r s, Many T r ∧ a = .inr (true, (t, v), r, s) ∧ b = .inr (true, (t, v + w), r, turned w s)
theorem host_twin (x : Party → RQ) (z a b) (l : Linked T w a b) :
    Twin (fun r r' => r.1 = r'.1 ∧ Linked T w r.2 r'.2) (summing E T x z a) (summing E T (x - w) z b) := by
  obtain ⟨t, v, r, s, many, rfl, rfl⟩ := l
  rcases z with (y | d) | c
  · refine Twin.map (Twin.via (Twin.map (U := fun a b => a.1 = b.1 ∧ Linked T w (.inr (true, a.2)) (.inr (true, b.2)))
      (serve_twin E t zero x y r s many) ?_) _) fun _ _ e => e
    rintro a _ ⟨rfl, m⟩
    exact ⟨rfl, t, v, _, _, m, rfl, rfl⟩
  · exact .ret ⟨rfl, t, v, r, s, many, rfl, rfl⟩
  · exact .ret ⟨rfl, t, v, r, s, many, rfl, rfl⟩
end Resplit

theorem resplits : Resplits := fun E T ok one _ x m => by
  obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
  have zero (S : Finset Party) (n : T ≤ #S) : ∑ j ∈ S, lagrange S j • (x - flat ok) j = 0 := by
    have := lagrange_shares one 0 a n
    refine Eq.trans (sum_congr rfl fun j _ => congrArg _ ?_) this
    rw [← e, zero_add]; exact add_sub_cancel_left ..
  have back : x - (x - flat ok) = flat ok := sub_sub_cancel ..
  refine ⟨Resplit.Linked T (x - flat ok), fun z s s' l => ?_, ?_, fun t v C => ⟨t, v, tries C, held C x, nofun, rfl, ?_⟩⟩
  · have := Resplit.host_twin E zero x z s s' l
    rwa [back] at this
  · rintro _ _ ⟨t, v, r, s, -, rfl, rfl⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩
  · have v' : (fun j => x j + v j - ringElement ok) = v + (x - flat ok) := funext fun j => by
      simp only [Pi.add_apply, Pi.sub_apply, flat]; abel
    have h' : held C (flat ok) = Resplit.turned (x - flat ok) (held C x) := by
      simp only [held, Resplit.turned, List.map_nil]
      congr 1
      funext j
      split_ifs
      exacts [congrArg some (congrFun back j).symm, rfl]
    rw [signAt, v', h']
end Graupel.Adaptive.Keygen.Back
