import Gyre.Records.Late.Proof.Defs
import Gyre.Reshare.Proof.Deal
import Gyre.Engine.Proof.Field
/-! # Bad challenges, as a function of what is known of digests -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open scoped BigOperators
variable {p : Setup} {κ : Kinds p}

abbrev Place (κ : Kinds p) := κ.Key × κ.Digest × ℕ × ℕ
/-- Data with their digests, and keys with their hashes. -/
structure Know (κ : Kinds p) where (dat : Datum κ → κ.Digest → Prop) (kap : Place κ → κ.Digest → Prop)
def Know.Le (K K' : Know κ) : Prop := (∀ a d, K.dat a d → K'.dat a d) ∧ ∀ a d, K.kap a d → K'.kap a d
def Know.Firm (K : Know κ) : Prop := (∀ a b d, K.dat a d → K.dat b d → a.Alike b) ∧ ∀ a b d, K.kap a d → K.kap b d → a = b
variable (S : Place κ → κ.Long) (ω : Draws κ) (K : Know κ)
/-- The points of member `j` from the dealer with number `n`. -/
def Pt (sid : κ.Digest) (job : Job κ) (M : Hellos κ) (n : ℕ) (d : Digests κ) (j : Party p) (v : Rows p Fq) : Prop :=
  ∃ u key a, κ.pick job.com (listed M) j d = some a ∧ K.dat (.parcel u) a ∧ K.kap (key, sid, n, num job.com j) (κ.kappa u) ∧
    v = κ.spread (rows job M) (S (key, sid, n, num job.com j)) + κ.item (rows job M) u
def BadDeal (a : κ.Digest) (γ : Ext Fq) : Prop := ∃ sid n d job M obj key, K.dat (.dealt sid n d) a ∧ K.dat (.list job M obj key) sid ∧
  job.com.Ok ∧ ∃ (J : Finset (Party p)) (v : Party p → Rows p Fq), J ⊆ job.com.members ∧ #J = job.com.f + 2 ∧
    (∀ j ∈ J, Pt S K sid job M n d j (v j)) ∧ ¬ OnCurves job.com J v ∧
    ∃ σ : Fin (p.f + 1) → Ext Fq, job.com.cut σ = σ ∧ ∀ j ∈ J, ∑ e, job.com.point j ^ e.val • σ e = total γ (v j)
inductive Link (head : κ.Digest) : View p → κ.Digest → Prop
  | nil : Link head [] head
  | snoc {rest V e d} : Link head rest V → K.dat (.next V e) d → Link head (rest ++ [e]) d
/-- The points that member `j` holds from the dealers `D`. -/
def Holds (sid : κ.Digest) (job : Job κ) (M : Hellos κ) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (j : Party p)
    (P : Party p → Rows p Fq) : Prop := ∀ i ∈ D, if i ∈ p.C then ∃ k ∈ h i, Pt S K sid job M (num job.com i) k.digests j (P i)
  else ∃ n : Fin p.procs, (M i).map (·.1) = some (ω.2 n) ∧ P i = fun t => job.com.at (trim (rows job M) (dealt ω.1 job.com n) t) j
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def badAt (job : Job κ) (M : Hellos κ) (key : Option (Rho × Vec 6 Fq)) (D J : Finset (Party p)) (P : Party p → Party p → Rows p Fq) :
    View p → Finset (Ext Fq) := badOf fun s1 => program Γ H E (rows job M * (#D - job.com.f)) s1
  (fun u => ∑ j ∈ J, job.com.weight J j * tape job.com D (P j) u) (job.kind (key.getD 0).1 (key.getD 0).2)
def BadCoin (a : κ.Digest) (r : Ext Fq) : Prop := ∃ head rest sid D h u job M obj key, Link K head rest a ∧
  K.dat (.first sid job.com (count M) D h u) head ∧ K.dat (.list job M obj key) sid ∧ job.com.Ok ∧
  ∃ (J : Finset (Party p)) (P : Party p → Party p → Rows p Fq), J ⊆ job.com.members ∧ #J = job.com.f + 1 ∧
    (∀ j ∈ J, Holds S ω K sid job M D h j (P j)) ∧ r ∈ badAt Γ H E job M key D J P rest
def Bad (a : κ.Digest) (r : Ext Fq) : Prop := Function.Injective ω.2 ∧ (BadDeal S K a r ∨ BadCoin S ω K Γ H E a r)

variable {S ω K Γ H E} {K' : Know κ}
theorem Pt.mono (h : K.Le K') {sid job M i d j v} : Pt S K sid job M i d j v → Pt S K' sid job M i d j v :=
  fun ⟨u, key, a, h₁, h₂, h₃, h₄⟩ => ⟨u, key, a, h₁, h.1 _ _ h₂, h.2 _ _ h₃, h₄⟩
theorem Link.mono (h : K.Le K') {head rest a} (l : Link K head rest a) : Link K' head rest a := by
  induction l with
  | nil => exact .nil
  | snoc _ a ih => exact ih.snoc (h.1 _ _ a)
theorem Holds.mono (h : K.Le K') {sid job M D g j P} (a : Holds S ω K sid job M D g j P) : Holds S ω K' sid job M D g j P := fun i hi => by
  have := a i hi
  split
  · rw [if_pos ‹_›] at this; exact this.imp fun k b => ⟨b.1, b.2.mono h⟩
  · rwa [if_neg ‹_›] at this
theorem Bad.mono (h : K.Le K') {a r} (b : Bad S ω K Γ H E a r) : Bad S ω K' Γ H E a r := by
  refine ⟨b.1, b.2.imp ?_ ?_⟩
  · rintro ⟨sid, i, d, job, M, obj, key, h₁, h₂, h₃, J, v, h₀, h₄, h₅, h₆⟩
    exact ⟨sid, i, d, job, M, obj, key, h.1 _ _ h₁, h.1 _ _ h₂, h₃, J, v, h₀, h₄, fun j hj => (h₅ j hj).mono h, h₆⟩
  · rintro ⟨head, rest, sid, D, g, u, job, M, obj, key, h₁, h₂, h₃, h₄, J, P, h₀, h₅, h₆, h₇⟩
    exact ⟨head, rest, sid, D, g, u, job, M, obj, key, h₁.mono h, h.1 _ _ h₂, h.1 _ _ h₃, h₄, J, P, h₀, h₅,
      fun j hj => (h₆ j hj).mono h, h₇⟩

/-- A datum that is no first transcript is alone with its digest. -/
theorem Know.Firm.eq (f : K.Firm) {a b d} (ha : K.dat a d) (hb : K.dat b d)
    (n : ∀ sid c m D g u, b ≠ .first sid c m D g u := by rintro _ _ _ _ _ _ ⟨⟩) : a = b :=
  (f.1 _ _ _ ha hb).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => n _ _ _ _ _ _ e
theorem first_sid {sid sid' : κ.Digest} {c c' m m' D D' g g' u u'}
    (h : (Datum.first sid c m D g u).Alike (.first sid' c' m' D' g' u')) : sid = sid' := by
  rcases h with h | ⟨_, _, _, _, _, _, _, _, _, _, _, a, b, -⟩
  · cases h; rfl
  · cases a; cases b; rfl
theorem first_eq {sid : κ.Digest} {c m D D' g g' u u'} (h : (Datum.first sid c m D g u).Alike (.first sid c m D' g' u')) : D = D' ∧ g = g' := by
  rcases h with h | ⟨_, _, _, _, _, _, _, _, _, _, _, a, b, n⟩
  · cases h; exact ⟨rfl, rfl⟩
  · cases a; cases b; exact (n rfl).elim
theorem Pt.unique (f : K.Firm) {sid job M i d j v v'} (h : Pt S K sid job M i d j v) (h' : Pt S K sid job M i d j v') : v = v' := by
  obtain ⟨u, key, a, h₁, h₂, h₃, rfl⟩ := h
  obtain ⟨u', key', a', h₁', h₂', h₃', rfl⟩ := h'
  cases h₁.symm.trans h₁'
  cases f.eq h₂ h₂'
  cases f.2 _ _ _ h₃ h₃'
  rfl
theorem Link.unique (f : K.Firm) {head head' rest rest' a sid sid' c c' m m' D D' h h' u u'} (l : Link K head rest a) (l' : Link K head' rest' a)
    (b : K.dat (.first sid c m D h u) head) (b' : K.dat (.first sid' c' m' D' h' u') head') : head = head' ∧ rest = rest' := by
  induction l generalizing rest' with
  | nil => cases l' with
    | nil => exact ⟨rfl, rfl⟩
    | snoc _ c => cases f.eq b c
  | snoc _ c ih => cases l' with
    | nil => cases f.eq b' c
    | snoc l' c' => cases f.eq c c'; obtain ⟨e, rfl⟩ := ih l'; exact ⟨e, rfl⟩
theorem Holds.unique (f : K.Firm) (hν : Function.Injective ω.2) {sid job M D g j P P'} (a : Holds S ω K sid job M D g j P)
    (a' : Holds S ω K sid job M D g j P') (u : ℕ) : tape job.com D P u = tape job.com D P' u := by
  refine sum_congr rfl fun i hi => ?_
  have b := a i hi; have b' := a' i hi
  by_cases hC : i ∈ p.C
  · rw [if_pos hC] at b b'
    obtain ⟨k, hk, b⟩ := b; obtain ⟨k', hk', b'⟩ := b'
    cases (Option.mem_def.1 hk).symm.trans hk'
    rw [b.unique f b']
  · rw [if_neg hC] at b b'
    obtain ⟨n, hn, b⟩ := b; obtain ⟨n', hn', b'⟩ := b'
    cases hν (Option.some.inj (hn.symm.trans hn'))
    rw [b, b']
theorem card_badOf (n : ℕ) (τ : ℕ → Fq) (k : Reshare.Kind p) (V : View p) : #(badOf (fun s1 => program Γ H E n s1 τ k) V) ≤ 16 ^ 6 := by
  refine (epsilon_spec (p := fun bad : View p → Finset (Ext Fq) => (∀ V, #(bad V) ≤ 16 ^ 6) ∧ _) ?_).1 V
  suffices hs : Engine.Sound.Safe p True (fun s1 => program Γ H E n s1 τ k) ∨ ∀ s1 (V : View p), (program Γ H E n s1 τ k).True V by
    rcases hs with ⟨-, bad, hc, hb⟩ | hs
    · exact ⟨bad, hc, fun k V h1 h2 h3 h4 => (hb k V ⟨h1, h2, h3, h4⟩).2⟩
    · exact ⟨fun _ => ∅, by simp, fun k V _ _ _ _ => hs k V⟩
  cases k with
  | keygen c =>
    left
    simp only [program]
    split_ifs
    · exact (Engine.Sound.safe_bySums _ (fun (_ : Vec 5 Fq) (k : Option (Material Fq)) => k.elim .stop fun k => .echo <|
        Engine.byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) _ []).mono fun _ => trivial
    · exact Engine.Sound.safe_stop _
  | sign name w B =>
    left
    simp only [program]
    split_ifs
    · unfold Engine.sign
      exact (Engine.Sound.safe_bySums _ _ _ []).mono fun _ => trivial
    · exact Engine.Sound.safe_stop _
  | reshare old new =>
    simp only [Reshare.program_reshare]
    split_ifs
    · exact .inr fun _ V => Reshare.moveRest_true _ V
    · exact .inl (Engine.Sound.safe_stop _)
theorem choose_le_top (n : ℕ) {a b : ℕ} (h : a ≤ b) : n.choose a ≤ n.choose (min b (n / 2)) := by
  rcases le_total b (n / 2) with h1 | h1
  · rw [min_eq_left h1]
    induction b, h using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  · rw [min_eq_right h1]; exact Nat.choose_le_middle _ _
theorem onCurves_of {c : Committee p} (hc : c.Ok) {J : Finset (Party p)} {v : Party p → Rows p Fq}
    (h : ∀ t, ∃ P : Polynomial Fq, P.natDegree ≤ c.f ∧ ∀ j ∈ J, P.eval (c.point j) = v j t) : OnCurves c J v := by
  choose P h₁ h₂ using h
  refine ⟨fun t k => (P t).coeff k, fun t => ⟨funext fun k => ?_, fun j hj => ?_⟩⟩
  · simp only [Committee.cut]; split
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h₁ t) (by omega))).symm
  · rw [← h₂ t j hj, Polynomial.eval_eq_sum_range' (n := p.f + 1) (Nat.lt_succ_of_le ((h₁ t).trans hc.2.2.2.1)), Finset.sum_range]; rfl
theorem ncard_deal (f : K.Firm) (a : κ.Digest) : {γ | BadDeal S K a γ}.ncard ≤ p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows := by
  rcases Set.eq_empty_or_nonempty {γ | BadDeal S K a γ} with e | ⟨_, sid, i, d, job, M, obj, key, h₁, h₂, hc, -⟩
  · simp [e]
  let u (j : Party p) := epsilon fun v => Pt S K sid job M i d j v
  let syn (J : Finset (Party p)) : Rows p Fq := fun t => Reshare.syndrome job.com J fun j => if j ∈ J then u j t else 0
  choose T hT hm using Engine.exists_total_zero (p := p)
  have hsub : {γ | BadDeal S K a γ} ⊆ ((job.com.members.powersetCard (job.com.f + 2)).biUnion fun J => T (syn J) : Finset (Ext Fq)) := by
    rintro γ ⟨sid', i', d', job', M', obj', key', h₁', h₂', -, J, v, hin, hJ, h₅, h₆, σ, hcut, h₇⟩
    cases f.eq h₁ h₁'
    cases f.eq h₂ h₂'
    have e (j) (hj : j ∈ J) : u j = v j := (epsilon_spec (p := fun v => Pt S K sid job M i d j v) ⟨_, h₅ j hj⟩).unique f (h₅ j hj)
    have hne : syn J ≠ 0 := fun h0 => h₆ (onCurves_of hc fun t => ((Reshare.syndrome_eq_zero_iff hc hin hJ _).1 (congrFun h0 t)).imp
      fun P b => ⟨b.1, fun j hj => (b.2 j hj).trans (by rw [if_pos hj, e j hj])⟩)
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
    refine ⟨J, mem_powersetCard.2 ⟨hin, hJ⟩, hm _ hne γ (Reshare.total_syndrome hc hin hJ (fun j t => if j ∈ J then u j t else 0) γ σ hcut fun j hj => ?_)⟩
    simp only [if_pos hj, e j hj, h₇ j hj]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ p.rows fun J _ => hT _).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_choose _ hc.1).trans (choose_le_top _ (by have := hc.2.2.2.1; omega)))
theorem ncard_coin (f : K.Firm) (hν : Function.Injective ω.2) (a : κ.Digest) :
    {r | BadCoin S ω K Γ H E a r}.ncard ≤ p.T.choose (min (p.f + 1) (p.T / 2)) * 16 ^ 6 := by
  rcases Set.eq_empty_or_nonempty {r | BadCoin S ω K Γ H E a r} with e | ⟨_, head, rest, sid, D, h, u, job, M, obj, key, h₁, h₂, h₃, hc, -⟩
  · simp [e]
  let P (j : Party p) := epsilon fun P => Holds S ω K sid job M D h j P
  have hsub : {r | BadCoin S ω K Γ H E a r} ⊆
      ((job.com.members.powersetCard (job.com.f + 1)).biUnion fun J => badAt Γ H E job M key D J P rest : Finset (Ext Fq)) := by
    rintro r ⟨head', rest', sid', D', h', u', job', M', obj', key', h₁', h₂', h₃', -, J, P', h₀, h₅, h₆, h₇⟩
    obtain ⟨rfl, rfl⟩ := h₁.unique f h₁' h₂ h₂'
    cases first_sid (f.1 _ _ _ h₂ h₂')
    cases f.eq h₃ h₃'
    obtain ⟨rfl, rfl⟩ := first_eq (f.1 _ _ _ h₂ h₂')
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
    refine ⟨J, mem_powersetCard.2 ⟨h₀, h₅⟩, ?_⟩
    have e : (fun u => ∑ j ∈ J, job.com.weight J j * tape job.com D (P j) u) = fun u => ∑ j ∈ J, job.com.weight J j * tape job.com D (P' j) u :=
      funext fun u => sum_congr rfl fun j hj => by
        rw [(epsilon_spec (p := fun P => Holds S ω K sid job M D h j P) ⟨_, h₆ j hj⟩).unique f hν (h₆ j hj)]
    unfold badAt at h₇ ⊢
    rw [e]; exact h₇
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ (16 ^ 6) fun J _ => card_badOf _ _ _ _).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_choose _ hc.1).trans (choose_le_top _ (by have := hc.2.2.2.1; omega)))
/-- Few challenges are bad at one point. -/
theorem bad_rare (f : K.Firm) (a : κ.Digest) :
    (unif (Ext Fq)).toOuterMeasure {r | Bad S ω K Γ H E a r} ≤ .ofReal (share p) := by
  have c : {r | Bad S ω K Γ H E a r}.ncard ≤
      p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows + p.T.choose (min (p.f + 1) (p.T / 2)) * 16 ^ 6 := by
    by_cases hν : Function.Injective ω.2
    · refine (Set.ncard_le_ncard (t := {r | BadDeal S K a r} ∪ {r | BadCoin S ω K Γ H E a r}) (fun r h => h.2) (Set.toFinite _)).trans ?_
      exact (Set.ncard_union_le _ _).trans (add_le_add (ncard_deal f a) (ncard_coin f hν a))
    · simp [Bad, hν]
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Engine.card_ext, share, ENNReal.ofReal_div_of_pos (by norm_num [q]),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow]
  gcongr
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast c)
end Gyre.Records.Late.Chain
