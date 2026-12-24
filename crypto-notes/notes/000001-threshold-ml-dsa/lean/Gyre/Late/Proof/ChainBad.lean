import Gyre.Late.Proof.Defs
import Gyre.Engine.Proof.Deal
import Gyre.Engine.Proof.Sound
import Gyre.Engine.Proof.Field
/-! # Bad challenges, as a function of what is known of digests -/
noncomputable section
namespace Gyre.Late.Chain
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {κ : Kinds p}

abbrev Place (κ : Kinds p) := κ.Key × κ.Digest × Party p × Party p
/-- Data with their digests, and keys with their hashes. -/
structure Know (κ : Kinds p) where (dat : Datum κ → κ.Digest → Prop) (kap : Place κ → κ.Digest → Prop)
def Know.Le (K K' : Know κ) : Prop := (∀ a d, K.dat a d → K'.dat a d) ∧ ∀ a d, K.kap a d → K'.kap a d
def Know.Firm (K : Know κ) : Prop := (∀ a b d, K.dat a d → K.dat b d → a = b) ∧ ∀ a b d, K.kap a d → K.kap b d → a = b
variable (S : Place κ → κ.Long) (ω : Draws κ) (K : Know κ)
def Pt (sid : κ.Digest) (job : Job κ) (M : Hellos κ) (i : Party p) (d : Digests κ) (j : Party p) (v : Rows p Fq) : Prop :=
  ∃ u key a, κ.pick (listed M) j d = some a ∧ K.dat (.parcel u) a ∧ K.kap (key, sid, i, j) (κ.kappa u) ∧
    v = κ.spread (rows job M) (S (key, sid, i, j)) + κ.item (rows job M) u
def BadDeal (a : κ.Digest) (γ : Ext Fq) : Prop := ∃ sid i d job M obj key, K.dat (.dealt sid i d) a ∧ K.dat (.list job M obj key) sid ∧
  #{i | (M i).isSome} ≤ p.T + p.f ∧ ∃ (J : Finset (Party p)) (v : Party p → Rows p Fq), #J = p.f + 2 ∧
    (∀ j ∈ J, j ∉ p.C ∧ (M j).isSome ∧ Pt S K sid job M i d j (v j)) ∧ ¬ Fit J v ∧
    ∃ σ : Fin (p.f + 1) → Ext Fq, ∀ j ∈ J, ∑ e, point j ^ e.val • σ e = total γ (v j)
inductive Link (head : κ.Digest) : View p → κ.Digest → Prop
  | nil : Link head [] head
  | snoc {rest V e d} : Link head rest V → K.dat (.next V e) d → Link head (rest ++ [e]) d
/-- The points that member `j` holds from the dealers `D`. -/
def Holds (sid : κ.Digest) (job : Job κ) (M : Hellos κ) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (j : Party p)
    (P : Party p → Rows p Fq) : Prop := ∀ i ∈ D, if i ∈ p.C then ∃ k ∈ h i, Pt S K sid job M i k.digests j (P i)
  else ∃ n : Fin p.procs, (M i).map (·.1) = some (ω.2 n) ∧ P i = fun t => (trim (rows job M) (ω.1.of n) t).at j
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def badAt (job : Job κ) (M : Hellos κ) (key : Option (Rho × Vec 6 Fq)) (D J : Finset (Party p)) (P : Party p → Party p → Rows p Fq) :
    View p → Finset (Ext Fq) := badOf fun s1 => programIn Γ H E (rows job M * (#D - p.f)) s1
  (fun u => ∑ j ∈ J, weight J j * tape D (P j) u) (job.task (p := p) (key.getD 0).1 (key.getD 0).2)
def BadCoin (a : κ.Digest) (r : Ext Fq) : Prop := ∃ head rest sid D h u job M obj key, Link K head rest a ∧
  K.dat (.first sid D h u) head ∧ K.dat (.list job M obj key) sid ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
  ∃ (J : Finset (Party p)) (P : Party p → Party p → Rows p Fq), #J = p.f + 1 ∧
    (∀ j ∈ J, (M j).isSome ∧ Holds S ω K sid job M D h j (P j)) ∧ r ∈ badAt Γ H E job M key D J P rest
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
  · rintro ⟨sid, i, d, job, M, obj, key, h₁, h₂, h₃, J, v, h₄, h₅, h₆⟩
    exact ⟨sid, i, d, job, M, obj, key, h.1 _ _ h₁, h.1 _ _ h₂, h₃, J, v, h₄,
      fun j hj => ⟨(h₅ j hj).1, (h₅ j hj).2.1, (h₅ j hj).2.2.mono h⟩, h₆⟩
  · rintro ⟨head, rest, sid, D, g, u, job, M, obj, key, h₁, h₂, h₃, h₄, J, P, h₅, h₆, h₇⟩
    exact ⟨head, rest, sid, D, g, u, job, M, obj, key, h₁.mono h, h.1 _ _ h₂, h.1 _ _ h₃, h₄, J, P, h₅,
      fun j hj => ⟨(h₆ j hj).1, (h₆ j hj).2.mono h⟩, h₇⟩

theorem Pt.unique (f : K.Firm) {sid job M i d j v v'} (h : Pt S K sid job M i d j v) (h' : Pt S K sid job M i d j v') : v = v' := by
  obtain ⟨u, key, a, h₁, h₂, h₃, rfl⟩ := h
  obtain ⟨u', key', a', h₁', h₂', h₃', rfl⟩ := h'
  cases h₁.symm.trans h₁'
  cases f.1 _ _ _ h₂ h₂'
  cases f.2 _ _ _ h₃ h₃'
  rfl
theorem Link.unique (f : K.Firm) {head head' rest rest' a sid sid' D D' h h' u u'} (l : Link K head rest a) (l' : Link K head' rest' a)
    (b : K.dat (.first sid D h u) head) (b' : K.dat (.first sid' D' h' u') head') : head = head' ∧ rest = rest' := by
  induction l generalizing rest' with
  | nil => cases l' with
    | nil => exact ⟨rfl, rfl⟩
    | snoc _ c => cases f.1 _ _ _ b c
  | snoc _ c ih => cases l' with
    | nil => cases f.1 _ _ _ b' c
    | snoc l' c' => cases f.1 _ _ _ c c'; obtain ⟨e, rfl⟩ := ih l'; exact ⟨e, rfl⟩
theorem Holds.unique (f : K.Firm) (hν : Function.Injective ω.2) {sid job M D g j P P'} (a : Holds S ω K sid job M D g j P)
    (a' : Holds S ω K sid job M D g j P') (u : ℕ) : tape D P u = tape D P' u := by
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
theorem card_badOf (n : ℕ) (τ : ℕ → Fq) (task : Task p) (V : View p) : #(badOf (fun s1 => programIn Γ H E n s1 τ task) V) ≤ 16 ^ 6 := by
  refine (epsilon_spec (p := fun bad : View p → Finset (Ext Fq) => (∀ V, #(bad V) ≤ 16 ^ 6) ∧ _) ?_).1 V
  suffices hs : Sound.Safe p True fun s1 => programIn Γ H E n s1 τ task by
    obtain ⟨-, bad, hc, hb⟩ := hs
    exact ⟨bad, hc, fun k V h1 h2 h3 h4 => (hb k V ⟨h1, h2, h3, h4⟩).2⟩
  cases task with
  | keygen =>
    simp only [programIn]
    split_ifs
    · exact (Sound.safe_bySums _ (fun (_ : Vec 5 Fq) (k : Option (Material Fq)) => k.elim .stop fun k => .echo <|
        byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) _ []).mono fun _ => trivial
    · exact Sound.safe_stop _
  | sign name w B =>
    simp only [programIn]
    split_ifs
    · unfold sign
      exact (Sound.safe_bySums _ _ _ []).mono fun _ => trivial
    · exact Sound.safe_stop _
theorem ncard_deal (hp : p.Ok) (f : K.Firm) (a : κ.Digest) :
    {γ | BadDeal S K a γ}.ncard ≤ (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows := by
  rcases Set.eq_empty_or_nonempty {γ | BadDeal S K a γ} with e | ⟨_, sid, i, d, job, M, obj, key, h₁, h₂, h₃, -⟩
  · simp [e]
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
    (ncard_badDeal hp (listed M) fun j => epsilon fun v => Pt S K sid job M i d j v)
  rintro γ ⟨sid', i', d', job', M', obj', key', h₁', h₂', -, J, v, h₄, h₅, h₆, σ, h₇⟩
  cases f.1 _ _ _ h₁ h₁'
  cases f.1 _ _ _ h₂ h₂'
  have e (j) (hj : j ∈ J) : (epsilon fun v => Pt S K sid job M i d j v) = v j :=
    (epsilon_spec (p := fun v => Pt S K sid job M i d j v) ⟨_, (h₅ j hj).2.2⟩).unique f (h₅ j hj).2.2
  refine ⟨by simpa [listed] using h₃, J, h₄, fun j hj => ⟨by simpa [listed] using (h₅ j hj).2.1, (h₅ j hj).1⟩,
    fun b => h₆ fun t => (b t).imp fun P b => ⟨b.1, fun j hj => (b.2 j hj).trans (congrFun (e j hj) t)⟩, σ, fun j hj => (h₇ j hj).trans (congrArg _ (e j hj).symm)⟩
theorem ncard_coin (f : K.Firm) (hν : Function.Injective ω.2) (a : κ.Digest) :
    {r | BadCoin S ω K Γ H E a r}.ncard ≤ (min (p.T + p.f) p.N).choose (p.f + 1) * 16 ^ 6 := by
  rcases Set.eq_empty_or_nonempty {r | BadCoin S ω K Γ H E a r} with e | ⟨_, head, rest, sid, D, h, u, job, M, obj, key, h₁, h₂, h₃, h₄, -⟩
  · simp [e]
  set L : Finset (Party p) := {i | (M i).isSome} with hL
  let P (j : Party p) := epsilon fun P => Holds S ω K sid job M D h j P
  have hsub : {r | BadCoin S ω K Γ H E a r} ⊆
      ((L.powersetCard (p.f + 1)).biUnion fun J => badAt Γ H E job M key D J P rest : Finset (Ext Fq)) := by
    rintro r ⟨head', rest', sid', D', h', u', job', M', obj', key', h₁', h₂', h₃', -, J, P', h₅, h₆, h₇⟩
    obtain ⟨rfl, rfl⟩ := h₁.unique f h₁' h₂ h₂'
    cases f.1 _ _ _ h₂ h₂'
    cases f.1 _ _ _ h₃ h₃'
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
    refine ⟨J, mem_powersetCard.2 ⟨fun j hj => by simpa [hL] using (h₆ j hj).1, h₅⟩, ?_⟩
    have e : (fun u => ∑ j ∈ J, weight J j * tape D (P j) u) = fun u => ∑ j ∈ J, weight J j * tape D (P' j) u :=
      funext fun u => sum_congr rfl fun j hj => by
        rw [(epsilon_spec (p := fun P => Holds S ω K sid job M D h j P) ⟨_, (h₆ j hj).2⟩).unique f hν (h₆ j hj).2]
    unfold badAt at h₇ ⊢
    rw [e]; exact h₇
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ (16 ^ 6) fun J _ => card_badOf _ _ _ _).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (le_min h₄ ((card_le_univ _).trans (by simp))))
/-- Few challenges are bad at one point. -/
theorem bad_rare (hp : p.Ok) (f : K.Firm) (a : κ.Digest) :
    (unif (Ext Fq)).toOuterMeasure {r | Bad S ω K Γ H E a r} ≤ .ofReal (share p) := by
  have c : {r | Bad S ω K Γ H E a r}.ncard ≤
      (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows + (min (p.T + p.f) p.N).choose (p.f + 1) * 16 ^ 6 := by
    by_cases hν : Function.Injective ω.2
    · refine (Set.ncard_le_ncard (t := {r | BadDeal S K a r} ∪ {r | BadCoin S ω K Γ H E a r}) (fun r h => h.2) (Set.toFinite _)).trans ?_
      exact (Set.ncard_union_le _ _).trans (add_le_add (ncard_deal hp f a) (ncard_coin f hν a))
    · simp [Bad, hν]
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, card_ext, share, ENNReal.ofReal_div_of_pos (by norm_num [q]),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow]
  gcongr
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast c)
end Gyre.Late.Chain
