import RobustTools.Proof.CertificatesInv
import SeedEngine.Proof.ChainTable
/-! Under a random oracle a clash among the hashed items is a collision in the table. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Judging
open Adaptive.Records (Scheme)
open SeedEngine.Proof.Chain (ro_extends ro_holds)
open scoped ENNReal
namespace Signed
variable {N f : ℕ} {J : Judging N f} {Γ : Scheme}

section Items
variable {G σ : Type} {RG : G → Type} {h : (x : G ⊕ Γ.Call N) → σ → PMF (Two RG (Scheme.Call.Reply Γ N) x × σ)}
  {hash : J.Item → Prog G RG J.Dg} {Rel : J.Item → J.Dg → σ → Prop}
  (keeps : ∀ {α : Type} (p : Code Γ N RG α) {u z g}, Rel z g u → ∀ r ∈ (lawWith h p u).support, Rel z g r.2)
  (got : ∀ {x u r}, r ∈ (lawWith h (Judging.digest hash x) u).support → Rel x r.1 r.2)
/-- Each item of the list stands in the relation to its digest. -/
def Holds (Rel : J.Item → J.Dg → σ → Prop) (l : List (J.Kid × J.Item × J.Dg)) (u : σ) : Prop := ∀ y ∈ l, Rel y.2.1 y.2.2 u
include keeps got

theorem holds_step (x : G ⊕ J.Act Γ) (s : J.State) (u : σ) (i : Holds Rel s.seen u) :
    ∀ r ∈ (lawWith h (parties hash x s) u).support, Holds Rel r.1.2.seen r.2 := by
  intro r hr
  have old : Holds Rel s.seen r.2 := fun y hy => keeps _ (i y hy) r hr
  have new {κ z g u'} {p : Code Γ N RG _} (hg : (g, u') ∈ (lawWith h (Judging.digest hash z) u).support)
      (k : r ∈ (lawWith h p u').support) : Holds Rel ((κ, z, g) :: s.seen) r.2 := fun y hy =>
    (List.mem_cons.1 hy).elim (fun e => e ▸ keeps p (got hg) r k) (old y)
  rcases x with y | _ | j | ⟨κ, ω⟩ | ⟨κ, x⟩ | ⟨κ, l, x, σ⟩ | ⟨κ, m, d⟩ | ⟨κ, l, d, a, a'⟩ | ⟨κ, l, x⟩ <;> simp only [parties] at hr
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact old
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact old
  · split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact old
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
  · obtain rfl := mem_lawWith_pure.1 hr
    split_ifs at old ⊢ <;> exact old
  · obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    have := new (κ := κ) hg hr
    dsimp only at hr
    split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact this
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
  · rcases hω : s.store κ with _ | ω <;> rw [hω] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
    obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    have := new (κ := κ) hg hr
    obtain ⟨c, -, hr⟩ := mem_lawWith_seq.1 hr
    split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact this
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
  · rcases hω : s.store κ with _ | ω <;> rw [hω] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
    obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    have := new (κ := κ) hg hr
    dsimp only at hr
    split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact this
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
  · rcases hω : s.store κ with _ | ω <;> rw [hω] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
    obtain ⟨⟨g, u'⟩, hg, hr⟩ := mem_lawWith_seq.1 hr
    have := new (κ := κ) hg hr
    obtain ⟨c, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨c', -, hr⟩ := mem_lawWith_seq.1 hr
    split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact this
    · obtain rfl := mem_lawWith_pure.1 hr; exact old
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact old

theorem holds_play (B : J.Adversary Γ RG) (u : σ) : ∀ r ∈ (lawWith h (play hash B) u).support, Holds Rel r.1.2.2 r.2 := by
  intro r hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have i : Holds Rel z.1.2.seen z.2 := lawWith_serve_inv (Inv := fun (s : J.State) (u : σ) => Holds Rel s.seen u)
    (holds_step keeps got) B (s := ⟨fun _ => none, [], [], fun _ => False⟩) (fun _ h => absurd h List.not_mem_nil) z hz
  obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine fun y hy => (List.mem_append.1 hy).elim (fun k => ?_) fun k => keeps _ (i y k) w hw
  generalize z.1.1 = c at hw
  cases c <;> obtain ⟨a, ha, hw⟩ := mem_lawWith_seq.1 hw
  · obtain ⟨_, -, hw⟩ := mem_lawWith_seq.1 hw
    obtain rfl := mem_lawWith_pure.1 hw
    cases k
  · have := keeps _ (got ha) w hw
    obtain ⟨_, -, hw⟩ := mem_lawWith_seq.1 hw
    obtain ⟨_, -, hw⟩ := mem_lawWith_seq.1 hw
    obtain rfl := mem_lawWith_pure.1 hw
    obtain rfl := List.mem_singleton.1 k
    exact this

end Items

variable [Fintype J.Dg] [Nonempty J.Dg] {α : Type}

abbrev Hashes (J : Judging N f) : J.Item → Type := fun _ => J.Dg
abbrev Table (J : Judging N f) := Tab (Hashes J)
abbrev uniform (J : Judging N f) [Fintype J.Dg] [Nonempty J.Dg] : (z : J.Item) → PMF (Hashes J z) := fun _ => unif J.Dg
/-- The logged service beside the oracle, as a host. -/
def random (x : J.Item ⊕ Γ.Call N) (u : Γ.Book N × Table J) : PMF (Two (Hashes J) (Scheme.Call.Reply Γ N) x × Γ.Book N × Table J) :=
  (Γ.beside N True (Env.random (uniform J))).answer x u

theorem serve_calls (x : Γ.Call N) (b : Γ.Book N) : Law.Calls (fun _ => true) (Scheme.serve True x b : Prog J.Item (Hashes J) _) 0 := by
  cases x <;> first | trivial | exact fun _ _ => trivial

/-- The table keeps its entries. -/
theorem keeps (p : Code Γ N (Hashes J) α) {u z g} (h : u.2 z = some g) : ∀ r ∈ (lawWith random p u).support, r.2.2 z = some g := by
  refine lawWith_inv (Inv := fun u : Γ.Book N × Table J => u.2 z = some g) (fun x u i r hr => ?_) p h
  rcases x with y | x <;> obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact ro_extends ho z g i
  · exact lawWith_inv (h := ro (uniform J)) (Inv := fun T => T z = some g) (fun _ _ i _ hr => ro_extends hr z g i) _ i o ho
theorem mem_hash {x u r} (h : r ∈ (lawWith random (Judging.digest (Γ := Γ) (J := J) call x) u).support) : r.2.2 x = some r.1 := by
  obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := mem_lawWith_pure.1 h
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  exact ro_holds ho

/-- Two points of the table have one value. -/
def Coll (T : Table J) : Prop := ∃ z z' v v', z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ v = v'

/-- The birthday bound beside the service. -/
theorem coll_le (p : Code Γ N (Hashes J) α) {Q : ℕ} (hp : p.Calls Sum.isLeft Q) (b : Γ.Book N) :
    mean (lawWith random p (b, fun _ => none)) (fun r => ind (Coll r.2.2)) ≤ Q * (Q * (Fintype.card J.Dg : ℝ≥0∞)⁻¹) := by
  have one (x z : J.Item) (w : J.Dg) (_ : x ≠ z) : mean (uniform J x) (fun v => ind (v = w)) ≤ (Fintype.card J.Dg : ℝ≥0∞)⁻¹ :=
    ((mean_ind_eq ..).trans (unif_apply w)).le
  refine (mean_lawWith_le_calls (h := random) (Ψ := fun u => ind (Coll u.2)) (o := Sum.isLeft) (c := Sum.isLeft)
    (Inv := fun m u => Tab.size u.2 + m ≤ Q) (fun x u m l i r hr => ?_) (fun x u m l i => ?_) hp.law hp.law
    (by simp [Tab.size, Tab.dom])).trans (by rw [ind_neg (by simp [Coll]), zero_add])
  · rcases x with y | x <;> obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at l; omega⟩
      refine le_trans ?_ i
      have := ro_size _ ho
      simp only [Sum.isLeft_inl, Bool.toNat_true, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      calc Tab.size o.2 + m ≤ Tab.size u.2 + 1 + m := by gcongr
        _ = _ := by ring
    · have := ro_table_grows (uniform J) (serve_calls x u.1) (fun _ => rfl) u.2 o ho
      exact le_trans (add_le_add_left (by simpa using this) _) i
  · rcases x with y | x
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at l; omega⟩
      obtain ⟨Q, rfl⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by have : ((m + 1 : ℕ) : ℕ∞) ≤ Q := le_add_self.trans i; norm_cast at this; omega⟩
      have size : Tab.size u.2 ≤ Q := by
        refine (ENat.add_le_add_iff_right (k := 1) ENat.one_ne_top).1 (le_trans ?_ (i.trans (by push_cast; rfl)))
        gcongr; push_cast; exact le_add_self
      have := ro_birthday (uniform J) (fun _ v => v) one (call y) (n := 1) ⟨le_rfl, fun _ => trivial⟩ u.2 size
      rw [lawWith_call] at this
      exact (mean_map ..).trans_le (this.trans (le_of_eq (by simp [Coll])))
    · have := ro_birthday (uniform J) (fun _ v => v) one _ (serve_calls x u.1) u.2 (s₀ := Q) (le_self_add.trans i)
      exact (mean_map ..).trans_le (this.trans (le_of_eq (by simp [Coll])))
end Signed

theorem clashesRarely : ClashesRarely := fun N f J Γ _ _ B Q hQ => by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [clashes, Env.law_map, ← mean_ind_true, mean_map, Env.mean_law]
  refine mean_le _ fun u hu => ?_
  obtain ⟨b, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hT
  refine le_trans (mean_ind_mono _ fun r hr ⟨κ, x, x', g, ne, a, a'⟩ =>
    ⟨x, x', g, g, ne, Signed.holds_play (Rel := fun x g u => u.2 x = some g) Signed.keeps Signed.mem_hash B _ r hr _ a,
      Signed.holds_play (Rel := fun x g u => u.2 x = some g) Signed.keeps Signed.mem_hash B _ r hr _ a', rfl⟩)
    ((Signed.coll_le _ hQ b).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, sq, div_eq_mul_inv, mul_assoc]

end RobustTools.Proof
