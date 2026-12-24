import GyreHelped.Links.Witness.Signs.Ops
import GyreHelped.Links.Witness.PlayLike
import Common.Laws
/-! # The three steps of the links on a table

What each step gives a party when its peers' messages reach it as they were sent. The two ends of a pair hash one key if each link
decapsulates to its secret (`Choice.Opens.meets`), which some seeds do for a KEM that does not always fail (`exists_opens`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine

/-! ## The three steps on a table -/
section Steps
variable {N : Net} {κ : Capsule Key} {S : ℕ} (g : (x : Kem.Ask κ (N.Pair S) (N.Link S) ⊕ N.Raw κ) → Two Kem.Ask.Reply Net.Raw.Out x)
  (pub : N.Pair S → κ.EK) (own : N.R → N.P → Key × Key) {B : N.Ends κ} {l : List N.R} {r : N.R} {a : N.P} {σ : Fin S}
theorem eval_peers {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (a : N.P) (f : N.P → Prog Z V α) :
    eval g (Net.peers a f) = fun b => if b ∈ N.members.erase a then some (eval g (f b)) else none := by
  rw [Net.peers, eval_eachOf]
  funext b
  split
  · rw [eval_map]
  · rfl
/-- The key that `a` hashes from the secret that it sent and the ciphertext that it took. -/
def hashed (fresh : Bool) (r : N.R) (σ : Fin S) (a b : N.P) (s : Key) (c : κ.CT) : Key :=
  g (.inr (Net.ordered fresh r a b s (g (.inl (.open (N.pair σ fresh a) c)))))
theorem real_first (keys) (hB : B r a = .idle) (hs : N.slot S (N.enter l r) r = some σ) (ha : a ∈ N.honest) : ∃ sent,
    eval g (Net.real pub own (.first r a keys) (B, l)) =
      (some (pub (some σ, a), fun b => (sent b).map (·.1)), B.put r a (.first sent), N.enter l r) ∧
    ∀ b ∈ N.members.erase a, ∀ x ∈ N.link σ false a b, sent b = some (g (.inl (.link x))) := by
  refine ⟨eval g (Net.peers a fun b => Net.encapsulate (N.link σ false a b) (keys b)),
    by simp only [Net.real, hB, hs, if_pos ha, eval_bind, eval_pure], fun b hb x hx => ?_⟩
  simp only [eval_peers, if_pos hb, Option.mem_def.1 hx]
  rfl
theorem real_second (fresh cts) {sent} (hB : B r a = .first sent) (hs : N.slot S l r = some σ) : ∃ v k n t,
    eval g (Net.real pub own (.second r a fresh cts) (B, l)) = (some v, B.put r a (.second k n fresh t), l) ∧ k a = (own r a).1 ∧
    ∀ b ∈ N.members.erase a, fresh b = pub (some σ, b) → ∀ x ∈ N.link σ true a b,
      k b = hashed g false r σ a b (((sent b).map (·.2)).getD 0) (cts b) ∧ t b = (show κ.CT × Key from g (.inl (.link x))).2 ∧
      v b = some ((show κ.CT × Key from g (.inl (.link x))).1,
        g (.inr (.link (hashed g false r σ a b (((sent b).map (·.2)).getD 0) (cts b)) r a b (pub (some σ, a)) (fresh b)
          (show κ.CT × Key from g (.inl (.link x))).1))) := by
  refine ⟨_, _, _, _, by simp only [Net.real, hB, hs, eval_bind, eval_pure]; rfl, update_self .., fun b hb e x hx => ?_⟩
  simp only [update_of_ne (mem_erase.1 hb).1, eval_peers, if_pos hb, eval_bind, if_pos e, Option.mem_def.1 hx, Option.map_some,
    Option.getD_some, eval_pure]
  exact ⟨rfl, rfl, rfl⟩
theorem real_third (cts tags) {k n f t} (hB : B r a = .second k n f t) (hs : N.slot S l r = some σ)
    (ok : ∀ b ∈ N.members.erase a, tags b = g (.inr (.link (k b) r b a (f b) (pub (some σ, a)) (cts b)))) : ∃ k',
    eval g (Net.real pub own (.third r a cts tags) (B, l)) = (true, B.put r a (.linked k k'), l) ∧ k' a = (own r a).2 ∧
    ∀ b ∈ N.members.erase a, k' b = hashed g true r σ a b (t b) (cts b) := by
  refine ⟨?k, ?e, ?a, fun b hb => ?_⟩
  case e =>
    simp only [Net.real, hB, hs, eval_bind]
    rw [if_pos]
    · simp only [eval_bind, eval_pure]; rfl
    · intro c y hy
      simp only [eval_peers] at hy
      split at hy
      · next hc => cases hy; rw [eval_map]; exact ok c hc
      · cases hy
  case a => exact update_self ..
  simp only [update_of_ne (mem_erase.1 hb).1, eval_peers, if_pos hb, eval_bind, Option.getD_some]
  rfl
theorem ordered_symm (g : (x : N.Raw κ) → x.Out) (f) {a b : N.P} (h : a ≠ b) (s t : Key) :
    @Eq Key (g (Net.ordered f r a b s t)) (g (Net.ordered f r b a t s)) := by
  unfold Net.ordered
  rw [min_comm, max_comm]
  rcases lt_or_gt_of_ne h with q | q
  · rw [if_pos q, if_pos q, if_neg q.not_gt, if_neg q.not_gt]
  · rw [if_neg q.not_gt, if_neg q.not_gt, if_pos q, if_pos q]
end Steps

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}
theorem link_some (ok : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (σ : Fin S) (f : Bool) {a b : Role p} (h : party a ≠ party b) :
    ∃ x, (net p L).link σ f (party a) (party b) = some x ∧ (net p L).host x = (net p L).pair σ f (party b) :=
  ⟨_, dif_pos ⟨(party_honest ok a).2 (good hC a), (party_honest ok b).2 (good hC b), h⟩, rfl⟩
/-- **Links that open give one key to both ends.** -/
theorem Choice.Opens.meets {C : Choice p L κ S} (h : C.Opens) (ok : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (σ r) : C.Meets σ r := by
  intro f a b ne
  obtain ⟨x, hx, ex⟩ := link_some (L := L) ok hC σ f ne
  obtain ⟨y, hy, ey⟩ := link_some (L := L) ok hC σ f ne.symm
  have e₁ := h x
  have e₂ := h y
  rw [ex] at e₁
  rw [ey] at e₂
  unfold Choice.pairKey carried
  rw [hx, hy]
  simp only [Option.elim]
  erw [e₁, e₂]
  exact ordered_symm (N := net p L) C.raw f ne _ _
theorem mem_eachOf {ι α : Type} [Fintype ι] {f : ι → PMF α} {v : ι → α} (h : ∀ i, v i ∈ (f i).support) : v ∈ (eachOf f).support := by
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨fun k => v ((Fintype.equivFin ι).symm k), ?_, by simp⟩
  rw [PMF.mem_support_iff, each_apply]
  exact prod_ne_zero_iff.2 fun k _ => h _
/-- **Seeds that open exist** for a KEM that does not always fail. -/
theorem exists_opens {K X : Type} [Fintype K] [Fintype X] (host : X → K) (h : κ.failure < 1) :
    ∃ z ∈ (Kem.seeds κ host).support, ∀ x, κ.decaps (z.keys (host x)).2 (z.links x).1 = (z.links x).2 := by
  obtain ⟨k, hk, c, hc, e⟩ : ∃ k ∈ κ.keygen.support, ∃ c ∈ (κ.encaps k.1).support, κ.decaps k.2 c.1 = c.2 := by
    by_contra no
    push Not at no
    refine h.ne ?_
    rw [Capsule.failure, (PMF.apply_eq_one_iff _ _).2, ENNReal.toReal_one]
    refine (Set.eq_singleton_iff_nonempty_unique_mem).2 ⟨PMF.support_nonempty _, fun y hy => ?_⟩
    obtain ⟨k, hk, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [(PMF.mem_support_pure_iff _ _).1 hy]
    exact eq_true (no k hk c hc)
  refine ⟨⟨fun _ => k, fun _ => c, 0⟩, ?_, fun _ => e⟩
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ => k, mem_eachOf fun _ => hk, ?_⟩
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ => c, mem_eachOf fun _ => hc, ?_⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩

end GyreHelped.Links.Witness
