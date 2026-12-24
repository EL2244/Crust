import Refine.Glaze.Proof.Top
import Refine.Glaze.Proof.Passed
import Refine.Glaze.Statement.Model
import Glaze.Proof.OneView
/-! # A response leaves only after the checks of the model -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Finset
variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges}

theorem release_ok {p : Pool} {b k y links bd sent rest out} (h : (p.release O Γ κ b k y links bd sent rest).Gives out) :
    ∃ rs t pick, p.replies.all rest = .ok rs ∧ p.toss = some t ∧ bd.picks[k]! = some pick ∧
      ((List.range p.set.length).foldlM (fun sum l => if l = p.place then pure sum else
        (sum + ·) <$> p.checkReply O Γ t b k bd.content pick l sent[l]! rs[l]!) links : Run Four).Gives
          t.links[b * Γ.perBlock + k]! ∧
      out = p.respond O Γ κ bd.content (b * Γ.perBlock + k) pick.c y := by
  unfold Pool.release at h
  obtain ⟨rs, h1, g1⟩ := run_bind.1 h
  obtain ⟨t, h2, g2⟩ := run_bind.1 g1
  obtain ⟨pick, h3, g3⟩ := run_bind.1 g2
  obtain ⟨sum, h4, g4⟩ := run_bind.1 g3
  obtain ⟨_, h5, g5⟩ := run_bind.1 g4
  obtain rfl := need_ok.1 (run_except.1 h5)
  exact ⟨rs, t, pick, run_except.1 h1, orElse_ok.1 (run_except.1 h2), orElse_ok.1 (run_except.1 h3), h4, (run_pure.1 g5).symm⟩

theorem checkReply_ok (A : Asked) {l : ℕ} {x : Four} (hl : l ≠ A.p.place)
    (h : (A.p.checkReply O Γ A.t A.b A.k A.bd.content A.pick l A.sent[l]! A.replies[l]!).Gives x) :
    A.Accepts O Γ l ∧ x = A.share Γ l := by
  unfold Pool.checkReply at h
  simp only [run_bind, run_pure, run_except, run_option, need_ok, orElse_ok] at h
  obtain ⟨-, ⟨-, h1⟩, r, h2, -, h3, -, h4, st, h5, a, h6, -, rfl, rfl⟩ := h
  refine ⟨⟨r, h2, h1, by rwa [Asked.attempt, ← Nat.add_assoc], h4, st, h5, h6⟩, ?_⟩
  rw [Asked.share, if_neg hl, show A.proved Γ l = some r from h2]
  rfl

/-- After the loop of Answer, each other reply was accepted, and the shares of the link sum to what the loop gave. -/
theorem fold_ok (A : Asked) (hp : A.p.place < A.p.set.length) {x : Four}
    (h : ((List.range A.p.set.length).foldlM (fun sum l => if l = A.p.place then pure sum else
      (sum + ·) <$> A.p.checkReply O Γ A.t A.b A.k A.bd.content A.pick l A.sent[l]! A.replies[l]!) A.links : Run Four).Gives x) :
    (∀ l < A.p.set.length, l ≠ A.p.place → A.Accepts O Γ l) ∧ ∑ l ∈ range A.p.set.length, A.share Γ l = x := by
  have := foldlM_run (fun k (s : Four) => (∀ l < k, l ≠ A.p.place → A.Accepts O Γ l) ∧
    s = A.links + ∑ l ∈ range k, if l = A.p.place then 0 else A.share Γ l) h (by simp) fun k _ a c ha hc => by
      by_cases e : k = A.p.place
      · rw [if_pos e] at hc
        obtain rfl := run_pure.1 hc
        exact ⟨fun l hl hn => ha.1 l (by omega) hn, by rw [sum_range_succ, if_pos e, add_zero]; exact ha.2⟩
      · rw [if_neg e] at hc
        obtain ⟨y, hy, rfl⟩ := run_map.1 hc
        obtain ⟨h1, rfl⟩ := checkReply_ok A e hy
        refine ⟨fun l hl hn => ?_, by rw [sum_range_succ, if_neg e, ha.2, add_assoc]⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · exact ha.1 l hl hn
        · exact h1
  refine ⟨this.1, ?_⟩
  rw [this.2, ← add_sum_erase _ _ (mem_range.2 hp), ← add_sum_erase _ (fun l => if l = A.p.place then 0 else A.share Γ l)
    (mem_range.2 hp), if_pos rfl, zero_add, Asked.share, if_pos rfl]
  exact congrArg _ (sum_congr rfl fun l hl => (if_neg (ne_of_mem_erase hl)).symm)

theorem sum_zmod {M : Type} [AddCommMonoid M] (n : ℕ) [NeZero n] (f : ℕ → M) : ∑ j : ZMod n, f j.val = ∑ l ∈ range n, f l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact Fin.sum_univ_eq_sum_range f (m + 1)
theorem sum_list (x : List F) : ∑ l ∈ range x.length, x[l]! = x.sum := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => x[l]!), ← Fin.sum_univ_getElem]
  exact sum_congr rfl fun l _ => getElem!_pos x l.val l.isLt

theorem passes (A : Asked) (hs : A.sent.length = A.p.set.length) (h1 : A.sent[A.p.place]! = A.bd.scores[A.k]!)
    (h2 : InWindow Γ A.sent) (h3 : ∀ l < A.p.set.length, l ≠ A.p.place → A.Accepts O Γ l)
    (h4 : ∑ l ∈ range A.p.set.length, A.share Γ l = A.t.links[A.attempt Γ]!)
    {n : ℕ} [NeZero n] {P C K L : Type} {sc : Glaze.Scene n F P C K L} {i : ZMod n} (h : A.Sees O Γ sc i) :
    sc.Passes (n - 1) i := by
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨?_, ?_, h.window _ ?_, fun j hj => h.accepts j (h3 _ (h.size ▸ ZMod.val_lt j) fun e => ?_)⟩
  · rw [h.list, h.sent, h.place, h1, Asked.share, if_pos rfl]
  · simp only [h.list]
    rw [sum_zmod n (A.share Γ), h.link, ← h4, ← h.size]
  · have : sc.total i = A.sent.sum := by
      simp only [Glaze.Scene.total, h.list]
      rw [sum_zmod n fun l => A.sent[l]!, h.size, ← hs, sum_list]
    simpa only [InWindow, this, List.sum_singleton] using h2
  · obtain rfl : j = i := ZMod.val_injective n (e.trans h.place.symm)
    exact ((Glaze.Proof.ring n (n - 1) (by omega)).1 j).2 hj

/-- The masks of a member split into those toward members outside S, and padOf. -/
theorem masks_split (A : Asked) (hn : A.p.set.Nodup) {L : Type} (ℓ : L) (S : L → Finset (Fin Γ.n))
    (m : Glaze.Masks Γ.n L (Fin (Γ.l * 256) → Fq)) (i : Fin Γ.n) (hi : i.val = κ.id) (hS : i ∈ S ℓ)
    (hm : ∀ j ∈ S ℓ, j.val ∈ A.p.set ∧ (i < j → m ℓ i j = A.maskWith O Γ κ j) ∧ (j < i → m ℓ j i = A.maskWith O Γ κ j))
    (x : Fin (Γ.l * 256)) : (A.value O Γ κ (S ℓ) + Glaze.padOf S m ℓ i) x =
      Pool.bare κ A.pick.c A.y x + A.p.masks O κ A.bd.content (A.attempt Γ) x := by
  unfold Asked.value Glaze.padOf Pool.masks
  rw [← List.sum_toFinset _ (hn.filter _), ← List.sum_toFinset _ hn, List.toFinset_filter,
    ← sum_filter_add_sum_filter_not A.p.set.toFinset fun j => ∀ i ∈ S ℓ, i.val ≠ j]
  simp only [Pi.add_apply, Finset.sum_apply, decide_eq_true_eq, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) ?_)
  · have hj : κ.id ≠ j := hi ▸ (mem_filter.1 hj).2 i hS
    by_cases e : κ.id < j
    · rw [if_pos e, if_pos e]; rfl
    · rw [if_neg e, if_neg e, if_pos (by omega)]; rfl
  · have : (A.p.set.toFinset.filter fun j => ¬ ∀ i ∈ S ℓ, i.val ≠ j) = (S ℓ).map Fin.valEmbedding := by
      ext j
      simp only [mem_filter, List.mem_toFinset, mem_map, Fin.valEmbedding_apply, not_forall, not_not, ne_eq]
      exact ⟨fun ⟨_, a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨c ▸ (hm a b).1, a, b, c⟩⟩
    rw [this, sum_map]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨-, a, b⟩ := hm j hj
    simp only [Fin.valEmbedding_apply, ← hi, ← Fin.lt_def]
    by_cases e : i < j
    · rw [if_pos e, if_pos e, a e]; rfl
    · rw [if_neg e, if_neg e]
      by_cases e' : j < i
      · rw [if_pos e', if_pos e', b e']; rfl
      · rw [if_neg e', if_neg e']; rfl

/-- What a signer that answers has checked. -/
theorem answered [Ext] {g K O ρ} (S : Premises g K O ρ) {s} (hs : Reached g K s) {msg : Slice U8} {out s'}
    (hm : msg.length < 2 ^ 32) (e : Ask.run s (.answer msg) = .ok (.ok out, s')) :
    ∃ A : Asked, A.At (signerOf s) (bytes msg.val) ∧ A.sent.length = A.p.set.length ∧ A.sent[A.p.place]! = A.bd.scores[A.k]! ∧
      InWindow (setting g) A.sent ∧ (∀ l < A.p.set.length, l ≠ A.p.place → A.Accepts O (setting g) l) ∧
      ∑ l ∈ range A.p.set.length, A.share (setting g) l = A.t.links[A.attempt (setting g)]! ∧ A.p.set.Nodup ∧
      out = A.p.respond O (setting g) (keyOf K) A.bd.content (A.attempt (setting g)) A.pick.c A.y ∧
      A.Seated (setting g) (keyOf K) (bytes msg.val) := by
  have step := hs.took S (a := .answer msg) hm e
  have good := (hs.stands S).good
  rcases onPool_cases step with ⟨h, -⟩ | ⟨p, p', h1, h2, -⟩
  · cases h
  rcases answer_cases h2 with ⟨⟨_, h⟩, -⟩ | ⟨y, links, bd, k, sent, -, hid, hb, h3, -, h4⟩
  · cases h
  obtain ⟨rs, t, pick, r1, r2, r3, r4, rfl⟩ := release_ok h4
  have hp := good p h1
  have hB := hp.state _ hb
  rw [h3] at hB
  obtain ⟨-, -, -, -, b1, b2, b3, -⟩ := hB
  let A : Asked := ⟨p, t, blockIn (bytes msg.val), k, y, links, bd, sent, pick, rs⟩
  obtain ⟨f1, f2⟩ := fold_ok A hp.place.1 r4
  exact ⟨A, ⟨h1, r2, rfl, h3, r3, r1⟩, b1, b2, b3, f1, f2, hp.set.2.2.2.1.imp ne_of_lt, rfl,
    hid, hp.set.1, hp.set.2.1, hp.set.2.2.2.1, hp.place⟩

theorem releases : Releases := by
  intro _ g K O ρ S s hs msg out s' hm e Γ κ
  obtain ⟨A, hA, b1, b2, b3, f1, f2, hn, rfl, st⟩ := answered S hs hm e
  refine ⟨A, hA, st, fun n _ P C K L sc i h => ?_, fun L ℓ S m i hi hS hm => ?_⟩
  · have pass := passes A b1 b2 b3 f1 f2 h
    exact ⟨pass, fun a b c d e f => Glaze.Proof.oneView n F P C K L sc b c i a d pass e f⟩
  · unfold Pool.respond
    refine congrArg (pack 23) (List.ext_getElem (by simp [Γ]) fun x h1 h2 => ?_)
    rw [List.getElem_ofFn, masks_split A hn ℓ S m i hi hS hm, List.getElem_map, List.getElem_range]

end Refine.Glaze
