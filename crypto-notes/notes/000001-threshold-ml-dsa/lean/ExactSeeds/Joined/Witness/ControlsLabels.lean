import ExactSeeds.Joined.Statement.Completes
import Common.Tools.Mean
/-! # Control: masks need a label for each batch

The true reply to Fetch is a form in the key less a mask. Under the labels of the game, two attempts of batches with different names get
independent uniform replies. If all batches read one label, the masks of two attempts with one index cancel, and the difference of
the replies shows a difference of two entries of `c s`. The statements are on values at one place. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open Shares (Engine)
open Shares.Engine (Seen hand sameMasks)
open scoped BigOperators

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}

/-- A map that some permutation moves by each shift takes the uniform distribution to the uniform distribution. -/
theorem unif_of_shifts {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [AddCommGroup β] (f : α → β)
    (h : ∀ d, ∃ e : α ≃ α, ∀ a, f (e a) = f a + d) : (unif α).map f = unif β := ext_mean fun g => by
  rw [mean_map, ← mean_const (unif β) (mean (unif α) fun a => g (f a))]
  have (d : β) : mean (unif α) (fun a => g (f a)) = mean (unif α) fun a => g (f a + d) := by
    obtain ⟨e, he⟩ := h d
    rw [← mean_unif_equiv e]; simp only [he]
  rw [show (fun _ : β => mean (unif α) fun a => g (f a)) = fun d => mean (unif α) fun a => g (f a + d) from funext this, mean_comm]
  simp only [show ∀ a, mean (unif β) (fun d => g (f a + d)) = mean (unif β) g from fun a => mean_unif_equiv (Equiv.addLeft (f a)) g,
    mean_const]

/-- The true reply to Fetch at row `h` of the slot `x`, for the values `w` and the streams `t`. -/
def fetchReply (A : Mat) (w : G.Wires) (t : G.Streams) (s : G.Seen) (one : Bool) (x : Shares.Seat Γ.σ) (h : Fin x.1.height) : Fp :=
  s.term A (hand w t s.tag none) one (.plain .short (.fetch x h))
theorem fetchReply_eq (A : Mat) (w : G.Wires) (t : G.Streams) (s : G.Seen) (one x h) : fetchReply A w t s one x h =
    s.inner ⟨w, 0⟩ x h - ∑ U, t.mask s.tag U (.plain .short (.fetch x h)) :=
  congrArg (· - _) (add_zero _)

/-- The streams with `d` added to the masks. -/
def bump (d : G.Tag → SeedEngine.Sets G.H Γ.f → G.One) : G.Streams ≃ G.Streams where
  toFun t := { t with mask := t.mask + d }
  invFun t := { t with mask := t.mask - d }
  left_inv t := by simp
  right_inv t := by simp

/-- **Two names, two masks.** A party has passed two batches with different names, under the last digests in the tags of two attempts.
Over the hidden streams, the true replies to Fetch on these attempts are uniform and independent, for all keys, wires and known streams. -/
theorem labels_hide (C : Finset G.H) {st : J.State} {i : G.H} (fixed : st.known ≠ none) {s s' : G.Seen} {b b' : ℕ} {B B' : J.Book}
    (e : byDigest (st.party i).books s.tag.1 = some b) (e' : byDigest (st.party i).books s'.tag.1 = some b')
    (hB : (st.party i).books[b]? = some B) (hB' : (st.party i).books[b']? = some B') (apart : B.rid ≠ B'.rid)
    (A : Mat) (w : G.Wires) (one : Bool) (x x' : Shares.Seat Γ.σ) (h : Fin x.1.height) (h' : Fin x'.1.height) :
    (unif G.Streams).map (fun hid => (fetchReply A w (reads C hid st i) s one x h, fetchReply A w (reads C hid st i) s' one x' h')) =
      unif (Fp × Fp) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 fixed
  let l : G.Tag := (J.digest B.rid, s.tag.2)
  let l' : G.Tag := (J.digest B'.rid, s'.tag.2)
  have ne : l ≠ l' := fun c => apart (J.digest.injective (congrArg Prod.fst c))
  have m (hid : G.Streams) : (reads C hid st i).mask s.tag = fun U => if U = G.plus then hid.mask l U else k.1.mask l U := by
    simp only [reads, labelled, e, Option.bind_some, hB, Option.elim_some, hk]; rfl
  have m' (hid : G.Streams) : (reads C hid st i).mask s'.tag = fun U => if U = G.plus then hid.mask l' U else k.1.mask l' U := by
    simp only [reads, labelled, e', Option.bind_some, hB', Option.elim_some, hk]; rfl
  have sum (t u : SeedEngine.Sets G.H Γ.f → G.One) (y : G.Spot) (d : G.One) :
      ∑ U, (if U = G.plus then t U + d else u U) y = ∑ U, (if U = G.plus then t U else u U) y + d y := by
    rw [← sum_erase_add _ _ (mem_univ G.plus), ← sum_erase_add _ _ (mem_univ G.plus), if_pos rfl, if_pos rfl, add_assoc]
    exact congrArg₂ _ (sum_congr rfl fun U hU => by rw [if_neg (ne_of_mem_erase hU), if_neg (ne_of_mem_erase hU)]) rfl
  refine unif_of_shifts _ fun d => ?_
  let v : G.One := update 0 (.plain .short (.fetch x h)) (-d.1 : Fp)
  let v' : G.One := update 0 (.plain .short (.fetch x' h')) (-d.2 : Fp)
  refine ⟨bump fun y _ => if y = l then v else if y = l' then v' else 0, fun hid => ?_⟩
  simp only [fetchReply_eq, m, m', bump, Equiv.coe_fn_mk, Pi.add_apply, if_pos, if_neg ne.symm, sum, v, v', update_self]
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

/-- **One label, no mask.** If masks are read under one label for all batches, two attempts with one index have one mask at each place.
Where the wires `b` of the slot pick the columns `ι` and `ι'`, the difference of the true replies to Fetch is the difference of two entries of
`c s` and `c' s` modulo `p`, for all streams. -/
theorem one_label_shows (A : Mat) (w : G.Wires) (t : G.Streams) {s s' : G.Seen} (same : s.tag.2 = s'.tag.2) (one : Bool)
    (x : Shares.Seat Γ.σ) (h : Fin x.1.height) {ι ι' : ℕ} (hι : ι < x.1.width) (hι' : ι' < x.1.width)
    (pick : ∀ n, w .short (.b (s.owner x.1) x.1 x.2 n) = if n = ι then 1 else 0)
    (pick' : ∀ n, w .short (.b (s'.owner x.1) x.1 x.2 n) = if n = ι' then 1 else 0) :
    fetchReply A w (sameMasks t) s one x h - fetchReply A w (sameMasks t) s' one x h =
      s.shifts ⟨w, 0⟩ x.1 h ι - s'.shifts ⟨w, 0⟩ x.1 h ι' := by
  simp only [fetchReply_eq, sameMasks, same, Seen.inner, pick, pick', ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hι, hι',
    if_true]
  ring
end ExactSeeds.Joined.Witness
