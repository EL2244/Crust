import ExactSeeds.Joined.Proof.WholeSingleReads
import ExactSeeds.Joined.Witness.ControlsLabels
import Common.Tools.StatDistBind
/-! # Control: labels hold the name of their key

All keys read streams under one set of seeds. A label holds the name of its key, so two attempts under two keys get masks from two
labels, also if their batches have one name and they have one index. If both keys read one table, these masks would cancel. This
case needs two batches with one name, which fresh salts prevent but for a clash of digests. So in `proofs/yedoma.md` the name of a batch does
this work, and no need for the key in labels is shown. The statements are on masks of runs at one place. Pads, MACs,
blinds and the labels of batches are covered by `kid_apart` alone, and no variant is played. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open Shares.Engine (Seen)
open scoped BigOperators ENNReal

/-- One entry of a uniform table may be drawn again. -/
theorem mean_again {L : Type} {Y : L → Type} [Fintype ((l : L) → Y l)] [Nonempty ((l : L) → Y l)] (l : L) [Fintype (Y l)]
    [Nonempty (Y l)] (φ : ((l : L) → Y l) → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) φ = mean (unif ((l : L) → Y l)) fun g => mean (unif (Y l)) fun a => φ (update g l a) := by
  let e : ((l : L) → Y l) × Y l ≃ ((l : L) → Y l) × Y l :=
    ⟨fun p => (update p.1 l p.2, p.1 l), fun p => (update p.1 l p.2, p.1 l), fun p => by simp, fun p => by simp⟩
  have := mean_unif_equiv e fun p => φ p.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
/-- Two entries of a uniform table are uniform and independent. -/
theorem mean_two {L : Type} {Y : L → Type} [Fintype ((l : L) → Y l)] [Nonempty ((l : L) → Y l)] {l l' : L} (ne : l ≠ l')
    [Fintype (Y l)] [Nonempty (Y l)] [Fintype (Y l')] [Nonempty (Y l')] (φ : Y l → Y l' → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) (fun g => φ (g l) (g l')) = mean (unif (Y l)) fun a => mean (unif (Y l')) (φ a) := by
  rw [mean_again l]
  simp only [update_self, update_of_ne ne.symm]
  rw [mean_comm]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_again l']
  simp only [update_self, mean_const]

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring)
/-- The label of the stored key under which a party reads `l` for the signing key `kid`. -/
def labelOf (kid : S.Kid) (l : Label kid) : Y.keying.Label := .inr (Y.name kid l, ⟨kid, l⟩)
/-- The streams of runs under the signing key `kid`, from the streams `g` of all labels. -/
def runStreams (g : Y.keying.Streams) (kid : S.Kid) : G.Streams := Use.table fun u => Y.read₂ u (g (labelOf Y kid (.inr u)))

/-- **Labels under two keys differ,** and differ from those of key generation. The read of a party names this label. -/
theorem kid_apart {P : SeedEngine.Setup.Setting} (W : P.Wiring) {kid kid' : S.Kid} (ne : kid ≠ kid') (l : Label kid) (l' : Label kid') :
    labelOf Y kid l ≠ labelOf Y kid' l' ∧ (∀ u, labelOf Y kid l ≠ .inl u) ∧ ∀ j, ∃ a x f, labelOf Y kid l = .inr (a, x) ∧
      streamed Y W kid j l = .ask (.inr (.stream j a x)) f :=
  ⟨fun e => ne (congrArg (fun y : S.E.KeyName × Y.keying.Other => y.2.1) (Sum.inr.inj e)), fun _ => Sum.inr_ne_inl,
    fun _ => ⟨_, _, _, rfl, rfl⟩⟩

theorem reply_plus (C : Finset G.H) (A : Mat) (w : G.Wires) (t known : G.Streams) (s : G.Seen) (one x h) :
    fetchReply A w (t.mix C known) s one x h = (s.inner ⟨w, 0⟩ x h -
      ∑ U ∈ univ.erase G.plus, known.mask s.tag U (.plain .short (.fetch x h))) - t.mask s.tag G.plus (.plain .short (.fetch x h)) := by
  rw [fetchReply_eq, ← sum_erase_add _ _ (mem_univ G.plus), sub_sub]
  refine congrArg (_ - ·) (congrArg₂ _ (sum_congr rfl fun U hU => ?_) ?_)
  · simp only [Engine.Streams.mix, if_neg (ne_of_mem_erase hU)]
  · simp only [Engine.Streams.mix, if_true]
theorem mean_masked (c : Fp) (x : Shares.Seat Γ.σ) (h : Fin x.1.height) (φ : Fp → ℝ≥0∞) :
    mean (unif (G.One × (Fin 3 → G.H → G.Blinds))) (fun v => φ (c - v.1 (.plain .short (.fetch x h)))) = mean (unif Fp) φ := by
  rw [← mean_map (f := fun v : G.One × (Fin 3 → G.H → G.Blinds) => (c - v.1 (.plain .short (.fetch x h)) : Fp))]
  refine congrArg (mean · φ) (unif_of_shifts _ fun d => ⟨Equiv.addRight (update 0 (.plain .short (.fetch x h)) (-d : Fp), 0), fun v => ?_⟩)
  simp only [Equiv.coe_addRight, Prod.fst_add, Pi.add_apply, update_self]
  ring

/-- **What a party reads.** If each read under `kid` gets the value of its label in `g`, then at the attempts of its view a party has the masks
of `runStreams`, under the names of their batches, for each seed that it holds. The claim assumes the label, so it does not test
the rule, and the reads of the whole game, which are calls, do not meet its premise. -/
theorem reads_labelled (g : Y.keying.Streams) (kid : S.Kid) {Q : Type} {R : Q → Type} {ans : (c : Needs kid) → Prog Q R c.Ans}
    (e : ∀ i l, ans (.inr (i, l)) = pure (Y.read₂ l (g (labelOf Y kid (.inr l))))) (st : kid.J.State) (i : G.H) (u : G.Sight) :
    ∃ t, (gathers kid st i u).via ans = pure t ∧ ∀ a < u.req.attempts.length, ∀ U, i ∉ U.1 →
      t.mask (u.seen a).tag U = (Setup.labelled (st.party i).books (runStreams Y g kid)).mask (u.seen a).tag U :=
  ⟨_, Proof.Whole.Single.gathers_via e st i u, (Proof.Whole.Single.close_got fun l _ => by cases l <;> rfl).mask⟩

/-- **Two keys, two masks.** Let values be read within `δ` of uniform. Over uniform streams under the seed of `C⁺`, the true replies to Fetch
on two attempts under two keys lie within `2δ` of a uniform pair, for all books, tags, wires and other streams. -/
theorem kid_hides {δ : ℝ} (near : ∀ u, statDist ((unif (Y.Raw₂ u)).map (Y.read₂ u)) (unif u.Ans) ≤ δ) (C : Finset G.H)
    {kid kid' : S.Kid} (ne : kid ≠ kid') (books : List kid.J.Book) (books' : List kid'.J.Book) (w w' : G.Wires)
    (known known' : G.Streams) (s s' : G.Seen) (one : Bool) (x x' : Shares.Seat Γ.σ) (h : Fin x.1.height) (h' : Fin x'.1.height) :
    statDist ((unif Y.keying.Streams).map fun g =>
      (fetchReply kid.pk.1.2 w (Setup.labelled books ((runStreams Y g kid).mix C known)) s one x h,
        fetchReply kid'.pk.1.2 w' (Setup.labelled books' ((runStreams Y g kid').mix C known')) s' one x' h')) (unif (Fp × Fp)) ≤ 2 * δ := by
  have form {J : Setup Γ G} (books : List J.Book) (known : G.Streams) (s : G.Seen) (A w x h) : ∃ (y : G.Tag) (c : Fp), ∀ t : G.Streams,
      fetchReply A w (Setup.labelled books (t.mix C known)) s one x h = c - t.mask y G.plus (.plain .short (.fetch x h)) :=
    ⟨_, _, fun t => reply_plus C A w (Setup.labelled books t) (Setup.labelled books known) s one x h⟩
  obtain ⟨y, c, e⟩ := form books known s kid.pk.1.2 w x h
  obtain ⟨y', c', e'⟩ := form books' known' s' kid'.pk.1.2 w' x' h'
  have one' (y : G.Tag) (c : Fp) (x : Shares.Seat Γ.σ) (h : Fin x.1.height) : statDist ((unif (Y.Raw₂ (.seed y G.plus))).map
      fun a => (c - (Y.read₂ (.seed y G.plus) a).1 (.plain .short (.fetch x h)) : Fp)) (unif Fp) ≤ δ := by
    have u : (unif (G.One × (Fin 3 → G.H → G.Blinds))).map (fun v => (c - v.1 (.plain .short (.fetch x h)) : Fp)) = unif Fp :=
      ext_mean fun φ => by rw [mean_map, mean_masked]
    have := (statDist_map _ _ fun v : G.One × (Fin 3 → G.H → G.Blinds) => (c - v.1 (.plain .short (.fetch x h)) : Fp)).trans
      (near (.seed y G.plus))
    rwa [u, PMF.map_comp] at this
  have ne' : labelOf Y kid (.inr (.seed y G.plus)) ≠ labelOf Y kid' (.inr (.seed y' G.plus)) :=
    fun e => ne (congrArg (fun y : S.E.KeyName × Y.keying.Other => y.2.1) (Sum.inr.inj e))
  have pair : unif (Fp × Fp) = (unif Fp).bind fun a => (unif Fp).map (a, ·) := ext_mean fun φ => by
    simp only [mean_unif_prod, mean_bind, mean_map]
  rw [pair, two_mul]
  refine le_of_eq_of_le (congrArg (statDist · _) (ext_mean fun φ => ?_))
    ((statDist_bind_le_add _ _ fun a _ => (statDist_map _ _ (a, ·)).trans (one' y' c' x' h')).trans (add_le_add (one' y c x h) le_rfl))
  simp only [mean_map, mean_bind, e, e']
  exact @mean_two _ Y.keying.Ans _ _ _ _ ne' (Y.raw₂ (.seed y G.plus)) (Y.some₂ _) (Y.raw₂ (.seed y' G.plus)) (Y.some₂ _)
    fun a a' => φ (c - (Y.read₂ (.seed y G.plus) a).1 (.plain .short (.fetch x h)),
      c' - (Y.read₂ (.seed y' G.plus) a').1 (.plain .short (.fetch x' h')))

/-- **One table and one name, no mask.** Let two attempts with one index lie in batches with one name, and let both read one table `t`. Their
last digests may differ. Where the wires `b` of the slot pick one column each, the masks cancel in the difference of the true replies to
Fetch. The columns are secret, so no entry of a key is shown to leak. -/
theorem one_name_shows {J J' : Setup Γ G} (books : List J.Book) (books' : List J'.Book) (t : G.Streams) (A A' : Mat) (w w' : G.Wires)
    {s s' : G.Seen} {b b' : ℕ} {B : J.Book} {B' : J'.Book} (e : Setup.byDigest books s.tag.1 = some b)
    (e' : Setup.byDigest books' s'.tag.1 = some b') (hB : books[b]? = some B) (hB' : books'[b']? = some B')
    (name : J.digest B.rid = J'.digest B'.rid) (index : s.tag.2 = s'.tag.2)
    (one : Bool) (x : Shares.Seat Γ.σ) (h : Fin x.1.height) {ι ι' : ℕ} (hι : ι < x.1.width)
    (hι' : ι' < x.1.width) (pick : ∀ n, w .short (.b (s.owner x.1) x.1 x.2 n) = if n = ι then 1 else 0)
    (pick' : ∀ n, w' .short (.b (s'.owner x.1) x.1 x.2 n) = if n = ι' then 1 else 0) :
    fetchReply A w (Setup.labelled books t) s one x h - fetchReply A' w' (Setup.labelled books' t) s' one x h =
      s.shifts ⟨w, 0⟩ x.1 h ι - s'.shifts ⟨w', 0⟩ x.1 h ι' := by
  simp only [fetchReply_eq, Setup.labelled, e, e', hB, hB', Option.bind_some, Option.elim_some, name, index, Seen.inner, pick, pick',
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hι, hι', if_true]
  ring
end ExactSeeds.Joined.Witness
