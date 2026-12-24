import Refine.Flat203.Proof.Model.Climb
import Refine.Flat203.Proof.Three
import Aggregate.Flat3.Proof.Frame
import Aggregate.Flat3.Proof.Front
import Aggregate.Half.Proof.Bounds
/-! # The length of an accepted proof -/
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat
open Aggregate.Iop.Inner.Open (Level)
open Aggregate.Iop.WordReading (Step)
open Aggregate.Flat (Digested Pub)

/-- The code's bound on the words of the boundaries, for elements of d words and digests of hw words. joined more
variables enter at the first boundary. -/
def boundaryWords (d hw : ℕ) : ℕ → List Level → (size rate queries width : ℕ) → ℕ
  | _, [], size, rate, queries, width => 1 + queries * width + hw * mostSiblings (size + rate) queries + d * 2 ^ size
  | joined, v :: vs, size, rate, queries, width => 1 + queries * width + hw * mostSiblings (size + rate) queries + (hw + d) +
      boundaryWords d hw 0 vs (size + joined - v.fold) v.rate v.queries (d * 2 ^ v.fold)
/-- The code's bound on the words of a proof, for a table of this layout with aligning rounds before its slices. -/
def mostWords (y : Sys) (l : Layout) (aligning : ℕ) : ℕ := (14 * 2 ^ y.r + 2 ^ 13) +
  (4 * (64 + 2 * (aligning + l.rows + l.columns)) +
    boundaryWords 4 6 0 y.levels l.rows y.rate y.queries (l.blocks * 2 ^ (l.slotBits - l.rowSlotBits)))

/-! ## The words that a check takes -/

/-- The words of all messages, the nonce words, and the most words that the trees from o on take. -/
def messageWords : List Step → ℕ
  | [] => 0
  | .msg d :: ss => d.w + messageWords ss
  | .draw _ :: ss => messageWords ss
@[inherit_doc messageWords]
def nonceWords (gs : List ℕ) : ℕ := (gs.map (min · 1)).sum
@[inherit_doc messageWords]
def treeWords (hw : ℕ) (p : Plan) (o : ℕ) : ℕ :=
  ∑ i ∈ Ico o p.trees, (p.queries i * p.width i + hw * mostSiblings (p.depth i) (p.queries i))
theorem nonceWords_append (a b : List ℕ) : nonceWords (a ++ b) = nonceWords a + nonceWords b := by simp [nonceWords]
theorem nonceWords_zero (n : ℕ) : nonceWords (List.replicate n 0) = 0 := by simp [nonceWords]
theorem nonceWords_cons (a : ℕ) (l : List ℕ) : nonceWords (a :: l) = min a 1 + nonceWords l := rfl
theorem treeWords_end (hw : ℕ) (p : Plan) : treeWords hw p p.trees = 0 := by simp [treeWords]

section
variable [F : Frame] (g : Cell Srt → Val) {A B C : Type}
/-- The step takes at most n words of the proof. -/
def Takes (a : Act A) (n : ℕ) : Prop := ∀ t x t', on g a t = some (x, t') → t.rest.length ≤ t'.rest.length + n
variable {g}
theorem Takes.mono {a : Act A} {m n : ℕ} (h : Takes g a m) (e : m ≤ n) : Takes g a n :=
  fun t x t' o => (h t x t' o).trans (by omega)
theorem Takes.bind {a : Act A} {k : A → Act B} {m n : ℕ} (h : Takes g a m) (hk : ∀ x, Takes g (k x) n) :
    Takes g (a >>= k) (m + n) := fun t y t'' o => by
  rw [on_bind] at o
  obtain ⟨x, e, o⟩ := Option.bind_eq_some_iff.1 o
  have := h t x.1 x.2 e
  have := hk _ _ _ _ o
  omega
theorem Takes.pure (x : A) : Takes g (pure x) 0 := fun _ _ _ o => by cases o; exact le_rfl
theorem Takes.refuse (n : ℕ) : Takes g (refuse : Act A) n := fun _ _ _ o => nomatch o
theorem Takes.absorb (w : List Word) : Takes g (Aggregate.Flat3.absorb w) 0 := fun _ _ _ o => by cases o; exact le_rfl
theorem Takes.hint (n : ℕ) : Takes g (Aggregate.Flat3.hint n) n := fun t x t' o => by
  change (if n ≤ t.rest.length then _ else _) = _ at o
  split at o
  · cases o; simp only [List.length_drop]; omega
  · cases o
theorem Takes.recv (n : ℕ) : Takes g (recv n) n :=
  (Takes.hint n).bind fun w => (Takes.absorb w).bind fun _ => .pure w
theorem Takes.draws (b : ℕ) (d : Decode C) : Takes g (draws b d) (min b 1) :=
  (Takes.recv _).bind (n := 0) fun _ t x t' o => by
    change ev g (dite _ _ _) = _ at o
    split at o
    · cases o; exact le_rfl
    · cases o
theorem takes_opened {tree : Compile.Tree} {depth width : ℕ} {xs : List ℕ} {root : Dig} (hx : ∀ x ∈ xs, x < 2 ^ depth) :
    Takes g ((xs.mapM fun x => Aggregate.Flat3.hint width >>= fun w => pure (x, w)) >>= fun rows =>
      climb tree depth rows root >>= fun _ => pure rows) (xs.length * width + siblings depth xs * F.hw) := fun t x t' o => by
  have h := climbs g tree depth width xs root ⟨t.link, 0, t.rest⟩ t hx ⟨rfl, rfl⟩
  rw [o] at h
  obtain ⟨_, s, _, e, -, -, h, -⟩ := h
  rw [opened_apply] at e
  split at e
  · cases e
    rw [← h.2]
    simp only [List.length_drop]
    omega
  · cases e

/-- A run in parts takes at most the words of its messages, nonces and trees. -/
theorem takes_on {p : Plan} (hp : ∀ i < p.trees, 2 * p.queries i ≤ 2 ^ p.depth i) {next : A → (ℕ → Dig) → Act B}
    {k : A → Iop F.Row C} {n : ℕ}
    (hk : ∀ a roots r c o, p.Keeps (k a) r c o → c ≤ p.trees → Takes g (next a roots) (n + treeWords F.hw p o)) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {roots : ℕ → Dig} {r c o : ℕ}, p.Keeps (andThen q k) r c o →
      c ≤ p.trees → Takes g (playOn p next q ss gs roots) (messageWords ss + nonceWords gs + (n + treeWords F.hw p o))
  | .done none, _, _, _, _, _, _, _, _ => by rw [playOn]; exact .refuse _
  | .done (some a), _, _, _, _, _, _, hK, hc => by rw [playOn]; exact (hk a _ _ _ _ hK hc).mono (Nat.le_add_left _ _)
  | .send M k, ss, gs, _, _, _, _, hK, hc => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [playOn.eq_def]; exact .refuse _
    · rw [playOn]
      split
      · exact ((Takes.recv _).bind fun _ => takes_on hp hk (hK _) hc).mono (by rw [messageWords]; omega)
      · exact .refuse _
    · rw [playOn.eq_def]; exact .refuse _
  | .commit i M k, ss, gs, _, _, _, _, hK, hc => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [playOn.eq_def]; exact .refuse _
    · rw [playOn]
      split
      · exact ((Takes.recv _).bind fun _ => takes_on hp hk (hK.2.2.2 _) (hK.1 ▸ hK.2.1)).mono (by rw [messageWords]; omega)
      · exact .refuse _
    · rw [playOn.eq_def]; exact .refuse _
  | .chal C μ k, ss, gs, _, _, _, _, hK, hc => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [playOn.eq_def]; exact .refuse _
    · rw [playOn.eq_def]; exact .refuse _
    · rcases gs with _ | ⟨b, gs⟩
      · rw [playOn.eq_def]; exact .refuse _
      · rw [playOn]
        split
        · exact ((Takes.draws b d).bind fun _ => takes_on hp hk (hK _) hc).mono
            (by rw [messageWords, nonceWords_cons]; omega)
        · exact .refuse _
  | .read i m xs k, ss, gs, roots, _, c, _, ⟨e, k1, k2, k3, hK⟩, hc => by
    subst e
    have hx : ∀ x ∈ (univ.image xs).sort (· ≤ ·), x < 2 ^ p.depth i := fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 ((mem_sort _).1 hx)
      exact k3 j
    have hl : ((univ.image xs).sort (· ≤ ·)).length ≤ p.queries i := by
      rw [length_sort]
      exact (card_image_le.trans (by simp)).trans k2
    have hs := siblings_le (sortedLT_sort _).pairwise hx hl (hp i (by omega))
    intro t x t' o
    have e : ∀ (a : Act (List (ℕ × List Word))) (c : List (ℕ × List Word) → Act Unit) (k : List (ℕ × List Word) → Act B),
        on g (a >>= fun r => c r >>= fun _ => k r) t = on g ((a >>= fun r => c r >>= fun _ => pure r) >>= k) t := fun a c k => by
      simp only [on_bind, Option.bind_assoc, on_pure, Option.bind_some]
    rw [on_read, e] at o
    refine (((takes_opened hx).bind fun _ => takes_on hp hk (hK _) hc).mono ?_) t x t' o
    have := Nat.mul_le_mul_right (p.width i) hl
    have := Nat.mul_le_mul_right F.hw hs
    rw [treeWords, treeWords, sum_eq_sum_Ico_succ_bot (show i < p.trees by omega), Nat.mul_comm F.hw]
    omega
theorem takes_play {p : Plan} (hp : ∀ i < p.trees, 2 * p.queries i ≤ 2 ^ p.depth i) {q : Iop F.Row A} {ss gs roots r c o}
    (hK : p.Keeps q r c o) (hc : c ≤ p.trees) :
    Takes g (play p q ss gs roots) (messageWords ss + nonceWords gs + treeWords F.hw p o) := by
  have := takes_on (g := g) hp (n := 0) (k := fun a => .done (some a)) (next := fun a _ => pure a) (ss := ss) (gs := gs)
    (roots := roots) (fun _ _ _ _ _ _ _ => (Takes.pure _).mono (Nat.zero_le _)) (by rwa [andThen_done]) hc
  rwa [Nat.zero_add] at this
variable (g) in
/-- The step passes only on a proof of at most n words. -/
def Bounded (a : Act A) (n : ℕ) : Prop := ∀ t, (on g a t).isSome → t.rest.length ≤ n
theorem bounded_end : Bounded g (fun t => need (t.rest = []) t : Act Unit) 0 := fun t h => by
  change (on g (need (t.rest = [])) t).isSome at h
  rw [on_need] at h
  split at h
  · simp_all
  · cases h
theorem Takes.bounded {a : Act A} {k : A → Act B} {m n : ℕ} (h : Takes g a m) (hk : ∀ x, Bounded g (k x) n) :
    Bounded g (a >>= k) (m + n) := fun t o => by
  rw [on_bind] at o
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 o
  obtain ⟨x, e, o⟩ := Option.bind_eq_some_iff.1 e
  have := h t x.1 x.2 e
  have := hk x.1 x.2 (by rw [o]; rfl)
  omega
end

/-! ## The systems -/

theorem treeWords_mono {hw : ℕ} {p p' : Plan} (h1 : p.trees = p'.trees) (h2 : p.depth = p'.depth) (h3 : p.queries = p'.queries)
    (h4 : ∀ i, p.width i ≤ p'.width i) (o : ℕ) : treeWords hw p o ≤ treeWords hw p' o := by
  rw [treeWords, treeWords, h1, h2, h3]
  exact sum_le_sum fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ (h4 i)) _
theorem nonces_first (S : Digested) : nonceWords (firstGrinds nine five S) = 2 := by
  simp only [firstGrinds, nonceWords_append, nonceWords_cons, nonceWords_zero]; rfl
theorem cols_mono (y : Sys) {s : ℕ} (h : s + y.spare ≤ 2 ^ y.n) : y.cols s ≤ y.cols (2 ^ y.n - y.spare) :=
  Nat.div_le_div_right (by omega)
theorem whole_numbers : ∀ x ∈ systems, let y := x.2; let p := y.trees (2 ^ y.n - y.spare)
    (∀ i < p.trees, 2 * p.queries i ≤ 2 ^ p.depth i) ∧ 1 ≤ p.trees ∧
      10 + (messageWords y.before + 2 + (messageWords y.after + nonceWords (openGrinds y) + treeWords 6 p 0)) ≤
        mostWords y ⟨y.n, 13, y.lo, 0, 1⟩ 0 := by
  decide +kernel
theorem half_numbers : ∀ x ∈ Aggregate.Half.systems, let y := x.2; let p := Aggregate.Half.trees y (2 ^ y.n - y.spare)
    (∀ i < p.trees, 2 * p.queries i ≤ 2 ^ p.depth i) ∧ 1 ≤ p.trees ∧
      10 + (messageWords (Aggregate.Half.before y ++ Aggregate.Half.openSteps y) +
        (2 + nonceWords (Aggregate.Half.openGrinds y)) + treeWords 6 p 0) ≤ mostWords y ⟨y.n, 10, y.lo, 3, 7⟩ (y.n + 16) := by
  decide +kernel
theorem secondSteps_congr {P P' : Pub} (h : P.n = P'.n) : secondSteps P = secondSteps P' := by
  unfold secondSteps; rw [h]

variable (g : Cell Srt → Val) {b : ℕ} {y : Sys} {t : Tx}
theorem run_length (hm : (b, y) ∈ systems) {S : Digested} (h : Fits S y)
    (ha : (on g (run y S) t).isSome) : t.rest.length ≤ mostWords y ⟨y.n, 13, y.lo, 0, 1⟩ 0 := by
  obtain ⟨h1, h2, h3⟩ := whole_numbers _ hm
  have hs : S.s + y.spare ≤ 2 ^ y.n := h.2.2.2 ▸ h.2.1 ▸ h.1.2.2
  have k2 : ∀ c, (y.trees S.s).Keeps (rest y S c) (WordReading.rounds y.before) 1 0 := fun c =>
    keeps_then ((Proof.frontShaped S y.lo h.1).2 c) fun c => by
      rw [secondSteps_congr (P' := Aggregate.Flat.pub (y.n, y.r, []) 0 (fun _ => []) 0) h.2.1]
      exact keeps_opening y S.s _ c
  have a := fun roots => takes_play (g := g) (p := y.trees S.s) h1 (ss := y.before) (gs := firstGrinds nine five S)
    (roots := roots) (keeps_first Proof.frontShaped h.1 _ 0 _ (y.trees S.s).trees) le_rfl
  have c := fun c roots => takes_play (g := g) (p := y.trees S.s) h1 (ss := y.after)
    (gs := secondGrinds S.toPub ++ openGrinds y) (roots := roots) (k2 c) h2
  rw [treeWords_end, nonces_first] at a
  rw [nonceWords_append, secondGrinds, nonceWords_zero, Nat.zero_add] at c
  have w := treeWords_mono (hw := 6) (p := y.trees S.s) (p' := y.trees (2 ^ y.n - y.spare)) rfl rfl rfl (fun i => by
    show ite _ _ _ ≤ ite _ _ _
    split; exacts [cols_mono y hs, le_rfl]) 0
  have all : Bounded g (run y S) _ := (Takes.recv (g := g) 10).bounded fun w => (a fun _ j => w.getD (4 + j) 0).bounded fun x =>
    (Takes.absorb (absorbed S.n x)).bounded fun _ => (c x fun _ j => w.getD (4 + j) 0).bounded fun _ => bounded_end
  refine (all t ha).trans (le_trans ?_ h3)
  show _ + (_ + _ + 0 + (0 + (_ + _ + treeWords 6 _ _ + 0))) ≤ _
  simp only at w ⊢
  omega
theorem halfSteps_congr {H H' : Aggregate.Half.Data} (hn : H.n = H'.n) (hr : H.r = H'.r) :
    H.steps nine five = H'.steps nine five := by
  unfold Aggregate.Half.Data.steps Digested.roundSteps linkSteps Pub.wide Pub.high
  rw [hn, hr]
theorem half_length (hm : (b, y) ∈ Aggregate.Half.systems) {H : Aggregate.Half.Data} (h : Fits H.toDigested y)
    (hr : H.r = y.r) (ha : (on g (Aggregate.Half.run y H) t).isSome) :
    t.rest.length ≤ mostWords y ⟨y.n, 10, y.lo, 3, 7⟩ (y.n + 16) := by
  obtain ⟨h1, h2, h3⟩ := half_numbers _ hm
  have hs : H.s + y.spare ≤ 2 ^ y.n := h.2.2.2 ▸ h.2.1 ▸ h.1.2.2
  have e : H.steps nine five = Aggregate.Half.before y := halfSteps_congr h.2.1 hr
  have k : (Aggregate.Half.trees y H.s).Keeps (Aggregate.Half.whole y H) 0 1 0 :=
    keeps_then (Aggregate.Half.follows_front nine five h.1 y) fun c => by
      rw [Nat.zero_add, e]
      exact Aggregate.Half.keeps_opening y H.s _ c
  have a := fun roots => takes_play (g := g) (p := Aggregate.Half.trees y H.s) h1
    (ss := Aggregate.Half.before y ++ Aggregate.Half.openSteps y) (gs := H.grinds nine five ++ Aggregate.Half.openGrinds y)
    (roots := roots) k h2
  rw [nonceWords_append, Aggregate.Half.Data.grinds, nonces_first] at a
  have w := treeWords_mono (hw := 6) (p := Aggregate.Half.trees y H.s) (p' := Aggregate.Half.trees y (2 ^ y.n - y.spare))
    rfl rfl rfl (fun i => by
      show ite _ _ _ ≤ ite _ _ _
      split; exacts [Nat.mul_le_mul_left _ (cols_mono y hs), le_rfl]) 0
  have all : Bounded g (Aggregate.Half.run y H) _ := (Takes.recv (g := g) 10).bounded fun w =>
    (a fun _ j => w.getD (4 + j) 0).bounded fun _ => bounded_end
  refine (all t ha).trans (le_trans ?_ h3)
  show _ + (_ + _ + treeWords 6 _ _ + 0) ≤ _
  simp only at w ⊢
  omega

end Refine.Flat203
