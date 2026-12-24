import MoulinHelped.Adaptive.Proof.MorePairBase
import MoulinHelped.Adaptive.Proof.MoreLane
import MoulinHelped.Adaptive.Proof.MoreOld
/-! # The sum at which the right side closes a round -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More.Pair
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem zero_at (fit : G.Fit) (bears : G.Bears D) (ok : C.t.Ok) (hi : i ∈ D) (hm : i ∈ C.t.signers) : zeroOn D C.t.committee i = 0 :=
  @Z_corrupt (Bad.of D) G (fit.ok bears) _ i (mem_inter.2 ⟨ok.1 (@Task.keepers_old (Bad.of D) G _ _ hm), by rwa [corrupt_of]⟩)
theorem roster_get (ro : Roster w) (hC : C ∈ crowds w) : (crowds w)[C.no]? = some C := by
  obtain ⟨no, e⟩ := List.getElem?_of_mem hC
  rw [(ro.one no C e).1]; exact e
theorem find_crowd (ro : Roster w) (hC : C ∈ crowds w) (under : C.Under d) : (crowds w).find? (·.Under d) = some C := by
  rcases e : (crowds w).find? (·.Under d) with _ | C'
  · exact absurd (decide_eq_true under) (List.find?_eq_none.1 e C hC)
  · have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    rw [e, ro.apart C hC C' (List.mem_of_find?_eq_some e) d under this]
theorem get_of_prefix {α : Type} {m m' : List α} (h : m <+: m') {k : ℕ} {x : α} (e : m[k]? = some x) : m'[k]? = some x := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
/-- The moves that are still to come on the right side, seen from the round d. -/
theorem rest_hidden (fit : G.Fit) (bears : G.Bears (insert j P)) (ro : Roster z₁.w) (scope : Scope Sx Sp (insert j P) zf)
    (last : Lane g Sx Sp ω (insert j P) zf nf whof lf) (keeps : Keeps g Sx j z₁ n₁ who₁ l₁ zf nf whof lf) (hC : C ∈ crowds z₁.w) (r : Round C d)
    (shut : Shut P z₁ d) (hy : n₁.moved[C.no]? = some y) :
    Hidden (mat g C.t) (rank C d) (totals' nf C.no + owing g P zf nf lf C.no - y.total - gains g C d l₁ y.secret) := by
  have get := roster_get ro hC
  obtain ⟨-, -, -, ⟨I, hI, et⟩, -⟩ := ro.one _ C get
  obtain ⟨yf, hf, -, sec, hid⟩ := keeps.drift _ I hI y hy
  have hCf : C ∈ crowds zf.w := keeps.onward.crowds.subset hC
  have ch := chain_shut fit bears (subset_insert j P) last.neat scope
  have shut' := shut.on keeps.onward
  have off := ch.off d shut' C hCf r.under
  rw [← mat_after, ← et] at hid
  have e : gains g C d lf yf.secret = gains g C d l₁ y.secret := gains_congr r (keeps.base C hC) fun k hk => by
    have := (hid.nonce k).2.2 (by rw [if_neg (off k hk).1])
    rw [← sec, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have h₁ : Hidden (mat g C.t) (rank C d) (yf.total - y.total) := hid.mono fun k => by
    have := r.most
    unfold rank
    split_ifs with m
    · simp only [if_neg (off k m).1]; omega
    · exact Nat.zero_le _
  have h₂ := owed_hidden (g := g) (l := lf) (σ := yf.secret) last.neat.roster ch hCf shut' r.under
  have := h₁.add h₂
  rw [e] at this
  have hf' : nf.moved[C.no]? = some yf := hf
  simp only [totals', owing, get_of_prefix keeps.onward.crowds get, hf', Option.map_some, Option.bind_some, Option.getD_some]
  convert this using 1
  abel
theorem want_sum (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (h : Lane g Sx Sp ω (insert j P) z₁ n₁ who₁ l₁)
    (said : Said g (insert j P) z₁ n₁ l₁) (scope : Scope Sx Sp (insert j P) zf) (last : Lane g Sx Sp ω (insert j P) zf nf whof lf)
    (keeps : Keeps g Sx j z₁ n₁ who₁ l₁ zf nf whof lf) (hC : C ∈ crowds z₁.w) (r : Round C d) (shut : Shut P z₁ d) (hy : n₁.moved[C.no]? = some y)
    {dep : Party G → Vals} (pts : ∀ i ∈ C.t.signers \ P, z₁.s.sharesOf C.no i = s'.sharesOf C.no i +
      ((zeroOn P C.t.committee i - zeroOn (insert j P) C.t.committee i) • (totals' nf C.no + owing g P zf nf lf C.no - y.total) + Pi.single .pad (dep i)))
    (hb : bare l' = bare l₁) (mask : ∀ σ, n'.mask d σ (stepOf g C d) = n₁.mask d σ (stepOf g C d)) :
    ∑ i ∈ d.task.signers \ P, want g P j zf nf d i = whole g P s' n' l' C y d := by
  let _ : Bad := ⟨fun _ => False⟩
  have ro := h.neat.roster
  have task : d.task = C.t := r.under.t
  have ok := (ro.one _ C (roster_get ro hC)).2.1
  have hid := rest_hidden fit bears ro scope last keeps hC r shut hy
  have e : gains g C d l' y.secret = gains g C d l₁ y.secret := gains_congr r (fun k _ => by rw [base, base, hb]) fun _ _ => rfl
  have shutL : Shut (insert j P) z₁ d := ⟨shut.1, fun i hi => shut.2 i (sdiff_subset_sdiff subset_rfl (subset_insert _ _) hi)⟩
  have total := said.total C hC y hy d shutL r.under
  let T (i : Party G) := sumOf g C d (additiveShares C.t i (z₁.s.sharesOf C.no i + zeroOn (insert j P) C.t.committee i • gains g C d l₁ y.secret))
  have term (i) (hi : i ∈ C.t.signers \ P) :
      sumOf g C d (additiveShares C.t i (s'.sharesOf C.no i + zeroOn P C.t.committee i • gains g C d l₁ y.secret)) = T i := by
    have alg (p x v q : OutputShares) (a b : Twin) : p + ((a - b) • x + q) + b • v = p + a • v + (a - b) • (x - v) + q := by
      simp only [sub_smul, smul_sub]; abel
    simp only [T]
    rw [pts i hi, alg, sumOf_pad, (sum_blind r (hid.smul _) i _ n').1]
  simp only [whole, task, e, mask] at total ⊢
  rw [sum_congr rfl term]
  have other (i) (hi : i ∈ C.t.signers \ insert j P) : want g P j zf nf d i =
      n₁.sent d i + if j ∈ C.t.signers then padAmong (linkAt zf d) {i, j} i else 0 := by
    have ne : i ≠ j := fun q => (mem_sdiff.1 hi).2 (q ▸ mem_insert_self _ _)
    simp only [want, if_neg ne, task, keeps.sent d i (shutL.2 i (task ▸ hi))]
  by_cases hj : j ∈ C.t.signers
  · have split : C.t.signers \ P = insert j (C.t.signers \ insert j P) := by
      ext k
      simp only [mem_sdiff, mem_insert]
      constructor
      · tauto
      · rintro (rfl | h)
        exacts [⟨hj, out⟩, by tauto]
    have nj : j ∉ C.t.signers \ insert j P := by simp
    obtain ⟨C', hC', st⟩ := h.neat.marks j d (shut.2 j (task ▸ mem_sdiff.2 ⟨hj, out⟩))
    obtain rfl : C' = C := ro.apart C hC C' hC' d r.under (st.round h.neat hC').1.under
    obtain ⟨b, hb', e₁, e₂, sh, -⟩ := st
    have mine : want g P j zf nf d j = T j + padAmong (linkAt zf d) (insert j (C'.t.signers \ insert j P)) j := by
      simp only [want, if_true, find_crowd last.neat.roster (keeps.onward.crowds.subset hC) r.under, Option.elim, task, T,
        keeps.points _ ⟨b, hb', e₁, e₂, C', e₂ ▸ roster_get ro hC, sh.1⟩, zero_at fit bears ok (mem_insert_self _ _) hj, zero_smul, add_zero]
    rw [split, sum_insert nj, sum_insert nj, mine, sum_congr rfl other, sum_add_distrib, total]
    simp only [if_pos hj]
    have := pads_cancel (π := linkAt zf d) nj
    rw [add_assoc (T j), add_assoc (T j), add_right_inj, add_left_comm, this, add_zero]
  · have same : C.t.signers \ P = C.t.signers \ insert j P := by
      ext k
      simp only [mem_sdiff, mem_insert]
      exact ⟨fun h => ⟨h.1, fun q => q.elim (fun q => hj (q ▸ h.1)) h.2⟩, by tauto⟩
    rw [same, sum_congr rfl other]
    simp only [if_neg hj, add_zero]
    exact total
end MoulinHelped.Adaptive.More.Pair
