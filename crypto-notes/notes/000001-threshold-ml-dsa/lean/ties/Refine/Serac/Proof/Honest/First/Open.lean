import Refine.Serac.Proof.Honest.First.Deposits
/-! # The sums of deposits, and the reply to Open -/
noncomputable section
namespace Refine.Serac.Proof.Honest.One
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.Serac.Terms.Proof (tab tab_self tab_congr zeros_eq shift_eq shift_tab range_get zip_range rep rep_run)
open Refine.NunatakCores (Pads Ident deg slotE)
open Refine.NunatakCores.Proof.Honest (cancel sum_listed mem_listed mapM_map sum_upTo sign_K fold_residues many_len)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.Serac.Terms.Proof (neg_K)

variable {g : key.Group} {S : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {h : ℕ → Holding} {v : Values}
theorem helper_mem {p j} (hj : j ∈ helpers p S) (hp : Row p) : j ∈ members (everyone p) := by
  have := hp.sizes
  have := List.mem_range.1 (List.mem_filter.1 hj).1
  simp only [members, everyone, Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega
theorem signer_mem {p} (hp : Row p) (hS : Chosen p S) : members S ⊆ members (everyone p) := fun j hj => by
  have := hp.sizes
  have := hS.lt hj
  simp only [members, everyone, Finset.mem_filter, Finset.mem_range, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega
theorem all_fit (t : Team g S sh layer) (hh : Helped g S sh layer) : ∀ j ∈ members (everyone g.profile), FitShare (sh j) := fun j hj => by
  by_cases e : S.testBit j
  · exact (t.own j (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, e⟩)).2.2
  · refine (hh j (List.mem_filter.2 ⟨List.mem_range.2 (below (Nat.sub_lt (Nat.two_pow_pos _) one_pos) hj), by simpa using e⟩)).2.2.1

section
variable (g S layer) (n : ℕ × ℕ) (pool : Bytes) (y : Lot)
/-- The hands of signer l. -/
def handsP (l i : ℕ) : Six := ((helpers g.profile S).map fun j => (hand (sealedKid g) n (layer l)[j]! pool y j l).p[i]!).sum
def handsK (l i : ℕ) : K := ((helpers g.profile S).map fun j => (hand (sealedKid g) n (layer l)[j]! pool y j l).k[i]!).sum
/-- The weights over all holders, modulo P and in E. -/
def allP (j : ℕ) : Six := inSix (weight pointP 0 (everyone g.profile) j)
def allK (j : ℕ) : K := weight (pointE (deg g.profile.cores)) 0 (everyone g.profile) j
end

theorem list_swap {M : Type} [AddCommMonoid M] (H : List ℕ) (a : ℕ → M) (b : ℕ → ℕ → M) :
    (H.map fun j => a j + ((listed S).map (b j)).sum).sum = (H.map a).sum + ((listed S).map fun l => (H.map (b · l)).sum).sum := by
  induction H with
  | nil => simp
  | cons j H ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]; abel
theorem given_sum (hh : Helped g S sh layer) (n pool y) (x : ℕ → Both) (i : ℕ) :
    ((helpers g.profile S).map fun j => givenP n (sh j) (layer j) S pool y (x j) i).sum =
      ((helpers g.profile S).map fun j => (x j).p[i]! * allP g j).sum + ((listed S).map fun l => handsP g S layer n pool y l i).sum ∧
    ((helpers g.profile S).map fun j => givenK n (sh j) (layer j) S pool y (x j) i).sum =
      ((helpers g.profile S).map fun j => (x j).k[i]! * allK g j).sum + ((listed S).map fun l => handsK g S layer n pool y l i).sum := by
  constructor
  · unfold handsP
    rw [← list_swap (S := S) _ _ fun j l => (hand (sealedKid g) n (layer l)[j]! pool y j l).p[i]!]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    obtain ⟨a, b, -, c⟩ := hh j hj
    rw [givenP, weights, a, b, List.map_congr_left fun l hl => by rw [c l (mem_listed.1 hl)]]
    rfl
  · unfold handsK
    rw [← list_swap (S := S) _ _ fun j l => (hand (sealedKid g) n (layer l)[j]! pool y j l).k[i]!]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    obtain ⟨a, b, -, c⟩ := hh j hj
    rw [givenK, weights, a, b, List.map_congr_left fun l hl => by rw [c l (mem_listed.1 hl)]]
    rfl
theorem hands_at (t : Team g S sh layer) {l} (hl : l ∈ members S) {pool y x} (e : hands (sh l) (layer l) S pool y = some x) :
    x = tab (y.sizes (T g.profile)) (handsP g S layer (y.sizes (T g.profile)) pool y l) (handsK g S layer (y.sizes (T g.profile)) pool y l) := by
  have := hands_tab e
  rw [t.group hl, t.me hl] at this
  exact this

/-- What the coordinator holds for a lot: the weighted products of the helpers and the hands of all signers. -/
def Summed (g : key.Group) (S : ℕ) (layer : ℕ → List Bytes) (pool : Bytes) (y : Lot) (x : ℕ → Both) (X : Both) : Prop :=
  let n := y.sizes (T g.profile)
  X = tab n (fun i => ((helpers g.profile S).map fun j => (x j).p[i]! * allP g j).sum + ((listed S).map fun l => handsP g S layer n pool y l i).sum)
    fun i => ((helpers g.profile S).map fun j => (x j).k[i]! * allK g j).sum + ((listed S).map fun l => handsK g S layer n pool y l i).sum

theorem slot_zero (t : Team g S sh layer) (k : g.profile.kind = .First) (hs : Shared g S sh h v (everyone g.profile)) : v.slot = 0 := by
  have s := t.row.sizes
  obtain ⟨j, hj⟩ : (members (everyone g.profile)).Nonempty := Finset.card_pos.1 (by rw [card_all t.row]; omega)
  obtain ⟨-, -, a, -, b⟩ := hs.kit j hj
  have := a.slot
  rw [(t.row.first k).2.2.1] at this
  omega

theorem opens (t : Team g S sh layer) (hh : Helped g S sh layer) (k : g.profile.kind = .First) (hs : Shared g S sh h v (everyone g.profile))
    (sc : Screened g h v) {pool batch : Bytes} {i n : ℕ} {X Y Z : Both} (hX : Summed g S layer pool .pool (fun j => atPool (sh j) (h j).β) X)
    (hY : Summed g S layer pool (.kit i) (fun j => atKit (sh j) (h j).β (h j).κ) Y)
    (hZ : Summed g S layer pool (.nonce batch n) (fun j => atNonce (h j).β (h j).y) Z) (vw c D) (o : ℕ → Bytes)
    (ho : ∀ j ∈ members S, openMessage (sh j) (layer j) (h j).κ (pool, i) vw (batch, n) (chal c) D (h j).β (resPs (h j).y.u.val) = some (o j)) :
    openReply g.profile.scale.val (chal c) D X Y Z ((listed S).map o) = some (Both.write
      ⟨[v.blinds.1 * inSix (v.masked g.profile.scale.val c - D) - v.screens.1], [v.blinds.2 * v.failing D + v.screens.2]⟩) := by
  have sub := signer_mem t.row t.signers
  have sg : ∀ j ∈ members S, (h j).κ.signers.val = S := fun j hj => (hs.kit j (sub hj)).2.2.2.1
  set κ := g.profile.scale.val
  set m := deg g.profile.cores
  let a (j : ℕ) : Six := allP g j * ((h j).β.1 * inSix (pointOf g sh h c j - D))
  let b (j : ℕ) : K := allK g j * ((h j).β.2 * failing m (h j).κ D)
  let P (l : ℕ) := onP κ (chal c) D (handsP g S layer (129, 1) pool .pool l) (handsP g S layer (1 + T g.profile, 63 + T g.profile) pool (.kit i) l)
    (handsP g S layer (256, 0) pool (.nonce batch n) l)
  let Q (l : ℕ) := onK D (handsK g S layer (129, 1) pool .pool l) (handsK g S layer (1 + T g.profile, 63 + T g.profile) pool (.kit i) l)
  let x (j : ℕ) : Twin := (a j - inSix (weight pointP 0 S j) * (twin (h j).κ.screens).1 - P j,
    b j + weight (pointE m) 0 S j * (twin (h j).κ.screens).2 + Q j)
  have terms : ∀ j ∈ members S, openTerms (sh j) (layer j) (h j).κ (pool, i) (batch, n) (chal c) D (h j).β (resPs (h j).y.u.val) = some (x j) := by
    intro j hj
    have e := ho j hj
    rw [openMessage_eq] at e
    obtain ⟨y, e, -⟩ := Option.bind_eq_some_iff.1 e
    rw [e]
    unfold openTerms at e
    rw [sg j hj] at e
    obtain ⟨h1, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h2, e2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h3, e3, e⟩ := Option.bind_eq_some_iff.1 e
    rw [hands_at t hj e1, hands_at t hj e2, hands_at t hj e3] at e
    rw [← Option.some.inj e]
    simp only [Lot.sizes, weigh_tab, weights, t.group hj, t.me hj, x, a, b, allP, allK, pointOf]
    refine congrArg some (Prod.ext ?_ ?_)
    · simp only [show ∀ y z, inSix (y * z) = inSix y * inSix z from map_mul (AdjoinRoot.of _)]; ring
    · simp only; ring
  rw [open_cancels t vw (h · |>.κ) (pool, i) (batch, n) (chal c) D (h · |>.β) (fun j => resPs (h j).y.u.val) x o κ X Y Z sg
    fun j hj => ⟨terms j hj, ho j hj⟩, hX, hY, hZ]
  have fit := all_fit t hh
  have s := t.row.sizes
  have f1 := t.row.first k
  have two : f g.profile + f g.profile < (members (everyone g.profile)).card := by rw [card_all t.row]; omega
  have one : f g.profile < (members S).card := by rw [t.signers.1]; omega
  have lt : everyone g.profile < 2 ^ N g.profile := Nat.sub_lt (Nat.two_pow_pos _) one_pos
  have sa := rebuildSix (sc.1.1.mul ((hs.masked fit c).sub (Lies.const (D : Fp))).toSix) two
  have sb := rebuildK t.row lt (sc.1.2.mul (slot_zero t k hs ▸ hs.failing D)) two
  have sc1 := rebuildSix (sc.2.1.1.mono le_rfl sub) one
  have sc2 := rebuildK t.row t.signers.2 (sc.2.1.2.mono le_rfl sub) one
  rw [sum_all t.row t.signers] at sa sb
  rw [show slotE g.profile.cores 0 = 0 from rfl] at sb sc2
  have ea : ((helpers g.profile S).map fun j => onP κ (chal c) D (fun i => (atPool (sh j) (h j).β).p[i]! * allP g j)
      (fun i => (atKit (sh j) (h j).β (h j).κ).p[i]! * allP g j) fun i => (atNonce (h j).β (h j).y).p[i]! * allP g j) = (helpers g.profile S).map a :=
    List.map_congr_left fun j hj => onP_products _ _ _ (hh j hj).2.2.1 _ _ _ (hs.kit j (helper_mem hj t.row)).1.u.1 _
  have eb : ((helpers g.profile S).map fun j => onK D (fun i => (atPool (sh j) (h j).β).k[i]! * allK g j)
      fun i => (atKit (sh j) (h j).β (h j).κ).k[i]! * allK g j) = (helpers g.profile S).map b :=
    List.map_congr_left fun j hj => by rw [onK_products _ _ (hs.kit j (helper_mem hj t.row)).2.2.1, (hh j hj).1]
  simp only [Lot.sizes, weigh_tab]
  rw [onP_add, onP_sum, onP_sum, onK_add, onK_sum, onK_sum, ea, eb, sum_listed, sum_listed]
  simp only [Both.add, List.zipWith_cons_cons, List.zipWith_nil_left, sumOver, x, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine congrArg (fun z : Twin => some (Both.write ⟨[z.1], [z.2]⟩)) (a₁ := (_, _)) (a₂ := (_, _)) (Prod.ext ?_ ?_) <;> dsimp only
  · rw [← sa, ← sc1]; simp only [a, allP, P]; ring
  · rw [← sb, ← sc2]; simp only [b, allK, Q]
    have := CharTwo.add_self_eq_zero (R := K) (∑ l ∈ members S, Q l)
    simp only [Q] at this
    linear_combination this

end Refine.Serac.Proof.Honest.One
