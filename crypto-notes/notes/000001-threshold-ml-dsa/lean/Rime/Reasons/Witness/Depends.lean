import Rime.Reasons.Witness.Names
open Rime.Model Rime.Witness
noncomputable section
namespace Rime.Reasons.Witness.Twice
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding p0 e1 e2 e3 st st0 vk0
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row}

abbrev kem : Kem := ⟨Unit, Dig, Option Key, fun d => ((), d), fun _ => true, fun _ m => (some m, m), fun d c => c.getD (B.take 32 d)⟩
abbrev world (i : Fin ρ.n) : World ρ.n := ⟨∅, i, toyScheme, kem, fun _ _ _ _ => 0, 99, 99, 99, 99, 99⟩
def hash {G : Setting} : (x : Point G) → x.Ans
  | .identity s => s
  | .run _ _ r => B.take 64 r
  | .draw run _ .kem => run
  | .pair k .. => B.take 64 k
  | .tag p _ => p
  | x => zeroAns x
variable (i : Fin ρ.n)
abbrev G₁ : Setting := setting ρ (world i)
def sess : (x : Masked.Point ρ (world i)) → x.Ans
  | .commit .. | .handle _ | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. => 0
def tab : (z : Ora (signer ρ (world i))) → z.Ans | .h x => hash x | .a _ => 0 | .s x => sess i x | .f _ => 0
theorem tab_support (z : Ora (signer ρ (world i))) : tab i z ∈ z.law.support := by
  rcases z with x | r | x | y
  · cases x with
    | draw _ _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | dealDraw _ x => cases x <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
  · exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
  · exact PMF.mem_support_uniformOfFintype _
def p0 : Description (G₁ i) := ⟨[], toySeed ρ.n⟩
def e1 (j : Party (G₁ i)) : FirstEntry := ⟨0, 0, .replicate (above j).length 0⟩
def e2 (j : Party (G₁ i)) : SecondEntry (G₁ i) × (world i).identity.Sig := (⟨(), 0⟩, toySeed ρ.n j, context "round", (0 : Dig).bytes)
def e3 (j : Party (G₁ i)) : ThirdEntry (G₁ i) := ⟨.replicate (above j).length 0, (world i).prf.use 0 (.id (256 * pairNumber (G := G₁ i) i i) 0),
  .replicate (above j).length 0, none, if dealtBy j = [] then none else some (0, .replicate (dealtBy j).length 0)⟩
def parcel (j : Party (G₁ i)) : Parcel (G₁ i) := (if j.val = 0 then none else some 1, .replicate (Rime.sent j i).length 0)
def in3 (r : Key) : Run (G₁ i) := .three (B.take 64 r) 0 0 0 (e1 i) 0 0 (fun _ => 0) (e3 i i)
def vk0 : Keys ρ (world i) := fun j => some (toySeed ρ.n j)
def st0 : Model.State ρ (world i) := ⟨toySeed ρ.n, vk0 i, none, [], [], fun _ => empty, []⟩
def st (a : List (Fin ρ.n × Option (Run (G₁ i)))) : Model.State ρ (world i) :=
  ⟨toySeed ρ.n, vk0 i, some (p0 i), a, [], fun _ => empty, []⟩
theorem view0 (V k es) : Live.val (tab i) (view V k es) = some 0 := by
  rw [view, val_bind, val_mapM _ _ _ (fun _ => 0) fun _ _ => rfl]; rfl
theorem opens : (vk0 i, st0 i) ∈ (fixed (tab i) setup).support := by
  have a : ∀ (n : ℕ) (f : Fin n → X (signer ρ (world i)) (Option Key)), ev (tab i) (each n f) = fun j => ev (tab i) (f j) := by
    intro n; induction n with
    | zero => intro f; funext j; exact j.elim0
    | succ n ih => intro f; simp only [each, ev_bind, ev_pure, ih]; funext j; refine j.cases rfl fun _ => rfl
  refine path_iff.1 ⟨toySeed ρ.n, PMF.mem_support_uniformOfFintype _, path_iff.2 ?_⟩
  have e : (fun j => (ev (tab i) (if j ∉ (world i).C then (H (T := signer ρ (world i)) (.identity (toySeed ρ.n j))).run else pure none)).map
      fun x => ((world i).identity.gen x).1) = vk0 i := by funext j; rw [if_pos (by simp)]; rfl
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (tab i) _)
  refine ((ev_bind _ _ _).trans (ev_bind _ _ _)).trans ?_
  rw [a, st0, ← e]; rfl
variable {i} (x : Tests)
theorem mem_told {y : Move ρ (world i)} {s r s' d} (m : (r, s') ∈ (fixed (tab i) (Model.answer x y s)).support)
    (e : (if refuses y r then ev (tab i) ((reasons _).tell y s) else none) = d) :
    ((r, d), s') ∈ (fixed (tab i) (answer (reasons _) x y s)).support := by
  rw [fixed_told _ _ still_reasons]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, m, e ▸ rfl⟩
theorem mem_deliver {a r o} (e : Live.val (tab i) (Model.round x (p0 i) (toySeed ρ.n i) i a r) = o) :
    (o.map (·.1), st i [(i, o.bind (·.2))]) ∈ (fixed (tab i) (Model.answer x (.deliver 0 r) (st i [(i, some a)]))).support := by
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (tab i) _)
  simp only [Model.answer, st, List.getElem?_cons_zero, ev_bind]; rw [Live.val] at e; rw [e]; rfl
theorem val_one (r : Key) : Live.val (tab i) (Model.round x (p0 i) (toySeed ρ.n i) i (.one (B.take 64 r) 0 (e1 i i)) (.one (e1 i))) =
    some (.two (e2 i i), some (.two (B.take 64 r) 0 0 (e1 i) (e2 i i))) := by
  simp +contextual [Model.round, Model.identitySign, val_test, val_all, view0, tab, hash, zeroAns, e1, FirstEntry.deal, e2, mem_above, idx']
variable (last : i.val + 1 = ρ.n) (three : 3 ≤ ρ.n) (lt : ρ.t < ρ.n)
include last
theorem above_last : above (G := G₁ i) i = [] := List.filter_eq_nil_iff.2 fun j _ h => by
  have a : j.val < ρ.n := j.2
  have b : i.val < j.val := of_decide_eq_true h
  omega
theorem mem_start (r : Key) : (some (.one (e1 i i)), st i [(i, some (.one (B.take 64 r) 0 (e1 i i)))]) ∈
    (fixed (tab i) (Model.answer x (.start i) (st i []))).support := by
  have p : Lifted.OneH.Live.Path (tab i) (round1 (p0 i) (toySeed ρ.n i) i).run (some (.one (e1 i i), .one (B.take 64 r) 0 (e1 i i))) := by
    unfold round1
    rw [above_last last]
    refine ⟨r, PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [e1, above_last last]
    rfl
  refine path_iff.1 ?_
  simp only [Model.answer, st]
  rw [if_pos (by simp)]
  exact path_bind p rfl
include three lt
theorem led_last : dealtBy (G := G₁ i) i = [] := List.filter_eq_nil_iff.2 fun C _ h => by
  have h := List.find?_eq_some_iff_getElem.1 (of_decide_eq_true h)
  obtain ⟨-, k, hk, e, all⟩ := h
  have ek : k = i.val := by simpa [Fin.ext_iff] using e
  have sub : univ.erase i ⊆ C.1 := fun j m => by
    have := j.2; have n : j.val ≠ i.val := fun c => (mem_erase.1 m).1 (Fin.ext c)
    simpa using all j.val (by omega)
  have := card_le_card sub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, C.2] at this
  change ρ.n - 1 ≤ ρ.t - 1 at this
  omega
theorem val_two (r : Key) : Live.val (tab i) (Model.round x (p0 i) (toySeed ρ.n i) i (.two (B.take 64 r) 0 0 (e1 i) (e2 i i)) (.two (e2 i))) =
    some (.three (e3 i i) [], some (in3 i r)) := by
  simp [Model.round, keyId, val_test, val_all, view0, tab, hash, zeroAns, e1, e2, p0, above_last last, led_last last three lt, in3, e3]
omit last three lt
theorem shape : (∀ k ∈ Rime.below (G := G₁ i) i, (parcel i k).2.length = (Rime.sent k i).length) ∧
    ∀ k, (e3 i k).tags.length = (above k).length ∧ Listed k (e3 i k).pairIds (e3 i k).sessionKey ∧
      (e3 i k).images.map (·.2.length) = if dealtBy k = [] then none else some (dealtBy k).length :=
  ⟨fun k _ => by simp [parcel], fun k => ⟨by simp [e3], by simp [Listed, e3], by unfold e3; split <;> simp⟩⟩
theorem tag_iff {k : Fin ρ.n} (hk : k < i) (key : Key) (c y) : (e3 i k).tags[(above (G := G₁ i) k).idxOf i]? =
    some (tab i (.h (.tag (tab i (.h (.pair key 0 (number (G := G₁ i) k) (number (G := G₁ i) i) c))) y))) ↔ B.take 64 key = 0 := by
  have t : (e3 i k).tags[(above (G := G₁ i) k).idxOf i]? = some 0 := idx' hk
  rw [t, Option.some.injEq, eq_comm]; rfl
theorem fails (r : Key) {j : Fin ρ.n} (hj : j < i) (one : j.val = 1) :
    Live.val (tab i) (Model.round x (p0 i) (toySeed ρ.n i) i (in3 i r) (.three (e3 i) (parcel i))) = none := by
  simp only [in3, Model.round, Live.val_bind, val_H, Option.bind_some]
  rw [val_mapM_none _ _ _ j (mem_below.2 hj)]
  · cases Live.val (tab i) (test _) <;> rfl
  · simp only [Live.val_bind, val_H, Option.bind_some, val_test, tag_iff hj]
    rw [if_neg (by simpa [parcel, one] using take_one)]; rfl
theorem named (r : Key) {j : Fin ρ.n} (hj : j < i) (no : B.take 64 ((parcel i j).1.getD (B.take 32 (B.take 64 r))) ≠ 0)
    (yes : ∀ k < j, B.take 64 ((parcel i k).1.getD (B.take 32 (B.take 64 r))) = 0) :
    ev (tab i) ((reasons _).tell (.deliver 0 (.three (e3 i) (parcel i))) (st i [(i, some (in3 i r))])) = some (.party (j + 1)) := by
  refine (val_deliver (tab i) (s := st i [(i, some (in3 i r))]) rfl rfl (by simp) _).trans ?_
  have key (k) (hk : k < i) : ((Rime.below (G := G₁ i) i).map fun k => (parcel i k).1.getD (B.take 32 (B.take 64 r))).getD
      ((Rime.below (G := G₁ i) i).idxOf k) 0 = (parcel i k).1.getD (B.take 32 (B.take 64 r)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf (mem_below.2 hk)]; rfl
  simp only [in3, roundKeys, roundWhy, Live.val_bind, val_H, val_pure, Option.bind_some, val_firstOf, val_orSay, val_naming, val_test,
    true_and]
  rw [if_pos shape, find_first (below_sorted _) (mem_below.2 hj) ?_ fun k m l => ?_]
  · rfl
  · erw [key j hj]; rw [if_neg fun c => no ((tag_iff hj ..).1 c)]; rfl
  · erw [key k (mem_below.1 m)]; rw [if_pos ((tag_iff (mem_below.1 m) ..).2 (yes k l))]; simp
theorem take_take : B.take 32 (B.take 64 (1 : Key)) = 1 := funext fun k => by
  have := k.2; simp [B.take, B.slice]; omega
theorem depends : Depends := fun ρ hρ lt => by
  have size := (allowed_sizes ρ hρ).1
  have three : 3 ≤ ρ.n := by omega
  let i : Fin ρ.n := ⟨ρ.n - 1, by omega⟩
  have last : i.val + 1 = ρ.n := by show ρ.n - 1 + 1 = _; omega
  have few : ρ.n ≤ 256 := ((allowed_sizes ρ hρ).1.2.2).trans (by decide)
  let j₀ : Fin ρ.n := ⟨0, by omega⟩; let j₁ : Fin ρ.n := ⟨1, by omega⟩
  have l₀ : j₀ < i := by show 0 < ρ.n - 1; omega
  have l₁ : j₁ < i := by show 1 < ρ.n - 1; omega
  obtain ⟨D, -, d⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨ld, q⟩ := lead_some (G := G₁ i) (by show 1 ≤ ρ.t; omega) lt.le ⟨D, d⟩
  refine ⟨world i, tab i, rfl, toyScheme_binds, fun _ _ => rfl,
    ⟨⟨D, d⟩, ld, notMem_empty _, empty_subset _, q, by show 99 ≤ _; norm_num, fun x c m rnd s e => by cases e; exact decide_eq_true rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, tab_support i, fun x => ?_⟩
  iterate 5 (simp [counts]; try omega)
  have name : ((), st i []) ∈ (fixed (tab i) (Model.answer x (.name (p0 i)) (st0 i))).support := by
    refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (tab i) _)
    simp [Model.answer, st0, st, p0, vk0, toySeed_inj few]
  have go (r : Key) : Goes (tab i) (answer (reasons _) x) (st0 i) [⟨.name (p0 i), (), none⟩, ⟨.start i, some (.one (e1 i i)), none⟩,
      ⟨.deliver 0 (.one (e1 i)), some (.two (e2 i i)), none⟩, ⟨.deliver 0 (.two (e2 i)), some (.three (e3 i i) []), none⟩]
      (st i [(i, some (in3 i r))]) :=
    .cons (mem_told x name rfl) (.cons (mem_told x (mem_start x last r) rfl) (.cons (mem_told x (mem_deliver x (val_one x r)) rfl)
      (.cons (mem_told x (mem_deliver x (val_two x last three lt r)) rfl) (.nil _))))
  refine ⟨_, _, _, _, _, _, _, _, e3 i, parcel i, _, _, Twice.opens i, rfl, go 1, go 0,
    mem_told x (mem_deliver x (fails x 1 l₁ rfl)) (named 1 l₀ ?_ fun k hk => absurd hk (Nat.not_lt_zero _)), mem_told x (mem_deliver x (fails x 0 l₁ rfl)) (named 0 l₁ ?_ ?_)⟩
  · show B.take 64 (B.take 32 (B.take 64 (1 : Key))) ≠ 0
    rw [take_take]; exact take_one
  · exact take_one
  · intro k hk
    have : k.val = 0 := by have : k.val < 1 := hk; omega
    simp [parcel, this]
end Rime.Reasons.Witness.Twice
