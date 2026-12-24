import Refine.MoulinMajorityFull.Proof.CoordinatorPlan
import Refine.MoulinMajorityFull.Proof.Game.Call.FormLife
import Moulin.Proof.Chain.GateInst
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Life
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {ρ : ℕ} {p : Selector G} {S s : List (Party G)} {v v' : Party G → Twin} {x x' : Party G → Vals}

def Same (S : List (Party G)) (v v' : Party G → Twin) : Prop := ∀ j ∈ S, v j = v' j
theorem off_same (h : Same s v v') (c) : off ρ v c s = off ρ v' c s := List.filter_congr fun j u => by rw [h j u]
theorem decode_same (h : Same s v v') : decode ρ v s = decode ρ v' s := by
  unfold decode
  simp only [off_same h]
theorem fit_none {f : ℕ} {T : Finset (Party G)} : fit G.point T f v = none ↔ ¬ ∃ c, ∀ j ∈ T, v j = curve f c (G.point j) := by
  rw [← fit_isSome]; cases fit G.point T f v <;> simp
theorem fit_zero {f : ℕ} {T : Finset (Party G)} (h : ∀ j ∈ T, v j = 0) : fit G.point T f v ≠ none :=
  fun e => fit_none.1 e ⟨0, fun j u => by simp [h j u, curve]⟩
def Rows (ρ : ℕ) (S : List (Party G)) (x x' : Party G → Vals) : Prop := ∃ ks : List ℕ, ks.Pairwise (· < ·) ∧
  (∀ k, fit G.point S.toFinset (G.f ρ) (x · k) = none → k ∈ ks) ∧ ∀ j ∈ S, ∀ m, x' j m = ks[m]?.elim 0 (x j)
theorem value_rows (h : Rows ρ S x x') (sub : s ⊆ S) : Option.Rel (Same S) (misfitValue ρ x' s) (misfitValue ρ x s) := by
  obtain ⟨ks, up, all, at'⟩ := h
  have row (m) : fit G.point s.toFinset (G.f ρ) (x' · m) = none ↔ ∃ k, ks[m]? = some k ∧ fit G.point s.toFinset (G.f ρ) (x · k) = none := by
    cases e : ks[m]? with
    | none => exact iff_of_false (fit_zero fun j u => by rw [at' j (sub (List.mem_toFinset.1 u)), e]; rfl) (by simp)
    | some k =>
      simp only [Option.some.injEq, exists_eq_left', fit_none]
      exact not_congr (exists_congr fun c => forall₂_congr fun j u => by rw [at' j (sub (List.mem_toFinset.1 u)), e]; rfl)
  have mem (k) (u : fit G.point s.toFinset (G.f ρ) (x · k) = none) : ∃ m, ks[m]? = some k := List.mem_iff_getElem?.1 (all k (fit_none.2
    fun ⟨c, hc⟩ => fit_none.1 u ⟨c, fun j m => hc j (List.mem_toFinset.2 (sub (List.mem_toFinset.1 m)))⟩))
  unfold misfitValue
  split_ifs with a b b
  · obtain ⟨k, hk, u⟩ := (row _).1 (Nat.find_spec a)
    obtain ⟨m, hm⟩ := mem _ (Nat.find_spec b)
    have le : Nat.find a ≤ m := Nat.find_min' a ((row m).2 ⟨_, hm, Nat.find_spec b⟩)
    have ge : Nat.find b ≤ k := Nat.find_min' b u
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 hm
    have e : k = Nat.find b := by
      rcases le.eq_or_lt with e | lt
      · subst e; exact e1.symm.trans e2
      · have := List.pairwise_iff_getElem.1 up _ _ l1 l2 lt; omega
    exact .some fun j u => by rw [at' j u, hk, e]; rfl
  · obtain ⟨m, hm⟩ := a
    obtain ⟨k, -, u⟩ := (row m).1 hm
    exact (b ⟨k, u⟩).elim
  · obtain ⟨k, hk⟩ := b
    obtain ⟨m, hm⟩ := mem k hk
    exact (a ⟨m, (row m).2 ⟨k, hm, hk⟩⟩).elim
  · exact .none
theorem identify_rows (h : Rows ρ S x x') : ∀ n named, (blameByDecoding ρ p S x' n named).1 = (blameByDecoding ρ p S x n named).1 ∧
    Option.Rel (Same S) (blameByDecoding ρ p S x' n named).2 (blameByDecoding ρ p S x n named).2
  | 0, _ => ⟨rfl, .none⟩
  | n + 1, named => by
    have r := value_rows (s := S.filter (· ∉ named)) h List.filter_sublist.subset
    rw [blameByDecoding, blameByDecoding]
    generalize misfitValue ρ x' _ = a at r
    generalize misfitValue ρ x _ = b at r
    cases r with
    | none => exact ⟨rfl, .none⟩
    | @some v v' u =>
      have on {L : List (Party G)} (sub : L ⊆ S) : Same L v v' := fun j m => u j (sub m)
      have s1 : S.filter (· ∉ named) ⊆ S := List.filter_sublist.subset
      simp only [Option.elim_some]
      rw [decode_same (on (List.Subset.trans List.filter_sublist.subset s1))]
      generalize decode ρ v' _ = o
      rcases o with _ | c
      · exact ⟨rfl, .some u⟩
      · dsimp only
        rw [off_same (on (List.Subset.trans List.filter_sublist.subset s1)), off_same (on s1)]
        split_ifs
        exacts [⟨rfl, .some u⟩, identify_rows h n _]
def closed (ρ : ℕ) (p : Selector G) (S : List (Party G)) (pairs : List (Finset (Party G))) (silent : List (Party G))
    (named : List (Party G)) (value : Option (Party G → Twin)) : Selector G :=
  let p' := { p with failed := true, disputes := pairs, blamed := named, queue := p.queue.filter (· ∉ silent) ++ silent }
  match value with
  | none => p'
  | some v => if p.blamed.length < named.length then p' else
    match if p.wide then none else decode ρ v S with
    | some c => { p' with suspects := p.suspects ++ off ρ v c S }
    | none => if p.wide then { p' with stuck := p'.queue = [], queue := p'.queue.tail } else { p' with wide := true, suspects := [] }
theorem note_closed (y : Finding G) : p.note ρ S y =
    let pairs := y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes
    let named := p.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < pairs.countP (i ∈ ·)).toFinset \ p.blamed.toFinset).sort (· ≤ ·)
    let w := y.misfit.elim (named, none) fun x => blameByDecoding ρ p S x (S.length + 1) named
    closed ρ p S pairs y.silent w.1 w.2 := rfl
theorem closed_same {pairs silent named a b} (r : Option.Rel (Same S) a b) : closed ρ p S pairs silent named a = closed ρ p S pairs silent named b := by
  cases r with
  | none => rfl
  | some u =>
    unfold closed
    dsimp only
    rw [decode_same u]
    generalize (if p.wide then none else decode ρ _ S) = o
    cases o <;> simp only [off_same u]
theorem note_same {y z : Finding G} (names : y.blamed.toFinset = z.blamed.toFinset) (pairs : y.disputes = z.disputes) (silent : y.silent = z.silent)
    (misfit : Option.Rel (fun x' x => Rows ρ S x x') y.misfit z.misfit) : p.note ρ S y = p.note ρ S z := by
  rw [note_closed, note_closed]
  dsimp only
  rw [pairs, silent, List.toFinset_append, List.toFinset_append, names]
  generalize y.misfit = a at misfit
  generalize z.misfit = b at misfit
  cases misfit with
  | none => rfl
  | some h =>
    rw [Option.elim_some, Option.elim_some, (identify_rows h _ _).1]
    exact closed_same (identify_rows h _ _).2

variable {y : Told} {z : Finding G} (inj : Set.InjOn G.point S.toFinset) (is : y.Is (G.f ρ) S z)
include inj is
theorem pairs_two : ∀ e ∈ z.disputes, #e = 2 := fun e he => by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  obtain ⟨lt, im⟩ := is.disputes.get (is.disputes.length_eq ▸ hn) hn
  rw [← card_image_of_injOn (inj.mono (is.within.2.1 _ he))]
  exact (congrArg _ im).trans (card_pair lt.ne)
omit is in
theorem fine_of (ha : y.As (G.f ρ) S z) : y.Fine (S.map G.point) (G.f ρ) := by
  have is := ha.is
  refine ⟨fun x m => List.map_subset _ is.within.1 ((is.blamed x).1 m), fun e he => ?_, ⟨is.silent ▸ List.map_subset _ is.within.2.2,
    is.silent ▸ ha.silent.map_on fun a u b w => inj (by simpa using is.within.2.2 u) (by simpa using is.within.2.2 w)⟩,
    ⟨ha.names, is.disputes.length_eq.trans_le ha.pairs⟩, fun m hm => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    obtain ⟨lt, im⟩ := is.disputes.get hn (is.disputes.length_eq ▸ hn)
    have sub := is.within.2.1 _ (List.get_mem z.disputes ⟨n, is.disputes.length_eq ▸ hn⟩)
    have mem {x} (u : x ∈ ({(y.disputes.get ⟨n, hn⟩).1, (y.disputes.get ⟨n, hn⟩).2} : Finset ℕ)) : x ∈ S.map G.point := by
      obtain ⟨c, m, rfl⟩ := mem_image.1 (im ▸ u)
      exact List.mem_map_of_mem (List.mem_toFinset.1 (sub m))
    exact ⟨mem (by simp), mem (by simp), lt.ne⟩
  · have mf := is.misfit; have few := ha.columns m hm
    obtain ⟨seats, degree, cols⟩ := m
    rw [Option.mem_def.1 hm] at mf
    rcases e : z.misfit with _ | x <;> rw [e] at mf
    · exact mf.elim
    obtain ⟨rfl, rfl, h, n, -, rfl⟩ := mf
    refine ⟨rfl, rfl, few, fun c hc => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    cases h
    exacts [ZMod.val_lt (x j k).1, ZMod.val_lt (x j k).2]
omit inj is in
theorem fine_on {W V : List (Party G)} (inj : Set.InjOn G.point S.toFinset) (pre : W <+: S) (hV : V = if z.misfit.isSome then W else S)
    (ha : y.As (G.f ρ) V z) : y.Fine (S.map G.point) (G.f ρ) (W.map G.point) := by
  have sub : V ⊆ S := by rw [hV]; split_ifs; exacts [pre.subset, List.Subset.refl _]
  have up := List.map_subset G.point sub
  obtain ⟨a, b, c, d, e⟩ := fine_of (inj.mono fun _ u => by simpa using sub (by simpa using u)) ha
  refine ⟨List.Subset.trans a up, fun x m => ⟨up (b x m).1, up (b x m).2.1, (b x m).2.2⟩, ⟨List.Subset.trans c.1 up, c.2⟩, d, fun m hm => ?_⟩
  have mf := ha.is.misfit
  rw [Option.mem_def.1 hm] at mf
  rcases u : z.misfit with _ | x <;> rw [u] at mf hV
  · exact mf.elim
  · exact (show V = W from hV) ▸ e m hm
omit inj is in
theorem note_on {W V : List (Party G)} (inj : Set.InjOn G.point S.toFinset) (pre : W <+: S) (hV : V = if z.misfit.isSome then W else S)
    (is : y.Is (G.f ρ) V z) : p.note ρ W (y.found S) = p.note ρ W z := by
  have sub : V ⊆ S := by rw [hV]; split_ifs; exacts [pre.subset, List.Subset.refl _]
  replace is : y.Is (G.f ρ) V z ∧ (z.blamed ⊆ S ∧ (∀ e ∈ z.disputes, e ⊆ S.toFinset) ∧ z.silent ⊆ S) := ⟨is, List.Subset.trans is.within.1 sub,
    fun e m => (is.within.2.1 e m).trans fun _ u => List.mem_toFinset.2 (sub (List.mem_toFinset.1 u)), List.Subset.trans is.within.2.2 sub⟩
  obtain ⟨is, within⟩ := is
  have one {a b} (u : a ∈ S) (w : b ∈ S) (e : G.point a = G.point b) : a = b := inj (by simpa using u) (by simpa using w) e
  refine note_same ?_ ?_ ?_ ?_
  · ext j
    simp only [Told.found, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, is.blamed, List.mem_map]
    exact ⟨fun ⟨u, a, m, e⟩ => one (within.1 m) u e ▸ m, fun m => ⟨within.1 m, j, m, rfl⟩⟩
  · have : List.Forall₂ (fun (e : ℕ × ℕ) e' => (S.filter fun j => G.point j = e.1 ∨ G.point j = e.2).toFinset = e') y.disputes z.disputes := by
      refine List.forall₂_iff_get.2 ⟨is.disputes.length_eq, fun n a b => ?_⟩
      have im := (is.disputes.get a b).2
      have sub := within.2.1 _ (List.get_mem z.disputes ⟨n, b⟩)
      ext j
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨fun ⟨u, e⟩ => ?_, fun m => ⟨List.mem_toFinset.1 (sub m), ?_⟩⟩
      · obtain ⟨c, m, e'⟩ := mem_image.1 (im ▸ (by simpa using e) : G.point j ∈ _root_.Finset.image G.point (z.disputes.get ⟨n, b⟩))
        exact one (List.mem_toFinset.1 (sub m)) u e' ▸ m
      · simpa using (im ▸ mem_image_of_mem G.point m : G.point j ∈ ({_, _} : Finset ℕ))
    exact List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 this
  · rw [Told.found, is.silent, List.filterMap_map]
    refine (List.filterMap_congr fun j m => ?_).trans (List.filterMap_some)
    have u := within.2.2 m
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, u, by simp⟩ : (S.find? (G.point · = G.point j)).isSome)
    rw [Function.comp, e, one (List.mem_of_find?_eq_some e) u (by simpa using List.find?_some e)]
  · have := is.misfit
    rw [Told.found]
    rcases e : y.misfit with _ | ⟨seats, degree, cols⟩ <;> rcases e' : z.misfit with _ | x <;> rw [e, e'] at this
    · exact .none
    · exact this.elim
    · exact this.elim
    obtain rfl : V = W := by rw [hV, e']; rfl
    obtain ⟨-, -, h, n, zero, rfl⟩ := this
    refine .some ⟨(List.range n).filter fun k => fit G.point V.toFinset (G.f ρ) (x · k) = none, List.pairwise_lt_range.filter _,
      fun k u => List.mem_filter.2 ⟨List.mem_range.2 (not_le.1 fun c => fit_zero (fun j m => (zero j (List.mem_toFinset.1 m) k).2 c) u),
        decide_eq_true u⟩, fun j u m => ?_⟩
    simp only [List.getElem?_map]
    rcases ((List.range n).filter fun k => decide (fit G.point V.toFinset (G.f ρ) (x · k) = none))[m]? with _ | k
    · rfl
    have lt := List.idxOf_lt_length_of_mem u
    obtain ⟨r, rfl⟩ := pre
    rw [List.idxOf_append_of_mem u]
    have := (zero j u k).1
    simp only [Option.map_some, Option.elim_some]
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf lt]
    cases h <;> simp at this ⊢ <;> exact Prod.ext (by simp [this]) (by simp [this])
omit inj is

def Paired (p : Selector G) : Prop := ∀ e ∈ p.disputes, #e = 2
theorem Paired.pick (h : Paired p) (z : Search G) : Paired (p.pick ρ z).1 := by
  cases e : (p.pick ρ z).2 with
  | some S => obtain ⟨_, _, -, -, u, -⟩ := pick_spec e; rw [Paired, u]; exact prep_pairs ρ p ▸ h
  | none =>
    rw [pick_split] at e ⊢
    revert e
    dsimp only
    cases Option.filter _ _ with
    | none => exact fun _ e (m : e ∈ (p.prep ρ).disputes) => h e (prep_pairs ρ p ▸ m)
    | some _ => nofun
theorem Paired.note (h : Paired p) {y : Finding G} (u : ∀ e ∈ y.disputes, #e = 2) : Paired (p.note ρ S y) := by
  rw [Paired, (note_fields ρ p S y).2.1]
  have : ∀ (L l : List (Finset (Party G))), (∀ e ∈ L, #e = 2) → (∀ e ∈ l, #e = 2) →
      ∀ e ∈ L.foldl (fun l e => if e ∈ l then l else l ++ [e]) l, #e = 2 := by
    intro L
    induction L with
    | nil => exact fun _ _ h => h
    | cons a L ih =>
      refine fun l hL hl => ih _ (fun e m => hL e (by simp [m])) ?_
      dsimp only
      split_ifs
      exacts [hl, fun e m => (List.mem_append.1 m).elim (hl e) fun m => List.mem_singleton.1 m ▸ hL a (by simp)]
  exact this _ _ u h
theorem Paired.size (h : Paired p) {z : Search G} (hS : (p.pick ρ z).2 = some S) : S.toFinset ⊆ G.members ρ ∧ G.threshold ρ ≤ #S.toFinset := by
  have nd : S.Nodup := ByteBlame.Road.pick_sorted hS ▸ sort_nodup _ _
  obtain ⟨j, U, -, hU, -, e⟩ := pick_spec hS
  set out := (p.prep ρ).outOf ρ z
  set whole := (apart (among (p.prep ρ).disputes out)).take j
  have h1 := ((z.least _ _).1 U hU).2
  have h2 := ends_card whole fun e he => h e (by
    rw [← prep_pairs ρ p]; exact (among_sublist _ _).subset ((apart_sublist _).subset (List.mem_of_mem_take he)))
  have h3 : whole.length ≤ j := List.length_take_le _ _
  have h4 := le_card_sdiff (out ∪ U ∪ whole.foldr (· ∪ ·) ∅) (G.members ρ)
  have h5 := card_union_le (out ∪ U) (whole.foldr (· ∪ ·) ∅)
  have h6 := card_union_le out U
  refine ⟨fun a m => ?_, ?_⟩
  · rw [List.mem_toFinset, e] at m
    split_ifs at m
    exacts [(mem_sdiff.1 ((mem_sort _).1 m)).1, (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_take m))).1]
  rw [List.toFinset_card_of_nodup nd, e]
  unfold places at h1
  split_ifs
  · rw [length_sort]; omega
  · rw [List.length_take, length_sort]; omega
end Refine.MoulinMajorityFull.Coordinator.Life
