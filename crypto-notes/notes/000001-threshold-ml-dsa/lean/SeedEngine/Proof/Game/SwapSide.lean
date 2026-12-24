import SeedEngine.Proof.Game.SwapStatic
import SeedEngine.Proof.CheckLevel
/-! The hidden streams of a name are one to one with the rest and the true replies of all hidden places. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {P : G.Program} {N : G.Matching}

/-- The world with the hidden streams `a`. -/
def worldWith (W : G.World) (a : G.Stream × G.Side) : G.World := ⟨handWith W.toHand a.1, pick a.2 W.side⟩

/-- The piece of the hidden streams that is matched to a place. -/
def pieceOf (N : G.Matching) (W : G.World) : G.Msg
  | .prog p => N.piece W.t p
  | .nbit j t i => (W.side G.plus).nbit j t i
  | .coin b => (W.side G.plus).coin b
  | .note j t => (W.side G.plus).nu j t
  | .kbit j t i => (W.side G.plus).kbit j t i
  | .part j i => (W.side G.plus).part j i
  | .level c i m => (W.side G.plus).level c i m
  | .opened c s => (W.side G.plus).last c s
  | .bundle _ => 0

variable (G) in
/-- A view and coins for some places. -/
abbrev Views := G.Spot → Option (G.Seen × (ℕ → G.K.Λ))

/-- True replies on the views `w y`, and pieces where there are none. -/
def tau (P : G.Program) (N : G.Matching) (x : G.H → G.Priv) (w : Views G) (W : G.World) : G.Msg := fun y =>
  match w y with
  | some l => actual P W x l.1 l.2 y
  | none => pieceOf N W y

/-- A view that serves for a place. -/
def Serves (P : G.Program) (y : G.Spot) (v : G.Seen) : Prop :=
  Hidden P y ∧ ∀ c t, y = .opened c t → Clear P v ∧ v.length + 1 = P.closing

/-- The places that have a piece. -/
def Counted (P : G.Program) : G.Spot → Prop
  | .prog p => P.Matched p
  | .bundle _ => False
  | _ => True

theorem actual_truth {p : G.Place} (hp : P.Matched p) (W : G.World) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z (.prog p) = P.truth W.toHand x (P.replies v) p := by
  unfold Program.Matched at hp
  cases hr : P.role p <;> simp only [hr] at hp <;>
    simp only [actual, Program.owner, Program.listed, Program.term, Program.truth, hr, Setting.weights, Pi.one_apply, one_mul]

theorem tau_prog {x : G.H → G.Priv} {w : Views G} {W : G.World} {p : G.Place} (hp : P.Matched p) :
    tau P N x w W (.prog p) = tauP P N x (fun p => (w (.prog p)).map fun l => P.replies l.1) W.toHand p := by
  unfold tau tauP
  cases hw : w (.prog p) with
  | none => simp only [hw, Option.map_none]; rfl
  | some l => simp only [hw, Option.map_some]; exact actual_truth hp ..

section Reads
variable {h : G.Hand} {d d' : G.Sets → G.Side}

theorem pick_field {β : Type} (f : G.Side → β) {a a' : G.Side} (e : f a = f a') (k : G.Sets → G.Side) (U : G.Sets) :
    f (pick a k U) = f (pick a' k U) := by
  unfold pick; split_ifs; exacts [e, rfl]

/-- Two sums over sets that agree off `C⁺` and in total agree at `C⁺`. -/
theorem sum_plus {β : Type} [AddCommGroup β] {F F' : G.Sets → β} (off : ∀ U, U ≠ G.plus → F U = F' U)
    (e : ∑ U, F U = ∑ U, F' U) : F G.plus = F' G.plus := by
  rw [← add_sum_erase _ _ (mem_univ G.plus), ← add_sum_erase _ F' (mem_univ G.plus),
    sum_congr rfl fun U hU => off U (ne_of_mem_erase hU)] at e
  exact add_right_cancel e

theorem sum_pick {β : Type} [AddCommGroup β] (f : G.Side → β) {a a' : G.Side} {k : G.Sets → G.Side}
    (e : ∑ U, f (pick a k U) = ∑ U, f (pick a' k U)) : f a = f a' := by
  have := sum_plus (F := fun U => f (pick a k U)) (F' := fun U => f (pick a' k U)) (fun U hU => by simp only [pick, if_neg hU]) e
  simpa only [pick_plus] using this

theorem sum_without {β : Type} [AddCommGroup β] (f : G.Side → β) {a a' : G.Side} {k : G.Sets → G.Side} {j : G.H}
    (hj : j ∉ G.plus.1) (e : ∑ U, without j (fun U => f (pick a k U)) U = ∑ U, without j (fun U => f (pick a' k U)) U) :
    f a = f a' := by
  have := sum_plus (fun U hU => by simp only [without, pick, if_neg hU]) e
  simpa only [without, if_neg hj, pick_plus] using this

theorem prE_bitMask (j : G.H) (m : G.Sets → ZMod 2) : G.prE (Program.bitMask j m none) = ∑ U, without j m U := by
  simp only [Program.bitMask, Points.at, map_sum]
  refine sum_congr rfl fun U _ => ?_
  unfold without
  split_ifs
  exacts [map_zero _, G.bits.pr_up _]

theorem nu_congr (e : ∀ U, (d U).nu = (d' U).nu) (j t o) : Program.nu j t o ⟨h, d⟩ = Program.nu j t o ⟨h, d'⟩ := by
  simp only [Program.nu, e]

theorem leafBit_congr (en : ∀ U, (d U).nbit = (d' U).nbit) (ek : ∀ U, (d U).kbit = (d' U).kbit) (j o v) :
    P.leafBit j o ⟨h, d⟩ v = P.leafBit j o ⟨h, d'⟩ v := funext fun l => by
  cases l <;> simp only [Program.leafBit, en, ek]

theorem leaves_congr (en : ∀ U, (d U).nbit = (d' U).nbit) (ek : ∀ U, (d U).kbit = (d' U).kbit) (j o v) :
    P.leaves j o ⟨h, d⟩ v = P.leaves j o ⟨h, d'⟩ v := by
  unfold Program.leaves; rw [leafBit_congr en ek]

theorem partWire_congr (ep : ∀ U, (d U).part = (d' U).part) (j o v) :
    P.partWire j o ⟨h, d⟩ v = P.partWire j o ⟨h, d'⟩ v := funext fun i => by
  simp only [Program.partWire, Program.partMask, ep]

theorem stage_congr (ep : ∀ U, (d U).part = (d' U).part) (j o v) :
    P.stage j o ⟨h, d⟩ v = P.stage j o ⟨h, d'⟩ v := by
  unfold Program.stage; rw [partWire_congr ep]

theorem linkRow_congr (ec : ∀ U, (d U).coin = (d' U).coin) (en : ∀ U, (d U).nbit = (d' U).nbit)
    (ek : ∀ U, (d U).kbit = (d' U).kbit) (ep : ∀ U, (d U).part = (d' U).part) (o v) :
    P.linkRow o ⟨h, d⟩ v = P.linkRow o ⟨h, d'⟩ v := funext fun l => by
  cases l with
  | coin b => simp only [Program.linkRow, Program.coin, ec]
  | layer j i => unfold Program.linkRow; dsimp only; rw [stage_congr ep, partWire_congr ep]
  | leaves j => unfold Program.linkRow; dsimp only; rw [stage_congr ep, leafBit_congr en ek]
  | _ => rfl

theorem entries_congr (ec : ∀ U, (d U).coin = (d' U).coin) (en : ∀ U, (d U).nbit = (d' U).nbit)
    (ek : ∀ U, (d U).kbit = (d' U).kbit) (ep : ∀ U, (d U).part = (d' U).part) (c o v) :
    P.entries c o ⟨h, d⟩ v = P.entries c o ⟨h, d'⟩ v := by
  have : P.row c o ⟨h, d⟩ v = P.row c o ⟨h, d'⟩ v := funext fun l => by
    cases l with
    | place p => rfl
    | claim n => rfl
    | _ => cases c <;> first | rfl | (simp only [Program.row]; rw [linkRow_congr ec en ek ep])
  unfold Program.entries; rw [this]

theorem folded_congr {c o v} (ee : P.entries c o ⟨h, d⟩ v = P.entries c o ⟨h, d'⟩ v) (el : ∀ U, (d U).last = (d' U).last)
    (i : ℕ) : (P.folded c o ⟨h, d⟩ v i).X = (P.folded c o ⟨h, d'⟩ v i).X ∧
      (P.folded c o ⟨h, d⟩ v i).Y = (P.folded c o ⟨h, d'⟩ v i).Y := by
  induction i with
  | zero =>
    have ep : P.products c o ⟨h, d⟩ v = P.products c o ⟨h, d'⟩ v := funext fun s => by simp only [Program.products, ee]
    simp only [Program.folded, Program.batch, ep, el, and_self]
  | succ i ih => simp only [Program.folded, Triple.next, ih.1, ih.2, and_self]
end Reads

/-- The vector after `i` levels, folded through the other levels, is the first vector folded through all. -/
theorem folds_folded (c o W v s) {i : ℕ} (hi : i ≤ (P.blocks c).length) :
    Check.folds (G.ring c).node ((P.blocks c).drop i) (fun k => ((Seen.step v (P.depth + (i + k) + 1)).coins c).2)
        ((P.folded c o W v i).X s) =
      Check.folds (G.ring c).node (P.blocks c) (fun k => ((Seen.step v (P.depth + k + 1)).coins c).2) ((P.batch c o W v).X s) := by
  induction i with
  | zero => simp only [List.drop_zero, zero_add, Program.folded]
  | succ i ih =>
    rw [← ih (by omega), List.drop_eq_getElem_cons (show i < _ from hi), Check.folds]
    simp only [Program.folded, Triple.next, add_zero, List.getD_eq_getElem _ _ (show i < _ from hi), add_assoc i 1,
      add_comm 1]

/-- The opened entry fixes the last mask. -/
theorem last_inj (hP : P.Shape X) {c : G.Rg} (hc : P.Folds c) {v : G.Seen} (cl : Clear P v) (hv : v.length + 1 = P.closing)
    {W W' : G.World} (ee : P.entries c none W v = P.entries c none W' v) {s : G.σ}
    (e : (P.folded c none W v (P.blocks c).length).X s 0 = (P.folded c none W' v (P.blocks c).length).X s 0) :
    ∑ U, (W.side U).last c s = ∑ U, (W'.side U).last c s := by
  replace ee : P.products c none W v = P.products c none W' v := funext fun s => by simp only [Program.products, ee]
  have f (W : G.World) := folds_folded (P := P) c none W v s le_rfl
  simp only [List.drop_length, Check.folds] at f
  rw [f, f, Check.folds_zero, Check.folds_zero] at e
  have u := hP.folds c none W v s
  rw [if_pos hc] at u
  obtain ⟨n, ⟨hn, ln⟩, un⟩ := u _ le_rfl
  have ht : (P.blocks c).length ≤ P.height := le_sup (f := fun c => (P.blocks c).length) (mem_univ c)
  have pos : 0 < (P.blocks c).length := List.length_pos_iff.2 hc
  have unit := Check.isUnit_reach (G.ring c).nodes (fun b m => ((hP.blocks c).2.1 b m).2.trans (by norm_num))
    (z := fun k => ((Seen.step v (P.depth + k + 1)).coins c).2) (fun i hi => cl c i hi (by
      rw [Program.closing, if_neg (by omega)] at hv; omega)) hn
  rw [← add_sum_erase _ _ (mem_range.2 hn), ← add_sum_erase _ _ (mem_range.2 hn), sum_congr rfl fun m hm =>
    show _ = Check.reach _ _ _ m * (P.batch c none W' v).X s m from ?_] at e
  · have := unit.mul_left_cancel (add_right_cancel e)
    simpa only [Program.batch, ln, ← ee, Option.map_some, Option.getD_some, List.getElem?_length, Option.map_none,
      Option.getD_none, if_true, Points.at] using this
  · congr 1
    simp only [Program.batch, ← ee]
    cases hl : P.layout c s m with
    | none => rfl
    | some i =>
      have : i ≠ (P.products c none W v s).length := fun k =>
        ne_of_mem_erase hm (un m ⟨mem_range.1 (mem_of_mem_erase hm), k ▸ hl⟩)
      simp only [Option.map_some, Option.getD_some, if_neg this]

/-- For one stream of the program, the values at the places of link and check fix the hidden stream of link and check. -/
theorem side_inj (ok : G.Ok) (hP : P.Shape X) {w : Views G} (hw : ∀ y l, w y = some l → Serves P y l.1) (x : G.H → G.Priv)
    (h : G.Hand) (k : G.Sets → G.Side) {a a' : G.Side}
    (e : ∀ y, ((∀ p, y ≠ .prog p) ∧ ¬ y.IsBundle) → tau P N x w ⟨h, pick a k⟩ y = tau P N x w ⟨h, pick a' k⟩ y) : a = a' := by
  have key (y : G.Spot) (hy : (∀ p, y ≠ .prog p) ∧ ¬ y.IsBundle) {T : Prop} (h0 : pieceOf N ⟨h, pick a k⟩ y = pieceOf N ⟨h, pick a' k⟩ y → T)
      (h1 : ∀ v z, Serves P y v → actual P ⟨h, pick a k⟩ x v z y = actual P ⟨h, pick a' k⟩ x v z y → T) : T := by
    have := e y hy
    unfold tau at this
    cases hy' : w y with
    | none => rw [hy'] at this; exact h0 this
    | some l => rw [hy'] at this; exact h1 _ _ (hw y l hy') this
  have ec : a.coin = a'.coin := funext fun b => key (.coin b) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id)
    fun v z _ q => sum_pick (·.coin b) (k := k) (by
      simpa only [actual, Program.owner, Program.term, Setting.weights, Pi.one_apply, one_mul, Program.coin, Points.at] using q)
  have eν : a.nu = a'.nu := funext fun j => funext fun t =>
    key (.note j t) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id)
      fun v z s q => sum_without (·.nu j t) (s.1.2.2.2.1 j rfl) (sub_right_injective q)
  have en : a.nbit = a'.nbit := funext fun j => funext fun t => funext fun i =>
    key (.nbit j t i) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id)
      fun v z s q => sum_without (·.nbit j t i) (s.1.2.2.2.1 j rfl) (by
        simp only [actual, Program.owner, Program.listed, prE_bitMask, nu_congr (pick_field (·.nu) eν k)] at q
        exact sub_right_injective q)
  have ek : a.kbit = a'.kbit := funext fun j => funext fun t => funext fun i =>
    key (.kbit j t i) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id)
      fun v z s q => sum_without (·.kbit j t i) (s.1.2.2.2.1 j rfl) (by
        simp only [actual, Program.owner, Program.listed, prE_bitMask, Program.quotient, Program.total,
          nu_congr (pick_field (·.nu) eν k)] at q
        exact sub_right_injective q)
  have ep : a.part = a'.part := funext fun j => funext fun i =>
    key (.part j i) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id) fun v z s q => by
      simp only [actual, Program.owner, Program.listed, Program.inside,
        leaves_congr (pick_field (·.nbit) en k) (pick_field (·.kbit) ek k)] at q
      have := sub_right_injective q
      exact Prod.ext (sum_without (fun a => (a.part j i).1) (s.1.2.2.2.1 j rfl) (congrArg Prod.fst this))
        (sum_without (fun a => (a.part j i).2) (s.1.2.2.2.1 j rfl) (congrArg Prod.snd this))
  have ee (c v) : P.entries c none ⟨h, pick a k⟩ v = P.entries c none ⟨h, pick a' k⟩ v :=
    entries_congr (pick_field (·.coin) ec k) (pick_field (·.nbit) en k) (pick_field (·.kbit) ek k) (pick_field (·.part) ep k) ..
  have el : a.last = a'.last := funext fun c => funext fun t =>
    key (.opened c t) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id) fun v z s q => by
      have hc : P.Folds c := by_contra fun n => s.1.1 (if_neg n)
      refine sum_pick (·.last c t) (last_inj hP hc (s.2 c t rfl).1 (s.2 c t rfl).2 (ee c v) ?_)
      simpa only [actual, Program.owner, Program.term, Setting.weights, Pi.one_apply, one_mul] using q
  have ev : a.level = a'.level := funext fun c => funext fun i => funext fun m =>
    key (.level c i m) ⟨nofun, nofun⟩ (by simp only [pieceOf, pick_plus]; exact id) fun v z s q => by
      have f := folded_congr (ee c v) (pick_field (·.last) el k) i
      simp only [actual, Program.owner, Program.term, Setting.weights, Pi.one_apply, one_mul, Triple.part, f.1, f.2] at q
      exact sum_pick (·.level c i m) (sub_right_injective q)
  cases a; cases a'
  simp only [Side.mk.injEq]
  exact ⟨eν, ec, en, ek, ep, ev, el⟩

theorem pieceOf_oneOne (hP : P.Splits N) (W : G.World) :
    OneOne (fun a : G.Stream × G.Side => N.rest (pick a.1 W.t) = N.rest W.t) (Counted P) fun a => pieceOf N (worldWith W a) := by
  refine ⟨fun a a' r r' e => Prod.ext ?_ ?_, fun m => ?_⟩
  · have := (hP (pick a'.1 W.t)).1 a.1 (by rw [pick_pick, r, r']) fun p hp => by rw [pick_pick]; exact e (.prog p) hp
    rwa [pick_plus] at this
  · have f (y : G.Spot) (hy : Counted P y) := e y hy
    obtain ⟨_, a⟩ := a
    obtain ⟨_, a'⟩ := a'
    cases a; cases a'
    simp only [Side.mk.injEq]
    refine ⟨funext fun j => funext fun t => ?_, funext fun b => ?_, funext fun j => funext fun t => funext fun i => ?_,
      funext fun j => funext fun t => funext fun i => ?_, funext fun j => funext fun i => ?_,
      funext fun c => funext fun i => funext fun n => ?_, funext fun c => funext fun s => ?_⟩
    · simpa only [pieceOf, worldWith, pick_plus] using f (.note j t) trivial
    · simpa only [pieceOf, worldWith, pick_plus] using f (.coin b) trivial
    · simpa only [pieceOf, worldWith, pick_plus] using f (.nbit j t i) trivial
    · simpa only [pieceOf, worldWith, pick_plus] using f (.kbit j t i) trivial
    · simpa only [pieceOf, worldWith, pick_plus] using f (.part j i) trivial
    · simpa only [pieceOf, worldWith, pick_plus] using f (.level c i n) trivial
    · simpa only [pieceOf, worldWith, pick_plus] using f (.opened c s) trivial
  · obtain ⟨a, r, e⟩ := (hP W.t).2 fun p => m (.prog p)
    refine ⟨(a, ⟨fun j t => m (.note j t), fun b => m (.coin b), fun j t i => m (.nbit j t i), fun j t i => m (.kbit j t i),
      fun j i => m (.part j i), fun c i n => m (.level c i n), fun c s => m (.opened c s)⟩), r, fun y hy => ?_⟩
    cases y with
    | prog p => exact e p hy
    | bundle b => exact hy.elim
    | _ => simp only [pieceOf, worldWith, pick_plus]

theorem tau_oneOne (ok : G.Ok) (hP : P.Good N X) {W : G.World} (hW : P.Values W.toHand) {w : Views G}
    (hw : ∀ y l, w y = some l → Serves P y l.1) (x : G.H → G.Priv) :
    OneOne (fun a : G.Stream × G.Side => N.rest (pick a.1 W.t) = N.rest W.t) (Counted P) fun a => tau P N x w (worldWith W a) := by
  refine (pieceOf_oneOne hP.splits W).of_inj fun a a' r r' e => ?_
  obtain ⟨a, b⟩ := a
  obtain ⟨a', b'⟩ := a'
  obtain rfl : a = a' := (tauP_oneOne hP hW x fun p => (w (.prog p)).map fun l => P.replies l.1).inj a a' r r' fun p hp => by
    have := e (.prog p) hp
    rwa [tau_prog hp, tau_prog hp] at this
  obtain rfl : b = b' := side_inj ok hP.shape hw x (handWith W.toHand a) W.side fun y hy => e y (by
    cases y with
    | prog p => exact absurd rfl (hy.1 p)
    | bundle b => exact absurd ⟨b, rfl⟩ hy.2
    | _ => trivial)
  rfl

/-- A hidden place reads the private values of parties outside `C⁺`. -/
theorem actual_priv (hP : P.Shape X) {y : G.Spot} (hy : Hidden P y) {x x' : G.H → G.Priv}
    (hx : ∀ j ∈ P.preparers, j ∉ G.plus.1 → x j = x' j) (W : G.World) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z y = actual P W x' v z y := by
  cases y with
  | prog p =>
    rw [actual_truth hy, actual_truth hy]
    refine truth_priv (fun j a hr => hx j ?_ ?_) _
    · have := (hP.places p).1
      simp only [Program.Fitted, hr] at this
      exact this.2
    · simpa only [Hidden, Program.Matched, hr] using hy
  | _ => rfl

end SeedEngine.Proof.Game.Swap
