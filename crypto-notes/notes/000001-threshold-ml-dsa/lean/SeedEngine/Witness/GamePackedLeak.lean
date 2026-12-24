import SeedEngine.Witness.GameNoMask
import SeedEngine.Witness.GamePackedCover
import SeedEngine.Witness.GameFirst
/-! # Controls in the game: covers, anchors and pads guard a hidden value

Seven holders with `f = 1` all prepare, and holder 0 is corrupt. Values are residues modulo `q` in two slots, and each set of three
holders has a key for covers. One place keeps the square of a lasting wire, in a bundle or under pads. The points of the square
less the mask lie on a polynomial of degree 2, whose top coefficient shows the square. Covers or pads hide all of this polynomial
but its value at the slot. The functionality hides the lasting value, so no use of it finds the square more often than a guess. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

/-- **Fewer keys.** Only the sets in `F` give covers. -/
def onlyKeys {G : Setting} [G.Chosen] (F : Finset (Finset G.H)) : G.Profile → Engine G :=
  relabel fun _ t => { t with cover := fun r g B => if B ∈ F then t.cover r g B else 0 }

/-- These are the covers of the engine on the smaller family. -/
theorem covering_only {G : Setting} [G.Chosen] {F : Finset (Finset G.H)} (h : F ⊆ G.family) (P : G.Program) (t : G.Table) (v j b) :
    covering P { t with cover := fun r g B => if B ∈ F then t.cover r g B else 0 } v j (.bundle b) =
      (G.carrier b).slots.cover P.preparers {B ∈ F | B ⊆ P.preparers} (t.cover (v.len + 1 : ℕ) v.now · b) j := by
  simp only [covering, Slots.cover]
  symm
  refine sum_subset_zero_on_sdiff (fun B hB => ?_) (fun B hB => ?_) fun B hB => ?_
  · simp only [mem_filter] at hB ⊢
    exact ⟨⟨h hB.1.1, hB.1.2⟩, hB.2⟩
  · simp only [mem_sdiff, mem_filter] at hB
    rw [if_neg fun k => hB.2 ⟨⟨k, hB.1.1.2⟩, hB.1.2⟩, Pi.zero_apply, zero_mul]
  · simp only [mem_filter] at hB
    rw [if_pos hB.1.1]

/-- **No pads in rounds.** The messages at places with pads are the bare terms. -/
def noPads (G : Setting) [G.Chosen] : G.Profile → Engine G := relabel fun _ t => { t with pad := 0 }

namespace Leak
open Small (Z Dg residues_Z card_Dg)

/-- Points of bits. -/
def spotsE : Spots (Fin 7) (Fin 2) (GaloisField 2 4) :=
  (exists_spots (GaloisField 2 4) (by rw [GaloisField.card 2 4 (by norm_num)]; simp) 0).choose

/-- Holder `j` stands at `j + 1`, and the slots at 0 and `-1`. -/
def spotsQ : Spots (Fin 7) (Fin 2) Z := primeSpots q 7 2 (by norm_num)

/-- The check ring of bits. -/
@[reducible] def ringK : CheckRing (Fin 7) (Fin 2) :=
  ⟨GaloisField 2 4, spotsE.points, spotsE.slots.a, spotsE.slots.slot, (nodes_of_four (residues_galoisField 2 4) le_rfl).choose,
    (nodes_of_four (residues_galoisField 2 4) le_rfl).choose_spec⟩

/-- The check ring of residues. -/
@[reducible] def ringF : CheckRing (Fin 7) (Fin 2) :=
  ⟨Z, spotsQ.points, spotsQ.slots.a, spotsQ.slots.slot, (exists_nodes Z (by rw [residues_Z]; norm_num)).choose,
    (exists_nodes Z (by rw [residues_Z]; norm_num)).choose_spec.1⟩

/-- The one kind of values. -/
@[reducible] def res : Kind (Fin 7) (Fin 2) where
  V := Z
  P := Z
  pts := spotsQ.points
  slot := spotsQ.slots.a
  isSlot := spotsQ.slots.slot
  W := ⊤
  pr := .id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- The setting. -/
@[reducible] def G : Setting where
  H := Fin 7
  f := 1
  corrupt := {0}
  σ := Fin 2
  base := 0
  S := Unit
  kind _ := res
  Mod := Unit
  modulus _ := .large 0
  R := Empty
  K := ringK
  F _ := ringF
  more := Empty.elim
  E := GaloisField 2 4
  ptsE := spotsE.points
  slotE := spotsE.slots.a
  isSlotE := spotsE.slots.slot
  prE := (bits spotsE).pr
  prE_one := (congrArg (bits spotsE).pr (map_one (algebraMap (ZMod 2) (GaloisField 2 4))).symm).trans ((bits spotsE).pr_up (1 : ZMod 2))
  ptsQ _ := spotsQ.points
  slotQ _ := spotsQ.slots.a
  isSlotQ _ := spotsQ.slots.slot
  embE := .id _
  embQ _ := .id _
  θ _ := Fin.elim0
  w := 1
  star := 1
  deep := 0
  top := 0
  Place := Unit
  Claim := Empty
  Tie _ := Empty
  Num := Empty
  Digit := Empty
  sort _ := ()
  claimSort := Empty.elim
  Car _ := Empty
  Las _ := Unit
  Out _ := Unit
  lasSlot _ _ := 0
  Stream := Z
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Dg := Dg
  Mac := ZMod (2 ^ 64)
  Name := Fin 7 → Dg
  Str := Z
  A := Unit
  B := Unit
  Bundle := Unit
  carrier _ := ⟨Z, spotsQ.points, spotsQ.slots⟩
  family := powersetCard 3 univ

instance : G.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem ok : G.Ok where
  one := le_rfl
  within := Subset.refl _
  field := Field.toIsField (GaloisField 2 4)
  char := inferInstanceAs (CharP (GaloisField 2 4) 2)
  order := orderOf_one
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  free _ _ _ := Subsingleton.elim _ _
  sizes _ := Proof.largeFits 0

/-- The wire in slot 0 with the pieces `a t`, the lasting wire if `las` holds, and the constant `k`. -/
def wire (a : Z → Z) (las : Bool) (k : G.Replies → Z) : G.Wire res where
  slot := 0
  piece _ t _ _ := a t
  carried _ c := c.elim
  lasting _ _ _ := if las then some ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩ else none
  const := k
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The program. Its place keeps the square, and lies in the bundle if `b` holds. Its output is the mask plus the reply. -/
@[reducible] def prog (b : Bool) : G.Program where
  preparers := univ
  targets := univ
  round _ := 1
  role _ := .kept univ ⟨[(wire 0 true 0, wire 0 true 0)], []⟩
  mask _ t := t
  maskSlot _ := 0
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ c := c.elim
  needs _ _ := True
  out _ _ := some ⟨wire id false fun e => e (), none, ∅⟩
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := univ
  narrow := univ
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none
  bundle _ := if b then some () else none
  pack _ _ := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

/-- The profile. A string is the reply at the one place. -/
@[reducible] def profile (b : Bool) : G.Profile where
  parse x := some ⟨prog b, x, fun _ c => c.elim⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 7

/-- The hidden stream is the matched piece. -/
def matching : G.Matching := ⟨fun t _ => t G.plus, 0, 0, 0⟩

variable {b : Bool}

theorem not_linked : ¬ (prog b).Linked := by simp [Program.Linked]

theorem sealed : (prog b).Sealed := fun _ => trivial

theorem row_none (c o W v l) (h : l ≠ .place ()) : (prog b).row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => exact absurd rfl h
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem spare : (prog b).Spare := by
  refine ⟨by simp, by simp, fun B hB => (mem_powersetCard.1 hB).2, fun A _ hA => ?_⟩
  obtain ⟨O, hO, e⟩ := exists_subset_card_eq (s := A) (n := 2) (by simp at hA; omega)
  exact ⟨O, hO, e, fun j _ hj => mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, e]⟩⟩

theorem when_bundle : (prog true).when (.bundle ()) = 1 := by simp [Program.when]

theorem shape : (prog b).Shape (profile b) where
  preparers := ⟨Subset.refl _, by simp⟩
  places p := by
    simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.Opens, Program.span, wire, sealed]
    exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ _ _ k := by cases k; simp [Program.Placed, wire]
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, by simp⟩
  narrow := ⟨Subset.refl _, by simp⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inr (by simp)
  packs p _ k := by
    cases b
    · cases k
    · exact ⟨spare, when_bundle.symm, by simp [Form.All, wire]⟩

theorem separates : (prog b).Separates := fun c W v _ a h l e => by
  by_cases k : l = .place ()
  · subst k
    rw [sum_eq_single (.place ()) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · simp [row_none _ _ _ _ _ k, Row.value]

/-- The true reply is the square less the mask. -/
theorem truth_eq (h : G.Hand) (x e) : (prog b).truth h x e () = h.las () () ^ 2 - ∑ U, h.t U := by
  simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at, Program.wire, wire, sq]

theorem output_eq (h : G.Hand) (x named r) :
    (prog b).wire (wire id false fun e => e ()) none h ((prog b).run h x named (r + 1)) = h.las () () ^ 2 := by
  have run : (prog b).run h x named (r + 1) () = h.las () () ^ 2 - ∑ U, h.t U := by
    induction r with
    | zero =>
      have f : (prog b).Formed () := trivial
      simp only [Program.run, if_pos f, truth_eq, if_true]
    | succ r ih =>
      rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
      exact if_neg (show 1 ≠ r + 1 + 1 by omega)
  simp [Program.wire, wire, Points.at, run]

/-- Both programs meet all rules. -/
theorem good : (prog b).Good matching (profile b) := by
  have yes : (prog b).Matched () := trivial
  refine ⟨shape, separates, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k l _ _ => ?_, ⟨fun h h' _ k => ?_,
    fun _ _ => sealed⟩, fun h h' x named r _ k l _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · exact ⟨fun a _ k => by simpa [pick, matching] using k () yes, fun m => ⟨m (), rfl, fun _ _ => by simp [pick, matching]⟩⟩
  · rw [truth_eq, truth_eq, l, sub_right_inj, ← add_sum_erase _ _ (mem_univ G.plus), ← add_sum_erase _ _ (mem_univ G.plus),
      sum_congr rfl fun U hU => show _ = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U, add_left_inj]
    rfl
  · refine ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => ?_, fun _ _ _ _ _ _ _ k => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals first | rfl | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases k), rfl⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ s o u k => ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' d
    cases k
    rw [output_eq, output_eq, l]

theorem shields : (prog b).Shields matching := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩

theorem profile_ok : (profile b).Ok fun _ => matching where
  good x y e := by
    obtain rfl := Option.some.inj e
    refine ⟨good, (card_union_le _ _).trans (add_le_add (a := _) (b := 7) (d := 0) (card_image_le.trans (card_le_univ _)) ?_)⟩
    exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ ⟨_, c, _⟩ => c.elim)).le
  two := show 2 ≤ 7 by decide
  used := singleton_nonempty _
  rowed := Subset.refl _

/-! ## The environment -/

/-- The known streams that are zero. -/
def zero : G.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

theorem phi_eq (j : Fin 7) : res.pts.phi (res.slot 0) {0} (res.pts.x j) = -(j.val : Z) := by
  show (∏ u ∈ ({0} : Finset (Fin 7)), (((j.val : Z) + 1) - ((u.val : Z) + 1)) * Ring.inverse (-((0 : ℕ) : Z) - ((u.val : Z) + 1))) = _
  simp [Ring.inverse_eq_inv']

/-- The points of degree 1 with the value `v` and the point zero at holder 0. -/
def points (v : Z) (j : Fin 7) : Z := -(v * j.val)

theorem points_share (v : Z) : res.pts.Shares (res.slot 0) Set.univ 1 (points v) v := by
  have := (Points.Shares.phi res.pts (res.slot 0) (res.slot 0) Set.univ {0}).const_mul v
  rw [Points.phi_slot (res.isSlot 0), mul_one] at this
  exact this.congr (fun j _ => by rw [phi_eq, points, mul_neg]) rfl

/-- The honest holders send their first round, and `guess` reads the messages. -/
def listen (guess : (Fin 7 → G.Msg) → Z) : Prog G.Call (Call.Ans G) Z :=
  guess <$> firstRound (G := G) zero id () () [1, 2, 3, 4, 5, 6]

/-- The value `v` is stored first. -/
def probe (guess : (Fin 7 → G.Msg) → Z) (v : Z) : Prog G.Call (Call.Ans G) Z := do
  let _ ← call (Call.store (G := G) () () v (points v))
  listen guess

/-- A uniform value is stored. The event: the guess is its square. -/
def attack (guess : (Fin 7 → G.Msg) → Z) : Prog G.Call (Call.Ans G) Prop := do
  let v ← sample (unif Z)
  (· = v ^ 2) <$> probe guess v

variable {guess : (Fin 7 → G.Msg) → Z}

/-- In each use the guess has one distribution for all stored values. -/
theorem probe_law (S : Use G) (v : Z) :
    (idealWith (profile b) (fun _ => matching) S).law (probe guess v) =
      (idealWith (profile b) (fun _ => matching) S).law (probe guess 0) := by
  let o : G.Offer := ⟨(), (), fun b => if b then 0 else v, fun b => points (if b then 0 else v)⟩
  have fair : o.Fair := ⟨fun b => ⟨trivial, points_share _⟩, fun j hj => by
    obtain rfl := mem_singleton.1 hj
    simp [o, points]⟩
  let B := Prod.fst <$> (listen guess).serve (frontWith S) S.first
  let A : G.Offering Z := call (.inr o) >>= fun _ => B.via fun c => call (.inl c)
  have e (b : Bool) : A.via (choosing b) = Prod.fst <$> (probe guess (if b then 0 else v)).serve (frontWith S) S.first := by
    simp only [A, via_bind, via_call, via_via, choosing, if_pos fair, via_self, probe, serve_seq, serve_call, frontWith, map_bind,
      bind_map_left]
    rfl
  have := Proof.Game.hides_of Proof.Game.paperForm G ok.within (profile b) (fun _ => matching)
    (fun x y k => by obtain rfl := Option.some.inj k; exact ⟨good, shields⟩) Z A
    (.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => Prog.Calls.via (k := 1)
      (fun c => by rcases c with (_ | _ | _ | _ | _ | _) | c <;> exact .call _)
      (front_unread S (Prog.Calls.map (firstRound_calls (n := 0) (fun c h => by
        cases c <;> first | rfl | exact absurd rfl (h _ _)) _ _ _ _ _)) _).map)
  rw [e, e, Env.law_serve, Env.law_serve] at this
  exact this

theorem ideal_side (S : Use G) : (idealWith (profile b) (fun _ => matching) S).law (attack guess) True ≤ 2 / q := by
  rw [← mean_ind_true, attack, Env.law_sample_seq, mean_bind]
  simp only [Env.law_map, mean_map, probe_law S]
  rw [mean_comm]
  refine mean_le _ fun g _ => ?_
  by_cases e : ∃ r, g = r ^ 2
  · obtain ⟨r, rfl⟩ := e
    refine (mean_ind_mono _ fun v _ h => sq_eq_sq_iff_eq_or_eq_neg.1 h.symm).trans ((mean_ind_or_le _ _ _).trans ?_)
    simp only [mean_ind_eq, unif_apply, ZMod.card, ← two_mul, div_eq_mul_inv, le_refl]
  · exact (mean_le _ fun v _ => (ind_neg fun h => e ⟨v, h⟩).le).trans zero_le

/-- The run of holder `j` with the stored value `v`. -/
abbrev run (b : Bool) (ν : Fin 7 → Dg) (rid : Dg) (v : Z) (j : Fin 7) : G.Live :=
  fresh ⟨prog b, ν, fun _ c => c.elim⟩ () (fun _ _ => points v j) rid

/-- A variant is broken if the guess reads the square from the first messages. -/
theorem finds {F : Dg → G.Table → G.Table} (hF : ∀ r u, (F r u).join = u.join)
    (h : ∀ (t : G.Table) ν rid v, ∀ m : Fin 7 → G.Msg,
      (∀ j ≠ 0, m j = (run b ν rid v j).message (F rid (t.mix zero)) j () 0) → guess m = v ^ 2) :
    Finds (profile b) (fun _ => matching) (relabel F (profile b)) (attack guess) (2 / q) where
  setting := ok
  profile := profile_ok
  unlinked x y e := by obtain rfl := Option.some.inj e; exact not_linked
  small := by
    have calls : (attack guess).Calls (fun _ => true) 21 := .sample_bind fun v => .map (.bind (a := 1) (b := 20) (.call_one _) fun _ =>
      .map (firstRound_calls (n := 1) (fun _ _ => le_rfl) _ _ _ _ _))
    refine ⟨⟨21, 21, 21, 21, 21⟩, q, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (G.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  real := sure fun t v => by
    have stored : Store.put (G := G) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
      rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
      funext _ _
      simp
    refine Runs.bind (p := probe guess v) (f := fun g => pure (g = v ^ 2)) (runs_call.2 (ends_pure.2 ?_))
    dsimp only [begin]
    rw [stored]
    refine Runs.bind (f := fun m => pure (guess m)) ((firstRound_run (X := profile b) (P := prog b) (by decide) (by decide) (fun _ => rfl)
      rfl (fun _ c => c.elim) (fun _ => trivial) rfl (by simp [Program.last, Program.span]) rfl hF t _ (fun _ _ _ => rfl) _).mono ?_)
    rintro m _ _ ⟨ν, rid, k⟩
    exact h t ν rid v m fun j hj => k j (by revert j; decide)
  ideal := ideal_side

/-- The point of a holder on the square less the mask. -/
theorem net_eq {t u : G.Table} (hu : u.src = (t.mix zero).src) (ν rid v j e) :
    (prog b).net () (some j) ((run b ν rid v j).world u).toHand e = j.val * (j.val * v ^ 2 + t.src rid G.plus) := by
  have mask : res.pts.point (res.slot 0) (fun U : G.Sets => u.src rid U) j = -(j.val * t.src rid G.plus) := by
    rw [Points.point_eq_sum, sum_eq_single G.plus (fun U _ ne => by simp [hu, Table.mix, pick, ne, zero]) (by simp)]
    refine (congrArg₂ (· * ·) (show _ = t.src rid G.plus by simp [hu, Table.mix, pick]) (phi_eq j)).trans (by ring)
  simp only [Program.net, Program.form, Program.linear, Program.masked, Program.wire, wire, Points.at, Live.world, fresh, id]
  rw [mask]
  simp [Points.point, points]
  ring

/-! ## Covers and anchors -/

/-- The sets of three that hold the corrupt holder, and two sets that split the honest ones. -/
def fewer : Finset (Finset (Fin 7)) := {B ∈ powersetCard 3 univ | 0 ∈ B ∨ B = {1, 2, 4} ∨ B = {3, 5, 6}}

/-- The guess from three messages at the bundle. -/
def fromBundle (m : Fin 7 → G.Msg) : Z := (184 * m 1 (.bundle ()) - 135 * m 2 (.bundle ()) + 22 * m 4 (.bundle ())) / 504

theorem basis_eq (j : Fin 7) : spotsQ.slots.basis 0 (spotsQ.points.x j) = j.val + 2 := by
  rw [Slots.basis, prod_congr (s₂ := {1}) (by ext s; fin_cases s <;> simp) fun _ _ => rfl, prod_singleton]
  show ((j.val : Z) + 1 - -((1 : ℕ) : Z)) * Ring.inverse (-((0 : ℕ) : Z) - -((1 : ℕ) : Z)) = _
  simp
  ring

theorem word_eq (j : Fin 7) : spotsQ.slots.word univ {1, 2, 4} j =
    ((j.val : Z) + 1) * (j.val + 2) * (j.val * ((j.val - 3) * ((j.val - 5) * (j.val - 6)))) := by
  rw [Slots.word, Fin.prod_univ_two, prod_congr (s₂ := {0, 3, 5, 6}) (by ext l; fin_cases l <;> simp) fun _ _ => rfl,
    prod_insert (by decide), prod_insert (by decide), prod_pair (by decide)]
  show ((j.val : Z) + 1 - -((0 : ℕ) : Z)) * ((j.val : Z) + 1 - -((1 : ℕ) : Z)) * (((j.val : Z) + 1 - ((0 : ℕ) + 1)) *
    (((j.val : Z) + 1 - ((3 : ℕ) + 1)) * (((j.val : Z) + 1 - ((5 : ℕ) + 1)) * ((j.val : Z) + 1 - ((6 : ℕ) + 1))))) = _
  push_cast
  ring

/-- If no other key gives a cover, the messages of holders 1, 2 and 4 show the square. -/
theorem bundle_shows {t u : G.Table} (hu : u.src = (t.mix zero).src)
    (hc : ∀ r g B, B ≠ {1, 2, 4} → B ≠ {3, 5, 6} → u.cover r g B = 0) (ν rid v) (m : Fin 7 → G.Msg)
    (h : ∀ j ≠ 0, m j = (run true ν rid v j).message u j () 0) : fromBundle m = v ^ 2 := by
  have one (j : Fin 7) (hj : j ∈ ({1, 2, 4} : Finset (Fin 7))) : m j (.bundle ()) =
      ((j.val : Z) + 2) * (j.val * (j.val * v ^ 2 + t.src rid G.plus)) + u.cover (0 + 1 : ℕ) rid {1, 2, 4} () *
        (((j.val : Z) + 1) * (j.val + 2) * (j.val * ((j.val - 3) * ((j.val - 5) * (j.val - 6))))) := by
    have w : (prog true).when (.bundle ()) = (run true ν rid v j).view.len + 1 ∧ j ∈ (prog true).senders (.bundle ()) :=
      ⟨when_bundle, mem_univ _⟩
    have e : (run true ν rid v j).message u j () 0 (.bundle ()) =
        (prog true).term (some j) ((run true ν rid v j).world u) [] (.bundle ()) + covering (prog true) u ⟨rid, []⟩ j (.bundle ()) := by
      refine (if_neg fun k => nomatch k.2).trans ((if_pos w).trans ((if_pos w).trans ?_))
      rw [add_zero]
      exact congrArg _ (if_pos ⟨_, rfl⟩)
    rw [h j (by rintro rfl; simp at hj), e]
    congr 1
    · simp only [Program.term, Option.map_some, Option.getD_some, Fin.sum_univ_two, Program.joined]
      rw [basis_eq, sum_eq_single () nofun (by simp), sum_eq_zero (by simp), mul_zero, add_zero]
      exact congrArg _ (net_eq hu ..)
    · simp only [covering, Slots.cover]
      rw [sum_eq_single_of_mem {1, 2, 4} (by simp [hj, mem_powersetCard]) fun B hB ne => ?_]
      · exact congrArg _ (word_eq j)
      · rw [hc _ _ B ne fun e => ?_, Pi.zero_apply, zero_mul]
        have := (mem_filter.1 hB).2
        subst e
        exact disjoint_left.1 (by decide) hj this
  rw [fromBundle, one 1 (by decide), one 2 (by decide), one 4 (by decide), div_eq_iff (by decide)]
  simp
  ring

theorem known_cover (t : G.Table) (r g) {B : Finset (Fin 7)} (h : 0 ∈ B) : (t.mix zero).cover r g B = 0 :=
  if_neg fun d => disjoint_singleton_right.1 d h

/-- **Without covers,** three messages at the bundle show the square of a lasting value, which each use of the functionality finds
with chance at most `2 / q`. -/
theorem covers_control : Finds (profile true) (fun _ => matching) (Bundle.noCovers G (profile true)) (attack fromBundle) (2 / q) :=
  finds (fun _ _ => rfl) fun _ => bundle_shows rfl fun _ _ _ _ _ => rfl

theorem two_le : (2 / q : ℝ≥0∞) ≤ 1 / 2 := by
  rw [ENNReal.div_le_iff (by norm_num) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_num

/-- The theorem fails for this variant. -/
theorem covers_fails : ¬ RealizesWith Bundle.noCovers := covers_control.not_realizes two_le

/-- **Without an honest anchor,** the same messages show the square. The smaller family has an anchor with a key for each other
holder, and each honest holder has a hidden key, but each anchor holds the corrupt holder. -/
theorem anchor_control : Finds (profile true) (fun _ => matching) (onlyKeys fewer (profile true)) (attack fromBundle) (2 / q) ∧
    fewer ⊆ G.family ∧ (∃ O : Finset (Fin 7), #O = 2 ∧ ∀ j ∉ O, insert j O ∈ fewer) ∧
    (∀ j ∉ G.corrupt, ∃ B ∈ fewer, j ∈ B ∧ Disjoint B G.corrupt) ∧
    ∀ O : Finset (Fin 7), #O = 2 → (∀ j ∉ O, insert j O ∈ fewer) → ¬ Disjoint O G.corrupt := by
  have mem (B) : B ∈ fewer ↔ #B = 3 ∧ (0 ∈ B ∨ B = {1, 2, 4} ∨ B = {3, 5, 6}) := by simp [fewer, mem_powersetCard]
  refine ⟨finds (fun _ _ => rfl) fun t => bundle_shows rfl fun r g B a b => ?_, filter_subset _ _, ⟨{0, 1}, rfl, ?_⟩, fun j hj => ?_,
    fun O e => ?_⟩
  · by_cases k : B ∈ fewer
    exacts [(if_pos k).trans (known_cover t r g (by simpa [a, b] using ((mem B).1 k).2)), if_neg k]
  · simp only [mem]; decide
  · simp only [mem]
    by_cases k : j ∈ ({1, 2, 4} : Finset (Fin 7))
    exacts [⟨_, by decide, k, by decide⟩, ⟨{3, 5, 6}, by decide, by revert j; decide, by decide⟩]
  · obtain ⟨a, c, -, rfl⟩ := card_eq_two.1 e
    simp only [mem]
    revert a c
    decide

/-! ## Pads -/

/-- The weight of a sender at slot 0. -/
def weight (j : Fin 7) : Z := res.pts.weight (res.slot 0) univ j

theorem weight_ne (j : Fin 7) : weight j ≠ 0 := by
  unfold weight Points.weight
  exact (IsUnit.prod_iff.2 fun l hl => (res.isSlot 0 l).mul (res.pts.apart j l fun e => by simp [← e] at hl).ringInverse).ne_zero

/-- The guess from two messages at the place. -/
def fromPlace (m : Fin 7 → G.Msg) : Z := m 2 (.prog ()) / (2 * weight 2) - m 1 (.prog ()) / weight 1

/-- **Without the pads of a round,** two messages at a kept place show the square of a lasting value, which each use of the
functionality finds with chance at most `2 / q`. -/
theorem pads_control : Finds (profile false) (fun _ => matching) (noPads G (profile false)) (attack fromPlace) (2 / q) := by
  refine finds (fun _ _ => rfl) fun t ν rid v m h => ?_
  have one (j : Fin 7) (hj : j ≠ 0) : m j (.prog ()) = weight j * (j.val * (j.val * v ^ 2 + t.src rid G.plus)) := by
    rw [h j hj, ← net_eq (b := false) (u := { t.mix zero with pad := 0 }) rfl ν rid v j 0]
    simp [Live.message, Live.padded, fresh, Program.when, Program.owner, Program.senders, View.len, Program.cut, Program.term,
      Program.privately, padding, Spot.IsBundle, signed, Program.net, Program.form, Program.linear, weights, weight, Program.wire, wire,
      mul_sub]
  have a := weight_ne 1
  have c := weight_ne 2
  have two : (2 : Z) ≠ 0 := by decide
  rw [fromPlace, one 1 (by decide), one 2 (by decide)]
  simp
  field_simp
  ring

/-- The theorem fails for this variant. -/
theorem pads_fails : ¬ RealizesWith noPads := pads_control.not_realizes two_le

end Leak
end SeedEngine.Witness
