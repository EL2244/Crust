import SeedEngine.Witness.GameTools
import SeedEngine.Witness.Rings
import SeedEngine.Proof.Game.MendFew
import SeedEngine.Proof.Moduli
/-! # Controls in the game: a small setting

Four holders with `f = 1`. Holder 0 is corrupt, holders 0, 1 and 2 prepare, and holder 3 may be an outsider. Values are residues
modulo `q`. A program has one place in one round, one carried wire and two outputs. It has no product, no claim and no tie. -/
noncomputable section
namespace SeedEngine.Witness.Small
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

/-- Residues. -/
abbrev Z := ZMod q
/-- Salts, names and digests. -/
def Dg : Type := Fin (2 ^ 64)

instance : Fintype Dg := inferInstanceAs (Fintype (Fin (2 ^ 64)))
instance : Inhabited Dg := inferInstanceAs (Inhabited (Fin (2 ^ 64)))
theorem card_Dg : Fintype.card Dg = 2 ^ 64 := Fintype.card_fin _

theorem residues_Z : residues Z = q := (residues_of_onto (.id _) surjective_id).trans (Nat.card_zmod _)

/-- Points of bits. -/
def spotsE : Spots (Fin 4) Unit (GaloisField 2 4) :=
  (exists_spots (GaloisField 2 4) (by rw [GaloisField.card 2 4 (by norm_num)]; simp) ()).choose

/-- Points of residues. -/
def spotsQ : Spots (Fin 4) Unit Z := (exists_spots Z (by simp [q]) ()).choose

/-- The check ring of bits. -/
@[reducible] def ringK : CheckRing (Fin 4) Unit :=
  ⟨GaloisField 2 4, spotsE.points, spotsE.slots.a, spotsE.slots.slot, (nodes_of_four (residues_galoisField 2 4) le_rfl).choose,
    (nodes_of_four (residues_galoisField 2 4) le_rfl).choose_spec⟩

/-- The check ring of residues. -/
@[reducible] def ringF : CheckRing (Fin 4) Unit :=
  ⟨Z, spotsQ.points, spotsQ.slots.a, spotsQ.slots.slot, (exists_nodes Z (by rw [residues_Z]; norm_num)).choose,
    (exists_nodes Z (by rw [residues_Z]; norm_num)).choose_spec.1⟩

/-- The one kind of values. -/
@[reducible] def res : Kind (Fin 4) Unit where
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

/-- An input of the hash for names: a choice of program, the salts, the name in the address of the carried wire, and its
source. -/
structure Name where
  choice : Bool
  salt : Fin 4 → Dg
  item : Dg
  source : Dg × Bool

/-- The setting. -/
@[reducible] def G : Setting where
  H := Fin 4
  f := 1
  corrupt := {0}
  σ := Unit
  base := ()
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
  Car _ := Unit
  Las _ := Empty
  Out _ := Bool
  lasSlot _ := Empty.elim
  Stream := Z
  Priv := Z
  Entry := Unit
  Read := Unit
  Tag := Bool
  Rest := Z
  Dg := Dg
  Mac := ZMod (2 ^ 64)
  Name := Name
  Str := Z
  A := Unit
  B := Unit

instance : G.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem plus_eq : G.plus = ⟨{0}, rfl⟩ := rfl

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

/-- The program with these targets, place, address of the carried wire and outputs. -/
@[reducible] def prog (targets : Finset (Fin 4)) (role : G.Role res) (reads : Option G.Address) (out : Bool → Option (G.Output res)) :
    G.Program where
  preparers := {0, 1, 2}
  targets := targets
  round _ := match role with | .idle => 0 | _ => 1
  role _ := role
  mask _ t := t
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := reads
  needs _ l := l.elim
  out _ := out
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
  wide := {0, 1, 2}
  narrow := {0, 1, 2}
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile in which a name picks its program. A string is the reply at the one place. -/
@[reducible] def profile (P : Name → G.Program) : G.Profile where
  parse x := some ⟨P x, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The known streams that are zero. -/
def zero : G.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- A wire with pieces `a`, a multiple of the carried wire if `car` holds, and the constant `k`. -/
def wire (a : G.Sets → Z → Z) (car : Bool) (k : G.Replies → Z) : G.Wire res where
  slot := ()
  piece U t _ _ := a U t
  carried _ _ _ := if car then some ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩ else none
  lasting _ l := l.elim
  const := k
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The places in use: none, an input of the private value of holder 1, a sum place with no term, and an open place with the
value zero. -/
inductive Role
  | idle
  | input
  | sum
  | opened

/-- The row of the table of places. -/
@[reducible] def Role.get : Role → G.Role res
  | .idle => .idle
  | .input => .input 1 fun o _ => o.priv
  | .sum => .sum {0, 1, 2} (fun _ _ _ _ => 0) [] id true
  | .opened => .opened {0, 1, 2} ⟨[], []⟩ .fixed

/-- The piece of the mask is matched if the place is an input. Else the hidden stream is the rest. -/
def matching (P : G.Program) : G.Matching :=
  if P.Matched () then ⟨fun t _ => t G.plus, 0, 0, 0⟩ else ⟨0, fun t => t G.plus, 0, 0⟩

/-- The wire of the input, which holder 1 knows. -/
def inputWire : G.Wire res := wire (fun U t => if 1 ∈ U.1 then 0 else t) false fun e => e ()

variable {T : Finset (Fin 4)} {ρ : Role} {a : Option G.Address} {out : Bool → Option (G.Output res)}

theorem wire_none (p car k) (h : G.Hand) (e : G.Replies) : (prog T ρ.get a out).wire (wire p car k) none h e =
    ∑ U, p U (h.t U) + (if car then h.car () () else 0) + k e := by
  cases car <;> simp [Program.wire, wire, Points.at]

theorem last_eq : (prog T ρ.get a out).last = 1 := by simp [Program.last, Program.closing, Program.span, Program.height]

theorem not_linked : ¬ (prog T ρ.get a out).Linked := by simp [Program.Linked]

theorem row_eq (c o W v l) : (prog T ρ.get a out).row c o W v l = ⟨[], fun _ =>
    match c, l, ρ with
    | .odd _, .place _, .opened => -(prog T ρ.get a out).replies v ()
    | _, _, _ => 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p =>
    rcases c with _ | _ | r
    · cases ρ <;> rfl
    · cases ρ <;> try rfl
      simp [Program.row, Program.formRow, Program.linear, Program.masked, only]
    · exact r.elim
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked]; rfl, rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow]; rfl, rfl, r.elim]

theorem entries_eq (c o W v s) : (prog T ρ.get a out).entries c o W v s = [] := by simp [Program.entries, row_eq]

theorem sum_lines {Λ : Type} [AddCommMonoid Λ] (f : G.Line → Λ) (h : ∀ l, l ≠ .place () → f l = 0) :
    ((univ : Finset G.Line).toList.map f).sum = f (.place ()) := by
  rw [sum_map_toList, sum_eq_single _ (fun l _ => h l) (by simp)]

/-- The tested wires: the weighted row of the open place, and else zero. -/
theorem tested_eq (o W v i s) : (prog T ρ.get a out).tested (.odd ()) o W v i s =
    match i, ρ with
    | some none, .opened => -(((v.step 1).coins (.odd ())).1.1 () * (prog T ρ.get a out).replies v ())
    | _, _ => 0 := by
  rcases i with _ | _ | i
  · simp [Program.tested, not_linked]
  · simp only [Program.tested, Program.Folds, ne_eq, not_true, if_false, if_true, entries_eq, Program.batch, List.map_nil,
      List.sum_nil, zero_sub, neg_neg]
    rw [sum_lines _ fun l hl => by rw [row_eq]; cases l <;> simp at hl ⊢]
    rw [row_eq]
    cases ρ <;> simp [Program.omega]
  · simp [Program.tested, Program.Folds]

theorem hand_ext {h h' : G.Hand} (t : h.t = h'.t) (c : h.car = h'.car) (v : h.vals = h'.vals) : h = h' := by
  cases h; cases h'; cases t; cases c; cases v; congr; exact Subsingleton.elim _ _

theorem known_ext {t t' : G.Sets → Z} (k : known t = known t') (p : t G.plus = t' G.plus) : t = t' := funext fun U => by
  by_cases e : U = G.plus
  · rw [e, p]
  · simpa [known, e] using congrFun k U

theorem three : 2 * 1 + 1 ≤ #({0, 1, 2} : Finset (Fin 4)) := by decide

theorem shape (hT : {0, 1, 2} ⊆ T) (P : Name → G.Program)
    (ho : ∀ o u, out o = some u → (prog T ρ.get a out).Placed False u.wire ∧ ∀ j ∈ u.knows, (prog T ρ.get a out).Known j u.wire) :
    (prog T ρ.get a out).Shape (profile P) where
  preparers := ⟨hT, three⟩
  places p := by
    cases ρ <;> simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.span]
    exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ := ho
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by rw [if_neg (by simp [Program.Folds])]; exact .inl (entries_eq ..)

theorem separates : (prog T ρ.get a out).Separates := fun c W v _ b h l e => by
  by_cases k : l = .place ()
  · subst k
    rw [sum_eq_single (.place ()) (fun l _ k => by rw [row_eq]; cases l <;> simp [Row.value] at k ⊢)
      (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
    simpa using h
  · rw [row_eq]; cases l <;> simp [Row.value] at k ⊢

theorem sealed : (prog T ρ.get a out).Sealed := fun p => by cases ρ <;> trivial

/-- The rules hold if no place is matched. -/
theorem good_plain (hρ : ρ ≠ .input) (hT : {0, 1, 2} ⊆ T) (P : Name → G.Program)
    (ho : ∀ o u, out o = some u → (prog T ρ.get a out).Placed False u.wire ∧ ∀ j ∈ u.knows, (prog T ρ.get a out).Known j u.wire) :
    (prog T ρ.get a out).Good (matching (prog T ρ.get a out)) (profile P) := by
  have no : ¬ (prog T ρ.get a out).Matched () := by cases ρ <;> simp [Program.Matched] at hρ ⊢
  have same : ∀ h h', (matching (prog T ρ.get a out)).Alike h h' → h = h' := fun h h' k => by
    rw [matching, if_neg no] at k
    exact hand_ext (known_ext k.1 k.2.1) k.2.2.1 k.2.2.2
  refine ⟨shape hT P ho, separates, fun _ _ _ c => c.elim, fun t => ?_, fun _ _ _ _ _ _ _ _ k => absurd k no, ⟨fun h h' _ k => ?_,
    fun _ _ => sealed⟩, fun h h' x named r _ k _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · rw [matching, if_neg no]
    exact ⟨fun b k _ => by simpa [pick] using k, fun m => ⟨t G.plus, by simp [pick], fun p k => absurd k no⟩⟩
  · obtain rfl := same _ _ k
    refine ⟨fun x x' e e' p ⟨S, φ, k⟩ => ?_, fun e e' p S term ws cut k => ?_, by simp, by simp, by simp⟩
    · cases ρ <;> cases k
      simp [Program.truth, Program.form, Program.linear]
    · cases ρ <;> cases k
      simp [Program.summed, Program.linear]
  · obtain rfl := same _ _ k
    simp

theorem truth_input (h : G.Hand) (x e) : (prog T Role.input.get a out).truth h x e () =
    x 1 - ∑ U : G.Sets, if 1 ∈ U.1 then 0 else h.t U := by
  simp [Program.truth, Program.masked, Program.own, Points.at, without]

theorem run_input (h : G.Hand) (x named r) : (prog T Role.input.get a out).run h x named (r + 1) () =
    x 1 - ∑ U : G.Sets, if 1 ∈ U.1 then 0 else h.t U := by
  induction r with
  | zero =>
    have f : (prog T Role.input.get a out).Formed () := show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)) by decide
    simp only [Program.run, if_pos f, truth_input, if_true]
  | succ r ih =>
    have ne : ¬ (prog T Role.input.get a out).round () = r + 1 + 1 := show 1 ≠ r + 1 + 1 by omega
    rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
    exact if_neg ne

/-- The rules hold for the input, with no output or with its wire as output. -/
theorem good_input (hT : {0, 1, 2} ⊆ T) (P : Name → G.Program) (ho : ∀ o u, out o = some u → u.wire = inputWire ∧ u.knows ⊆ {1}) :
    (prog T Role.input.get a out).Good (matching (prog T Role.input.get a out)) (profile P) := by
  have yes : (prog T Role.input.get a out).Matched () := by simp [Program.Matched, plus_eq]
  rw [matching, if_pos yes]
  refine ⟨shape hT P fun o u k => ?_, separates, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k _ _ _ => ?_,
    ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · obtain ⟨e, s⟩ := ho o u k
    rw [e]
    refine ⟨⟨by simp [inputWire, wire], fun _ l => l.elim⟩, fun j hj => ⟨fun U t x e m => ?_, by simp [inputWire, wire]⟩⟩
    obtain rfl := mem_singleton.1 (s hj)
    exact if_pos m
  · exact ⟨fun b _ k => by simpa [pick] using k () yes, fun m => ⟨m (), rfl, fun _ _ => by simp [pick]⟩⟩
  · rw [truth_input, truth_input, sub_right_inj, ← add_sum_erase _ _ (mem_univ G.plus), ← add_sum_erase _ _ (mem_univ G.plus),
      sum_congr rfl fun U hU => show _ = if 1 ∈ U.1 then 0 else h'.t U by
        rw [show h.t U = h'.t U by simpa [known, ne_of_mem_erase hU] using congrFun k.1 U],
      add_left_inj, if_neg (by decide), if_neg (by decide)]
  · exact ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => (by cases k), fun _ _ _ _ _ _ _ k => (by cases k), fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ k => (by cases k), fun _ => rfl⟩
  · refine fun _ => ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases k), rfl⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ s o u k => ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' d
    rw [(ho o u k).1, inputWire, wire_none, wire_none]
    erw [run_input, run_input]
    simp

theorem profile_ok {P : Name → G.Program} (h : ∀ x, (P x).Good (matching (P x)) (profile P)) : (profile P).Ok matching where
  good x y e := by
    obtain rfl := Option.some.inj e
    refine ⟨h x, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
      (card_le_one.2 fun a ha b hb => ?_))⟩
    obtain ⟨_, _, -, rfl⟩ := (mem_filter.1 ha).2
    obtain ⟨_, _, -, rfl⟩ := (mem_filter.1 hb).2
    rfl
  two := show 2 ≤ 5 by decide
  used := singleton_nonempty _
  rowed := Subset.refl _

/-! ## Steps of a run -/

theorem fits {x : Name} {i : Fin 4} (hi : i ∈ T) (priv address t) :
    Request.Fits (G := G) ⟨prog T ρ.get none out, x.salt, fun _ _ => x.source⟩ i (some (x.salt i)) priv address t :=
  ⟨hi, rfl, trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩

theorem quiet {j l : Fin 4} : Quiet (G := G) s(j, l) ↔ j ≠ 0 ∧ l ≠ 0 := by simp [Quiet]

theorem join_mix (t : G.Table) (n) (j l : Fin 4) : (t.mix zero).join n j l = if j ≠ 0 ∧ l ≠ 0 then t.join n j l else 0 := by
  simp only [Table.mix]; exact if_congr quiet rfl rfl

theorem verdict_mix (t : G.Table) (g w) (j l : Fin 4) :
    (t.mix zero).verdict g w s(j, l) = if j ≠ 0 ∧ l ≠ 0 then t.verdict g w s(j, l) else 0 := by
  simp only [Table.mix]; exact if_congr quiet rfl rfl

/-- The reply at the place, after one round. -/
theorem replies_snoc (hρ : ρ ≠ .idle) (P : Name → G.Program) (rid : Dg) (e : Z) (m : G.Msg) (d)
    (hm : (profile P).read (prog T ρ.get a out) 1 e = some m) :
    (prog T ρ.get a out).replies (View.snoc ⟨rid, []⟩ ((prog T ρ.get a out).keep 1 m) d).seen () = e := by
  obtain rfl := Option.some.inj hm
  cases ρ <;> simp [Program.replies, Program.reply, Program.when, Program.keep, Program.target, View.snoc, View.seen, Seen.step,
    Spot.IsBundle] at hρ ⊢

/-- The lists of a round that a party owns: only the input of holder 1. -/
theorem owned {i : Fin 4} {x : G.Spot} {r : ℕ} (h : (prog T ρ.get a out).when x = r + 1) (o : (prog T ρ.get a out).owner x = some i) :
    ρ = .input ∧ i = 1 ∧ x = .prog () := by
  cases x with
  | prog p => cases ρ <;> simp [Program.owner] at o; exact ⟨rfl, o.symm, rfl⟩
  | nbit j t _ => exact t.2.elim0
  | note j t => exact t.2.elim0
  | kbit j t _ => exact t.2.elim0
  | part j i => exact i.elim0
  | _ => simp [Program.owner] at o

/-- Verdict tests the one ring. -/
theorem rings_eq {P : Name → G.Program} {Q : G.Program} (h : Q = prog T ρ.get a out) : (profile P).rings Q = {.odd ()} := by
  rw [h]; rfl

/-- The pads of Verdict toward a preparer, for the honest preparers 1 and 2, if the pads with holder 0 are zero. -/
theorem toward_eq {P : Name → G.Program} {L : G.Live} (hL : L.req.prog = prog T ρ.get a out) {t : G.Table} {w : Fin 4} (hw : w ≠ 3)
    (h0 : ∀ l, t.verdict L.view.now w s(l, 0) = 0) :
    L.toward (profile P) t w 1 (.odd ()) = L.req.prog.blinded (.odd ()) (some 1) (L.world t) L.view.seen (fun U => t.blind L.view.rid U w (.odd ())) +
      t.verdict L.view.now w s(1, 2) (.odd ()) ∧
    L.toward (profile P) t w 2 (.odd ()) = L.req.prog.blinded (.odd ()) (some 2) (L.world t) L.view.seen (fun U => t.blind L.view.rid U w (.odd ())) -
      t.verdict L.view.now w s(1, 2) (.odd ()) := by
  have e1 : L.req.prog.ends w 1 = {0, 2} := by rw [hL]; ext l; fin_cases w <;> fin_cases l <;> simp [Program.ends] at hw ⊢
  have e2 : L.req.prog.ends w 2 = {0, 1} := by rw [hL]; ext l; fin_cases w <;> fin_cases l <;> simp [Program.ends] at hw ⊢
  have p1 : (1 : Fin 4) ∈ L.req.prog.preparers := by rw [hL]; simp
  have p2 : (2 : Fin 4) ∈ L.req.prog.preparers := by rw [hL]; simp
  simp only [Live.toward, rings_eq hL, mem_singleton, if_true, e1, e2, if_pos p1, if_pos p2]
  rw [sum_pair (by decide), sum_pair (by decide), h0, h0, Sym2.eq_swap (a := 2)]
  simp [signed, sub_eq_add_neg]

theorem blinded_zero (hρ : ρ ≠ .opened) (o W v b) : (prog T ρ.get a out).blinded (.odd ()) o W v b = 0 := by
  have : ∀ i s, (prog T ρ.get a out).tested (.odd ()) o W v i s = 0 := fun i s => by
    rw [tested_eq]; cases ρ <;> rcases i with _ | _ | _ <;> simp at hρ ⊢
  simp [Program.blinded, this]

/-- An environment with at most 40 calls wins if its event is sure in the variant and never comes in a use. -/
theorem wins {P : Name → G.Program} {eng : Engine G} {A : Prog G.Call (Call.Ans G) Prop}
    (good : ∀ x, (P x).Good (matching (P x)) (profile P)) (unlinked : ∀ x, ¬ (P x).Linked) (calls : A.Calls (fun _ => true) 40)
    (real : ∀ t, Runs eng A (begin t) (fun _ => none) fun a _ _ => a)
    (ideal : ∀ t, Always (profile P) matching A (first t, fun _ => none) fun a _ => ¬ a) : Wins (profile P) matching eng A where
  setting := ok
  profile := profile_ok good
  unlinked x y e := by obtain rfl := Option.some.inj e; exact unlinked x
  small := ⟨⟨40, 40, 40, 40, 40⟩, q, by refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl, by decide,
    fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, by
      simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
      rw [show residues (G.ring (.odd ())).Λ = q from residues_Z]
      norm_num⟩
  real := sure real
  ideal := never ideal

end SeedEngine.Witness.Small
