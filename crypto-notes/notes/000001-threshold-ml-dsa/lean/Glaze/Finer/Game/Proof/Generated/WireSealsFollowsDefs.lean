import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsSim
import Glaze.Finer.Game.Proof.Generated.WireSealsUnfoldsStep
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsDefs` for cells of 11 bits and more signers.
/-! # The game and the desk on one table: both sides written out, and the relation of their states -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ) {α : Type}

/-! ## The desk's calls at level 0 -/
def six (y : Ora₆ Γ.ρ) : On₆ Γ y.Ans := call (R := Hashes₆ Γ) (.inr y)
def linkAt (v : Entries Γ.ρ) (a b : Party Γ.ρ) (lo hi : Shared32) : On₆ Γ B32 := six (.link v a b lo hi)
def padAt (κ : B32) (U : PieceSet Γ.ρ) : On₆ Γ B32 := six (.pad κ U)
def maskAt (κ : B32) (v : Entries Γ.ρ) (a b : Party Γ.ρ) : On₆ Γ Part := six (.mask κ v a b)
def keyOf (x : Name Γ) (s : Shared32) : On₆ Γ B32 := linkAt x.1 x.2.1 x.2.2
  (if x.2.2 ∈ C then s else got C z x.2.2 ((x.1 x.2.1).tag.1 x.2.2)) (if x.2.1 ∈ C then s else got C z x.2.1 ((x.1 x.2.2).tag.1 x.2.1))
def tr : (y : Chan Γ) → On₆ Γ y.Ans
  | .hash y => call (R := Hashes₆ Γ) (.inl y)
  | .pub y => six y
  | .key x s => if x.2.1 ∉ C ∧ x.2.2 ∉ C then pure 0 else keyOf C z x s
  | .hid x (some U) => if x.2.1 ∈ C ∨ x.2.2 ∈ C then pure 0 else do padAt (← keyOf C z x 0) U
  | .hid x none => if x.2.1 ∈ C ∨ x.2.2 ∈ C then pure 0 else do maskAt (← keyOf C z x 0) x.1 x.2.1 x.2.2
theorem via_ask (y : Chan Γ) : (ask y).via (tr C z) = tr C z y := via_call ..
theorem tr_noDraw (y : Chan Γ) : NoDraw (tr C z y) := by
  rcases y with y | y | ⟨x, s⟩ | ⟨x, _ | U⟩ <;> simp only [tr] <;> first | exact noDraw_call _ | split_ifs <;>
    first | trivial | exact noDraw_call _ | exact noDraw_bind (noDraw_call _) fun _ => noDraw_call _
theorem noDraw_via {p : OnChan Γ α} (h : NoDraw p) : NoDraw (p.via (tr C z)) := by
  induction p with
  | ret => trivial
  | draw => exact h
  | ask y k ih => exact noDraw_bind (tr_noDraw C z y) fun v => ih v (h v)
theorem via_across {Q Q' ι : Type} {R : Q → Type} {R' : Q' → Type} [Fintype ι] (h : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R α) :
    (across f).via h = across fun x => (f x).via h := by simp only [across, via_map, via_each]
theorem via_closed (p : Prog Empty Nil α) : (closed p : OnChan Γ α).via (tr C z) = closed p := Gyre.Links.via_closed ..
def hosted (y : Hash₅ Γ ⊕ Ask₅ Γ) (d : Desk π test) : On₆ Γ (Two (Hashes₅ Γ) Ask₅.Ans y × Desk π test) := (hosting C 0 z i y d).via (tr C z)
/-- The desk after a step in the inner game. -/
def after (x : Command (types₅ Γ) ⊕ In₅ Γ) (d : Desk π test) (r : Stepped Γ test × Desk π test) : Desk π test :=
  { r.2 with game := ⟨d.game.log.add (.step i run x r.1.1.1 r.1.1.2), update d.game.state i r.1.2, r.2.board⟩ }
theorem play_via (x) (d : Desk π test) : (play C n Qr 0 z i run x d).via (tr C z) =
    (fun r => (some r.1.1, after i run x d r)) <$> (step₅ test i run x (d.game.state i)).serve (hosted C z i) d := by
  rw [play, if_pos (by omega), via_map, via_serve]; rfl
/-- What the desk does after such a step. -/
def finishing (x : Command (types₅ Γ) ⊕ In₅ Γ) (t : Trail Γ.ρ) (d : Desk π test) (r : Stepped Γ test × Desk π test) : On₆ Γ (Reply₆ π × Desk π test) :=
  let d := after i run x d r; let notes := r.1.1.2
  match r.1.1.1 with
  | .signed a => (fun s => (((.signed a, s), notes), { d with view := update d.view (i, run) (some (a.elim (·.1) fun _ => t, a.getRight?)) })) <$>
      closed (π.sig.sign (z.id i).2 (π.text (i, a)))
  | .inner y => pure (((.inner y, none), notes), d)
  | .loaded a => pure (((.loaded a, none), notes), { d with view := update d.view (i, run) none, register.live := insert a d.register.live })
  | .quiet => pure (((.quiet, none), notes), if x matches .inl (.keygen ..) | .inr (.next _) | .inr (.seal _) | .inr .last then
      { d with view := update d.view (i, run) none } else d)
theorem acting_via (x t) (d : Desk π test) : (acting C n Qr 0 z i run x t d).via (tr C z) =
    (step₅ test i run x (d.game.state i)).serve (hosted C z i) d >>= finishing z i run x t d := by
  unfold acting
  rw [via_bind, play_via, bind_map_left]
  refine bind_congr fun r => ?_
  rcases r with ⟨⟨⟨y, m⟩, s⟩, d'⟩
  cases y <;> first | rfl | (simp only [finishing, Option.getD_some, via_bind, via_closed, via_pure, map_eq_pure_bind])
theorem hosted_hash (y) (d : Desk π test) : hosted C z i (.inl y) d = (·, d) <$> call (R := Hashes₆ Γ) (.inl y) := by
  rw [hosted, hosting, via_map]; exact congrArg _ (via_ask C z (.hash y))
theorem hosted_checks (a) (d : Desk π test) : (checks a).serve (hosted C z i) d = pure (fun l => a l ∈ d.board.signed l, d) := by
  have := congrArg (Prog.via (tr C z)) (serve_checks_hosting C 0 z i a d)
  rwa [via_serve] at this
theorem hosted_read (v U) (d : Desk π test) : hosted C z i (.inr (.read v U)) d = pure (d.board.mail (v, U, i), d) := rfl
theorem hosted_coins (x y) (d : Desk π test) (h : d.board.Certified x) : hosted C z i (.inr (.coins x y)) d =
    (fun r => (r.1, d.setBoard { d.board with coins := update d.board.coins x r.2 })) <$> sample (ideal₂ (· ∈ C) (some i) y.1 (d.board.coins x)) := by
  simp only [hosted, hosting, Desk.ideal, board, if_pos h, via_map, via_sample, Functor.map_map]
/-- The board with a signature of `i`. -/
def signing (a : Item Γ.ρ) (d : Desk π test) : Desk π test := d.setBoard { d.board with signed := update d.board.signed i (insert a (d.board.signed i)) }
theorem hosted_closing (s a r c) (d : Desk π test) : (closing test run s (some (a, r), c)).serve (hosted C z i) d =
    pure (ended test run s (.signed a) (some r) c, signing i a d) := by
  simp only [closing, Option.elim_some, serve_map, ask₅, serve_call]; rfl

/-! ## The real side -/
abbrev Under (π : Suite Γ.ρ) := Wire π × Register π × List (Party Γ.ρ × Bytes)
def linkKey (v : Entries Γ.ρ) (l : Party Γ.ρ) (w : Wire π) : On₆ Γ B32 :=
  if i < l then linkAt v i l (w.sent l) (w.got l) else linkAt v l i (w.got l) (w.sent l)
def verdict (keys : Party Γ.ρ → π.sig.PK × π.kem.EK) (sigs : Party Γ.ρ → Option π.sig.Sig) (b : List (Party Γ.ρ × Bytes)) (l : Party Γ.ρ) (x : Item Γ.ρ) : Prop :=
  ∃ s ∈ sigs l, if l ∈ C then π.checks (keys l).1 (π.text (l, x)) s else π.checks (z.id l).1 (π.text (l, x)) s ∧ (l, π.text (l, x)) ∈ b
variable (keys : Party Γ.ρ → π.sig.PK × π.kem.EK) (es : Entries Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig)
/-- `answering` over `lower`. -/
def below : (y : Hash₅ Γ ⊕ Ask₅ Γ) → Under π → On₆ Γ (Two (Hashes₅ Γ) Ask₅.Ans y × Under π)
  | .inl y, u => (·, u) <$> call (R := Hashes₆ Γ) (.inl y)
  | .inr (.sign x), u => (fun s => ((), { u.1 with sig := s }, u.2.1, (i, π.text (i, x)) :: u.2.2)) <$> closed (π.sig.sign (z.id i).2 (π.text (i, x)))
  | .inr (.check l x), u => pure (verdict C z keys sigs u.2.2 l x, u)
  | .inr (.send v U l s), u => if l = i then pure ((), { u.1 with kept := update u.1.kept U s }, u.2) else
      (fun p => ((), { u.1 with sealed := update u.1.sealed (U, l) (s + p) }, u.2)) <$> do padAt (← linkKey i v l u.1) U
  | .inr (.read v U), u => (anyOf (Deals · U)).elim (pure (none, u)) fun l => if l = i then pure (some (u.1.kept U), u) else
      (fun p => (some ((es l).tag.2 (U, i) - p), u)) <$> do padAt (← linkKey i v l u.1) U
  | .inr (.mask v l), u => (·, u) <$> do maskAt (← linkKey i v l u.1) v (min i l) (max i l)
  | .inr (.coins x y), u => (fun r => (r.1, u.1, r.2, u.2.2)) <$> register (· ∈ C) (some i) (.coins x y) u.2.1
theorem serve_below (p : Calls₅ Γ α) (w : Wire π) (s) : (p.serve (answering i keys es sigs) w).serve (lower C z i) s =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (below C z i keys es sigs) (w, s) := by
  rw [serve_serve_pair]
  refine congrArg (_ <$> Prog.serve · p _) (funext₂ fun y u => ?_)
  have o (y) (s) : (ora₆ (π := π) y).serve (lower C z i) s = (·, s) <$> call y := serve_call ..
  rcases y with y | x
  · simp [answering, below, o]
  · cases x with
    | sign x => simp [answering, below, crypt, lower]
    | check l x =>
      simp only [answering, below, verdict]
      cases sigs l <;> simp [crypt, lower]
    | send v U l s => simp only [answering, below, linkKey]; split_ifs <;> simp [o, six, linkAt, padAt, maskAt]
    | read v U =>
      simp only [answering, below, linkKey]
      cases anyOf (Deals · U) with
      | none => rfl
      | some l => simp only [Option.elim_some]; split_ifs <;> simp [o, six, linkAt, padAt, maskAt]
    | mask v l => simp only [answering, below, linkKey]; split_ifs <;> simp [o, six, linkAt, padAt, maskAt]
    | coins x y => simp [answering, below, ask₆, lower]
theorem below_checks (a) (u : Under π) : (checks a).serve (below C z i keys es sigs) u = pure (fun l => verdict C z keys sigs u.2.2 l (a l), u) := by
  rw [checks, serve_each_still (g := fun l => pure (verdict C z keys sigs u.2.2 l (a l))) fun l => serve_call .., each_pure]; rfl
theorem below_closing (s a r c) (u : Under π) : (closing test run s (some (a, r), c)).serve (below C z i keys es sigs) u =
    (fun g => (ended test run s (.signed a) (some r) c, { u.1 with sig := g }, u.2.1, (i, π.text (i, a)) :: u.2.2)) <$>
      closed (π.sig.sign (z.id i).2 (π.text (i, a))) := by
  simp only [closing, Option.elim_some, serve_map, ask₅, serve_call, below, Functor.map_map]
/-- A step of `scheme₅` inside a step on the wire. -/
def inner (x : Command (types₅ Γ) ⊕ In₅ Γ) (s : (scheme₅ Γ test).State) (u : Under π) : On₆ Γ (Stepped Γ test × Under π) :=
  (step₅ test i run x s).serve (below C z i keys es sigs) ({ u.1 with sig := none }, u.2)
abbrev Outcome (π : Suite Γ.ρ) (test : Pair → Prop) := (Reply₆ π × Inner₆ π test) × Register π × List (Party Γ.ρ × Bytes)
def out (s : Inner₆ π test) (k : ℕ) (r : Stepped Γ test × Under π) : Outcome π test :=
  ((((r.1.1.1, r.2.1.sig), r.1.1.2), r.1.2, update s.2.1 run r.2.1, k), r.2.2)
/-- `wired` over `lower`, once the description is fixed. -/
def wiredOn (x : Command (types₅ Γ) ⊕ In₆ π) (s : Inner₆ π test) (g : Register π) (b : List (Party Γ.ρ × Bytes)) : On₆ Γ (Outcome π test) :=
  let keys := g.keys
  match x with
  | .inl (.keygen c a) =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then do
      let e ← each _ fun l => if l = i then pure ([], 0) else if h : l ∉ C ∧ s.2.2 < R₀ then
        let y := z.link (⟨_, h.2⟩, i, l); pure (π.toBytes y.1, (z.listed C True l y.1).getD y.2) else Prod.map π.toBytes id <$> closed (π.kem.encaps (keys l).2)
      out run s (s.2.2 + 1) <$> inner C z i run keys (fun _ => {}) (fun _ => none) (.inl (.keygen c (a.1, (e · |>.1), 0))) s.1 ({ sent := (e · |>.2) }, g, b)
    else pure ((((.quiet, none), []), s), g, b)
  | .inl t => out run s s.2.2 <$> inner C z i run keys (fun _ => {}) (fun _ => none) (.inl t) s.1 (s.2.1 run, g, b)
  | .inr (.next es sigs) => do
    let w := s.2.1 run
    let got := if ∃ r ∈ (s.1.1 run).1, r.trail = [] then fun l => if l = i then 0 else got C z i ((es l).tag.1 i) else w.got
    let r ← inner C z i run keys es sigs (.inr (.next es)) s.1 ({ w with got }, g, b)
    out run s s.2.2 <$> if ∃ y ∈ (r.1.2.1 run).1, y.dealt then inner C z i run keys es sigs (.inr (.seal (fun _ => [], r.2.1.sealed))) r.1.2 r.2 else pure r
  | .inr (.last sigs) => (fun r => out run s s.2.2 (r.1, r.2.1, match r.1.1.1 with
      | .loaded y => { r.2.2.1 with live := insert y r.2.2.1.live } | _ => r.2.2.1, r.2.2.2)) <$>
      inner C z i run keys (fun _ => {}) sigs (.inr .last) s.1 (s.2.1 run, g, b)
  | .inr (.session y x) => out run s s.2.2 <$> inner C z i run keys (fun _ => {}) (fun _ => none) (.inr (.session y x)) s.1 (s.2.1 run, g, b)
/-- `wired` after the description. -/
def wiredCode (x : Command (types₅ Γ) ⊕ In₆ π) (s : Inner₆ π test) : Code₆ π (Reply₆ π × Inner₆ π test) :=
  let inner (es sigs y z) (w : Wire π) := (step₅ test i run y z).serve (answering i keys es sigs) { w with sig := none }
  let out (k : ℕ) (r : Stepped Γ test × Wire π) := (((r.1.1.1, r.2.sig), r.1.1.2), r.1.2, update s.2.1 run r.2, k)
  match x with
  | .inl (.keygen c a) =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then do
      let e ← each _ fun l => if l = i then pure ([], 0) else Prod.map π.toBytes id <$> crypt (.encaps s.2.2 l (keys l).2)
      out (s.2.2 + 1) <$> inner (fun _ => {}) (fun _ => none) (.inl (.keygen c (a.1, (e · |>.1), 0))) s.1 { sent := (e · |>.2) }
    else pure (((.quiet, none), []), s)
  | .inl t => out s.2.2 <$> inner (fun _ => {}) (fun _ => none) (.inl t) s.1 (s.2.1 run)
  | .inr (.next es sigs) => do
    let w := s.2.1 run
    let got ← if ∃ r ∈ (s.1.1 run).1, r.trail = [] then each _ fun l => if l = i then pure 0 else crypt (.decaps (π.ofBytes ((es l).tag.1 i))) else pure w.got
    let r ← inner es sigs (.inr (.next es)) s.1 { w with got }
    out s.2.2 <$> if ∃ y ∈ (r.1.2.1 run).1, y.dealt then inner es sigs (.inr (.seal (fun _ => [], r.2.sealed))) r.1.2 r.2 else pure r
  | .inr (.last sigs) => do
    let r ← inner (fun _ => {}) sigs (.inr .last) s.1 (s.2.1 run)
    match r.1.1.1 with | .loaded y => ask₆ (.live y) | _ => pure ()
    pure (out s.2.2 r)
  | .inr (.session y z) => out s.2.2 <$> inner (fun _ => {}) (fun _ => none) (.inr (.session y z)) s.1 (s.2.1 run)
theorem wired_code (x) (s : Inner₆ π test) : wired test i run x s = ask₆ .describe >>= fun keys => wiredCode i run keys x s := by
  rcases x with t | ⟨es, sigs⟩ | sigs | ⟨y, x⟩
  · cases t <;> rfl
  · rfl
  · refine bind_congr fun keys => bind_congr fun r => ?_
    rcases r with ⟨⟨⟨y, m⟩, s⟩, u⟩
    cases y <;> rfl
  · rfl
theorem wired_eq (hi : i ∉ C) (x) (s : Inner₆ π test) (g : Register π) (b) :
    (wired test i run x s).serve (lower C z i) (g, b) = wiredOn C z i run x s { g with fixed := True } b := by
  have d : (ask₆ (π := π) .describe).serve (lower C z i) (g, b) = pure (g.keys, { g with fixed := True }, b) := by
    simp [ask₆, lower, register, hi]
  have inn (keys es sigs x) (st : (scheme₅ Γ test).State) (w : Wire π) (s) :
      ((step₅ test i run x st).serve (answering i keys es sigs) { w with sig := none }).serve (lower C z i) s =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> inner C z i run keys es sigs x st (w, s) := serve_below ..
  rw [wired_code, serve_seq, d, pure_bind]
  show (wiredCode i run ({ g with fixed := True } : Register π).keys x s).serve (lower C z i) ({ g with fixed := True }, b) = _
  generalize ({ g with fixed := True } : Register π) = g
  rcases x with t | ⟨es, sigs⟩ | sigs | ⟨y, x⟩
  · cases t <;> simp only [wiredCode, wiredOn, serve_map, inn, Functor.map_map] <;> first | rfl | skip
    split_ifs
    · rw [serve_seq, serve_each_still, bind_map_left]
      · refine bind_congr fun e => ?_
        rw [serve_map, inn _ _ _ _ _ { sent := (e · |>.2) }, Functor.map_map]; rfl
      · intro l
        split_ifs with h h' <;> simp [crypt, lower, *]
    · rfl
  · simp only [wiredCode, wiredOn]
    have fin (got) : (do
        let r ← (step₅ test i run (.inr (.next es)) s.1).serve (answering i g.keys es sigs) { ({ s.2.1 run with got } : Wire π) with sig := none }
        (fun r : Stepped Γ test × Wire π => (((r.1.1.1, r.2.sig), r.1.1.2), r.1.2, update s.2.1 run r.2, s.2.2)) <$>
          if ∃ y ∈ (r.1.2.1 run).1, y.dealt then (step₅ test i run (.inr (.seal (fun _ => [], r.2.sealed))) r.1.2).serve
            (answering i g.keys es sigs) { r.2 with sig := none } else pure r : Code₆ π _).serve (lower C z i) (g, b) = (do
        let r ← inner C z i run g.keys es sigs (.inr (.next es)) s.1 ({ s.2.1 run with got }, g, b)
        out run s s.2.2 <$> if ∃ y ∈ (r.1.2.1 run).1, y.dealt then
          inner C z i run g.keys es sigs (.inr (.seal (fun _ => [], r.2.1.sealed))) r.1.2 r.2 else pure r) := by
      rw [serve_seq, inn _ _ _ _ _ { s.2.1 run with got }, bind_map_left]
      refine bind_congr fun r => ?_
      split_ifs <;> simp only [serve_map, inn, Functor.map_map, serve_pure, map_pure] <;> rfl
    split_ifs
    · rw [serve_seq, serve_each_still (g := fun l => pure (if l = i then 0 else got C z i ((es l).tag.1 i))), each_pure, map_pure, pure_bind]
      · exact fin fun l => if l = i then 0 else got C z i ((es l).tag.1 i)
      · intro l
        split_ifs
        · rfl
        · exact serve_call ..
    · exact fin _
  · simp only [wiredCode, wiredOn, serve_seq, inn, bind_map_left, map_eq_pure_bind (x := inner ..)]
    refine bind_congr fun r => ?_
    rcases r with ⟨⟨⟨y, m⟩, s⟩, u⟩
    cases y <;> first | rfl | (simp [ask₆, lower, register, hi, out]; rfl)
  · simp only [wiredCode, wiredOn, serve_map, inn, Functor.map_map]; rfl

/-! ## Keys of pairs -/
theorem key_mixed {v l s} {w : Wire π} (hi : i ∉ C) (hl : l ∈ C) (a : w.sent l = s) (b : w.got l = got C z i ((v l).tag.1 i)) :
    linkKey i v l w = tr C z (.key (named v i l) s) := by
  have ne : i ≠ l := fun e => hi (e ▸ hl)
  rcases lt_or_gt_of_ne ne with h | h
  · simp [linkKey, tr, keyOf, named, h, h.le, hi, hl, a, b]
  · simp [linkKey, tr, keyOf, named, h.le, not_lt.2 h.le, hi, hl, a, b]
theorem key_honest {v l} {w : Wire π} (hi : i ∉ C) (hl : l ∉ C) (ne : l ≠ i) (a : w.sent l = got C z l ((v i).tag.1 l)) (b : w.got l = got C z i ((v l).tag.1 i)) :
    linkKey i v l w = keyOf C z (named v i l) 0 := by
  rcases lt_or_gt_of_ne ne with h | h
  · simp [linkKey, keyOf, named, h.le, not_lt.2 h.le, hi, hl, a, b]
  · simp [linkKey, keyOf, named, h, h.le, hi, hl, a, b]
theorem named_honest {v l} (hi : i ∉ C) (hl : l ∉ C) : ¬ ((named v i l).2.1 ∈ C ∨ (named v i l).2.2 ∈ C) := by
  rcases le_total i l with h | h <;> simp [named, h, hi, hl]
theorem tr_pad {v l} (hi : i ∉ C) (hl : l ∉ C) (U) : tr C z (.hid (named v i l) (some U)) = (do padAt (← keyOf C z (named v i l) 0) U) :=
  if_neg (named_honest C i hi hl)
theorem tr_mask {v l} (hi : i ∉ C) (hl : l ∉ C) : tr C z (.hid (named v i l) none) = (do maskAt (← keyOf C z (named v i l) 0) v (min i l) (max i l)) :=
  if_neg (named_honest C i hi hl)
theorem deals_unique {ρ : Row} {a b : Party ρ} {U : PieceSet ρ} (h : Deals a U) (h' : Deals b U) : a = b := WithTop.coe_injective (h.symm.trans h')
theorem anyOf_deals {ρ : Row} {a : Party ρ} {U : PieceSet ρ} (h : Deals a U) : anyOf (Deals · U) = some a := by
  have e : ∃ a, Deals a U := ⟨a, h⟩
  rw [anyOf, dif_pos e, deals_unique e.choose_spec h]
theorem deals_exists {ρ : Row} {a : Party ρ} {U : PieceSet ρ} (h : a ∉ U.1) : ∃ l, Deals l U := by
  obtain ⟨l, e⟩ := Finset.min_of_mem (mem_compl.2 h); exact ⟨l, e⟩
theorem Deals.notMem {ρ : Row} {a : Party ρ} {U : PieceSet ρ} (h : Deals a U) : a ∉ U.1 := mem_compl.1 (Finset.mem_of_min h)

/-! ## The relation -/
/-- The channels of a run with the public state `r` and the first message `y`. -/
structure Wires (d : Desk π test) (r : Run Γ.ρ) (y : Body Γ.ρ × (Party Γ.ρ → Shared32)) (w : Wire π) : Prop where
  mixed : ∀ l ∈ C, w.sent l = y.2 l
  sent : ∀ l ∉ C, l ≠ i → w.sent l = got C z l (y.1.tag.1 l)
  sealed : r.trail = [] → w.sealed = 0
  got : r.trail ≠ [] → ∀ l ≠ i, w.got l = got C z i ((r.trail.step 1 l).tag.1 i)
  kept : r.trail.length = 1 → ∀ U, Deals i U → d.board.mail (r.trail.step 1, U, i) = some (w.kept U)
structure Tied (st : Party Γ.ρ → Inner₆ π test) (g : Register π) (b : List (Party Γ.ρ × Bytes)) (d : Desk π test) : Prop where
  state : ∀ i ∉ C, (st i).1 = d.game.state i
  count : ∀ i ∉ C, (st i).2.2 = d.count i
  keys : g.keys = d.register.keys
  fixed : g.fixed = d.register.fixed
  live : g.live = d.register.live
  coins : g.coins = d.board.coins
  signed : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b ↔ x ∈ d.board.signed l
  wires : ∀ i ∉ C, ∀ run, ∀ r ∈ d.runOf i run, ∀ y ∈ d.first (i, run), Wires C z i d r y ((st i).2.1 run)
variable {C z i run} {st : Party Γ.ρ → Inner₆ π test} {g g' : Register π} {b b' : List (Party Γ.ρ × Bytes)} {d d' : Desk π test}
/-- The relation after a step of party `i` in the run `run`. -/
theorem Tied.step (h : Tied C z st g b d) {s : Inner₆ π test} (state : d'.game.state = update d.game.state i s.1)
    (runs : ∀ run' ≠ run, (s.1.1 run').1 = ((st i).1.1 run').1 ∧ s.2.1 run' = (st i).2.1 run') (hi : i ∉ C)
    (count : d'.count = update d.count i s.2.2) (keys : g'.keys = d'.register.keys) (fixed : g'.fixed = d'.register.fixed) (live : g'.live = d'.register.live)
    (coins : g'.coins = d'.board.coins) (signed : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b' ↔ x ∈ d'.board.signed l)
    (first : ∀ p ≠ (i, run), d'.first p = d.first p)
    (mail : ∀ j ∉ C, ∀ run', (j, run') ≠ (i, run) → ∀ r ∈ d.runOf j run', r.trail.length = 1 → ∀ U, Deals j U →
      d'.board.mail (r.trail.step 1, U, j) = d.board.mail (r.trail.step 1, U, j))
    (own : ∀ r ∈ (s.1.1 run).1, ∀ y ∈ d'.first (i, run), Wires C z i d' r y (s.2.1 run)) : Tied C z (update st i s) g' b' d' := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, keys, fixed, live, coins, signed, fun j hj run' r hr y hy => ?_⟩
  · by_cases e : j = i
    · subst e; simp [state]
    · simp [state, update_of_ne e, h.state j hj]
  · by_cases e : j = i
    · subst e; simp [count]
    · simp [count, update_of_ne e, h.count j hj]
  · by_cases e : (j, run') = (i, run)
    · cases e; rw [update_self]; refine own r ?_ y hy; simpa [Desk.runOf, state] using hr
    · have a : r ∈ d.runOf j run' ∧ (update st i s j).2.1 run' = (st j).2.1 run' := by
        by_cases q : j = i
        · subst q
          have := runs run' fun x => e (x ▸ rfl)
          rw [update_self, this.2]; refine ⟨?_, rfl⟩
          rw [Desk.runOf, ← h.state j hj, ← this.1]; simpa [Desk.runOf, state] using hr
        · rw [update_of_ne q]; exact ⟨by simpa [Desk.runOf, state, update_of_ne q] using hr, rfl⟩
      have w := h.wires j hj run' r a.1 y (first _ e ▸ hy)
      rw [a.2]; exact ⟨w.mixed, w.sent, w.sealed, w.got, fun l U u => (mail j hj run' e r a.1 l U u).trans (w.kept l U u)⟩
/-- A signature of `i` enters both lists. -/
theorem signed_cons (h : ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ b ↔ x ∈ d.board.signed l) (a) :
    ∀ l ∉ C, ∀ x, (l, π.text (l, x)) ∈ (i, π.text (i, a)) :: b ↔ x ∈ (signing i a d).board.signed l := fun l hl x => by
  show _ ↔ x ∈ update d.board.signed i (insert a (d.board.signed i)) l
  by_cases e : l = i
  · subst e; simp [h l hl, π.text_inj.eq_iff]
  · simp [update_of_ne e, h l hl, e]
/-- All checks pass on the wire if the signatures verify and the board holds the items, once those of corrupt parties entered. -/
theorem verdict_iff (h : Tied C z st g b d) (s : Sane C z d) (sigs a) : (∀ l, verdict C z g.keys sigs b l (a l)) ↔
    (∀ l, ∃ s ∈ sigs l, π.checks (d.register.keys l).1 (π.text (l, a l)) s) ∧ ∀ l, a l ∈ (d.enter C a).board.signed l := by
  rw [← forall_and]; refine forall_congr' fun l => ?_
  show _ ↔ _ ∧ a l ∈ (if l ∈ C then insert (a l) (d.board.signed l) else d.board.signed l)
  by_cases e : l ∈ C
  · simp [verdict, e, h.keys]
  · simp only [verdict, e, if_false, s.keys l e, h.signed l e, Stock.public]; tauto
variable (C z)
/-- The claim for one step: the desk gives the same reply, and the states stay related or a first message clashes. -/
def Step (P : Desk π test → Party Γ.ρ → ℕ → Command (types₅ Γ) ⊕ In₆ π → Prop) : Prop :=
  ∀ (st : Party Γ.ρ → Inner₆ π test) g b (d : Desk π test) i run x T, P d i run x → Sane C z d → ¬ d.clash → Admits C test n Qr R₀ d.log i run x →
    Tied C z st g b d → Sim laws₆ T (fun (a : Outcome π test) r => a.1.1 = r.1 ∧ (r.2.clash ∨ Tied C z (update st i a.1.2) a.2.1 a.2.2 r.2))
      (wiredOn C z i run x (st i) { g with fixed := True } b) ((working C n Qr 0 z i run x d).via (tr C z))
/-- The same claim for all settings. -/
def Steps (P : ∀ {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop}, Desk π test → Party Γ.ρ → ℕ → Command (types₅ Γ) ⊕ In₆ π → Prop) : Prop :=
  ∀ (Γ : Setting) (π : Suite Γ.ρ) R₀ C test n Qr (z : Stock π R₀), Step (test := test) C n Qr z P
def StepOne : Prop := Steps fun _ _ _ x => ∃ c a, x = .inl (.keygen c a)
def StepTwo : Prop := Steps fun d i run x => ∃ es sigs o, x = .inr (.next es sigs) ∧ d.view (i, run) = some ([], o)
def StepThree : Prop := Steps fun d i run x => ∃ es sigs t o, x = .inr (.next es sigs) ∧ d.view (i, run) = some (t, o) ∧ t.length = 1
def StepLater : Prop := Steps fun d i run x => ∃ es sigs, x = .inr (.next es sigs) ∧ ∀ t o, d.view (i, run) = some (t, o) → 2 ≤ t.length
def StepOther : Prop := Steps fun _ _ _ x => (∃ t, x = .inl t ∧ ∀ c a, t ≠ .keygen c a) ∨ (∃ a y, x = .inr (.session a y)) ∨ ∃ sigs, x = .inr (.last sigs)

end Glaze.Game.Generated.Seal.Follow
