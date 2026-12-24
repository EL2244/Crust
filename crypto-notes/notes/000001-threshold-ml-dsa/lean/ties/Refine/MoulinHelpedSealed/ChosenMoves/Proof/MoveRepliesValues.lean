import Refine.MoulinHelpedSealed.ChosenMoves.Proof.KeyDefs
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveDefs
import Refine.MoulinHelpedSealed.Proof.RepliesRead
/-! # Resharing: values at numbers -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock dealing locking moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinHelped.Sessions (Memory Mac pairOf)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
open Refine.HelpedLayer (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {R : Finset (Party G)} {h : Option (Handle G)} {i j : Party G} {β : Type}
theorem number_eq (t : MoulinHelped.Task G) (j : Party G) : number t.receivers j = t.number j := by unfold number Task.number; split <;> omega
theorem number_le (hG : G.Ok) (R : Finset (Party G)) (j : Party G) : number R j ≤ 256 := by have := hG.1 j; unfold number; split <;> omega
theorem gOf_fn {w} (u : label w ≠ label "tie") (parts) : M.X.gOf w parts = M.X.fn (xofIn w parts) := dif_neg fun v => u v.1
theorem spot_of {x : Spot G} {f} (u : input M.pk x = some f) : M.spot x = cutSpot x (bytesOf f (M.X.fn f)) := by
  have e : value M.pk x = (input M.pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> Making.fn f := by
    cases x with
    | keyed k w => cases w <;> first | rfl | cases u
    | _ => first | rfl | cases u
  rw [Machine.spot, e, u]; rfl
theorem brief {y : List Bytes} (u : ∀ p ∈ y, p.length < 2 ^ 64) (v : y.length < 2 ^ 64 := by simp) : Brief y := ⟨v, u⟩
theorem spot_rid {parts} {row : List Dig} (u : ∀ p ∈ parts, p.length < 2 ^ 64) (hs : parts.getLast? = some (text "sealed")) (hn : parts.length + row.length < 2 ^ 64) :
    M.spot (.hash (.rid parts row)) = M.X.hashOf "rid" (parts ++ row.map List.ofFn) :=
  (spot_of (x := .hash (.rid parts row)) (if_pos ⟨brief (fun p m => (List.mem_append.1 m).elim (u p) fun m => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp) (by simpa using hn), hs⟩)).trans (Fixed.nth_self _)
theorem spot_view {th c} {row : List Dig} (u : c.length < 2 ^ 64) (v : row.length < 2 ^ 32) :
    M.spot (.hash (.view th c row)) = M.X.hashOf "view" [List.ofFn th, c, row.flatMap List.ofFn] := by
  refine (spot_of (x := .hash (.view th c row)) (if_pos (brief fun p m => ?_))).trans (Fixed.nth_self _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact u
  · rw [Fixed.flat_len]; omega
theorem spot_part {y : Bytes} (u : y.length < 2 ^ 64) : M.spot (.hash (.part y)) = first 64 (M.X.gOf "private" [y]) := by
  rw [gOf_fn (by decide)]; exact spot_of (x := .hash (.part y)) (if_pos (brief (by simpa using u)))
theorem marks_two (hG : G.Ok) (pr : Proper h R i j) (hR : R ≠ ∅) : inParts (marks h R i j) = some (le 2 (number R i), le 2 (number R j)) := by
  have := number_le hG R i; have := number_le hG R j
  simp only [marks, if_pos pr, if_neg hR, inParts]
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
theorem nums_two (hG : G.Ok) (pr : Proper h R i j) : inTwo (nums h R i j) = some (le 2 (number R i), le 2 (number R j)) := by
  have := number_le hG R i; have := number_le hG R j
  simp only [nums, if_pos pr, inTwo]
  rw [if_pos (by omega)]
section
variable (hG : G.Ok) (pr : Proper h R i j)
include hG pr
theorem spot_echo (hR : R ≠ ∅) {k th} {w x : Bytes} (u : w.length < 2 ^ 64) (v : x.length < 2 ^ 64) : M.spot (.keyed k (.echo (marks h R i j) th (.inl (w, x)))) =
    first 32 (M.X.prfOf (List.ofFn k) "echo" [w, le 2 (number R i), le 2 (number R j), List.ofFn th, x]) :=
  spot_of (x := .keyed k (.echo (marks h R i j) th (.inl (w, x)))) ((if_pos (brief (by simpa using And.intro u v))).trans (by rw [marks_two hG pr hR]; rfl))
theorem spot_mark {k l v} : M.spot (.keyed k (.mark l (nums h R i j) v)) = first 48 (M.X.prfOf (List.ofFn k) l.tag [le 2 (number R i), le 2 (number R j), List.ofFn v]) :=
  spot_of (x := .keyed k (.mark l (nums h R i j) v)) (by show Option.map _ _ = _; rw [nums_two hG pr]; rfl)
theorem spot_ran (hR : R ≠ ∅) {k rid} : M.spot (.keyed k (.run rid (marks h R i j))) = first 64 (M.X.prfOf (List.ofFn k) "run" [List.ofFn rid, le 2 (number R i), le 2 (number R j)]) :=
  spot_of (x := .keyed k (.run rid (marks h R i j))) (by show Option.map _ _ = _; rw [marks_two hG pr hR]; rfl)
theorem spot_run (pr' : Proper h R j i) (ne : number R i ≠ number R j) (hR : R ≠ ∅) {k rid} : M.spot (.keyed k (.run rid (rising h R (pairOf i j)))) =
    first 64 (M.X.prfOf (List.ofFn k) "run" (List.ofFn rid :: (if number R i < number R j then [i, j] else [j, i]).map fun x => le 2 (number R x))) := by
  unfold rising pairOf
  rcases le_total i j with u | u
  · rw [min_eq_left u, max_eq_right u]
    by_cases c : number R i < number R j
    · rw [if_neg fun v => c.not_gt v.2, if_pos c]; exact spot_ran hG pr hR
    · rw [if_pos ⟨pr, lt_of_le_of_ne (not_lt.1 c) ne.symm⟩, if_neg c]; exact spot_ran hG pr' hR
  · rw [min_eq_right u, max_eq_left u]
    by_cases c : number R i < number R j
    · rw [if_pos ⟨pr', c⟩, if_pos c]; exact spot_ran hG pr hR
    · rw [if_neg fun v => c v.2, if_neg c]; exact spot_ran hG pr' hR
/-- The draws of the stream from i to j for the use u, if it has an input. -/
def drawn (M : Machine G) (rk : Dig) (x y : ℕ) (u : Use) (q : Bool) : Option MoulinHelped.Drawn :=
  (StreamId.input (u, q, .ofNat _ x, .ofNat _ y)).map fun z n => (M.X.gOf z.1 (List.ofFn rk :: z.2)).draw (modulus q) n
omit hG pr in
theorem eval_drawn (f : Option Fun) (q : Bool) : Hop.eval M.octet (drawnAt f q) = f.map fun f (n : Fin (2 ^ 21)) => Stream.draw (fun k => bytesOf f (M.X.fn f) k) (modulus q) n := by
  cases f <;> rfl
theorem spot_streams {rk} (u n) : M.spot (.streams rk (nums h R i j)) u n =
    ((drawn M rk (number R i) (number R j) u false).elim (M.e (.streams rk (nums h R i j)) u n).1 fun d => (d n : Moulin.Fp),
      (drawn M rk (number R i) (number R j) u true).elim (M.e (.streams rk (nums h R i j)) u n).2 fun d => (d n : Fq)) := by
  have one (u q) : Hop.eval M.octet (drawnAt (streamIn rk (nums h R i j) u q) q) = drawn M rk (number R i) (number R j) u q := by
    have k (w y) (hw : label w ≠ label "tie") : Hop.eval M.octet (drawnAt (some (xofIn w y)) q) = some fun n : Fin (2 ^ 21) => (M.X.gOf w y).draw (modulus q) n := by
      rw [eval_drawn, gOf_fn hw]; exact congrArg (fun s : MoulinHelped.Stream => some fun n : Fin (2 ^ 21) => s.draw (modulus q) n) (Fixed.nth_self _)
    have s : streamIn rk (nums h R i j) u q = (StreamId.input (u, q, .ofNat _ (number R i), .ofNat _ (number R j))).map fun y => xofIn y.1 (List.ofFn rk :: y.2) := by
      rw [nums, if_pos pr]; exact if_pos ⟨number_le hG R i, number_le hG R j⟩
    rw [s]
    unfold drawn
    cases e : StreamId.input (u, q, .ofNat _ (number R i), .ofNat _ (number R j)) with
    | none => rfl
    | some y => exact k _ _ (Fixed.input_label e)
  have hu : u ∈ uses := by simp [uses]
  rw [Machine.spot, Making.value, Hop.eval_ask]
  simp only [Hop.eval_bind, Fixed.eval_mapM, Hop.eval_pure, seq_eq_bind_map, Hop.eval_map, one]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
  rfl
theorem spot_pad (hR : R ≠ ∅) {k rid : Dig} (n) : M.spot (.keyed k (.pad rid (marks h R i j))) n =
    let at' (q : Bool) := (M.X.prfOf (List.ofFn k) "pad" [List.ofFn rid, le 2 (number R i), le 2 (number R j), le 8 (modulus q)]).draw (modulus q) n
    ((at' false : Moulin.Fp), (at' true : Fq)) := by
  rw [Machine.spot, Making.value, Hop.eval_ask]
  simp only [Hop.eval_bind, Hop.eval_pure, eval_drawn, padIn, marks_two hG pr hR, Option.map_some, Option.elim_some]
  exact congrArg₂ Prod.mk (congrArg (fun s : MoulinHelped.Stream => ((s.draw (modulus false) n : ℕ) : Moulin.Fp)) (Fixed.nth_self _))
    (congrArg (fun s : MoulinHelped.Stream => ((s.draw (modulus true) n : ℕ) : Fq)) (Fixed.nth_self _))
end
theorem spot_markHash (hG : G.Ok) {v y} : M.spot (.markHash v (number R i) (number R j) y) =
    first 64 (M.X.gOf "sealed tag hash" [List.ofFn v, le 2 (number R i), le 2 (number R j), List.ofFn y]) := by
  have := number_le hG R i; have := number_le hG R j
  rw [gOf_fn (by decide)]; exact spot_of (x := .markHash v _ _ y) (if_pos (by omega))
theorem spot_cover (hG : G.Ok) {l sum v} : M.spot (.cover l sum v (number R i)) = M.X.gOf l.stream [List.ofFn sum, List.ofFn v, le 2 (number R i)] := by
  have := number_le hG R i
  rw [gOf_fn (by cases l <;> decide)]; exact (spot_of (x := .cover l sum v _) (if_pos (by omega))).trans (Fixed.nth_self _)
/-- A half of a key that a resharing made. -/
theorem more_half {l : Tops} {k : Sealed.OnBytes.ChosenMoves.Short} {m : Sealed.OnBytes.ChosenMoves.Made} {c c' : Ct} {top : Bytes} (zero : m.own = 0) (ne : m.old ≠ m.new) (cx : m.cx.length = 62)
    (hi : i ∈ G.members m.old ∪ G.members m.new) (hj : j ∈ G.members m.old ∪ G.members m.new) (o : (G.members m.old).Nonempty) (n : (G.members m.new).Nonempty)
    (e : l.lookup m = some top) (tl : top.length = 2) : M.more l (.half k i j (m, c, c')) = let R := G.members m.new
      let y := if (i < j ↔ number R i < number R j) then (c, c') else (c', c)
      first 64 (M.X.prfOf (List.ofFn k) "pair" [le 2 (number R i), le 2 (number R j), top ++ m.cx, List.ofFn y.1, List.ofFn y.2]) := by
  have v : valueMore M.pk l.read (.half k i j (m, c, c')) = (further M.pk l.read (.half k i j (m, c, c'))).elim
    (.ask (.inr (.inr (.inr (.half k i j (m, c, c'))))) .ret) fun f => (fun y => cutMore (.half k i j (m, c, c')) (bytesOf f y)) <$> Making.fn f := rfl
  have r : l.read m = top := by rw [Tops.read, e]; rfl
  rw [Machine.more, v, further]
  dsimp only
  rw [if_pos ⟨zero, cx, hi, hj, o, n, by rw [r]; exact tl⟩, if_neg ne, r]
  rfl
theorem runs_bind (p : Acts G α) (f : α → Acts G β) : M.runs b (p >>= f) = M.runs (M.runs b p).2 (f (M.runs b p).1) := by
  unfold Machine.runs
  rw [Hop.via_bind]
  erw [Law.serve_bind, Law.serve_bind]
  exact congrArg (fun r : (β × Purse G) × Tops => (r.1.1, (⟨r.1.2, r.2⟩ : Wallet G))) (Hop.eval_bind ..)
/-- The hash of the task, less two bytes, which the wallet notes. -/
theorem runs_context {parts ρ ρ' S key} (e : key.committee = ρ) (u : Making.Names (G := G) b.tops.read (.reshare S key ρ') parts) : M.runs b (wish (.context parts ρ ρ')) =
    let y := M.X.hashOf "task" parts
    (fun k : Fin 62 => nth y (k + 2), { b with tops := b.tops ++ [(⟨(List.ofFn y).drop 2, 0, ρ, ρ'⟩, (List.ofFn y).take 2)] }) := by
  have s : (further (G := G) M.pk b.tops.read (.context parts ρ ρ')).isSome := by rw [further, if_pos ⟨S, key, e, u⟩]; rfl
  show (fun r : ((Fin 62 → Fin 256) × Purse G) × Tops => (r.1.1, (⟨r.1.2, r.2⟩ : Wallet G)))
    (Hop.eval M.octet ((Making.serve M.pk (.inr (.context parts ρ ρ')) b.tops).bind fun r => .ret ((r.1, b.toPurse), r.2))) = _
  rw [Making.serve, if_pos s]; rfl

/-! ## Calls under names -/
/-- The value at a point under the names κ. -/
def pt (M : Machine G) (κ : Ring G) (y : Point G) : y.Ans := unspot M.i κ y (M.spot (Sealed.OnBytes.ChosenMoves.spot M.i κ y))
def ora (M : Machine G) (κ : Ring G) : (z : Sealed.OnBytes.Oracle G) → Sealed.OnBytes.Oracle.Ans G z | .inl z => M.X.ora z | .inr y => pt M κ y
variable (fp : FurtherPart) {κ : Ring G}
include fp
theorem asks_old (x) : M.asks b (.old κ x) = Hop.eval (ora M κ) (Want.real M.i (fun j => M.keyAt b j (κ j)) M.hedge x) :=
  ((fp G M b).2.2.2.2 κ x).trans (congrArg (Hop.eval · _) (funext fun z => by cases z <;> rfl))
theorem asks_hash (x) : M.asks b (.old κ (.hash x)) = M.spot (.hash x.raw) := asks_old fp _
theorem asks_tag (j th e) : M.asks b (.old κ (.tag j th e)) = M.spot (.keyed (M.keyAt b j (κ j)) (.echo (marks (κ j) κ.new M.i j) th e)) := by
  rw [asks_old fp]
  show M.spot (.keyed _ (.echo (marks (κ (if M.i = M.i then j else M.i)) κ.new M.i j) th e)) = _
  rw [if_pos rfl]
theorem asks_check (ne : j ≠ M.i) (th e y) : M.asks b (.old κ (.check j th e y)) = decide (y = M.spot (.keyed (M.keyAt b j (κ j)) (.echo (marks (κ j) κ.new j M.i) th e))) := by
  rw [asks_old fp]
  show decide (y = M.spot (.keyed _ (.echo (marks (κ (if j = M.i then M.i else j)) κ.new j M.i) th e))) = _
  rw [if_neg ne]
omit fp in
theorem pt_to (l v j) : pt M κ (.keyed (M.keyAt b j (κ j)) (.mark l M.i j v)) = M.spot (.keyed (M.keyAt b j (κ j)) (.mark l (nums (κ j) κ.new M.i j) v)) := by
  show M.spot (.keyed _ (.mark l (nums (κ (if M.i = M.i then j else M.i)) κ.new M.i j) v)) = _
  rw [if_pos rfl]
omit fp in
theorem pt_from (ne : j ≠ M.i) (l v) : pt M κ (.keyed (M.keyAt b j (κ j)) (.mark l j M.i v)) = M.spot (.keyed (M.keyAt b j (κ j)) (.mark l (nums (κ j) κ.new j M.i) v)) := by
  show M.spot (.keyed _ (.mark l (nums (κ (if j = M.i then M.i else j)) κ.new j M.i) v)) = _
  rw [if_neg ne]
theorem asks_due (v s y) : M.asks b (.old κ (.due v s y)) = decide (y = total ((others s M.i).map fun j => pt M κ (.keyed (M.keyAt b j (κ j)) (.mark .view j M.i v)))) := by
  rw [asks_old fp, Want.real, Hop.eval_map, Fixed.eval_mapM]; rfl
theorem asks_close (l v s last m) : M.asks b (.old κ (.close l v s last m)) = let f (j : Party G) : Mark := pt M κ (.keyed (M.keyAt b j (κ j)) (.mark l j M.i v))
    ((others s M.i).map fun j => pt M κ (.keyed (M.keyAt b j (κ j)) (.mark l M.i j v)),
      if last then (others s M.i).map fun j => pt M κ (.markHash v j M.i (f j)) else [],
      Sealed.OnBytes.under (pt M κ (.cover l (total ((others s M.i).map f)) v M.i)) (List.replicate 48 0 ++ m)) := by
  have zp {α β γ : Type} (l : List α) (f : α → β) (g : α × β → γ) : (l.zip (l.map f)).map g = l.map fun a => g (a, f a) := by induction l <;> simp_all
  have p' (x : Point G) : Hop.eval (ora M κ) (Sealed.OnBytes.at' x) = pt M κ x := rfl
  have e : Hop.eval (ora M κ) ((others s M.i).mapM fun j => Sealed.OnBytes.at' (.keyed (M.keyAt b j (κ j)) (.mark l j M.i v))) =
    (others s M.i).map fun j => pt M κ (.keyed (M.keyAt b j (κ j)) (.mark l j M.i v)) := Fixed.eval_mapM ..
  rw [asks_old fp]
  unfold Want.real
  cases last <;> simp only [Hop.eval_bind, Hop.eval_pure, p', Bool.false_eq_true, if_true, if_false] <;> rw [e] <;> simp only [Fixed.eval_mapM, zp] <;> rfl
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
