import Refine.MoulinSealedBound.Moves.Proof.Plan
import Refine.MoulinSealedBound.Proof.ValuesRuns
import Refine.MoulinMajority.Proof.Task.Tasks
import MoulinMajority.Sealed.OnBytes.Moves.Proof.Labels
/-! # The values of points at fixed tables -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Sealed.OnBytes (hashIn xofIn prfIn bytesOf)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
namespace Machine
variable (M : Machine G)
theorem eval_fn (f : Fun) : Hop.eval M.octet (Making.fn f) = M.X.fn f := rfl
theorem spot_of {x : Spot G} {f} (h : M.T.input M.pk x = some f) : M.spot x = cutSpot x (bytesOf f (M.X.fn f)) := by
  have e : M.T.value M.pk x = (M.T.input M.pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> Making.fn f := by
    cases x <;> first | rfl | cases h
  rw [spot, e, h]; rfl
theorem more_of {l : Tops} {x : More G} {f} (h : Making.further M.pk M.cx (fun m => (l.lookup m).getD []) x = some f) : M.more l x = cutMore x (bytesOf f (M.X.fn f)) := by
  have e : valueMore M.pk M.cx (fun m => (l.lookup m).getD []) x = (Making.further M.pk M.cx (fun m => (l.lookup m).getD []) x).elim (.ask (.inr (.inr (.inr x))) .ret)
      fun f => (fun y => cutMore x (bytesOf f y)) <$> Making.fn f := by cases x <;> first | rfl | cases h
  rw [more, e, h]; rfl
/-- The draws of the stream at an input, if there is one. -/
def drawn (f : Option Fun) (h : Bool) : Option MoulinMajority.Drawn := f.map fun f n => Stream.draw (fun k => bytesOf f (M.X.fn f) k) (modulus h) n
theorem eval_drawn (f h) : Hop.eval M.octet (drawnAt f h) = M.drawn f h := by cases f <;> rfl
theorem spot_streams (rk n u k) : M.spot (.streams rk n) u k =
    ((M.drawn (streamIn rk n u false) false).elim (M.e (.streams rk n) u k).1 fun d => (d k : Moulin.Fp),
      (M.drawn (streamIn rk n u true) true).elim (M.e (.streams rk n) u k).2 fun d => (d k : Fq)) := by
  have hu : u ∈ uses := by simp [uses]
  rw [spot, Site.value]
  simp only [Hop.eval_ask, Hop.eval_bind, Fixed.eval_mapM, Hop.eval_pure, seq_eq_bind_map, Hop.eval_map, eval_drawn]
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
  rfl
theorem more_pad (l k rid n x) : M.more l (.pad k rid n) x =
    ((M.drawn (padIn k rid n false) false).elim (M.e' (.pad k rid n) x).1 fun d => (d x : Moulin.Fp),
      (M.drawn (padIn k rid n true) true).elim (M.e' (.pad k rid n) x).2 fun d => (d x : Fq)) := by
  rw [more, valueMore]
  simp only [Hop.eval_ask, Hop.eval_bind, Hop.eval_pure, eval_drawn]
  rfl
theorem more_wide (l key) : M.more l (.wide key) = fun j => M.X.fn (wideIn key j) := Hop.eval_each (α := MoulinMajority.Stream) M.octet _
theorem spot_dither {seed rid salt n c} (h : n < 2 ^ 16) : M.spot (.dither seed rid salt n c) = fun j => M.X.fn (Making.ditherIn seed rid salt n c j) := by
  rw [spot, Site.value, if_pos h]; exact Hop.eval_each (α := MoulinMajority.Stream) M.octet _
/-- The hash of a committee with members. -/
theorem cx_eq {ρ} (h : (G.members ρ).Nonempty) : M.cx ρ = List.ofFn (M.X.hashOf "cohort" [M.T.bytes M.pk ρ]) := by
  obtain ⟨j, hj⟩ := Finset.min_of_nonempty h
  have : G.committee j = ρ := (mem_filter.1 (mem_of_min hj)).2
  simp only [cx, Site.cohorts, Hop.eval_map, hj]
  subst this
  exact congrArg List.ofFn (congrFun (Hop.eval_each (α := Dig) M.octet _) j)
variable {M}
theorem proper_same (hG : G.Ok) {h} {a c : Party G} (e : G.committee a = G.committee c) : Proper h ∅ a c :=
  .inl ⟨e, by simp, (eq_or_ne a c).elim .inr fun n => .inl fun u => n ((hG.2 (G.committee c)).1.injOn (mem_filter.2 ⟨mem_univ _, e⟩) (mem_filter.2 ⟨mem_univ _, rfl⟩) u)⟩
theorem nums_same (hG : G.Ok) {h} {a c : Party G} (e : G.committee a = G.committee c) : nums h ∅ a c = (.inl (G.point a), .inl (G.point c)) := by
  rw [Sealed.OnBytes.Moves.nums, if_pos (proper_same hG e), number_empty, number_empty]
theorem marks_same (hG : G.Ok) {h} {a c : Party G} (e : G.committee a = G.committee c) : marks h ∅ a c = (.inl (G.point a), .inl (G.point c)) := by
  simp only [marks, if_pos (proper_same hG e), number_empty, if_true, Nat.add_zero]
theorem rising_same (hG : G.Ok) {h} {a c : Party G} (e : G.committee a = G.committee c) (le : a ≤ c) : rising h ∅ (a, c) = (.inl (G.point a), .inl (G.point c)) := by
  have := (hG.2 (G.committee c)).1.monotoneOn (mem_filter.2 ⟨mem_univ _, e⟩) (mem_filter.2 ⟨mem_univ _, rfl⟩) le
  rw [rising, if_neg (by simp only [number_empty]; omega), marks_same hG e]
theorem two_small (hG : G.Ok) (a c : Party G) : inTwo ((.inl (G.point a), .inl (G.point c)) : Labels G) = some (le 2 (G.point a), le 2 (G.point c)) :=
  if_pos (by have := hG.1 a; have := hG.1 c; omega)
theorem parts_small (hG : G.Ok) (a c : Party G) : inParts ((.inl (G.point a), .inl (G.point c)) : Labels G) = some (le 1 (G.point a), le 1 (G.point c)) :=
  if_pos (by have := hG.1 a; have := hG.1 c; omega)
/-- The key of a member lies at its place in the bytes of its committee. -/
theorem key_at (hS : Suits M.T G M.X.K) (j : Party G) : Refine.Moulin.keyIn (M.T.bytes M.pk (G.committee j)) j = M.pk j := by
  let l := (G.members (G.committee j)).sort (· ≤ ·)
  have m : j ∈ l := (mem_sort _).2 (mem_filter.2 ⟨mem_univ _, rfl⟩)
  have ln (x) : (M.pk x).length = 1568 := hS.sized.key _
  have ix : G.point j - 1 = l.idxOf j := by
    have lt := List.idxOf_lt_length_of_mem m
    have := List.getElem_of_eq (hS.laid.all_points (G.committee j)) (i := l.idxOf j) (by rw [List.length_map]; exact lt)
    rw [List.getElem_map, List.getElem_range', List.getElem_idxOf] at this
    omega
  have fl : ∀ (l : List (Party G)) (r : Bytes), j ∈ l → ((l.flatMap M.pk ++ r).drop (1568 * l.idxOf j)).take 1568 = M.pk j := by
    intro l r m
    induction l with
    | nil => cases m
    | cons a l ih =>
      by_cases c : a = j
      · subst c; rw [List.idxOf_cons_self, List.flatMap_cons, List.append_assoc]; exact List.take_left' (ln _)
      · rw [List.idxOf_cons_ne _ c, List.flatMap_cons, List.append_assoc, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm, ← List.drop_drop, List.drop_left' (ln _)]
        exact ih ((List.mem_cons.1 m).resolve_left (Ne.symm c))
  rw [Refine.Moulin.keyIn, Site.bytes, List.append_assoc, ← List.drop_drop, List.drop_left' (by rfl), ix]
  exact fl _ _ m
variable {b : Wallet G} {κ : Ring G} {nm : Bytes} {l : Shares G}
def single : Point G → Bool | .streams .. | .dither .. => false | _ => true
theorem point_spare (F : Fixed G Unit) {y : Point G} (h : F.N.input y = none) (s : single y = true) : F.point y = F.e y := by
  have e : F.N.value y = (F.N.input y).elim (Sealed.OnBytes.spare y) fun f => (fun z => y.cut (bytesOf f z)) <$> Sealed.OnBytes.fn f := by
    cases y <;> first | rfl | cases s
  rw [Fixed.point, e, h]; rfl
theorem pair_elim {A B D : Type} (o o' : Option D) (a : A) (c : B) (f : D → A) (g : D → B) :
    (o.elim a f, o'.elim c g) = (o.elim (o.elim a f, o'.elim c g).1 f, o'.elim (o.elim a f, o'.elim c g).2 g) := by cases o <;> cases o' <;> rfl
theorem drawn_xof (w y h) (hw : label w ≠ label "tie") : M.drawn (some (xofIn w y)) h = some fun n : Fin (2 ^ 21) => (M.X.gOf w y).draw (modulus h) n := by
  rw [show M.X.gOf w y = M.X.fn (xofIn w y) from dif_neg fun u => hw u.1]
  exact congrArg (fun s : MoulinMajority.Stream => some fun n : Fin (2 ^ 21) => s.draw (modulus h) n) (Fixed.nth_self _)
/-- Outside a resharing the points have the values of the game without key runs. -/
theorem under_point (hS : Suits M.T G M.X.K) (y : Point G) (up : ∀ k rid p, y = .keyed k (.run rid p) → p.1 ≤ p.2) :
    (M.under b κ nm l).e y = (M.under b κ nm l).point y := by
  have hG := hS.laid.ok
  generalize hF : M.under b κ nm l = F
  have home {j} (m : j ∈ G.members F.N.home) : G.committee j = M.home := by rw [← hF] at m; exact (mem_filter.1 m).2
  have same {a c} {y : List Bytes} (n : F.N.Names [a, c] y) : G.committee a = G.committee c := (home (n.1 a (by simp))).trans (home (n.1 c (by simp))).symm
  have small (j) : G.point j < 2 ^ 16 := by have := hG.1 j; omega
  have key {j} {y : List Bytes} (n : F.N.Names [j] y) : F.N.key j = M.pk j ∧ Brief [M.pk j] := by
    refine ⟨?_, by simp, fun p m => by rw [List.mem_singleton.1 m, show (M.pk j).length = 1568 from hS.sized.key _]; omega⟩
    rw [← key_at hS j, home (n.1 j (by simp)), ← hF]; rfl
  have go (y : Point G) (s : single y = true)
      (h : ∀ f, F.N.input y = some f → M.T.input M.pk (Sealed.OnBytes.Moves.spot M.i ⟨fun _ => none, ∅⟩ y) = some f)
      (c : ∀ u, unspot M.i ⟨fun _ => none, ∅⟩ y (cutSpot _ u) = y.cut u) : F.e y = F.point y := by
    rcases e : F.N.input y with _ | f
    · exact (point_spare F e s).symm
    · rw [F.point_of e, ← c, show F.X = M.X by rw [← hF]; rfl, ← M.spot_of (h f e), ← hF]; rfl
  have pos {c : Prop} {d : Decidable c} {f g : Fun} (e : (if c then some g else none) = some f) : c ∧ g = f := by
    split at e; exacts [⟨‹_›, Option.some.inj e⟩, nomatch e]
  cases y with
  | hash x => cases x <;> exact go _ rfl (fun f e => by obtain ⟨c, rfl⟩ := pos e; first | exact if_pos c.2 | exact if_pos ⟨c.1.2, c.2⟩) fun _ => rfl
  | keyed k u =>
    cases u with
    | run rid p =>
      refine go _ rfl (fun f e => ?_) fun _ => rfl
      obtain ⟨c, rfl⟩ := pos e
      show (inParts (rising none ∅ p)).map _ = _
      rw [show p = (p.1, p.2) from rfl, rising_same hG (same c) (up _ _ _ rfl), parts_small hG]; rfl
    | echo a c th x =>
      refine go _ rfl (fun f e => ?_) fun _ => rfl
      rcases x with x | x
      swap; · cases e
      obtain ⟨n, rfl⟩ := pos e
      refine (if_pos n.2).trans ?_
      show (inParts (marks none ∅ a c)).map _ = _
      rw [marks_same hG (same n), parts_small hG]; rfl
    | mark lb a c v =>
      refine go _ rfl (fun f e => ?_) fun _ => rfl
      obtain ⟨n, rfl⟩ := pos e
      show (inTwo (nums none ∅ a c)).map _ = _
      rw [nums_same hG (same n), two_small hG]; rfl
  | draw hedge s =>
    refine go _ rfl (fun f e => ?_) fun _ => rfl
    obtain ⟨n, rfl⟩ := pos e
    refine (if_pos (by omega)).trans ?_
    rw [Nat.div_eq_of_lt n]; rfl
  | nonce dr j p | secret dr j p =>
    refine go _ rfl (fun f e => ?_) fun _ => rfl
    obtain ⟨n, rfl⟩ := pos e
    rw [(key n.1).1]; exact if_pos ⟨(key n.1).2, n.2⟩
  | seeds | bindSeed => exact go _ rfl (fun f e => by obtain ⟨n, rfl⟩ := pos e; exact if_pos (small _)) fun _ => rfl
  | bindKey rk rid p =>
    refine go _ rfl (fun f e => ?_) fun _ => rfl
    obtain ⟨n, rfl⟩ := pos e
    show (inTwo (nums none ∅ p.1 p.2)).map _ = _
    rw [nums_same hG (same n), two_small hG]; rfl
  | markHash v a c y =>
    refine go _ rfl (fun f e => ?_) fun _ => rfl
    obtain ⟨n, rfl⟩ := pos e
    show M.T.input M.pk (.markHash v (number ∅ a) (number ∅ c) y) = _
    rw [number_empty, number_empty]; exact if_pos ⟨small _, small _⟩
  | cover lb y v j =>
    refine go _ rfl (fun f e => ?_) fun _ => rfl
    obtain ⟨n, rfl⟩ := pos e
    show M.T.input M.pk (.cover lb y v (number ∅ j)) = _
    rw [number_empty]; exact if_pos (small _)
  | audit => exact go _ rfl (fun f e => by obtain ⟨n, rfl⟩ := pos e; exact if_pos n.2) fun _ => rfl
  | dither seed rid salt j c =>
    by_cases n : F.N.Names [j]
    · rw [Fixed.point, Setting.value, if_pos n]
      refine Eq.trans ?_ (Hop.eval_each (α := MoulinMajority.Stream) F.octet _).symm
      rw [← hF]; exact M.spot_dither (small j)
    · rw [Fixed.point, Setting.value, if_neg n]; rfl
  | streams rk a c =>
    by_cases n : F.N.Names [a, c]
    swap; · rw [Fixed.point, Setting.value, if_neg n]; rfl
    funext u k
    have ee : F.e (.streams rk a c) = M.spot (.streams rk (.inl (G.point a), .inl (G.point c))) := by rw [← hF, ← nums_same hG (h := none) (same n)]; rfl
    have dr (h) : F.drawnAt rk a c u h = M.drawn (streamIn (G := G) rk (.inl (G.point a), .inl (G.point c)) u h) h := by
      have pa := hG.1 a; have pc := hG.1 c
      rw [streamIn, if_pos (by omega), Fixed.drawnAt, show F.X = M.X by rw [← hF]; rfl]
      cases e : StreamId.input (u, h, .ofNat _ (G.point a), .ofNat _ (G.point c)) with
      | none => rw [Option.map_none, Option.map_none, drawn, Option.map_none]
      | some y => rw [Option.map_some, Option.map_some, drawn_xof _ _ _ (Fixed.input_label e)]
    rw [Fixed.point_streams (n.1 a (by simp)) (n.1 c (by simp)), dr, dr, ee, spot_streams]
    exact pair_elim ..
end Machine
end Refine.MoulinSealedBound.Moves
