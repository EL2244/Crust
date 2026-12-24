import Refine.MoulinSealedBound.ChosenMoves.Proof.MovingTurn
import Refine.MoulinSealedBound.ChosenMoves.Proof.Committee
import Refine.MoulinSealedBound.Keys.Proof.Making
/-! # Resharing: the task and the start of the process -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed unframe total Mark)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs Here ChannelIs placeOf blockAt partyList CommitteeIs taskParts TaskIs greeted keyIn SharedIs keyHashAt)
open Refine.Moulin.ShutKey (keyAfter greeting)
open Refine.Moulin.ShutMove (InnerAt Shown listedKey MoveClaim)
open Refine.Moulin.Shut (bareCh)
open Refine.Moulin.Reshare (Pos kept summing afterSum afterGreet moved storing' afterStore)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Refine.MoulinSealed (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets first Reading)
open Aeneas.Std.WP
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

/-- The parts of a task of resharing. -/
def moveParts (S : Finset (Party G)) (cx nm cx' kh : Bytes) : List Bytes := let l := (S.sort (· ≤ ·)).map G.point
  [text "moulin-m-1", [3], [0], cx, le 1 l.length ++ l.flatMap (le 2), nm, cx', kh, text "sealed"]
theorem move_shape {ps : List Bytes} {ρ ρ' t nm} (h : shape (G := G) ps ρ ρ' = some (t, nm)) (k : ps.getD 1 [] = [3]) :
    ∃ S, t = .reshare S ⟨0, 0, ρ, 0, 0⟩ ρ' ∧ nm = ps.getD 5 [] ∧ ps = moveParts S (ps.getD 3 []) nm (ps.getD 6 []) (ps.getD 7 []) := by
  rcases ps with _ | ⟨version, _ | ⟨k₁, ps⟩⟩ <;> try cases k
  rcases ps with _ | ⟨_ | ⟨K, _ | _⟩, _ | ⟨c, _ | ⟨listed, _ | ⟨nb, more⟩⟩⟩⟩ <;> try cases h
  simp only [shape, show (3 : Fin 256).val = 3 from rfl, if_true] at h
  split at h
  swap; · cases h
  next u =>
  split at h
  any_goals omega
  swap; · cases h
  split at h
  swap; · cases h
  next v =>
  cases h
  obtain ⟨rfl, -, rfl⟩ := v
  exact ⟨_, rfl, rfl, by rw [u.1, moveParts, ← u.2]; rfl⟩
theorem shape_move (hG : Laid G) {S : Finset (Party G)} {ρ} (sub : S ⊆ G.members ρ) (ρ') (cx cx' kh : Bytes) {nm : Bytes} (hn : nm.length = 64) :
    shape (moveParts S cx nm cx' kh) ρ ρ' = some (.reshare S ⟨0, 0, ρ, 0, 0⟩ ρ', nm) := by
  have es : (G.members ρ).filter (fun i => (le 1 ((S.sort (· ≤ ·)).map G.point).length ++ ((S.sort (· ≤ ·)).map G.point).flatMap (le 2)).tail.contains (.ofNat 256 (G.point i))) = S := by
    ext i
    have two (x : ℕ) : le 2 x = [.ofNat 256 x, .ofNat 256 (x / 256)] := by simp [le, List.range_succ]
    simp only [mem_filter, le_one', List.singleton_append, List.tail_cons, List.contains_iff_mem, List.mem_flatMap, List.mem_map, mem_sort, two, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun ⟨m, _, ⟨j, hj, rfl⟩, e⟩ => ?_, fun m => ⟨sub m, _, ⟨i, m, rfl⟩, .inl rfl⟩⟩
    have a := hG.ok.1 i; have b := hG.ok.1 j
    have : G.point i = G.point j := by rcases e with e | e <;> (have := congrArg Fin.val e; simp only [Fin.ofNat] at this; omega)
    rwa [(hG.ok.2 _).1.injOn m (sub hj) this]
  simp only [moveParts, shape, es, hn, show (3 : Fin 256).val = 3 from rfl, and_self, if_true]
theorem parts_move (X : Tables) (old new view : Bytes) (S : Finset (Party G)) (key ρ) : taskParts X old new view (.reshare S key ρ : MoulinMajority.Task G) ++ [text "sealed"] =
    moveParts S (List.ofFn (X.hashOf "cohort" [old])) view (List.ofFn (X.hashOf "cohort" [new])) (keyHashAt X key) := by
  simp only [taskParts, Task.attempts, moveParts, le_one']; rfl
theorem move_greeted {S : Finset (Party G)} {key ρ} (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) {i} (hi : i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) :
    greeted (.reshare S key ρ : MoulinMajority.Task G) i = Sealed.OnBytes.ChosenMoves.placed (.reshare S key ρ) (mates i (.reshare S key ρ)) := by
  have dis := disjoint_left.1 (MoulinMajority.disjoint_old_new ok)
  by_cases o : i ∈ S
  · exact (if_pos o).trans (move_news.symm.trans (congrArg _ (if_neg (dis o)).symm))
  have n : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers := (mem_union.1 hi).resolve_left o
  refine (if_neg o).trans (Eq.trans ?_ (congrArg _ (if_pos n).symm))
  rw [partyList, List.erase_append_right _ (show i ∉ (Task.reshare S key ρ : MoulinMajority.Task G).partyList from fun m => o ((mem_sort _).1 m)), Sealed.OnBytes.ChosenMoves.placed]
  congr 1
  · refine congrArg (Finset.sort · _) ?_
    ext j; simp only [mem_sdiff, mem_erase, everyone, mem_union]
    exact ⟨fun m => ⟨⟨fun e => o (e ▸ m), .inl m⟩, dis m⟩, fun m => m.1.2.resolve_right m.2⟩
  · refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((Finset.pairwise_sort ..).sublist List.erase_sublist) (Finset.pairwise_sort ..) ?_
    refine (List.perm_ext_iff_of_nodup ((sort_nodup ..).erase _) (sort_nodup ..)).2 fun j => ?_
    rw [(sort_nodup ..).mem_erase_iff, mem_sort, mem_sort]
    simp only [mem_inter, mem_erase, everyone, mem_union]
    exact ⟨fun m => ⟨⟨m.1, .inr m.2⟩, m.2⟩, fun m => ⟨m.1.1, m.2⟩⟩

namespace Machine
variable {M : Machine G} {b b' : Wallet G} {d : Bench G} {d' : Desk G} {p : ℕ} {task : Bytes} {period : Fin (2 ^ 64)} {u : Dig} {joins : Option KeyInfo}
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {view old new : Bytes}
theorem move_bind {β : Type} (M : Machine G) (b : Wallet G) (q : Acts G α) (f : α → Acts G β) : M.runs b (q >>= f) = M.runs (M.runs b q).2 (f (M.runs b q).1) := by
  unfold runs
  dsimp only
  rw [Hop.via_bind]
  erw [Law.serve_bind, Law.serve_bind, Hop.eval_bind]
theorem move_self (M : Machine G) (b) (d' : Desk G) (p) : M.runs b (d'.step M.i M.W (.inr (.copy p p))) = (({}, d'), b) := by
  rw [Desk.step, update_eq_self, ite_self]; rfl
theorem move_grown (Wp : WishPart) {A B} (la : Lasts A) (lb : Lasts B) (g : Grows b b') (h : M.Mirrors b A B d d') : M.Mirrors b' A B d d' := by
  have W := (Wp G M b).2.2.2.1 b'
  refine ⟨h.armed, h.shares.imp fun x y s => ?_, fun q => ?_⟩
  · obtain ⟨o, -, un⟩ := W _ g s.owns
    exact ⟨s.key, s.named, s.points, o, s.listed, un _ _ _ ▸ s.good, s.inside, un _ _ _ ▸ s.share⟩
  · have := h.procs q
    generalize d.procs q = x at this; generalize d'.procs q = y at this
    cases this with
    | none => exact .none
    | @some s a v =>
      refine .some ?_
      cases s with
      | making x st rid age => exact ⟨v.1, v.2.1, v.2.2.1, la _ _ _ _ _ g v.2.2.2⟩
      | moving x t st rid age => exact ⟨v.1, v.2.1, v.2.2.1, lb _ _ _ _ _ g v.2.2.2⟩
      | «using» z kept =>
        refine v.imp id fun ⟨S, key, K, nm, w, t, o, e, ls, r⟩ => ?_
        obtain ⟨o', -, un⟩ := W _ g o
        exact ⟨S, key, K, nm, w, t, o', e, ls, un _ _ _ ▸ r⟩
theorem move_keyHash (M : Machine G) (key : KeyInfo) : Hop.eval M.octet (Making.keyHash key) = keyHashAt M.X key := by
  unfold Making.keyHash
  simp only [Hop.eval_bind]; rfl
/-- The bytes of the sealed task that moves the key to committee ρ, where old and new list the two committees with different keys. -/
structure Takes (M : Machine G) (task view : Bytes) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (old new : Bytes) : Prop where
  (before : M.Listed old key.committee) (after : M.Listed new ρ) (cross : ∀ j ∈ G.members ρ, ∀ k ∈ G.members key.committee, Making.keyAt new j ≠ Making.keyAt old k)
  (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) (hashes : M.X.hashOf "cohort" [old] ≠ M.X.hashOf "cohort" [new])
  bytes : task = encode (taskParts M.X old new view (.reshare S key ρ : MoulinMajority.Task G) ++ [text "sealed"])
/-- The keys of the partners pass the test. -/
def Valid (M : Machine G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (old new : Bytes) : Prop := ∀ j ∈ mates M.i (.reshare S key ρ : MoulinMajority.Task G), M.X.K.key (listedKey ρ old new j)
abbrev partsOf (M : Machine G) (view : Bytes) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (old new : Bytes) : List Bytes :=
  taskParts M.X old new view (.reshare S key ρ : MoulinMajority.Task G) ++ [text "sealed"]
theorem listed_eq (j : Party G) : listedKey ρ old new j = Making.keyAt (Sealed.OnBytes.ChosenMoves.listing (.reshare S key ρ : MoulinMajority.Task G) (old, new) j) j := by
  unfold listedKey Sealed.OnBytes.ChosenMoves.listing
  by_cases c : G.committee j = ρ
  · rw [if_pos c, if_pos (show j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers from mem_filter.2 ⟨mem_univ _, c⟩)]; rfl
  · rw [if_neg c, if_neg (show j ∉ (Task.reshare S key ρ : MoulinMajority.Task G).receivers from fun m => c (mem_filter.1 m).2)]; rfl
theorem Takes.olds (h : M.Takes task view S key ρ old new) : (G.members key.committee).Nonempty := h.before.manned
theorem Takes.decode (h : M.Takes task view S key ρ old new) (hl : task.length < 2 ^ 60) : decodeParts task = some (M.partsOf view S key ρ old new) := by
  rw [h.bytes]; exact Byte.decode_encode _ (h.bytes ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
theorem Takes.shape (h : M.Takes task view S key ρ old new) (hS : M.Ok) (hv : view.length = 64) :
    shape (M.partsOf view S key ρ old new) key.committee ρ = some (.reshare S ⟨0, 0, key.committee, 0, 0⟩ ρ, view) := by
  rw [partsOf, parts_move]; exact shape_move hS.laid h.ok.1 _ _ _ _ hv
theorem Takes.short (h : M.Takes task view S key ρ old new) (hS : M.Ok) (hv : view.length = 64) (hl : task.length < 2 ^ 60) :
    Brief (M.partsOf view S key ρ old new) ∧ Brief [encode (M.partsOf view S key ρ old new)] := by
  have sh := Moulin.parts_short M.X old new view (.reshare S key ρ : MoulinMajority.Task G) hv (Moulin.Sound.olds_le ⟨hS.laid.ok, h.ok, hS.wide⟩)
  refine ⟨⟨by rw [partsOf, parts_move]; simp [moveParts], fun q m => ?_⟩, ⟨by simp, fun q m => ?_⟩⟩
  · rcases List.mem_append.1 m with m | m
    · have := sh.2 q m; omega
    · rw [List.mem_singleton.1 m]; decide
  · rw [List.mem_singleton.1 m, ← h.bytes]; omega
theorem Takes.names (h : M.Takes task view S key ρ old new) (hS : M.Ok) (hv : view.length = 64) (hl : task.length < 2 ^ 60) (k₁ : M.Knows b old key.committee) (k₂ : M.Knows b new ρ) :
    Making.Names b.tops.read (bare (.reshare S key ρ : MoulinMajority.Task G)) (M.partsOf view S key ρ old new) :=
  ⟨(h.short hS hv hl).1, (h.short hS hv hl).2, congrArg (Option.map (·.1)) (h.shape hS hv), by rw [partsOf, parts_move]; exact k₁.tells h.olds,
    fun _ => ⟨by rw [partsOf, parts_move]; exact k₂.tells h.after.manned, h.ok.2.2.2.1.symm⟩⟩
/-- The test of the game on the bytes of both committees. -/
theorem move_takes_iff (hS : M.Ok) (ne : key.committee ≠ ρ) : Making.Takes M.pk M.X.K M.i (.reshare S key ρ) (old, new) ↔ M.Listed old key.committee ∧ M.Listed new ρ ∧
    (∀ j ∈ G.members ρ, ∀ k ∈ G.members key.committee, Making.keyAt new j ≠ Making.keyAt old k) ∧ M.Valid S key ρ old new := by
  have o {j} (m : j ∈ G.members key.committee) : (if G.committee j = key.committee then old else new) = old := if_pos (mem_filter.1 m).2
  have n {j} (m : j ∈ G.members ρ) : (if G.committee j = key.committee then old else new) = new := if_neg fun e => ne (e.symm.trans (mem_filter.1 m).2)
  have v : (∀ j ∈ mates M.i (.reshare S key ρ : MoulinMajority.Task G), M.X.K.key (Making.keyAt (Sealed.OnBytes.ChosenMoves.listing (.reshare S key ρ : MoulinMajority.Task G) (old, new) j) j)) ↔
    M.Valid S key ρ old new := forall₂_congr fun j _ => by rw [listed_eq (S := S) (key := key)]
  refine ⟨fun ⟨a, c, i, w⟩ => ⟨(listed_iff hS.laid).2 ⟨a, fun j hj k hk e => i (mem_coe.2 (mem_union_left _ hj)) (mem_coe.2 (mem_union_left _ hk)) ?_⟩,
    (listed_iff hS.laid).2 ⟨c, fun j hj k hk e => i (mem_coe.2 (mem_union_right _ hj)) (mem_coe.2 (mem_union_right _ hk)) ?_⟩, fun j hj k hk e => ?_, v.1 w⟩,
    fun ⟨a, c, x, w⟩ => ⟨a.lists hS.laid, c.lists hS.laid, fun j hj k hk e => ?_, v.2 w⟩⟩
  · show Making.keyAt (if _ = key.committee then old else new) j = Making.keyAt (if _ = key.committee then old else new) k
    rw [o hj, o hk]; exact e
  · show Making.keyAt (if _ = key.committee then old else new) j = Making.keyAt (if _ = key.committee then old else new) k
    rw [n hj, n hk]; exact e
  · have := i (mem_coe.2 (mem_union_right _ hj)) (mem_coe.2 (mem_union_left _ hk)) (by
      show Making.keyAt (if _ = key.committee then old else new) j = Making.keyAt (if _ = key.committee then old else new) k
      rw [n hj, o hk]; exact e)
    exact ne ((mem_filter.1 hk).2.symm.trans (this ▸ (mem_filter.1 hj).2))
  · replace e : Making.keyAt (if G.committee j = key.committee then old else new) j = Making.keyAt (if G.committee k = key.committee then old else new) k := e
    rcases mem_union.1 (mem_coe.1 hj) with hj | hj <;> rcases mem_union.1 (mem_coe.1 hk) with hk | hk
    · rw [o hj, o hk] at e; exact ((listed_iff hS.laid).1 a).2 hj hk e
    · rw [o hj, n hk] at e; exact (x k hk j hj e.symm).elim
    · rw [n hj, o hk] at e; exact (x j hj k hk e).elim
    · rw [n hj, n hk] at e; exact ((listed_iff hS.laid).1 c).2 hj hk e
/-- The source of the draw, with the kind and the role. -/
def moveSource (period : Fin (2 ^ 64)) (u : Dig) (joins : Bool) : Source := (period + 2 ^ 64 * 3 + 2 ^ 72 * joins.toNat, u)
theorem eval_start (parts s k jn ρ₀ ρ) (y y' : Bytes) : Hop.eval M.octet (startOn M.pk M.X.K M.i p parts s k jn ρ₀ ρ (y, y')) =
    let go (t : MoulinMajority.Task G) (c : Prop) : Order G := if c ∧ Making.Takes M.pk M.X.K M.i t (y, y') then .start p t s parts (y, y') else .copy p p
    if parts.getD 3 [] = M.cx y ∧ (jn → parts.getD 1 [] = [3]) ∧ Brief parts ∧ Brief [encode parts] then match shape (G := G) parts ρ₀ ρ, k with
      | some (.keygen ρ, _), _ => go (.keygen ρ) True
      | some (.batch S _ n, _), some key => go (.batch S key n) (parts.getD (parts.length - 2) [] = keyHashAt M.X key)
      | some (.reshare S _ ρ', _), some key => go (.reshare S key ρ') (parts.getD 7 [] = keyHashAt M.X key ∧ (jn ↔ M.i ∉ S) ∧ parts.getD 6 [] = M.cx y' ∧ ρ₀ ≠ ρ' ∧ parts.getD 3 [] ≠ parts.getD 6 [])
      | _, _ => .copy p p
    else .copy p p := by
  unfold startOn
  rw [Hop.eval_bind, Hop.eval_bind]
  dsimp only
  refine (apply_ite (Hop.eval M.octet) ..).trans (if_congr Iff.rfl ?_ rfl)
  split <;> simp only [Hop.eval_map, move_keyHash, Hop.eval_pure, *] <;> first | rfl | exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
theorem Takes.starts (h : M.Takes task view S key ρ old new) (hS : M.Ok) (hv : view.length = 64) (hl : task.length < 2 ^ 60) (ok : M.Valid S key ρ old new) {jn : Bool} (hj : jn ↔ M.i ∉ S) (s) :
    Hop.eval M.octet (startOn M.pk M.X.K M.i p (M.partsOf view S key ρ old new) s (some key) jn key.committee ρ (old, new)) =
      .start p (.reshare S key ρ) s (M.partsOf view S key ρ old new) (old, new) := by
  have ne := h.ok.2.2.2.1.symm
  rw [eval_start]
  dsimp only
  rw [if_pos ⟨by rw [partsOf, parts_move]; rfl, fun _ => by rw [partsOf, parts_move]; rfl, h.short hS hv hl⟩, h.shape hS hv]
  refine if_pos ⟨⟨by rw [partsOf, parts_move]; rfl, hj, by rw [partsOf, parts_move]; rfl, ne, ?_⟩, (move_takes_iff hS ne).2 ⟨h.before, h.after, h.cross, ok⟩⟩
  rw [partsOf, parts_move]
  exact fun e => h.hashes (List.ofFn_injective e)
/-- The process does not start, or the task is one that the code takes. -/
theorem move_refused (hS : M.Ok) {k : Option KeyInfo} {jn : Bool} {ρ₀ s} (n3 : jn ∨ part task 1 = [3])
    (hk : ∀ key ∈ k, ρ₀ = key.committee) (no : d'.procs p = none → ∀ key ∈ k, ∀ S, M.Takes task (part task 5) S key ρ old new → M.Valid S key ρ old new → ¬ (jn ↔ M.i ∉ S)) :
    M.runs b (d'.step M.i M.W (.inr (Hop.eval M.octet (startOn M.pk M.X.K M.i p ((decodeParts task).getD []) s k jn ρ₀ ρ (old, new))))) = (({}, d'), b) := by
  rw [eval_start]
  dsimp only
  split_ifs with c
  swap; · exact move_self ..
  have k3 : ((decodeParts task).getD []).getD 1 [] = [3] := n3.elim c.2.1 id
  rcases a : decodeParts task with _ | ps
  · rw [a] at k3; cases k3
  rw [a, Option.getD_some] at c k3
  rw [Option.getD_some]
  rcases e : shape (G := G) ps ρ₀ ρ with _ | ⟨t, nm⟩
  · exact move_self ..
  obtain ⟨S, rfl, en, ep⟩ := move_shape e k3
  rcases k with _ | key
  · exact move_self ..
  obtain rfl := hk key rfl
  dsimp only
  split_ifs with v
  swap; · exact move_self ..
  rw [Desk.step]
  split
  swap; · rfl
  by_cases w : d'.procs p = none ∧ (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ M.i ∈ everyone (Task.reshare S key ρ : MoulinMajority.Task G)
  swap; · rw [if_neg w]; rfl
  obtain ⟨⟨v₁, v₂, v₃, v₄, v₅⟩, tk⟩ := v
  obtain ⟨t₁, t₂, t₃, t₄⟩ := (move_takes_iff hS v₄).1 tk
  refine (no w.1 key rfl S ⟨t₁, t₂, t₃, w.2.1, fun z => v₅ (by rw [c.1, v₃, cx, cx, z]), ?_⟩ t₄ v₂).elim
  rw [parts_move, ← v₁, ← show ps.getD 6 [] = List.ofFn _ from v₃, ← show ps.getD 3 [] = List.ofFn _ from c.1, Moulin.part, a, Option.getD_some, ← en, ← ep]
  exact (Byte.decode_sound _ _ a).symm
theorem move_draw {jn : Bool} : M.spot (.draw M.hedge (moveSource period u jn)) =
    first 64 (M.X.prfOf (List.ofFn M.hedge) "sealed draw" [[3, if jn then 1 else 0], le 8 period, List.ofFn u]) := by
  have := period.2
  have e : input M.pk (.draw M.hedge (moveSource period u jn) : Spot G) = some (Sealed.OnBytes.prfIn M.hedge "sealed draw" [[3, if jn then 1 else 0], le 8 period, List.ofFn u]) := by
    have f : ∀ j : ℕ, j ≤ 1 → period.val + 2 ^ 64 * 3 + 2 ^ 72 * j < 2 ^ 80 ∧ (period.val + 2 ^ 64 * 3 + 2 ^ 72 * j) / 2 ^ 64 = 3 + 256 * j ∧
        (period.val + 2 ^ 64 * 3 + 2 ^ 72 * j) / 2 ^ 72 = j ∧ (period.val + 2 ^ 64 * 3 + 2 ^ 72 * j) % 2 ^ 64 = period.val := fun j _ => by omega
    obtain ⟨f₁, f₂, f₃, f₄⟩ := f jn.toNat (Bool.toNat_le jn)
    refine (if_pos f₁).trans ?_
    show some (Sealed.OnBytes.prfIn _ _ [[Fin.ofNat 256 ((period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) / 2 ^ 64), Fin.ofNat 256 ((period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) / 2 ^ 72)],
      le 8 ((period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) % 2 ^ 64), _]) = _
    rw [f₂, f₃, f₄]; cases jn <;> rfl
  show Hop.eval M.octet ((input M.pk (.draw M.hedge (moveSource period u jn) : Spot G)).elim _ _) = _
  rw [e]; rfl
theorem move_period {jn : Bool} : (moveSource period u jn).1 % 2 ^ 64 = period := by
  have := period.2
  show (period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) % 2 ^ 64 = period.val
  omega
theorem move_brief (hS : M.Ok) (j) : Brief [M.pk j] := ⟨by simp, fun q m => by rw [List.mem_singleton.1 m, show (M.pk j).length = 1568 from hS.sized.key _]; decide⟩
theorem move_drawn (hS : M.Ok) {jn : Bool} {R : Reading G} (hX : R.X = M.X) (hp : R.purpose = [3, if jn then 1 else 0]) (hk : R.key M.i = M.pk M.i) (keys) :
    MoulinSealed.drawnBytes R M.i keys M.hedge (period, u) = let s := moveSource period u jn
      List.ofFn (M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64))) ++ List.ofFn (Move.secretOf M s) := by
  have dr : R.point (.draw M.hedge (period, u)) = M.spot (.draw M.hedge (moveSource period u jn)) := by rw [move_draw, ← hp, ← hX]; rfl
  have no (z) : M.spot (.nonce z M.i period) = R.point (.nonce z M.i period) := by
    have e : input M.pk (.nonce z M.i period : Spot G) = some _ := if_pos ⟨hS.honest, move_brief hS _, period.2⟩
    show Hop.eval M.octet ((input M.pk (.nonce z M.i period : Spot G)).elim _ _) = _
    rw [e, ← hk]; obtain ⟨X, _⟩ := R; subst hX; rfl
  have se (z) : M.spot (.secret z M.i period) = R.point (.secret z M.i period) := by
    have e : input M.pk (.secret z M.i period : Spot G) = some _ := if_pos ⟨hS.honest, move_brief hS _, period.2⟩
    show Hop.eval M.octet ((input M.pk (.secret z M.i period : Spot G)).elim _ _) = _
    rw [e, ← hk]; obtain ⟨X, _⟩ := R; subst hX; rfl
  dsimp only [Move.secretOf]
  rw [move_period, no, se, ← dr]; rfl
theorem move_nonce (Fp : FurtherPart) (b : Wallet G) (κ s) : M.asks b (.old κ (.nonce s)) = M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64)) := by
  rw [(Fp G M b).2.2.2.2]; rfl
theorem Takes.member (h : M.Takes task view S key ρ old new) {j} (hj : j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) (P : Bytes → Prop)
    (a : j ∈ G.members key.committee → P (Making.keyAt old j)) (c : j ∈ G.members ρ → P (Making.keyAt new j)) : P (listedKey ρ old new j) := by
  unfold listedKey; split
  · next u => exact c (mem_filter.2 ⟨mem_univ _, u⟩)
  · next u => exact a (h.ok.1 ((mem_union.1 hj).resolve_right fun m => u (mem_filter.1 m).2))
theorem Takes.honest (h : M.Takes task view S key ρ old new) {j} (hj : j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) (n : j ∉ G.corrupt) : listedKey ρ old new j = M.pk j :=
  h.member hj (· = M.pk j) (fun m => h.before.keys j (mem_sdiff.2 ⟨m, n⟩)) fun m => h.after.keys j (mem_sdiff.2 ⟨m, n⟩)
theorem move_coins (hS : M.Ok) (h : M.Takes task view S key ρ old new) {parts} {l : Tops} (nm : Making.Names l.read (bare (.reshare S key ρ : MoulinMajority.Task G)) parts)
    (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) {j} (hj : j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) (sv) :
    M.more l (.coins sv ⟨bare (.reshare S key ρ), parts, listedKey ρ old new j⟩ M.i j) = Moulin.ShutKey.coins M.X (.reshare S key ρ) parts (List.ofFn sv) (listedKey ρ old new) M.i j := by
  have ln : (listedKey ρ old new j).length = 1568 := h.member hj (·.length = 1568) (key_length hS.laid h.before.formed.2.1) (key_length hS.laid h.after.formed.2.1)
  have e : Making.further M.pk l.read (.coins sv ⟨bare (.reshare S key ρ), parts, listedKey ρ old new j⟩ M.i j) = some _ :=
    if_pos ⟨nm, hi, hj, by simp, fun q m => by rw [List.mem_singleton.1 m, ln]; decide⟩
  have nu (k) : (Task.reshare S key ρ : MoulinMajority.Task G).number k = Sealed.OnBytes.ChosenMoves.number (bare (.reshare S key ρ : MoulinMajority.Task G)).receivers k := by
    show (if k ∈ G.members ρ then _ else _) = _ + if k ∈ G.members ρ then _ else _
    split <;> omega
  show Hop.eval M.octet ((Making.further M.pk l.read (.coins sv ⟨bare (.reshare S key ρ), parts, listedKey ρ old new j⟩ M.i j)).elim _ _) = _
  rw [e, Moulin.ShutKey.coins, nu, nu, ← Fixed.ofFn_first]
  funext k
  simp only [Rust.fix]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
/-- The coins for j on the draw s, the answer to the call of send, and what the purse notes. -/
def moveCoins (M : Machine G) (l : Tops) (s : Source) (t : Party G → Deal G) (j : Party G) : Sealed.OnBytes.ChosenMoves.Short := M.more l (.coins (Move.secretOf M s) (t j) M.i j)
def moveSent (M : Machine G) (l : Tops) (s : Source) (t : Party G → Deal G) (j : Party G) : Ct :=
  if j ∈ G.corrupt then pad (M.moveCoins l s t j) else (encaps M.X.K (M.pk j) (M.moveCoins l s t j)).1
def moveMade (M : Machine G) (l : Tops) (s : Source) (t : Party G → Deal G) (j : Party G) : List ((Party G × Ct) × Sealed.OnBytes.ChosenMoves.Short) :=
  if j ∈ G.corrupt then [] else [((j, M.moveSent l s t j), (encaps M.X.K (M.pk j) (M.moveCoins l s t j)).2)]
theorem move_sends (Fp : FurtherPart) (s : Source) (t : Party G → Deal G) : ∀ (l : List (Party G)) (b : Wallet G), b.pk = M.pk → M.runs b (l.mapM fun j => wish (.send s (t j) j)) =
    (l.map (M.moveSent b.tops s t), { b with made := b.made ++ l.flatMap (M.moveMade b.tops s t) })
  | [], b, _ => by simp only [List.map_nil, List.flatMap_nil, List.append_nil]; rfl
  | j :: l, b, h => by
    have e : M.runs b (wish (.send s (t j) j)) = (M.moveSent b.tops s t j, { b with made := b.made ++ M.moveMade b.tops s t j }) := by
      rw [(Fp G M b).2.2.2.1, moveMade, moveSent, ← h]
      dsimp only
      split_ifs
      · rw [List.append_nil]; rfl
      · rfl
    rw [List.mapM_cons, move_bind, e, move_bind, move_sends Fp s t l _ (by exact h)]
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]; rfl
theorem Takes.runs (h : M.Takes task view S key ρ old new) (Wp : WishPart) (Fp : FurtherPart) (hS : M.Ok) (hv : view.length = 64) (kp : M.Keeps b)
    (fr : d'.procs p = none) (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) {v κ} (s : Source)
    (hd : d'.holds M.i M.W (.reshare S key ρ) (M.partsOf view S key ρ old new) = some (v, κ)) :
    let t : MoulinMajority.Task G := .reshare S key ρ; let ps := M.partsOf view S key ρ old new; let l := greeted t M.i; let b₁ := M.learnt b old new key.committee ρ
    let deal (j : Party G) : Deal G := ⟨bare t, ps, listedKey ρ old new j⟩; let y := M.moveSent b₁.tops s deal
    let n := M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64))
    M.runs b (d'.step M.i M.W (.inr (.start p t s ps (old, new)))) =
      (({ word := .nonce n, cts := l.map fun j => (M.W.sealed (Sealed.OnBytes.ChosenMoves.listing t (old, new) j) j (y j)).1, trusts := if M.i ∈ S then none else some (view, key) },
      { d' with procs := update d'.procs p (some ⟨{ t := t, source := s, nonce := n, parts := ps }, κ, v, fun j => ((l.map fun j => (j, y j)).lookup j).getD 0, (old, new)⟩) }),
      { b₁ with made := b.made ++ l.flatMap (M.moveMade b₁.tops s deal) }) := by
  intro t ps l b₁ deal y n
  have dl : (fun j => wish (.send s ⟨bare t, ps, M.W.keyIn (Sealed.OnBytes.ChosenMoves.listing t (old, new) j) j⟩ j)) = fun j => wish (.send s (deal j) j) :=
    funext fun j => by
      rw [show deal j = ⟨bare t, ps, M.W.keyIn (Sealed.OnBytes.ChosenMoves.listing t (old, new) j) j⟩ from congrArg (Deal.mk _ _) (listed_eq j)]
  simp only [Desk.step, t, ps, hd] at dl ⊢
  rw [if_pos ⟨fr, h.ok, hi⟩, move_bind, runs_admits b (.reshare S key ρ) old new _ (h.before.lists hS.laid) (h.after.lists hS.laid)]
  dsimp only
  rw [if_neg (not_not.2 (decide_eq_true ⟨by rw [partsOf, parts_move]; rfl, by rw [partsOf, parts_move]; rfl, by rw [partsOf, parts_move]; rfl⟩)), move_bind,
    (Wp G M _).1 _ (wish (.old κ (.nonce s))) (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩, move_bind, dl, move_sends Fp _ _ _ _ (by exact kp.2), ← move_greeted h.ok hi,
    show M.W.shape (M.partsOf view S key ρ old new) (Task.reshare S key ρ : MoulinMajority.Task G).committee (target (.reshare S key ρ : MoulinMajority.Task G)) = _ from h.shape hS hv,
    show Hop.eval (M.asks _) (wish (.old κ (.nonce s))) = n from move_nonce Fp _ κ s, Keys.zip_map, List.map_map]
  rfl
end Machine
end Refine.MoulinSealedBound.ChosenMoves
