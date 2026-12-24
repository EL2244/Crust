import Refine.MoulinSealedBound.Moves.Proof.MovingTurn
import Refine.MoulinSealedBound.Moves.Proof.Committee
import Refine.MoulinSealedBound.Keys.Proof.Making
/-! # Resharing: the task and the start of the process -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed unframe total Mark)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.RealKem (Purse decaps encaps)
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
    greeted (.reshare S key ρ : MoulinMajority.Task G) i = Sealed.OnBytes.Moves.placed (.reshare S key ρ) (mates i (.reshare S key ρ)) := by
  have dis := disjoint_left.1 (MoulinMajority.disjoint_old_new ok)
  by_cases o : i ∈ S
  · exact (if_pos o).trans (move_news.symm.trans (congrArg _ (if_neg (dis o)).symm))
  have n : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receivers := (mem_union.1 hi).resolve_left o
  refine (if_neg o).trans (Eq.trans ?_ (congrArg _ (if_pos n).symm))
  rw [partyList, List.erase_append_right _ (show i ∉ (Task.reshare S key ρ : MoulinMajority.Task G).partyList from fun m => o ((mem_sort _).1 m)), Sealed.OnBytes.Moves.placed]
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
  {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {view : Bytes}
theorem move_bind {β : Type} (M : Machine G) (b : Wallet G) (q : Acts G α) (f : α → Acts G β) : M.runs b (q >>= f) = M.runs (M.runs b q).2 (f (M.runs b q).1) := by
  unfold runs
  dsimp only
  rw [Hop.via_bind]
  erw [Law.serve_bind, Law.serve_bind, Hop.eval_bind]
theorem move_self (M : Machine G) (b) (d' : Desk G) (p) : M.runs b (d'.step M.i (wire G) (.inr (.copy p p))) = (({}, d'), b) := by
  rw [Desk.step, update_eq_self, ite_self]; rfl
theorem move_grown (Wp : WishPart) {A B} (la : Lasts A) (lb : Lasts B) (g : Grows b b') (h : M.Mirrors b A B d d') : M.Mirrors b' A B d d' := by
  have W := (Wp G M b).2.2.2.1 b'
  refine ⟨h.armed, h.shares.imp fun x y s => ?_, fun q => ?_⟩
  · obtain ⟨o, -, un⟩ := W _ g s.owns
    exact ⟨s.key, s.named, s.points, o, un _ _ ▸ s.good, s.inside, un _ _ ▸ s.share⟩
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
        refine v.imp id fun ⟨S, key, K, nm, t, o, e, r⟩ => ?_
        obtain ⟨o', -, un⟩ := W _ g o
        exact ⟨S, key, K, nm, t, o', e, un _ _ ▸ r⟩
theorem move_keyHash (M : Machine G) (key : KeyInfo) : Hop.eval M.octet (Making.keyHash key) = keyHashAt M.X key := by
  unfold Making.keyHash
  simp only [Hop.eval_bind]; rfl
/-- The bytes of the sealed task that moves the key to committee ρ, whose members and those of the old one have different keys. -/
structure Takes (M : Machine G) (task view : Bytes) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : Prop where
  (apart : Set.InjOn M.pk (G.members key.committee ∪ G.members ρ : Finset _)) (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok)
  (hashes : M.X.hashOf "cohort" [M.T.bytes M.pk key.committee] ≠ M.X.hashOf "cohort" [M.T.bytes M.pk ρ])
  bytes : task = encode (taskParts M.X (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ) view (.reshare S key ρ : MoulinMajority.Task G) ++ [text "sealed"])
abbrev partsOf (M : Machine G) (view : Bytes) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : List Bytes :=
  taskParts M.X (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ) view (.reshare S key ρ : MoulinMajority.Task G) ++ [text "sealed"]
theorem Takes.olds (h : M.Takes task view S key ρ) : (G.members key.committee).Nonempty := h.ok.2.1.mono h.ok.1
theorem Takes.decode (h : M.Takes task view S key ρ) (hl : task.length < 2 ^ 60) : decodeParts task = some (M.partsOf view S key ρ) := by
  rw [h.bytes]; exact Byte.decode_encode _ (h.bytes ▸ hl.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
theorem Takes.shape (h : M.Takes task view S key ρ) (hS : Suits M.T G M.X.K) (hv : view.length = 64) :
    shape (M.partsOf view S key ρ) key.committee ρ = some (.reshare S ⟨0, 0, key.committee, 0, 0⟩ ρ, view) := by
  rw [partsOf, parts_move]; exact shape_move hS.laid h.ok.1 _ _ _ _ hv
theorem Takes.names (h : M.Takes task view S key ρ) (hS : Suits M.T G M.X.K) (hv : view.length = 64) (hl : task.length < 2 ^ 60) :
    Names M.cx (bare (.reshare S key ρ : MoulinMajority.Task G)) (M.partsOf view S key ρ) := by
  have sh := Moulin.parts_short M.X (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ) view (.reshare S key ρ : MoulinMajority.Task G) hv (Moulin.Sound.olds_le ⟨hS.laid.ok, h.ok, hS.wide⟩)
  refine ⟨⟨by rw [partsOf, parts_move]; simp [moveParts], fun q m => ?_⟩, ⟨by simp, fun q m => ?_⟩, congrArg (Option.map (·.1)) (h.shape hS hv), h.olds, h.ok.2.2.2.2.2,
    by rw [partsOf, parts_move]; exact (M.cx_of (ρ := key.committee) h.olds).symm, fun _ => by rw [partsOf, parts_move]; exact (M.cx_of (ρ := ρ) h.ok.2.2.2.2.2).symm⟩
  · rcases List.mem_append.1 m with m | m
    · have := sh.2 q m; omega
    · rw [List.mem_singleton.1 m]; decide
  · rw [List.mem_singleton.1 m, ← h.bytes]; omega
/-- The source of the draw, with the kind and the role. -/
def moveSource (period : Fin (2 ^ 64)) (u : Dig) (joins : Bool) : Source := (period + 2 ^ 64 * 3 + 2 ^ 72 * joins.toNat, u)
theorem Takes.starts (h : M.Takes task view S key ρ) (hS : Suits M.T G M.X.K) (hv : view.length = 64) (hl : task.length < 2 ^ 60) {jn : Bool} (hj : jn ↔ M.i ∉ S) (s) :
    Hop.eval M.octet (startOn M.pk M.i p (M.partsOf view S key ρ) s (some key) jn key.committee ρ) = .start p (.reshare S key ρ) s (M.partsOf view S key ρ) := by
  have nm := h.names hS hv hl
  unfold startOn
  rw [if_pos ⟨h.apart, fun _ => by rw [partsOf, parts_move]; rfl, nm.1, nm.2.1⟩, h.shape hS hv]
  dsimp only
  rw [Hop.eval_map, move_keyHash]
  refine if_pos ⟨by rw [partsOf, parts_move]; rfl, hj, ?_⟩
  rw [partsOf, parts_move]
  exact fun e => h.hashes (List.ofFn_injective e)
/-- The process does not start, or the task is one that the code takes. -/
theorem move_refused (Wp : WishPart) (Fp : FurtherPart) (hS : Suits M.T G M.X.K) {k : Option KeyInfo} {jn : Bool} {ρ₀ s} (n3 : jn ∨ part task 1 = [3])
    (hk : ∀ key ∈ k, ρ₀ = key.committee) (no : d'.procs p = none → ∀ key ∈ k, ∀ S, M.Takes task (part task 5) S key ρ → ¬ (jn ↔ M.i ∉ S)) :
    M.runs b (d'.step M.i (wire G) (.inr (Hop.eval M.octet (startOn M.pk M.i p ((decodeParts task).getD []) s k jn ρ₀ ρ)))) = (({}, d'), b) := by
  unfold startOn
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
  rw [Hop.eval_map, move_keyHash]
  split_ifs with v
  swap; · exact move_self ..
  rw [Desk.step]
  split
  swap; · rfl
  by_cases w : d'.procs p = none ∧ (Task.reshare S key ρ : MoulinMajority.Task G).Ok ∧ M.i ∈ everyone (Task.reshare S key ρ : MoulinMajority.Task G)
  swap; · rw [if_neg w]; rfl
  rw [if_pos w]
  have ok := w.2.1
  have olds : (G.members key.committee).Nonempty := ok.2.1.mono ok.1
  rw [move_bind, (Wp G M b).1 _ _ (admits_plain ..).1 (admits_plain ..).2, eval_admits Fp hS b (.reshare S key ρ) _ _ olds ok.2.2.2.2.2]
  dsimp only
  rw [if_pos]; · rfl
  intro ad
  obtain ⟨a₁, -, a₂⟩ := of_decide_eq_true ad
  replace a₁ := a₁.trans (M.cx_of (ρ := key.committee) olds)
  replace a₂ := a₂.trans (M.cx_of (ρ := ρ) ok.2.2.2.2.2)
  refine no w.1 key rfl S ⟨c.1, ok, fun z => v.2.2 (by rw [a₁, a₂, z]), ?_⟩ v.2.1
  rw [parts_move, ← v.1, ← a₂, ← show ps.getD 3 [] = _ from a₁, Moulin.part, a, Option.getD_some, ← en, ← ep]
  exact (Byte.decode_sound _ _ a).symm
theorem move_draw {jn : Bool} : M.spot (.draw M.hedge (moveSource period u jn)) =
    first 64 (M.X.prfOf (List.ofFn M.hedge) "sealed draw" [[3, if jn then 1 else 0], le 8 period, List.ofFn u]) := by
  have := period.2
  have e : M.T.input M.pk (.draw M.hedge (moveSource period u jn) : Spot G) = some (Sealed.OnBytes.prfIn M.hedge "sealed draw" [[3, if jn then 1 else 0], le 8 period, List.ofFn u]) := by
    have f : ∀ j : ℕ, j ≤ 1 → period.val + 2 ^ 64 * 3 + 2 ^ 72 * j < 2 ^ 80 ∧ (period.val + 2 ^ 64 * 3 + 2 ^ 72 * j) / 2 ^ 64 = 3 + 256 * j ∧
        (period.val + 2 ^ 64 * 3 + 2 ^ 72 * j) / 2 ^ 72 = j ∧ (period.val + 2 ^ 64 * 3 + 2 ^ 72 * j) % 2 ^ 64 = period.val := fun j _ => by omega
    obtain ⟨f₁, f₂, f₃, f₄⟩ := f jn.toNat (Bool.toNat_le jn)
    refine (if_pos f₁).trans ?_
    show some (Sealed.OnBytes.prfIn _ _ [[Fin.ofNat 256 ((period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) / 2 ^ 64), Fin.ofNat 256 ((period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) / 2 ^ 72)],
      le 8 ((period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) % 2 ^ 64), _]) = _
    rw [f₂, f₃, f₄]; cases jn <;> rfl
  show Hop.eval M.octet ((M.T.input M.pk (.draw M.hedge (moveSource period u jn) : Spot G)).elim _ _) = _
  rw [e]; rfl
theorem move_period {jn : Bool} : (moveSource period u jn).1 % 2 ^ 64 = period := by
  have := period.2
  show (period.val + 2 ^ 64 * 3 + 2 ^ 72 * jn.toNat) % 2 ^ 64 = period.val
  omega
theorem move_brief (hS : Suits M.T G M.X.K) (j) : Brief [M.pk j] := ⟨by simp, fun q m => by rw [List.mem_singleton.1 m, show (M.pk j).length = 1568 from hS.sized.key _]; decide⟩
theorem move_drawn (hS : Suits M.T G M.X.K) {jn : Bool} {R : Reading G} (hX : R.X = M.X) (hp : R.purpose = [3, if jn then 1 else 0]) (hk : R.key M.i = M.pk M.i) (keys) :
    MoulinSealed.drawnBytes R M.i keys M.hedge (period, u) = let s := moveSource period u jn
      List.ofFn (M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64))) ++ List.ofFn (Move.secretOf M s) := by
  have dr : R.point (.draw M.hedge (period, u)) = M.spot (.draw M.hedge (moveSource period u jn)) := by rw [move_draw, ← hp, ← hX]; rfl
  have no (z) : M.spot (.nonce z M.i period) = R.point (.nonce z M.i period) := by
    have e : M.T.input M.pk (.nonce z M.i period : Spot G) = some _ := if_pos ⟨move_brief hS _, period.2⟩
    show Hop.eval M.octet ((M.T.input M.pk (.nonce z M.i period : Spot G)).elim _ _) = _
    rw [e, ← hk]; obtain ⟨X, _⟩ := R; subst hX; rfl
  have se (z) : M.spot (.secret z M.i period) = R.point (.secret z M.i period) := by
    have e : M.T.input M.pk (.secret z M.i period : Spot G) = some _ := if_pos ⟨move_brief hS _, period.2⟩
    show Hop.eval M.octet ((M.T.input M.pk (.secret z M.i period : Spot G)).elim _ _) = _
    rw [e, ← hk]; obtain ⟨X, _⟩ := R; subst hX; rfl
  dsimp only [Move.secretOf]
  rw [move_period, no, se, ← dr]; rfl
theorem move_nonce (Fp : FurtherPart) (b : Wallet G) (κ s) : M.asks b (.old κ (.nonce s)) = M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64)) := by
  rw [(Fp G M b).2.2.2.2]; rfl
theorem listed_key (hS : Suits M.T G M.X.K) {j} (hj : j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) :
    listedKey ρ (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ) j = M.pk j := by
  unfold listedKey; split
  · next c => exact key_in hS (mem_filter.2 ⟨mem_univ _, c⟩)
  · next c => exact key_in hS (ok.1 ((mem_union.1 hj).resolve_right fun m => c (mem_filter.1 m).2))
theorem move_coins (hS : Suits M.T G M.X.K) {parts} (nm : Names M.cx (bare (.reshare S key ρ : MoulinMajority.Task G)) parts) (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok)
    (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) {j} (hj : j ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) (l sv) :
    M.more l (.coins sv ⟨bare (.reshare S key ρ), parts⟩ M.i j) =
      Moulin.ShutKey.coins M.X (.reshare S key ρ) parts (List.ofFn sv) (listedKey ρ (M.T.bytes M.pk key.committee) (M.T.bytes M.pk ρ)) M.i j := by
  have e : further M.pk M.cx (fun m => (l.lookup m).getD []) (.coins sv ⟨bare (.reshare S key ρ), parts⟩ M.i j) = some _ := if_pos ⟨nm, hi, hj, move_brief hS _⟩
  have nu (k) : (Task.reshare S key ρ : MoulinMajority.Task G).number k = Sealed.OnBytes.Moves.number (bare (.reshare S key ρ : MoulinMajority.Task G)).receivers k := by
    show (if k ∈ G.members ρ then _ else _) = _ + if k ∈ G.members ρ then _ else _
    split <;> omega
  show Hop.eval M.octet ((further M.pk M.cx (fun m => (l.lookup m).getD []) (.coins sv ⟨bare (.reshare S key ρ), parts⟩ M.i j)).elim _ _) = _
  rw [e, Moulin.ShutKey.coins, nu, nu, listed_key hS hj ok, ← Fixed.ofFn_first]
  funext k
  simp only [Rust.fix]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
/-- The ciphertext to j on the draw s, and its secret. -/
def moveSent (M : Machine G) (l : Tops) (s : Source) (t : Deal G) (j : Party G) : Ct × Sealed.OnBytes.Moves.Short := encaps M.X.K (M.pk j) (M.more l (.coins (Move.secretOf M s) t M.i j))
theorem move_sends (Fp : FurtherPart) (s : Source) (t : Deal G) : ∀ (l : List (Party G)) (b : Wallet G), b.pk = M.pk → M.runs b (l.mapM fun j => wish (.send s t j)) =
    (l.map fun j => (M.moveSent b.tops s t j).1, { b with made := b.made ++ l.map fun j => ((j, (M.moveSent b.tops s t j).1), (M.moveSent b.tops s t j).2) })
  | [], b, _ => by simp only [List.map_nil, List.append_nil]; rfl
  | j :: l, b, h => by
    have e : M.runs b (wish (.send s t j)) = ((M.moveSent b.tops s t j).1, { b with made := b.made ++ [((j, (M.moveSent b.tops s t j).1), (M.moveSent b.tops s t j).2)] }) := by
      rw [(Fp G M b).2.2.2.1, h]; rfl
    rw [List.mapM_cons, move_bind, e, move_bind, move_sends Fp s t l _ (by exact h)]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]; rfl
theorem Takes.runs (h : M.Takes task view S key ρ) (Wp : WishPart) (Fp : FurtherPart) (hS : Suits M.T G M.X.K) (hv : view.length = 64) (hl : task.length < 2 ^ 60) (kp : M.Keeps b)
    (fr : d'.procs p = none) (hi : M.i ∈ everyone (.reshare S key ρ : MoulinMajority.Task G)) {v κ} (s : Source)
    (hd : d'.holds M.i (wire G) (.reshare S key ρ) (M.partsOf view S key ρ) = some (v, κ)) :
    let t : MoulinMajority.Task G := .reshare S key ρ; let ps := M.partsOf view S key ρ; let l := greeted t M.i; let y := M.moveSent b.tops s ⟨bare t, ps⟩
    let n := M.spot (.nonce (M.spot (.draw M.hedge s)) M.i (s.1 % 2 ^ 64))
    M.runs b (d'.step M.i (wire G) (.inr (.start p t s ps))) = (({ word := .nonce n, cts := l.map fun j => (y j).1, trusts := if M.i ∈ S then none else some (view, key) },
      { d' with procs := update d'.procs p (some ⟨{ t := t, source := s, nonce := n, parts := ps }, κ, v, fun j => ((l.zip (l.map fun j => (y j).1)).lookup j).getD 0⟩) }),
      { b with made := b.made ++ l.map fun j => ((j, (y j).1), (y j).2) }) := by
  intro t ps l y n
  have nm := h.names hS hv hl
  simp only [Desk.step, t, ps, hd]
  rw [if_pos ⟨fr, h.ok, hi⟩, move_bind, (Wp G M b).1 _ _ (admits_plain ..).1 (admits_plain ..).2, eval_admits Fp hS b (.reshare S key ρ) _ _ h.olds h.ok.2.2.2.2.2]
  dsimp only
  rw [if_neg (not_not.2 (decide_eq_true ⟨nm.2.2.2.2.2.1, by rw [partsOf, parts_move]; rfl, nm.2.2.2.2.2.2 rfl⟩)), move_bind,
    (Wp G M b).1 _ (wish (.old κ (.nonce s))) (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩, move_bind, move_sends Fp _ _ _ b kp.2, ← move_greeted h.ok hi,
    show (wire G).shape (M.partsOf view S key ρ) (Task.reshare S key ρ : MoulinMajority.Task G).committee (target (.reshare S key ρ : MoulinMajority.Task G)) = _ from h.shape hS hv, show Hop.eval (M.asks b) (wish (.old κ (.nonce s))) = n from move_nonce Fp b κ s]
  rfl
end Machine
end Refine.MoulinSealedBound.Moves
