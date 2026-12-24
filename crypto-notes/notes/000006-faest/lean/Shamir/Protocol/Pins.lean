import Shamir.Protocol.Layout
import Shamir.Spec.Pins
import Shamir.Protocol.SanityBroken
import Shamir.Protocol.Sanity
import Shamir.Protocol.Histories
import Shamir.Protocol.Basic
/-! The statements of Shamir/Spec/Pins.lean. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Prog hiding pure bind
open List (finRange range)
namespace Pins
open Games Lock Broken
variable {n : Nat}

/-! ## The box -/

theorem hide_withInputs (x : Fin n → Input) (h : List (Action n)) : (h.map (Action.withInputs x)).map Action.hide = h.map Action.hide := by
  rw [List.map_map]; exact List.map_congr_left fun a _ => by cases a <;> rfl

theorem findSome_congr {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.findSome?_cons, h a (.head _), ih fun b m => h b (.tail _ m)]

theorem once : BoxRunsOnce := fun n corrupt R P coins S h o e => by
  refine ⟨?_, ?_, fun later => ?_⟩
  · obtain ⟨k, -, ha⟩ := List.exists_of_findSome?_eq_some e
    split at ha
    · next a => exact Hist.allJoined_iff.1 (Hist.allJoined_mono (List.take_prefix k h) a)
    · cases ha
  · obtain ⟨k, -, ha⟩ := List.exists_of_findSome?_eq_some e
    split at ha
    · next a =>
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ha
      refine ⟨x, congrArg (fun u => P.run (R.inputs P u) coins) (funext fun i => ?_)⟩
      cases c : corrupt i
      · simp only [inputOf, Hist.joined_of_all (List.take_prefix k h) a c]
      · rfl
    · cases ha
  · unfold boxOutput at e ⊢
    rw [show (h ++ later).length + 1 = h.length + 1 + later.length by simp; omega, List.range_add, List.findSome?_append,
      findSome_congr (g := _) fun k m => by rw [List.take_append_of_le_length (by simp at m; omega)], e]
    rfl

theorem blind : SimulatorIsBlind := fun n corrupt R P coins S h x => by
  refine ⟨fun hP => ?_, fun e => ?_⟩
  · simp only [boxOutput, List.length_map]
    congr 1; funext k
    rw [← allJoined_hide, ← allJoined_hide corrupt (h.take k), ← List.map_take, hide_withInputs]
    congr 2; funext y
    exact hP _ _ fun i c => by simp [c]
  · simp only [ideal, e, hide_withInputs]

theorem priv : OutputsArePrivate := fun n R Q o a b => by
  refine ⟨rfl, ?_⟩
  simp only [Roles.only, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases (o.given a)[b]? <;> cases Q (R.receiver a b) <;> simp

theorem deliver : ChannelsDeliver := fun n corrupt i c m h => by
  simp only [viewAfter, List.foldl, Net.act, Net.view, h, Option.none_or]
  cases e : corrupt c
  · simp only [Net.trace, Proc.run, Option.elim, ite_true, Bool.false_eq_true, ite_false, and_self]
    rw [ite_eq_right]; simp
  · simp only [Net.trace, Net.push, Proc.run, Option.elim, ite_true, and_self]
    rw [ite_eq_left]
    · simp
    · simp; exact fun x => (Decidable.em _).symm

/-! ## Leaks -/

def inSlot (a : Party) (b : Bool) : Input := fun a' => if a' = a then [b] else []

theorem loses_of (Φ : Frame 3) (π : Protocol 3) (a : Party) (E : Setting 3) (few : E.corrupt.size ≤ Φ.d)
    (acts : Bool → List (Action 3)) (last : Action 3) (guess : (Fin 3 → Fin 3 → List Msg) → Bool)
    (same : (acts false).map Action.hide = (acts true).map Action.hide)
    (right : ∀ σ b, guess (E.real π Φ.ids σ ([] ++ acts b ++ [last])).messages = b) : Loses Φ π (slotProgram a) := fun sim ε nc re => by
  have h := (re.close E (.unif 1 fun i => script (fun v => guess v.messages == (i = 1)) (acts (i = 1)) last) few).1
  rw [no_collision nc, real_eq, Frame.idealProb, Broken.ideal_eq] at h
  simp only [val, val_script, right] at h
  rw [avg_congr (g := fun _ => 1) fun σ => ?_, avg_const,
    avg_congr (g := fun _ => 1 / 2) fun σ => (avg_congr (g := fun _ => 1 / 2) fun c => ?_).trans (avg_const _), avg_const] at h
  · grind
  · have e : ([] ++ acts false ++ [last]).map Action.hide = ([] ++ acts true ++ [last]).map Action.hide := by simp [same]
    have b := box_hide (corrupt := E.corrupt) (R := Φ.roles) (P := slotProgram a) (coins := c) (S := sim E (cut Φ.ids Φ.length σ))
      (fun _ => rfl) e
    rw [avg_two]
    simp only [show decide ((0 : Fin 2) = 1) = false from rfl, decide_true, ideal, e, b]
    generalize guess _ = x
    cases x <;> simp [ind] <;> decide +kernel
  · exact (avg_congr fun i => ind_true (by simp)).trans (avg_const _)

def one : Setting 3 := ⟨fun i => i = 1, fun _ _ => (0, 0), fun _ _ _ => false⟩
def two : Setting 3 := ⟨fun i => i ≠ 0, fun _ _ => (0, 0), fun _ _ _ => false⟩

def oneActs (x : Input) : List (Action 3) := [.join 0 [] x, .join 2 [] fun _ => [],
  .send 1 0 [], .send 1 2 [], .deliver 0 2, .deliver 2 0, .send 1 0 []]
def twoActs (x : Input) : List (Action 3) := [.join 0 [] x, .send 1 0 [], .send 2 0 [], .send 1 0 []]

def heard (m : Fin 3 → Fin 3 → List Msg) (j : Fin 3) : Bool := (m 0 j)[2]? = some [1]

theorem heard_of {m j b} (h : (m 0 j)[2]? = some [GF.ofBool b]) : heard m j = b := by
  have z : (0 : K) ≠ 1 := by decide
  cases b <;> simp [heard, h, GF.ofBool, z]

theorem slot_bit (a b) : (inSlot a b a).getD 0 false = b := by simp [inSlot]

theorem told_one (a s g ids σ x) : ∃ seed, ((one.real (tell a s g) ids σ ([] ++ oneActs x ++ [.deliver 2 0])).messages 0 1)[2]? =
    some [.ofBool (g ((x a).getD 0 false) (one.streams σ s seed 0) 1)] := ⟨_, rfl⟩

theorem told_two (a s g ids σ x) : ∃ seed, ∀ j, j ≠ 0 → ((two.real (tell a s g) ids σ ([] ++ twoActs x ++ [.send 2 0 []])).messages 0 j)[2]? =
    some [.ofBool (g ((x a).getD 0 false) (two.streams σ s seed 0) j)] := ⟨_, fun j h => by
  match j, h with
  | 1, _ => rfl
  | 2, _ => rfl⟩

theorem slots : EverySlotIsSecret := fun Φ a hd =>
  loses_of Φ _ a one hd (fun b => oneActs (inSlot a b)) (.deliver 2 0) (heard · 1) rfl fun σ b => by
    obtain ⟨_, e⟩ := told_one a (.own 0) (fun x _ _ => x) Φ.ids σ (inSlot a b)
    rw [heard_of e, slot_bit]

theorem held_loses (Φ : Frame 3) (a s) (hd : Φ.d = 1) (k : hidden one.corrupt s = false) :
    Loses Φ (tell a s fun x r j => j = 1 && (x ^^ r)) (slotProgram a) :=
  loses_of Φ _ a one (Nat.le_of_eq hd.symm) (fun b => oneActs (inSlot a b)) (.deliver 2 0) (heard · 1) rfl fun σ b => by
    obtain ⟨_, e⟩ := told_one a s (fun x r j => j = 1 && (x ^^ r)) Φ.ids σ (inSlot a b)
    rw [heard_of e, slot_bit]
    simp only [Setting.streams, k]
    simp [one]

theorem split_loses (Φ : Frame 3) (a) (hd : Φ.d = 2) : Loses Φ (tell a (.own 0) fun x r j => (j = 2 && x) ^^ r) (slotProgram a) :=
  loses_of Φ _ a two (Nat.le_of_eq hd.symm) (fun b => twoActs (inSlot a b)) (.send 2 0 []) (fun m => heard m 1 ^^ heard m 2) rfl fun σ b => by
    obtain ⟨_, e⟩ := told_two a (.own 0) (fun x r j => (j = 2 && x) ^^ r) Φ.ids σ (inSlot a b)
    rw [heard_of (e 1 (by decide)), heard_of (e 2 (by decide)), slot_bit]
    cases b <;> simp

/-! ## A private output -/

def coinOut (b : Bool) : Output := ⟨[], fun a => if a = 0 then [b] else []⟩

def matched (v : View 3 Output) : Bool := match v.status 0 with | .output o => o.given 0 == [heard v.messages 1] | _ => false

theorem avg_bit (f : BitVec 1 → Rat) : avg f = (f 0 + f 1) / 2 := by
  rw [← avg_bij (fun i : Fin 2 => BitVec.ofFin i) (by decide) (by decide) f, avg_two]; rfl

theorem shout_loses : PrivateOutputLeakLoses := fun Φ hd hr sim ε nc re => by
  have h := (re.close one (script matched (oneActs fun _ => []) (.deliver 2 0)) hd).1
  rw [no_collision nc, real_eq, Frame.idealProb, Broken.ideal_eq] at h
  simp only [val_script] at h
  rw [avg_congr (g := fun _ => 1) fun σ => ind_true ?_, avg_const] at h
  · refine (by grind : ∀ x e : Rat, 1 ≤ x + (e + 0) → x ≤ 1 / 2 → 1 / 2 ≤ e) _ _ h (avg_le fun σ => ?_)
    have l (b) : Φ.roles.only one.corrupt (coinOut b) = coinOut false := by
      simp only [Roles.only, coinOut]; congr 1; funext a; split <;> simp [*, one]
    have m (b) : (Φ.roles.only (· = 0) (coinOut b)).given 0 = [b] := by simp [Roles.only, coinOut, hr]
    generalize sim one _ = S, ([] ++ oneActs (fun _ => []) ++ [Action.deliver 2 0]) = H
    have key (c : BitVec 1) (k : matched (ideal one.corrupt Φ.roles privateCoin c S H) = true) :
        heard (S.view (H.map Action.hide) (some (coinOut false))).messages 1 = c.getLsbD 0 := by
      cases b : boxOutput one.corrupt Φ.roles privateCoin c S H with
      | none =>
        simp only [matched, ideal, b] at k
        revert k; generalize View.status (n := 3) (α := Unit) _ 0 = s
        cases s <;> simp
      | some o =>
        cases box_const (c := coinOut (c.getLsbD 0)) (fun _ => rfl) b
        simp only [matched, ideal, b, Option.map_some, l] at k
        revert k; generalize View.status (n := 3) (α := Unit) _ 0 = s
        cases s <;> simp only [m] <;> simp
        exact Eq.symm
    refine Rat.le_trans (avg_mono (α := BitVec 1) fun c => ind_mono (key c)) ?_
    rw [avg_bit]
    generalize heard _ 1 = y
    cases y <;> simp [ind] <;> decide +kernel
  · have a : ∃ r, ((one.real shout Φ.ids (cut Φ.ids Φ.length σ) ([] ++ (oneActs fun _ => []) ++ [.deliver 2 0])).messages 0 1)[2]? = some [.ofBool r] ∧
        (one.real shout Φ.ids (cut Φ.ids Φ.length σ) ([] ++ (oneActs fun _ => []) ++ [.deliver 2 0])).status 0 = .output (coinOut r) :=
      ⟨_, rfl, rfl⟩
    obtain ⟨r, e, s⟩ := a
    simp only [matched, s, heard_of e]; simp [coinOut]

/-! ## The finder -/

theorem clash_cases {G : Committee n} (F : Full G) : F.clash = ([], []) ∨ ∃ r i j, (F.op r matches .compare) ∧ F.corrupt i = false ∧
    F.corrupt j = false ∧ F.clash = ((F.state r i).published, (F.state r j).published) := by
  unfold Full.clash
  dsimp only
  cases e : List.find? _ _ with
  | none => exact .inl rfl
  | some x =>
    have := List.mem_of_find?_eq_some e
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true'] at this
    obtain ⟨r, ⟨-, c⟩, i, ⟨-, hi⟩, j, ⟨-, hj⟩, rfl⟩ := this
    exact .inr ⟨r, i, j, c, hi, hj, rfl⟩

theorem finder : FinderReturnsPublished := fun _ _ _ _ _ _ _ _ => clash_cases _

theorem inbox_zero {G : Committee n} (F : Full G) (z : ∀ c i, ∀ m ∈ F.sent c i, ∀ y ∈ m, y = 0) {r i c} (h : F.corrupt c = true) (key) :
    F.inbox r i c key = 0 := by
  have all : ∀ y ∈ F.got r c i, y = 0 := fun y hy => by
    unfold Full.got at hy
    split at hy
    · rw [List.getD_eq_getElem?_getD] at hy
      cases e : (F.sent c i)[G.place F.path c i r]? with
      | none => simp [e] at hy
      | some m => exact z c i m (List.mem_of_getElem? e) y (by simpa [e] using hy)
    · cases hy
  rw [Full.inbox, Full.message_corrupt h, readKey]
  split
  · rw [List.getD_eq_getElem?_getD]
    cases e : (F.got r c i)[(G.keys (F.op r) c i).idxOf key]? with
    | none => rfl
    | some y => exact all y (List.mem_of_getElem? e)
  · rfl

theorem published_zero {G : Committee n} (F : Full G) (z : ∀ c i, ∀ m ∈ F.sent c i, ∀ y ∈ m, y = 0) (r i j) :
    (F.state r i).published = (F.state r j).published := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Full.state_succ', Full.state_succ', Full.update_published, Full.update_published]
    have me (k) : (F.me r k).published = (F.state r k).published := rfl
    rw [me, me, ih]
    refine congrArg _ ?_
    have same (key) (f : ∀ j, F.forces r j = false) (k : ∀ c j, key ∈ G.keys (F.op r) c j)
        (e : ∀ c, (F.me r c).content (F.op r) i key = (F.me r c).content (F.op r) j key) (A) :
        (F.inbox r i).total A key = (F.inbox r j).total A key := by
      unfold Inbox.total
      refine congrArg sum (funext fun c => ?_)
      by_cases h : F.corrupt c = true
      · rw [inbox_zero F z h, inbox_zero F z h]
      · have h : F.Honest c := by simpa using h
        rw [Full.inbox_honest h (f i), Full.inbox_honest h (f j), ite_eq_left (k c i), ite_eq_left (k c j), e]
    cases e : F.op r with
    | layer ps king via u =>
      simp only [Full.added]
      refine congrArg _ (Three.pack_congr fun p hp => congrArg _ (same _ (fun j => by simp [Full.forces, e]) (fun c j => ?_)
        (fun c => by simp [e, Me.content, toKings_masked hp]) _))
      rw [e]
      have := List.mem_filter.1 hp
      exact List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨this.1, by simp [this.2]⟩, rfl⟩)
    | reshare q p ps s =>
      simp only [Full.added]
      refine List.map_congr_left fun k hk => same _ (fun j => by simp [Full.forces, e]) (fun c j => ?_) (fun c => by simp only [e, Me.content]) _
      rw [e]
      exact List.mem_map.2 ⟨k, hk, rfl⟩
    | _ => simp only [Full.added]

theorem zeros : ZerosNeverClash := fun n G inputs choice E σ h out z => by
  show Full.clash _ = _
  unfold Full.clash
  dsimp only
  rw [List.find?_eq_none.2]
  · rfl
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨r, -, i, -, j, -, rfl⟩ := hx
  rw [published_zero _ z r i j]; simp

/-! ## Hidden masks -/

section
variable (a : Party) (s : StreamId 3) (g : Bool → Bool → Fin 3 → Bool)

def bodyOf (x : Fin 3 → Input) (τ : Fin 3 → Streams 3) (i : Fin 3) : Proc 3 Output := tell a s g i [] (x i) (τ i)

def copy (ids : List (StreamId 3)) (E : Setting 3) (σ : Streams 3) : Simulator 3 where
  supply _ := some fun _ => []
  view h _ :=
    let v := play E ids (bodyOf a s g (fun _ _ => []) (streamsAfter E ids σ h)) h
    ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()⟩
  pair _ _ := ([], [])

theorem play_tell (E : Setting 3) (ids x x' τ τ' h)
    (e : E.corrupt 0 = false → ∀ j, E.corrupt j = true → g ((x 0 a).getD 0 false) (τ 0 s 0) j = g ((x' 0 a).getD 0 false) (τ' 0 s 0) j) :
    play E ids (bodyOf a s g x τ) h = play E ids (bodyOf a s g x' τ') h ∧
      ∀ i o, (play E ids (bodyOf a s g x' τ') h).status i = .output o → o = ⟨[], fun _ => []⟩ := by
  have b := start_bisim E ids h (fun i _ _ _ => bodyOf a s g x τ i) (fun i _ _ _ => bodyOf a s g x' τ' i) E.expand E.expand
    (fun _ j _ m m' => if E.corrupt j then m = m' else m.length = m'.length) (fun _ s t => s = t ∧ ∀ o, t = .output o → o = ⟨[], fun _ => []⟩)
    (fun _ => ⟨rfl, nofun⟩) (fun _ => ⟨rfl, nofun⟩) (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ e => e)
    fun _ i hi q q' r => by
      have em (j) : (q' j).isEmpty = (q j).isEmpty := (r j).isEmpty
      have one (j) : Rel (fun _ m m' => if E.corrupt j then m = m' else m.length = m'.length)
          ((if i = 0 ∧ j ≠ 0 then some [GF.ofBool (g ((x i a).getD 0 false) (τ i s 0) j)] else none).toList ++ [])
          ((if i = 0 ∧ j ≠ 0 then some [GF.ofBool (g ((x' i a).getD 0 false) (τ' i s 0) j)] else none).toList ++ []) := by
        by_cases c : i = 0 ∧ j ≠ 0
        · rw [ite_eq_left c, ite_eq_left c]
          obtain ⟨rfl, -⟩ := c
          refine .cons ?_ .nil
          split
          · next c => rw [e hi j c]
          · exact Eq.refl 1
        · rw [ite_eq_right c, ite_eq_right c]; exact .nil
      simp only [bodyOf, tell, Proc.run, em]
      split
      · exact ⟨one, trivial, fun _ e => by cases e; rfl⟩
      · exact ⟨one, trivial, nofun⟩
  exact ⟨Broken.view_ext _ _ b.1 fun i => (b.2 i).1, fun i => (b.2 i).2⟩

theorem worlds (Φ : Frame 3) (E : Setting 3) (σ σ' coins h)
    (e : Ready E h → E.corrupt 0 = false → ∀ j, E.corrupt j = true →
      g ((inputOf h 0 a).getD 0 false) (streamsAfter E Φ.ids σ h 0 s 0) j = g false (streamsAfter E Φ.ids σ' h 0 s 0) j) :
    E.real (tell a s g) Φ.ids σ h = ideal E.corrupt Φ.roles (slotProgram a) coins (copy a s g Φ.ids E σ') h := by
  have S := setupStep 3 E Φ.ids h
  let body := bodyOf a s g (fun _ _ => []) (streamsAfter E Φ.ids σ' h)
  have e1 : E.real (tell a s g) Φ.ids σ h = play E Φ.ids body h := by
    rw [S.real]
    by_cases r : Ready E h
    · exact (play_tell a s g E Φ.ids (inputOf h) (fun _ _ => []) (streamsAfter E Φ.ids σ h) (streamsAfter E Φ.ids σ' h) h (e r)).1
    · exact (S.idle r _ _).1
  have v (out) : (copy a s g Φ.ids E σ').view (h.map Action.hide) out = (copy a s g Φ.ids E σ').view h out := by
    simp only [copy, S.hide, Hist.streams_hide]
  simp only [e1, ideal, v]
  refine Broken.view_ext _ _ rfl fun i => ?_
  generalize b : boxOutput E.corrupt Φ.roles (slotProgram a) coins (copy a s g Φ.ids E σ') h = out
  simp only [copy]
  cases st : (play E Φ.ids body h).status i with
  | waiting => rfl
  | stopped => rfl
  | output o =>
    have r : Ready E h := Classical.byContradiction fun r => (S.idle r body body).2 i o st
    cases (play_tell a s g E Φ.ids _ _ _ _ h fun _ _ _ => rfl).2 i o st
    cases out with
    | none =>
      have := List.findSome?_eq_none_iff.1 b h.length (by simp)
      simp [r.1, copy] at this
    | some o => cases box_const (c := ⟨[], fun _ => []⟩) (fun _ => rfl) b; rfl

theorem wins_of (Φ : Frame 3) (m : s ∈ Φ.ids) (l : 0 < Φ.length) (held : s.heldBy 0 = true)
    (H : ∀ corrupt : Members 3, corrupt.size ≤ Φ.d → corrupt 0 = false → ∃ t : Bool, (t = true → hidden corrupt s = true) ∧
      ∀ x r j, corrupt j = true → g x (r ^^ (t && x)) j = g false r j) : Wins Φ (tell a s g) (slotProgram a) := by
  have nc : NoCollisions Φ (copy a s g Φ.ids) := fun _ _ _ _ => .inl rfl
  have same (E : Setting 3) (Z) (few : E.corrupt.size ≤ Φ.d) :
      Φ.realProb (tell a s g) E Z ≤ Φ.idealProb (slotProgram a) (copy a s g Φ.ids E) E.corrupt Z + (0 + 0) ∧
      Φ.idealProb (slotProgram a) (copy a s g Φ.ids E) E.corrupt Z ≤ Φ.realProb (tell a s g) E Z + (0 + 0) := by
    let w (σ : BitVec (Φ.ids.length * Φ.length)) :=
      ideal E.corrupt Φ.roles (slotProgram a) (0 : BitVec 0) (copy a s g Φ.ids E (cut Φ.ids Φ.length σ))
    let w' (σ : BitVec (Φ.ids.length * Φ.length)) := E.real (tell a s g) Φ.ids (cut Φ.ids Φ.length σ)
    have c := close_of_det (w := w) (w' := w') (cl := fun _ _ => False) (ε := 0) (fun D b => by
      have x := by_histories (w := w) (w' := w') (fun _ _ => False) (h₀ := []) (fun h Q _ hQ => by
        obtain ⟨t, ht, hg⟩ : ∃ t : Bool, (t = true → hidden E.corrupt s = true) ∧
            (E.corrupt 0 = false → ∀ x r j, E.corrupt j = true → g x (r ^^ (t && x)) j = g false r j) := by
          cases c : E.corrupt 0
          · obtain ⟨t, u, v⟩ := H _ few c; exact ⟨t, u, fun _ => v⟩
          · exact ⟨false, nofun, nofun⟩
        obtain ⟨δ, hδ⟩ := (streamsUniform 3 Φ.length Φ.ids).2 fun _ _ => t && (inputOf h 0 a).getD 0 false
        rw [← Reg.xor_right δ fun σ => ind (Q (w' σ))]
        refine avg_mono fun σ => ind_mono fun q => hQ _ _ (fun p _ sp => worlds a s g Φ E _ _ _ p fun r c j hj => ?_) q.1
        rw [← hg c ((inputOf p 0 a).getD 0 false) _ j hj]
        congr 1
        have i : inputOf h 0 = inputOf p 0 := by simp only [inputOf, Hist.joined_of_all sp r.1 c]
        simp only [streamsAfter, Setting.streams]
        split
        · rw [(streamsUniform 3 Φ.length Φ.ids).1, hδ s m 0 l, i]
        · next k => cases t
                    · simp
                    · exact absurd (ht rfl) k) D b
      have y := chance_le w (fun _ _ => False) D [] b
      grind) Z
    rw [Frame.idealProb, Broken.ideal_eq, real_eq]
    have z : ∀ σ, (avg fun coins : BitVec (slotProgram a).coins => val (ideal E.corrupt Φ.roles (slotProgram a) coins
        (copy a s g Φ.ids E (cut Φ.ids Φ.length σ))) (fun r => ind (r.1 = true)) Z []) = val (w σ) (fun r => ind (r.1 = true)) Z [] :=
      fun σ => (avg_congr fun c => by rw [show c = (0 : BitVec 0) from BitVec.of_length_zero ..]).trans (avg_const _)
    simp only [z]
    simpa only [ind_false not_false, val_const, avg_const] using c
  refine ⟨copy a s g Φ.ids, nc, fun i _ x τ τ' e => ?_, fun E Z few => ?_, fun E Z few => ?_,
    fun E σ σ' c h e => worlds a s g Φ E σ σ' c h fun r => by simp [r.1] at e⟩
  · unfold tell
    congr 1; funext j
    split
    · next c => rw [e s m (c.1 ▸ held) 0 l]
    · rfl
  · simp only [no_collision nc]; exact same E Z few
  · have := (same E Z few).2
    rw [Frame.idealProb, Broken.ideal_eq] at this
    rw [Broken.ideal_eq]
    simpa [copy, Frame.collides, Rat.add_zero] using this

end

theorem members (c : Members 3) : c = fun i : Fin 3 => [c 0, c 1, c 2].getD i.val false := funext fun i => by
  match i with | 0 => rfl | 1 => rfl | 2 => rfl

theorem masks : MasksMustBeHidden := fun Φ a hd => by
  refine ⟨fun s m => held_loses Φ a s hd ?_, fun s m i l => wins_of a s _ Φ i l ?_ fun c few z => ⟨c 1, ?_, ?_⟩⟩
  · revert s; decide
  · clear i; revert s; decide
  · clear i
    rw [hd, members c] at few
    rw [members c]
    rw [z] at few ⊢
    revert few s
    generalize c 1 = u, c 2 = v
    revert u v; decide
  · intro x r j hj
    by_cases e : j = 1
    · subst e; rw [hj]; cases x <;> cases r <;> rfl
    · simp [e]

theorem counts : CorruptionsCount := fun Φ a => by
  refine ⟨split_loses Φ a, fun hd i l => wins_of a _ _ Φ i l rfl fun c few z => ⟨c 2, fun _ => ?_, fun x r j hj => ?_⟩⟩
  · simp only [hidden, StreamId.heldBy, List.all_eq_true]
    intro k _
    by_cases e : (0 : Fin 3) = k
    · subst e; simp [z]
    · simp [e]
  · rw [hd, members c] at few
    rw [members c] at hj
    revert few hj x r j
    generalize c 0 = t, c 1 = u, c 2 = v
    revert t u v; decide

end Pins

theorem boxRunsOnce : BoxRunsOnce := Pins.once
theorem simulatorIsBlind : SimulatorIsBlind := Pins.blind
theorem outputsArePrivate : OutputsArePrivate := Pins.priv
theorem channelsDeliver : ChannelsDeliver := Pins.deliver
theorem everySlotIsSecret : EverySlotIsSecret := Pins.slots
theorem masksMustBeHidden : MasksMustBeHidden := Pins.masks
theorem corruptionsCount : CorruptionsCount := Pins.counts
theorem privateOutputLeakLoses : PrivateOutputLeakLoses := Pins.shout_loses
theorem finderReturnsPublished : FinderReturnsPublished := Pins.finder
theorem zerosNeverClash : ZerosNeverClash := Pins.zeros

end Faest.Shamir
