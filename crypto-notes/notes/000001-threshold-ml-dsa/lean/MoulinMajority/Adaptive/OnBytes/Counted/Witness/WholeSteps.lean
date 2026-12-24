import MoulinMajority.Adaptive.Counted.Witness.Whole
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
import MoulinMajority.Adaptive.OnBytes.Witness.Always
/-! # The points and shares of the steps are short, whatever the replies -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinMajority.Adaptive.Counted (outputs)
open MoulinMajority.Adaptive.Counted.Front (Short)
open MoulinMajority.Adaptive.Counted.Witness (Outs FinePre Result On past_cut past_zero past_nth outs_zero short_padOver take_fine fine_prep)
variable {G : Setup} {α β : Type} {t : Task G} {i : Party G} {w : World G} {s : State G}

/-- Each share that the steps store is short. -/
def Stores : PostCommit G β → Prop
  | .send _ k => ∀ r l, Stores (k r l) | .ask x k => (∀ key v, x = .store key v → ∀ o, Short (v o)) ∧ ∀ y, Stores (k y) | _ => True
theorem Stores.bind {f : α → PostCommit G β} (hf : ∀ a, Stores (f a)) : ∀ {p : PostCommit G α}, Stores p → Stores (p >>= f)
  | .done a, _ => hf a
  | .fail, _ => trivial
  | .send .., h => fun r l => Stores.bind hf (h r l)
  | .ask .., h => ⟨h.1, fun y => Stores.bind hf (h.2 y)⟩
theorem Stores.map (f : α → β) {p : PostCommit G α} (h : Stores p) : Stores (f <$> p) := h.bind (f := fun a => .done (f a)) fun _ => trivial
theorem stores_require (p : Prop) {f : Unit → PostCommit G β} (h : ∀ a, Stores (f a)) : Stores (require p >>= f) :=
  .bind h (by unfold require; split_ifs <;> trivial)
theorem stores_fitted (S n l) {f : _ → PostCommit G β} (h : ∀ a, Stores (f a)) : Stores (fitted S n l >>= f) :=
  .bind h (by unfold fitted; cases fit G.point S n l <;> trivial)
theorem stores_checked (x y) {f : _ → PostCommit G β} (h : ∀ a, Stores (f a)) : Stores (openChecked t i x y >>= f) :=
  .bind h fun _ _ => stores_fitted _ _ _ fun _ => trivial
theorem stores_batched (n x m y) {f : _ → PostCommit G β} (h : ∀ a, Stores (f a)) : Stores (openBatched t i n x m y >>= f) :=
  .bind h fun _ _ => stores_fitted _ _ _ fun _ _ _ => stores_fitted _ _ _ fun _ => trivial
theorem stores_storing (S key) (x : OutputShares → Vals) : Stores (storing (G := G) S key fun o => cut (2944, 1280) (x o)) :=
  ⟨fun _ _ e _ => by cases e; exact past_cut _ (by norm_num) (by norm_num), fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
theorem stores_keygen (sid no of) : Stores (keygenFinish t i sid no of) := fun _ _ => stores_checked _ _ fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ =>
  stores_batched _ _ _ _ fun _ => stores_require _ fun _ => stores_require _ fun _ => stores_storing ..⟩⟩
theorem stores_load (key word told) : Stores (openMaskedKey t i key word told) := stores_batched _ _ _ _ fun _ => ⟨nofun, fun _ => trivial⟩
theorem stores_reshare (key ρ no) : Stores (resharing t i key ρ no) := fun _ _ _ _ => stores_fitted _ _ _ fun _ _ _ => stores_require _ fun _ =>
  stores_fitted _ _ _ fun _ => stores_fitted _ _ _ fun _ => stores_require _ fun _ => stores_storing ..
theorem stores_signing (p ts m) : Stores (signing t i p ts m) := ⟨nofun, fun _ _ _ => stores_batched _ _ _ _ fun _ => ⟨nofun, fun _ =>
  stores_require _ fun _ => stores_checked _ _ fun _ => stores_checked _ _ fun _ => stores_require _ fun _ _ _ => trivial⟩⟩

def LateRun (a : OnlineRun G) : Prop := Outs a.own.2 ∧ ∀ q ∈ a.wait, ∀ r l, Stores (q r l)
def Late (s : State G) : Prop := (∀ a ∈ s.runs, LateRun a) ∧ ∀ y ∈ s.stored, Short y.2.2
def EarlyRun (a : PrepRun G) : Prop := ∀ q ∈ a.wait, ∃ t, ∀ r l, FinePre t Result (q r l)
def Early (w : World G) : Prop := (∀ a ∈ w.runs, EarlyRun a) ∧ ∀ y ∈ w.committed, y.2 = 0
theorem all_set {P : α → Prop} {l : List α} (h : ∀ a ∈ l, P a) (c) {a} (u : P a) : ∀ b ∈ l.set c a, P b :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (h b) (· ▸ u)
theorem all_snoc {P : α → Prop} {l : List α} (h : ∀ a ∈ l, P a) {a} (u : P a) : ∀ b ∈ l ++ [a], P b :=
  fun b m => (List.mem_append.1 m).elim (h b) fun e => List.mem_singleton.1 e ▸ u
/-- The hooks of the game, with the wide masks from v. -/
abbrev hooks (v : X Vals) : Hooks G X := { realHooks with wideMask := fun _ => v }
variable {v : X Vals}
theorem late_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (hp : Stores p) (u : Late s) :
    Leaves (fun r => Late r.2) (State.settle (hooks v) c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨fun a ha => ?_, u.2⟩
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_modify] at hn
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hn
    split at e <;> exact e ▸ u.1 b (List.mem_of_getElem? hb)
  | fail => exact u
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact u
    | some a =>
      simp only [Option.elim_some, realHooks, pure_bind, ha, Option.getD_some]
      exact ⟨all_set u.1 c ⟨(u.1 a (List.mem_of_getElem? ha)).1, fun _ e => Option.some.inj e ▸ hp⟩, u.2⟩
  | ask x k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact u
    | some a =>
      refine Leaves.bind (P := fun r : _ × State G => Late r.2) ?_ fun r h => ih _ (hp.2 _) h
      cases x with
      | store key sh => exact ⟨u.1, fun y hy => (List.mem_cons.1 hy).elim (· ▸ hp.1 _ _ rfl _) (u.2 y)⟩
      | report key => exact u
      | _ => exact Leaves.map _ (.of_forall (fun _ => u) _)
theorem late_enter [Bad] (hv : Leaves Short v) (e : Entry G) (u : Late s) (ho : Outs e.out) : Leaves (fun r => Late r.2) (State.enter (hooks v) e s) := by
  have new {p j d o} (hp : Stores p) (ho : Outs o) := late_settle (v := v) s.runs.length p hp (s := { s with runs := s.runs ++ [⟨j, d, (e.runNo, o), [], none, none⟩] })
    ⟨all_snoc u.1 ⟨ho, nofun⟩, u.2⟩
  have share (t : Task G) (j) : Short ((s.share t j).getD 0) := by
    have (key : KeyInfo) : Short (((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).getD 0) := by
      cases e : s.stored.find? fun y => y.1 = j ∧ y.2.1 = key
      exacts [past_zero, u.2 _ (List.mem_of_find?_eq_some e)]
    cases t <;> simp only [State.share] <;> first | exact past_zero | (split_ifs; exacts [this _, past_zero])
  simp only [State.enter]
  split
  · exact Leaves.bind (P := fun y : OutputShares × _ => Outs y.1 ∧ Stores y.2) (.map _ (hv.mono fun x hx =>
      ⟨ho.add (outs_zero.update (x := .wideMask) hx), (stores_keygen _ _ _).map _⟩)) fun y h => new h.2 h.1
  · exact new ((stores_load _ _ _).map _) (ho.update (x := .key) (share _ _))
  · refine new ((stores_reshare _ _ _).map _) fun x => ?_
    dsimp only
    split_ifs
    · cases x <;> first | exact outs_zero _ | exact ho _ | exact ⟨share _ _, by simp [outputs]⟩ | exact ⟨(ho _).1.sub (ho _).1, by simp [outputs]⟩
    exacts [ho _, outs_zero x]
theorem early_settle [Bad] (hv : Leaves Short v) (c) {a : PrepRun G} {p} (u : Early w) (u' : Late s) (ha : a.wait = none) (hp : FinePre t Result p) :
    On s (World.settle w (mode (hooks v) fun _ _ _ => pure 0) c a p) fun r s' => Early r.2 ∧ Late s' := by
  have set {b : PrepRun G} (h : b.wait = none) : Early { w with runs := w.runs.set c b } := ⟨all_set u.1 c fun _ e => by simp [h] at e, u.2⟩
  cases p with
  | send m q => exact ⟨⟨all_set u.1 c fun _ e => ⟨t, Option.some.inj e ▸ hp.2.2⟩, u.2⟩, u'⟩
  | fail => exact ⟨set ha, u'⟩
  | ask x => exact x.elim
  | done κ =>
    have u := set (b := { a with result := κ }) ha
    simp only [World.settle]
    generalize ({ w with runs := _ } : World G) = w at u ⊢
    unfold World.commit
    cases a.transcript.sid with
    | none => exact ⟨u, u'⟩
    | some I =>
      have out (w : World G) (u : Early w) (o : PartyState G) : Outs (κ.out a.party o +
          Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (w.committed.lookup I).getD 0 a.party) := by
        refine ((hp _ _).add (outs_zero.update (x := .pad) (short_padOver _ _ _ _))).add ?_
        cases e : w.committed.lookup I with
        | none => exact outs_zero
        | some x => obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e; obtain rfl : x = 0 := u.2 (I, x) (by simp [e]); exact outs_zero
      simp only [Option.elim]
      split_ifs <;> refine On.bind (P := Early) ?_ fun w u => On.map (P := fun _ => Late) (late_enter hv _ u' (out w u _)) fun _ _ h => ⟨u, h⟩
      exacts [⟨u, rfl⟩, ⟨⟨u.1, all_snoc u.2 rfl⟩, rfl⟩]

/-- The steps hold short points and shares, and will store short shares. -/
def Slim (z : Stand G) : Prop := Early z.w ∧ Late z.s
/-- The calls that the vault of the game makes. -/
def Plain : StepCall G ⊕ SecretCall G → Prop
  | .inl (.reply _ _ _ _ v) => Short v | .inl (.move (.reply ..)) | .inl (.move (.online (.next ..))) => False | _ => True
theorem slim_answer (hG : G.Fit) (x : StepCall G) (hx : Plain (.inl x)) {z : Stand G} (u : Slim z) : Leaves (fun r => Slim r.2) (x.answer z) := by
  let _ := Bad.of z.fallen
  cases x with
  | move x =>
    rcases x with ⟨j, t⟩ | _ | c | _ | (y | _ | ⟨c, ts, m⟩ | _) <;> try exact hx.elim
    · refine Leaves.map _ (show On z.s (begin (mode (hooks drawWideMask) fun _ _ _ => pure 0) j t z.w) (fun r s' => Early r.2 ∧ Late s') from ?_)
      refine .bind (P := fun _ => True) ⟨trivial, rfl⟩ fun b _ => ?_
      split
      · rename_i h
        exact early_settle (.map _ (.of_forall (fun x k hk => by simp only [past_nth x (by norm_num) k hk, Int.cast_zero]) _)) _
          ⟨all_snoc u.1.1 nofun, u.1.2⟩ u.2 rfl (fine_prep hG h.1 j)
      · exact u
    · simp only [StepCall.answer, Stand.answer, Stand.move, host, answer]
      cases z.w.runs[c]?
      exacts [u, ⟨⟨all_set u.1.1 c nofun, u.1.2⟩, u.2⟩]
    · exact u
    · exact fun _ => u
    · refine Leaves.map _ (?_ : Leaves (fun r => Early z.w ∧ Late r.2) (State.open (hooks drawWideMask) c ts m z.s))
      simp only [State.open]
      cases ha : z.s.runs[c]? with
      | none => exact u
      | some a =>
        have h := u.2.1 a (List.mem_of_getElem? ha)
        dsimp only
        split
        · split
          · refine .map _ (.mono (P := fun r => Late r.2) (late_settle _ _ ((stores_signing _ _ _).map _) ?_) fun _ e => ⟨u.1, e⟩)
            exact ⟨all_snoc (all_set u.2.1 c (by exact h)) (by exact ⟨h.1, nofun⟩), u.2.2⟩
          · exact u
        · exact u
    · exact u
  | reply c r p d v =>
    refine Leaves.map _ (?_ : Leaves (fun r => Early r.2.1 ∧ Late r.2.2) (replyEarly c r p d v z.w z.s))
    unfold replyEarly
    cases ha : z.w.runs[c]? with
    | none => exact u
    | some a =>
      dsimp only
      split
      · rename_i y hy
        obtain ⟨q, hq, l, rfl⟩ := (take_fine (t := a.transcript.task) hy).2 _ rfl
        obtain ⟨t, h⟩ := u.1.1 a (List.mem_of_getElem? ha) q hq
        exact .map _ (early_settle (v := pure v) hx c u.1 u.2 rfl (h r l))
      · exact ⟨⟨all_set u.1.1 c nofun, u.1.2⟩, u.2⟩
  | next c r p =>
    refine Leaves.map _ (?_ : Leaves (fun r => Early z.w ∧ Late r.2) (replyLate c r p z.s))
    unfold replyLate
    cases ha : z.s.runs[c]? with
    | none => exact u
    | some a =>
      have h := u.2.1 a (List.mem_of_getElem? ha)
      have e : Late { z.s with runs := z.s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } :=
        ⟨all_set u.2.1 c ⟨h.1, nofun⟩, u.2.2⟩
      dsimp only
      split
      · rename_i y hy
        cases y with
        | inl y => exact ⟨u.1, e⟩
        | inr y =>
          obtain ⟨q, hq, l, rfl⟩ := (take_fine (t := a.transcript.task) hy).2 _ rfl
          exact (late_settle (v := drawWideMask) _ _ (h.2 q hq r l) e).mono fun _ e => ⟨u.1, e⟩
      · exact u
  | fall j =>
    show Slim (ite _ _ _ : _ × _).2
    split_ifs
    swap; · exact u
    refine ⟨⟨fun a m => ?_, u.1.2⟩, fun a m => ?_, u.2.2⟩ <;> obtain ⟨b, n, rfl⟩ := List.mem_map.1 m
    · exact fun q e => u.1.1 b n q (by dsimp only at e; split_ifs at e <;> first | exact e | cases e)
    · split_ifs
      exacts [⟨(u.2.1 b n).1, nofun⟩, u.2.1 b n]
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
