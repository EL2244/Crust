import RobustTables.Witness.Chain.Played.Frame
import RobustTools.Proof.CommitsTools

/-! # An honest batch and its run for `u`: rules for scripts, and each step of the run under fixed oracles -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Wording Tallying Committing)
open RobustTools.Witness.Batch (Fn Sure host begin)
open Firm Firm.Course Batch
open RobustTables.Batch.Witness.Run (Choice Host Behind Goes Misses turns known)
open RobustTables.Witness.Run (collect message entered Served trueReply)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {Q : Type} {A : Q → Type} {α β : Type}
variable {X : Rules F ∅ C'} {N : ℕ} {late : Bool} {W : Ports E Q A} {code : F.Dg → Bytes} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds}
  {ω : Point E R} {h : Host E A}

/-! ## Scripts -/
section Scripts
variable {P : β → Hall R × Under E R → Prop} {s : Hall R × Under E R}
theorem ends_pure {a : β} (k : P a s) : Ends X N late W code key υ ω h P (pure a) s := fun y hy => by rw [mem_lawWith_pure.1 hy]; exact k
theorem ends_seq {S : Player E R α} {f : α → Player E R β} (k : Ends X N late W code key υ ω h (fun a s => Ends X N late W code key υ ω h P (f a) s) S s) :
    Ends X N late W code key υ ω h P (S >>= f) s := fun y hy => let ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy; k z hz y hy
theorem ends_then {T : α → Hall R × Under E R → Prop} {S : Player E R α} {f : α → Player E R β} (k : Ends X N late W code key υ ω h T S s)
    (nx : ∀ a s, T a s → Ends X N late W code key υ ω h P (f a) s) : Ends X N late W code key υ ω h P (S >>= f) s := ends_seq fun y hy => nx _ _ (k y hy)
theorem Ends.mono {P' : β → Hall R × Under E R → Prop} {S : Player E R β} (k : Ends X N late W code key υ ω h P S s) (i : ∀ a s, P a s → P' a s) :
    Ends X N late W code key υ ω h P' S s := fun y hy => i _ _ (k y hy)
theorem ends_gather {f : p.Party → Player E R β} {Inv : Finset p.Party → (p.Party → β) → Hall R × Under E R → Prop} {L : List p.Party} (nd : L.Nodup)
    (step : ∀ D m s, ∀ j ∈ L, j ∉ D → Inv D m s → Ends X N late W code key υ ω h (fun x s' => Inv (insert j D) (update m j x) s') (f j) s)
    {D m} (new : ∀ j ∈ L, j ∉ D) (k : Inv D m s) : Ends X N late W code key υ ω h (Inv (D ∪ L.toFinset)) (gather f L m) s := by
  induction L generalizing D m s with
  | nil => exact ends_pure (by simpa using k)
  | cons j L ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    refine ends_then (step D m s j List.mem_cons_self (new j List.mem_cons_self) k) fun x s' h' => ?_
    have e : D ∪ (j :: L).toFinset = insert j D ∪ L.toFinset := by ext; simp [or_assoc, or_left_comm]
    refine e ▸ ih nd (fun D m s l hl => step D m s l (List.mem_cons_of_mem _ hl)) (fun l hl c => ?_) h'
    exact (mem_insert.1 c).elim (fun e => hj (e ▸ hl)) (new l (List.mem_cons_of_mem _ hl))
/-- A sweep over all preparers, in which a step of `j` changes the part `own j` alone. -/
theorem sweep {γ : Type} (own : Hall R × Under E R → p.Party → γ) {b : Name} {f : p.Party → Player E R (Option β)} {I : Finset p.Party → Hall R × Under E R → Prop}
    {B : p.Party → γ → Prop} {D : p.Party → Option β → γ → Prop}
    (step : ∀ S w, ∀ j ∈ Y.crew b, j ∉ S → I S w → B j (own w j) →
      Ends X N late W code key υ ω h (fun x w' => I (insert j S) w' ∧ D j x (own w' j) ∧ ∀ l ≠ j, own w' l = own w l) (f j) w)
    (k : I ∅ s) (k' : ∀ j ∈ Y.crew b, B j (own s j)) :
    Ends X N late W code key υ ω h (fun m w' => I (Y.crew b) w' ∧ ∀ j ∈ Y.crew b, D j (m j) (own w' j)) (all b f) s := by
  have := ends_gather (X := X) (N := N) (late := late) (W := W) (code := code) (key := key) (υ := υ) (ω := ω) (h := h) (f := f) (s := s)
    (Inv := fun S m w => I S w ∧ ∀ j ∈ Y.crew b, if j ∈ S then D j (m j) (own w j) else B j (own w j)) (Y.crew b).nodup_toList (fun S m w j hj new k => ?_)
    (D := ∅) (m := fun _ => none) (by simp) ⟨k, by simpa using k'⟩
  · exact this.mono fun m w k => ⟨by simpa using k.1, fun j hj => by simpa [hj] using k.2 j hj⟩
  refine (step S w j (mem_toList.1 hj) new k.1 (by simpa [new] using k.2 j (mem_toList.1 hj))).mono fun x w' z => ⟨z.1, fun l hl => ?_⟩
  by_cases c : l = j
  · subst c; simpa using z.2.1
  · simpa [c, z.2.2 l c] using k.2 l hl
end Scripts

/-! ## Oracles and tools -/
variable {e : E.Mem × E.Held} {τ : (R.tallying ∅).commits.State}
theorem law_extra (z : R.Extra ∅) : lawWith (ω.tools h) (extra z) (e, τ) = .pure (ω.x z, e, τ) := PMF.pure_bind _ _
theorem law_extra_seq (z : R.Extra ∅) (f : z.Val → Over R ∅ Q A α) : lawWith (ω.tools h) (extra z >>= f) (e, τ) = lawWith (ω.tools h) (f (ω.x z)) (e, τ) :=
  PMF.pure_bind _ _
theorem law_word_seq (c : (R.words ∅).Send) (f : R.Msg → Over R ∅ Q A α) :
    lawWith (ω.tools h) (tool (.inl c) >>= f) (e, τ) = lawWith (ω.tools h) (f (Wording.real ω.w c)) (e, τ) := PMF.pure_bind _ _
theorem law_tally (x) : lawWith (ω.tools h) (tool (.inr x)) (e, τ) = (fixed ω.hash
    (Tallying.steps (fun x _ => .pure (Tallying.real ω.t x, ())) (fun _ _ _ _ _ => True) False x (τ, ()))).map fun y => (y.1, e, y.2.1) :=
  lawWith_call (ω.tools h) _ (e, τ)
theorem law_pieces (s : Home Y) (b : Name) : lawWith (ω.low h) (pieces C' s b) e = .pure (piecesOf C' (fun a => ω.o (.inr a)) s b, e) := by
  have fold (l : List Name) (r : Name → Sets p.Party p.f → Fin 256 → Short) : lawWith (ω.low h) (l.foldlM (fun r a =>
      (fun h => update r a (update ((s.fixed.getD 0).1 a) C' h)) <$> own (V := Inner.Val) (.inr a)) r) e =
      .pure (fun a => if a ∈ l then update ((s.fixed.getD 0).1 a) C' (ω.o (.inr a)) else r a, e) := by
    induction l generalizing r with
    | nil => simp only [List.foldlM_nil, List.not_mem_nil, if_false]; rfl
    | cons a l ih =>
      rw [List.foldlM_cons]
      refine (PMF.pure_bind _ _).trans ((ih _).trans (congrArg (fun z => PMF.pure (z, e)) (funext fun a' => ?_)))
      dsimp only
      by_cases h : a' ∈ l
      · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
      · by_cases d : a' = a
        · subst d; rw [if_neg h, update_self, if_pos List.mem_cons_self]
        · rw [if_neg h, update_of_ne d, if_neg fun m => (List.mem_cons.1 m).elim d h]
  exact fold _ 0
theorem law_result (b : Behind X W h) (j n) : lawWith (ω.low h) (lift (W.ask (.inr (.result j n)))) e = .pure (.result (e.2.out j n), e) := by
  rw [lift, lawWith_via]
  simp only [lawWith_call]
  exact (fixed_serve ω.g h _ e).symm.trans (by rw [b.ask]; rfl)

/-! ## Steps of the run -/
variable {s : Hall R}
variable (C' ω) in
/-- The memory of a party after its pass. -/
def passedBy (s : Home Y) (j : p.Party) (b : Name) (u : R.Sight) : Home Y := { s with
  front := s.front.note ∅ (.pass j b u.first.2)
  mine := update s.mine j fun
    | some (.attempt a) => if a ∈ Y.firm.attempts b then
        { s.mine j (some (.attempt a)) with second := fun c _ => lifted (piecesOf C' (fun a => ω.o (.inr a)) s b a) (u.first.1 a) c j } else s.mine j (some (.attempt a))
    | y => s.mine j y }
variable (C' ω) in
/-- The state after a step, with the pass that it may give. -/
def closing (s : Hall R) (T : R.Track) : Option (p.Party × Name × R.Sight) → Hall R
  | none => { s with track := T }
  | some z => { s with home := passedBy C' ω s.home z.1 z.2.1 z.2.2, track := T, split := s.split ∨ ∃ K ∈ s.home.front.chosen z.2.1, K ≠ z.2.2.first.2 }
theorem ends_turn {x : R.Turn ∅} {P : x.Reply → Hall R × Under E R → Prop}
    (k : ∀ y ∈ (lawWith (ω.tools h) (running W code key s.home s.track x) (e, τ)).support, P y.1.1 (closing C' ω s y.1.2.1 y.1.2.2, y.2)) :
    Ends X N late W code key υ ω h P (turn E x) (s, e, τ) := fun y hy => by
  rw [turn, lawWith_call] at hy
  simp only [under, acts, act, PMF.mem_support_map_iff, mem_lawWith_seq] at hy
  obtain ⟨z, ⟨⟨⟨a, T', o⟩, e', τ'⟩, hv, hz⟩, rfl⟩ := hy
  have := k _ hv
  cases o with
  | none => rw [mem_lawWith_pure.1 hz]; exact this
  | some o =>
    simp only [Option.elim, lawWith_map, law_below, passing, law_pieces, PMF.pure_map, PMF.mem_support_pure_iff] at hz
    rw [hz]; exact this
/-- A step with one end. -/
theorem turn_gives {x : R.Turn ∅} {P : x.Reply → Hall R × Under E R → Prop} {a T' o τ'}
    (k : lawWith (ω.tools h) (running W code key s.home s.track x) (e, τ) = .pure ((a, T', o), e, τ')) (nx : P a (closing C' ω s T' o, e, τ')) :
    Ends X N late W code key υ ω h P (turn E x) (s, e, τ) := ends_turn fun y hy => by rw [k] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact nx

theorem on_ask {z : R.Extra ∅} {P} (k : ∀ b x, z = .inl (.name (b, x)) → s.track.offers b ≠ none) (nx : P (some (ω.x z)) (s, e, τ)) :
    Ends X N late W code key υ ω h P (turn E (.ask z)) (s, e, τ) := turn_gives (T' := s.track) (o := none) (by
  have : ¬ ∃ b x, z = .inl (.name (b, x)) ∧ s.track.offers b = none := fun ⟨b, x, e, c⟩ => k b x e c
  simp only [running, if_neg this, lawWith_map, law_extra, PMF.pure_map]) nx
theorem on_fix {k : R.Known} {P} (nx : P () ({ s with track := { s.track with known := some (s.track.known.getD k) } }, e, τ)) :
    Ends X N late W code key υ ω h P (turn E (.fix k)) (s, e, τ) := turn_gives (o := none) rfl nx
theorem on_offer {b} {o : R.Offer} {P} (k : s.track.known ≠ none ∧ s.track.offers b = none ∧ (s.home.takers b).Nonempty)
    (nx : ∀ μ, P () ({ s with track := { s.track with offers := update s.track.offers b (some (o, μ)) } }, e, τ)) :
    Ends X N late W code key υ ω h P (turn E (.offer b o)) (s, e, τ) := ends_turn fun y hy => by
  simp only [running, if_pos k, lawWith_map, lawWith_sample, PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨μ, -, rfl⟩ := hy
  exact nx μ

variable (C' ω key) in
/-- The values of the run are named, the party is ready, and its own points give the messages and the entry that the ground `G` gives. -/
def Stands (s : Hall R) (j : p.Party) (b : Name) (G : R.Ground) : Prop := ∃ k o, s.track.known = some k ∧ s.track.offers b = some o ∧ Runs s.home j b ∧
  let G' := ground C' key k o (readPieces s.home j (piecesOf C' (fun a => ω.o (.inr a)) s.home b)) (readPoints s.home j) j
  ∀ u : R.Sight, u.sending ∅ {j} G' b j = u.sending ∅ C'.1 G b j ∧ entering C' u G' b j = u.entering ∅ G b j C'
variable {j : p.Party} {b : Name} {G : R.Ground} {u : R.Sight} {y : R.Reply}
theorem Stands.onOwn (k : Stands C' key ω s j b G) : ∃ G' : R.Ground, (∀ u : R.Sight, u.sending ∅ {j} G' b j = u.sending ∅ C'.1 G b j ∧
    entering C' u G' b j = u.entering ∅ G b j C') ∧ ∀ (β : Type) (no : β) (f : R.Ground → Over R ∅ Q A β) τ,
      lawWith (ω.tools h) (onOwn (C' := C') key s.home s.track j b no f) (e, τ) = lawWith (ω.tools h) (f G') (e, τ) := by
  obtain ⟨k, o, a₁, a₂, a₃, a₄⟩ := k
  refine ⟨_, a₄, fun β no f τ => ?_⟩
  simp only [Chain.onOwn, a₁, a₂, if_pos a₃]
  rw [lawWith_seq, law_below, law_pieces, PMF.pure_map, PMF.pure_bind]
/-- The first view of a run. -/
def Point.opening (ω : Point E R) (b : Name) (x : Bytes) : R.Sight := let g : R.Dg := ω.x (.inl (.name (b, x))); ⟨g, g, []⟩
/-- The digest and the coins on a reply. -/
def Point.coins (ω : Point E R) (u : R.Sight) (y : R.Reply) : R.Dg × R.Coins := ω.x (.inl (.step (u.said.length + 1) u.last y))
/-- The view after a reply. -/
def Point.next (ω : Point E R) (u : R.Sight) (y : R.Reply) : R.Sight := { u with last := (ω.coins u y).1, said := u.said ++ [(y, (ω.coins u y).2)] }
/-- The coin on the reply of a level meets a node. -/
abbrev Point.Stops (ω : Point E R) (u : R.Sight) (y : R.Reply) : Prop := (∃ g, y = .level g) ∧ SeedEngine.Meets R.node (ω.coins u y).2.2

theorem on_start {x : Bytes} {P} (bh : Behind X W h) (k : Stands C' key ω s j b G) (new : s.track.runs j b = none)
    (out : ∃ out, e.2.out j (s.home.under j b) = some out ∧ x = code out.digest)
    (nx : P (some (message ∅ C' G b ω.w (ω.opening b x) j)) ({ s with track := s.track.put j b (ω.opening b x) .talking }, e, τ)) :
    Ends X N late W code key υ ω h P (turn E (.start j b x)) (s, e, τ) := turn_gives (o := none) (by
  obtain ⟨G', a, ow⟩ := k.onOwn (h := h) (e := e)
  have c : s.track.runs j b = none ∧ ∃ o, Extra.Answer.result (E := E) (e.2.out j (s.home.under j b)) = .result (some o) ∧ x = code o.digest :=
    ⟨new, out.imp fun _ z => ⟨congrArg _ z.1, z.2⟩⟩
  rw [running, ow, lawWith_seq, law_below, law_result bh, PMF.pure_map, PMF.pure_bind]
  simp only [if_pos c]
  refine (law_extra_seq _ _).trans ((law_word_seq _ _).trans ?_)
  rw [(a _).1]; rfl) nx
theorem law_reply (k : Stands C' key ω s j b G) (run : s.track.runs j b = some (u, .talking)) (due : u.Takes b y) :
    lawWith (ω.tools h) (running W code key s.home s.track (.reply j b y)) (e, τ) = lawWith (ω.tools h) (let u' := ω.next u y
      if ω.Stops u y then pure (none, s.track.put j b u' .over, none)
      else if u'.said.length < Sight.rounds R b then do
        let m : R.Msg ← tool (.inl (u'.sending ∅ C'.1 G b j))
        pure (some (Sum.inl m), s.track.put j b u' .talking, none)
      else do
        let h : Option R.Dg ← tool (.inr (.commit u'.last j ⟨Y.crew b, univ, u'.name⟩ (u'.entering ∅ G b j C')))
        pure (h.map Sum.inr, s.track.put j b u' (if h = none then .over else .committed), none)) (e, τ) := by
  obtain ⟨G', a, ow⟩ := k.onOwn (h := h) (e := e)
  rw [running, ow]
  simp only [run, if_pos due]
  refine (law_extra_seq (.inl (.step (u.said.length + 1) u.last y)) _).trans ?_
  exact congrArg₂ (fun (c : (R.words ∅).Send) (d : (R.tallying ∅).Own) => lawWith (ω.tools h) (let u' := ω.next u y
      if ω.Stops u y then pure (none, s.track.put j b u' .over, none)
      else if u'.said.length < Sight.rounds R b then do
        let m : R.Msg ← tool (.inl c)
        pure (some (Sum.inl m), s.track.put j b u' .talking, none)
      else do
        let h : Option R.Dg ← tool (.inr (.commit u'.last j ⟨Y.crew b, univ, u'.name⟩ d))
        pure (h.map Sum.inr, s.track.put j b u' (if h = none then .over else .committed), none)) (e, τ)) (a (ω.next u y)).1 (a (ω.next u y)).2
section Reply
variable {P : Option (R.Msg ⊕ R.Dg) → Hall R × Under E R → Prop} (k : Stands C' key ω s j b G) (run : s.track.runs j b = some (u, .talking)) (due : u.Takes b y)
include k run due
/-- The party stops at a coin that meets a node. -/
theorem on_stop (stop : ω.Stops u y) (nx : P none ({ s with track := s.track.put j b (ω.next u y) .over }, e, τ)) :
    Ends X N late W code key υ ω h P (turn E (.reply j b y)) (s, e, τ) :=
  turn_gives (x := .reply j b y) (o := none) (by rw [law_reply k run due]; simp only [if_pos stop]; rfl) nx
/-- The party sends its next message. -/
theorem on_reply (go : ¬ ω.Stops u y) (more : u.said.length + 1 < Sight.rounds R b)
    (nx : P (some (.inl (message ∅ C' G b ω.w (ω.next u y) j))) ({ s with track := s.track.put j b (ω.next u y) .talking }, e, τ)) :
    Ends X N late W code key υ ω h P (turn E (.reply j b y)) (s, e, τ) := turn_gives (x := .reply j b y) (o := none) (by
  have : (ω.next u y).said.length < Sight.rounds R b := by simpa [Point.next] using more
  rw [law_reply k run due]; simp only [if_neg go, if_pos this]; exact law_word_seq _ _) nx
/-- After the last reply the party commits to its entry under a fresh salt. -/
theorem on_last (go : ¬ ω.Stops u y) (last : Sight.rounds R b ≤ u.said.length + 1) (hj : j ∈ Y.crew b) (free : τ.seat (ω.next u y).last j = none)
    (nx : ∀ salt, let u' := ω.next u y; let m := entered ∅ C' G b ω.t u' j
      P (some (.inr (ω.hash (.commit u'.last j m salt)))) ({ s with track := s.track.put j b u' .committed }, e,
        Committing.State.put { τ with tight := update τ.tight u'.last True } u'.last j ⟨⟨Y.crew b, univ, u'.name⟩, m, salt, none, False, False, False⟩)) :
    Ends X N late W code key υ ω h P (turn E (.reply j b y)) (s, e, τ) := ends_turn (x := .reply j b y) fun z hz => by
  have : ¬ (ω.next u y).said.length < Sight.rounds R b := by simpa [Point.next] using last
  have op : τ.Open (ω.next u y).last j ⟨Y.crew b, univ, (ω.next u y).name⟩ := ⟨(@mem_sdiff _ (_) _ _ _).2 ⟨hj, notMem_empty j⟩, free, univ_nonempty⟩
  rw [law_reply k run due] at hz
  simp only [if_neg go, if_neg this, mem_lawWith_seq, mem_lawWith_pure] at hz
  obtain ⟨_, hw, rfl⟩ := hz
  erw [law_tally] at hw
  simp only [Tallying.steps, if_pos op, Committing.State.commitTo, fixed_bind, fixed_sample, fixed_call, fixed_pure, PMF.pure_bind, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
  obtain ⟨_, ⟨_, ⟨salt, -, rfl⟩, rfl⟩, rfl⟩ := hw
  exact nx salt
end Reply
section Tally
variable (k : Stands C' key ω s j b G) (run : s.track.runs j b = some (u, .committed)) {x : (R.tallying ∅).commits.Seat} (seat : τ.seat u.last j = some x) {ρ : R.Dg}
include k run seat
/-- The party takes its root and reveals. -/
theorem on_root {P} (new : x.root = none ∧ ¬ x.gone)
    (nx : P (some (x.m, x.salt)) (s, e, τ.put u.last j { x with root := some ρ, full := τ.Others u.last x.frame.P j })) :
    Ends X N late W code key υ ω h P (turn E (.root j b ρ)) (s, e, τ) := turn_gives (x := .root j b ρ) (T' := s.track) (o := none) (by
  obtain ⟨G', -, ow⟩ := k.onOwn (h := h) (e := e)
  rw [running, ow]
  simp only [run, lawWith_map]
  erw [law_tally]
  simp only [Tallying.steps, Committing.State.reveal, seat, if_pos new, fixed_pure, PMF.pure_map]) nx
/-- On a list that holds its entry, gives its root and sums to zero, the party passes. -/
theorem on_list {P} {L : p.Party → R.Shown ∅} (held : Made s.home j u.first.2) (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone) (own : L j = (x.m, x.salt))
    (top : ρ = ω.hash (.root u.last fun l => if l ∈ x.frame.P then some (ω.hash (.commit u.last l (L l).1 (L l).2)) else none))
    (zero : ∑ l ∈ x.frame.P, (L l).1 () = 0)
    (nx : P (some True) (closing C' ω s (s.track.put j b u .over) (some (j, b, u)), e, τ.put u.last j { x with listed := True })) :
    Ends X N late W code key υ ω h P (turn E (.list j b L)) (s, e, τ) := turn_gives (x := .list j b L) (by
  obtain ⟨G', -, ow⟩ := k.onOwn (h := h) (e := e)
  have fits : fixed ω.hash (Committing.fits u.last x.frame ρ L) = .pure True := by
    rw [top]; convert RobustTools.Proof.trueLists _ _ ω.hash u.last x.frame L fun _ _ => zero
  rw [running, ow]
  simp only [run, if_pos held, lawWith_map]
  erw [law_tally]
  simp only [Tallying.steps, Committing.State.test, seat, root, if_pos new, ← own, update_eq_self, fixed_map, fits, PMF.pure_map]
  simp) nx
end Tally

end RobustTables.Chain.Witness.Played
