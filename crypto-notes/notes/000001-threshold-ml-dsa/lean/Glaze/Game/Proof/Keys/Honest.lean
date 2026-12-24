import Glaze.Game.Proof.Keys.Safe
import MoulinUnaided.Proof.EngineWire.Pads
/-! # Streams are read for pairs of honest parties alone, and the pads cancel -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Pairs
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnKeys (Safe Gives)
variable {G : Setup} {F : Face G} {Φ : Suite G} {α β : Type}

/-- Two honest parties, the lesser first. -/
def Both' (h : Fin G.n × Fin G.n) : Prop := h.1 ∉ G.C ∧ h.2 ∉ G.C ∧ h.1 < h.2
theorem both_of {i j : Fin G.n} (hi : i ∉ G.C) (hj : j ∉ G.C) (ne : j ≠ i) : Both' (min i j, max i j) := by
  rcases lt_or_gt_of_ne ne with c | c
  · rw [min_eq_right c.le, max_eq_left c.le]; exact ⟨hj, hi, c⟩
  · rw [min_eq_left c.le, max_eq_right c.le]; exact ⟨hi, hj, c⟩
/-- The primitives that an honest party calls toward another party. -/
def primOk : Op F ⊕ Prim Φ → Prop
  | .inr (.tag _ i j ..) | .inr (.test _ j i ..) | .inr (.encrypt _ i j _) => i ∉ G.C ∧ j ≠ i
  | .inr (.receive _ i _) => i ∉ G.C
  | _ => True
/-- Runs are those of honest parties. -/
def opAns : (x : Op F ⊕ Prim Φ) → Two (Op.Ans F) (Prim.Ans Φ) x → Prop
  | .inl .look, l => ∀ y ∈ l, y.1 ∉ G.C
  | .inl (.start j ..), r => r.isSome → j ∉ G.C
  | _, _ => True
def moveAns : (x : Move F Φ ⊕ Small Φ) → Asking F Φ x → Prop
  | .inl (.start j _), r => r = true → j ∉ G.C
  | _, _ => True
abbrev Coded (P : β → Prop) (p : Code F Φ β) : Prop := Safe primOk opAns P p
theorem safe_op (x : Op F) : Coded (Φ := Φ) (opAns (Φ := Φ) (.inl x)) (op x) := ⟨by cases x <;> trivial, fun _ a => a⟩
theorem safe_prim (x : Prim Φ) (h : primOk (F := F) (.inr x)) : Coded (F := F) (fun _ => True) (prim x) := ⟨h, fun _ _ => trivial⟩
theorem safe_tested {i} (hi : i ∉ G.C) (e d x tags) : Coded (F := F) (Φ := Φ) (fun _ => True) (tested i e d x tags) :=
  Safe.map (Safe.mapM _ fun j m => safe_prim _ (by exact ⟨hi, ne_of_mem_erase ((mem_sort _).1 m)⟩))
theorem safe_hear {i} (hi : i ∉ G.C) (d r sum tags e) : Coded (F := F) (Φ := Φ) (fun _ => True) (hear i d r sum tags e) := by
  cases e with
  | none => trivial
  | some e =>
    refine (safe_tested hi e d _ _).bind fun ok _ => .ite (fun _ => .ite (fun _ => ?_) fun _ => ?_) fun _ => trivial
    · refine (safe_prim _ (by exact trivial)).bind fun v _ => ?_
      cases v with
      | none => trivial
      | some v => exact .ite (fun _ => (safe_prim _ (by exact hi)).bind fun _ _ => trivial) fun _ => trivial
    · exact .ite (fun _ => (safe_prim _ (by exact hi)).bind fun _ _ => trivial) fun _ => trivial
theorem safe_emit {i} (hi : i ∉ G.C) (d : Digest G) (m : Said G) : Coded (F := F) (Φ := Φ) (fun _ => True) (emit i d m) := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Φ.Tag → Code F Φ (Message Φ)} (hk : ∀ y, Coded (fun _ => True) (k y)) : Coded (fun _ => True)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) :=
    Safe.bind (Safe.mapM _ fun j m => by exact ⟨⟨hi, ne_of_mem_erase ((mem_sort _).1 m)⟩, fun _ _ => trivial⟩) fun _ _ => hk _
  have last {k : List Moulin.Engine.Dealt → Code F Φ (Message Φ)} (hk : ∀ y, Coded (fun _ => True) (k y)) : Coded (fun _ => True)
      (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) :=
    Safe.bind (Safe.mapM _ fun j m => by exact ⟨⟨hi, ne_of_mem_erase ((mem_sort _).1 m)⟩, fun _ _ => trivial⟩) fun _ _ => hk _
  refine .ite (fun _ => (Safe.map (S := fun _ => True) (safe_prim _ (by exact trivial))).bind fun x _ => ?_) fun _ => ?_
  all_goals exact tail _ fun _ => .ite (fun _ => last fun _ => trivial) fun _ => trivial
theorem safe_wire (L W₀) (x : Move F Φ) (w : Desk G) : Coded (fun r => moveAns (.inl x) r.1) (wire L W₀ x w) := by
  cases x with
  | base x => exact Safe.map ((safe_op _).mono fun _ _ => trivial)
  | G x => exact Safe.map (safe_prim _ (by exact trivial))
  | key n i j k => exact Safe.map (safe_prim _ (by exact trivial))
  | start j t =>
    refine Safe.bind (p := op .look) (safe_op _) fun l _ => ?_
    generalize w.matrices L W₀ t = y
    cases y with
    | none => exact nofun
    | some W =>
      refine .ite (fun _ => (safe_op _).bind fun m a => ?_) fun _ => nofun
      cases m
      exacts [nofun, fun _ => a rfl]
  | begin k ns =>
    refine Safe.bind (p := op .look) (safe_op _) fun l _ => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (fun _ => Safe.bind (Safe.map (S := fun _ => True) (Safe.mapM _ fun e _ => ?_)) fun _ _ => trivial) fun _ => trivial
      exact .ite (fun _ => Safe.map (safe_prim _ (by exact trivial))) fun _ => trivial
  | reply k r held sum tags =>
    refine Safe.bind (p := op .look) (safe_op _) fun l hl => ?_
    have hi : ∀ y ∈ l[k]?, y.1 ∉ G.C := fun y m => hl y (List.mem_of_getElem? m)
    generalize l[k]? = y at hi
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    replace hi : i ∉ G.C := hi _ rfl
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite (fun _ => (safe_hear hi ..).bind fun y _ => ?_) fun _ => trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (safe_op _).bind fun m _ => ?_
    cases m with
    | none => trivial
    | some m => exact (safe_emit hi ..).bind fun _ _ => trivial
  | pass k v tags =>
    refine Safe.bind (p := op .look) (safe_op _) fun l hl => ?_
    have hi : ∀ y ∈ l[k]?, y.1 ∉ G.C := fun y m => hl y (List.mem_of_getElem? m)
    generalize l[k]? = y at hi
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite (fun _ => (safe_tested (hi _ rfl) ..).bind fun _ _ =>
      .ite (fun _ => Safe.map ((safe_op _).mono fun _ _ => trivial)) fun _ => trivial) fun _ => trivial

/-! ## The parties -/
def Runs (l : List (Moulin.Engine.Run G)) : Prop := ∀ a ∈ l, a.party ∉ G.C
theorem Runs.set {l : List (Moulin.Engine.Run G)} (h : Runs l) (c) {b : Moulin.Engine.Run G} (hb : b.party ∉ G.C) : Runs (l.set c b) := fun a m =>
  (List.mem_or_eq_of_mem_set m).elim (h a) fun e => e ▸ hb
theorem gives_settle (μ : Moulin.Engine.Mode F) {w : World G} (h : Runs w.runs) (c) {a : Moulin.Engine.Run G} (ha : a.party ∉ G.C) (p) :
    Gives (fun r => Runs r.2.runs) (w.settle μ c a p) := by
  unfold World.settle
  refine (Gives.all _).bind fun r _ => ?_
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact h.set c ha
  · show Runs (World.runs (Prod.snd (if _ then _ else _)))
    split_ifs <;> exact h.set c ha
  · exact h.set c ha
theorem gives_parties (ρ s) (x : Op F) {z : Parties G} (h : Runs z.runs) :
    Gives (fun r => opAns (Φ := Φ) (.inl x) r.1 ∧ Runs r.2.runs) (parties ρ s x z) := by
  cases x with
  | base x => exact Gives.map ((Gives.all _).mono fun _ _ => ⟨trivial, h⟩)
  | look =>
    refine ⟨fun y m => ?_, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
    exact h a ha
  | start j t W =>
    refine Gives.map ?_
    rw [Moulin.Engine.answer]
    dsimp only
    refine .ite (fun c => ?_) fun _ => ⟨nofun, h⟩
    have hj : j ∉ G.C := (mem_sdiff.1 c.2.1).2
    refine (Gives.all _).bind fun r _ => ?_
    cases r with
    | inr _ => exact ⟨nofun, h⟩
    | inl x =>
      refine (gives_settle _ (fun a m => ?_) _ hj _).mono fun _ a => ⟨fun _ => hj, a⟩
      exact (List.mem_append.1 m).elim (h a) fun e => List.mem_singleton.1 e ▸ hj
  | step c r held v y =>
    simp only [parties]
    split
    · rename_i a e
      split
      · refine Gives.map ?_
        beta_reduce
        exact (gives_settle _ (w := ⟨z.runs, [], [], []⟩) h _ (by exact h a (List.mem_of_getElem? e)) _).mono fun _ a => ⟨trivial, a⟩
      · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
  | pass c v =>
    simp only [parties]
    split
    · split_ifs
      · refine Gives.map ((Gives.all _).mono fun r _ => ⟨trivial, ?_⟩)
        dsimp only
        split_ifs <;> exact h
      · exact ⟨trivial, h⟩
    · exact ⟨trivial, h⟩

/-! ## The network -/
def lineOk : Top F ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G) → Prop | .inl _ => True | .inr y => Both' y.1.2
abbrev Lined (P : β → Prop) (p : Lines F Φ β) : Prop := Safe lineOk (fun _ _ => True) P p
theorem safe_stream (k : Named Φ) {i j} (hi : i ∉ G.C) (ne : j ≠ i) (x) (e : (handle x).2 = (min i j, max i j)) :
    Safe (fun y => Both' y.1.2) (fun _ _ => True) (fun _ => True) (stream k i j x) :=
  .ite (fun _ => trivial) fun c => ⟨(congrArg Both' e).mpr (both_of hi c ne), fun _ _ => trivial⟩
theorem safe_primitives (x : Prim Φ) (h : primOk (F := F) (.inr x)) (z) :
    Safe (fun y => Both' y.1.2) (fun _ _ => True) (fun _ => True) (primitives x z) := by
  cases x with
  | tag => exact Safe.map (safe_stream _ h.1 h.2 _ rfl)
  | test => exact Safe.map (safe_stream _ h.1 h.2 _ (by simp only [handle, min_comm, max_comm]))
  | encrypt => exact Safe.map (safe_stream _ h.1 h.2 _ rfl)
  | receive s i sum =>
    exact Safe.map (Safe.mapM _ fun j m => Safe.map
      (safe_stream _ h (ne_of_mem_erase ((mem_sort _).1 m)) _ (by simp only [handle, min_comm, max_comm])))
  | toss => exact fun _ => trivial
  | key => trivial
def askedOk : (Op F ⊕ Prim Φ) ⊕ Small Φ → Prop | .inl x => primOk x | .inr _ => True
def askedAns : (x : (Op F ⊕ Prim Φ) ⊕ Small Φ) → Asked F Φ x → Prop | .inl x, r => opAns x r | .inr _, _ => True
theorem safe_ground (ρ s) (x : (Op F ⊕ Prim Φ) ⊕ Small Φ) (z : Held Φ) (hx : askedOk x) (h : Runs z.1.runs) :
    Lined (fun r => askedAns x r.1 ∧ Runs r.2.1.runs) (ground ρ s x z) := by
  rcases x with (x | x) | x
  · rw [ground]
    exact Safe.map (Safe.via (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) (gives_parties ρ s x h).safe)
  · have plain : Lined (F := F) (fun r : x.Ans × Held Φ => Runs r.2.1.runs) ((fun r => (r.1, z.1, r.2, z.2.2)) <$>
        (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Φ.hashed y.2))) fun r => .ret r.1) :=
      Safe.map ((Safe.via (fun _ a => by exact ⟨a, fun _ _ => trivial⟩) (safe_primitives x hx z.2.1)).mono fun _ _ => h)
    cases x with
    | toss x =>
      exact Safe.map ((Safe.serve (I := fun _ => True) (ans := fun _ _ => True) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
        (Safe.all (fun _ => trivial) _) trivial).mono fun _ _ => ⟨trivial, h⟩)
    | _ => exact plain.mono fun _ a => ⟨trivial, a⟩
  · exact fun _ => ⟨trivial, h⟩
theorem safe_wiring (L W) (x : Move F Φ ⊕ Small Φ) (w : Desk G) : Safe askedOk askedAns (fun r => moveAns x r.1) (wiring L W x w) := by
  rcases x with x | x
  · exact Safe.via (fun _ a => ⟨a, fun _ b => b⟩) (safe_wire L W x w)
  · exact ⟨trivial, fun _ _ => trivial⟩
def padOk : (Move F Φ ⊕ Small Φ) ⊕ Handle G × PadInput G → Prop | .inl _ => True | .inr y => Both' y.1.2
def padAns : (x : (Move F Φ ⊕ Small Φ) ⊕ Handle G × PadInput G) → Two (Asking F Φ) (fun _ => Pad) x → Prop
  | .inl x, r => moveAns x r | .inr _, _ => True
theorem safe_carried (ρ L s) (x : (Move F Φ ⊕ Small Φ) ⊕ Handle G × PadInput G) (z : Desk G × Held Φ) (hx : padOk x) (h : Runs z.2.1.runs) :
    Lined (fun r => padAns x r.1 ∧ Runs r.2.2.1.runs) (carried ρ L s x z) := by
  rcases x with x | x
  · exact Safe.map (Safe.serve (I := fun z : Held Φ => Runs z.1.runs) (safe_ground ρ s) (safe_wiring L s.W x z.1) h)
  · exact ⟨hx, fun _ _ => ⟨trivial, h⟩⟩
def Booked (b : Book Φ) : Prop := ∀ y ∈ b.runs, y.1 ∉ G.C
theorem safe_paddingParts (Ψ : Wider Φ) (x : Move F Φ ⊕ Small Φ) (b : Book Φ) (h : Booked b) :
    Safe padOk padAns (fun r => moveAns x r.1 ∧ Booked r.2) (paddingParts Ψ x b) := by
  rcases x with x | x
  swap; · exact ⟨trivial, fun _ _ => ⟨trivial, h⟩⟩
  let ok : Move F Φ ⊕ Handle G × PadInput G → Prop | .inl _ => True | .inr y => Both' y.1.2
  let ans : (y : Move F Φ ⊕ Handle G × PadInput G) → Two Move.Reply (fun _ => Pad) y → Prop | .inl y, r => moveAns (.inl y) r | .inr _, _ => True
  have ps (y : Move F Φ) : Safe ok ans (moveAns (.inl y)) (pass y) := ⟨trivial, fun _ a => a⟩
  refine Safe.via (ok := ok) (ans := ans) (fun y a => by rcases y with y | y <;> exact ⟨a, fun _ b => b⟩) ?_
  cases x with
  | start j t =>
    refine Safe.map ((ps _).mono fun r a => ⟨a, ?_⟩)
    cases r
    · exact h
    · exact fun y m => (List.mem_append.1 m).elim (h y) fun e => List.mem_singleton.1 e ▸ a rfl
  | begin c ns => exact Safe.map ((ps _).mono fun r a => ⟨a, by cases r <;> exact h⟩)
  | reply c r held sum tags =>
    simp only [padding]
    split
    · rename_i i t ns x e _
      refine .ite (fun _ => Safe.bind (P := fun _ => True) (Safe.map (Safe.mapM _ fun j m => Safe.map (.ite (fun _ => trivial) fun c => ?_)))
        fun _ _ => Safe.map ((ps _).mono fun _ _ => ⟨trivial, h⟩)) fun _ => Safe.map ((ps _).mono fun _ _ => ⟨trivial, h⟩)
      exact ⟨both_of (h _ (List.mem_of_getElem? e)) c (ne_of_mem_erase ((mem_sort _).1 m)), fun _ _ => trivial⟩
    · exact Safe.map ((ps _).mono fun _ _ => ⟨trivial, h⟩)
  | _ => exact Safe.map ((ps _).mono fun _ _ => ⟨trivial, h⟩)
def Kept (w : Whole Φ) : Prop := Booked w.1 ∧ Runs w.2.2.1.runs
theorem safe_lines (Ψ : Wider Φ) (ρ L s) (x : Move F Φ ⊕ Small Φ) (w : Whole Φ) (h : Kept w) :
    Lined (fun r => moveAns x r.1 ∧ Kept r.2) (lines Ψ ρ L s x w) :=
  Safe.map ((Safe.serve (I := fun z : Desk G × Held Φ => Runs z.2.1.runs) (safe_carried ρ L s) (safe_paddingParts Ψ x w.1 h.1) h.2).mono
    fun _ a => ⟨a.1.1, a.1.2, a.2⟩)
theorem safe_atop (Ψ : Wider Φ) (ρ L s) (K : After F α) (x : Move F Φ ⊕ Small Φ) (w : Whole Φ) (h : Kept w) (k) :
    Safe (fun | .inl _ => True | .inr y => Both' y.1.2) (fun _ _ => True) (fun r => moveAns x r.1.1 ∧ Kept r.1.2)
      ((lines Ψ ρ L s x w).serve (atop K) k) :=
  (Safe.serve (I := fun _ => True) (fun y k a _ => by
    rcases y with y | y
    · exact (Safe.via (ans := fun _ _ => True) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) (Safe.all (ok := fun _ => True) (fun _ => trivial) _)).mono
        fun _ _ => ⟨trivial, trivial⟩
    · exact ⟨a, fun _ _ => ⟨trivial, trivial⟩⟩) (safe_lines Ψ ρ L s x w h) trivial).mono fun _ a => a.1
end MoulinUnaided.EngineWire.Pairs

namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Digest)
open MoulinUnaided.EngineWire (Suite Wider Asking nameOf fixed_then fixed_list sum_pairs)
open MoulinUnaided.EngineWire.Pairs (Both' both_of moveAns safe_atop)
variable {G : Setup} {F : Face G} {Φ : Suite G} {α β : Type} {Ψ : Wider Φ} (Ξ : Widest Ψ) (p : Fin G.n → Fin G.n → B32)

def upOk : (MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G → Prop
  | .inr (.inr y) => Both' y.1 | _ => True
def upAns : (x : (MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G) →
    Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil) x → Prop
  | .inl x, r => moveAns x r | .inr _, _ => True
def Noted (b : Notes F) : Prop := ∀ y ∈ b.views, y.1 ∉ G.C
theorem safe_layer (x) (b : Notes F) (h : Noted b) : Safe (upOk (Φ := Φ)) upAns (fun r => True ∧ Noted r.2) (layer Ξ p x b) := by
  have ps (y : MoulinUnaided.EngineWire.Move F Φ) : Safe upOk upAns (moveAns (.inl y)) (pass y) := ⟨trivial, fun _ a => a⟩
  have os (z : Ora₆ G) : Safe (upOk (F := F) (Φ := Φ)) upAns (fun _ => True) (ora z) := ⟨trivial, fun _ _ => trivial⟩
  rcases x with (x | x) | x
  · cases x with
    | key => exact ⟨trivial, h⟩
    | base x => exact Safe.map ((ps _).mono fun _ _ => ⟨trivial, h⟩)
    | G x => exact Safe.map ((ps _).mono fun _ _ => ⟨trivial, h⟩)
    | start j t =>
      simp only [layer]
      split
      · refine Safe.bind (Safe.mapM _ fun c _ => ?_) fun _ _ => Safe.map ((ps (.start j t)).mono fun r a => ⟨trivial, ?_⟩)
        · exact (os _).bind fun _ _ => (ps (.key ..)).mono fun _ _ => trivial
        cases r
        · exact h
        · exact fun y m => (List.mem_append.1 m).elim (h y) fun e => List.mem_singleton.1 e ▸ a rfl
      · exact ⟨trivial, h⟩
    | begin c ns => exact Safe.map ((ps _).mono fun r _ => ⟨trivial, by cases r <;> exact h⟩)
    | reply c r held sum tags =>
      simp only [layer]
      split
      swap; · exact ⟨trivial, h⟩
      rename_i i d e
      have hi := h _ (List.mem_of_getElem? e)
      refine (ps _).bind fun m _ => ?_
      cases m with
      | none => exact ⟨trivial, h⟩
      | some m =>
        refine Safe.bind (P := fun _ => True) (Safe.map (Safe.mapM _ fun j m => Safe.map (.ite (fun _ => Safe.map (os _)) fun c => ?_)))
          fun _ _ => ⟨trivial, fun y m => (List.mem_or_eq_of_mem_set m).elim (h y) fun e => e ▸ hi⟩
        exact ⟨both_of hi c (ne_of_mem_erase ((mem_sort _).1 m)), fun _ _ => trivial⟩
    | pass c v tags =>
      simp only [layer]
      split
      swap; · exact ⟨trivial, h⟩
      exact (os _).bind fun _ _ => Safe.map ((ps _).mono fun r _ => ⟨trivial, by cases r <;> exact h⟩)
  · exact ⟨trivial, fun _ _ => ⟨trivial, h⟩⟩
  · exact Safe.map ((os _).mono fun _ _ => ⟨trivial, h⟩)
theorem honestPairs : HonestPairs := fun G α F Φ _ _ Ψ Ξ p A ρ K s y => by
  refine Safe.only (P := fun _ => True) (Safe.bind (Safe.serve (P := fun _ => True) (ok := upOk) (ans := upAns)
    (I := fun t : MoulinUnaided.EngineWire.Whole Φ × K.σ => MoulinUnaided.EngineWire.Pairs.Kept t.1) (fun x t a h => ?_)
    (Safe.map ((Safe.serve (ans := fun _ _ => True) (fun x b _ h => safe_layer Ξ p x b h) (Safe.all (ok := fun _ => True) (fun _ => trivial) _)
      (fun _ m => absurd m List.not_mem_nil)).mono fun _ _ => trivial))
    ⟨fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil⟩) fun r _ => ?_)
  · rcases x with x | z | y
    · exact Safe.map (Safe.via (fun y a => by rcases y with y | y <;> exact ⟨a, fun _ _ => trivial⟩) (safe_atop Ψ ρ _ s K x t.1 h t.2))
    · exact ⟨trivial, fun _ _ => ⟨trivial, h⟩⟩
    · exact ⟨a, fun _ _ => ⟨trivial, h⟩⟩
  · exact Safe.map (Safe.via (ans := fun _ _ => True) (fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) (Safe.all (ok := fun _ => True) (fun _ => trivial) _))
theorem cancels : Cancels := fun G F Φ Ψ Ξ p g d => by
  let x (i j : Fin G.n) : VeilInput G := (d.2.length + 1, min i j, max i j, chain (Φ.hash ∘ .inl) (nameOf d) d.2)
  let s (i j : Fin G.n) : Veil := g (.inr (.inr ((min i j, max i j), x i j)))
  let y (i j : Fin G.n) : Veil := if j ∈ G.C then (Ξ.F (g (.inr (.inl (.pair (p i j))))) (.inr (x i j))).2 else s i j
  refine ⟨fun i => ∑ j ∈ d.1.old.erase i, if i < j then y i j else -y i j, fun i => ?_, ?_⟩
  · rw [veil, map_eq_pure_bind, fixed_then g (fixed_list g (v := fun j => if i < j then y i j else -y i j) (fun j => ?_) _),
      ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
    · rfl
    · by_cases c : j ∈ G.C <;> simp only [y, c, if_true, if_false] <;> rfl
  · rw [← zero_add (∑ i ∈ d.1.old \ G.C, ∑ j ∈ d.1.old ∩ G.C, _), ← sum_pairs (d.1.old \ G.C) s fun i j => by
      dsimp only [s, x]; rw [min_comm i j, max_comm i j], ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    beta_reduce
    rw [show d.1.old.erase i = (d.1.old \ G.C).erase i ∪ d.1.old ∩ G.C by
      ext j; have := mem_sdiff.1 hi
      simp only [mem_erase, mem_union, mem_sdiff, mem_inter]
      by_cases c : j ∈ G.C <;> simp only [c, not_true, not_false_iff, and_true, and_false, false_or, or_false]
      exact ⟨And.right, fun h => ⟨fun e => this.2 (e ▸ c), h⟩⟩,
      sum_union (disjoint_left.2 fun j a b => (mem_sdiff.1 (mem_of_mem_erase a)).2 (mem_inter.1 b).2)]
    exact congrArg₂ _ (sum_congr rfl fun j hj => by simp only [y, if_neg (mem_sdiff.1 (mem_of_mem_erase hj)).2])
      (sum_congr rfl fun j hj => by simp only [y, if_pos (mem_inter.1 hj).2, x])

end Glaze.Game.OnKeys
