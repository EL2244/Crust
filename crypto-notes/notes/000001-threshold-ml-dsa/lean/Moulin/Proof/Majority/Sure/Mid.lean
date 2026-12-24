import Moulin.Proof.Majority.Sure.Patch
open Moulin.Proof.Real.Firm.Scribe MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join hiding serve_call
open Moulin.Proof.FirmUp (Book Plea Entry noting)
open Moulin.Proof.Real.Firm.Scribe (Sure Only serve_call serve_map low mid bare Left gate_noting yields_inRun yields_inWave)
open MoulinUnaided.Whole.PadLayer (mask unpads)
open Moulin.Proof.Box (X)
variable {G : Setup} {D : Owed} {s : Box.State G} {x : Call G} {c r : ℕ} {j : Party G} {κ K : Tally G} {l : Book}
  {ρ : List (Run G)} {k : PadLayer.Kept G} {z z' : Box.State G × Book} {sets : List (Finset (Party G))}

def Ran (D : Owed) (κ K : Tally G) (ρ : List (Run G)) (z z' : Box.State G × Book) : Prop := Low D κ K z z' ∧ z'.1.runs = ρ
theorem low_up (x h) (z : Box.State G × Book) : bare Moulin.Proof.Real.Firm.Scribe.low (.inl (.up ⟨x, h⟩)) z = noting Box.answer Moulin.Proof.FirmUp.adds x z := by
  rw [bare, Moulin.Proof.Real.Firm.Scribe.low, Join.translate, Moulin.Proof.Real.Firm.Scribe.serve_call]
theorem low_sim : ∀ x z z', Left (Plain D) x → Ran D κ K ρ z z' → Sim (Both (Ran D κ K ρ)) (bare Moulin.Proof.Real.Firm.Scribe.low x z) (bare Moulin.Proof.Real.Firm.Scribe.low x z')
  | .inl (.up ⟨x, _⟩), _, _, hx, h => by
    rw [low_up, low_up]
    exact (noting_sim h.1 hx.1 hx.2).mono fun _ _ e => ⟨e.1, e.2.1, e.2.2.1.trans h.2⟩
  | .inl (.coin ..), _, _, _, h => by
    simp only [bare, Moulin.Proof.Real.Firm.Scribe.low, Join.translate, Moulin.Proof.Real.Firm.Scribe.serve_map, Moulin.Proof.Real.Firm.Scribe.serve_call]
    exact .map ((noting_sim h.1 (x := .toss ..) trivial nofun).mono fun _ _ e => ⟨congrArg (Option.map downCoin) e.1, e.2.1, e.2.2.1.trans h.2⟩)
  | .inl (.gate ..), _, _, hx, _ => hx.elim
  | .inr e, _, _, _, _ => e.elim
theorem unpads_plain (L : Seen G) : ∀ l, Only (Left (Plain D)) (unpads L l)
  | [] => trivial
  | _ :: l => .bind (.call ⟨trivial, nofun⟩) fun _ => (unpads_plain L l).map
def Kept {β : Type} (D : Owed) (κ : Tally G) (k : PadLayer.Kept G) (ρ : List (Run G)) (r r' : (β × PadLayer.Kept G) × Box.State G × Book) : Prop :=
  r.1.1 = r'.1.1 ∧ r.1.2 = merge κ r'.1.2 ∧ r'.1.2.1 = k.1 ∧ Ran D κ r'.1.2.2 ρ r.2 r'.2
theorem mask_sim (h : Ran D κ k.2 ρ z z') (y j r) {L : Seen G} (hL : ¬ Four L) (l) :
    Sim (Kept D κ k ρ) ((mask y j r L l (merge κ k)).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z) ((mask y j r L l k).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z') := by
  have e : (merge κ k).2 ((merge κ k).1.getD r ∅, r, L) = k.2 (k.1.getD r ∅, r, L) := if_neg hL
  simp only [mask, e, Moulin.Proof.Real.Firm.Scribe.serve_map]
  refine .map ((Sim.serve low_sim (A := ite _ _ _) ?_ _ _ h).mono fun a b ⟨e1, e2, e3⟩ => ⟨by rw [e1], ?_, rfl, ⟨e2.1, e2.2.1, ?_⟩, e3⟩)
  · split_ifs
    exacts [(unpads_plain ..).map, .sample]
  · refine Prod.ext rfl (funext fun d => ?_)
    by_cases hd : d = (k.1.getD r ∅, r, L)
    · subst hd; simp only [merge, update_self, if_neg hL, e1]
    · simp only [merge, update_of_ne hd]
  · exact e2.2.2.congr fun d f => update_of_ne (fun e => hL (by rw [e] at f; exact f)) ..
theorem ahead_at (l : List (Party G × ℕ × Seen G)) :
    (ahead D l)[c]? = l[c]?.map fun b => (D c).elim b fun w => (b.1, b.2.1, .four w.1 :: b.2.2) := List.getElem?_mapIdx
theorem listed_ahead (l : List (Party G × ℕ × Seen G)) {L : Seen G} (hL : ¬ Four L) :
    ((ahead D l).zipIdx.filter fun b => b.1.2.1 = r ∧ L <:+ b.1.2.2).map (·.2) =
      (l.zipIdx.filter fun b => b.1.2.1 = r ∧ L <:+ b.1.2.2).map (·.2) := by
  have e : (ahead D l).zipIdx = l.zipIdx.map fun b => ((D b.2).elim b.1 fun w => (b.1.1, b.1.2.1, .four w.1 :: b.1.2.2), b.2) :=
    List.ext_getElem? fun c => by
      simp only [List.getElem?_zipIdx, List.getElem?_map, ahead_at, Option.map_map, zero_add]; rfl
  rw [e, List.filter_map, List.map_map]
  refine congrArg (List.map _) (List.filter_congr fun b _ => ?_)
  refine decide_eq_decide.2 ?_
  dsimp only
  cases D b.2 with
  | none => rfl
  | some w =>
    have : L ≠ .four w.1 :: b.1.2.2 := fun e => hL (e ▸ trivial)
    simp only [Option.elim, List.suffix_cons_iff, this, false_or]
def Fresh (D : Owed) (x : Call G) (r : Option Msg × Box.State G) : Prop := r.1.isSome →
  PadLayer.moved x (ahead D r.2.look.2.1) = PadLayer.moved x r.2.look.2.1 ∧ ∀ b ∈ PadLayer.moved x r.2.look.2.1, ¬ Four b.2.2
theorem low_look (z : Box.State G × Book) : bare Moulin.Proof.Real.Firm.Scribe.low (.inl (.up ⟨.look, trivial⟩)) z = pure (z.1.look, z) := rfl
theorem cover_sim (h : Ran D κ k.2 ρ z z') (m) (f : Fresh D x (m, z'.1)) :
    Sim (Kept D κ k ρ) ((PadLayer.cover x m (merge κ k)).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z) ((PadLayer.cover x m k).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z') := by
  have same : Sim (Kept D κ k ρ) (pure (((m, none), merge κ k), z) : X (((Option Msg × Option Long) × _) × _))
    (pure (((m, none), k), z')) := .pure ⟨rfl, rfl, rfl, h⟩
  simp only [PadLayer.cover, PadLayer.pass, Box.serve_bind, Moulin.Proof.Real.Firm.Scribe.serve_call, low_look, pure_bind, h.1.1, look_patch]
  rcases m with _ | m
  · exact same
  obtain ⟨e, n⟩ := f rfl
  simp only [Option.bind_some, e]
  rcases e' : PadLayer.moved x z'.1.look.2.1 with _ | ⟨j, r, L⟩
  · exact same
  have hL : ¬ Four L := n _ e'
  simp only [Option.map_some, listed_ahead _ hL]
  split_ifs
  exacts [mask_sim h _ _ _ hL _, mask_sim h _ _ _ hL _, same]
theorem fresh_net (h : D s.requests.length = none) (r j y) : Yields (Fresh D (.net r j y)) (Box.answer (.net r j y) s) := by
  by_cases hy : ∃ ts m, y = .request ts m
  swap; · exact .all fun _ _ => by cases y <;> first | exact ⟨rfl, nofun⟩ | exact (hy ⟨_, _, rfl⟩).elim
  obtain ⟨ts, m, rfl⟩ := hy
  refine yields_inRun (P := Fresh D _) nofun fun u _ => ?_
  unfold State.step
  dsimp only
  split <;> first | contradiction | exact .pure nofun | skip
  unfold State.begin
  dsimp only
  split_ifs <;> first | exact .pure nofun | skip
  all_goals
    refine .any fun mu => .pure (on_some fun _ => ?_)
    simp [PadLayer.moved, State.look, ahead, List.mapIdx_append, h, Four]
theorem fresh_turn {y} (hx : Easy D (.turn (G := G) c y)) : Yields (Fresh D (.turn c y)) (Box.answer (.turn c y) s) := by
  have hc : D c = none := by_contra fun n => hx.turn n y rfl
  have key {s' : Box.State G} {a b : Request G} {m} (ha : s.requests[c]? = some a) (hw : s'.requests = s.requests.set c b) (f : ¬ Four b.seen) :
      Fresh D (.turn c y) (some m, s') := fun _ => by
    simp only [PadLayer.moved, ahead_at, hc, Option.elim_none, Option.map_id', State.look, hw, List.getElem?_map,
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, true_and]
    exact on_some f
  refine yields_inWave (P := Fresh D _) nofun fun u a ha _ => ?_
  unfold State.turn
  dsimp only
  split
  · exact .any fun _ => .pure (by split_ifs <;> exact on_some (key ha rfl id))
  · exact .pure (on_some (key ha rfl id))
  · exact hx.elim
  · exact .pure nofun
theorem mid_eq (x : Ask G) (z : PadLayer.Kept G × Box.State G × Book) :
    mid x z = (fun r => (r.1.1, r.1.2, r.2)) <$> (PadLayer.host x z.1).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z.2 := rfl
theorem mid_sim : ∀ x z z', Left (Plain D) x → Mid sets D z z' → Sim (Both (Mid sets D)) (bare mid x z) (bare mid x z')
  | .inr e, _, _, _, _ => e.elim
  | .inl x, (_, z), (k, z'), hx, ⟨κ, rfl, e1, e2, h⟩ => by
    have h : Ran D κ k.2 z'.1.runs z z' := ⟨h, rfl⟩
    refine .map (Sim.mono (S := Kept D κ k z'.1.runs) ?_ fun a b ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, κ, a2, a3.trans e1, a5 ▸ e2, a4⟩)
    have go (y : Ask G) (hy : Plain D y) {β : Type} (f : y.Reply → β) : Sim (Kept D κ k z'.1.runs)
        (((fun r => (f r, merge κ k)) <$> PadLayer.pass y).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z) (((fun r => (f r, k)) <$> PadLayer.pass y).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z') := by
      rw [Moulin.Proof.Real.Firm.Scribe.serve_map, Moulin.Proof.Real.Firm.Scribe.serve_map, PadLayer.pass, Moulin.Proof.Real.Firm.Scribe.serve_call, Moulin.Proof.Real.Firm.Scribe.serve_call]
      exact .map ((low_sim (.inl y) _ _ hy h).mono fun a b e => ⟨congrArg f e.1, rfl, rfl, e.2⟩)
    have moves (y : Call G) (o) (hy : Plain D (.up ⟨y, o⟩)) (cv : Ask.Reply (.up ⟨y, o⟩) → Option Msg)
        (f : Yields (fun r => Fresh D y (cv r.1, r.2)) (Box.answer y z'.1)) : Sim (Kept D κ k z'.1.runs)
        ((PadLayer.pass (.up ⟨y, o⟩) >>= fun m => PadLayer.cover y (cv m) (merge κ k)).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z)
        ((PadLayer.pass (.up ⟨y, o⟩) >>= fun m => PadLayer.cover y (cv m) k).serve (bare Moulin.Proof.Real.Firm.Scribe.low) z') := by
      rw [Box.serve_bind, Box.serve_bind, PadLayer.pass, Moulin.Proof.Real.Firm.Scribe.serve_call, Moulin.Proof.Real.Firm.Scribe.serve_call]
      refine ((low_sim (.inl (.up ⟨y, o⟩)) _ _ hy h).sure (P := fun r => Fresh D y (cv r.1, r.2.1)) ?_).bind fun a b e => ?_
      · rw [low_up]; exact .map (.of f)
      · rw [e.1.1]; exact cover_sim e.1.2 _ e.2
    rcases x with ⟨x, o⟩ | _ | _
    · cases x with
      | unpad => exact .pure ⟨rfl, rfl, rfl, h⟩
      | net r j y => exact moves _ o hx id (fresh_net (h.1.2.2.fresh le_rfl) r j y)
      | turn c y => exact moves _ o hx id (fresh_turn hx.1)
      | ora z => exact go (.up ⟨.ora z, o⟩) hx (·, none)
      | relay r j L => exact go (.up ⟨.relay r j L, o⟩) hx (·, none)
      | look => exact (hx.2 rfl).elim
      | _ => exact o.elim
    · exact go (.coin ..) hx id
    · exact hx.elim
theorem mid_gate (rid a u out) {z z'} (h : Mid sets D z z') :
    Sim (fun r r' => r.1 = r'.1 ∧ Mid (if r'.1.isSome then sets ++ [a.t.old] else sets) D r.2 r'.2)
      (mid (.gate rid a u out) z) (mid (.gate rid a u out) z') := by
  obtain ⟨_, _, l⟩ := z
  obtain ⟨k, s, l'⟩ := z'
  obtain ⟨κ, rfl, rfl, e, rfl, w, B⟩ := h
  refine .map ?_
  simp only [PadLayer.host, Box.serve_bind, PadLayer.pass, Moulin.Proof.Real.Firm.Scribe.serve_call, bare, Moulin.Proof.Real.Firm.Scribe.low]
  rw [gate_noting, gate_noting, patch_gate, Functor.map_map]
  have e : s.runs.map Run.parties = k.1 := e
  refine Sim.bind (S := fun r r' : Firsts G × Box.State G × Book => r.1 = r'.1 ∧ Low D κ k.2 r.2 r'.2 ∧ r'.2.1.runs.map Run.parties =
    if r'.1.isSome then k.1 ++ [a.t.old] else k.1) (.same ((B.gate rid a u out).mono fun r j => ⟨rfl, ⟨rfl, w, j.1⟩, e ▸ j.2⟩)) ?_
  rintro ⟨f, z⟩ ⟨_, z'⟩ ⟨rfl, h, e⟩
  cases f with
  | none => exact .pure ⟨rfl, κ, rfl, rfl, e, h⟩
  | some f =>
    simp only [Option.elim, Moulin.Proof.Real.Firm.Scribe.serve_map]
    exact .map (.bind (p := sample _) (q := sample _) (.refl (S := Eq) (.all fun _ => rfl)) fun _ _ r =>
      .pure ⟨r ▸ rfl, κ, rfl, rfl, e, h⟩)
end MoulinUnaided.Whole.StrongWin
