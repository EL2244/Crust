import MoulinMajority.Adaptive.Proof.LightDefs
/-! # The light simulator: steps read streams within their session alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {t : Task G} {i j : Party G} {o o' : PartyState G}

theorem pad_eq {s : Finset (Party G)} {x x' : Party G → PairStreams × PairStreams} (h : ∀ j ∈ s, x j = x' j) (u : Use) :
    padOver i s x u = padOver i s x' u := by
  unfold padOver; split_ifs
  · exact sum_congr rfl fun j hj => by rw [h j (mem_of_mem_erase hj)]
  · rfl
theorem seat_old (h : j ∈ t.parties) : j ∈ seats t := mem_union_left _ h
theorem old_of_dealer (h : j ∈ t.dealers) : j ∈ t.parties := by
  cases t <;> first | exact (mem_sort _).1 (List.mem_of_mem_take h) | exact (mem_sort _).1 h
theorem old_of_rounder (h : j ∈ t.rounders) : j ∈ t.parties := (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem old_of_signer (h : j ∈ t.signers) : j ∈ t.parties := by
  unfold Task.signers at h; split at h
  exacts [(mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)), h]
theorem seat_holder {b : Bool} (h : j ∈ t.holders b) : j ∈ seats t := by
  unfold Task.holders at h; split_ifs at h
  exacts [seat_old ((mem_sort _).1 h), mem_union_right _ ((mem_sort _).1 h), seat_old (old_of_dealer h)]
theorem seat_seeded {b : Bool} (h : j ∈ t.seeded b i) : j ∈ seats t := by
  have := List.mem_rotate.1 (List.mem_of_mem_take h); split_ifs at this
  exacts [seat_old (old_of_dealer this), seat_holder this]
theorem pack_seat {b : Bool} (h : j ∈ Packed.holders t b) : j ∈ t.parties := by
  have := (mem_sort _).1 h; split_ifs at this
  exacts [old_of_signer this, this]
theorem pack_told {b : Bool} {g : ℕ} (h : j ∈ Packed.toldParties t b i g) : j ∈ t.parties := by
  have sub {x} (m : x ∈ Packed.openParties t b g) : x ∈ t.parties := pack_seat (List.mem_rotate.1 (List.mem_of_mem_take m))
  unfold Packed.toldParties at h; dsimp only at h; split_ifs at h
  exacts [sub (List.mem_of_mem_erase h), sub (List.mem_of_mem_tail h), sub h]
theorem through_congr {s : Finset (Party G)} {v v' : Party G → Vals} {x : ℕ} (h : ∀ j ∈ s, v j = v' j) :
    through G.point s v x = through G.point s v' x := sum_congr rfl fun j hj => by rw [h j hj]
theorem outputs_congr {x x' : Party G → Vals} (e : ∀ j ∈ t.parties, x j = x' j) : Packed.outputs t x = Packed.outputs t x' :=
  funext fun _ => sum_congr rfl fun j hj => by rw [e j hj]

section
variable (h : Near t o o')
include h
theorem Near.old (m : j ∈ t.parties) : o.streams j = o'.streams j := h.keys j (seat_old m)
theorem pack_poly (b : Bool) : Packed.poly t i o b = Packed.poly t i o' b := by
  funext x g; unfold Packed.poly through
  refine sum_congr rfl fun j hj => ?_
  simp only [h.old (pack_seat (List.mem_toFinset.1 (mem_of_mem_erase (mem_sdiff.1 hj).1)))]
theorem pack_entry (b : Bool) : Packed.entry t i o b = Packed.entry t i o' b := by
  funext j; unfold Packed.entry; congr 1; funext g
  split_ifs with c
  · rw [pack_poly h, h.old (pack_told c)]
  · rfl
theorem pack_points (b : Bool) : Packed.points t i o b = Packed.points t i o' b := by
  unfold Packed.points
  rw [h.handed, pack_poly h, outputs_congr (x' := fun j => if j = i then Packed.poly t i o' b (G.point i) else nth ((o'.streams j).2 (.point b)))]
  intro j hj; rw [h.old hj]
theorem pack_held : Packed.eval t i o = Packed.eval t i o' := by funext x; simp only [Packed.eval, pack_points h]
theorem pack_tie : Packed.tie t i o = Packed.tie t i o' := by funext g s; simp only [Packed.tie, pack_poly h]
theorem pack_own : Packed.cover t i o i = Packed.cover t i o' i := by
  unfold Packed.cover; dsimp only
  rw [if_pos rfl, if_pos rfl, pack_tie h, sum_congr rfl fun j hj => by rw [h.old (mem_erase.1 hj).2]]
theorem pack_cover (m : j ∈ t.parties) : Packed.cover t i o j = Packed.cover t i o' j := by
  by_cases e : j = i
  · subst e; exact pack_own h
  · unfold Packed.cover; dsimp only; rw [if_neg e, if_neg e, h.old m]
theorem pack_toldCovers : Packed.toldCovers t i o = Packed.toldCovers t i o' := by
  have e (x : ℕ) : through G.point t.parties (Packed.cover t i o) x = through G.point t.parties (Packed.cover t i o') x :=
    through_congr fun j hj => pack_cover h hj
  simp only [Packed.toldCovers, pack_tie h, e]
theorem pack_covers : Packed.covers t i o = Packed.covers t i o' := by
  funext n; unfold Packed.covers
  rw [outputs_congr (x' := fun j => if j = i then Packed.cover t i o' i else nth ((o'.streams j).2 (.deal false)))]
  intro j hj; rw [pack_own h, h.old hj]
theorem pack_showing (r n l) : Packed.covered t i r n l o = Packed.covered t i r n l o' := by
  simp only [Packed.covered, pack_held h, pack_covers h]
theorem pad_old (u : Use) : padOver i t.parties o.streams u = padOver i t.parties o'.streams u := pad_eq (fun _ m => h.old m) u
theorem pad_dealers (u : Use) : padOver i t.dealers.toFinset o.streams u = padOver i t.dealers.toFinset o'.streams u :=
  pad_eq (fun _ m => h.old (old_of_dealer (List.mem_toFinset.1 m))) u
theorem pad_rounders (u : Use) : padOver i t.rounders o.streams u = padOver i t.rounders o'.streams u :=
  pad_eq (fun _ m => h.old (old_of_rounder m)) u
theorem curve_eq (b : Bool) (x : ℕ) : o.curve t i b x = o'.curve t i b x := by
  unfold PartyState.curve
  exact through_congr fun j hj => by rw [h.keys j (seat_seeded (List.mem_toFinset.1 hj))]
variable (P : Plan)
theorem entry_eq (b : Bool) : P.entry t i o b = P.entry t i o' b := by
  funext j; unfold Plan.entry; split_ifs with u
  · rw [curve_eq h, h.keys j (seat_holder u.2.1)]
  · rfl
theorem points_eq (b : Bool) : P.points t i o b = P.points t i o' b := by
  unfold Plan.points; split_ifs
  · unfold Plan.outputs; congr 1; funext n
    refine sum_congr rfl fun j hj => ?_
    simp only [curve_eq h, h.old (old_of_dealer (List.mem_toFinset.1 hj)), h.handed]
  · rfl
theorem held_eq : P.eval t i o = P.eval t i o' := by funext x; simp only [Plan.eval, points_eq h]
theorem mask_eq : P.nonceMask t i o = P.nonceMask t i o' := by
  unfold Plan.nonceMask; split_ifs with c
  · exact points_eq h P true
  · unfold Packed.nonceMask; rw [pack_points h]
omit P in
theorem padded_eq (f n : ℕ) (x : ℕ → Moulin.Fp) : o.padded t i f n x = o'.padded t i f n x := by
  simp only [PartyState.padded, pad_dealers h]
theorem additive_eq : P.additiveShare t i o = P.additiveShare t i o' := by
  funext n; simp only [Plan.additiveShare, Plan.weightedMask, mask_eq h, pad_rounders h]
theorem round_eq : P.roundedShare t i o = P.roundedShare t i o' := by
  funext c; simp only [Plan.roundedShare, additive_eq h, h.dith]
theorem field_eq : P.roundingMessage t i o = P.roundingMessage t i o' := by
  simp only [Plan.roundingMessage, round_eq h, Plan.weightedMask, mask_eq h, pad_rounders h]
theorem audit_eq (r : Broadcast G) : P.audit t i o r = P.audit t i o' r := by
  simp only [Plan.audit, mask_eq h, h.dith]
end

/-- The messages of the steps read streams within the session alone, and the result meets fin. -/
def Reads (t : Task G) (fin : β → Prop) : PreCommit G β → Prop
  | .done b => fin b
  | .send m k => (∀ o o', Near t o o' → m.body o = m.body o') ∧ ∀ r l, Reads t fin (k r l)
  | _ => True
theorem Reads.bind {p : PreCommit G α} {f : α → PreCommit G β} {fin : α → Prop} {fin' : β → Prop} (h : Reads t fin p)
    (hf : ∀ a, Reads t fin' (f a)) : Reads t fin' (p >>= f) := by
  show Reads t fin' (p.bind f)
  induction p with
  | done a => exact hf a
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => trivial
theorem Reads.local {p : PreCommit G (PrepResult G)} (h : Reads t (Outs t) p) : Local t p := by
  induction p with
  | done a => exact h
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | _ => trivial
theorem reads_flight {m : Outgoing G (PartyState G)} (h : ∀ o o', Near t o o' → m.body o = m.body o') :
    Reads t (fun _ => True) (exchange m : PreCommit G _) := ⟨h, fun _ _ => trivial⟩
theorem reads_require (p : Prop) : Reads t (fun _ => True) (require p : PreCommit G _) := by
  unfold require; split_ifs <;> trivial
theorem reads_fitted (s : Finset (Party G)) (f : ℕ) (l) : Reads t (fun _ => True) (fitted s f l : PreCommit G _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem reads_listing {s e : Finset (Party G)} {x : PartyState G → Vals} (h : ∀ o o', Near t o o' → x o = x o') :
    Reads t (fun _ => True) (listing i s e x : PreCommit G _) := ⟨fun o o' a => by simp only [h o o' a], fun _ _ => trivial⟩
theorem reads_coin {x : PartyState G → Vals} (h : ∀ o o', Near t o o' → x o = x o') : Reads t (fun _ => True) (openCoin t i x) :=
  (reads_listing h).bind fun _ => (reads_fitted ..).bind fun _ => trivial
variable (P : Plan)
theorem reads_summing {n R} {x : PartyState G → ℕ → _} (h : ∀ o o', Near t o o' → x o = x o') :
    Reads t (fun _ => True) (foldRound t i n R x) :=
  (reads_flight fun o o' a => by simp only [h o o' a, padded_eq a]).bind fun _ => trivial
theorem reads_shows (p : Program Affine β) : ∀ at' seen n (x : PartyState G → Message G), (∀ o o', Near t o o' → x o = x o') →
    Reads t (fun _ => True) (P.openings t i p at' seen n x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ _ => trivial
  | step c k ih =>
    exact fun _ _ _ x h => ⟨fun o o' a => by simp only [h o o' a, padded_eq a, held_eq a],
      fun _ _ => ih _ _ _ _ _ fun _ _ _ => rfl⟩
theorem reads_check (l : List OpenedRelation) (n : ℕ) : Reads t (fun _ => True) (P.check t i l n) := by
  unfold Plan.check
  refine (reads_coin fun o o' a => by simp only [held_eq a, points_eq a]).bind fun r₀ => ?_
  refine (reads_summing fun o o' a => by simp only [held_eq a]).bind fun τ₂ => ?_
  refine (reads_coin fun o o' a => by simp only [held_eq a]).bind fun r₁ => ?_
  refine (reads_summing fun o o' a => by simp only [held_eq a]).bind fun τ₄ => ?_
  refine (reads_coin fun o o' a => by simp only [held_eq a]).bind fun r₂ => ?_
  refine (reads_require _).bind fun _ => ?_
  refine (reads_listing fun o o' a => by simp only [held_eq a, points_eq a]).bind fun _ => ?_
  exact (reads_fitted ..).bind fun _ => (reads_require _).bind fun _ => (reads_fitted ..).bind fun _ => trivial
theorem pack_shows (r : Broadcast G) (p : Program Affine β) : ∀ n seen u, Reads t (fun _ => True) (Packed.openings t i r p n seen u) := by
  induction p with
  | done b => exact fun _ _ _ => trivial
  | fail => exact fun _ _ _ => trivial
  | step c k ih =>
    intro n seen u; unfold Packed.openings
    by_cases c : n < 11
    · rw [if_pos c]
      exact ⟨fun o o' a => by simp only [audit_eq a, pack_showing a, padded_eq a, pack_held a], fun _ _ => ih ..⟩
    · rw [if_neg c]
      refine ⟨fun o o' a => by simp only [pack_showing a], fun _ _ => ?_⟩
      dsimp only; split <;> trivial
theorem pack_check (l l') : Reads t (fun _ => True) (Packed.check t i l l') := by
  have sum {n R σ x x' m} (h : ∀ o o', Near t o o' → x o = x o' ∧ x' o = x' o' ∧ m o = m o') :
      Reads t (fun _ => True) (Packed.foldRound t i n R σ x x' m) :=
    (reads_flight fun o o' a => by simp only [(h o o' a).1, (h o o' a).2.1, (h o o' a).2.2, pad_old a]).bind fun _ => trivial
  unfold Packed.check
  refine (reads_listing fun o o' a => by simp only [pack_points a]).bind fun _ => (reads_fitted ..).bind fun _ => ?_
  refine (reads_require _).bind fun _ => ?_
  refine (sum fun o o' a => by simp only [pack_held a, pack_points a, and_self]).bind fun τ₂ => ?_
  refine (reads_coin fun o o' a => by simp only [pack_points a]).bind fun r₁ => ?_
  refine (sum fun o o' a => by simp only [pack_held a, pack_points a, and_self]).bind fun τ₄ => ?_
  refine (reads_coin fun o o' a => by simp only [pack_points a]).bind fun r₂ => ?_
  refine (reads_require _).bind fun _ => ?_
  refine (reads_listing fun o o' a => by simp only [Packed.fitOf, pack_held a, pack_points a]).bind fun _ => ?_
  exact (reads_fitted ..).bind fun _ => (reads_fitted ..).bind fun _ => reads_require _
theorem pack_engine : Reads t (Outs t) (Packed.engine t i) := by
  unfold Packed.engine
  refine (reads_flight fun o o' a => by simp only [pack_entry a, pack_toldCovers a]).bind fun _ => ?_
  refine (reads_flight fun o o' a => by simp only [pack_showing a, field_eq a]).bind fun r => ?_
  refine (reads_require _).bind fun _ => (pack_shows _ _ _ _ _).bind fun _ => ?_
  refine (pack_check _ _).bind fun _ => (reads_flight fun _ _ _ => rfl).bind fun _ => (reads_require _).bind fun _ j o o' a => ?_
  simp only [pack_held a, pack_points a]
theorem reads_member : Reads t (Outs t) (P.party t i) := by
  unfold Plan.party
  refine (reads_flight fun _ _ _ => rfl).bind fun _ => ?_
  by_cases hk : t.slots ≠ 0
  · rw [if_pos hk]; exact pack_engine
  rw [if_neg hk]
  refine (reads_flight fun o o' a => by simp only [funext (entry_eq a P)]).bind fun _ => ?_
  split_ifs with hn
  · unfold Plan.engine
    refine (reads_flight fun o o' a => by simp only [padded_eq a, held_eq a, field_eq a]).bind fun r => ?_
    refine (reads_require _).bind fun _ => ?_
    refine (reads_shows P _ _ _ _ _ fun o o' a => by simp only [audit_eq a]).bind fun _ => ?_
    refine (reads_check P _ _).bind fun _ => (reads_flight fun _ _ _ => rfl).bind fun _ j o o' a => ?_
    simp only [held_eq a, points_eq a]
  · refine (reads_flight fun _ _ _ => rfl).bind fun _ j o o' a => ?_
    funext x
    cases x <;> simp only [points_eq a, curve_eq a]
theorem local_party : Local t (t.plan.party t i) := (reads_member _).local
omit P in
theorem Local.sent {p : PreCommit G (PrepResult G)} (h : Local t p) (γ : List (Got G)) (n : Near t o o') :
    ∀ s ∈ p.sent γ, s.body o = s.body o' := by
  induction γ generalizing p with
  | nil =>
    cases p with
    | send m k => intro s e; obtain rfl := List.mem_singleton.1 e; exact h.1 _ _ n
    | _ => exact fun _ e => nomatch e
  | cons r γ ih =>
    cases p with
    | send m k =>
      intro s e
      rcases List.mem_cons.1 e with rfl | e
      exacts [h.1 _ _ n, ih (h.2 r.1 r.2) s e]
    | _ => exact fun _ e => nomatch e
omit P in
theorem local_member (_ : G.Fit) (_ : t.Ok) : Local t (t.plan.party t i) := local_party
omit P in
theorem share_eq (_ : G.Fit) (_ : t.Ok) (h : Near t o o') (P : Plan) : P.additiveShare t i o = P.additiveShare t i o' := additive_eq h P
omit P in
theorem rounded_eq (_ : G.Fit) (_ : t.Ok) (h : Near t o o') (P : Plan) : P.roundedShare t i o = P.roundedShare t i o' := round_eq h P
omit P in
theorem message_eq (_ : G.Fit) (_ : t.Ok) (h : Near t o o') (P : Plan) : P.roundingMessage t i o = P.roundingMessage t i o' := field_eq h P
end MoulinMajority.Adaptive.Light
