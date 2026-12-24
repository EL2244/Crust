import MoulinMajority.Adaptive.Proof.SplitBookNext
import MoulinMajority.Adaptive.Proof.SplitBookTold
/-! # The ledger and the state after the commit point -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {z z' : Stand G} {l l' : Ledger G} {F : Finset (Party G)} {s : State G} {a : OnlineRun G}

theorem Kept.took (K : Kept l F s) {c : ℕ} (ha : s.runs[c]? = some a) (r : Broadcast G) : Kept l F (s.put c (a.took r)) := by
  let _ := Bad.of (G := G) ∅
  have U : Up l F s l F (s.put c (a.took r)) := .refl (fun _ => id) fun _ => id
  refine K.set ha rfl ⟨rfl, a.transcript.pre_cons r⟩ U.tags U.stored (fun _ => .inl) ?_ fun _ => .inl
  rcases K.runs a (List.mem_of_getElem? ha) with h | ⟨nb, I, st, res, -⟩
  exacts [.inl ⟨h.1, nofun⟩, .inr ⟨nb, I, U.seat (st.took r), res, nofun⟩]
theorem Kept.next (K : Kept l F s) (c r p) : Kept l F (@nextOf (Bad.of F) G g s c r p).2 := by
  unfold nextOf
  rcases ha : s.runs[c]? with _ | a
  · exact K
  dsimp only
  rcases h : @Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r p with _ | x | P
  · exact K
  · exact K.took ha r
  · exact (K.took ha r).ends (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) rfl
      ((K.ready (List.mem_of_getElem? ha) h).same (fun _ => id) fun _ => id)
theorem Kept.sign (K : Kept l F s) (c ts msg) : Kept l F (openOf g s c ts msg).2 := by
  unfold openOf
  rcases ha : s.runs[c]? with _ | a
  · exact K
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact K
  · exact K
  dsimp only
  split_ifs
  swap
  · exact K
  rcases K.runs a (List.mem_of_getElem? ha) with h | ⟨-, I, -, res, -⟩
  swap
  · exact absurd hp (res pool)
  have K₁ : Kept l F (s.put c (a.left pool ts)) :=
    K.set ha rfl (After.refl a) (fun _ => id) (fun _ => id) (fun _ => .inl) (.inl h) fun _ => .inl
  refine (K₁.add (a := a.wave ts msg) (.inl ⟨h.1, nofun⟩) fun nb => absurd h.1 nb).ends ?_ rfl (.inl ⟨h.1, only_signing ..⟩)
  show (s.runs.set c _ ++ [_])[s.runs.length]? = _
  rw [List.getElem?_append_right (by simp)]; simp
theorem Kept.enter (K : Kept l F s) {e : Entry G} (C : Comes l F s e) (u : Vals) : Kept l F (enterOf g e s u).2 := by
  let _ := Bad.of (G := G) ∅
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  by_cases b : Batch (⟨t, past⟩ : Transcript G)
  · refine (K.add (a := Entry.run ⟨j, ⟨t, past⟩, no, of, told, out⟩ s u) (.inl ⟨b, nofun⟩) fun nb => absurd b nb).ends (add_get ..) rfl (.inl ⟨b, ?_⟩)
    cases t <;> first | exact only_load .. | cases b
  obtain ⟨hj, h | ⟨I, sid, hno, hof, len, three, mem, val, fresh⟩⟩ := C
  · exact absurd h b
  dsimp only at hj hno hof len mem val fresh
  obtain ⟨ht, one⟩ := sid_facts sid
  dsimp only at ht one
  subst ht hof
  have wide {x : Output} (h : x ≠ .wideMask) (o : OutputShares) : (o + Pi.single .wideMask u : OutputShares) x = o x := by
    rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have st : Seat l s (Entry.run ⟨j, ⟨I.1, past⟩, no, l.of no, told, out⟩ s u) I := by
    refine ⟨sid, hno, mem, len ▸ one, fun ρ e => ?_, fun S key ρ e => ?_⟩
    · show (fill I.1 j _ out + _ : OutputShares) .key = _ ∧ (fill I.1 j _ out + _ : OutputShares) .tieMask = _
      rw [wide (x := .key) nofun, wide (x := .tieMask) nofun, e]
      exact ⟨val _ nofun, val _ nofun⟩
    · show (j ∈ S → (fill I.1 j _ out + _ : OutputShares) .checkCoin = _ ∧ (fill I.1 j _ out + _ : OutputShares) .blind = _ ∧
        (j, key, (fill I.1 j ((s.share I.1 j).getD 0) out + _ : OutputShares) .key) ∈ _) ∧ (j ∉ S → (fill I.1 j _ out + _ : OutputShares) .keyMask = _)
      rw [wide (x := .checkCoin) nofun, wide (x := .blind) nofun, wide (x := .key) nofun, wide (x := .keyMask) nofun, e]
      refine ⟨fun x => ⟨(if_neg (not_not.2 x)).trans (val _ nofun), (if_neg (not_not.2 x)).trans (val _ nofun), ?_⟩,
        fun x => (if_pos x).trans ((if_pos rfl).trans (val _ nofun))⟩
      obtain ⟨v, hv⟩ := ((K.sessions.2 _ I hno).2 S key ρ e).2 j (mem_sdiff.2 ⟨x, hj⟩)
      exact (show fill (.reshare S key ρ) j _ out .key = _ from if_neg (not_not.2 x)) ▸ share_mem x hv
  refine (K.add (.inr ⟨b, I, st, nofun, nofun⟩) fun _ a ha e e' => fresh a ha e (e'.trans sid)).ends (add_get ..) rfl
    (Ready.same (s := s) (.inr ⟨b, I, st, ?_⟩) (fun _ => id) fun _ => id)
  rcases e : I.1 with ρ | ⟨S, key, n⟩ | ⟨S, key, ρ⟩
  · obtain ⟨k, hk, O⟩ := keygen_form (.keygen ρ : Task G) j (Transcript.reply ⟨.keygen ρ, past⟩ 1).sid no (l.of no)
    rw [show Entry.flow ⟨j, ⟨.keygen ρ, past⟩, no, l.of no, told, out⟩ = _ from hk]
    refine ⟨nofun, nofun, fun f k' x => ?_⟩
    cases x
    exact ⟨⟨fun _ _ => .inl ⟨len, e ▸ O⟩, fun _ _ _ x => by cases e.symm.trans x⟩, fun x => absurd x (notMem_empty _)⟩
  · simp [Batch, e] at b
  · rw [show Entry.flow ⟨j, ⟨.reshare S key ρ, past⟩, no, l.of no, told, out⟩ = _ from resharing_form ..]
    refine ⟨nofun, nofun, fun f k' x => ?_⟩
    cases x
    refine ⟨⟨fun _ x => (by cases e.symm.trans x), fun _ _ _ x => .inl ⟨len.trans (three (by simp [e])), ?_⟩⟩, fun x => absurd x (notMem_empty _)⟩
    cases e.symm.trans x
    rw [e]; rfl

/-- The runs, tags and stored shares after the commit point are those that the ledger gives. -/
structure Book (g : Oracles) (l : Ledger G) (F : Finset (Party G)) (s : State G) : Prop where
  kept : Kept l F s
theorem Book.told (B : Book g l F s) : Told l F s := B.kept.told
theorem book_init : Book g (Ledger.init : Ledger G) ∅ (Stand.init : Stand G).s := ⟨⟨List.nodup_nil, nofun⟩, nofun, nofun, nofun, nofun⟩
theorem Book.turn (hG : G.Fit) (hF : G.Bears z.fallen) (B : Book g l z.fallen z.s) (h : Turn g z l z' l') : Book g l' z'.fallen z'.s := by
  cases h with
  | quiet _ e e' => rw [Stand.fallen, e, e']; exact B
  | fall j _ => exact ⟨B.kept.fall j⟩
  | next c r p => exact ⟨B.kept.next c r p⟩
  | sign c ts msg => exact ⟨B.kept.sign c ts msg⟩
  | enter _ _ e u h grown comes h' => rw [Stand.fallen, h, h']; exact ⟨(B.kept.grown hG hF grown).enter comes u⟩
end MoulinMajority.Adaptive.Apart
