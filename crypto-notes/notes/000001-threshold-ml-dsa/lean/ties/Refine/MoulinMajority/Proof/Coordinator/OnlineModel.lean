import Refine.MoulinMajority.Proof.Coordinator.Parts
import Refine.MoulinMajority.Proof.Coordinator.Pure
import Refine.MoulinMajority.Proof.Sign.Round2
import Refine.MoulinMajority.Proof.Sign.Signature
import Refine.MoulinMajority.Proof.Sign.Spend
open Common MoulinMajority MoulinMajority.ByteBlame
/-! # The online phase as the coordinator follows it -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Moulin.Sign
variable {G : Setup} (X : Tables) {l : Link G} {t : MoulinMajority.Task G} {m : Party G → ByteBlame.Parts G} {f : MoulinMajority.Field G} {F : Form}

/-- The steps p, which fail where they would end. -/
def failing (p : PostCommit G Bool) : PostCommit G Unit := p.bind fun _ => .fail
theorem signing_eq (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : signing t i p ts m =
    .ask (.spend p.key p.A m) fun mu => .send { echo := t.parties } fun r l => failing (after1 t i p ts mu r l) := by
  unfold signing
  show PartySteps.ask _ _ = _
  congr 1; funext mu
  show PartySteps.send _ _ = _
  congr 1; funext r l
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r l
  unfold after2
  show ((fitted t.parties t.f l >>= _) >>= _) = _
  simp only [fitted]
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some own =>
    show PartySteps.send _ _ = PartySteps.send _ _
    congr 1; funext r l
    unfold after3
    show (((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) = _
    simp only [fitted]
    cases fit G.point t.parties t.f l with
    | none => rfl
    | some a =>
      show PartySteps.ask _ _ = PartySteps.ask _ _
      congr 1; funext pick
      unfold fourth
      show (MoulinMajority.require (liveOf ts pick ≠ []) >>= _) = _
      unfold MoulinMajority.require
      by_cases c : liveOf ts pick = []
      · rw [if_neg (not_not.2 c), if_pos c]; rfl
      · rw [if_pos c, if_neg c]
        show PartySteps.send _ _ = PartySteps.send _ _
        congr 1; funext r l
        unfold after4
        show ((fitted t.parties t.f l >>= _) >>= _) = _
        simp only [fitted]
        cases fit G.point t.parties t.f l with
        | none => rfl
        | some v =>
          show PartySteps.send _ _ = PartySteps.send _ _
          congr 1; funext r l
          unfold after5
          show ((fitted t.parties t.f l >>= _) >>= _) = _
          simp only [fitted]
          cases fit G.point t.parties t.f l with
          | none => rfl
          | some a =>
            show (MoulinMajority.require (takenOf (liveOf ts pick) (a 0) ≠ []) >>= _) = PartySteps.bind (if _ then _ else _) _
            unfold MoulinMajority.require
            by_cases c : takenOf (liveOf ts pick) (a 0) = []
            · rw [if_neg (not_not.2 c), if_pos c]; rfl
            · rw [if_pos c, if_neg c]; rfl
theorem answer_spend (l : Link G) (p : ReadyBatch) (m : Bytes) : answer X l (.spend p.key p.A m) = muAt X p m := by
  rw [answer_eq, State.serve, map_eq_pure_bind, Fips.ev_bind, Fips.ev_digest]; rfl
theorem answer_picks (l : Link G) (r A mu wt) : answer X l (.offsets r A mu wt) = pickAt X r A mu wt := by
  rw [answer_eq, State.serve, map_eq_pure_bind, Fips.ev_bind, Fips.ev_each]
  funext τ
  show (if h : τ < 32 then _ else none) = if τ < 32 then _ else none
  split
  · dsimp only
    cases wt τ
    · rfl
    · exact Steer.ev_steer ..
  · rfl
theorem fit_same {s : Finset (Party G)} {d : ℕ} {u v : Party G → Vals} (h : ∀ j ∈ s, u j = v j) : fit G.point s d u = fit G.point s d v :=
  congrArg (fun P : (ℕ → Vals) → Prop => if e : ∃ c, P c then some e.choose else none)
    (funext fun c => propext (forall₂_congr fun j hj => by rw [h j hj]) :
      (fun c => ∀ j ∈ s, u j = curve d c (G.point j)) = fun c => ∀ j ∈ s, v j = curve d c (G.point j))
/-- The symbols of points that fit also fit. -/
theorem fit_symbols {s : Finset (Party G)} {d : ℕ} {u : Party G → Vals} {a} (h : fit G.point s d u = some a) (e : ℕ) :
    (fit G.point s d fun j => codeword d (u j) e).isSome := by
  refine fit_isSome.2 ⟨fun k => codeword d (a k) e, fun j hj => funext fun g => ?_⟩
  rw [fit_spec h j hj]
  simp only [codeword, curve_at, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem unpack_nil : ∀ F : Form, MoulinMajority.unpack F [] = 0
  | [] => rfl
  | x :: F => by rw [MoulinMajority.unpack, List.take_nil, List.drop_nil, unpack_nil F]; funext k; simp [cat, integer]
/-- A round of one field f, which all parties send with values of the form F, and the step c that sent it. -/
structure Single (l : Link G) (f : MoulinMajority.Field G) (F : Form) (c : Outgoing G OutputShares) : Prop where
  (fields : l.fields = [f]) (valued : isValued f) (senders : f.senders l.task = l.task.partyList) (form : ∀ j, valueForm l.task j f = F)
  (one : F.length ≤ 1) (small : ∀ x ∈ F, x.2 < 2 ^ 24) (tests : c.lists ∨ c.echo = ∅ ∨ F = [])
  (kind : if c.spread ∨ c.echo = ∅ then f matches .toCoordinator .. | .batched .. else f matches .echo ..)
theorem Single.caps {c} (h : Single l f F c) (s t) : Field.ciphertexts s t ∉ l.fields := by
  have := h.valued; rw [h.fields]; rintro (_ | ⟨_, ⟨⟩⟩); cases this
theorem Single.points {c} (h : Single l f F c) (w : Words G) (j : Party G) :
    (if c.spread ∨ c.echo = ∅ then (cutAll l w j).toCoordinator else (cutAll l w j).values fun f => some (f.entry l.task j)) =
      MoulinMajority.unpack F (entryOf (cutAll l w j) 0) := by
  have h0 : l.fields[0]? = some f := by rw [h.fields]; rfl
  unfold cutAll
  cases e : (w j).bind (ByteBlame.parts l j) with
  | none => simp [Parts.toCoordinator, Parts.values, entryOf, unpack_nil]
  | some p =>
    obtain ⟨d, -, e⟩ := Option.bind_eq_some_iff.1 e
    have hp := (partsK_iff.1 (partsK_eq h.caps ▸ e)).1
    obtain ⟨y, ey, -⟩ := hp.at h0
    have hd : y.headD [] = entryOf p 0 := by
      by_cases c : j ∈ f.senders l.task
      · simpa [ey] using (hp.entry_values h0 c h.valued).2
      · have := hp.entry_none h0 c
        rw [ey] at this; cases this; simp [entryOf, ey, entryPart]
    obtain rfl : p = [(f, y)] := by
      have := hp.length; rw [h.fields] at this
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 this; cases ey; rfl
    have k := h.kind
    rw [Option.getD_some, ← hd, ← h.form j]
    split_ifs at k ⊢ <;> cases f <;> first | rfl | cases k
/-- The model's round in the terms of the code's tests. -/
theorem Single.round {c} (h : Single l f F c) (due : Option Vals) (w : Words G) : lateRound X l c due (cutAll l w) =
    let points (j : Party G) := MoulinMajority.unpack F (entryOf (cutAll l w j) 0)
    let names := l.task.partyList.filter fun j => ∃ e ∈ due, points j ≠ codeword l.task.f e (G.point j)
    if names ≠ [] then .found { blamed := names } else match fit G.point l.task.parties l.task.f points with
    | none => .found { misfit := points }
    | some a => let z := if c.lists ∨ c.echo = ∅ then a 0 else 0
      if c.echo = ∅ then .opened z else
      let v := ByteBlame.formReply l (cutAll l w) []; let y := tookAt X l v
      .reply v { y.1 with taken := (List.range l.live).countP fun n => (z n).1 = 1 } y.2.1
        (if c.spread then fun j => codeword l.task.f (points j) (G.point l.party) else y.2.1.list) z (if c.spread then z else none) := by
  unfold lateRound
  simp only [h.points w, (gives_taking _ _).val]
  split
  · rfl
  by_cases e : c.lists ∨ c.echo = ∅
  · simp only [if_pos e]; cases fit G.point l.task.parties l.task.f fun j => MoulinMajority.unpack F (entryOf (cutAll l w j) 0) <;> rfl
  · obtain rfl : F = [] := (or_assoc.2 h.tests).resolve_left e
    obtain ⟨a, ea⟩ := fit_of_curve (x := G.point) (s := l.task.parties) (f := l.task.f) (l := fun j => MoulinMajority.unpack [] (entryOf (cutAll l w j) 0)) (c := 0)
      fun j _ => by simp [curve]; rfl
    simp only [if_neg e, ea]; rfl
theorem drawless_verify (pk : PK) (m : Bytes) (s : Sig) : Drawless (verify MoulinMajority.hash pk m s) :=
  Drawless.bind ((drawless_digest pk m).bind fun _ => (drawless_hash _).bind fun _ => .ret _) fun _ => (drawless_hash _).bind fun _ => .ret _
theorem scale_single (c : Fin 256 → ℤ) (b : Fin 5) (e : Fin (5 * 256)) (he : e = finProdFinEquiv (b, 0)) (p : Fin (5 * 256)) :
    scale c (Pi.single e (1 : Fq)) p = if p.divNat = b then (c p.modNat : Fq) else 0 := by
  subst he
  unfold scale ringMul
  rw [sum_eq_single 0 (fun x _ hx => by rw [Pi.single_eq_of_ne (by simp [hx]), mul_zero]) (by simp)]
  by_cases h : p.divNat = b
  · simp [h]
  · rw [Pi.single_eq_of_ne (by simp [h]), mul_zero, if_neg h]
theorem shift_eq (k : Fin 8192) : shift k = Chain.shiftOf k := funext fun p => by
  have a : ((k.val : ZMod 512)).val = k.val % 512 := ZMod.val_natCast ..
  have b : ((k.val / 512 : ℕ) : ZMod 512).val = k.val / 512 := ZMod.val_natCast_of_lt (by omega)
  simp only [shift, rot, Pi.add_apply, scale_single _ 0 0 (by decide), scale_single _ 1 256 (by decide), a, b, Chain.shiftOf]
  by_cases c : p.divNat = 0
  · simp only [c, if_true, zero_ne_one, if_false, add_zero]; split_ifs <;> simp
  · simp only [c, if_false, zero_add]; split_ifs <;> simp
theorem pickAt_ball {r A mu wt τ y} (e : pickAt X r A mu wt τ = some y) : y.c = sampleInBall (X.core.H y.ct) := by
  unfold pickAt at e
  split at e
  · cases ew : wt τ <;> rw [ew] at e
    · cases e
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 e; simp only [Steer.chalAt]
  · cases e
theorem signed (p : ReadyBatch) (m : Bytes) (σ : Sig) :
    (if #{i | σ.h i} ≤ 55 ∧ val (G := G) X (ByteBlame.oracles (verify MoulinMajority.hash (p.key.pk p.A) m σ)) false then some (sigEncode σ) else none) =
      if #{i | σ.h i} ≤ 55 ∧ Fips.Accepts X.core.H (p.key.pk p.A) (muAt X p m) σ then some (sigEncode σ) else none := by
  rw [(gives_oracles (drawless_verify _ _ _)).val, Fips.ev_verify]; rfl
/-- The signatures of the statement are those that the lemma on the code names. -/
theorem signatures_eq (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) (ts : List ℕ) (m : Bytes) {seen : Seen}
    (h : ∀ τ y, seen.picks τ = some y → y.c = sampleInBall (X.core.H y.ct)) (accept z : Vals) : signatures (G := G) X p pub ts m seen accept z =
      (takenOf (liveOf ts seen.picks) accept).zipIdx.filterMap fun (τ, i) => (seen.digits τ).bind fun P => (seen.picks τ).bind fun y =>
        Sign.sigOf X.core.H p (muAt X p m) P y fun k => (z (1280 * i + k)).2 + nth (pub τ) k := by
  have e : liveOf ts seen.picks = ts.filter (seen.picks · ≠ none) := List.filter_congr fun τ _ => by simp [chosen]
  rw [e]
  simp only [signatures, takenOf]
  refine congrArg (List.filterMap · _) (funext fun (τ, i) => ?_)
  dsimp only
  cases ey : seen.picks τ with
  | none => cases seen.digits τ <;> rfl
  | some y =>
    cases seen.digits τ with
    | none => rfl
    | some P =>
      have s : (fun k : Fin (5 * 256) => (z (1280 * i + k)).2 + pub τ k + shift y.k k) =
          fun k : Fin (5 * 256) => (z (1280 * i + k)).2 + nth (pub τ) k + Chain.shiftOf y.k k :=
        funext fun k => by simp only [nth, Fin.is_lt, dif_pos, shift_eq]
      rw [Option.bind_eq_bind, Option.bind_some, Option.bind_some, Option.bind_some, Option.bind_eq_bind, Option.bind_some, s, h τ y ey]
      unfold Sign.sigOf
      dsimp only
      refine Eq.trans ?_ (Eq.trans (signed (G := G) X p m (Fips.hintedSig X.core.H (p.key.pk p.A) y.ct
        (fun k => (z (1280 * i + k)).2 + nth (pub τ) k + Chain.shiftOf y.k k) (bucket (moved p.A P y.k)))) ?_)
      · unfold Fips.hintedSig Fips.nearOf
        rw [show (p.key.pk p.A).A = p.A from rfl]
      · first | with_reducible_and_instances rfl | (unfold KeyInfo.pk; with_reducible_and_instances rfl)
end Refine.Moulin.Coordinator
