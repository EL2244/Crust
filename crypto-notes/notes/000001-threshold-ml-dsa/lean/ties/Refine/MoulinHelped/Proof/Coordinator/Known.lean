import Refine.MoulinHelped.Proof.Coordinator.Chron
import Refine.MoulinHelped.Proof.Coordinator.Images
open Common MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # The parts of the responses that the coordinator knows -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {i : Party G} {parts : List Bytes}
  {s : Preparer}
  {h : ByteBlame.RoundLog G} {l : Link G} {r : Broadcast G}

/-- Each end of the steps meets P. -/
def Ends' {β : Type} (P : β → Prop) : PreCommit G β → Prop
  | .done b => P b | .send _ k => ∀ c x, Ends' P (k c x) | _ => True
theorem ends_bind {α β : Type} {P : β → Prop} {f : α → PreCommit G β} (u : ∀ a, Ends' P (f a)) : ∀ p : PreCommit G α, Ends' P (p >>= f)
  | .done a => u a
  | .fail => trivial
  | .send _ k => fun c x => ends_bind u (k c x)
  | .ask q _ => q.elim
theorem Ends'.after {β : Type} {P : β → Prop} : ∀ {γ : List (MoulinHelped.Got G)} {p : PreCommit G β}, Ends' P p → Ends' P (p.after γ)
  | [], p, u => (after_nil p).symm ▸ u
  | g :: γ, .send _ k, u => Ends'.after (γ := γ) (u g.1 g.2)
  | _ :: _, .done _, u => u
  | _ :: _, .fail, u => u
  | _ :: _, .ask q _, _ => q.elim
/-- A packed batch tells no part of a nonce. -/
theorem packed_told (hk : t.slots ≠ 0) {k} (c : Chain X key z t i parts h k l r) {κ} (e : ∀ c x, k c x = .done κ) : Untold t κ := by
  have all : Ends' (fun κ : PrepResult G => ∀ τ x, κ.revealed τ = some x → x = 0) (t.plan.party t i) := by
    unfold Plan.party
    refine ends_bind (fun _ => ?_) _
    rw [if_pos hk]
    unfold engine
    repeat refine ends_bind (fun _ => ?_) _
    intro τ x e
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    exact e.symm
  obtain ⟨sm, u⟩ := c.ends.flies
  have := all.after (γ := heardOf (h.map (·.2.2.2)))
  rw [show (t.plan.party t i).after _ = _ from u] at this
  have := this {} 0
  rw [e] at this
  exact fun _ => this
theorem rounded_none (t : MoulinHelped.Task G) : rounded t 0 0 = 0 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [rounded, residue, both]
theorem known_eq {κ : PrepResult G} (u : Untold t κ) {τ x} (e : κ.revealed τ = some x) (k : ℕ) (hk : k < 1280) : nth (known t h κ τ) k =
    nth (fun k => ((rounded t x 0).1 k : Fq)) k + (ofQ (after (2816 * candidateOf t (h[2]?.elim {} (·.2.2.2)) τ) ((typed t h).roundingSum t)) k + extraOf t h τ k).2 := by
  have two : (typed t h).rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast) = h[2]?.elim ({} : Broadcast G) (·.2.2.2) := by
    simp only [typed, List.getElem?_map]; cases h[2]? <;> rfl
  unfold known extraOf
  simp only [e, Option.elim, nth, dif_pos (show k < 256 * 5 from hk), Prod.snd_add, ofQ, after]
  by_cases k0 : t.slots = 0
  · simp only [k0, if_true, Pi.zero_apply, Prod.snd_zero, add_zero]
    rw [add_comm]; congr 3; exact congrArg (2816 * candidateOf t · τ) two
  · obtain rfl := u k0 τ x e
    simp only [k0, if_false, rounded_none, Prod.fst_zero, Pi.zero_apply, Int.cast_zero, zero_add]
    congr 1
    · congr 2; exact congrArg (2816 * candidateOf t · τ) two
    · show _ = ((flat (rounded t (Packed.openedNonce t (typed t h) τ) 0) k : ℤ) : Fq)
      rw [flat, if_pos hk, nth, dif_pos (show k < 5 * 256 from hk)]; rfl
/-- The loop that adds the known part to one attempt. -/
theorem add_known {a : sign.Attempt} {kn : alloc.vec.Vec U32} {u v : ℕ → Fq} (ha : Sign.Tab a.public.val 1280 u) (hk : Sign.Tab kn.val 2816 v)
    {n : Usize} (en : n.val = 1280) : coordinator.Preparing.turn_loop1_loop0 ⟨0#usize, n⟩ a kn ⦃ a' =>
      a' = { a with «public» := a'.public } ∧ Sign.Tab a'.public.val 1280 fun k => u k + v k ⦄ := by
  unfold coordinator.Preparing.turn_loop1_loop0
  refine index_loop _ (fun j (a' : sign.Attempt) => a' = { a with «public» := a'.public } ∧
    Sign.Tab a'.public.val 1280 fun k => u k + if k < j then v k else 0) _ 0#usize n _ (by simp) ⟨rfl, by simpa using ha⟩ ?_ ?_
  · intro j it it' a' hj ej ⟨e, g⟩
    have l1 := g.1; have l2 := hk.1
    simp only [coordinator.Preparing.turn_loop1_loop0.body, ej, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨f1, ef1⟩
    have b1 : f.val = (u j.val).val := by rw [ef, g.2]; simp
    have b2 : f1.val = (v j.val).val := by rw [ef1, hk.2]
    refine spec_bind (fqLaws.add f f1 (show f.val < q from b1 ▸ ZMod.val_lt _) (show f1.val < q from b2 ▸ ZMod.val_lt _)) fun f2 ⟨g2, e2⟩ => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by rw [e], by simp [eb, l1], fun k hk' => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · subst k
      rw [if_pos (by omega), ← ZMod.val_natCast_of_lt (show f2.val < q from g2)]
      exact congrArg ZMod.val (e2.trans (by show ((f.val : ℕ) : Fq) + (f1.val : ℕ) = _; rw [b1, b2]; simp))
    · rename_i ne
      rw [g.2]; simp only [show k < j.val + 1 ↔ k < j.val by omega]
  · intro it it' a' ej ⟨e, g⟩
    simp only [coordinator.Preparing.turn_loop1_loop0.body, ej, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e, g.1, fun k hk' => by rw [g.2]; simp only [if_pos (show k < n.val by have := g.1; omega)]⟩
/-- The loop that adds the known parts to the attempts of the batch. -/
theorem known_spec (so : Sound t) (hp : Past17 X key t parts s h) {κ : PrepResult G} (u : Untold t κ) {keep : OutputShares} {img : ℕ → Option (Vec 6 Fq)}
    (hi : ∀ τ y, img τ = some y → (κ.revealed τ).isSome) (attempts : alloc.vec.Vec (Option sign.Attempt)) (hn : attempts.val.length = t.attempts)
    (ha : ∀ τ (h : τ < attempts.val.length), Option.Rel (fun a y => Sign.AttemptIs .follower keep
      ((κ.revealed τ).elim 0 fun x => nth fun k => ((rounded t x 0).1 k : Fq)) τ y a) attempts.val[τ] (img τ)) :
    coordinator.Preparing.turn_loop1 (either X) ⟨0#usize, attempts.len⟩ s.task.group.kind
      s.task.group.old s.task.group.new s.task.group.f s.task.group.new_f s.task.group.k s.task.group.holders s.task.group.joining
      s.task.attempts s.task.extra s.task.audits s.task.params s.task.sealed s.task.parts s.on s.follower s.strings
      s.nonces s.seeds s.commitments s.digests s.replies s.rounded s.desk s.due s.ended attempts ⦃ v => v.val.length = t.attempts ∧
      ∀ τ (g : τ < v.val.length), Option.Rel (fun a y => Sign.AttemptIs .follower keep (nth (known t h κ τ)) τ y a) v.val[τ] (img τ) ⦄ := by
  have rs := hp.rounds
  unfold coordinator.Preparing.turn_loop1
  refine index_loop _ (fun j (v : alloc.vec.Vec (Option sign.Attempt)) => v.val.length = t.attempts ∧ ∀ τ (g : τ < v.val.length), Option.Rel (fun a y =>
    Sign.AttemptIs .follower keep (if τ < j then nth (known t h κ τ) else (κ.revealed τ).elim 0 fun x => nth fun k => ((rounded t x 0).1 k : Fq)) τ y a)
      v.val[τ] (img τ)) _ 0#usize attempts.len _ (by simp) ⟨hn, by simpa using ha⟩ ?_ ?_
  · intro j it it' v hj ej ⟨l1, g⟩
    have hj' : j.val < t.attempts := by simpa [hn] using hj
    have gj := g j.val (by omega)
    rw [if_neg (lt_irrefl _)] at gj
    have fin (o : Option sign.Attempt) (e : Option.Rel (fun a y => Sign.AttemptIs .follower keep (nth (known t h κ j.val)) j.val y a) o (img j.val)) :
        (v.set j o).val.length = t.attempts ∧ ∀ τ (g : τ < (v.set j o).val.length), Option.Rel (fun a y => Sign.AttemptIs .follower keep
          (if τ < j.val + 1 then nth (known t h κ τ) else (κ.revealed τ).elim 0 fun x => nth fun k => ((rounded t x 0).1 k : Fq)) τ y a)
          (v.set j o).val[τ] (img τ) := by
      refine ⟨by simp [l1], fun τ hτ => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
      by_cases c : j.val = τ
      · subst c; rwa [if_pos rfl, if_pos (by omega)]
      · simp only [if_neg c, show τ < j.val + 1 ↔ τ < j.val by omega]
        exact g τ (by simpa using hτ)
    simp only [coordinator.Preparing.turn_loop1.body, ej, bind_tc_ok]
    step as ⟨o, back, eo, eb⟩
    rw [← eo] at gj
    generalize ei : img j.val = y at gj fin
    cases gj with
    | none => exact (spec_ok _).2 ⟨_, rfl, eb ▸ fin none .none⟩
    | @some a y ga =>
      obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (hi _ _ ei)
      rw [ex] at ga
      refine spec_bind (live_spec (s := s) so hp.audit (hp.rounded (by omega)) hj') fun lv hl => ?_
      refine spec_bind (plus_spec hp.coordinator (fun _ => by omega) j hj' lv hl le_rfl) fun kn hk => ?_
      rw [Steer.LEN_L_eq, bind_tc_ok]
      refine spec_bind (add_known (Sign.holdsQ_tab.1 ga.shared) (Sign.holdsQ_tab.1 hk) rfl) fun a' ⟨e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, eb ▸ fin _ (.some ?_)⟩
      refine ⟨e1 ▸ ga.image, Sign.holdsQ_tab.2 ⟨e2.1, fun k hk' => ?_⟩, fun c => absurd rfl c, fun c => absurd rfl c, fun c => absurd rfl c⟩
      rw [e2.2]; exact congrArg ZMod.val (known_eq u ex k (e2.1 ▸ hk')).symm
  · intro it it' v ej ⟨l1, g⟩
    simp only [coordinator.Preparing.turn_loop1.body, ej, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l1, fun τ hτ => ?_⟩
    have := g τ hτ
    rwa [if_pos (by simp [hn]; omega)] at this
end Refine.Helped.Coordinator
