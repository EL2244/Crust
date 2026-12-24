import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeDesk
import Refine.SeedEngineFirm.Proof.Honest.Pair.Steps
/-! # The desk and the party hold the same digests and replies -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys}
open Honest (Beside)
open Honest.Pair (seen Posted entered entered_eq stepOf step_ok answer_cases)
variable {D D' : Desk} {m replies : List Bytes} {out : Bytes}

/-- The digests and the vectors that replies give are the same on both sides. -/
def Agree (x : Member) (D : Desk) : Prop := seen D = x.views ∧ ∀ u, ¬ (shown x.plan u).given → x.mem.publics u = D.publics u
theorem seen_entered (D : Desk) : seen D ≠ [] := by unfold seen; split <;> simp [*]
theorem seen_of {l : List Bytes} (h : D.views = l) (ne : l ≠ []) : seen D = l := by rw [seen, h, if_neg ne]
/-- Join and the lock change no digest and no public vector at the desk. -/
theorem quiet {r} (E : ∀ n ∈ D.next, n = r) (hr : r = 0 ∨ rounds P < r) (e : coordinateFirm P D m = (.ok replies, D')) :
    seen D' = seen D ∧ D'.publics = D.publics := by
  obtain ⟨-, D0, n, s, rfl, -⟩ := step_ok E e
  obtain ⟨l, el⟩ := entered_eq D
  suffices D0.views = seen D ∧ D0.publics = D.publics from ⟨seen_of this.1 (seen_entered D), this.2⟩
  unfold stepOf at s
  split at s
  · replace s := naming_ok' s
    split at s
    · cases s; rw [el]; exact ⟨rfl, rfl⟩
    · cases naming_ok' s; rw [el]; exact ⟨rfl, rfl⟩
  · rw [if_neg (by omega)] at s
    cases naming_ok' (naming_ok' s); rw [el]; exact ⟨rfl, rfl⟩
theorem step_views (e : coordinateFirm P D m = (.ok replies, D')) : D'.views ≠ [] := by
  cases q : D.next with
  | none => simp [coordinateFirm, q] at e
  | some r =>
    obtain ⟨-, D0, n, s, rfl, -⟩ := step_ok (r := r) (fun n hn => Option.some.inj (hn.symm.trans q)) e
    by_cases c : r = 0 ∨ rounds P < r
    · have := (quiet (r := r) (fun n hn => Option.some.inj (hn.symm.trans q)) c e).1
      intro z
      obtain ⟨l, el⟩ := entered_eq D
      unfold stepOf at s
      split at s
      · replace s := naming_ok' s
        split at s
        · cases s; rw [el] at z; exact seen_entered D z
        · cases naming_ok' s; rw [el] at z; exact seen_entered D z
      · rw [if_neg (by omega)] at s
        cases naming_ok' (naming_ok' s); rw [el] at z; exact seen_entered D z
    rw [stepOf, if_neg (by omega), if_pos (by omega)] at s
    obtain ⟨_, c⟩ | ⟨-, -, c⟩ := Desk.round_cases (P := P) (x := entered D) (m := m) (r := r) <;> rw [c] at s
    · cases s
    obtain ⟨_, c⟩ | ⟨o, b, c, -⟩ := Desk.ending_cases (P := P) (x := entered D) (m := m) (r := r) <;> rw [c] at s <;> cases s
    simp [Desk.after]
theorem ends_keeps {α : Type} (a : Member.Move α) : (Member.ends a).2.views = a.2.views ∧ (Member.ends a).2.mem.publics = a.2.mem.publics := by
  obtain ⟨_ | _, _⟩ := a <;> exact ⟨rfl, rfl⟩
theorem send_keeps (G : Safe.Good x) {y} (e : x.send aes k = .ok (.ok out, y)) (b : x.plan.run = false) (T : x.now = .Working → AllTyped x.plan x.works) :
    y.views = x.views ∧ y.mem.publics = x.mem.publics := by
  unfold Member.send at e
  iterate 2
    split at e
    · cases halts_pure.1 e <;> exact ⟨rfl, rfl⟩
  split at e
  · obtain ⟨t, q⟩ := Safe.reveal_keeps x
    generalize x.reveal = r at q e
    obtain ⟨_ | o, z⟩ := r <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
    exact ⟨rfl, rfl⟩
  split at e
  · rename_i n
    cases q : x.round aes k <;> rw [q] at e
    · cases e
    rename_i z
    obtain ⟨_ | o, z⟩ := z <;> cases e
    obtain ⟨-, -, -, m, w, o, l, ls, t, rfl, g, -⟩ := round_ok G n b (T n) q
    exact ⟨rfl, g.2⟩
  · cases halts_pure.1 e
theorem joining_keeps {reply a} (n : x.now = .Joining) (e : x.take aes k reply = .ok a) : a.2.views = x.views ∧ a.2.mem.publics = x.mem.publics := by
  rw [Member.take, if_pos n] at e
  split at e
  swap
  · cases halts_pure.1 e; exact ⟨rfl, rfl⟩
  obtain ⟨z, q, rfl⟩ := halts_map.1 e
  suffices z.2.views = x.views ∧ z.2.mem.publics = x.mem.publics by
    split
    exacts [⟨(ends_keeps _).1.trans this.1, (ends_keeps _).2.trans this.2⟩, this]
  unfold Member.joining at q
  split at q
  · obtain ⟨t, e'⟩ := takeRoot_keeps x reply
    cases halts_pure.1 q; rw [e']; exact ⟨rfl, rfl⟩
  split at q
  · cases halts_pure.1 (need_bind.1 q).2
    refine ⟨rfl, ?_⟩
    dsimp only
    split
    · exact Honest.Pair.start_publics ..
    · rfl
  · cases halts_pure.1 q; exact ⟨rfl, rfl⟩
theorem gift_keeps (h : FirmOk x.plan) {y} (g : Gift x.toParty y) : (x.on y).views = x.views ∧ (x.on y).plan = x.plan ∧
    ∀ u, ¬ (shown x.plan u).given → (x.on y).mem.publics u = x.mem.publics u := by
  cases g with
  | «show» p c d v h i t => exact ⟨rfl, rfl, fun u n => update_of_ne (fun e : u = p => n (e ▸ h.2.1)) ..⟩
  | picks p l h => exact ⟨rfl, rfl, fun u n => update_of_ne (fun e : u = p => n (e ▸ h.2.1.1)) ..⟩
  | factors i l m => exact (no_factors h m).elim
  | _ => exact ⟨rfl, rfl, fun _ _ => rfl⟩
theorem beside_agree (W : Words64) (B : Below) (S : SafeFirm) {X : Ext} (A : Aes X aes) (L : Aligns X) (K : Either k) {o}
    (h : Beside aes k x D o) (b : x.plan.run = false) : Agree x D := by
  induction h with
  | start c s q held P coins x out h _ _ e =>
    unfold Member.start at e
    split at e <;> cases e
    exact ⟨rfl, fun _ _ => rfl⟩
  | «open» id coins names P x h e => exact nomatch (open_run e).symm.trans b
  | send x D out y r e ih =>
    have p := send_plan (beside_good r) e
    dsimp only at p
    rw [p] at b
    obtain ⟨v, u⟩ := send_keeps (beside_good r) e b fun n => let ⟨ns, ph⟩ := now_eq n nofun; (((reached_held (Honest.Pair.beside_inv W B S A L K r).1).2 ns b).2.1 ph).2.1
    exact ⟨v ▸ (ih b).1, fun w n => u ▸ (ih b).2 w (p ▸ n)⟩
  | reply x D out m c replies D' a r em e t ih =>
    have p := take_plan t
    rw [p] at b
    obtain ⟨v, u⟩ := ih b
    obtain ⟨R, nt, fit, po⟩ := Honest.Pair.beside_inv W B S A L K r
    have lg := (S W X aes A L x R).2.1.elim fun _ => Honest.Pair.logs_of
    obtain ⟨more, q⟩ := (answer_cases (P := x.plan) (D := D) (m := m) c).resolve_left (by rw [e]; nofun)
    rw [q] at e
    have still {y : Member} {n} (E : ∀ i ∈ D.next, i = n) (hn : n = 0 ∨ rounds x.plan < n) (y1 : y.views = x.views) (y2 : y.mem.publics = x.mem.publics)
        (y3 : y.plan = x.plan) : Agree y D' :=
      let s := quiet (D := { D with more := more }) E hn e; ⟨s.1.trans (v.trans y1.symm), fun w n => y2 ▸ s.2 ▸ u w (y3 ▸ n)⟩
    cases po with
    | commit _ n _ E => exact still E.1 (.inl rfl) (joining_keeps n t).1 (joining_keeps n t).2 p
    | reveal n _ E => exact still E.1 (.inl rfl) (joining_keeps n t).1 (joining_keeps n t).2 p
    | lock n _ E _ d =>
      rw [Member.take, if_neg (by simp [n])] at t
      cases halts_pure.1 t
      exact still E.1 (.inr (by omega)) rfl rfl rfl
    | round h =>
      have ph := h.phase.2
      rw [if_neg fun c => (batch_of (beside_good r).1.1 b).alone.1 c.2] at ph
      have h' : Honest.Pair.InRound x { D with more := more } out := ⟨h.round, h.even, h.notes, h.phase, h.length, h.reads, h.lists, h.lock, h.commit, h.reveal⟩
      obtain ⟨-, ⟨a1, -, a2⟩, -⟩ := (h'.reply (beside_good r).1 lg nt em e).2 fit (by simp [Member.now, h.phase.1, ph]) a t
      exact ⟨seen_of a1.symm (a1 ▸ step_views e), fun w n => a2 w (u w (p ▸ n))⟩
  | grow x D P y _ h e ih => exact nomatch (grow_run e).symm.trans b
  | settle x D _ ih =>
    unfold Member.settle at b ⊢
    rw [ends_plan] at b
    have k := ends_keeps (if x.stage = .Ready then (.ok (), { x with toParty := x.form }) else (.error .Order, x) : Member.Move Unit)
    unfold Agree
    rw [k.1, k.2, ends_plan]
    split at b <;> rename_i c
    · rw [if_pos c]; exact ⟨(ih b).1, fun w n => form_publics x.toParty ▸ (ih b).2 w n⟩
    · rw [if_neg c]; exact ih b
  | gift x D y r g _ ih =>
    obtain ⟨v, p, u⟩ := gift_keeps (beside_good r).1.1 g
    rw [p] at b
    exact ⟨v ▸ (ih b).1, fun w n => (u w (p ▸ n)).trans ((ih b).2 w (p ▸ n))⟩
  | pour x D t Q s u y r S A e ih => exact absurd (pour_audit e).1 (batch_of (beside_good r).1.1 ((pour_audit e).2 ▸ b)).alone.1
  | given x D o i v _ g ih => exact ⟨(ih b).1, fun w n => ((ih b).2 w n).trans (update_of_ne (fun e : w = i => n (e ▸ g)) ..).symm⟩
theorem logs_of (B : Below) (S : SafeFirm) : Dispute.Logs := by
  rintro W X aes A L d D E ⟨y, r, b, -, full, e, -⟩
  have ey : d.x.plan = y.plan ∧ d.x.views = y.views ∧ d.x.mem.publics = y.mem.publics := by
    rw [e]; unfold Member.openBatch; split <;> exact ⟨rfl, rfl, rfl⟩
  have F := beside_filed r b
  have h := (beside_good r).1.1
  obtain ⟨v, u⟩ := beside_agree W B S A L E r b
  rw [seen_of rfl (List.ne_nil_of_length_pos (by omega))] at v
  dsimp only
  rw [ey.1, ey.2.1, ey.2.2, v]
  exact ⟨F.length.1.trans (v ▸ full), (F.logged h b full).1, (F.logged h b full).2, fun _ _ => rfl, fun w _ n => (u w n).symm⟩

end Refine.SeedEngineFirm.Proof.Bridge
