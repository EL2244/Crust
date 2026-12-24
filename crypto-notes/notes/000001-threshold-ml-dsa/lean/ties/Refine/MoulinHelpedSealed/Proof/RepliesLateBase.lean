import Refine.MoulinHelpedSealed.Proof.RepliesBase
import Refine.MoulinHelpedSealed.Proof.Deposit
/-! # The reply to the echo of the commit point, and the two replies of the load -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
variable {G : Setup} {V α : Type}
open Refine.Helped (Sound RoundOk Flies isTagged partyList)
open Refine.MoulinHelpedSealed.Ev (tookLate tookEarly sendP onEarly entered)
theorem map_send {α β : Type} {f : α → β} {p : PostCommit G α} {s k} (e : f <$> p = .send s k) : ∃ k', p = .send s k' ∧ ∀ r l, f <$> k' r l = k r l := by
  cases p with
  | send s' k' => cases e; exact ⟨k', rfl, fun _ _ => rfl⟩
  | _ => cases e
theorem load_shapes {S : Finset (Party G)} {key K T i} (hi : i ∈ S) : let t : MoulinHelped.Task G := .batch S key ⟨K, 0, 0, T⟩
    (Linking.Shaped t i (fun _ => True) (t.rounds.getD 17 []) (loadSent t) ∧ Lists t i (t.rounds.getD 17 []) (loadSent t)) ∧
    ∀ l c, fit G.point t.parties t.f l = some c →
      Linking.Shaped t i (fun _ => True) (t.rounds.getD 18 []) (listedSent t i c) ∧ Lists t i (t.rounds.getD 18 []) (listedSent t i c) := by
  intro t
  obtain ⟨k, e, u⟩ := map_send (Refine.Helped.Prep.loading_eq t i key 0 0 fun _ => none)
  obtain ⟨a, b⟩ := late_fits hi e
  refine ⟨⟨a.1, a.2.1⟩, fun l c h => ?_⟩
  obtain ⟨k', e', -⟩ := map_send ((u {} l).trans (by rw [afterLoad, h]; rfl))
  exact ⟨(b _ _ _ _ e').1, (b _ _ _ _ e').2.1⟩
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {H : Here G} {key : KeyInfo} {v : Vals} {pl : Place G} {y inner : Bytes} {row : List Dig} {s}
theorem ends_map (keep : OutputShares) (p : PostCommit G ReadyBatch) : ends ((keep, ·) <$> p) = some <$> p := by
  induction p with
  | done => rfl
  | fail => rfl
  | send s k ih => exact congrArg (PartySteps.send s) (funext₂ ih)
  | ask x k ih => exact congrArg (PartySteps.ask x) (funext ih)
theorem load_start (t : MoulinHelped.Task G) (i key keep word told) :
    some <$> openMaskedKey t i key word told = .send (loadSent t) fun r l => ends (afterLoad t i key keep word told r l) := by
  rw [← ends_map keep, Refine.Helped.Prep.loading_eq]; rfl
theorem stepped_late {b c} (hb : a.memory.batch = some b) (hc : a.memory.phases 0 = some c) {r : Broadcast G} (hr : r.request.1 = []) (u tags) :
    F.stepped a r u tags = match Sessions.took c r u fun j e => F.tests a.th (faceOf a.memory 0) j e (tags j) with
    | none => ((.quiet, 0), a.memory)
    | some (.inl y) => ((y, 0), { a.memory with phases := update a.memory.phases 0 (some (tookLate c r)) })
    | some (.inr p) => let z := sendP (fun _ _ => 0) (tookLate c r) (Hop.eval F.X.ora (Sessions.asked p))
      (z.1, { a.memory with phases := update a.memory.phases 0 (some z.2) }) := by
  unfold stepped
  rw [Ev.eval_reply, hb]; dsimp only
  rw [if_neg (not_not.2 hr), hc]; dsimp only
  rw [Ev.eval_after]
  generalize Sessions.took c r u _ = o
  rcases o with _ | _ | _ <;> rfl
theorem stepped_locked {b} (hb : a.memory.batch = some b) (hc : a.memory.phases 0 = none) {r : Broadcast G} (hr : r.request.1 = []) (u tags) :
    F.stepped a r u tags = match Sessions.took b r u fun j e => F.tests a.th (faceOf a.memory 0) j e (tags j) with
    | none => ((.quiet, 0), a.memory)
    | some (.inl y) => ((y, 0), { a.memory with batch := some { b with wait := none } })
    | some (.inr p) => onEarly F.X.ora (fun _ _ => 0) F.i F.store.1 a.memory (tookEarly F.i (F.runs (a.coins F.i r.sid)) b r u) p := by
  unfold stepped
  rw [Ev.eval_reply, hb]; dsimp only
  rw [if_neg (not_not.2 hr), hc]; dsimp only
  rw [if_pos rfl, Ev.eval_before]
  generalize Sessions.took b r u _ = o
  rcases o with _ | _ | _ <;> rfl
section
variable {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k lock} {x : Cut G}
/-- An inner step that says nothing or complains ends the batch. -/
theorem Waiting.ends_with (w : F.Waiting a H c k lock) (h : F.Passes a y inner row) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed)
    {u : Response G} {m : Memory G} (e : F.stepped a (F.heardAt a H x (unframe inner).1) ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x) = ((u, 0), m))
    (hm : m.batch.isSome) (hr : ready m = false) : (u = .quiet → Drops a .nothing (F.takes armed a (.reply y))) ∧
      ∀ j, u = .complaint j → Drops a (.complaint j) (F.takes armed a (.reply y)) := by
  have := w.reply_eq h hx armed
  dsimp only at this
  rw [this, e]
  refine ⟨fun u => ?_, fun j u => ?_⟩ <;> subst u <;> dsimp only
  · rw [deposit_unready hr]; exact drops_moved w.d0 _ hm _
  · exact drops_moved w.d0 _ hm _
/-- A message of the load leaves sealed. -/
theorem Waiting.load_sends (w : F.Waiting a H c k lock) (h : F.Passes a y inner row) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed)
    {m : Memory G} {H₂ : Here G} {c₂ keep n k₂ pl₂ τ} (hn : n = 17 ∨ n = 18)
    (e : F.stepped a (F.heardAt a H x (unframe inner).1) ((H.linkAt F.X x (unframe inner).1).received x) (tagIn x) = ((.sent H₂.l.last, τ), m))
    (L : F.Loading (F.moved a inner row (F.heardAt a H x (unframe inner).1) m) H₂ c₂ keep n)
    (B : F.Beside key v (F.moved a inner row (F.heardAt a H x (unframe inner).1) m) H₂ pl₂)
    (g : F.Ground (F.moved a inner row (F.heardAt a H x (unframe inner).1) m) H₂) (wt : c₂.wait = some k₂) (cn : Canon H₂.l H₂.l.last) :
    F.Sends a (F.moved a inner row (F.heardAt a H x (unframe inner).1) m) false (H₂.messageAt F.X H₂.l.last) (F.takes armed a (.reply y)) := by
  have := w.reply_eq h hx armed
  dsimp only at this
  rw [this, e]
  clear this e
  generalize F.heardAt a H x (unframe inner).1 = r at L B g ⊢
  have w₂ := L.waiting B g wt (by omega)
  have bs : m.batch.isSome := by obtain ⟨b, hb, -⟩ := L.batch; exact Option.isSome_iff_exists.2 ⟨b, hb⟩
  have nc : commits m = false := by have : m.phases 0 = some c₂ := L.load; simp [commits, this]
  have dp : (F.moved a inner row r m).depth = (F.moved a inner row r m).past.length + 1 := if_pos bs
  obtain ⟨S, K, T₀, et⟩ := Refine.Helped.Prep.IsBatch.after (key := key) B.task g.whole
  have no : ∀ T, .octets T ∉ H₂.l.fields := fun T u => by
    rw [show H₂.l.fields = _ from if_pos g.zero, L.count.1, L.task.1, et] at u
    rcases hn with rfl | rfl
    · rw [Refine.Helped.Prep.late_rounds.1] at u; simp at u
    · rw [Refine.Helped.Prep.late_rounds.2] at u; simp at u
  obtain ⟨e₁, e₂⟩ := bytes_eq g w₂.last w₂.task w₂.count w₂.quiet (dp ▸ w₂.round) w₂.n0 (List.cons_ne_nil _ _) w₂.begun.th cn
    (F.asks (.seeds a.source a.first)) fun T u => absurd u (no T)
  have fc : faceOf m 0 = faceAt c₂ := w₂.face
  have d₁ : decide (F.i ∉ a.t.holders ∧ commits m = true) = false := decide_eq_false (by simp [nc])
  have d₂ : decide (¬ (F.i ∉ a.t.holders ∧ commits m = true)) = !false := decide_eq_true (by simp [nc])
  dsimp only
  rw [d₁, d₂]
  refine ⟨rfl, moved_depth w.d0 r bs, fun _ => rfl, fun _ => e₁ ▸ e₂, _, rfl, ?_⟩
  rw [if_neg w.d0, ← e₁, fc]; rfl
end
theorem Beside.moved (h : F.Beside key v a H pl) {H₂ : Here G} {pl₂ r m} (hr : r.request.1 = []) (pa : H₂.l.party = F.i) (ks : H₂.keys = H.keys)
    (p : F.Placed key (F.moved a inner row r m) H₂ pl₂) : F.Beside key v (F.moved a inner row r m) H₂ pl₂ :=
  ⟨h.task, h.ok, h.home, h.share, h.live, pa, ks ▸ h.keys, ks ▸ h.mine, fun q u => by rcases List.mem_cons.1 u with rfl | u; exacts [hr, h.requests q u], h.quick, p⟩
theorem Ground.later' (g : F.Ground a H) (hb : Refine.Helped.Prep.IsBatch a.t key) (hi : F.i ∈ a.t.holders) {H₂ : Here G} {r m} (t : H₂.l.task = a.t.afterCommit)
    (pa : H₂.l.party = F.i) (ks : H₂.keys = H.keys) (z : H₂.l.attempts = 0) : F.Ground (F.moved a inner row r m) H₂ := by
  obtain ⟨S, K, T, et⟩ := hb.after g.whole
  obtain ⟨-, a₁, a₂, -⟩ := Refine.Helped.Prep.after_facts hb
  have := hb.attempts g.whole
  exact ⟨t ▸ g.whole.after, g.whole, ⟨S, key, _, t.trans et⟩, g.batch', by rw [t, et]; rfl, pa, by rw [t, a₂]; exact hi, by rw [t, a₂]; exact holders_sub,
    g.home, ks ▸ g.keys, z, by rw [t, a₁]; omega⟩
end Fixed
end Refine.MoulinHelpedSealed
