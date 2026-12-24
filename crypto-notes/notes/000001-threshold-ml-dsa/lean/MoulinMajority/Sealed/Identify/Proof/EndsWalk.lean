import MoulinMajority.Sealed.Identify.Proof.EndsSame
import MoulinMajority.Sealed.Identify.Proof.EndsLeads
import MoulinMajority.Sealed.Identify.Proof.EndsOwn
import MoulinMajority.Sealed.Identify.Proof.EndsWord
import MoulinMajority.Sealed.Identify.Proof.OpensCross
import MoulinMajority.Sealed.Identify.Proof.Clash
/-! # Each entry of the log holds true values -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open MoulinMajority.Packed
variable {o : Party G → OutputShares} {rid : Dig} {pool : ReadyBatch} {phase : Option ℕ}
theorem late_true {S key K} (ht : t = .batch S key K) (ok : t.Ok) {i} (φ : β → Option ReadyBatch) 
    (p : PostCommit G β) : ∀ {E : Option β → List Vals → Prop} {h v x opens due q m} {z : St D}, Base w z → Door w t o rid c phase opens h v pool q x m z →
    (phase = none → v = h.th ∧ h.log.rounds ≠ [] ∧ ∀ j ∈ t.signers \ G.corrupt, Legible D dec t j (fun _ _ => True) (q j) h.past) →
    Akin (ora w) t.afterCommit i o (Lined t.afterCommit o) φ p q due → Leads (ora w) t.afterCommit i o E p q → (Owns t c o z ∨ ∃ s k, p.run (ora w) = .send s k) →
    Gives w.o (lateKept (D := D) dec t i c phase p h x opens due) m z fun y m' z' => Clashed w m' ∨ ∀ b h', y.1 = .inr (b, h') → E b y.2 ∧ Owns t c o z' := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have last {E : Option β → List Vals → Prop} {b h x m} {z : St D} (u : E b []) (own : Owns t c o z) : Gives w.o ((·, []) <$> lastReply (D := D) t c b h x) m z
      fun y m' z' => Clashed w m' ∨ ∀ b h', y.1 = .inr (b, h') → E b y.2 ∧ Owns t c o z' :=
    Gives.map (Gives.bind ((show Gives w.o _ m z fun _ _ _ => True from Wp.trivial).both owns_steady own fun _ _ _ own' _ =>
      Gives.pure (.inr fun _ _ e => by split_ifs at e; cases e; exact ⟨u, own'⟩)))
  induction p with
  | done b =>
    rintro E h v x opens due q m z - - - - leads (own | ⟨s, k, e⟩)
    exacts [last (b := some b) leads own, nomatch e]
  | fail =>
    rintro E h v x opens due q m z - - - - leads (own | ⟨s, k, e⟩)
    exacts [last (b := none) leads own, nomatch e]
  | ask y k ih =>
    intro E h v x opens due q m z bz door load akin leads first
    rw [lateKept]
    refine Gives.bind (Gives.oracles (eval_answered (ora w) y).1 ?_)
    rw [(eval_answered (ora w) y).2]
    exact ih _ bz door load akin leads first
  | send s k ih =>
    intro E h v x opens due q m z bz door load akin leads _
    obtain ⟨echo, sl, s', k', shape, rest⟩ := akin
    obtain ⟨s₂, k₂, runs, ends⟩ := leads
    simp only [Task.after_old] at echo shape rest runs ends
    have alike (j) (hj : j ∈ t.signers \ G.corrupt) : s' j = s₂ j ∧ k' j = k₂ j := PartySteps.send.inj ((shape j hj).1.symm.trans (runs j hj))
    rw [kept_send]
    refine Gives.bind ((door_give bz door).mono fun y m₁ z₁ ⟨b₁, _, u⟩ => Gives.bind ?_)
    have hear := hearing_rule (dec := dec) (y := y) hb b₁ (fun j hj => (shape j hj).1) (fun e => ⟨(load e).1, (load e).2.2⟩) fun j hj => by
      obtain ⟨held, a, ha, u⟩ := u j hj
      exact ⟨held, a, ha, u.imp (fun u => ⟨u.1, u.2.1⟩) (Or.imp (·.1) fun u => (shape j hj).1 ▸ u)⟩
    refine (hear.both base_steady b₁ fun r m₂ z₂ b₂ out => ?_)
    rcases r with f | f
    · exact Gives.pure (.inr nofun)
    dsimp only [Sum.elim]
    split
    · exact Gives.pure (.inr nofun)
    rcases e : tested t.afterCommit s (fun j => (f j).1.1) with _ | g
    · exact Gives.pure (.inr nofun)
    dsimp only [Option.elim]
    rcases out with cl | ⟨rfl, same, sent, sums, at'⟩
    · split
      · exact Gives.pure (.inl cl)
      refine Gives.bind ?_
      cases phase
      · exact ((keeps_wrap (w := w) (s := ∅) (c := c) (q := true) (q' := true)).spares m₂ z₂ b₂).mono fun y m₃ z₃ a => Gives.bind
          ((clashed_kept (Q := fun _ _ _ => False) (late_eq _ _ _ _ _) spares_late a.1 (cl.mono a.2.1)).mono fun _ _ _ a => Gives.pure (.inl (a.resolve_right id)))
      · exact Gives.pure (Gives.bind ((clashed_kept (Q := fun _ _ _ => False) (late_eq _ _ _ _ _) spares_late b₂ cl).mono fun _ _ _ a => Gives.pure (.inl (a.resolve_right id))))
    have held (j) (hj : j ∈ t.signers \ G.corrupt) : (j, c j) ∈ m₂.procs := same ▸ (u j hj).1
    obtain ⟨-, -, next⟩ := rest (fun j => (f j).1.1) fun j hj => ⟨(sent j hj).1, (sent j hj).2.1⟩
    obtain ⟨fin, more⟩ := ends (fun j => (f j).1.1) (fun j hj => (alike j hj).1 ▸ ⟨(sent j hj).1, (sent j hj).2.1⟩) g e
    have own : Owns t c o z₂ := fun j hj => by
      obtain ⟨a, _, ha, u⟩ := at' j hj
      cases phase
      · obtain ⟨b, -, u, -⟩ := u; exact ⟨a, ha, b, u.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.2.1⟩
      · obtain ⟨⟨b, u, -⟩, -⟩ := u; exact ⟨a, ha, b, u.2.2.2.2.2.2.1, u.2.2.2.2.2.2.2.2.1⟩
    by_cases h2 : s.echo = ∅
    · rw [if_pos h2]
      exact Gives.pure (.inr fun _ _ e => by cases e; exact ⟨fin h2, own⟩)
    rw [if_neg h2]
    have like : Like t o s s' := ⟨echo.resolve_left h2, sl, fun j hj => (shape j hj).2⟩
    have lists (j) : s.lists → ∀ e ∈ t.signers, (if s.spread then ((replyTo t.afterCommit s.spread (fun j => (f j).1.1) {}).priv j).received false
        else (replyTo t.afterCommit s.spread (fun j => (f j).1.1) {}).broadcast.list) e = hub t.afterCommit s (fun j => (f j).1.1) j e := fun _ e he => by
      unfold hub replyTo
      by_cases sp : s.spread <;> simp [sp, he]
    have swap {r l} {r' : Party G → Broadcast G} {l' : Party G → Party G → Vals} {E'} (u : Leads (ora w) t.afterCommit i o E' (k r l) fun j => k₂ j (r' j) (l' j)) :
        Leads (ora w) t.afterCommit i o E' (k r l) fun j => k' j (r' j) (l' j) :=
      u.congr fun j hj => by rw [(alike j (by rwa [Task.after_old] at hj)).2]
    refine Gives.bind ?_
    rcases phase with _ | n
    · obtain ⟨rfl, two, leg⟩ := load rfl
      obtain ⟨h', x', rd, two', past, door'⟩ := door_load (k' := k') hb two like sent (sums rfl) fun j hj => ⟨held j hj, at' j hj⟩
      refine rd _ _ _ (Gives.bind ((ih _ _ b₂ door' (fun _ => ⟨rfl, two', fun j hj => ?_⟩) (next g e h2 _ _ (fun _ => _) _ fun l => ⟨lists i l, fun j _ => lists j l⟩)
        (swap (more h2 _ _ (fun _ => _) _ fun l => ⟨lists i l, fun j _ => lists j l⟩)) (.inl own)).mono fun _ _ _ a => Gives.pure a))
      rw [past]
      exact ((shape j hj).1 ▸ legible_run (ora w) (leg j hj) : Legible D dec t j _ (.send (s' j) (k' j)) h.past).2 _ _
    · obtain ⟨v', r', l', agree, door'⟩ := door_online (k' := k') hb like sent fun j hj => ⟨held j hj, at' j hj⟩
      exact Gives.pure (Gives.bind ((ih _ _ b₂ door' nofun (next g e h2 _ _ r' l' fun l => ⟨lists i l, agree l⟩)
        (swap (more h2 _ _ r' l' fun l => ⟨lists i l, agree l⟩)) (.inl own)).mono fun _ _ _ a => Gives.pure a))
/-- The entry holds true values for points that the processes hold. -/
def Right (w : World D) (z : St D) : Outcome G → Prop
  | .load t c key got => ∃ o, Owns t c o z ∧ ∃ p ∈ got, p.key = key ∧ p.A = ora w (.a key.rho) ∧ p.maskedKey = masked (secretOf t.afterCommit.parties t.afterCommit.f o)
  | .phase t c p part ts m got => ∃ o, Owns t c o z ∧ (got = eval (ora w) (trueLists t.afterCommit p ts m (secretOf t.afterCommit.parties t.afterCommit.f o)) ∧
      ∃ S K, t = .batch S p.key K) ∧ t.Ok ∧ p.key ∈ w.pub.1 ∧ (∀ j ∈ t.signers \ G.corrupt, (j, p.key, o j .key) ∈ (w.st j).1) ∧
      ∀ τ ∈ ts, p.image τ = some ((ora w (.a p.key.rho)).app (part τ).1 + (part τ).2)
theorem right_steady (l : List (Outcome G)) : Steady w.o fun z : St D => ∀ e ∈ l, Right w z e := by
  refine ⟨fun x z b e he => ?_, fun _ _ b e he => by have := b e he; cases e <;> exact this⟩
  have := b e he
  cases e <;> exact this.imp fun _ u => ⟨owns_steady.1 x z u.1, u.2⟩
theorem phases_true (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) {i} (hi : i ∈ t.signers) {pub part}
    (keyed : ∀ j ∈ t.signers \ G.corrupt, (j, key, o j .key) ∈ (w.st j).1) (n : ℕ) : ∀ {p signed m} {z : St D}, Base w z → Rests t o rid c h.th p m z →
      (p.key = key ∧ p.A = ora w (.a key.rho) ∧ p.maskedKey = masked (secretOf t.afterCommit.parties t.afterCommit.f o)) →
      (∀ τ, ∀ y ∈ p.image τ, y = (ora w (.a key.rho)).app (part τ).1 + (part τ).2) → Gives w.o (phasesKept (D := D) dec t pub i c h part n p signed) m z fun y m' z' => Clashed w m' ∨ ∀ e ∈ y.2, Right w z' e := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure (.inr nofun)
  | succ n ih =>
    intro p signed m z bz rests pk im
    rw [phasesKept]
    refine Gives.bind (Gives.hear fun a z₁ f => ?_)
    have b₁ := base_steady.2 (m, {}) _ (base_steady.free f bz)
    split
    swap
    · exact Gives.pure (.inr nofun)
    rename_i ts msg req
    have test : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none := of_decide_eq_true (Option.filter_eq_some_iff.1 req).2
    have hi' : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
    obtain ⟨v', door⟩ := door_sign (w := w) ⟨ok, S, key, K, ht⟩ (rests.free bz f (m, {})) n ts msg (holding G V D.level pub p.key)
    have akin := akin_sign (g := ora w) (o := o) hG (ok.after hG) hi' p ts msg
    refine Gives.bind (((Gives.unmap (late_eq _ _ _ _ _) (late_rule hG ht ok kept hi _ _ b₁ door nofun akin (.inr ⟨_, _, rfl⟩))).and
      (late_true ht ok _ _ b₁ door nofun akin (leads_sign hG (ok.after hG) hi' p ts msg (pk.1 ▸ pk.2.1) pk.2.2) (.inr ⟨_, _, rfl⟩))).both
      base_steady b₁ fun ⟨y, got⟩ m₂ z₂ b₂ ⟨out, tru⟩ => ?_)
    rcases y with y | y
    · exact Gives.pure (.inr nofun)
    refine Gives.bind (Gives.hear fun a z₃ f' => Gives.bind ?_)
    have b₃ := base_steady.2 (m₂, {}) _ (base_steady.free f' b₂)
    have clash (cl : Clashed w m₂) {n p s} : Gives w.o (phasesKept (D := D) dec t pub i c h part n p s) m₂ (noted (m₂, {}) z₃) fun _ m' _ => Clashed w m' :=
      (clashed_kept (Q := fun _ _ _ => False) (phases_eq _ _ _) spares_phases b₃ cl).mono fun _ _ _ a => a.resolve_right id
    rcases out with cl | out
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    rcases tru with cl | tru
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    obtain ⟨e, own⟩ := tru y.1 y.2 rfl
    have now : ∀ e ∈ [Outcome.phase t c p part ts msg got], Right w z₂ e := fun _ u => by
      cases List.mem_singleton.1 u
      refine ⟨o, own, ⟨e, S, K, pk.1 ▸ ht⟩, ok, pk.1 ▸ kept, pk.1 ▸ keyed, fun τ mem => ?_⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (test.2.2 τ mem)
      rw [hy, im τ y hy, pk.1]
    exact (ih b₃ (out.2.free b₂ f' _) pk fun τ y hy => im τ y (by dsimp only at hy; split_ifs at hy; exacts [(nomatch hy), hy])).both (right_steady _) ((right_steady _).2 _ _ ((right_steady _).free f' now)) fun _ _ _ r u =>
      Gives.pure (u.imp_right fun u e he => (List.mem_cons.1 he).elim (fun c => r e (List.mem_singleton.2 c)) (u e))
theorem rest_true (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (kept : key ∈ w.pub.1) (reads : Reads D dec) {i} (hi : i ∈ t.signers) {n κ x e}
    (b : Base w z) (tied : Tied w t h e c m z) (valid : ∀ j ∈ t.signers \ G.corrupt, Valid w t h e j (x j))
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) (word : WordOk t (ora w (.a key.rho)) h.log) :
    Gives w.o (restKept (D := D) t h dec w.pub.1 i key c n κ x) m z fun y m' z' => Clashed w m' ∨ ∀ e ∈ y.2, Right w z' e := by
  obtain ⟨o, share, door⟩ := door_keyed (w := w) hG ht ok hi ⟨key, 0, 0, fun _ => none⟩ tied valid done len
  have keyed (j) (hj : j ∈ t.signers \ G.corrupt) : (j, key, o j .key) ∈ (w.st j).1 := by
    obtain ⟨-, a, -, wa⟩ := tied.procs j (by rw [len, taggers_late le_rfl]; exact hj)
    obtain ⟨K', hk, -⟩ := Task.after_batch ht
    rw [share]
    exact List.mem_map.2 ⟨_, Core.share_stored wa.admits hk (mem_sdiff.1 hj).1, if_pos rfl⟩
  have hi' : i ∈ t.afterCommit.parties := by rwa [Task.after_old]
  have load := fun (_ : (none : Option ℕ) = none) => (⟨rfl, fun e => by simp [e] at len, fun j hj => legible_load hG ht ok reads hi tied done len
    (h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) j (mem_sdiff.1 hj).1⟩ : h.th = h.th ∧ h.log.rounds ≠ [] ∧ ∀ j ∈ t.signers \ G.corrupt, _)
  have akin := akin_load (g := ora w) (o := o) hG (ok.after hG) hi' key (h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed
  refine Gives.bind (((late_rule hG ht ok kept hi some _ b door load akin (.inl rfl)).and (late_eq (D := D) _ _ _ _ _ ▸ Gives.map (f := Prod.fst)
    (Q := fun (y : Finding G ⊕ Option ReadyBatch × Record G) m' z' => Clashed w m' ∨ ∀ (b : Option ReadyBatch) h', y = Sum.inr (b, h') → b = some (⟨key, ora w (.a key.rho), masked (secretOf t.afterCommit.parties t.afterCommit.f o),
      fun τ => (κ.revealed τ).map fun x => fun k => ((h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) : Vals) (1536 * τ + k)).2 +
        Common.image (ora w (.a key.rho)) (rounded t.afterCommit x 0) k⟩ : ReadyBatch) ∧ Owns t c o z')
    (late_true ht ok some _ b door load akin (leads_load hG (ok.after hG) hi' key _ _) (.inr ⟨_, _, rfl⟩)))).both base_steady b fun y m₁ z₁ b₁ ⟨out, tru⟩ => ?_)
  rcases y with y | ⟨_ | p, h'⟩
  · exact Gives.pure (.inr nofun)
  · exact Gives.pure (tru.imp_right fun u => nomatch (u _ _ rfl).1)
  refine Gives.bind ?_
  have clash (cl : Clashed w m₁) : Gives w.o (phasesKept (D := D) dec t w.pub.1 i c h' (publicNonce t h.log κ.revealed) n p false) m₁ z₁ fun _ m' _ => Clashed w m' :=
    (clashed_kept (Q := fun _ _ _ => False) (phases_eq _ _ _) spares_phases b₁ cl).mono fun _ _ _ a => a.resolve_right id
  rcases out with cl | out
  · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
  rcases tru with cl | tru
  · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
  obtain ⟨e, own⟩ := tru _ _ rfl
  have e := Option.some.inj e
  have pk : p.key = key ∧ p.A = ora w (.a key.rho) ∧ p.maskedKey = masked (secretOf t.afterCommit.parties t.afterCommit.f o) := by rw [e]; exact ⟨rfl, rfl, rfl⟩
  have im (τ) : ∀ y ∈ p.image τ, y = (ora w (.a key.rho)).app (publicNonce t h.log κ.revealed τ).1 + (publicNonce t h.log κ.revealed τ).2 := fun y hy => by
    rw [e] at hy
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact image_part word (by have := lock_le t; split_ifs <;> omega) hx
  have now : ∀ e ∈ [Outcome.load t c key (some p)], Right w z₁ e := fun _ u => by cases List.mem_singleton.1 u; exact ⟨o, own, p, rfl, pk⟩
  exact (phases_true hG ht ok kept hi keyed n b₁ (out p rfl p rfl) pk im).both (right_steady _) now fun _ _ _ r u =>
    Gives.pure (u.imp_right fun u e he => (List.mem_cons.1 he).elim (fun c => r e (List.mem_singleton.2 c)) (u e))
theorem batch_true (hG : G.Ok) (reads : Reads D dec) {S : List (Party G)} {key K i n} (ok : (Task.batch S.toFinset key K).Ok)
    (hi : i ∈ (Task.batch S.toFinset key K).signers) (b : Base w z) :
    Gives w.o (batchKept (D := D) dec w.pub.1 S i key K n) m z fun y m' z' => Clashed w m' ∨ ∀ e ∈ y.2, Right w z' e := by
  rw [batchKept]
  refine Gives.bind (Gives.hear fun a z₁ fr => Gives.bind (Gives.modify ?_))
  have b₁ : Base w z₁ := base_steady.free fr b
  refine Gives.bind ((start_rule (t := .batch S.toFinset key K) (c := a.proc) (z := z₁) rfl b₁ fun j hj =>
    List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩)).mono fun x m₂ z₂ ⟨b₂, le, eqm, tr, _, said⟩ => ?_)
  dsimp only
  split
  · exact Gives.pure (.inr nofun)
  rename_i none
  have kept : key ∈ w.pub.1 := by
    obtain ⟨j, hj, hc⟩ := some_honest hG ok
    rcases said j (mem_sdiff.2 ⟨hj, hc⟩) with ⟨e, -⟩ | ⟨u, -, -, adm, -⟩
    exacts [absurd e (sorted_none none hj).1, kept_of_admits b adm]
  refine Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind ?_))))))
  refine (((early_rule hG ⟨ok, _, _, _, rfl⟩ reads key hi _ _ ⟨a.source, _, 0⟩ _ m₂ z₂ b₂ (by generalize Plan.party _ _ _ = p; cases p <;> first | rfl | exact (PartySteps.after_nil _).symm)
    (.inl ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩)).and
    (early_word _ _ _ m₂ z₂ fun y hy => by split_ifs at hy <;> cases hy)).both base_steady b₂ fun y m₃ z₃ b₃ ⟨u, word⟩ => ?_)
  · exact funext fun j => by simp only [only]; split_ifs <;> rfl
  · rcases said j hj with ⟨e, -⟩ | ⟨u, e, -, adm, p⟩
    · exact absurd e (sorted_none none (mem_sdiff.1 hj).1).1
    · refine ⟨by rw [eqm]; exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 (mem_sdiff.1 hj).1, rfl⟩), adm, p.trans ?_⟩
      simp only [only, if_pos (mem_sdiff.1 hj).1, e]
  rcases y with f | ⟨κ, h', x'⟩
  · exact Gives.pure (.inr nofun)
  rcases u with u | ⟨-, e', tied, valid, done, len⟩
  · exact clashed_kept (rest_eq (t := .batch S.toFinset key K) (h := h') (dec := dec) (c := a.proc) (pub := w.pub.1) (i := i) (key := key) (n := n) (κ := κ) (x := x'))
      spares_rest b₃ u
  · exact rest_true hG rfl ok kept reads hi b₃ tied valid done len (word _ _ _ rfl)
theorem life_true (hG : G.Ok) (reads : Reads D dec) {key : KeyInfo} {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (n : ℕ) {p : Selector G} (hz : Base w z) (hp : Two p) :
    Gives w.o (lifetimeKept (D := D) dec w.pub.1 key k n p) m z fun y m' z' => Clashed w m' ∨ ∀ e ∈ y.2, Right w z' e := by
  induction n generalizing p z m with
  | zero => exact Gives.pure (.inr nofun)
  | succ n ih =>
    rw [lifetimeKept]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ : Base w z₁ := base_steady.free hf hz
    change Gives w.o _ m z₁ _
    split
    swap
    · exact Gives.pure (.inr nofun)
    rename_i p₁ i W e
    have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -, -, hon⟩ := Bound.pick_prefix e2
    have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else k : ℕ) : Size)).Ok :=
      ⟨fun j hj => hon j (hA.subset (List.mem_toFinset.1 hj)), ⟨i, by simp [Task.parties]⟩, pick_size' hp e2, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Bound.widen_task e2 ok
    generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep ⊢
    have hi : i ∈ (Task.batch S.toFinset key ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w'⟩).signers := by
      rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
    refine Gives.bind (((batch_true hG reads okw hi h₁).and (Gives.unmap batch_eq (batch_rule hG reads okw hi h₁))).both base_steady h₁
      fun ⟨⟨y, b⟩, l⟩ m₂ z₂ h₂ ⟨u, h⟩ => Gives.bind ?_)
    have clash (cl : Clashed w m₂) {q} : Gives w.o (lifetimeKept (D := D) dec w.pub.1 key k n q) m₂ z₂ fun _ m' _ => Clashed w m' :=
      (clashed_kept (Q := fun _ _ _ => False) (lifetime_eq _ _) spares_lifetime h₂ cl).mono fun _ _ _ a => a.resolve_right id
    rcases u with cl | u
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    rcases h with cl | ⟨-, h⟩
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    have two : Two (p.after key.committee a.search b) := by cases b <;> exact fun e he => hp e (pick_disputes _ p a.search ▸ he)
    have go {q} (two : Two q) : Gives w.o (lifetimeKept (D := D) dec w.pub.1 key k n q) m₂ z₂ fun y m' z' => Clashed w m' ∨ ∀ e ∈ l ++ y.2, Right w z' e :=
      (ih h₂ two).both (right_steady _) u fun _ _ _ r v => v.imp_right fun v e he => (List.mem_append.1 he).elim (r e) (v e)
    rcases y with _ | y
    · exact (go (q := p.after key.committee a.search b) two).mono fun _ _ _ a => Gives.pure a
    refine (go (q := (p.after key.committee a.search b).note key.committee (i :: W) y) fun e he => ?_).mono fun _ _ _ a => Gives.pure a
    rw [(note_fields _ _ _ _).2.1] at he
    refine (((foldl_addNew _ _).2 e).1 he).elim (two e) fun u => ?_
    rcases h y rfl with h' | ⟨-, h'⟩
    · exact (h'.2.1 e u).1
    · rw [h'] at u; cases u
end MoulinMajority.Sealed.Identify.Sure
