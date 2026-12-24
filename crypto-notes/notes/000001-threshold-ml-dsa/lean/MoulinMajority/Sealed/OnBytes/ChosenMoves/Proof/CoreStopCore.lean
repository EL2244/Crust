import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreStopRun
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreGive
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (mem_honest lookup_mem lookup_new' lookup_old' places_round lockAt xor_disclosure length_disclosure under_shifted)
variable {w : Both W} {m : ℕ} {i : Party G}

theorem whole_up {b : Books W} {g K l v S x l' v' S'} (u : b.Whole l' v' S') : (marks b g K i l v S x).Whole l' v' S' := fun j mj =>
  let ⟨y, e, o⟩ := u j mj
  ⟨y, (marks_formed ((Classical.em _).symm.imp_right fun c => by rw [Books.Gave, ← c, e]; rfl)).trans e, marks_up o⟩
theorem whole_congr {b b' : Books W} {l v S} (e : ∀ j, b'.formed.lookup (l, v, j) = b.formed.lookup (l, v, j)) : b'.Whole l v S ↔ b.Whole l v S := by
  simp only [Books.Whole, Books.Out, Books.Met, e]
namespace Both
theorem Inv.sown_at (h : w.Inv m) {o} (k : w.Known o) (b : isBatch o.t) (r : o.x.i ∈ o.t.rounders) : w.u.sown.lookup o.x = some (seeds w.g o.x) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (k.2 b r)
  rw [e, show y = _ from (h.static.sown _ (lookup_mem e)).1]
theorem marks_shell {l v S x d L} : marks (shell w.B d L) w.g w.K i l v S x = shell (marks w.B w.g w.K i l v S x) d L := by
  by_cases c : w.B.Gave l v i
  · rw [show marks w.B w.g w.K i l v S x = w.B from if_pos c]; exact if_pos c
  · rw [show marks w.B w.g w.K i l v S x = _ from if_neg c]; exact if_neg c
/-- What is known of a process that may disclose. -/
structure Stops (w : Both W) (i : Party G) (a : Seat G) (o : Origin G) (v : Dig) (H : Path G) : Prop where
  (at' : w.At i o v H) (batch : isBatch o.t) (follows : Follows i o a) (known : w.Known o) (sent : w.Sent o H) (early : (w.A o H).2.phases 0 = none)
  (unlocked : ¬ commits (w.A o H).2) (aged : w.Aged i o.x.rid (H.length + 2))
  bound : w.Line i o.x.rid → ∀ v' o' H', w.B.Gave .view v' i → w.At i o' v' H' → o'.x.rid = o.x.rid → H'.length ≤ H.length
  good : ∃ g ∈ o.t.signers \ G.corrupt, w.Line g o.x.rid
/-- Each disclosure under rid in the books b comes from a party of the session. -/
def Fair (w : Both W) (b : Books W) (rid : Dig) : Prop :=
  ∀ j f, b.formed.lookup (.failed, rid, j) = some f → ∃ o v H, w.At j o v H ∧ o.x.rid = rid ∧ f.seat.ring = o.ring
variable {a : Seat G} {o : Origin G} {v : Dig} {H : Path G}
theorem Stops.task (A : w.s.seen.Apart) (s : w.Stops i a o v H) {j o' v' H'} (h : w.At j o' v' H') (e : o'.x.rid = o.x.rid) : o'.t = o.t := (h.rid A s.at' e).1
theorem Stops.mem (s : w.Stops i a o v H) : i ∈ o.t.parties := everyone_batch s.batch ▸ s.at'.2.2.2.1
theorem Inv.fair (h : w.Inv m) (rid) : w.Fair w.B rid := fun j f e =>
  let ⟨o, v, H, p₁, _, p₂, _, _, _, _, p₃, _⟩ := h.records.fail rid j f e; ⟨o, v, H, p₁, p₂, p₃.2.2⟩
theorem Stops.fair (h : w.Inv m) (s : w.Stops i a o v H) : w.Fair (marks w.B w.g w.K i .failed o.x.rid o.t.parties { seat := a }) o.x.rid := fun j f e => by
  by_cases c : (Label.failed, o.x.rid, j) ≠ (Label.failed, o.x.rid, i) ∨ w.B.Gave .failed o.x.rid i
  · exact h.fair _ j f (by rwa [marks_formed c] at e)
  · obtain ⟨n₁, n₂⟩ := not_or.1 c
    cases not_not.1 n₁
    cases (marks_new n₂).symm.trans e
    exact ⟨o, v, H, s.at', rfl, s.follows.2.2⟩
/-- In a batch the names of keys agree, so a key is out once all others have sent. -/
theorem Fair.out (h : w.Inv m) (A : w.s.seen.Apart) {b j S} (F : w.Fair b o.x.rid) (a : w.At j o v H) (bt : isBatch o.t) :
    b.Out .failed o.x.rid S j o.ring ↔ ∀ k ∈ S.erase j \ G.corrupt, b.Gave .failed o.x.rid k := by
  refine forall₂_congr fun k mk => ⟨fun ⟨f, e, _⟩ => by rw [Books.Gave, e]; rfl, fun u => ?_⟩
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨o', _, _, a', e', r⟩ := F k f e
  exact ⟨f, e, by rw [r]; exact (h.ring_batch A a a' e' bt (mem_erase.1 (mem_sdiff.1 mk).1).1.symm).symm⟩
theorem Stops.whole (h : w.Inv m) (A : w.s.seen.Apart) (s : w.Stops i a o v H) {b} (F : w.Fair b o.x.rid) :
    b.Whole .failed o.x.rid o.t.parties ↔ ∀ k ∈ o.t.parties \ G.corrupt, b.Gave .failed o.x.rid k := by
  refine ⟨fun u k mk => let ⟨f, e, _⟩ := u k mk; by rw [Books.Gave, e]; rfl, fun u j mj => ?_⟩
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (u j mj)
  obtain ⟨o', _, _, a', e', r⟩ := F j f e
  refine ⟨f, e, ?_⟩
  rw [r, ← e']
  exact (Fair.out h A (e' ▸ F) a' (s.task A a' e' ▸ s.batch)).2 fun k mk => e' ▸ u k (mem_sdiff.2 ⟨mem_of_mem_erase (mem_sdiff.1 mk).1, (mem_sdiff.1 mk).2⟩)
/-- The records of disclosures after the step. -/
theorem Stops.records (h : w.Inv m) (A : w.s.seen.Apart) (s : w.Stops i a o v H) {b : Books W} {E u}
    (e : b.formed = (marks w.B w.g w.K i .failed o.x.rid o.t.parties { seat := a }).formed) (more : ∀ c, (w.B.failed.lookup c).isSome → (b.failed.lookup c).isSome)
    (all : b.Whole .failed o.x.rid o.t.parties → ∀ k ∈ o.t.parties \ G.corrupt, (b.failed.lookup (o.x.rid, k)).isSome) :
    let s' := w.s.closed w.g true i o.ring .failed o.x.rid o.t.parties (disclosed w.g w.K o)
    w.Views s' b ∧ ∀ rid j f, b.formed.lookup (.failed, rid, j) = some f → (w.failing s' b E u).FailRec rid j f := by
  intro s'
  have V' : w.Views s' b := ⟨fun _ _ => closed_formed (.inl nofun), fun _ _ => closed_held (.inl nofun), fun _ _ => e ▸ marks_formed (.inl nofun)⟩
  refine ⟨V', fun rid j f c => ?_⟩
  by_cases n : (Label.failed, rid, j) ≠ (Label.failed, o.x.rid, i) ∨ w.B.Gave .failed o.x.rid i
  · have n' := n.imp_right (h.seals.gave ..).2
    obtain ⟨o', v, H, p₁, p₀, p₂, p₃, p₄, p₅, p₆, p₇, p₉, q₁, q₂, q₃⟩ := h.records.fail rid j f (by rwa [e, marks_formed n] at c)
    refine ⟨o', v, H, p₁, p₀, p₂, p₃, p₄, p₅, p₆, p₇, p₉, ⟨(closed_formed n').trans q₁.1, q₁.2.imp (fun u => (closed_held n').trans u)
      fun u => ⟨(closed_held n').trans u.1, closed_up u.2⟩⟩, fun l v' o'' H' g => q₂ l v' o'' H' (V'.gave.1 g), fun z k mk => ?_⟩
    by_cases r : rid = o.x.rid
    · subst r; rw [s.task A p₁ p₂] at z mk; exact all z k mk
    · exact more _ (q₃ ((whole_congr (b := w.B) (b' := b) fun k => e ▸ marks_formed (.inl fun u => r (by cases u; rfl))).1 z) k mk)
  · obtain ⟨n₁, n₂⟩ := not_or.1 n
    cases not_not.1 n₁
    cases (e ▸ marks_new n₂ : b.formed.lookup _ = some { seat := a }).symm.trans c
    obtain ⟨c₁, c₂⟩ := h.seals.new (κ := o.ring) (S := o.t.parties) (m := disclosed w.g w.K o) fun u => n₂ ((h.seals.gave ..).1 u)
    exact ⟨o, v, H, s.at', s.batch, rfl, s.known, s.sent, s.early, s.unlocked, s.follows, s.aged,
      ⟨c₁, c₂.imp (·.2) fun u => ⟨u.2, closed_up u.1⟩⟩, fun l v' o' H' g => s.bound l v' o' H' (V'.gave.1 g), all⟩
/-- No open hash of the session lies at the commit round or after it, once a good signer has sent its tags on failed. -/
theorem Stops.before (h : w.Inv m) (A : w.s.seen.Apart) (s : w.Stops i a o v H)
    (z : ∀ k ∈ o.t.parties \ G.corrupt, k = i ∨ w.B.Gave .failed o.x.rid k) {j o' v' H'} (at' : w.At j o' v' H') (e : o'.x.rid = o.x.rid) (op : w.Open j o' v' H') :
    H'.length + 1 < lockAt o'.t := by
  by_cases ne : H' = []
  · subst ne; unfold lockAt; split <;> simp
  have et := s.task A at' e
  obtain ⟨g, mg, ln⟩ := s.good
  rcases z g (mem_sdiff.2 ⟨signers_sub (mem_sdiff.1 mg).1, (mem_sdiff.1 mg).2⟩) with rfl | c
  · have gv := op.gave ne (g := g) (by
      rw [et, tagging_batch s.batch]; exact mem_sdiff.2 ⟨OnBytes.Core.Both.signers_taggers (mem_sdiff.1 mg).1, (mem_sdiff.1 mg).2⟩)
    obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A at' gv
    have le := s.bound ln v' o₁ H₁ gv a₁ (e₁.trans e)
    obtain ⟨s₁, s₂, -⟩ := Core.Sent.stage s.at'.2.2.1 s.at'.mem s.sent
    rw [lock, if_pos s.batch] at s₁ s₂
    have n₁ : ¬ lockAt o.t < H.length + 1 := fun c => by have := s₁.2 c; rw [s.early] at this; cases this
    have n₂ : H.length + 1 ≠ lockAt o.t := fun c => s.unlocked (s₂.2 c)
    rw [et]; omega
  · exact h.early A (et ▸ mg) (e ▸ ln) at' ne op (e ▸ c)
theorem shown_length {o o' : Origin G} {g K} (e : o'.x.i = o.x.i) (e' : o'.t = o.t) :
    (List.replicate 48 0 ++ disclosed g K o).length = (List.replicate 48 (0 : Fin 256) ++ disclosed g K o').length := by
  simp only [List.length_append, disclosed, length_disclosure, List.length_map, e, e']
theorem Stops.stopping (hG : G.Ok) (h : w.Inv m) (A : w.s.seen.Apart) (s : w.Stops i a o v H) (d L) :
    let y := disclosed w.g w.K o; let s' := w.s.closed w.g true i o.ring .failed o.x.rid o.t.parties y
    ∃ b E u, acts w.g (stopping i a) (shell w.B d L) w.σ =
      .pure ((.sealed (s'.sealedAt w.g true i o.ring .failed o.x.rid o.t.parties true y), shell (w.failing s' b E u).B d L), w.d, (E, w.z.2), (w.failing s' b E u).u, w.used) ∧
      (w.failing s' b E u).Inv m := by
  intro y s'
  have mi := s.mem; have bt := s.batch; have hi := s.at'.2.1; have ok := s.at'.2.2.1
  obtain ⟨ft, fx, fr⟩ := s.follows
  have frid : a.proc.rid = o.x.rid := congrArg (·.rid) fx
  have oi : o.x.i = i := s.at'.1
  have nw : a.ring.new = ∅ := fr ▸ s.at'.plain bt
  have ag : w.s.Agrees .failed o.x.rid o.t.parties i o.ring := (h.agrees hG A s.at').2 bt
  have shown := h.static.shown
  have F₁ := s.fair h
  obtain ⟨b₁, eb₁⟩ : ∃ b₁, b₁ = marks w.B w.g w.K i .failed o.x.rid o.t.parties { seat := a } := ⟨_, rfl⟩
  rw [← eb₁] at F₁
  have wh := s.whole h A F₁
  have outs {S j κ} : s'.Out .failed o.x.rid S j κ ↔ b₁.Out .failed o.x.rid S j κ := forall₂_congr fun k _ =>
    closed_met.trans ((or_congr (by rw [h.seals.gave, ← fr]) h.seals.met).trans (eb₁ ▸ marks_met.symm))
  have eta : b₁ = { w.B with formed := b₁.formed, fresh := b₁.fresh, left := b₁.left } := by rw [eb₁]; exact marks_eta
  have fl : b₁.failed = w.B.failed := by rw [eta]
  have pd : b₁.pads = w.B.pads := by rw [eta]
  have shown₁ : Shows b₁ w.K := by rw [eta]; exact shown
  have gv {j} : b₁.Gave .failed o.x.rid j ↔ j = i ∨ w.B.Gave .failed o.x.rid j := by rw [eb₁, marks_gave]; simp
  have old {b : Books W} (e : b.formed = b₁.formed) {rid j κ} (c : w.B.failed.lookup (rid, j) = some κ) : ∃ o', w.At j o' o'.x.th [] ∧ isBatch o'.t ∧
      o'.x.rid = rid ∧ κ = streams w.g w.K o' ∧ b.Whole .failed rid o'.t.parties :=
    let ⟨o', p₁, p₂, p₃, p₄, p₅⟩ := h.records.failed rid j κ c
    ⟨o', p₁, p₂, p₃, p₄, (whole_congr (b := b₁) fun _ => by rw [e]).2 (eb₁ ▸ whole_up p₅)⟩
  have mark' := (acts_marking (g := w.g) (K := w.K) (b := shell w.B d L) (i := i) (l := .failed) (v := o.x.rid) (S := o.t.parties) (x := { seat := a }) shown true w.σ)
  rw [marks_shell, ← eb₁] at mark'
  rw [sealed_eq (x := { seat := a }) h.seals fr, ← eb₁]
  have eu {u : Shelf G} (e : u.sown = w.u.sown) {b E} : (w.failing s' b E u).u = u := by cases u; cases e; rfl
  have seals {b : Books W} {E u} (e₁ : b.formed = b₁.formed) (e₂ : b.fresh = b₁.fresh) (e₃ : b.left = b₁.left) (pads) : (w.failing s' b E u).Seals :=
    h.seals.marked (x := { seat := a }) ag mi hi fr rfl rfl rfl rfl rfl (e₁.trans (by rw [eb₁])) (e₂.trans (by rw [eb₁])) (e₃.trans (by rw [eb₁])) pads
  have rec' {j} (g : w.B.Gave .failed o.x.rid j) : ∃ f o' v' H', w.B.formed.lookup (.failed, o.x.rid, j) = some f ∧ Follows j o' f.seat ∧ w.At j o' v' H' ∧
      o'.x.rid = o.x.rid ∧ o'.t = o.t ∧ w.Known o' ∧ w.Held .failed o.x.rid j o.t.parties o'.ring (disclosed w.g w.K o') ∧
      (w.B.Whole .failed o.x.rid o.t.parties → ∀ k ∈ o.t.parties \ G.corrupt, (w.B.failed.lookup (o.x.rid, k)).isSome) := by
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨o', v', H', p₁, -, p₂, p₃, -, -, -, p₇, -, q₁, -, q₃⟩ := h.records.fail _ _ f e
    have et := s.task A p₁ p₂
    exact ⟨f, o', v', H', e, p₇, p₁, p₂, et, p₃, et ▸ q₁, et ▸ q₃⟩
  have mine {o' v' H'} (p : w.At i o' v' H') (e : o'.x.rid = o.x.rid) : o'.ring = o.ring := (((p.rid A s.at' e).2 rfl).2.2.2 (s.task A p e ▸ bt)).1
  have kn₀ (r : i ∈ a.proc.t.rounders) : w.u.sown.lookup (a.proc.sown i) = some (seeds w.g (a.proc.sown i)) := by
    rw [fx]; exact h.sown_at s.known bt (by rw [oi, ← ft]; exact r)
  have ey : shownOf w.g w.K i a = y := shownOf_eq ⟨ft, fx, fr⟩
  have fresh' (z : ∀ k ∈ o.t.parties \ G.corrupt, b₁.Gave .failed o.x.rid k) {j o' v' H'} (p : w.At j o' v' H') (e : o'.x.rid = o.x.rid) :
      b₁.Out .failed o.x.rid o.t.parties j o'.ring := e ▸ (Fair.out h A (e ▸ F₁) p (s.task A p e ▸ bt)).2 fun k mk =>
    e ▸ z k (mem_sdiff.2 ⟨mem_of_mem_erase (mem_sdiff.1 mk).1, (mem_sdiff.1 mk).2⟩)
  unfold ChosenMoves.stopping
  simp only [ft, frid, fr]
  by_cases c : w.B.Gave .failed o.x.rid i ∨ ¬ b₁.Whole .failed o.x.rid o.t.parties
  · have all (z : b₁.Whole .failed o.x.rid o.t.parties) : ∀ k ∈ o.t.parties \ G.corrupt, (b₁.failed.lookup (o.x.rid, k)).isSome := by
      have g := c.resolve_right (not_not.2 z)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, q⟩ := rec' g
      rw [fl]; exact q ((s.whole h A (h.fair _)).2 fun k mk => (gv.1 (wh.1 z k mk)).elim (fun u => u ▸ g) id)
    have I (u : Shelf G) : (w.failing s' b₁ w.z.1 u).Inv m := by
      obtain ⟨V', fr'⟩ := s.records h A (b := b₁) (E := w.z.1) (u := u) (by rw [eb₁]) (fl ▸ fun _ => id) all
      refine Inv.failing V' h (seals rfl rfl rfl fun l y' v j P => ?_) fr'
        (fun rid j κ c => old rfl (fl ▸ c)) (fl ▸ fun _ => id) h.static.tidy rfl (fun _ => le_rfl) (List.Subset.refl _) rfl fun _ => .inl rfl
      refine (show b₁.pads.lookup (l, y', v, j) = some P ↔ _ by rw [pd]).trans (Iff.trans ⟨.inl, fun u => u.resolve_right ?_⟩ (pads_after (m := y) h.seals).symm)
      rintro ⟨-, n₁, n₂, x, u₁, -, -, u₂⟩
      have gj : w.B.Gave .failed o.x.rid j := (h.seals.gave ..).1 (by rw [Mid.Gave, u₁]; rfl)
      obtain ⟨f, o', _, _, -, -, p₁, p₂, p₃, -, q, -⟩ := rec' gj
      cases q.1.symm.trans u₁
      refine c.elim (fun g => n₁ ((h.seals.gave ..).2 g)) fun n => n (wh.2 fun k mk => ?_)
      by_cases e : k = j
      · exact e ▸ gv.2 (.inr gj)
      · exact p₂ ▸ (Fair.out h A (p₂ ▸ F₁) p₁ (p₃ ▸ bt)).1 (p₂ ▸ outs.1 u₂) k (mem_sdiff.2 ⟨mem_erase.2 ⟨e, (mem_sdiff.1 mk).1⟩, (mem_sdiff.1 mk).2⟩)
    have eb (u) : shell (w.failing s' b₁ w.z.1 u).B d L = shell b₁ d L := by rw [eta]; rfl
    by_cases z : b₁.Whole .failed o.x.rid o.t.parties
    · have g := c.resolve_right (not_not.2 z)
      have e₂ : s' = w.s := if_pos ((h.seals.gave ..).2 g)
      obtain ⟨u, e, r⟩ := acts_shownBy (g := w.g) (d := w.d) (z := w.z) (u := w.u) (used := w.used) (b := shell b₁ d L) (a := a) shown₁ hi nw
        (frid ▸ all z i (mem_sdiff.2 ⟨mi, hi⟩)) kn₀
      refine ⟨b₁, w.z.1, u, ?_, I u⟩
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ mark').trans ((acts_then _ (acts_get ..)).trans ?_))
      rw [if_pos (show (shell b₁ d L).Whole .failed o.x.rid o.t.parties from z), if_neg (not_not.2 (show (shell w.B d L).Gave .failed o.x.rid i from g))]
      refine (acts_then _ r).trans ((acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (rights_pad (b := shell b₁ d L) shown₁ ..))).trans
        ((acts_pure ..).trans ?_)))
      rw [eb, eu e, ey, fr]
      refine congrArg (fun P => PMF.pure ((Word.sealed (_, _, under P _), _), _)) ?_
      obtain ⟨f, o', _, _, -, -, p₁, p₂, -, -, ⟨q₁, q₂⟩, -⟩ := rec' g
      rw [mine p₁ p₂] at q₁ q₂
      show (b₁.pads.lookup _).getD _ = (s'.held.lookup _).elim _ _
      rw [pd, e₂]
      rcases q₂ with q | ⟨q, -⟩
      · rw [(h.seals.pads ..).2 ⟨_, q₁, q, e₂ ▸ outs.2 (fresh' (wh.1 z) s.at' rfl)⟩, q]; rfl
      · have : w.B.pads.lookup (.failed, sum w.g w.K i o.ring .failed o.x.rid o.t.parties, o.x.rid, i) = none :=
          Option.eq_none_iff_forall_ne_some.2 fun P v => by obtain ⟨_, -, v, -⟩ := (h.seals.pads ..).1 v; cases q.symm.trans v
        rw [q, this]; rfl
    · obtain ⟨f, o', e, ex, er, ei, et, eg, kn, hd⟩ : ∃ f o', b₁.formed.lookup (.failed, o.x.rid, i) = some f ∧ f.seat.proc.sown i = o'.x ∧ o'.x.rid = o.x.rid ∧
          o'.x.i = i ∧ o'.t = o.t ∧ o'.ring = o.ring ∧ w.Known o' ∧ s'.held.lookup (.failed, o.x.rid, i) = some (sum w.g w.K i o.ring .failed o.x.rid o.t.parties,
            shifted (cellAt w.g (.cover .failed o.x.rid i)) (List.replicate 48 0 ++ disclosed w.g w.K o')) := by
        have no (v : w.s.Out .failed o.x.rid o.t.parties i o.ring) : False := z (wh.2 fun k mk => gv.2 <| (Classical.em (k = i)).imp_right fun n =>
          (Fair.out h A (h.fair _) s.at' bt).1 (h.seals.out.1 v) k (mem_sdiff.2 ⟨mem_erase.2 ⟨n, (mem_sdiff.1 mk).1⟩, (mem_sdiff.1 mk).2⟩))
        by_cases g : w.B.Gave .failed o.x.rid i
        · obtain ⟨f, o', _, _, p₁, p₂, p₃, p₄, p₅, p₇, q, -⟩ := rec' g
          rw [mine p₃ p₄] at q
          exact ⟨f, o', by rw [eb₁, marks_formed (.inr g)]; exact p₁, p₂.2.1, p₄, p₃.1, p₅, mine p₃ p₄, p₇,
            (closed_held (.inr ((h.seals.gave ..).2 g))).trans (q.2.resolve_right fun v => no v.2)⟩
        · exact ⟨{ seat := a }, o, eb₁ ▸ marks_new g, fx, rfl, oi, rfl, rfl, s.known,
            ((h.seals.new fun v => g ((h.seals.gave ..).1 v)).2.resolve_right fun v => no v.1).2⟩
      refine ⟨b₁, w.z.1, w.u, ?_, I _⟩
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ mark').trans ((acts_then _ (acts_get ..)).trans ?_))
      rw [if_neg (show ¬ (shell b₁ d L).Whole .failed o.x.rid o.t.parties from z)]
      have ra := acts_mapM (g := w.g) (σ := w.σ) (v := fun c n => seeds w.g o.x c n ^^^ seeds w.g o'.x c n) (shell b₁ d L) (places o.t i) fun c mc =>
        stop_add (h.sown_at s.known bt (oi ▸ places_round mc)) (h.sown_at kn (et ▸ bt) (by rw [ei, et]; exact places_round mc)) (by rw [ei, er, oi]) c
      have ex' : ((((shell b₁ d L).formed.lookup (.failed, a.proc.rid, i)).map (·.seat)).getD a).proc.sown i = o'.x := by
        rw [frid, show (shell b₁ d L).formed.lookup _ = _ from e]; exact ex
      rw [fx, ex']
      refine (acts_then _ ra).trans ((acts_then _ (acts_lift _ (rights_cell ..))).trans ((acts_pure ..).trans ?_))
      rw [eb, fr, congrArg (fun r => (cellAt w.g (.cover .failed r i) : Stream)) frid]
      refine congrArg (fun P => PMF.pure ((Word.sealed (_, _, P), _), _)) ?_
      show _ = under ((s'.held.lookup _).elim _ _) _
      have le : (List.replicate 48 0 ++ disclosed w.g w.K o').length ≤ 2 ^ 25 :=
        OnBytes.Core.disclosed_le (g := narrow w.g) (K := keysOf w.g w.K o'.x.i o'.ring) (x := o'.x) hG (et ▸ ok)
      rw [hd, Option.elim_some, under_shifted _ _ _ (shown_length (ei.trans oi.symm) et) le]
      simp only [y, disclosed, ei, er, et, eg, oi]
      exact congrArg _ (xor_disclosure ..).symm
  obtain ⟨g, z⟩ := not_or.1 c
  replace z := not_not.1 z
  have z' := wh.1 z
  have g' : ¬ w.s.Gave .failed o.x.rid i := fun v => g ((h.seals.gave ..).1 v)
  have none' (j) : w.B.failed.lookup (o.x.rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun κ v => by
    obtain ⟨o', p₁, -, p₂, -, p₆⟩ := h.records.failed _ _ _ v
    rw [s.task A p₁ p₂] at p₆
    exact g ((s.whole h A (h.fair _)).1 p₆ i (mem_sdiff.2 ⟨mi, hi⟩))
  let f (j : Party G) : Seat G := ((b₁.formed.lookup (.failed, o.x.rid, j)).map (·.seat)).getD a
  have each' (j) (mj : j ∈ o.t.parties \ G.corrupt) : ∃ o' v' H', w.At j o' v' H' ∧ o'.x.rid = o.x.rid ∧ o'.t = o.t ∧ Follows j o' (f j) ∧ w.Known o' ∧
      (j ≠ i → w.Held .failed o.x.rid j o.t.parties o'.ring (disclosed w.g w.K o')) := by
    by_cases n : j = i
    · subst n
      have : f j = a := by simp only [f]; rw [eb₁, marks_new g]; rfl
      exact ⟨o, v, H, s.at', rfl, rfl, this ▸ s.follows, s.known, fun n => (n rfl).elim⟩
    · obtain ⟨f', o', v', H', p₁, p₂, p₃, p₄, p₅, p₆, q, -⟩ := rec' ((gv.1 (z' j mj)).resolve_left n)
      have : f j = f'.seat := by simp only [f]; rw [eb₁, marks_formed (.inl fun e => n (by cases e; rfl)), p₁]; rfl
      exact ⟨o', v', H', p₃, p₄, p₅, this ▸ p₂, p₆, fun _ => q⟩
  have based (j) (mj : j ∈ honest o.t.parties) : ∃ p, w.B.base.lookup (o.x.rid, j) = some p := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by
    obtain ⟨o', _, _, p₁, p₂, p₃, -, p₄, -⟩ := each' j (mem_sdiff.2 (mem_honest.1 mj))
    have := p₄.1 (by rw [p₁.1, p₃]; exact (mem_honest.1 mj).1)
    rwa [p₂, p₁.1] at this))
  let σ (j : Party G) : Streams G := OnBytes.Core.streams (narrow w.g) (keysOf w.g w.K j (f j).ring) j o.x.rid
  have eσ {j o' v' H'} (mj : j ∈ o.t.parties \ G.corrupt) (p : w.At j o' v' H') (e : o'.x.rid = o.x.rid) : σ j = streams w.g w.K o' := by
    obtain ⟨o₁, _, _, p₁, p₂, -, p₃, -⟩ := each' j mj
    have b' : isBatch o'.t := s.task A p e ▸ bt
    rw [streams_batch b', p.1, e, (((p.rid A p₁ (e.trans p₂.symm)).2 rfl).2.2.2 b').1, ← p₃.2.2]
  obtain ⟨p₀, e₀⟩ := based i (mem_honest.2 ⟨mi, hi⟩)
  obtain ⟨t₀, root, -, -, rt, -⟩ := h.runs.base _ _ _ e₀
  obtain ⟨E, r₁, q₁, q₂, q₃, q₄, q₅, q₆⟩ := acts_endings (g := w.g) (K := w.K) (d := w.d) (z := w.z) (u := w.u) (used := w.used) (b := shell b₁ d L)
    (rid := o.x.rid) (root := root) hG (honest o.t.parties) (sort_nodup ..) (fun j => (root j).getLeft?.getD 0) (fun j mj k mk e => by
      obtain ⟨p, e₁⟩ := based j mj; obtain ⟨p', e₂⟩ := based k mk
      obtain ⟨_, _, -, -, r₁, n₁, -⟩ := h.runs.base _ _ _ e₁; obtain ⟨_, _, -, -, r₂, n₂, -⟩ := h.runs.base _ _ _ e₂
      cases (Prod.mk.inj (Option.some.inj (rt.symm.trans r₁))).2; cases (Prod.mk.inj (Option.some.inj (rt.symm.trans r₂))).2
      simp only [n₁, n₂, Sum.getLeft?_inl, Option.getD_some] at e
      exact (h.runs.once _ _ _ _ _ _ _ _ _ rt rt n₁ (e ▸ n₂)).2) h.static.tidy σ fun j mj => by
      obtain ⟨p, e₁⟩ := based j mj
      obtain ⟨o', _, v', H', r₁, n₁, p₃, p₄, -, -, p₆⟩ := h.runs.base _ _ _ e₁
      cases (Prod.mk.inj (Option.some.inj (rt.symm.trans r₁))).2
      obtain ⟨u₁, u₂, -, -, u₄⟩ := p₆ (none' j)
      have b' : isBatch o'.t := s.task A p₃ p₄ ▸ bt
      have lt := s.before h A (fun k mk => gv.1 (z' k mk)) p₃ p₄ u₁
      refine ⟨o', H', p, p₃.1, p₄, ⟨p₃.2.2.1, p₃.mem, p₃.1 ▸ p₃.2.1⟩, b', eσ (mem_sdiff.2 (mem_honest.1 mj)) p₃ p₄, by rw [eta]; exact e₁, by simp [n₁], ?_, u₂, lt⟩
      rw [if_neg (not_not.2 b')] at u₄
      split_ifs at u₄
      · obtain ⟨r, -, th, -, rd, -⟩ := u₄
        rw [Both.A, run_batch b'] at rd
        have := (OnBytes.Core.ready_stage (admits b' p₃.2.2.1 p₃.mem) ((sent_batch b').1 u₂) rd).1
        rw [flat_length] at this; omega
      · exact u₄.2
  let fd := ((honest o.t.parties).map fun j => ((o.x.rid, j), σ j)).reverse ++ b₁.failed
  have inj : ∀ j j' : Party G, (o.x.rid, j) = (o.x.rid, j') → j = j' := fun _ _ e => (Prod.mk.inj e).2
  have full (k) (mk : k ∈ o.t.parties \ G.corrupt) : (fd.lookup (o.x.rid, k)).isSome := by
    rw [lookup_new' inj (mem_honest.2 (mem_sdiff.1 mk))]; rfl
  have other (j) (mj : j ∈ (honest o.t.parties).erase i) : j ≠ i ∧ j ∈ o.t.parties \ G.corrupt ∧ (f j).proc.rid = o.x.rid ∧
      (j ∈ (f j).proc.t.rounders → w.u.sown.lookup ((f j).proc.sown j) = some (seeds w.g ((f j).proc.sown j))) ∧
      w.s.formed.lookup (.failed, o.x.rid, j) = some (o.t.parties, (f j).ring) ∧ ¬ w.s.Out .failed o.x.rid o.t.parties j (f j).ring ∧
      s'.Out .failed o.x.rid o.t.parties j (f j).ring ∧ w.s.held.lookup (.failed, o.x.rid, j) = some (sum w.g w.K j (f j).ring .failed o.x.rid o.t.parties,
        shifted (cellAt w.g (.cover .failed o.x.rid j)) (List.replicate 48 0 ++ shownOf w.g w.K j (f j))) := by
    obtain ⟨n, mj⟩ := (List.Nodup.mem_erase_iff (sort_nodup ..)).1 mj
    have mj' := mem_sdiff.2 (mem_honest.1 mj)
    obtain ⟨o', _, _, p₁, p₂, p₃, p₄, p₅, q⟩ := each' j mj'
    have no : ¬ w.s.Out .failed o.x.rid o.t.parties j o'.ring := fun v => by
      obtain ⟨_, e, -⟩ := v i (by simp [mi, hi, Ne.symm n]); exact g' (by rw [Mid.Gave, e]; rfl)
    rw [shownOf_eq p₄, p₄.2.2, p₄.2.1, p₄.1]
    exact ⟨n, mj', (congrArg (·.rid) p₄.2.1).trans p₂, fun r => h.sown_at p₅ (p₃ ▸ bt) (p₁.1 ▸ r), (q n).1, no, outs.2 (fresh' z' p₁ p₂),
      (q n).2.resolve_right fun v => no v.2⟩
  obtain ⟨u₂, e₂, r₂⟩ := acts_openings (g := w.g) (K := w.K) (d := w.d) (z := (E, w.z.2)) (u := w.u) (used := w.used) (b := { shell b₁ d L with failed := fd })
    (rid := o.x.rid) o.t.parties ((honest o.t.parties).erase i) f shown₁ fun j mj => by
      obtain ⟨-, p₂, p₃, p₄, p₅, -⟩ := other j mj
      exact ⟨(mem_sdiff.1 p₂).2, (ag.1 _ (lookup_mem p₅) rfl).2.2.2.trans (s.at'.plain bt), p₃ ▸ full j p₂, p₄⟩
  let key (j : Party G) := (Label.failed, sum w.g w.K j (f j).ring .failed o.x.rid o.t.parties, o.x.rid, j)
  have kinj : ∀ j j', key j = key j' → j = j' := fun _ _ e => congrArg (·.2.2.2) e
  let ps := (((honest o.t.parties).erase i).map fun j => (key j,
    shifted (cellAt w.g (.cover .failed o.x.rid j)) (List.replicate 48 0 ++ shownOf w.g w.K j (f j)))).reverse ++ b₁.pads
  let b₃ : Books W := { b₁ with failed := fd, pads := ps }
  obtain ⟨u₃, e₃, r₃⟩ := acts_shownBy (g := w.g) (K := w.K) (d := w.d) (z := (E, w.z.2)) (u := u₂) (used := w.used) (b := shell b₃ d L) (a := a) shown₁ hi nw
    (frid ▸ full i (mem_sdiff.2 ⟨mi, hi⟩)) fun r => e₂ ▸ kn₀ r
  have unset {y' j} : w.B.pads.lookup (.failed, y', o.x.rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun P u => by
    obtain ⟨x, u₁, u₂, u₃⟩ := (h.seals.pads ..).1 u
    by_cases n : j = i
    · exact g' (by rw [Mid.Gave, ← n, u₁]; rfl)
    · obtain ⟨_, e, -⟩ := u₃ i (by rw [(ag.1 _ (lookup_mem u₁) rfl).2.1]; simp [mi, hi, Ne.symm n]); exact g' (by rw [Mid.Gave, e]; rfl)
  refine ⟨b₃, E, u₃, ?_, ?_⟩
  · refine (acts_then _ (acts_get ..)).trans ((acts_then _ mark').trans ((acts_then _ (acts_get ..)).trans ?_))
    rw [if_pos (show (shell b₁ d L).Whole .failed o.x.rid o.t.parties from z), if_pos (show ¬ (shell w.B d L).Gave .failed o.x.rid i from g)]
    refine (acts_then _ r₁).trans ((acts_then _ r₂).trans ((acts_then _ r₃).trans ((acts_then _ (acts_get ..)).trans
      ((acts_then _ (acts_lift _ (rights_pad (b := shell b₃ d L) shown₁ ..))).trans ((acts_pure ..).trans ?_)))))
    rw [eu (e₃.trans e₂), show shell (w.failing s' b₃ E u₃).B d L = shell b₃ d L by simp only [b₃]; rw [eta]; rfl, ey, fr]
    refine congrArg (fun P => PMF.pure ((Word.sealed (_, _, under P _), _), _)) ?_
    show (ps.lookup _).getD _ = (s'.held.lookup _).elim _ _
    have held : s'.held.lookup (.failed, o.x.rid, i) = none := ((h.seals.new g').2.resolve_left fun u =>
      u.1 ((closed_same (.inr (.inr rfl))).1 (outs.2 (fresh' z' s.at' rfl)))).2
    rw [lookup_old' kinj fun j mj e => (other j mj).1 (congrArg (·.2.2.2) e), pd, unset, held]; rfl
  · obtain ⟨V', fr'⟩ := s.records h A (b := b₃) (E := E) (u := u₃) (by rw [← eb₁]) (fun c v => by
      by_cases n : ∃ j ∈ honest o.t.parties, (o.x.rid, j) = c
      · obtain ⟨j, mj, rfl⟩ := n; exact full j (mem_sdiff.2 (mem_honest.1 mj))
      · show (fd.lookup c).isSome
        rw [lookup_old' inj fun j mj e => n ⟨j, mj, e⟩, fl]; exact v) fun _ => full
    refine Inv.failing V' h (seals rfl rfl rfl fun l y' v j P => ?_) fr' (fun rid j κ c => ?_) (fun c v => ?_) q₁ q₂ q₃ q₄ q₅ fun e => ?_
    · refine Iff.trans ?_ (pads_after (m := y) h.seals).symm
      show ps.lookup (l, y', v, j) = some P ↔ _
      by_cases n : ∃ k ∈ (honest o.t.parties).erase i, key k = (l, y', v, j)
      · obtain ⟨k, mk, e⟩ := n
        cases e
        obtain ⟨p₁, -, -, -, p₃, p₄, p₅, p₆⟩ := other _ mk
        rw [lookup_new' kinj mk, unset]
        exact ⟨fun e => .inr ⟨rfl, g', p₁, _, p₃, by cases e; exact p₆, p₄, p₅⟩, fun u => u.elim nofun fun ⟨_, _, _, _, _, u, _⟩ => by cases p₆.symm.trans u; rfl⟩
      · rw [lookup_old' kinj fun k mk e => n ⟨k, mk, e⟩, pd]
        refine ⟨.inl, fun u => u.resolve_right fun ⟨e, _, n₁, x, u₁, u₂, _⟩ => n ?_⟩
        cases e
        have ins := h.seals.inside _ (lookup_mem u₁)
        have mj : j ∈ (honest o.t.parties).erase i := (List.Nodup.mem_erase_iff (sort_nodup ..)).2
          ⟨n₁, mem_honest.2 ⟨(ag.1 _ (lookup_mem u₁) rfl).2.1 ▸ ins.1, ins.2⟩⟩
        cases u₂.symm.trans (other j mj).2.2.2.2.2.2.2
        exact ⟨j, mj, rfl⟩
    · by_cases n : ∃ k ∈ honest o.t.parties, (o.x.rid, k) = (rid, j)
      · obtain ⟨k, mk, e⟩ := n
        cases e
        cases (lookup_new' inj mk).symm.trans c
        have mk' := mem_sdiff.2 (mem_honest.1 mk)
        obtain ⟨o', _, _, p₁, p₂, p₃, -⟩ := each' _ mk'
        exact ⟨o', p₁.root, p₃ ▸ bt, p₂, eσ mk' p₁ p₂, p₃ ▸ z⟩
      · exact old rfl (by rwa [show b₃.failed = fd from rfl, lookup_old' inj fun k mk e => n ⟨k, mk, e⟩, fl] at c)
    · by_cases n : ∃ k ∈ honest o.t.parties, (o.x.rid, k) = c
      · obtain ⟨k, -, rfl⟩ := n; exact none' k
      · rwa [show b₃.failed = fd from rfl, lookup_old' inj fun k mk e => n ⟨k, mk, e⟩, fl] at v
    · refine (q₆ e).imp_right fun ⟨j, mj, n⟩ => ?_
      obtain ⟨p, e₁⟩ := based j mj
      obtain ⟨_, _, -, -, r₁, n₁, -⟩ := h.runs.base _ _ _ e₁
      cases (Prod.mk.inj (Option.some.inj (rt.symm.trans r₁))).2
      exact ⟨_, p, e₁, by simpa [n₁] using n, full j (mem_sdiff.2 (mem_honest.1 mj))⟩
end Both
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
