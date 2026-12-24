import MoulinMajority.Sealed.OnBytes.Proof.CoreStopRun
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
theorem Inv.registered (h : w.Inv m) {t x} (k : w.Known t x) (r : x.i ∈ t.rounders) : w.u.sown.lookup x = some (seeds w.g x) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (k.2 r)
  rw [e, show y = _ from (h.static.sown _ (lookup_mem e)).1]
theorem closed_eta {l v S y} : w.s.closed w.g true i l v S y = { w.s with
    formed := (w.s.closed w.g true i l v S y).formed, fresh := (w.s.closed w.g true i l v S y).fresh, held := (w.s.closed w.g true i l v S y).held } := by
  unfold Mid.closed; split_ifs <;> rfl
theorem marks_shell {l v S x d L} : marks (shell w.B d L) w.g w.K i l v S x = shell (marks w.B w.g w.K i l v S x) d L := by
  by_cases c : w.B.Gave l v i
  · rw [show marks w.B w.g w.K i l v S x = w.B from if_pos c]; exact if_pos c
  · rw [show marks w.B w.g w.K i l v S x = _ from if_neg c]; exact if_neg c
theorem marks_eta {l v S x} : marks w.B w.g w.K i l v S x = { w.B with
    formed := (marks w.B w.g w.K i l v S x).formed, fresh := (marks w.B w.g w.K i l v S x).fresh, left := (marks w.B w.g w.K i l v S x).left } := by
  unfold marks; split_ifs <;> rfl
/-- What is known of a process that may disclose. -/
structure Stops (w : Both D) (i : Party G) (a : Proc G) (v : Dig) (H : Hist G) : Prop where
  (at' : w.At i a.t (a.sown i) v H) (known : w.Known a.t (a.sown i)) (sent : w.Sent a.t (a.sown i) H) (early : (w.A a.t (a.sown i) H).2.phases 0 = none)
  (unlocked : ¬ commits (w.A a.t (a.sown i) H).2) (aged : w.Aged i a.rid (H.length + 2))
  bound : w.Line i a.rid → ∀ v' t' x' H', w.B.Gave .view v' i → w.At i t' x' v' H' → x'.rid = a.rid → H'.length ≤ H.length
  good : ∃ g ∈ a.t.signers \ G.corrupt, w.Line g a.rid
variable {a : Proc G} {v : Dig} {H : Hist G}
theorem Stops.task (A : Apart w.s.seen) (s : w.Stops i a v H) {j t x v' H'} (h : w.At j t x v' H') (e : x.rid = a.rid) : t = a.t :=
  (h.2.2.2.rid A s.at'.2.2.2 e).1
theorem Stops.ok (s : w.Stops i a v H) : a.t.Ok ∧ Batched a.t ∧ i ∈ a.t.parties := by
  obtain ⟨ok, bt, mi, -⟩ := s.at'.2.2.1
  refine ⟨ok, ?_, mi⟩
  cases e : a.t <;> rw [e] at bt
  · cases bt
  · exact ⟨_, _, _, rfl⟩
  · cases bt
/-- The records of disclosures after the step. -/
theorem Stops.records (h : w.Inv m) (A : Apart w.s.seen) (s : w.Stops i a v H) {b : Books D} {W u}
    (e : b.formed = (marks w.B w.g w.K i .failed a.rid a.t.parties (a, 0)).formed) (more : ∀ c, (w.B.failed.lookup c).isSome → (b.failed.lookup c).isSome)
    (all : b.Whole .failed a.rid a.t.parties → ∀ k ∈ a.t.parties \ G.corrupt, (b.failed.lookup (a.rid, k)).isSome) :
    let s' := w.s.closed w.g true i .failed a.rid a.t.parties (disclosed w.g w.K a.t (a.sown i))
    w.Views s' b ∧ ∀ rid j f, b.formed.lookup (.failed, rid, j) = some f → (w.failing s' b W u).FailRec rid j f := by
  intro s'
  have V' : w.Views s' b := ⟨fun _ _ => closed_formed (.inl nofun), fun _ _ => closed_held (.inl nofun), fun _ _ => e ▸ marks_formed (.inl nofun)⟩
  have up {l v S} (o : w.s.Whole l v S) : s'.Whole l v S := fun k mk => closed_gave.2 (.inr (o k mk))
  refine ⟨V', fun rid j f c => ?_⟩
  by_cases n : (Label.failed, rid, j) ≠ (Label.failed, a.rid, i) ∨ w.B.Gave .failed a.rid i
  · have n' := n.imp_right (h.seals.gave ..).2
    obtain ⟨t, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := h.records.fail rid j f (by rwa [e, marks_formed n] at c)
    refine ⟨t, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, ⟨(closed_formed n').trans q₁.1, q₁.2.imp (fun u => (closed_held n').trans u)
      fun u => ⟨(closed_held n').trans u.1, up u.2⟩⟩, fun l v' t' x' H' g => q₂ l v' t' x' H' (V'.gave.1 g), fun o k mk => ?_⟩
    by_cases r : rid = a.rid
    · subst r; cases s.task A p₁ p₂; exact all o k mk
    · refine more _ (q₃ (fun k mk => ?_) k mk)
      exact (marks_gave.1 (show (marks w.B w.g w.K i .failed a.rid a.t.parties (a, 0)).Gave .failed rid k by
        rw [Books.Gave, ← e]; exact o k mk)).resolve_left fun u => r (by cases u; rfl)
  · obtain ⟨n₁, n₂⟩ := not_or.1 n
    cases not_not.1 n₁
    cases (e ▸ marks_new n₂ : b.formed.lookup _ = some (a, 0)).symm.trans c
    obtain ⟨c₁, c₂⟩ := closed_new (S := a.t.parties) (m := disclosed w.g w.K a.t (a.sown i)) h.seals fun u => n₂ ((h.seals.gave ..).1 u)
    exact ⟨a.t, a.sown i, v, H, s.at', rfl, s.known, s.sent, s.early, s.unlocked, rfl, rfl, s.aged,
      ⟨c₁, c₂.imp (·.2) fun u => ⟨u.2, up u.1⟩⟩, fun l v' t' x' H' g => s.bound l v' t' x' H' (V'.gave.1 g), all⟩
/-- No open hash of the session lies at the commit round or after it, once a good signer has sent its tags on failed. -/
theorem Stops.before (h : w.Inv m) (A : Apart w.s.seen) (s : w.Stops i a v H)
    (o : ∀ k ∈ a.t.parties \ G.corrupt, k = i ∨ w.B.Gave .failed a.rid k) {j x v' H'} (at' : w.At j a.t x v' H') (e : x.rid = a.rid) (op : w.Open a.t v' H') :
    H'.length + 1 < lockAt a.t := by
  by_cases ne : H' = []
  · subst ne; unfold lockAt; split <;> simp
  have wh := op.resolve_left ne
  obtain ⟨g, mg, ln⟩ := s.good
  rcases o g (mem_sdiff.2 ⟨signers_sub (mem_sdiff.1 mg).1, (mem_sdiff.1 mg).2⟩) with rfl | c
  · have gv := wh g (mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 mg).1, (mem_sdiff.1 mg).2⟩)
    obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A at' gv
    have le := s.bound ln v' a.t x₁ H₁ gv a₁ (e₁.trans e)
    obtain ⟨s₁, s₂, -⟩ := Core.Sent.stage s.at'.2.2.1 s.sent
    have n₁ : ¬ lockAt a.t < H.length + 1 := fun c => by have := s₁.2 c; rw [s.early] at this; cases this
    have n₂ : H.length + 1 ≠ lockAt a.t := fun c => s.unlocked (s₂.2 c)
    omega
  · exact h.early A mg (e ▸ ln) at' ne wh (e ▸ c)
theorem Stops.stopping (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : Apart w.s.seen) (s : w.Stops i a v H) (d L) :
    let y := disclosed w.g w.K a.t (a.sown i); let s' := w.s.closed w.g true i .failed a.rid a.t.parties y
    ∃ b W u, acts w.g (stopping i a) (shell w.B d L) (w.z, w.u) =
      .pure ((.sealed (s'.sealedAt w.g true i .failed a.rid a.t.parties true y), shell (w.failing s' b W u).B d L), (W, w.z.2), (w.failing s' b W u).u) ∧
      (w.failing s' b W u).Inv m := by
  intro y s'
  obtain ⟨ok, bt, mi⟩ := s.ok
  have hi := s.at'.2.1
  have ag : w.s.Agrees .failed a.rid a.t.parties := (h.agrees A s.at').2
  have shown := h.static.shown
  obtain ⟨b₁, eb₁⟩ : ∃ b₁, b₁ = marks w.B w.g w.K i .failed a.rid a.t.parties (a, 0) := ⟨_, rfl⟩
  have wh : s'.Whole .failed a.rid a.t.parties ↔ b₁.Whole .failed a.rid a.t.parties :=
    forall₂_congr fun j _ => closed_gave.trans ((or_congr_right (h.seals.gave ..)).trans (eb₁ ▸ marks_gave.symm))
  have eta : b₁ = { w.B with formed := b₁.formed, fresh := b₁.fresh, left := b₁.left } := by rw [eb₁]; exact marks_eta
  have fl : b₁.failed = w.B.failed := by rw [eta]
  have pd : b₁.pads = w.B.pads := by rw [eta]
  have shown₁ : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b₁.key i j = w.K.1 (pairOf i j) := by rw [eta]; exact shown
  have gv {j} : b₁.Gave .failed a.rid j ↔ j = i ∨ w.B.Gave .failed a.rid j := by rw [eb₁, marks_gave]; simp
  have old {b : Books D} (e : b.formed = b₁.formed) {rid j κ} (c : w.B.failed.lookup (rid, j) = some κ) : κ = streams w.g w.K j rid ∧
      ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ j ∈ t.parties ∧ b.Whole .failed rid t.parties :=
    let ⟨p₁, t, n, p₂, p₃, p₄, p₅, p₆⟩ := h.records.failed rid j κ c
    ⟨p₁, t, n, p₂, p₃, p₄, p₅, fun k mk => by rw [Books.Gave, e, eb₁]; exact marks_gave.2 (.inr (p₆ k mk))⟩
  have mark' := (acts_marking (g := w.g) (K := w.K) (b := shell w.B d L) (i := i) (l := .failed) (v := a.rid) (S := a.t.parties) (x := (a, 0)) shown true
    (w.z, w.u))
  rw [marks_shell, ← eb₁] at mark'
  rw [sealed_eq (x := (a, 0)) h.seals, ← eb₁]
  have eu {u : Shelf G} (e : u.sown = w.u.sown) {b W} : (w.failing s' b W u).u = u := by cases u; cases e; rfl
  have seals {b : Books D} {W u} (e₁ : b.formed = b₁.formed) (e₂ : b.fresh = b₁.fresh) (e₃ : b.left = b₁.left) (pads) : (w.failing s' b W u).Seals :=
    h.seals.marked (x := (a, 0)) ag mi rfl rfl rfl rfl rfl (fun _ => by rw [← eb₁, ← e₁]; rfl) (e₂.trans (by rw [eb₁])) (e₃.trans (by rw [eb₁])) pads
  have rec' {j} (g : w.B.Gave .failed a.rid j) : ∃ f x, w.B.formed.lookup (.failed, a.rid, j) = some f ∧ f.1.t = a.t ∧ f.1.sown j = x ∧ x.rid = a.rid ∧
      j ∈ a.t.parties ∧ j ∉ G.corrupt ∧ w.Known a.t x ∧ w.Held .failed a.rid j a.t.parties (disclosed w.g w.K a.t x) ∧
      (w.B.Whole .failed a.rid a.t.parties → ∀ k ∈ a.t.parties \ G.corrupt, (w.B.failed.lookup (a.rid, k)).isSome) ∧ (j = i → x.s = a.source ∧ x.nonce = a.nonce) := by
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨t, x, v, H, p₁, p₂, p₃, -, -, -, p₇, p₈, -, q₁, -, q₃⟩ := h.records.fail _ _ f e
    cases s.task A p₁ p₂
    exact ⟨f, x, e, p₇, p₈, p₂, p₁.2.2.1.2.2.1, p₁.2.1, p₃, q₁, q₃, fun e => (p₁.2.2.2.rid A s.at'.2.2.2 p₂).2 (p₁.1.trans e)⟩
  unfold Sealed.OnBytes.stopping
  by_cases c : w.B.Gave .failed a.rid i ∨ ¬ b₁.Whole .failed a.rid a.t.parties
  · have all (o : b₁.Whole .failed a.rid a.t.parties) : ∀ k ∈ a.t.parties \ G.corrupt, (b₁.failed.lookup (a.rid, k)).isSome := by
      have g := c.resolve_right (not_not.2 o)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, q, -⟩ := rec' g
      rw [fl]; exact q fun k mk => (gv.1 (o k mk)).elim (fun u => u ▸ g) id
    have I (u : Shelf G) : (w.failing s' b₁ w.z.1 u).Inv m := by
      obtain ⟨V', fr⟩ := s.records h A (b := b₁) (W := w.z.1) (u := u) (by rw [eb₁]) (fl ▸ fun _ => id) all
      refine Inv.failing V' h (seals rfl rfl rfl fun l y' v j P => ?_) fr
        (fun rid j κ c => old rfl (fl ▸ c)) (fl ▸ fun _ => id) h.static.good rfl le_rfl (List.Subset.refl _) rfl fun _ => .inl rfl
      exact (show b₁.pads.lookup (l, y', v, j) = some P ↔ _ by rw [pd]).trans (pads_kept (m := y) h.seals ag (.inr (c.imp (h.seals.gave ..).2 (mt wh.1))))
    have eb (u) : shell (w.failing s' b₁ w.z.1 u).B d L = shell b₁ d L := by rw [eta]; rfl
    by_cases o : b₁.Whole .failed a.rid a.t.parties
    · have g := c.resolve_right (not_not.2 o)
      have e₂ : s' = w.s := if_pos ((h.seals.gave ..).2 g)
      obtain ⟨u, e, r⟩ := acts_shownBy (g := w.g) (z := w.z) (u := w.u) (b := shell b₁ d L) (a := a) shown₁ hi (all o i (mem_sdiff.2 ⟨mi, hi⟩)) (h.registered s.known)
      refine ⟨b₁, w.z.1, u, ?_, I u⟩
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ mark').trans ((acts_then _ (acts_get ..)).trans ?_))
      rw [if_pos (show (shell b₁ d L).Whole .failed a.rid a.t.parties from o), if_neg (not_not.2 (show (shell w.B d L).Gave .failed a.rid i from g))]
      refine (acts_then _ r).trans ((acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (rights_pad (b := shell b₁ d L) shown₁ ..))).trans ?_))
      rw [eb, eu e]
      refine congrArg (fun P => PMF.pure ((Word.sealed (_, _, under P _), _), _)) ?_
      obtain ⟨f, x, -, -, -, -, -, -, -, ⟨q₁, q₂⟩, -⟩ := rec' g
      show (b₁.pads.lookup _).getD _ = (s'.held.lookup _).elim _ _
      rw [pd, e₂]
      rcases q₂ with q | ⟨q, -⟩
      · rw [(h.seals.pads ..).2 ⟨_, q₁, q, e₂ ▸ wh.2 o⟩, q]; rfl
      · have : w.B.pads.lookup (.failed, sum w.g w.K .failed a.rid a.t.parties i, a.rid, i) = none :=
          Option.eq_none_iff_forall_ne_some.2 fun P v => by obtain ⟨_, -, v, -⟩ := (h.seals.pads ..).1 v; cases q.symm.trans v
        rw [q, this]; rfl
    · obtain ⟨f, x, e, ex, er, ei, kn, hd⟩ : ∃ f x, b₁.formed.lookup (.failed, a.rid, i) = some f ∧ f.1.sown i = x ∧ x.rid = a.rid ∧ x.i = i ∧ w.Known a.t x ∧
          s'.held.lookup (.failed, a.rid, i) = some (sum w.g w.K .failed a.rid a.t.parties i,
            shifted (w.g (.inl (.cover .failed a.rid i))) (List.replicate 48 0 ++ disclosed w.g w.K a.t x)) := by
        have no (v : w.s.Whole .failed a.rid (a.t.parties.erase i)) : False := o fun k mk => gv.2 <| (Classical.em (k = i)).imp_right fun n =>
          (h.seals.gave ..).1 (v k (by simp only [mem_sdiff, mem_erase] at mk ⊢; exact ⟨⟨n, mk.1⟩, mk.2⟩))
        by_cases g : w.B.Gave .failed a.rid i
        · obtain ⟨f, x, p₁, -, p₃, p₄, -, -, p₇, q, -⟩ := rec' g
          exact ⟨f, x, by rw [eb₁, marks_formed (.inr g)]; exact p₁, p₃, p₄, by rw [← p₃]; rfl, p₇,
            (closed_held (.inr ((h.seals.gave ..).2 g))).trans (q.2.resolve_right fun v => no v.2)⟩
        · exact ⟨(a, 0), _, eb₁ ▸ marks_new g, rfl, rfl, rfl, s.known,
            ((closed_new h.seals fun v => g ((h.seals.gave ..).1 v)).2.resolve_right fun v => no v.1).2⟩
      refine ⟨b₁, w.z.1, w.u, ?_, I _⟩
      refine (acts_then _ (acts_get ..)).trans ((acts_then _ mark').trans ((acts_then _ (acts_get ..)).trans ?_))
      rw [if_neg (show ¬ (shell b₁ d L).Whole .failed a.rid a.t.parties from o)]
      have ra := acts_mapM (g := w.g) (σ := (w.z, w.u)) (v := fun c n => seeds w.g (a.sown i) c n ^^^ seeds w.g x c n) (shell b₁ d L) (places a.t i) fun c mc =>
        rights_add (h.registered s.known (places_round mc)) (h.registered kn (ei ▸ places_round mc)) (by rw [ei, er]; rfl) c
      have ex' : x = ((b₁.formed.lookup (.failed, a.rid, i)).getD (a, 0)).1.sown i := by rw [e]; exact ex.symm
      refine (acts_then _ (ex' ▸ ra :)).trans ?_
      rw [← ex']
      refine (acts_then _ (acts_lift _ (rights_cell ..))).trans ?_
      rw [eb]
      refine congrArg (fun P => PMF.pure ((Word.sealed (_, _, P), _), _)) ?_
      show _ = under ((s'.held.lookup _).elim _ _) _
      rw [hd, Option.elim_some, under_shifted _ _ _ (disclosed_length ei) (disclosed_le hG ok)]
      simp only [y, disclosed, ei, er]
      exact congrArg _ (xor_disclosure ..).symm
  obtain ⟨g, o⟩ := not_or.1 c
  replace o := not_not.1 o
  have g' : ¬ w.s.Gave .failed a.rid i := fun v => g ((h.seals.gave ..).1 v)
  have none' (j) : w.B.failed.lookup (a.rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun κ v => by
    obtain ⟨-, t, n, p₂, -, -, -, p₆⟩ := h.records.failed _ _ _ v
    obtain ⟨n', -, r, -⟩ := s.at'.2.2.2.named
    cases (Hashed.rid.inj (A.eq p₂ r)).1
    exact g (p₆ i (mem_sdiff.2 ⟨mi, hi⟩))
  have based (j) (mj : j ∈ honest a.t.parties) : ∃ p, w.B.base.lookup (a.rid, j) = some p := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by
    rcases gv.1 (o j (mem_sdiff.2 (mem_honest.1 mj))) with rfl | v
    · exact s.known.1
    · obtain ⟨f, x, -, -, p₃, p₄, -, -, p₇, -⟩ := rec' v
      have := p₇.1; rwa [p₄, ← p₃] at this))
  obtain ⟨p₀, e₀⟩ := based i (mem_honest.2 ⟨mi, hi⟩)
  obtain ⟨t₀, root, -, -, -, rt, -⟩ := h.runs.base _ _ _ e₀
  obtain ⟨W, r₁, q₁, q₂, q₃, q₄, q₅, q₆⟩ := acts_endings (D := D) (g := w.g) (K := w.K) (recs := w.S.recs) (t := a.t) (z := w.z) (u := w.u) (b := shell b₁ d L)
    (rid := a.rid) (root := root) hG sd (honest a.t.parties) (sort_nodup ..) (fun j => (root j).getLeft?.getD 0) (fun j mj k mk e => by
      obtain ⟨p, e₁⟩ := based j mj; obtain ⟨p', e₂⟩ := based k mk
      obtain ⟨_, _, -, -, -, r₁, n₁, -⟩ := h.runs.base _ _ _ e₁; obtain ⟨_, _, -, -, -, r₂, n₂, -⟩ := h.runs.base _ _ _ e₂
      cases rt.symm.trans r₁; cases rt.symm.trans r₂
      simp only [n₁, n₂, Sum.getLeft?_inl, Option.getD_some] at e
      exact (h.runs.once _ _ _ _ _ _ _ _ _ rt rt n₁ (e ▸ n₂)).2) h.static.good h.static.keep fun j mj => by
      obtain ⟨p, e₁⟩ := based j mj
      obtain ⟨t, _, x, v', H', r₁, n₁, p₃, p₄, -, p₆⟩ := h.runs.base _ _ _ e₁
      cases rt.symm.trans r₁; cases s.task A p₃ p₄
      obtain ⟨u₁, u₂, -, u₄⟩ := p₆ (none' j)
      have lt := s.before h A (fun k mk => gv.1 (o k mk)) p₃ p₄ u₁
      refine ⟨x, H', p, p₃.1, p₄, p₃.2.2.1, p₃.2.1, by rw [eta]; exact e₁, by simp [n₁], ?_, u₂, lt⟩
      split_ifs at u₄
      · obtain ⟨r, -, -, -, rd, -⟩ := u₄
        have := (ready_stage (by rw [p₃.1]; exact p₃.2.2.1) u₂ rd).1; omega
      · exact u₄.2.1
  let fd := ((honest a.t.parties).map fun j => ((a.rid, j), streams w.g w.K j a.rid)).reverse ++ b₁.failed
  have inj : ∀ j j' : Party G, (a.rid, j) = (a.rid, j') → j = j' := fun _ _ e => (Prod.mk.inj e).2
  have full (k) (mk : k ∈ a.t.parties \ G.corrupt) : (fd.lookup (a.rid, k)).isSome := by
    rw [lookup_new' inj (mem_honest.2 (mem_sdiff.1 mk))]; rfl
  let f (j : Party G) : Proc G := ((b₁.formed.lookup (.failed, a.rid, j)).getD (a, 0)).1
  have other (j) (mj : j ∈ (honest a.t.parties).erase i) : j ≠ i ∧ j ∈ a.t.parties \ G.corrupt ∧ (f j).t = a.t ∧ (f j).rid = a.rid ∧ w.Known a.t ((f j).sown j) ∧
      w.s.held.lookup (.failed, a.rid, j) = some (sum w.g w.K .failed a.rid a.t.parties j,
        shifted (w.g (.inl (.cover .failed a.rid j))) (List.replicate 48 0 ++ disclosed w.g w.K a.t ((f j).sown j))) := by
    obtain ⟨n, mj⟩ := (List.Nodup.mem_erase_iff (sort_nodup ..)).1 mj
    have mj' := mem_sdiff.2 (mem_honest.1 mj)
    obtain ⟨f', x, p₁, p₂, rfl, p₄, -, -, p₇, q, -⟩ := rec' ((gv.1 (o j mj')).resolve_left n)
    have : f j = f'.1 := by simp only [f]; rw [eb₁, marks_formed (.inl fun e => n (by cases e; rfl)), p₁]; rfl
    rw [this]
    exact ⟨n, mj', p₂, p₄, p₇, q.2.resolve_right fun v => g' (v.2 i (by simp [mi, hi, n.symm]))⟩
  obtain ⟨u₂, e₂, r₂⟩ := acts_openings (g := w.g) (K := w.K) (z := (W, w.z.2)) (u := w.u) (b := { shell b₁ d L with failed := fd }) (rid := a.rid) a.t.parties
    ((honest a.t.parties).erase i) f shown₁ fun j mj => by
      obtain ⟨-, p₂, p₃, p₄, p₅, -⟩ := other j mj
      exact ⟨(mem_sdiff.1 p₂).2, p₄ ▸ full j p₂, fun r => h.registered p₅ (p₃ ▸ r)⟩
  let key (j : Party G) := (Label.failed, sum w.g w.K .failed a.rid a.t.parties j, a.rid, j)
  have kinj : ∀ j j', key j = key j' → j = j' := fun _ _ e => congrArg (·.2.2.2) e
  let ps := (((honest a.t.parties).erase i).map fun j => (key j,
    shifted (w.g (.inl (.cover .failed a.rid j))) (List.replicate 48 0 ++ disclosed w.g w.K (f j).t ((f j).sown j)))).reverse ++ b₁.pads
  let b₃ : Books D := { b₁ with failed := fd, pads := ps }
  obtain ⟨u₃, e₃, r₃⟩ := acts_shownBy (g := w.g) (K := w.K) (z := (W, w.z.2)) (u := u₂) (b := shell b₃ d L) (a := a) shown₁ hi (full i (mem_sdiff.2 ⟨mi, hi⟩))
    fun r => e₂ ▸ h.registered s.known r
  have pw {y' j P} := pads_whole (m := y) (y := y') (j := j) (P := P) h.seals ag mi hi g' (wh.2 o)
  refine ⟨b₃, W, u₃, ?_, ?_⟩
  · refine (acts_then _ (acts_get ..)).trans ((acts_then _ mark').trans ((acts_then _ (acts_get ..)).trans ?_))
    rw [if_pos (show (shell b₁ d L).Whole .failed a.rid a.t.parties from o), if_pos (show ¬ (shell w.B d L).Gave .failed a.rid i from g)]
    refine (acts_then _ r₁).trans ((acts_then _ r₂).trans ((acts_then _ r₃).trans ((acts_then _ (acts_get ..)).trans
      ((acts_then _ (acts_lift _ (rights_pad (b := shell b₃ d L) shown₁ ..))).trans ?_))))
    rw [eu (e₃.trans e₂), show shell (w.failing s' b₃ W u₃).B d L = shell b₃ d L by simp only [b₃]; rw [eta]; rfl]
    refine congrArg (fun P => PMF.pure ((Word.sealed (_, _, under P _), _), _)) ?_
    show (ps.lookup (key i)).getD _ = (s'.held.lookup _).elim _ _
    rw [lookup_old' kinj fun j mj e => (other j mj).1 (kinj _ _ e), pd, (pw (j := i) (P := default)).1, (pw (y' := 0) (j := i) (P := default)).2.1]; rfl
  · obtain ⟨V', fr⟩ := s.records h A (b := b₃) (W := W) (u := u₃) (by rw [← eb₁]) (fun c v => by
      by_cases n : ∃ j ∈ honest a.t.parties, (a.rid, j) = c
      · obtain ⟨j, mj, rfl⟩ := n; exact full j (mem_sdiff.2 (mem_honest.1 mj))
      · show (fd.lookup c).isSome
        rw [lookup_old' inj fun j mj e => n ⟨j, mj, e⟩, fl]; exact v) fun _ => full
    refine Inv.failing V' h (seals rfl rfl rfl fun l y' v j P => ?_) fr (fun rid j κ c => ?_) (fun c v => ?_) q₁ q₂ q₃ q₄ q₅ fun e => ?_
    · show ps.lookup (l, y', v, j) = some P ↔ _
      by_cases n : (l, v) = (.failed, a.rid)
      · cases n
        refine Iff.trans ?_ pw.2.2.symm
        by_cases n : ∃ k ∈ (honest a.t.parties).erase i, key k = (.failed, y', a.rid, j)
        · obtain ⟨k, mk, e⟩ := n
          cases e
          obtain ⟨p₁, -, p₃, -, -, p₆⟩ := other _ mk
          rw [lookup_new' kinj mk, p₆, p₃]; simp [p₁]
        · rw [lookup_old' kinj fun k mk e => n ⟨k, mk, e⟩, pd, (pw (P := P)).1]
          refine ⟨nofun, fun ⟨n₁, v⟩ => (n ?_).elim⟩
          obtain ⟨-, -, -, -, -, -, p₅, p₆, -⟩ := rec' ((h.seals.gave ..).1 (h.seals.held .failed a.rid j (by rw [v]; rfl)))
          have mj : j ∈ (honest a.t.parties).erase i := (List.Nodup.mem_erase_iff (sort_nodup ..)).2 ⟨n₁, mem_honest.2 ⟨p₅, p₆⟩⟩
          cases v.symm.trans (other j mj).2.2.2.2.2
          exact ⟨j, mj, rfl⟩
      · rw [lookup_old' kinj fun k _ e => n (by cases e; rfl), pd]; exact pads_kept (m := y) h.seals ag (.inl n)
    · by_cases n : ∃ k ∈ honest a.t.parties, (a.rid, k) = (rid, j)
      · obtain ⟨k, mk, e⟩ := n
        cases e
        cases (lookup_new' inj mk).symm.trans c
        obtain ⟨n', -, r, -⟩ := s.at'.2.2.2.named
        exact ⟨rfl, a.t, n', r, ok, bt, (mem_honest.1 mk).1, o⟩
      · exact old rfl (by rwa [show b₃.failed = fd from rfl, lookup_old' inj fun k mk e => n ⟨k, mk, e⟩, fl] at c)
    · by_cases n : ∃ k ∈ honest a.t.parties, (a.rid, k) = c
      · obtain ⟨k, -, rfl⟩ := n; exact none' k
      · rwa [show b₃.failed = fd from rfl, lookup_old' inj fun k mk e => n ⟨k, mk, e⟩, fl] at v
    · refine (q₆ e).imp_right fun ⟨j, mj, n⟩ => ?_
      obtain ⟨p, e₁⟩ := based j mj
      obtain ⟨_, _, -, -, -, r₁, n₁, -⟩ := h.runs.base _ _ _ e₁
      cases rt.symm.trans r₁
      exact ⟨_, p, e₁, by simpa [n₁] using n, full j (mem_sdiff.2 (mem_honest.1 mj))⟩
end Both
end MoulinMajority.Sealed.OnBytes.Core
