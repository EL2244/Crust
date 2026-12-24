import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGive
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMarkA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf echoAt quickAt stepOf bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
/-- A live process that waits for a reply of its run holds the true state. -/
theorem ProcOk.waiting {c c' : Seat G} (ok : w.ProcOk i c c') (lv : c.proc.live) (wt : c.proc.waits) : ∃ o H, Follows i o c ∧ c.share = o.share ∧ w.Shifted o c' ∧
    w.At i o c.proc.th H ∧ w.Passed i o H ∧ w.Known o ∧ c.proc.past = H.map (·.1) ∧ w.Aged i c.proc.rid c.proc.age ∧ c.proc.memory = (w.A o H).2 ∧ w.Sent o H ∧
    c.proc.age = H.length + 1 ∧ c.proc.depth = H.length + 1 ∧ (H = [] → w.Spoke c.proc.th i (w.msg o H)) ∧ (H ≠ [] → w.B.Gave .view c.proc.th i) ∧
    i ∈ tagging c.proc.t (H.length + 1) ∧ (isBatch c.proc.t → i ∉ c.proc.t.holders → ¬ commits c.proc.memory) ∧
    (¬ isBatch c.proc.t → ¬ Writes c.proc.t i → H.length < 4) ∧ ∀ k, c.proc.quick k = none := by
  rcases ok.2.2.2.2.2 lv with ⟨e, -⟩ | ⟨o, H, p₀, p₆, p₇, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, q₃, q₄⟩ | ⟨bt, -, rd, -, -, b, spent, q₁, q₂, -⟩⟩
  · rw [e] at wt; cases wt
  · refine ⟨o, H, p₀, p₆, p₇, p₁, p₂, p₃, p₄, p₅, q₁, q₂, q₃, ?_, q₄⟩
    have := (q₂.stage p₁.2.2.1 p₁.mem).2.2.2.2.1
    rw [Proc.depth, q₁, if_pos this, p₄, List.length_map]
  · rw [p₀.1] at bt
    rcases H with _ | ⟨e, H⟩
    · exact (((sent_nil p₁.2.2.1 p₁.mem).stage p₁.2.2.1 p₁.mem).2.2.2.1 rd).elim
    rw [Both.A, run_batch bt] at rd q₁
    obtain ⟨-, -, -, -, -, c, _, _, _, _, u, -, u', -⟩ := OnBytes.Core.ready_stage (p₁.admits bt) ((sent_batch bt).1 (p₂ e H rfl).2.2.1) rd
    cases (congrArg (Option.map (armed w.g w.K o)) u).symm.trans q₁
    simp [Proc.waits, q₂, spend, armed, OnBytes.Core.armed, u'] at wt
theorem Inv.holds (h : w.Inv m) (t : Task G) (pt) : ((w.B.desk i).holds i W t pt).map (·.2) = ((w.S.desk i).holds i W t pt).map (·.2) := by
  have e (l : List (Bytes × Record G)) (k : Bytes) (key : KeyInfo) : ((l.lookup k).bind fun y => if y.1 = key then some (y.2.1, (⟨y.2.2, t.receivers⟩ : Ring G)) else none).map (·.2) =
      ((l.map fun y => (y.1, y.2.1, y.2.2.2)).lookup k).bind fun y => if y.1 = key then some ⟨y.2, t.receivers⟩ else none := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.map_cons, List.lookup_cons, List.lookup_cons]; split
      · simp only [Option.bind_some]; split_ifs <;> rfl
      · exact ih
  unfold Desk.holds
  cases W.shape pt t.committee (target t) with
  | none => rfl
  | some x =>
    simp only [Option.bind_some]
    by_cases c : x.1 = bare t
    swap; · rw [if_neg c, if_neg c]
    rw [if_pos c, if_pos c]
    cases keyIn t with
    | none => rfl
    | some key =>
      dsimp only; split_ifs
      swap; · rfl
      rw [e, e, h.stores.shadow i]
/-- The books take the new desk of i and say the word of the shadow. -/
theorem acts_desk {x y d} (r : rights w.g (((w.mendedDesk i).step i W x).via (w.B.mock i ⟨.keygen 0, []⟩ 0)) w.σ = .pure ((y, d), w.σ))
    (n : ∀ p z, x ≠ .inr (.give p z)) : acts w.g (giving i x) w.B w.σ = .pure ((y, { w.B with
      desk := update w.B.desk i d
      drawn := w.B.drawn ++ match x, y.word with | .inr (.start _ t s pt ab), .nonce u => [((i, u, bare t, pt), s, ab)] | _, _ => [] }), w.σ) := by
  unfold giving
  refine (acts_then _ (acts_get ..)).trans ?_
  refine (acts_then (a := (y, d)) (b' := w.B) (σ' := w.σ) _ (acts_lift _ ?_)).trans ?_
  swap; refine (acts_then _ (acts_set ..)).trans ?_; swap
  · rcases x with _ | _ | _ | _ | _
    exacts [r, r, r, (n _ _ rfl).elim, r]
  · obtain ⟨wd, _, _, _, _, _⟩ := y
    rcases x with _ | _ | _ | _ | _
    · simp only [List.append_nil]; exact acts_pure ..
    · cases wd <;> simp only [List.append_nil] <;> first | exact acts_pure .. | exact (acts_then _ (acts_modify ..)).trans (acts_pure ..)
    · simp only [List.append_nil]; exact acts_pure ..
    · exact (n _ _ rfl).elim
    · simp only [List.append_nil]; exact acts_pure ..
/-- Both desks of i change alike, and nothing else but the log. -/
theorem Inv.moved' (h : w.Inv m) {new} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new) {x} {y : Said G} {d d' : Desk G} (n : y.stored = none) (r : d.named = (w.S.desk i).named)
    (r' : d'.named = (w.B.desk i).named) (arm : d'.armed = d.armed ∧ ∀ r ∈ d.armed, r ∈ (w.S.desk i).armed ∨ x = .inl (.sign r))
    (old : ∀ q, ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') : let e : Event (layered W) := .step i run x y []
    Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i d⟩, { w.s with seen := new ++ w.s.seen }, { w.B with desk := update w.B.desk i d', drawn := w.B.drawn ++ [], log := w.B.log.add e },
      w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  have V := h.wider (dS := update w.S.desk i d) A tr (later_step (i := i) (run := run) w.S.log x y []) fun j => by rw [recs_same _ r]
  have := h.desks (d' := d') (dr := w.B.drawn) V (h.names_hashed V no) (h.stores_ext V (recs_same _ r) (recs_same _ r') (stored_step n))
    ⟨arm.1, fun r u => (arm.2 r u).elim (fun u => ((h.static.armed i).2 r u).ext V) fun e => ⟨run, y, [], e ▸ .head _⟩⟩ fun q => .inr (old q)
  rw [← h.static.log, List.append_nil]; exact this
theorem Inv.moved (h : w.Inv m) (A : w.s.seen.Apart) {x} {y : Said G} {d d' : Desk G} (n : y.stored = none) (r : d.named = (w.S.desk i).named)
    (r' : d'.named = (w.B.desk i).named) (arm : d'.armed = d.armed ∧ ∀ r ∈ d.armed, r ∈ (w.S.desk i).armed ∨ x = .inl (.sign r))
    (old : ∀ q, ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') : let e : Event (layered W) := .step i run x y []
    Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i d⟩, w.s, { w.B with desk := update w.B.desk i d', drawn := w.B.drawn ++ [], log := w.B.log.add e },
      w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told⟩ m := h.moved' (new := []) A ⟨nofun, nofun⟩ nofun n r r' arm old
end Both
open Both

/-! ## Commands, starts, copies and handed tags -/
theorem Both.Inv.less (h : w.Inv (m + 1)) : w.Inv m := h.mono (Nat.le_succ m)
theorem step_command (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (c) : w.Steps i run (.inl c) m := by
  intro A _ _
  cases c with
  | sign r =>
    exact ⟨_, _, _, _, _, w.fedX, w.opened, w.fedY, w.told, acts_desk (d := { w.mendedDesk i with armed := r :: (w.mendedDesk i).armed }) (rights_pure ..) (fun _ _ e => by cases e),
      h.less.moved (d := { w.S.desk i with armed := r :: (w.S.desk i).armed }) A.1 rfl rfl rfl
        ⟨congrArg (r :: ·) (h.static.armed i).1, fun r' u => (List.mem_cons.1 u).symm.imp_right fun e => by rw [e]⟩ fun q => ⟨q, rfl, rfl⟩⟩
  | _ => exact ⟨_, _, _, _, _, w.fedX, w.opened, w.fedY, w.told, acts_desk (d := w.mendedDesk i) (rights_pure ..) (fun _ _ e => by cases e),
      h.less.moved (d := w.S.desk i) A.1 rfl rfl rfl ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
theorem procs_none (h : w.Inv m) (hi : i ∉ G.corrupt) : (w.mendedDesk i).procs p = none ↔ (w.S.desk i).procs p = none := by
  rcases h.procs i hi p with ⟨u, v⟩ | ⟨_, _, u, v, -⟩ <;> simp [u, v]
theorem step_copy (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (p') : w.Steps i run (.inr (.copy p p')) m := by
  intro A _ _
  refine ⟨_, _, _, _, _, w.fedX, w.opened, w.fedY, w.told, acts_desk (rights_pure ..) (fun _ _ e => by cases e), h.less.moved
    (d := if (w.S.desk i).procs p' = none then { w.S.desk i with procs := update (w.S.desk i).procs p' ((w.S.desk i).procs p) } else w.S.desk i) A.1 rfl ?_ ?_ ?_ fun q => ?_⟩
  all_goals simp only [procs_none h hi]; split_ifs
  any_goals rfl
  · exact ⟨(h.static.armed i).1, fun _ => .inl⟩
  · exact ⟨(h.static.armed i).1, fun _ => .inl⟩
  · by_cases c : q = p'
    · subst c; exact ⟨p, by simp, by simp⟩
    · exact ⟨q, by simp [c], by simp [c]⟩
  · exact ⟨q, rfl, rfl⟩
theorem mates_ne {t : Task G} {j} (h : j ∈ mates i t) : j ≠ i := by
  cases t with
  | batch => cases h
  | keygen => exact (mem_erase.1 h).1
  | reshare =>
    unfold mates at h; dsimp only at h; split_ifs at h with c
    exacts [(mem_erase.1 h).1, fun e => c (e ▸ h)]
/-- The ciphertext from a partner in a name was handed to the party. -/
theorem Tied.took {g : Fix G} {l n κ} {o : Origin G} {v H j} (h : Tied W g l n κ o v H) (mj : j ∈ mates o.x.i o.t) : ∀ h' ∈ o.ring j, ∃ (c : Handed G) (v : _), (.inr (.inr (.inl c)), v) ∈ l ∧ c j = h'.from j o.x.i := by
  induction h with
  | batch _ _ b => rw [Both.mates_batch (isBatch_iff.trans b)] at mj; cases mj
  | key _ _ cts sent _ _ _ _ _ a _ e =>
    intro h' u
    refine ⟨_, _, a, ?_⟩
    rw [e, ringAfter_mem' mj] at u; dsimp only at u
    cases u
    rcases lt_trichotomy o.x.i j with c | c | c
    · simp [only, mj, Handle.from, c, c.le.not_gt]
    · exact (mates_ne mj c.symm).elim
    · simp [only, mj, Handle.from, c, c.le.not_gt]
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
theorem lefts_sends {g : Fix G} (u) (t : Party G → Deal G) (l : List (Party G)) (s : Mid G) : ∃ E, lefts g i (l.mapM fun j => wish (.send u (t j) j)) s =
    (l.map fun j => extraAt g (.sent i u (t j) j), { s with sends := (l.map fun j => ((i, u, t j, j), extraAt g (.sent i u (t j) j))).reverse ++ s.sends, early := E }) ∧
    (E = false → s.early = false ∧ ∀ j ∈ l, j ∉ G.corrupt → s.sends.lookup (i, u, t j, j) = none → extraAt g (.sent i u (t j) j) ∉ s.took) := by
  induction l generalizing s with
  | nil => exact ⟨s.early, rfl, fun e => ⟨e, nofun⟩⟩
  | cons a l ih =>
    obtain ⟨E, e, f⟩ := ih (s.sentBy g i u (t a) a)
    refine ⟨E, ?_, fun c => ?_⟩
    · simp only [lefts, List.mapM_cons, runs_bind, runs_pure] at e ⊢
      rw [show runs g true true true true i (wish (.send u (t a) a)) s = (extraAt g (.sent i u (t a) a), s.sentBy g i u (t a) a) from runs_wish .., e]; simp [Mid.sentBy]
    · obtain ⟨f₁, f₂⟩ := f c
      simp only [Mid.sentBy, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and, Option.isNone_iff_eq_none] at f₁ f₂
      refine ⟨f₁.1, fun j mj hj n => ?_⟩
      by_cases k : j = a
      · subst k; exact f₁.2 hj n
      · exact f₂ j ((List.mem_cons.1 mj).resolve_left k) hj ((OnBytes.Core.lookup_ne fun e => k (congrArg (·.2.2.2) e)).trans n)
theorem some_of_mem {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a c} (h : (a, c) ∈ L) : (L.lookup a).isSome :=
  List.lookup_isSome_iff.2 ⟨_, h, by simp⟩
theorem zip_lookup {A C : Type} [BEq A] [LawfulBEq A] (f : A → C) {l : List A} {a} (h : a ∈ l) : (l.zip (l.map f)).lookup a = some (f a) := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases c : a = b
    · subst c; exact OnBytes.Core.lookup_at
    · exact (OnBytes.Core.lookup_ne c).trans (ih ((List.mem_cons.1 h).resolve_left c))
/-- The hashes of the committees of a task in the log, and the test on them. -/
abbrev cohorts (g : Fix G) (t : Task G) (ab : Bytes × Bytes) : Seen G :=
  [(.inr (.inr (.inr (ab.2, target t))), widened (extraAt g (.base (.cohort ab.2 (target t))))), (.inr (.inr (.inr (ab.1, t.committee))), widened (extraAt g (.base (.cohort ab.1 t.committee))))]
def Admitted (g : Fix G) (t : Task G) (ab : Bytes × Bytes) (pt : List Bytes) : Prop := (pt.getD 3 []).drop 2 = List.ofFn (extraAt g (.base (.cohort ab.1 t.committee)) : Rear) ∧
  if t matches .reshare .. then pt.getD 1 [] = [3] ∧ (pt.getD 6 []).drop 2 = List.ofFn (extraAt g (.base (.cohort ab.2 (target t))) : Rear) else pt.getD 1 [] ≠ [3]
theorem Admitted.lists {g : Fix G} {t ab pt} {l : Seen G} (h : Admitted g t ab pt) (m : cohorts g t ab ⊆ l) : l.Lists t pt ab :=
  ⟨⟨_, m (.tail _ (.head _)), h.1⟩, fun r => ⟨_, m (.head _), by have := h.2; cases t <;> first | exact this.2 | cases r⟩⟩
theorem left_admits {g : Fix G} (t ab pt) (s : Mid G) : lefts g i (ChosenMoves.admits t ab pt) s = (decide (Admitted g t ab pt), { s with seen := cohorts g t ab ++ s.seen }) := by
  simp only [ChosenMoves.admits, lefts, runs_bind, runs_wish, does_cohort, runs_pure]; exact Prod.ext (decide_eq_decide.2 (by cases t <;> exact Iff.rfl)) rfl
theorem right_admits {g : Fix G} {b : Books W} (t ab pt d n σ) : rights g ((ChosenMoves.admits t ab pt).via (b.mock i d n)) σ = .pure (decide (Admitted g t ab pt), σ) := by
  simp only [ChosenMoves.admits, Common.via_bind]
  exact (rights_then _ ((rights_then _ (rights_extra ..)).trans (rights_pure ..))).trans ((rights_then _ ((rights_then _ (rights_extra ..)).trans (rights_pure ..))).trans
    ((rights_pure ..).trans (congrArg (fun v => PMF.pure (v, σ)) (decide_eq_decide.2 (by cases t <;> exact Iff.rfl)))))
theorem step_start (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (t s pt ab) : w.Steps i run (.inr (.start p t s pt ab)) m := by
  have hh := h.holds (i := i) t pt
  have idle (l : w.left i (.inr (.start p t s pt ab)) = (({}, w.S.desk i), w.s))
      (r : (w.mendedDesk i).step i W (.inr (.start p t s pt ab)) = pure ({}, w.mendedDesk i)) : w.Steps i run (.inr (.start p t s pt ab)) m := by
    intro A _ _
    simp only [seats, l] at A ⊢
    exact ⟨_, _, _, _, _, w.fedX, w.opened, w.fedY, w.told, acts_desk (d := w.mendedDesk i) (by rw [r]; exact rights_pure ..) (fun _ _ e => by cases e),
      h.less.moved A.1 rfl rfl rfl ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
  have eB : (w.mendedDesk i).holds i W t pt = (w.B.desk i).holds i W t pt := rfl
  rcases e : (w.S.desk i).holds i W t pt with _ | y <;> rw [e] at hh
  · exact idle (by simp only [left, Desk.step, e]; rfl) (by simp only [Desk.step, eB, Option.map_eq_none_iff.1 hh])
  obtain ⟨y', e', ey⟩ := Option.map_eq_some_iff.1 hh
  by_cases c : (w.S.desk i).procs p = none ∧ t.Ok ∧ i ∈ everyone t
  swap
  · exact idle (by simp only [left, Desk.step, e, if_neg c]; rfl)
      (by simp only [Desk.step, eB, e', if_neg fun u : _ ∧ _ => c ⟨(procs_none h hi).1 u.1, u.2⟩])
  by_cases ad : Admitted w.g t ab pt
  swap
  · have lf : w.left i (.inr (.start p t s pt ab)) = (({}, w.S.desk i), { w.s with seen := cohorts w.g t ab ++ w.s.seen }) := by
      simp only [left, Desk.step, e, if_pos c, lefts, runs_bind, show runs w.g true true true true i (ChosenMoves.admits t ab pt) w.s = _ from left_admits .., decide_eq_false ad]; rfl
    intro A _ _
    simp only [seats, lf] at A ⊢
    refine ⟨_, _, _, _, _, w.fedX, w.opened, w.fedY, w.told, acts_desk (d := w.mendedDesk i) ?_ (fun _ _ e => by cases e),
      h.less.moved' A.1 ⟨fun x mx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at mx; rcases mx with rfl | rfl <;> rfl, nofun⟩ (by simp) rfl rfl rfl
        ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
    simp only [Desk.step, eB, e', if_pos (And.intro ((procs_none h hi).2 c.1) c.2), Common.via_bind]
    rw [rights_then _ (right_admits ..), decide_eq_false ad]; exact rights_pure ..
  let dl (j : Party G) : Deal G := ⟨bare t, pt, W.keyIn (listing t ab j) j⟩
  let u := cellAt w.g (.nonce i s); let l := ChosenMoves.placed t (mates i t); let ct (j : Party G) := extraAt w.g (.sent i s (dl j) j)
  let a (x : Vals) : Seat G := ⟨{ t := t, source := s, nonce := u, parts := pt }, y.2, x, fun j => ((l.zip (l.map ct)).lookup j).getD 0, ab⟩
  let put (d : Desk G) (c : Option (Seat G)) : Desk G := { d with procs := update d.procs p c }
  obtain ⟨E, L, fE⟩ := lefts_sends (g := w.g) (i := i) s dl l { w.s with seen := (.inr (.inl (i, s)), u) :: (cohorts w.g t ab ++ w.s.seen) }
  let new := (l.map fun j => ((i, s, dl j, j), ct j)).reverse
  let N : Notes G := { notes w.s with seen := (.inr (.inl (i, s)), u) :: (cohorts w.g t ab ++ w.s.seen), sends := new ++ w.s.sends, early := E }
  let sd : Said G := { word := .nonce u, cts := (l.zip (l.map ct)).map fun x => (W.sealed (listing t ab x.1) x.1 x.2).1, trusts := if i ∈ t.parties then none else (W.shape pt t.committee (target t)).bind fun x => (keyIn t).map (x.2, ·) }
  have lf : w.left i (.inr (.start p t s pt ab)) = ((sd, put (w.S.desk i) (some (a y.1))), noted w.s N) := by
    simp only [left, Desk.step, e, if_pos c, lefts, runs_bind, show runs w.g true true true true i (ChosenMoves.admits t ab pt) w.s = _ from left_admits .., decide_eq_true ad,
      not_true, if_false] at L ⊢
    rw [show runs w.g true true true true i (wish (.old y.2 (.nonce s))) { w.s with seen := cohorts w.g t ab ++ w.s.seen } =
      (u, { w.s with seen := (.inr (.inl (i, s)), u) :: (cohorts w.g t ab ++ w.s.seen) }) from runs_wish ..]
    erw [L]; rfl
  intro A _ _
  simp only [seats, lf] at A ⊢
  refine ⟨_, _, _, _, _, w.fedX, w.opened, w.fedY, w.told, acts_desk (d := put (w.mendedDesk i) (some (a y'.1))) ?_ (fun _ _ e => by cases e), ?_⟩
  · simp only [Desk.step, eB, e', if_pos (And.intro ((procs_none h hi).2 c.1) c.2), Common.via_bind]
    rw [rights_then _ (right_admits ..), decide_eq_true ad, if_neg (not_not.2 rfl), Common.via_bind]
    refine (rights_then _ ((rights_then _ (rights_cell ..)).trans (rights_pure ..))).trans ?_
    rw [Common.via_bind]
    have : (l.mapM fun j => wish (.send s (dl j) j)).via (w.B.mock i ⟨.keygen 0, []⟩ 0) = l.mapM fun j => extra (.sent i s (dl j) j) := by
      generalize l = o; induction o with
      | nil => rfl
      | cons j o ih => simp only [List.mapM_cons, Common.via_bind, ih]; rfl
    erw [this]; rw [rights_then _ (rights_mapM (v := ct) l fun j _ => rights_extra (.sent i s (dl j) j) _), ey]; exact rights_pure ..
  have mn {x} (mx : x ∈ new) : ∃ j ∈ mates i t, x = ((i, s, dl j, j), ct j) :=
    let ⟨j, mj, ej⟩ := List.mem_map.1 (List.mem_reverse.1 mx); ⟨j, mem_placed.1 mj, ej.symm⟩
  have nm {j} (mj : j ∈ mates i t) : ((i, s, dl j, j), ct j) ∈ new := List.mem_reverse.2 (List.mem_map.2 ⟨j, mem_placed.2 mj, rfl⟩)
  let ev : Event (layered W) := .step i run (.inr (.start p t s pt ab)) sd []
  let dS := update w.S.desk i (put (w.S.desk i) none); let dB := update w.B.desk i (put (w.mendedDesk i) none); let dr := w.B.drawn ++ [((i, u, bare t, pt), s, ab)]
  have abt : N.seen.Lists t pt ab := ad.lists fun _ m => .tail _ (List.mem_append_left _ m)
  have V : w.Wider N (w.S.log.add ev) dS := ⟨fun _ u => .tail _ (List.mem_append_right _ u), List.subset_append_right .., fun _ _ => id, fun _ => id, fun _ _ _ => id, later_step ..,
    fun j => (recs_same (d' := put (w.S.desk i) none) w.S.desk rfl j).symm ▸ List.prefix_refl _, A.1, fun x mx => (List.mem_cons.1 mx).elim (fun e => by rw [e]; rfl) fun mx =>
      (List.mem_append.1 mx).elim (fun mx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at mx; rcases mx with rfl | rfl <;> rfl) (h.static.seen.1 x),
    fun x mx => (List.mem_append.1 mx).elim (fun mx => by obtain ⟨j, -, rfl⟩ := mn mx; rfl) (h.static.seen.2 x)⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, ar, al, a₀, tl⟩ := h.names
  have nms : (w.ext N (w.S.log.add ev) dS dB dr).Names := by
    refine ⟨a₁, a₂, fun j x t' pt' src ab' f => ?_, fun x mx => ?_, fun c v mc => a₅ c v (by simpa [N] using (show _ ∈ N.seen from mc)), fun x mx => (a₆ x mx).mono V.seen,
      fun x mx => let ⟨i, j, o, a, b⟩ := a₇ x mx; ⟨i, j, o, a.ext V, b⟩, fun x mx => let ⟨i, j, o, a, b, c, d, e⟩ := a₈ x mx; ⟨i, j, o, a.ext V, b, c, d, hint_ext V e⟩,
      fun x mx => ?_, fun x mx => let ⟨t, n, a, b⟩ := ar x mx; ⟨t, n, V.seen a, b⟩, fun x mx => let ⟨i, j, o, th, H, a, b, c, d, e⟩ := al x mx; ⟨i, j, o, th, H, a.ext V, b, c, d, e.ext V⟩,
      fun x mx => (a₀ x mx).imp_left fun ⟨t, n, a⟩ => ⟨t, n, V.seen a⟩, tl⟩
    · have f' : (w.B.drawn ++ [((i, u, bare t, pt), s, ab)]).lookup (j, x, t', pt') = some (src, ab') := f
      rw [List.lookup_append] at f'
      rcases Option.or_eq_some_iff.1 f' with f' | ⟨-, f'⟩
      · refine ⟨V.seen (a₃ _ _ _ _ _ _ f').1, fun k mk => ⟨((a₃ _ _ _ _ _ _ f').2 k mk).1.mono V.seen, ?_⟩⟩
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 ((a₃ _ _ _ _ _ _ f').2 k mk).2
        exact some_of_mem (V.sends (OnBytes.Core.lookup_mem ez))
      · cases List.mem_singleton.1 (OnBytes.Core.lookup_mem f')
        exact ⟨.head _, fun k mk => ⟨Seen.Lists.bare.2 abt, some_of_mem (List.mem_append_left _ (by rw [listing_bare]; exact nm (mates_bare i t ▸ mk)))⟩⟩
    · rcases List.mem_append.1 mx with mx | mx
      · obtain ⟨j, mj, rfl⟩ := mn mx
        exact ⟨(mates_bare i t).symm ▸ mj, u, .head _, some_of_mem (List.mem_append_right _ (.head _)), ab, Seen.Lists.bare.2 abt, congrArg (W.keyIn · j) (listing_bare t ab j).symm⟩
      · obtain ⟨b₁, z, b₂, b₃, z', b₄, b₅⟩ := a₄ x mx
        obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 b₃
        exact ⟨b₁, z, V.seen b₂, some_of_mem (List.mem_append_left _ (OnBytes.Core.lookup_mem eq)), z', b₄.mono V.seen, b₅⟩
    · obtain ⟨i', j, o, b₁, b₂, b₃, b₄, b₅⟩ := a₉ x mx
      refine ⟨i', j, o, b₁.ext V, b₂, b₃, b₄, fun f ⟨t', n, r, k⟩ => b₅ (fE f).1 ?_⟩
      obtain ⟨n₀, -, -, r₀, -⟩ := b₁.named
      obtain ⟨rfl, rfl⟩ := Hashed.rid.inj (V.apart.eq (V.seen r₀) r)
      by_cases mj : j ∈ mates i' o.t
      swap; · exact ⟨_, _, r₀, .inl mj⟩
      obtain ⟨h', c', z, s₁, ky, s₂⟩ := k.resolve_left (not_not.2 mj)
      have s₃ : ((j, z, ⟨bare o.t, n₀.parts, ky⟩, i'), h'.from j i') ∈ w.s.sends := by
        refine (List.mem_append.1 s₂).elim (fun q => ?_) id
        obtain ⟨k₁, mk, ek⟩ := mn q
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj ek
        rcases q' : w.s.sends.lookup (i, s, dl k₁, k₁) with _ | c₀
        · obtain ⟨rfl, hon, -, -, ⟨_, -, td⟩, -⟩ := b₁
          obtain ⟨c₁, v₁, m₁, e₃⟩ := td.took mj h' c'
          exact ((fE f).2 k₁ (mem_placed.2 mk) ((show o.x.i = k₁ from congrArg (·.2.2.2) e₁) ▸ hon) q' (by rw [← show h'.from j o.x.i = extraAt w.g (.sent i s (dl k₁) k₁) from e₂, ← e₃]; exact a₅ _ _ m₁ j)).elim
        · have m₀ := OnBytes.Core.lookup_mem q'
          rw [e₁, e₂, show ct k₁ = c₀ from (h.static.seen.2 _ m₀).symm]; exact m₀
      obtain ⟨-, z', s₄, -⟩ := a₄ _ s₃
      have := (V.true.1 _ s₁).trans (V.true.1 _ (V.seen s₄)).symm
      exact ⟨_, _, r₀, .inr ⟨h', c', z, (show n₀ j = z' from this) ▸ s₄, ky, s₃⟩⟩
  have I := h.less.desks (d' := put (w.mendedDesk i) none) (dr := dr) V nms (h.stores_ext V (recs_same _ rfl) (recs_same _ rfl) (stored_step rfl))
    ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => by
      by_cases c : q = p
      · subst c; exact .inl ⟨update_self .., update_self ..⟩
      · exact .inr ⟨q, update_of_ne c .., update_of_ne c ..⟩
  have := I.seat (p := p) A.1 hi (a := a y.1) (a' := a y'.1) ⟨⟨rfl, rfl, rfl, ⟨.inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, c.2.1, c.2.2, .head _,
    trivial, fun _ => .inl ⟨rfl, holds_ext V e, fun _ => abt, fun j mj => by
      show ((i, s, dl j, j), ((l.zip (l.map ct)).lookup j).getD 0) ∈ new ++ w.s.sends
      rw [zip_lookup ct (mem_placed.2 mj)]; exact List.mem_append_left _ (nm mj)⟩⟩ (.dead fun u => u.2 rfl)
  simp only [seated, Both.ext, dS, dB, put, update_self, update_idem] at this
  rw [← h.static.log]; exact this
theorem take_old {c : Seat G} (b : isBatch c.proc.t) (armed x) : c.take i W armed (.layer x) = Option.map (fun y => (y.1, { c with proc := y.2 }, none)) <$>
    old c.ring (c.proc.take i (formOf W) ((keyIn c.proc.t).toList.map (i, ·, c.share)) armed x) := if_pos (isBatch_iff.symm.trans b)
theorem step_handed (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (marks) :
    w.Steps i run (.inr (.give p (.layer (.handed marks)))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ isBatch a.proc.t ∧ a.proc.live ∧ a.proc.waits ∧ 2 ≤ a.proc.depth
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sh := ok.1.mended (i := i) w.B
    obtain ⟨e₁, e₂, -⟩ := sh.public
    have lv : (w.B.mended i a').proc.live = a.proc.live := by rw [sh.2.2.1]
    have et : (w.B.mended i a').proc.t = a.proc.t := by rw [sh.2.2.1]
    have no {c : Seat G} (n : ¬ (isBatch c.proc.t ∧ c.proc.live ∧ c.proc.waits ∧ 2 ≤ c.proc.depth)) :
        c.take i W (w.S.desk i).armed (.layer (.handed marks)) = pure none := by
      by_cases b : isBatch c.proc.t
      swap; · exact if_neg fun u => b (isBatch_iff.trans u)
      have {l} : c.proc.take i (formOf W) l (w.S.desk i).armed (.handed marks) = pure none := by
        by_cases u : c.proc.live
        exacts [(if_neg (not_not.2 u)).trans (if_neg fun v => n ⟨b, u, v⟩), if_pos u]
      rw [take_old b, this]; rfl
    refine ⟨[], ?_, ⟨nofun, nofun⟩, fun _ _ => List.not_mem_nil, fun _ => ?_⟩
    · rw [no fun n => go ⟨a, hl, n⟩]; rfl
    · dsimp only; rw [no (by rw [lv, et, e₁, e₂]; exact fun n => go ⟨a, hl, n⟩)]; exact rights_pure ..
  obtain ⟨a, hl, bt, lv, wt, dp⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  have er := sh.1
  obtain ⟨μ, κ, e⟩ : ∃ μ κ, (w.B.mended i a').proc = { a.proc with memory := μ, quick := κ } := ⟨_, _, sh.2.2.1⟩
  let l := others (taggers a.proc.t a.proc.depth) i
  let f (j : Party G) : Bool := (does w.g true true true true i (.old a.ring (.expects a.proc.th j (marks j))) w.s).1
  let wd : Word G := ((l.zip (l.map f)).find? (!·.2)).elim .nothing (.complaint ·.1)
  let b : Seat G := { a with proc.live := false }; let b' : Seat G := { w.B.mended i a' with proc.live := false }
  have dd : b'.proc.depth = b.proc.depth := e₁
  refine steps_some (wd := wd) (b := b) (y := none) (s' := w.s) h hl hr ?_ fun A _ _ => ⟨wd, b', none,
    w.booked i p (aged (w.B.mended i a') b'), w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp only [take_old bt, Proc.take, lv, wt, dp, not_true, if_false, and_self, if_true, Proc.handed, lefts, runs_map, old_bind, old_mapM, old_want, runs_bind]
    rw [runs_mapM (f := fun j => old a.ring (want (.expects a.proc.th j (marks j)))) (v := f) _ fun j _ => (runs_wish w.g true true true true i w.s (.old a.ring (.expects a.proc.th j (marks j)))).trans (Prod.ext rfl (by rw [does_expects]))]; rfl
  · obtain ⟨o, H, fl, -, -, at', -, -, -, -, -, -, -, dH, -, gave, -⟩ := ok.waiting lv wt
    obtain ⟨o₁, H₁, a₁, -, -, -, -, -, fm⟩ := h.gave_at A.1 at' (gave fun c => by rw [dH, c] at dp; cases dp with | step u => cases u)
    obtain ⟨rfl, -⟩ := a₁.same A.1 h.static.seen at'
    rw [← fl.1, ← fl.2.2, ← dH, tagging_batch bt] at fm
    have lv' : (w.B.mended i a').proc.live = true := by rw [e]; exact lv
    have et : (w.B.mended i a').proc.t = a.proc.t := by rw [e]
    have eth : (w.B.mended i a').proc.th = a.proc.th := by rw [e]
    have bt' : isBatch (w.B.mended i a').proc.t := by rw [e]; exact bt
    simp only [take_old bt', Proc.take, lv', e₁, e₂, wt, dp, not_true, if_false, and_self, if_true, Proc.handed, er, et, eth, old_bind, old_mapM]
    have r : rights w.g ((l.mapM fun j => old a.ring (want (.expects a.proc.th j (marks j)))).via (w.B.mock i ⟨.keygen 0, []⟩ 0)) w.σ = .pure (l.map f, w.σ) := by
      rw [show (l.mapM fun j => old a.ring (want (.expects a.proc.th j (marks j)))).via (w.B.mock i ⟨.keygen 0, []⟩ 0) =
          l.mapM fun j => w.B.mock i ⟨.keygen 0, []⟩ 0 (.old a.ring (.expects a.proc.th j (marks j))) by
        generalize l = o; induction o with
        | nil => rfl
        | cons j o ih =>
          simp only [List.mapM_cons, Common.via_bind, ih]
          exact congrArg₂ (· >>= ·) (bind_pure (w.B.mock i ⟨.keygen 0, []⟩ 0 (.old a.ring (.expects a.proc.th j (marks j))))) rfl]
      refine rights_mapM _ fun j mj => ?_
      have mj' : j ∈ (taggers a.proc.t a.proc.depth).erase i := (mem_sort _).1 mj
      simp only [f, does_expects, Books.mock, markAt_eq, fm, h.met]
      split_ifs with c
      · refine (rights_map _ (rights_mark h.static.shown ..)).trans (congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 ?_))
        have := c.imp_left (not_not_intro); simp only [Option.mem_def, Option.some.injEq, exists_eq_left', mj']; tauto
      · refine (rights_pure ..).trans (congrArg (fun b => PMF.pure (b, _)) (decide_eq_false fun u => u.1 (.inr ⟨trivial, by tauto⟩)).symm)
    rw [Hop.via_map, Common.via_bind]
    simp only [mockFor, told']
    rw [show (fun j => old a.ring (want (.expects (w.B.mended i a').proc.th j (marks j)))) = fun j => old a.ring (want (.expects a.proc.th j (marks j))) by rw [eth]]
    refine (rights_map (a := some (wd, { (w.B.mended i a').proc with live := false })) (σ' := w.σ) _ ((rights_then _ r).trans ?_)).trans ?_
    · simp only [Proc.drop, old_pure]; exact rights_pure ..
    · simp only [b', er, Option.map_some]
  · simp only [stamp, dd, b', b]; rw [e]
  · cases wd <;> exact acts_pure ..
  · obtain ⟨V, I⟩ := h.less.grow_hashed (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.layer (.handed marks)))) (y := spoke' i wd a b none)
      A.1 ⟨nofun, nofun⟩ nofun rfl
    have ok' := ok.ext (dB := update w.B.desk i (Both.placed (w.mendedDesk i) p none)) (dr := w.B.drawn) V
    have := I.seat (p := p) A.1 hi (a := aged a b) (a' := aged (w.B.mended i a') b')
      ⟨⟨sh.1, sh.2.1, by simp only [aged, dd, b', b]; rw [e], sh.2.2.2⟩, ok.2.1, ok.2.2.1, ok'.2.2.2.1, ok'.2.2.2.2.1, nofun⟩ (.dead fun u => by cases u.1)
    rwa [seated_grown h.static.log] at this
theorem take_pass (c : Seat G) (armed) : c.take i W armed (.layer .pass) = pure none := by
  by_cases b : isBatch c.proc.t
  · rw [take_old b]; unfold Proc.take; split_ifs <;> rfl
  · exact if_neg fun u => b (isBatch_iff.trans u)
theorem take_drop (c : Seat G) (armed) : c.take i W armed (.layer .drop) =
    pure (if c.proc.live ∧ (c.proc.depth = 0 ∨ c.proc.waits) then some (.nothing, { c with proc.live := false }, none) else none) := by
  by_cases b : isBatch c.proc.t
  · rw [take_old b]; unfold Proc.take; dsimp only
    by_cases lv : c.proc.live
    · by_cases u : c.proc.depth = 0 ∨ c.proc.waits
      · rw [if_neg (not_not.2 lv), if_pos u, if_pos ⟨lv, u⟩]; rfl
      · rw [if_neg (not_not.2 lv), if_neg u, if_neg fun v => u v.2]; rfl
    · rw [if_pos lv, if_neg fun v => lv v.1]; rfl
  · refine (if_neg fun u => b (isBatch_iff.trans u)).trans ?_
    dsimp only; split_ifs <;> rfl
theorem step_pass (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p (.layer .pass))) m :=
  Both.steps_none h (Nat.le_succ m) hi fun a a' _ _ _ => ⟨[], by rw [take_pass]; rfl, ⟨nofun, nofun⟩, fun _ _ => List.not_mem_nil, fun _ => by
    dsimp only; rw [take_pass]; exact rights_pure ..⟩
theorem step_drop (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p (.layer .drop))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits)
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sh := ok.1.mended (i := i) w.B
    obtain ⟨e₁, e₂, -⟩ := sh.public
    have lv : (w.B.mended i a').proc.live = a.proc.live := by rw [sh.2.2.1]
    refine ⟨[], ?_, ⟨nofun, nofun⟩, fun _ _ => List.not_mem_nil, fun _ => ?_⟩
    · rw [take_drop, if_neg fun n => go ⟨a, hl, n⟩]; rfl
    · dsimp only; rw [take_drop, if_neg (by rw [lv, e₁, e₂]; exact fun n => go ⟨a, hl, n⟩)]; exact rights_pure ..
  obtain ⟨a, hl, lv, wt⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  obtain ⟨μ, q, e⟩ : ∃ μ q, (w.B.mended i a').proc = { a.proc with memory := μ, quick := q } := ⟨_, _, sh.2.2.1⟩
  let b : Seat G := { a with proc.live := false }; let b' : Seat G := { w.B.mended i a' with proc.live := false }
  have dd : b'.proc.depth = b.proc.depth := e₁
  refine steps_some (wd := .nothing) (b := b) (y := none) (s' := w.s) h hl hr ?_ fun A _ _ => ⟨.nothing, b', none,
    w.booked i p (aged (w.B.mended i a') b'), w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, ⟨rfl, rfl⟩, acts_pure .., ?_⟩
  · rw [take_drop, if_pos ⟨lv, wt⟩]; rfl
  · have lv' : (w.B.mended i a').proc.live = true := by rw [e]; exact lv
    rw [take_drop, if_pos ⟨lv', by rw [e₁, e₂]; exact wt⟩]; exact rights_pure ..
  · simp only [stamp, dd, b', b]; rw [e]
  · obtain ⟨V, I⟩ := h.less.grow_hashed (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.layer .drop))) (y := spoke' i .nothing a b none)
      A.1 ⟨nofun, nofun⟩ nofun rfl
    have ok' := ok.ext (dB := update w.B.desk i (Both.placed (w.mendedDesk i) p none)) (dr := w.B.drawn) V
    have := I.seat (p := p) A.1 hi (a := aged a b) (a' := aged (w.B.mended i a') b')
      ⟨⟨sh.1, sh.2.1, by simp only [aged, dd, b', b]; rw [e], sh.2.2.2⟩, ok.2.1, ok.2.2.1, ok'.2.2.2.1, ok'.2.2.2.2.1, nofun⟩ (.dead fun u => by cases u.1)
    rwa [seated_grown h.static.log] at this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
