import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGive
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMarkA
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lockAt answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
/-- A live process that waits for a reply of its run holds the true state. -/
theorem ProcOk.waiting {c c' : Seat G} (ok : w.ProcOk i c c') (lv : c.proc.live) (wt : c.proc.waits) : ∃ o H, Follows i o c ∧ c.share = o.share ∧ w.Shifted o c' ∧
    w.At i o c.proc.th H ∧ w.Passed i o H ∧ w.Known o ∧ c.proc.past = H.map (·.1) ∧ w.Aged i c.proc.rid c.proc.age ∧ c.proc.memory = (w.A o H).2 ∧ w.Sent o H ∧
    c.proc.age = H.length + 1 ∧ c.proc.depth = H.length + 1 ∧ (H = [] → w.Spoke c.proc.th i (w.msg o H)) ∧ (H ≠ [] → w.B.Gave .view c.proc.th i) ∧
    i ∈ tagging c.proc.t (H.length + 1) ∧ (isBatch c.proc.t → i ∉ c.proc.t.signers → ¬ commits c.proc.memory) ∧
    (¬ isBatch c.proc.t → ¬ Writes c.proc.t i → H.length < 4) := by
  rcases ok.2.2.2.2.2 lv with ⟨e, -⟩ | ⟨o, H, p₀, p₆, p₇, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, q₃, q₄⟩ | ⟨bt, -, rd, -, b, spent, q₁, q₂, -⟩⟩
  · rw [e] at wt; cases wt
  · refine ⟨o, H, p₀, p₆, p₇, p₁, p₂, p₃, p₄, p₅, q₁, q₂, q₃, ?_, q₄⟩
    have := (q₂.stage p₁.2.2.1 p₁.mem).2.2.2.2.1
    rw [Proc.depth, q₁, if_pos this, p₄, List.length_map]
  · rw [p₀.1] at bt
    rcases H with _ | ⟨e, H⟩
    · exact (((sent_nil p₁.2.2.1 p₁.mem).stage p₁.2.2.1 p₁.mem).2.2.2.1 rd).elim
    rw [Both.A, run_batch bt] at rd q₁
    obtain ⟨-, -, -, -, -, c, _, _, _, _, u, -, u', -⟩ := OnBytes.Core.ready_stage (p₁.admits bt) ((sent_batch bt).1 (p₂ e H rfl).2.2.1) rd
    cases u.symm.trans q₁
    simp [Proc.waits, q₂, spend, u'] at wt
theorem Inv.holds (h : w.Inv m) (t : Task G) (pt) : ((w.B.desk i).holds W i t pt).map (·.2) = ((w.S.desk i).holds W i t pt).map (·.2) := by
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
theorem acts_desk {x y d c} (r : mocks w.g w.B i ((w.mendedDesk i).step W i x) w.B.chest w.σ = .pure (((y, d), c), w.σ))
    (n : ∀ p z, x ≠ .inr (.give p z)) : acts w.g (giving i x) w.B w.σ = .pure ((y, { w.B with desk := update w.B.desk i d, chest := c }), w.σ) := by
  unfold giving
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r)).trans ((acts_then _ (acts_set ..)).trans ?_))
  rcases x with _ | _ | _ | _ | _
  exacts [acts_pure .., acts_pure .., acts_pure .., (n _ _ rfl).elim, acts_pure ..]
/-- Both desks of i change alike, and nothing else but the log. -/
theorem Inv.moved' (h : w.Inv m) {new} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inl c), v) ∉ new) {x} {y : Said G} {d d' : Desk G} (n : y.stored = none) (r : d.named = (w.S.desk i).named)
    (r' : d'.named = (w.B.desk i).named) (arm : d'.armed = d.armed ∧ ∀ r ∈ d.armed, r ∈ (w.S.desk i).armed ∨ x = .inl (.sign r))
    (old : ∀ q, ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') : let e : Event (layered W) := .step i run x y []
    Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i d⟩, { w.s with seen := new ++ w.s.seen },
      { w.B with desk := update w.B.desk i d', chest := { w.s.toChest with seen := new ++ w.s.seen }, log := w.B.log.add e }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.K⟩ m := by
  have V := h.wider (dS := update w.S.desk i d) A tr (later_step (i := i) (run := run) w.S.log x y []) (fun j => by rw [recs_same _ r]) no
  have := h.desks (d' := d') V (h.names_hashed V) (h.stores_ext V (recs_same _ r) (recs_same _ r') (none_step n))
    ⟨arm.1, fun r u => (arm.2 r u).elim (fun u => ((h.static.armed i).2 r u).ext V) fun e => ⟨run, y, [], e ▸ .head _⟩⟩ fun q => .inr (old q)
  rw [← h.static.log]; exact this
theorem Inv.moved (h : w.Inv m) (A : w.s.seen.Apart) {x} {y : Said G} {d d' : Desk G} (n : y.stored = none) (r : d.named = (w.S.desk i).named)
    (r' : d'.named = (w.B.desk i).named) (arm : d'.armed = d.armed ∧ ∀ r ∈ d.armed, r ∈ (w.S.desk i).armed ∨ x = .inl (.sign r))
    (old : ∀ q, ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') : let e : Event (layered W) := .step i run x y []
    Inv ⟨w.g, ⟨w.S.log.add e, update w.S.desk i d⟩, w.s, { w.B with desk := update w.B.desk i d', chest := w.B.chest, log := w.B.log.add e },
      w.d, w.z, w.u, w.used, w.fedX, w.opened, w.K⟩ m := by
  rw [h.static.chest]; exact h.moved' (new := []) A ⟨nofun, nofun⟩ nofun n r r' arm old
end Both
open Both

/-! ## Commands, starts, copies and handed tags -/
theorem Both.Inv.less (h : w.Inv (m + 1)) : w.Inv m := h.mono (Nat.le_succ m)
theorem step_command (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (c) : w.Steps i run (.inl c) m := by
  intro A _ ft _ _
  cases c with
  | sign r =>
    exact ⟨_, _, _, _, _, w.fedX, w.opened, acts_desk (d := { w.mendedDesk i with armed := r :: (w.mendedDesk i).armed }) (mocks_pure ..) (fun _ _ e => by cases e),
      h.less.moved (d := { w.S.desk i with armed := r :: (w.S.desk i).armed }) A.1 rfl rfl rfl
        ⟨congrArg (r :: ·) (h.static.armed i).1, fun r' u => (List.mem_cons.1 u).symm.imp_right fun e => by rw [e]⟩ fun q => ⟨q, rfl, rfl⟩⟩
  | _ => exact ⟨_, _, _, _, _, w.fedX, w.opened, acts_desk (d := w.mendedDesk i) (mocks_pure ..) (fun _ _ e => by cases e),
      h.less.moved (d := w.S.desk i) A.1 rfl rfl rfl ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
theorem procs_none (h : w.Inv m) (hi : i ∉ G.corrupt) : (w.mendedDesk i).procs p = none ↔ (w.S.desk i).procs p = none := by
  rcases h.procs i hi p with ⟨u, v⟩ | ⟨_, _, u, v, -⟩ <;> simp [u, v]
theorem step_copy (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (p') : w.Steps i run (.inr (.copy p p')) m := by
  intro A _ ft _ _
  refine ⟨_, _, _, _, _, w.fedX, w.opened, acts_desk (mocks_pure ..) (fun _ _ e => by cases e), h.less.moved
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
/-- The ciphertexts of one draw, on both sides. -/
theorem sends_all (g : Fix G) (u t) (l : List (Party G)) (c : Chest G) : ∃ new kept mk,
    let c' : Chest G := { c with sends := new ++ c.sends, kept := c.kept ++ kept, ring.made := c.ring.made ++ mk }
    let ct (j : Party G) : Ct := (c'.sends.lookup (i, u, t, j)).getD 0
    (∀ s : Mid G, s.toChest = c → lefts W g i (l.mapM fun j => wish (.send u t j)) s = (l.map ct, { s with toChest := c' })) ∧
    (∀ b : Books W, ∀ σ, mocks g b i (l.mapM fun j => wish (.send u t j)) c σ = .pure ((l.map ct, c'), σ)) ∧
    (∀ j ∈ l, (c'.sends.lookup (i, u, t, j)).isSome) ∧ Extends c.sends c'.sends ∧
    ∀ x ∈ new, c'.sends.lookup x.1 = some x.2 ∧ ∃ j ∈ l, x.1 = (i, u, t, j) ∧
      (j ∉ c.vault.fallen → ∃ y ∈ mk, y.sender = i ∧ y.host = j ∧ y.ct = List.ofFn x.2) := by
  induction l generalizing c with
  | nil =>
    refine ⟨[], [], [], ?_⟩
    rw [List.append_nil, List.append_nil, List.nil_append]
    exact ⟨fun s e => by subst e; rfl, fun b σ => mocks_pure .., fun _ m => (List.not_mem_nil m).elim, fun _ _ e => e, fun _ m => (List.not_mem_nil m).elim⟩
  | cons a l ih =>
    have one (b : Books W) (σ) : mocks g b i (wish (.send u t a)) c σ = .pure (eval g (c.send W peek i u t a), σ) := by
      refine (rights_then (p := c.send W extra i u t a) (σ' := σ) _ ?_).trans (rights_pure ..)
      rw [eval_send, Chest.send]
      cases c.sends.lookup (i, u, t, a)
      exacts [rights_map (p := extra (.coins i u t a)) (a := extraAt g (.coins i u t a)) _ (PMF.pure_map ..), rights_pure ..]
    have two (s : Mid G) (e : s.toChest = c) : runs W g true true true i (wish (.send u t a)) s =
        ((eval g (c.send W peek i u t a)).1, { s with toChest := (eval g (c.send W peek i u t a)).2 }) := by
      subst e; exact (runs_wish ..).trans (eval_map ..)
    rw [eval_send] at one two
    rcases f : c.sends.lookup (i, u, t, a) with _ | y <;> rw [f] at one two
    · obtain ⟨k₁, m₁, e₁, h₁⟩ : ∃ k₁ m₁, c.posted W g i u t a = { c with
          sends := ((i, u, t, a), (g.capsule W i c.ring.seeds u t a).1) :: c.sends, kept := c.kept ++ k₁, ring.made := c.ring.made ++ m₁ } ∧
          (a ∉ c.vault.fallen → ∃ y ∈ m₁, y.sender = i ∧ y.host = a ∧ y.ct = List.ofFn (g.capsule W i c.ring.seeds u t a).1) := by
        unfold Chest.posted; dsimp only
        generalize List.ofFn (g.capsule W i c.ring.seeds u t a).1 = x
        split
        · exact ⟨_, [], by rw [List.append_nil], fun n => (n ‹_›).elim⟩
        · exact ⟨_, [⟨i, a, x, _, _⟩], rfl, fun _ => ⟨_, .head _, rfl, rfl, rfl⟩⟩
      simp only [Option.elim, e₁] at one two
      obtain ⟨new, kept, mk, p₁, p₂, p₃, p₄, p₅⟩ := ih { c with
          sends := ((i, u, t, a), (g.capsule W i c.ring.seeds u t a).1) :: c.sends, kept := c.kept ++ k₁, ring.made := c.ring.made ++ m₁ }
      have hd := p₄ _ _ OnBytes.Core.lookup_at
      refine ⟨new ++ [((i, u, t, a), (g.capsule W i c.ring.seeds u t a).1)], k₁ ++ kept, m₁ ++ mk, ?_⟩
      simp only [List.append_assoc, List.singleton_append] at p₁ p₂ p₃ p₄ p₅ hd ⊢
      refine ⟨fun s e => ?_, fun b σ => ?_, fun j mj => (List.mem_cons.1 mj).elim (fun e => by rw [e, hd]; rfl) (p₃ j),
        fun k v q => p₄ k v ((OnBytes.Core.lookup_ne fun e => by rw [e, f] at q; cases q).trans q), fun x mx => ?_⟩
      · simp only [lefts, List.mapM_cons, runs_bind, runs_pure, two s e, List.map_cons, hd, Option.getD_some] at p₁ ⊢
        rw [p₁ _ rfl]
      · rw [List.mapM_cons, mocks_then _ (one b σ), mocks_then _ (p₂ b σ), List.map_cons, hd]; exact mocks_pure ..
      · rcases List.mem_append.1 mx with mx | mx
        · obtain ⟨q₁, j, mj, q₂, q₃⟩ := p₅ x mx
          exact ⟨q₁, j, .tail _ mj, q₂, fun n => let ⟨y, my, q⟩ := q₃ n; ⟨y, List.mem_append_right _ my, q⟩⟩
        · cases List.mem_singleton.1 mx
          exact ⟨hd, a, .head _, rfl, fun n => let ⟨y, my, q⟩ := h₁ n; ⟨y, List.mem_append_left _ my, q⟩⟩
    · obtain ⟨new, kept, mk, p₁, p₂, p₃, p₄, p₅⟩ := ih c
      have hd := p₄ _ _ f
      refine ⟨new, kept, mk, fun s e => ?_, fun b σ => ?_, fun j mj => (List.mem_cons.1 mj).elim (fun e => by rw [e, hd]; rfl) (p₃ j), p₄,
        fun x mx => let ⟨q₁, j, mj, q₂⟩ := p₅ x mx; ⟨q₁, j, .tail _ mj, q₂⟩⟩
      · simp only [Option.elim] at two
        simp only [lefts, List.mapM_cons, runs_bind, runs_pure, two s e, List.map_cons, hd, Option.getD_some] at p₁ ⊢
        rw [p₁ _ rfl]
      · simp only [Option.elim] at one
        rw [List.mapM_cons, mocks_then _ (one b σ), mocks_then _ (p₂ b σ), List.map_cons, hd]; exact mocks_pure ..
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
abbrev cohorts (g : Fix G) (t : Task G) : Seen G :=
  [(.inl (cohort (target t)), base g (.hash (cohort (G := G) (target t)).raw)), (.inl (cohort t.committee), base g (.hash (cohort (G := G) t.committee).raw))]
def Admitted (g : Fix G) (t : Task G) (pt : List Bytes) : Prop := pt.getD 3 [] = List.ofFn (base g (.hash (cohort (G := G) t.committee).raw)) ∧
  if t matches .reshare .. then pt.getD 1 [] = [3] ∧ pt.getD 6 [] = List.ofFn (base g (.hash (cohort (G := G) (target t)).raw)) else pt.getD 1 [] ≠ [3]
theorem left_admits {g : Fix G} (t κ pt) (s : Mid G) : lefts W g i (Moves.admits t κ pt) s = (decide (Admitted g t pt), { s with seen := cohorts g t ++ s.seen }) := by
  simp only [Moves.admits, lefts, runs_bind, runs_wish, does_hash, runs_pure]; exact Prod.ext (decide_eq_decide.2 (by cases t <;> exact Iff.rfl)) rfl
theorem right_admits {g : Fix G} {b : Books W} (t κ pt c σ) :
    mocks g b i (Moves.admits t κ pt) c σ = .pure ((decide (Admitted g t pt), { c with seen := cohorts g t ++ c.seen }), σ) := by
  rw [Moves.admits, mocks_then _ (mocks_hash _), mocks_then _ (mocks_hash _)]
  exact (mocks_pure ..).trans (congrArg (fun v => PMF.pure ((v, _), σ)) (decide_eq_decide.2 (by cases t <;> exact Iff.rfl)))
theorem step_start (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (t s pt) : w.Steps i run (.inr (.start p t s pt)) m := by
  have hh := h.holds (i := i) t pt
  have idle (l : w.left i (.inr (.start p t s pt)) = (({}, w.S.desk i), w.s))
      (r : (w.mendedDesk i).step W i (.inr (.start p t s pt)) = pure ({}, w.mendedDesk i)) : w.Steps i run (.inr (.start p t s pt)) m := by
    intro A _ ft _ _
    simp only [seats, l] at A ⊢
    exact ⟨_, _, _, _, _, w.fedX, w.opened, acts_desk (d := w.mendedDesk i) (by rw [r]; exact mocks_pure ..) (fun _ _ e => by cases e),
      h.less.moved A.1 rfl rfl rfl ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
  have eB : (w.mendedDesk i).holds W i t pt = (w.B.desk i).holds W i t pt := rfl
  rcases e : (w.S.desk i).holds W i t pt with _ | y <;> rw [e] at hh
  · exact idle (by simp only [left, Desk.step, e]; rfl) (by simp only [Desk.step, eB, Option.map_eq_none_iff.1 hh])
  obtain ⟨y', e', ey⟩ := Option.map_eq_some_iff.1 hh
  by_cases c : (w.S.desk i).procs p = none ∧ t.Ok ∧ i ∈ everyone t
  swap
  · exact idle (by simp only [left, Desk.step, e, if_neg c]; rfl)
      (by simp only [Desk.step, eB, e', if_neg fun u : _ ∧ _ => c ⟨(procs_none h hi).1 u.1, u.2⟩])
  by_cases ad : Admitted w.g t pt
  swap
  · have lf : w.left i (.inr (.start p t s pt)) = (({}, w.S.desk i), { w.s with seen := cohorts w.g t ++ w.s.seen }) := by
      simp only [left, Desk.step, e, if_pos c, lefts, runs_bind, show runs W w.g true true true i (Moves.admits t y.2 pt) w.s = _ from left_admits .., decide_eq_false ad]; rfl
    intro A _ _ _ _
    simp only [seats, lf] at A ⊢
    refine ⟨_, _, _, _, _, w.fedX, w.opened, acts_desk (d := w.mendedDesk i) (c := { w.s.toChest with seen := cohorts w.g t ++ w.s.seen }) ?_ (fun _ _ e => by cases e),
      h.less.moved' A.1 ⟨fun x mx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at mx; rcases mx with rfl | rfl <;> rfl, nofun⟩ (by simp) rfl rfl rfl
        ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
    simp only [Desk.step, eB, e', if_pos (And.intro ((procs_none h hi).2 c.1) c.2), h.static.chest]
    rw [mocks_then _ (right_admits ..), decide_eq_false ad]; exact mocks_pure ..
  let dl : Deal G := ⟨bare t, pt⟩
  let u := cellAt w.g (.nonce i s); let l := Moves.placed t (mates i t)
  let s₁ : Mid G := { w.s with seen := (.inr (.inl (i, s)), u) :: (cohorts w.g t ++ w.s.seen), vault := { w.s.vault with sources := (i, s) :: w.s.vault.sources } }
  obtain ⟨new, kept, mk, L, R, full, ex, mn⟩ := sends_all (W := W) (i := i) w.g s dl l s₁.toChest
  let ct (j : Party G) : Ct := ((new ++ w.s.sends).lookup (i, s, dl, j)).getD 0
  let a (x : Vals) : Seat G := ⟨{ t := t, source := s, nonce := u, parts := pt }, y.2, x, fun j => ((l.zip (l.map ct)).lookup j).getD 0⟩
  let put (d : Desk G) (c : Option (Seat G)) : Desk G := { d with procs := update d.procs p c }
  let N : Notes G := { notes s₁ with sends := new ++ w.s.sends, kept := w.s.kept ++ kept, ring := { w.s.ring with made := w.s.ring.made ++ mk } }
  let sd : Said G := { word := .nonce u, cts := l.map ct, trusts := if i ∈ t.parties then none else (W.shape pt t.committee (target t)).bind fun x => (keyIn t).map (x.2, ·) }
  have lf : w.left i (.inr (.start p t s pt)) = ((sd, put (w.S.desk i) (some (a y.1))), noted w.s N) := by
    replace L := L s₁ rfl
    simp only [left, Desk.step, e, if_pos c, lefts, runs_bind, show runs W w.g true true true i (Moves.admits t y.2 pt) w.s = _ from left_admits .., decide_eq_true ad,
      not_true, if_false] at L ⊢
    rw [show runs W w.g true true true i (wish (.old y.2 (.nonce s))) { w.s with seen := cohorts w.g t ++ w.s.seen } = (u, s₁) from runs_wish .., L]; rfl
  intro A _ ft _ _
  simp only [seats, lf] at A ft ⊢
  refine ⟨_, _, _, _, _, w.fedX, w.opened, acts_desk (d := put (w.mendedDesk i) (some (a y'.1))) (c := (noted w.s N).toChest) ?_ (fun _ _ e => by cases e), ?_⟩
  · simp only [Desk.step, eB, e', if_pos (And.intro ((procs_none h hi).2 c.1) c.2), h.static.chest]
    have one : mocks w.g w.B i (wish (.old y'.2 (.nonce s))) { w.s.toChest with seen := cohorts w.g t ++ w.s.seen } w.σ = .pure ((u, s₁.toChest), w.σ) :=
      (rights_then _ (rights_map _ (rights_cell ..))).trans (rights_pure ..)
    rw [mocks_then _ (right_admits ..), decide_eq_true ad, if_neg (not_not.2 rfl), mocks_then _ one, mocks_then _ (R w.B w.σ), ey]; exact mocks_pure ..
  have nm {j} (mj : j ∈ mates i t) : ((i, s, dl, j), ct j) ∈ new ++ w.s.sends := by
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (full j (mem_placed.2 mj))
    have : ct j = x := congrArg (Option.getD · 0) ex
    exact this ▸ OnBytes.Core.lookup_mem ex
  let ev : Event (layered W) := .step i run (.inr (.start p t s pt)) sd []
  let dS := update w.S.desk i (put (w.S.desk i) none); let dB := update w.B.desk i (put (w.mendedDesk i) none)
  have V : w.Wider N (w.S.log.add ev) dS := ⟨fun _ u => .tail _ (List.mem_append_right _ u), List.subset_append_right .., fun _ _ => id, fun _ => id, fun _ _ _ => id, later_step ..,
    fun j => (recs_same (d' := put (w.S.desk i) none) w.S.desk rfl j).symm ▸ List.prefix_refl _, A.1,
    ⟨fun x mx => (List.mem_cons.1 mx).elim (fun e => by rw [e]; rfl) fun mx => (List.mem_append.1 mx).elim
        (fun mx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at mx; rcases mx with rfl | rfl <;> rfl) (h.static.seen.1 x),
      fun x mx => (List.mem_append.1 mx).elim (fun mx => (mn x mx).1) fun mx => ex _ _ (h.static.seen.2 x mx)⟩,
    fun _ _ => id, List.prefix_refl _, fun _ => id, List.subset_append_left .., fun _ => id, fun _ _ _ _ _ _ => id, ft,
    fun j x v mx => (List.mem_cons.1 mx).elim (fun e => by cases e; exact .head _) fun mx => .tail _ (h.static.sources j x v (by simpa using mx)), fun _ => .inl, fun _ _ => id⟩
  have n := h.names
  have nms : (w.ext N (w.S.log.add ev) dS dB).Names := by
    refine { n with
      sends := fun x mx => ?_, whole := fun j src t' k f k' mk' => ?_
      named := fun z mz => ⟨(n.named z mz).1, (n.named z mz).2.imp_left fun ⟨c, a, b⟩ => ⟨c, V.made a, b⟩⟩
      kinds := fun x mx => (n.kinds x mx).mono V.seen
      flows := fun x mx => let ⟨r, a, b⟩ := n.flows x mx; ⟨r, a, b.mono V.seen⟩
      roles := fun x mx => let ⟨t, c, a, b⟩ := n.roles x mx; ⟨t, c, V.seen a, b⟩
      names := fun x mx => ⟨(n.names x mx).1.mono V.seen, fun c => let ⟨i, j, o, a, b⟩ := (n.names x mx).2 c; ⟨i, j, o, a.ext V, b⟩⟩
      truth := fun x mx => ⟨(n.truth x mx).1.mono V.seen, fun c => let ⟨i, j, o, a, b, c, d, e⟩ := (n.truth x mx).2 c; ⟨i, j, o, a.ext V, b, c, d, hint_ext V e⟩⟩
      offs := fun x mx => ⟨(n.offs x mx).1.mono V.seen, fun c => ?_⟩
      used := fun x mx => (n.used x mx).imp_left fun ⟨t, n, a⟩ => ⟨t, n, V.seen a⟩ }
    · rcases List.mem_append.1 mx with mx | mx
      · obtain ⟨-, j, mj, ej, q⟩ := mn x mx
        rw [ej]
        exact ⟨(mates_bare i t).symm ▸ mem_placed.1 mj, ⟨u, .head _⟩, fun c => let ⟨y, my, q⟩ := q fun f => c ((h.static.fallen j).1 f); ⟨y, List.mem_append_right _ my, q⟩⟩
      · obtain ⟨b₁, ⟨z, b₂⟩, b₃⟩ := n.sends x mx
        exact ⟨b₁, ⟨z, V.seen b₂⟩, fun c => let ⟨y, my, q⟩ := b₃ c; ⟨y, V.made my, q⟩⟩
    · obtain ⟨x, f⟩ := Option.isSome_iff_exists.1 f
      rcases List.mem_append.1 (OnBytes.Core.lookup_mem f) with mx | mx
      · obtain ⟨-, j', -, ej, -⟩ := mn _ mx
        cases ej; exact full k' (mem_placed.2 (mates_bare i t ▸ mk'))
      · obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (n.whole j src t' k (some_of_mem mx) k' mk')
        exact Option.isSome_iff_exists.2 ⟨z, ex _ _ ez⟩
    · obtain ⟨i', j, o, b₁, b₂, b₃, b₄, b₅⟩ := (n.offs x mx).2 c
      refine ⟨i', j, o, b₁.ext V, b₂, b₃, b₄, fun f ⟨t', x', r, k⟩ => ?_⟩
      have f₁ : ((w.s.ring.made ++ mk).map (·.ct)).Nodup := f.1
      rw [List.map_append, List.nodup_append] at f₁
      refine b₅ ⟨f₁.1, fun z mz => f.2.1 z (V.made mz), f.2.2⟩ ?_
      obtain ⟨n₀, -, -, r₀, -⟩ := b₁.named
      obtain ⟨rfl, rfl⟩ := Hashed.rid.inj (V.apart.eq (V.seen r₀) r)
      by_cases mj : j ∈ mates i' o.t
      swap; · exact ⟨_, _, r₀, .inl mj⟩
      obtain ⟨h', c', z, s₁', s₂⟩ := k.resolve_left (not_not.2 mj)
      have s₃ : ((j, z, ⟨bare o.t, n₀.parts⟩, i'), h'.from j i') ∈ w.s.sends := by
        refine (List.mem_append.1 s₂).elim (fun q => ?_) id
        obtain ⟨-, k₁, -, ek, q⟩ := mn _ q
        obtain rfl : i' = k₁ := congrArg (·.2.2.2) ek
        obtain rfl : j = i := congrArg (·.1) ek
        obtain ⟨y₁, m₁, -, q₁, q₂⟩ := q fun f => b₁.2.1 ((h.static.fallen _).1 f)
        obtain ⟨z₁, mz, ez⟩ := b₁.uses _ h' c'
        cases ez
        rcases (n.named z₁ mz).2 with ⟨y₂, m₂, -, q₃⟩ | q₃
        · exact (f₁.2.2 _ (List.mem_map_of_mem m₂) _ (List.mem_map_of_mem m₁) (q₃.trans q₂.symm)).elim
        · exact (f.2.1 y₁ (List.mem_append_right _ m₁) (by rw [q₁, q₂]; exact q₃)).elim
      obtain ⟨-, ⟨z', s₄⟩, -⟩ := n.sends _ s₃
      have := (V.true.1 _ s₁').trans (V.true.1 _ (V.seen s₄)).symm
      exact ⟨_, _, r₀, .inr ⟨h', c', z, (show n₀ j = z' from this) ▸ s₄, s₃⟩⟩
  have I := h.less.desks (d' := put (w.mendedDesk i) none) V nms (h.stores_ext V (recs_same _ rfl) (recs_same _ rfl) (none_step rfl))
    ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => by
      by_cases c : q = p
      · subst c; exact .inl ⟨update_self .., update_self ..⟩
      · exact .inr ⟨q, update_of_ne c .., update_of_ne c ..⟩
  have := I.seat (p := p) A.1 hi (a := a y.1) (a' := a y'.1) ⟨⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, c.2.1, c.2.2, .head _,
    fun j mj => by
      show ((i, s, dl, j), ((l.zip (l.map ct)).lookup j).getD 0) ∈ new ++ w.s.sends
      rw [zip_lookup ct (mem_placed.2 mj)]; exact nm mj,
    fun _ => .inl ⟨rfl, holds_ext V e⟩⟩ fun _ _ _ _ _ _ _ _ _ _ _ u => (u rfl).elim
  simp only [seated, Both.ext, dS, dB, put, update_self, update_idem] at this
  rw [← h.static.log]; exact this
theorem take_old {c : Seat G} (b : isBatch c.proc.t) (armed x) : c.take W i armed (.layer x) = Option.map (fun y => (y.1, { c with proc := y.2 }, none)) <$>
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
        c.take W i (w.S.desk i).armed (.layer (.handed marks)) = pure none := by
      by_cases b : isBatch c.proc.t
      swap; · exact if_neg fun u => b (isBatch_iff.trans u)
      have {l} : c.proc.take i (formOf W) l (w.S.desk i).armed (.handed marks) = pure none := by
        by_cases u : c.proc.live
        exacts [(if_neg (not_not.2 u)).trans (if_neg fun v => n ⟨b, u, v⟩), if_pos u]
      rw [take_old b, this]; rfl
    refine ⟨[], ?_, ⟨nofun, nofun⟩, fun _ _ => List.not_mem_nil, fun _ => ?_⟩
    · rw [no fun n => go ⟨a, hl, n⟩]; rfl
    · dsimp only; rw [no (by rw [lv, et, e₁, e₂]; exact fun n => go ⟨a, hl, n⟩), h.static.chest]; exact mocks_pure ..
  obtain ⟨a, hl, bt, lv, wt, dp⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  have er := sh.1
  obtain ⟨μ, e⟩ : ∃ μ, (w.B.mended i a').proc = { a.proc with memory := μ } := ⟨_, sh.2.2.1⟩
  let l := others (taggers a.proc.t a.proc.depth) i
  let f (j : Party G) : Bool := (does W w.g true true true i (.old a.ring (.expects a.proc.th j (marks j))) w.s).1
  let wd : Word G := ((l.zip (l.map f)).find? (!·.2)).elim .nothing (.complaint ·.1)
  let b : Seat G := { a with proc.live := false }; let b' : Seat G := { w.B.mended i a' with proc.live := false }
  have dd : b'.proc.depth = b.proc.depth := e₁
  refine steps_some (wd := wd) (b := b) (y := none) (s' := w.s) h hl hr ?_ fun A _ _ _ _ => ⟨wd, b', none,
    w.booked i p (aged (w.B.mended i a') b') w.s.toChest, w.d, w.z, w.u, w.used, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp only [take_old bt, Proc.take, lv, wt, dp, not_true, if_false, and_self, if_true, Proc.handed, lefts, runs_map, old_bind, old_mapM, old_want, runs_bind]
    rw [runs_mapM (f := fun j => old a.ring (want (.expects a.proc.th j (marks j)))) (v := f) _ fun j _ => (runs_wish W w.g true true true i w.s (.old a.ring (.expects a.proc.th j (marks j)))).trans (Prod.ext rfl (by rw [does_expects]))]; rfl
  · obtain ⟨o, H, fl, -, -, at', -, -, -, -, -, -, -, dH, -, gave, -⟩ := ok.waiting lv wt
    obtain ⟨o₁, H₁, a₁, -, -, -, -, -, fm⟩ := h.gave_at A.1 at' hi (gave fun c => by rw [dH, c] at dp; cases dp with | step u => cases u)
    obtain ⟨rfl, -⟩ := a₁.same A.1 h.static.seen at'
    rw [← fl.1, ← fl.2.2, ← dH, tagging_batch bt] at fm
    have lv' : (w.B.mended i a').proc.live = true := by rw [e]; exact lv
    have et : (w.B.mended i a').proc.t = a.proc.t := by rw [e]
    have eth : (w.B.mended i a').proc.th = a.proc.th := by rw [e]
    have bt' : isBatch (w.B.mended i a').proc.t := by rw [e]; exact bt
    simp only [take_old bt', Proc.take, lv', e₁, e₂, wt, dp, not_true, if_false, and_self, if_true, Proc.handed, er, et, eth, old_bind, old_mapM]
    have us : Uses w.s.toChest i a.ring := fl.2.2 ▸ at'.uses
    have r : mocks w.g w.B i (l.mapM fun j => old a.ring (want (.expects a.proc.th j (marks j)))) w.B.chest w.σ = .pure ((l.map f, w.B.chest), w.σ) := by
      refine mocks_mapM _ fun j mj => (rights_then (p := w.B.mock i (.old a.ring (.expects a.proc.th j (marks j))) w.B.chest) (σ' := w.σ) _
        (rights_map (a := f j) _ ?_)).trans (rights_pure ..)
      have mj' : j ∈ (taggers a.proc.t a.proc.depth).erase i := (mem_sort _).1 mj
      simp only [f, does_expects, h.static.fits.mark (us j), fm, h.met]
      split_ifs with c
      · refine (rights_map _ (rights_mark h.static.shown (h.static.uses us j) ..)).trans (congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 ?_))
        have := c.imp_left (not_not_intro); simp only [Option.mem_def, Option.some.injEq, exists_eq_left', mj']; tauto
      · refine (rights_pure ..).trans (congrArg (fun b => PMF.pure (b, _)) (decide_eq_false fun u => u.1 (.inr ⟨trivial, by tauto⟩)).symm)
    rw [show (fun j => old a.ring (want (.expects (w.B.mended i a').proc.th j (marks j)))) = fun j => old a.ring (want (.expects a.proc.th j (marks j))) by rw [eth], ← h.static.chest]
    refine (mocks_map (a := some (wd, { (w.B.mended i a').proc with live := false })) (c' := w.B.chest) (σ' := w.σ) _ ((mocks_then _ r).trans ?_)).trans ?_
    · simp only [Proc.drop, old_pure]; exact mocks_pure ..
    · simp only [b', er, Option.map_some]
  · simp only [stamp, dd, b', b]; rw [e]
  · cases wd <;> exact acts_pure ..
  · obtain ⟨V, I⟩ := h.less.grow_hashed (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.layer (.handed marks)))) (y := spoke' wd a b none)
      A.1 ⟨nofun, nofun⟩ nofun rfl
    have ok' := ok.ext (dB := update w.B.desk i (Both.placed (w.mendedDesk i) p none)) V
    have := I.seat (p := p) A.1 hi (a := aged a b) (a' := aged (w.B.mended i a') b')
      ⟨⟨sh.1, sh.2.1, by simp only [aged, dd, b', b]; rw [e], sh.2.2.2⟩, ok.2.1, ok.2.2.1, ok'.2.2.2.1, ok'.2.2.2.2.1, nofun⟩ fun _ _ _ _ _ _ _ _ _ _ u => by cases u
    rwa [seated_grown h.static.log] at this
theorem take_pass (c : Seat G) (armed) : c.take W i armed (.layer .pass) = pure none := by
  by_cases b : isBatch c.proc.t
  · rw [take_old b]; unfold Proc.take; split_ifs <;> rfl
  · exact if_neg fun u => b (isBatch_iff.trans u)
theorem take_drop (c : Seat G) (armed) : c.take W i armed (.layer .drop) =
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
    dsimp only; rw [take_pass, h.static.chest]; exact mocks_pure ..⟩
theorem step_drop (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p (.layer .drop))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits)
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sh := ok.1.mended (i := i) w.B
    obtain ⟨e₁, e₂, -⟩ := sh.public
    have lv : (w.B.mended i a').proc.live = a.proc.live := by rw [sh.2.2.1]
    refine ⟨[], ?_, ⟨nofun, nofun⟩, fun _ _ => List.not_mem_nil, fun _ => ?_⟩
    · rw [take_drop, if_neg fun n => go ⟨a, hl, n⟩]; rfl
    · dsimp only; rw [take_drop, if_neg (by rw [lv, e₁, e₂]; exact fun n => go ⟨a, hl, n⟩), h.static.chest]; exact mocks_pure ..
  obtain ⟨a, hl, lv, wt⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  obtain ⟨μ, e⟩ : ∃ μ, (w.B.mended i a').proc = { a.proc with memory := μ } := ⟨_, sh.2.2.1⟩
  let b : Seat G := { a with proc.live := false }; let b' : Seat G := { w.B.mended i a' with proc.live := false }
  have dd : b'.proc.depth = b.proc.depth := e₁
  refine steps_some (wd := .nothing) (b := b) (y := none) (s' := w.s) h hl hr ?_ fun A _ _ _ _ => ⟨.nothing, b', none,
    w.booked i p (aged (w.B.mended i a') b') w.s.toChest, w.d, w.z, w.u, w.used, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩, acts_pure .., ?_⟩
  · rw [take_drop, if_pos ⟨lv, wt⟩]; rfl
  · have lv' : (w.B.mended i a').proc.live = true := by rw [e]; exact lv
    rw [take_drop, if_pos ⟨lv', by rw [e₁, e₂]; exact wt⟩, h.static.chest]; exact mocks_pure ..
  · simp only [stamp, dd, b', b]; rw [e]
  · obtain ⟨V, I⟩ := h.less.grow_hashed (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.layer .drop))) (y := spoke' .nothing a b none)
      A.1 ⟨nofun, nofun⟩ nofun rfl
    have ok' := ok.ext (dB := update w.B.desk i (Both.placed (w.mendedDesk i) p none)) V
    have := I.seat (p := p) A.1 hi (a := aged a b) (a' := aged (w.B.mended i a') b')
      ⟨⟨sh.1, sh.2.1, by simp only [aged, dd, b', b]; rw [e], sh.2.2.2⟩, ok.2.1, ok.2.2.1, ok'.2.2.2.1, ok'.2.2.2.2.1, nofun⟩ fun _ _ _ _ _ _ _ _ _ _ u => by cases u
    rwa [seated_grown h.static.log] at this
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
