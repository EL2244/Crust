import MoulinHelped.Model.SumsOpen
import MoulinHelped.Proof.Correct.Top
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.SumsOpen
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Correct
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s s' : State G} {l : List (Note G)} {α : Type}

def Note.whole (n : Note G) (v : Party G → Vals) : Vals := n.share + v n.a.party + n.x
structure Kept (s : State G) (l : List (Note G)) : Prop where
  zero : ∀ x ∈ s.fast.pads, ∑ j ∈ x.1.task.signers \ G.corrupt, x.2 j = 0
  good : ∀ n ∈ l, n.Formed → ∃ v ∈ s.fast.pads.lookup n.a.transcript, ((n.a.party, n.a.transcript), n.whole v) ∈ s.fast.marks ∧ n.Shows (n.whole v)
  order : l.Pairwise fun n n' => n'.Formed → n'.a.party = n.a.party → n'.a.transcript = ⟨n.a.transcript.task, n.a.transcript.past.tail⟩ →
    ((n'.a.party, n'.a.transcript), n.last) ∈ s.fast.marks
theorem Kept.mono (K : Kept s l) (zero : ∀ x ∈ s'.fast.pads, ∑ j ∈ x.1.task.signers \ G.corrupt, x.2 j = 0)
    (pads : ∀ d v, s.fast.pads.lookup d = some v → s'.fast.pads.lookup d = some v) (marks : s.fast.marks ⊆ s'.fast.marks) : Kept s' l :=
  ⟨zero, fun n hn f => let ⟨v, hv, m, sh⟩ := K.good n hn f; ⟨v, pads _ _ hv, marks m, sh⟩,
    K.order.imp fun h f e e' => marks (h f e e')⟩
theorem Kept.same (K : Kept s l) (pads : s'.fast.pads = s.fast.pads) (marks : s'.fast.marks = s.fast.marks) : Kept s' l :=
  K.mono (pads ▸ K.zero) (fun _ _ h => pads ▸ h) (marks ▸ fun _ h => h)
theorem Kept.side (K : Kept s l) (e : s'.fast = s.fast) : Kept s' l := K.same (by rw [e]) (by rw [e])
theorem Kept.tail {u} (K : Kept s (u ++ l)) : Kept s l :=
  ⟨K.zero, fun n hn => K.good n (List.mem_append_right _ hn), K.order.sublist (List.sublist_append_right ..)⟩
theorem last_mem {a : OnlineRun G} {y} (h : ((a.party, ⟨a.transcript.task, a.transcript.past.tail⟩), y) ∈ s.fast.marks) :
    ((a.party, ⟨a.transcript.task, a.transcript.past.tail⟩), s.last a) ∈ s.fast.marks := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, h, by simp⟩ :
    (s.fast.marks.lookup (a.party, (⟨a.transcript.task, a.transcript.past.tail⟩ : Transcript G))).isSome)
  rw [State.last, hv]; exact Up.lookup_mem hv
theorem Kept.cons (K : Kept s l) (n : Note G) (e : n.last = s.last n.a)
    (good : n.Formed → ∃ v ∈ s.fast.pads.lookup n.a.transcript, ((n.a.party, n.a.transcript), n.whole v) ∈ s.fast.marks ∧ n.Shows (n.whole v)) :
    Kept s (n :: l) := ⟨K.zero, List.forall_mem_cons.2 ⟨good, K.good⟩, List.pairwise_cons.2 ⟨fun n' hn f e₁ e₂ => by
      obtain ⟨v, -, m, -⟩ := K.good n' hn f
      rw [e₁, e₂] at m ⊢; rw [e]; exact last_mem m, K.order⟩⟩
theorem Kept.brief (K : Kept s l) (wide : Bool → X Vals) {c a} (h : s.runs[c]? = some a) (ne : a.transcript.past ≠ []) (x : Vals) (p : PostCommit G Unit) :
    ∀ y ∈ (fixed g (State.fastSettle (plainHooks wide) c x p s)).support, Kept y.2 (noteAt y.2 c x y.1 ++ l) := by
  intro y hy
  have r := called_runs g s a p
  replace K : Kept (s.called g a p) l := K.side (dids_side _ s)
  rw [fixed_brief g (fun _ => rfl) x _ s h] at hy
  rw [← r] at h
  generalize s.called g a p = s at K h hy
  split at hy
  · rename_i f k hd
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    change z ∈ (fixed g (State.padded a f x s)).support at hz
    have lt := (List.getElem?_eq_some_iff.1 h).1
    have key : (a.party, (⟨a.transcript.task, a.transcript.past.tail⟩ : Transcript G)) ≠ (a.party, a.transcript) := fun e => by
      have := congrArg (·.2.past.length) e
      have := List.length_pos_iff.2 ne
      simp only [List.length_tail] at *; omega
    unfold State.padded at hz
    dsimp only at hz
    split_ifs at hz with hold
    · rw [fixed_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨v, hv, hz⟩ := hz
      cases (PMF.mem_support_pure_iff ..).1 hz
      have P : (∑ j ∈ a.transcript.task.signers \ G.corrupt, v j = 0) ∧ ∀ v', s.fast.pads.lookup a.transcript = some v' → v = v' := by
        cases e : s.fast.pads.lookup a.transcript with
        | some v' => rw [e] at hv; cases (PMF.mem_support_pure_iff ..).1 hv; exact ⟨K.zero _ (Up.lookup_mem e), fun _ h => Option.some.inj h⟩
        | none =>
          rw [e, Option.elim, fixed_map] at hv
          obtain ⟨π, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
          exact ⟨Find.pads_cancel_of (o := fun j => ⟨fun i => (π j i, π i j), 0, 0⟩) (fun _ _ _ _ _ => rfl) .online, nofun⟩
      simp only [State.flew, State.formed, noteAt, List.getElem?_set_self lt, Option.map_some, Option.toList_some, List.singleton_append]
      refine Kept.cons ?_ _ rfl fun _ => ⟨v, by simp, List.mem_cons_self, _, rfl, rfl⟩
      refine K.mono (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ P.1) (K.zero y)) (fun d v' hd => ?_) (List.subset_cons_self ..)
      by_cases e : d = a.transcript
      · subst e; simp [P.2 v' hd]
      · rw [List.lookup_cons, show (d == a.transcript) = false by simpa using e]; exact hd
    · cases (PMF.mem_support_pure_iff ..).1 hz
      simp only [State.flew, noteAt, List.getElem?_set_self lt, Option.map_some, Option.toList_some, List.singleton_append]
      refine Kept.cons ?_ _ rfl fun F => ?_
      · exact K.same rfl rfl
      exact absurd (F (f, { sum := 0 }) rfl) hold
  · cases (PMF.mem_support_pure_iff ..).1 hy; exact K
theorem ends_side' (s : State G) (c a p) : (s.ends g c a p).2.fast = s.fast := by
  have e : (s.called g a p).fast = s.fast := dids_side _ s
  unfold State.ends; dsimp only; split <;> exact e
theorem Kept.answer (K : Kept s l) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer realHooks x s)).support, Kept r.2 (notes s r.2 (.online x) r.1 ++ l) := by
  change ∀ r ∈ (fixed g (State.answer (plainHooks fun _ => drawWideMask) x s)).support, _
  have same {β : Type} {y : β} {s' : State G} (h : Kept s' l) : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Kept r.2 l :=
    fun r hr => by rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  have quiet {c v} : ∀ r ∈ (fixed g (pure (Response.quiet, s) : X _)).support, Kept r.2 (noteAt r.2 c v r.1 ++ l) :=
    fun r hr => by rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact K
  have goes {c a p} {s' : State G} (ha : s'.runs[c]? = some a) (K' : Kept s' l) :
      ∀ r ∈ (fixed g (State.settle (plainHooks fun _ => drawWideMask) c p s')).support, Kept r.2 l := fun r hr => by
    rw [fixed_settle g _ _ _ ha, PMF.mem_support_pure_iff] at hr; rw [hr]; exact K'.side (ends_side' ..)
  cases x with
  | ora z => exact same K
  | look => exact same K
  | peek c r => rw [fixed_peek]; exact same K
  | next c r p =>
    rw [answer_next]; split
    · exact same K
    · rename_i a ha
      split
      exacts [same K, same (K.side rfl), goes (put_get ha _) (K.side rfl)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same K
    · split
      · split_ifs
        exacts [goes (waved_get ..) (K.side rfl), same K]
      · exact same K
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact quiet
    · split
      · split_ifs
        exacts [Kept.brief (s := s.briefed _ _ _ _ _) (K.side rfl) _ (briefed_get ..) (List.cons_ne_nil _ _) x _, quiet]
      · exact quiet
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha hk
      exact Kept.brief (s := s.onward c a r) (K.same rfl rfl) _ (onward_get ha r) (List.cons_ne_nil _ _) x _
    · exact quiet
theorem Kept.enter (K : Kept s l) (e : Entry G) : ∀ r ∈ (fixed g (State.enter realHooks e s)).support, Kept r.2 l := by
  change ∀ r ∈ (fixed g (State.enter (plainHooks fun _ => drawWideMask) e s)).support, _
  intro r hr
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  subst hr
  exact (K.side (s' := s.add (e.run s u)) rfl).side (ends_side' ..)

def stepN (g : Oracles) (x : Move G) (z : St (later G g) × List (Note G)) : PMF (x.Reply × St (later G g) × List (Note G)) :=
  (step Task.plan (strict G g) x z.1).map fun r => (r.1, r.2, notes z.1.2.1 r.2.2.1 x r.1 ++ z.2)
theorem kept_step {x : Move G} {z : St (later G g) × List (Note G)} (K : Kept z.1.2.1 z.2) : ∀ r ∈ (stepN g x z).support, Kept r.2.1.2.1 r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have any : Kept y.2.2.1 z.2 := by
    rcases strict_step hy with h | ⟨-, -, x', v, h⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
    exacts [h.above ▸ K, (K.answer x' _ h).tail, K.enter _ _ h.enter]
  cases x with
  | online x =>
    rw [step_after, PMF.mem_support_map_iff] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact K.answer x v hv
  | _ => exact any
abbrev startN (G : Setup) (g : Oracles) : St (later G g) × List (Note G) := ((.empty, GameState.init.2, false), [])
theorem play_noted (last : α → GameState G × List (Note G) → X Bool) (A : Adversary G α) : fixed g ((noted last).play A) true =
    Hop.val (stepN g) (fun a z => fixed g (last a (drop z.1, z.2)) true) (A ()) (startN G g) := by
  rw [show (noted last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G × List (Note G) → X (x.Reply × GameState G × List (Note G))) (L : α → GameState G × List (Note G) → X Bool),
    play (pure ((), (GameState.init : GameState G), [])) H L A = (A ()).serve H (GameState.init, []) >>= fun r => L r.1 r.2 from fun _ _ => rfl]
  refine (fixed_run g _ last (A ()) (GameState.init, [])).trans
    (val_proj _ _ (fun a z => fixed g (last a z) true) (fun z => (drop z.1, z.2)) (fun x t => ?_) (A ()) (startN G g)).symm
  rw [fixed_map, ← strict_drop, stepN, PMF.map_comp, PMF.map_comp]; rfl
theorem val_fst (fin : α → St (later G g) → ℝ≥0∞) (p : Prog (Move G) Move.Reply α) (t) :
    Hop.val (stepN g) (fun a z => fin a z.1) p t = Hop.val (step Task.plan (strict G g)) fin p t.1 :=
  val_proj _ _ fin (·.1) (fun x t => by rw [stepN, PMF.map_comp]; exact PMF.map_id _) p t
theorem noted_ends (p : Prog (Move G) Move.Reply α) : ∀ z : St (later G g) × List (Note G), Reached g z.1 ∧ Kept z.1.2.1 z.2 →
    ∀ r ∈ (lawWith (stepN g) p z).support, Reached g r.2.1 ∧ Kept r.2.1.2.1 r.2.2 := by
  induction p with
  | ret a => intro z h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro z h r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b z h r hr
  | ask x k ih =>
    intro z h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih _ _ ⟨?_, kept_step h.2 y hy⟩ r hr
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact reached_steady x _ h.1 u hu
theorem kept_start : Kept (G := G) GameState.init.2 [] := ⟨nofun, nofun, .nil⟩
theorem padsCancel : PadsCancel := fun G α A => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have fix (g : Oracles) : fixed g ((noted fun (_ : α) z => pure (decide (PadLeft z.2))).play A) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g (pure false : X Bool) true + 0 := by
    rw [play_noted]
    refine le_trans ((avg_le_avg fun r hr => ?_).trans_eq (avg_const _ 0)) bot_le
    have K := (noted_ends _ (startN G g) ⟨.refl, kept_start⟩ r hr).2
    have : ¬ PadLeft r.2.2 := fun ⟨d, n, h, bad⟩ => bad (by
      have P (j) (hj : j ∈ d.task.signers \ G.corrupt) := K.good _ (h j hj).1 (h j hj).2.2.2
      cases e : r.2.1.2.1.fast.pads.lookup d with
      | none =>
        have no (j) (hj : j ∈ d.task.signers \ G.corrupt) : False := by obtain ⟨v, hv, -⟩ := P j hj; rw [(h j hj).2.2.1, e] at hv; cases hv
        exact ⟨0, fun j hj => (no j hj).elim, sum_congr rfl fun j hj => (no j hj).elim⟩
      | some v =>
        refine ⟨fun j => (n j).whole v, fun j hj => ?_, ?_⟩
        · obtain ⟨v', hv, -, sh⟩ := P j hj
          rw [(h j hj).2.2.1, e] at hv; cases hv; exact sh
        · rw [sum_congr rfl fun j hj => show (n j).whole v - (n j).x = (n j).share + v j by rw [Note.whole, (h j hj).2.1, add_sub_cancel_right],
            sum_add_distrib, K.zero _ (Up.lookup_mem e), add_zero])
    simp [fixed_pure, this]
  have l := lazy_le Ora.law _ _ _ _ 0 fix
  rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg (show ¬ true = false from nofun)] at l
  rw [chance_eq]
  simp only [mul_zero, add_zero, nonpos_iff_eq_zero] at l
  exact (congrArg ENNReal.toReal l).trans ENNReal.toReal_zero
theorem noted_le (hG : G.Ok) (last : α → GameState G × List (Note G) → X Bool) (A : Adversary G α) (key : Bool)
    (h : ∀ g a z l, Reached g z → Kept z.2.1 l → z.2.2 = false → (key → ¬ z.2.1.BrokenAt g) → fixed g (last a (drop z, l)) true = 0) :
    (noted last).chance A ≤ checkError G + if key then checkError G + G.maxKeys / 2 ^ 146 else 0 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> A () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((noted last).play A) true ≤
      (if key then 1 else 0) * fixed g ((game inconsistent).play A') true + fixed g (pure false : X Bool) true + d := by
    rw [play_noted, show (game inconsistent).play A' = (watched fun a z => inconsistent a z.2).play A' from rfl, play_strict]
    refine le_trans ?_ (add_le_add le_self_add (lost_le (g := g) hG A))
    rw [← val_fst (t := startN G g), ← val_fst (t := startN G g)]
    simp only [Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_mul_left', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    have R := noted_ends _ (startN G g) ⟨.refl, kept_start⟩ r hr
    have := h g r.1 r.2.1 r.2.2 R.1 R.2
    have le := PMF.coe_le_one (fixed g (last r.1 (drop r.2.1, r.2.2))) true
    simp only [fixed_broken, drop] at this le ⊢
    by_cases l : r.2.1.2.2 <;> by_cases b : r.2.1.2.1.BrokenAt g <;> cases key <;> simp_all
    exact le.trans le_self_add
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := keyConsistent G A' hG
  rw [chance_eq] at w
  rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg (show ¬ true = false from nofun), add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) nb0).trans (le_add_of_nonneg_right (by positivity))
  rw [chance_eq]
  cases key
  · simp only [Bool.false_eq_true, if_false, zero_mul, zero_add, add_zero] at l ⊢
    exact (ENNReal.toReal_mono dt l).trans hd'
  · simp only [if_true, one_mul] at l ⊢
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt] at this
    exact this.trans ((add_le_add w hd').trans_eq (add_comm ..))
end MoulinHelped.SumsOpen
