import MoulinHelped.Proof.Approvals.WireNonce
import MoulinHelped.Proof.Approvals.WireStep
import MoulinHelped.Proof.CallWireParts
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteBlame.Road (reply_eq viewing sealing auditing stepping primed after')
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {I : GameState G → Prop} {s s' : Wires G} {z z' : GameState G}
  {c : ℕ} {l L : Link G} {x : Cut G} {common private' : Bytes}

abbrev Post (o : Oracles) (h : Bytes → Dig) (I : GameState G → Prop) (c : ℕ) (common private' : Bytes) (s : Wires G) (z : GameState G)
    (r : Option Bytes) (s' : Wires G) (z' : GameState G) : Prop := Tied o h I s' z' ∧ Wrote o h (.reply c common private') (s, z) r (s', z')
def ridOf (h : Bytes → Dig) (l : Link G) (common : Bytes) : Bytes :=
  if l.n = 0 then hashOf h "rid" (l.parts ++ pieces (.replicate (common.length / 64) 64) common) else l.sid
theorem stores_late {t : Task G} {j n} (u : Stores t j n) : t.attempts = 0 ∧ passAt t ≤ n := by
  cases t with
  | keygen => obtain rfl := u; exact ⟨rfl, by simp [passAt]⟩
  | batch => exact u.elim
  | reshare => obtain ⟨-, rfl⟩ := u; exact ⟨rfl, by simp [passAt]⟩
theorem after'_fields (t : Task G) (l₂ : Link G) (r : Broadcast G) (b n : List Step) :
    (after' t l₂ r b n).party = l₂.party ∧ (after' t l₂ r b n).parts = l₂.parts ∧ (after' t l₂ r b n).attempts = l₂.attempts ∧
    (after' t l₂ r b n).sid = l₂.sid ∧ (after' t l₂ r b n).digest = l₂.digest ∧
    (after' t l₂ r b n).task = (if b.length < n.length ∧ t.slots ≠ 0 then t.afterCommit else l₂.task) ∧
    (after' t l₂ r b n).n = (if b.length < n.length ∧ t.slots ≠ 0 then 17 else l₂.n) := by
  unfold after'; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem finish (hG : G.Ok) (i : Tied o h I s z) (m : s.links[c]? = some l) (op : l.isOpen) (cut : l.cut common private' = some x) {D r y b}
    (run : runAt z l.runBelow = some (l.party, D)) (u : I z') (S : Stepped z z' l.runBelow l.party D r y)
    (r₁ : r.sid = fun n : Fin 64 => (ridOf h l common).getD n 0) (r₂ : r.list = (l.common x { pk := fun _ => [] } 0 common).list)
    (e₁ : L.party = l.party) (e₂ : L.parts = l.parts) (e₃ : L.task = if z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0 then l.task.afterCommit else l.task)
    (e₄ : L.attempts = l.attempts) (e₅ : L.n = if z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0 then 17 else l.n + 1)
    (e₆ : L.sid = ridOf h l common) (e₇ : ∃ m, (l.attempts = 0 → m = none) ∧ let v := viewed (if l.n = 0 then ridOf h l common else l.digest) common m; L.digest = hashOf h v.1 v.2)
    (e₈ : L.runBelow = placed z z' l.runBelow) (e₉ : L.isOpen → Flew y) (full : Flew y → Stores l.task l.party l.n → 1 < b.length)
    (empty : ¬ Flew y → l.task.attempts = 0 → b.length ≤ 1) (links : s'.links = s.links.set c L) (ros : s'.committees = s.committees)
    (recs : ∀ x ∈ s'.stored, x ∈ s.stored ∨ x.2.1.length = 64 ∧ ∃ j, (j, x.2.2.1) ∈ pubs z') : Post o h I c common private' s z (some b) s' z' := by
  have R := i.rides l (List.mem_of_getElem? m)
  have rd := i.reads l (List.mem_of_getElem? m)
  obtain ⟨D', a₁, a₂, a₃⟩ := R.run
  obtain rfl : D = D' := (Prod.mk.inj (Option.some.inj (run.symm.trans a₁))).2
  have sync (t : l.task.attempts = 0) : D.past.length = l.n := a₃ op t
  have right (t : l.task.attempts = 0) (n : passAt l.task ≤ l.n) : ∃ e, l.runBelow = .inr e := by
    rcases v : l.runBelow with e | e
    exacts [by have := R.left op t (by rw [v]; rfl); omega, ⟨e, rfl⟩]
  have len : (ridOf h l common).length = 64 := by
    unfold ridOf; split_ifs with n
    exacts [hashOf_length .., R.rid n]
  have grow : pubs z ⊆ pubs z' := by
    have := S.pubs
    split_ifs at this
    · obtain ⟨_, v, -⟩ := this; rw [v]; exact List.subset_cons_self ..
    · rw [this]
  have plain (k0 : l.task.slots = 0) : L.task = l.task ∧ L.n = l.n + 1 := by
    rw [e₃, e₅, if_neg fun c => c.2 k0, if_neg fun c => c.2 k0]; exact ⟨rfl, rfl⟩
  have tt : L.task.attempts = l.task.attempts := by rw [e₃]; split_ifs <;> simp
  have nz : L.n ≠ 0 := by rw [e₅]; split_ifs <;> omega
  have tn : L.task = l.task ∧ L.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ L.task = l.task.afterCommit ∧ L.n = 17 := by
    by_cases g : z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0
    · exact .inr ⟨g.2, by rw [e₃, if_pos g], by rw [e₅, if_pos g]⟩
    · exact .inl ⟨by rw [e₃, if_neg g], by rw [e₅, if_neg g]⟩
  obtain ⟨d, d₁, d₂, d₃⟩ := S.ride
  have dt : d.task = L.task := by
    rw [d₂, e₃]; unfold turned
    by_cases g : z.2.runs.length < z'.2.runs.length
    · rw [if_pos g, Transcript.after_t, a₂]
      by_cases k0 : l.task.slots = 0
      · rw [if_neg fun c => c.2 k0, Task.after_plain k0]
      · rw [if_pos ⟨g, k0⟩]
    · rw [if_neg g, if_neg fun c => g c.1, a₂]
  have dp (k0 : l.task.slots = 0) (v : Flew y) : d = ⟨D.task, r :: D.past⟩ := by
    rw [d₃ v]; unfold turned; split_ifs
    · exact Transcript.after_plain (show D.task.slots = 0 by rw [a₂]; exact k0)
    · rfl
  have kp (g : z.2.runs.length < z'.2.runs.length) (k : l.task.slots ≠ 0) : l.party ∈ l.task.holders := by
    have nh := S.keeps g; rw [a₂] at nh
    have mo : l.party ∈ l.task.parties := by
      have := (Finset.mem_sdiff.1 rd.2.1).1; rwa [Task.new_packed k, Finset.union_empty] at this
    by_contra c; exact nh (Finset.mem_sdiff.2 ⟨mo, c⟩)
  have rdL : Reads o h (s', z') L := by
    by_cases g : z.2.runs.length < z'.2.runs.length ∧ l.task.slots ≠ 0
    · exact rd.turn hG (fun _ m => ros ▸ m) grow g.2 (kp g.1 g.2) e₁ e₂ (by rw [e₃, if_pos g])
    · exact rd.keep (fun _ m => ros ▸ m) grow e₁ e₂ (by rw [e₃, if_neg g])
  refine ⟨inv_set i m u links ros grow recs e₁ e₂ (tn.imp And.left fun u => ⟨u.1, u.2.1⟩) rdL
    ⟨⟨d, e₁ ▸ e₈ ▸ d₁, dt, fun v t => ?_⟩, fun v t w => ?_, fun t => e₄ ▸ R.tries (tt ▸ t), fun n => (nz n).elim, fun _ => e₆ ▸ len⟩
    S.runs (e₈ ▸ S.fresh.imp id And.right) (fun n => ⟨nz, e₆.trans (if_neg n)⟩) fun a ma n tz => (S.old a ma n).imp ?_ ?_, ros, S.began,
    fun c' n l₁ m₁ => ?_, .inr ⟨l, L, x, b, m, op, cut, rfl, links, e₁, e₂, tn, e₄, R.tries, e₆, e₆ ▸ e₇, fun mk v n => ?_, fun mk v n => ?_, ?_⟩⟩
  · have k0 := Task.plain_of_tries rd.1 (tt ▸ t)
    rw [dp k0 (e₉ v), (plain k0).2, ← sync (tt ▸ t)]; rfl
  · have k0 := Task.plain_of_tries rd.1 (tt ▸ t)
    have := S.left (e₉ v) (e₈ ▸ w); rw [(plain k0).2, (plain k0).1, ← sync (tt ▸ t), ← a₂]; exact this
  · rintro rfl
    have k0 := Task.plain_of_tries rd.1 (a₂ ▸ tz)
    refine ⟨e₁, (plain k0).1.trans a₂.symm, nz, ?_⟩
    show L.sid = List.ofFn r.sid
    rw [e₆, r₁]
    exact List.ext_getElem (by simp [len]) fun n a b => by rw [List.getElem_ofFn]; exact (List.getD_eq_getElem _ _ a).symm
  · rintro ⟨b', mb, n', v₁, v₂, v₃⟩
    exact ⟨b', mb, n', v₂ ▸ tz, fun l w => ⟨w.1.trans v₁, w.2.1.trans v₂, w.2.2.1, v₃ ▸ w.2.2.2⟩⟩
  · exact ⟨rho_keep (i.rides l₁ (List.mem_of_getElem? m₁)) fun v => S.runs _ v fun w => n (i.apart _ _ _ _ m₁ m w),
      list_keep (i.rides l₁ (List.mem_of_getElem? m₁)) fun v => S.runs _ v fun w => n (i.apart _ _ _ _ m₁ m w)⟩
  · have mk' : l.task.attempts = 0 ∧ passAt l.task = 23 := by revert mk; cases l.task <;> simp [Task.attempts, passAt]
    have k0 := Task.plain_of_tries rd.1 mk'.1
    obtain ⟨e, v'⟩ := right mk'.1 (by omega)
    have p : placed z z' l.runBelow = l.runBelow := S.fresh.resolve_right fun w => by rw [v'] at w; cases w.1
    rw [p, v', dp k0 (e₉ v)] at d₁; rw [v'] at run
    simp only [runAt, Sum.elim_inr] at d₁ run
    have := sync mk'.1
    have e' : L.runBelow = .inr e := by rw [e₈, p, v']
    simp only [rhoSeen, e', v', Sum.elim_inr, d₁, run, Option.elim_some]
    split_ifs with w
    · rw [reply_new (by omega), r₂, a₂]
    · rw [reply_old (by omega)]
  · have mk' : l.task.attempts = 0 ∧ passAt l.task = 23 := by revert mk; cases l.task <;> simp [Task.attempts, passAt]
    have k0 := Task.plain_of_tries rd.1 mk'.1
    obtain ⟨e, v'⟩ := right mk'.1 (by omega)
    have p : placed z z' l.runBelow = l.runBelow := S.fresh.resolve_right fun w => by rw [v'] at w; cases w.1
    rw [p, v', dp k0 (e₉ v)] at d₁; rw [v'] at run
    simp only [runAt, Sum.elim_inr] at d₁ run
    have := sync mk'.1
    have e' : L.runBelow = .inr e := by rw [e₈, p, v']
    simp only [listSeen, e', v', Sum.elim_inr, d₁, run, Option.elim_some]
    split_ifs with w
    · rw [reply_new (by omega), r₂]
    · rw [reply_old (by omega)]
  · have P := S.pubs
    by_cases st : Stores l.task l.party l.n
    · obtain ⟨t, n⟩ := stores_late st
      obtain ⟨e, v'⟩ := right t n
      rw [a₂, sync t, v'] at P
      by_cases f : Flew y
      · rw [if_pos ⟨rfl, st, f⟩] at P; rw [if_pos ⟨st, full f st⟩]
        rw [v'] at run; simp only [runAt, Sum.elim_inr] at run
        simpa only [rhoSeen, listSeen, v', Sum.elim_inr, run, Option.elim_some, a₂] using P
      · rw [if_neg fun w => f w.2.2] at P; rw [if_neg fun w => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le w.2 (empty f t))]; exact P
    · rw [if_neg fun w => st w.1]
      rw [if_neg fun w => st (by have := sync (a₂ ▸ (stores_late w.2.1).1); rw [← this, ← a₂]; exact w.2.1)] at P; exact P
structure Ready (h : Bytes → Dig) (l l₁ : Link G) (common : Bytes) : Prop where
  (seat : l₁.party = l.party) (parts : l₁.parts = l.parts) (t : l₁.task = l.task) (tries : l₁.attempts = l.attempts) (n : l₁.n = l.n + 1)
  (rid : l₁.sid = ridOf h l common)
  (dg : ∃ m, (l.attempts = 0 → m = none) ∧ let v := viewed (if l.n = 0 then ridOf h l common else l.digest) common m; l₁.digest = hashOf h v.1 v.2)
theorem list_eq {l₁ : Link G} (e : l₁.task = l.task) (s s' a a') : (l₁.common x s a common).list = (l.common x s' a' common).list := by
  simp only [Link.common, e]
theorem flew_deposits (l : Link G) (y : Response G) : Flew (l.deposits y) ↔ Flew y := by
  cases y <;> simp [Link.deposits, Flew]
theorem still_owing {l l₁ : Link G} (y : Ready h l l₁ common) (r : Broadcast G) :
    Still o h True (l₁.owing r) fun l₂ => Ready h l l₂ common ∧ l₂.runBelow = l₁.runBelow := by
  unfold Link.owing; split_ifs
  · exact still_bind (still_hash _ _) fun _ _ => still_map (still_down fun _ _ _ e => ⟨e, ⟨y.1, y.2, y.3, y.4, y.5, y.6, y.7⟩, rfl⟩)
  · exact still_pure ⟨⟨y.1, y.2, y.3, y.4, y.5, y.6, y.7⟩, rfl⟩
  · exact still_map (still_down fun _ _ _ e => ⟨e, ⟨y.1, y.2, y.3, y.4, y.5, y.6, y.7⟩, rfl⟩)
  · exact still_pure ⟨y, rfl⟩
theorem wp_stepping (ok : k.Ok) (C : Steps o I) (i : Tied o h I s z) (m : s.links[c]? = some l) (op : l.isOpen) (cut : l.cut common private' = some x)
    {bad fm a l₁ s₀} (y₁ : Ready h l l₁ common) (y₂ : l₁.runBelow = l.runBelow) (e₀ : s₀ = { s with links := s.links.set c { l with isOpen := false } }) :
    Wp o h (stepping l.task c x s common bad fm l₁ a) s₀ z (Post o h I c common private' s z) := by
  have R := i.rides l (List.mem_of_getElem? m)
  have rd := i.reads l (List.mem_of_getElem? m)
  obtain ⟨D, run, -⟩ := R.run
  unfold stepping
  have r₁ : (l₁.common x s a common).sid = fun n : Fin 64 => (ridOf h l common).getD n 0 := by rw [← y₁.rid]; rfl
  have r₂ := list_eq (x := x) (common := common) y₁.t s { pk := fun _ => [] } a 0
  have r₃ : (l₁.common x s a common).request.1 = [] := rfl
  have y₃ : Ready h l (primed x s common l₁ a) common := ⟨y₁.1, y₁.2, y₁.3, y₁.4, y₁.5, y₁.6, y₁.7⟩
  have y₄ : (primed x s common l₁ a).runBelow = l.runBelow := y₂
  dsimp only
  generalize l₁.common x s a common = r at r₁ r₂ r₃ ⊢
  generalize primed x s common l₁ a = l₀ at y₃ y₄ ⊢
  refine wp_then (sure := True) (still_owing y₃ _) (fun n => (n trivial).elim) fun l₂ ⟨y₃, y₄'⟩ => ?_
  replace y₄ : l₂.runBelow = l.runBelow := y₄'.trans y₄
  unfold Road.stepped
  refine wp_down ?_
  rintro before z₁ ⟨b₁, -, rfl⟩
  refine wp_down fun y z' d => ?_
  obtain ⟨u, S⟩ := stepped C i.core run ((congrArg (·.1) (Linking.Keep.marked_wave _ r)).trans r₃) (by rw [← y₄]; exact acts_step d)
  refine wp_down ?_
  rintro now z₂ ⟨n₁, n₂, rfl⟩
  have y₅ := after'_fields l.task l₂ r before.1 now.1
  have e₈ : (after' l.task l₂ r before.1 now.1).runBelow = placed z₁ z₂ l.runBelow := by rw [← y₄]; unfold placed; rw [← b₁, ← n₁]; rfl
  generalize after' l.task l₂ r before.1 now.1 = L at y₅ e₈ ⊢
  obtain ⟨f₁, f₂, f₄, f₆, f₇, f₃, f₅⟩ := y₅
  have e₃ : L.task = if z₁.2.runs.length < z₂.2.runs.length ∧ l.task.slots ≠ 0 then l.task.afterCommit else l.task := by rw [f₃, y₃.t, ← b₁, ← n₁]
  have e₅ : L.n = if z₁.2.runs.length < z₂.2.runs.length ∧ l.task.slots ≠ 0 then 17 else l.n + 1 := by rw [f₅, y₃.n, ← b₁, ← n₁]
  have tt : L.task.attempts = l.task.attempts := by rw [e₃]; split_ifs <;> simp
  have put (s₁ : Wires G) (links : s₁.links = s.links.set c { l with isOpen := false }) (ros : s₁.committees = s.committees)
      (recs : ∀ x ∈ s₁.stored, x ∈ s.stored ∨ x.2.1.length = 64 ∧ ∃ j, (j, x.2.2.1) ∈ pubs z₂) :
      Wp o h (L.put c (l₂.deposits y)) s₁ z₂ (Post o h I c common private' s z₁) := by
    refine wp_put (U := fun b => Stores l.task l.party l.n → 1 < b.length) _ _ _ (fun b _ => ?_) fun b' b op' v₁ v₂ v₃ =>
      finish (L := { L with last := b, isOpen := op' }) ok.1 i m op cut run u S ((Linking.Keep.marked_rid ..).trans r₁) ((Linking.Keep.marked_list ..).trans r₂) (f₁.trans y₃.seat) (f₂.trans y₃.parts) e₃
        (f₄.trans y₃.tries) e₅ (f₆.trans y₃.rid) (y₃.dg.imp fun _ u => ⟨u.1, f₇.trans u.2⟩) e₈ (fun w => (flew_deposits ..).1 (v₁ w))
        (fun w => v₂ ((flew_deposits ..).2 w)) (fun f t => v₃ (fun w => f ((flew_deposits ..).1 w)) (tt ▸ t))
        (by show s₁.links.set c _ = _; rw [links, List.set_set]) ros recs
    by_cases st : Stores l.task l.party l.n
    · have k0 : l.task.slots = 0 := Task.plain_of_tries rd.1 (stores_late st).1
      have t₁ : L.task = l.task := by rw [e₃, if_neg fun c => c.2 k0]
      have n₁' : L.n = l.n + 1 := by rw [e₅, if_neg fun c => c.2 k0]
      have e₁ : L.party = l.party := f₁.trans y₃.seat
      obtain ⟨S', F, w₁, w₂⟩ := stored_fields (l := L) ok.1 (t₁ ▸ rd.1) (by rw [e₁, t₁]; exact rd.2.1) (by rw [e₁, t₁]; exact st) n₁'
        ((f₄.trans y₃.tries) ▸ R.tries (stores_late st).1)
      exact (still_echo L b F w₁ w₂).mono fun _ w _ => w
    · exact (still_message L b).mono fun _ _ w => (st w).elim
  subst e₀
  by_cases g : before.2.length < now.2.length
  · rw [if_pos g]
    refine wp_modify (put _ rfl rfl fun x w => ?_)
    rcases List.mem_append.1 w with w | w
    · obtain ⟨y, w', rfl⟩ := List.mem_map.1 w
      exact .inr ⟨let ⟨_, _, u⟩ := y₃.dg; (congrArg List.length u).trans (hashOf_length ..), y.1, by have := List.mem_of_mem_take w'; rw [n₂] at this; exact this⟩
    · exact .inl w
  · rw [if_neg g]; exact put _ rfl rfl fun _ => .inl
theorem still_facts (l : Link G) (x s common) : Still o h True (l.facts x s common) fun m => l.attempts = 0 → m = none := by
  unfold Link.facts; split_ifs with u
  exacts [still_map (still_down fun _ _ _ e => ⟨e, fun v => (u.2 v).elim⟩), still_pure fun v => (u.2 v).elim, still_pure fun _ => rfl]
theorem wp_testing (ok : k.Ok) (C : Steps o I) (i : Tied o h I s z) (m : s.links[c]? = some l) (op : l.isOpen) (cut : l.cut common private' = some x)
    {s₀} (e₀ : s₀ = { s with links := s.links.set c { l with isOpen := false } }) (no : Post o h I c common private' s z none s₀ z) :
    Wp o h (Road.testing k c x s common l) s₀ z (Post o h I c common private' s z) := by
  have audit {bad fm rid l₁} (y₁ : Ready h l l₁ common) (y₂ : l₁.runBelow = l.runBelow) :
      Wp o h (auditing l.task c x s common bad fm rid l₁) s₀ z (Post o h I c common private' s z) := by
    unfold auditing
    by_cases g : l₁.n = 3 ∧ l.task.attempts ≠ 0
    · rw [if_pos g]; exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => wp_stepping ok C i m op cut y₁ y₂ e₀
    · rw [if_neg g]; exact wp_stepping ok C i m op cut y₁ y₂ e₀
  have view {bad rid} (e : rid = ridOf h l common) : Wp o h (viewing k c x s common bad l rid) s₀ z (Post o h I c common private' s z) := by
    unfold viewing
    refine wp_then (sure := True) (still_facts l x s common) (fun n => (n trivial).elim) fun fm hm => ?_
    unfold sealing
    refine wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun dg v => ?_
    dsimp only
    by_cases n : l.n + 1 = 1
    · rw [if_pos n]
      refine wp_then (still_keyed _ _ _ _) (fun _ => no) ?_
      rintro _ ⟨keys, runs, apart, rfl⟩
      exact audit ⟨rfl, rfl, rfl, rfl, rfl, e, fm, hm, e ▸ v⟩ rfl
    · rw [if_neg n]; exact audit ⟨rfl, rfl, rfl, rfl, rfl, e, fm, hm, e ▸ v⟩ rfl
  unfold Road.testing
  refine wp_then (sure := True) (still_spoiled _ _) (fun n => (n trivial).elim) fun bad _ => ?_
  by_cases n : l.n = 0
  · rw [if_pos n]
    refine wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun rid v => view ?_
    rw [v, nonces_eq (i.reads l (List.mem_of_getElem? m)).1 n ((i.rides l (List.mem_of_getElem? m)).zero n).1 cut]
    exact (if_pos n).symm
  · rw [if_neg n]; exact view (if_neg n).symm
theorem wp_reply (ok : k.Ok) (C : Steps o I) (i : Tied o h I s z) (c common private') :
    Wp o h (MoulinHelped.act k (.reply c common private')) s z (Post o h I c common private' s z) := by
  refine wp_get ?_
  split
  swap
  · rename_i n
    exact wp_fail ⟨i, rfl, fun _ _ => id, fun _ _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, .inl rfl, fun l m => (n l m).elim⟩⟩
  rename_i l m
  rw [reply_eq]
  by_cases op : l.isOpen = true
  swap
  · exact wp_get (wp_need ⟨i, rfl, fun _ _ => id, fun _ _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, .inl rfl, fun l' m' => by
      rw [show s.links[c]? = some l' from m'] at m; cases m; simpa using op⟩⟩ fun v => (op v).elim)
  have no : Post o h I c common private' s z none { s with links := s.links.set c { l with isOpen := false } } z :=
    ⟨inv_close i m, rfl, fun _ _ => id, fun _ _ _ _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, .inr ⟨l, m, rfl⟩, fun l' m' => by
      rw [Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 m).1] at m'; cases m'; rfl⟩⟩
  refine wp_get ?_
  rw [show need' (G := G) (l.isOpen = true) = pure () from if_pos op]
  show Wp o h ((l.cut common private').elim failure _) { s with links := s.links.set c { l with isOpen := false } } z _
  rcases cut : l.cut common private' with _ | x
  · exact wp_fail no
  have test := wp_testing ok C i m op cut rfl no
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test, wp_then (sure := True) (still_entry _ _ _) (fun n => (n trivial).elim) fun _ _ => wp_need no fun _ => test]
end MoulinHelped.Approvals.Wire
