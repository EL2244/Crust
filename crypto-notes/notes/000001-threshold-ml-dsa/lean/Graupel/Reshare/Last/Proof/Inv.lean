import Graupel.Reshare.Last.Proof.Track
open Common.Hop
/-! # The test of the last tags: the shadow follows the stores -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Tab avg avg_pure laws right)
open Common.Hop (val raise)
open Common (Nothing Layer Game via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono avg_serve)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {F : Prims E L kem.CT} (C : Finset (Seat L))

def Linked (a : Shown L CT) (o : Role L) (rid : Digest) (made : Number → Hidden L CT) : Prop :=
  a.q = o.q ∧ a.me = o.me ∧ a.rid = rid ∧ ∀ k, o.q.Keyed o.me k → (made k).getRight? = a.names k
/-- The shadow of a run fits its state, its waiting capsules and its keys. -/
def Fit (a : Option (Shown L CT)) (sent : Number → Option (CT × Hidden L CT × Seat L)) (made : Number → Hidden L CT) : Stage L → Prop
  | .idle => True
  | .greeted o tid _ => ∃ b ∈ a, b.q = o.q ∧ b.me = o.me ∧ b.tid = tid ∧ ∀ k, o.q.Keyed o.me k →
      ∃ c h, sent k = some (c, h, o.q.seat k) ∧ b.sent k = some c ∧ (h.isRight ↔ o.q.seat k ∉ C)
  | .joined o rid | .added o rid .. => ∃ b ∈ a, Linked b o rid made
  | .weighed o rid view .. | .listed o rid view .. => ∃ b ∈ a, Linked b o rid made ∧ b.view = view
variable (G : (z : Oracles ⊕ Spot L kem.CT) → Cells L kem.CT z)
/-- The shadow of a machine that stored fits its record, and the run has ended. -/
def Held (began : ℕ → Prop) (runs : ℕ → Stage L) (made : ℕ → Number → Hidden L CT) :
    Option (Due L) → Option (Shown L CT × Digest × (Number → Hidden L CT)) → Prop
  | none, none => True
  | some d, some y => y.1.q = d.o.q ∧ y.1.me = d.o.me ∧ y.1.rid = d.rid ∧ y.2.1 = d.handle ∧
      (∀ k, d.o.q.New k → k ≠ d.o.me → y.2.2 k = made d.run k) ∧ runs d.run = .idle ∧ began d.run
  | _, _ => False
structure Follows (S : Shadow L kem.CT) (core : Seat L → Core E L) (began : Seat L → ℕ → Prop) (u : Dues L) (v : Vault L kem.CT) : Prop where
  runs : ∀ i r, Fit C (S.run i r) ((v.ring i).sent r) ((v.ring i).made r) ((core i).runs r)
  caps : ∀ e, e ∈ v.caps ↔ e ∈ S.caps
  tags : ∀ n x, x.name = .stored → ((n, x) ∈ v.sent ↔ ∃ y, ((n, x), y) ∈ S.tags)
  vals : ∀ e ∈ S.tags, e.2 = G (.inr (.inl e.1.1, .tag e.1.2))
  dues : ∀ i, Held (began i) (core i).runs (v.ring i).made (u i) (S.kept i)
variable {C G} {S S' : Shadow L kem.CT} {core : Seat L → Core E L} {began began' : Seat L → ℕ → Prop} {u u' : Dues L} {v v' : Vault L kem.CT}
  {i : Seat L} {r : ℕ} {c : Core E L} {names : L.Place → Digest}
theorem Held.mono {b b' : ℕ → Prop} {runs runs' : ℕ → Stage L} {made made' : ℕ → Number → Hidden L CT} {d y} (h : Held b runs made d y)
    (e : ∀ a, b a → runs a = .idle → b' a ∧ runs' a = .idle ∧ made' a = made a) : Held b' runs' made' d y := by
  cases d <;> cases y <;> try exact h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨e1, e2, e3⟩ := e _ h7 h6
  exact ⟨h1, h2, h3, h4, e3 ▸ h5, e2, e1⟩
/-- A step in run r of machine i leaves all other runs as they are. -/
theorem Follows.step (h : Follows C G S core began u v) (grow : ∀ j a, began j a → began' j a) (runs : ∀ a ≠ r, c.runs a = (core i).runs a)
    (ring : ∀ j a, ¬ (j = i ∧ a = r) → (v'.ring j).sent a = (v.ring j).sent a ∧ (v'.ring j).made a = (v.ring j).made a)
    (seen : ∀ j a, ¬ (j = i ∧ a = r) → S'.run j a = S.run j a) (fit : Fit C (S'.run i r) ((v'.ring i).sent r) ((v'.ring i).made r) (c.runs r))
    (caps : ∀ e, e ∈ v'.caps ↔ e ∈ S'.caps) (tags : ∀ n x, x.name = .stored → ((n, x) ∈ v'.sent ↔ ∃ y, ((n, x), y) ∈ S'.tags))
    (vals : ∀ e ∈ S'.tags, e.2 = G (.inr (.inl e.1.1, .tag e.1.2))) (other : ∀ j ≠ i, u' j = u j ∧ S'.kept j = S.kept j)
    (own : Held (began' i) c.runs (v'.ring i).made (u' i) (S'.kept i)) : Follows C G S' (update core i c) began' u' v' := by
  refine ⟨fun j a => ?_, caps, tags, vals, fun j => ?_⟩
  · by_cases e : j = i ∧ a = r
    · obtain ⟨rfl, rfl⟩ := e; rwa [update_self]
    rw [seen j a e, (ring j a e).1, (ring j a e).2]
    by_cases b : j = i
    · subst b; rw [update_self, runs a fun z => e ⟨rfl, z⟩]; exact h.runs j a
    · rw [update_of_ne b]; exact h.runs j a
  · by_cases b : j = i
    · subst b; rwa [update_self]
    · rw [update_of_ne b, (other j b).1, (other j b).2]
      exact (h.dues j).mono fun a x y => ⟨grow j a x, y, (ring j a fun z => b z.1).2⟩
theorem Follows.own (h : Follows C G S core began u v) (grow : ∀ j a, began j a → began' j a) (runs : ∀ a ≠ r, c.runs a = (core i).runs a)
    (ring : ∀ j a, ¬ (j = i ∧ a = r) → (v'.ring j).sent a = (v.ring j).sent a ∧ (v'.ring j).made a = (v.ring j).made a)
    (here : began i r → (core i).runs r = .idle → c.runs r = .idle ∧ (v'.ring i).made r = (v.ring i).made r) :
    Held (began' i) c.runs (v'.ring i).made (u i) (S.kept i) :=
  (h.dues i).mono fun a x y => ⟨grow i a x, by
    by_cases e : a = r
    · subst e; exact here x y
    · exact ⟨(runs a e).trans y, (ring i a fun z => e z.2).2⟩⟩
theorem put_other {a : Shown L CT} {S : Shadow L CT} (j b) (e : ¬ (j = i ∧ b = r)) : (S.put i r a).run j b = S.run j b := by
  unfold Shadow.put
  by_cases z : j = i
  · subst z; simp only [update_self]; exact update_of_ne (fun w => e ⟨rfl, w⟩) ..
  · simp only [update_of_ne z]
theorem put_self {a : Shown L CT} {S : Shadow L CT} : (S.put i r a).run i r = some a := by simp [Shadow.put]
theorem after_mute {x y} (h : Mute y) : S.after F C names i r x y = (y, S) := by
  unfold Shadow.after
  split <;> first | rfl | exact h.elim

/-! ## A quiet step -/
theorem Follows.quiet (h : Follows C G S core began u v) (grow : ∀ j a, began j a → began' j a) {x} {y : Moved E L kem.CT}
    (runs : ∀ a ≠ r, y.2.runs a = (core i).runs a) (still : Still v v') (moves : Moves F (core i) r x y) :
    (S.after F C names i r x y.1).1 = y.1 ∧ (∀ t, y.1 ≠ .inr (.stored t)) ∧
      Follows C G (S.after F C names i r x y.1).2 (update core i y.2) began' u v' := by
  have ring (j a) : (v'.ring j).sent a = (v.ring j).sent a ∧ (v'.ring j).made a = (v.ring j).made a :=
    ⟨congrFun (still.2.1 j).1 a, congrFun (still.2.1 j).2 a⟩
  have fit := h.runs i r
  rw [← (ring i r).1, ← (ring i r).2] at fit
  rcases moves with ⟨mute, moved⟩ | ⟨o, rid, p, b, z, t, w, now, rfl, said, next⟩
  · rw [after_mute mute]
    refine ⟨rfl, fun t e => by rw [e] at mute; exact mute, h.step grow runs (fun j a _ => ring j a) (fun _ _ _ => rfl) ?_ (still.1 ▸ h.caps)
      (fun n x e => (still.2.2 n x e).trans (h.tags n x e)) h.vals (fun _ _ => ⟨rfl, rfl⟩)
      (h.own grow runs (fun j a _ => ring j a) fun _ idle => ⟨?_, (ring i r).2⟩)⟩
    · rcases moved with e | e | ⟨_, _, _, _, a, e⟩ | ⟨_, _, _, _, _, _, _, a, e⟩ <;> rw [e]
      exacts [fit, trivial, by rwa [a] at fit, by rwa [a] at fit]
    · rcases moved with e | e | ⟨_, _, _, _, a, e⟩ | ⟨_, _, _, _, _, _, _, a, e⟩
      exacts [e.trans idle, e, (nomatch idle.symm.trans a), (nomatch idle.symm.trans a)]
  · rw [now] at fit
    obtain ⟨a, ea, linked⟩ := fit
    simp only [said, Shadow.after, Option.mem_def.1 ea, Option.elim]
    refine ⟨trivial, nofun, h.step grow runs (fun j a _ => ring j a) put_other ?_ (still.1 ▸ h.caps)
      (fun n x e => (still.2.2 n x e).trans (h.tags n x e)) h.vals (fun _ _ => ⟨rfl, rfl⟩)
      (h.own grow runs (fun j a _ => ring j a) fun _ idle => nomatch idle.symm.trans now)⟩
    rw [next]
    exact ⟨_, put_self, linked, by rw [← linked.2.2.1]⟩

/-! ## Round 1 -/
theorem ring_at {α : Type} {g : Named L kem.CT} (f : Named L kem.CT → ℕ → Number → α) (e : v'.ring = update v.ring i g) {k y}
    (z : f g = put (f (v.ring i)) r k y) (j a b) :
    f (v'.ring j) a b = if j = i ∧ a = r ∧ b = k then y else f (v.ring j) a b := by
  rw [e]
  by_cases c₁ : j = i
  · subst c₁
    rw [update_self, z, put]
    by_cases c₂ : a = r
    · subst c₂; by_cases c₃ : b = k <;> simp [c₃]
    · simp [c₂]
  · simp [c₁]
theorem ring_same {α : Type} {g : Named L kem.CT} (f : Named L kem.CT → α) (e : v'.ring = update v.ring i g) (z : f g = f (v.ring i)) (j) :
    f (v'.ring j) = f (v.ring j) := by
  rw [e]
  by_cases c₁ : j = i
  · subst c₁; rwa [update_self]
  · rw [update_of_ne c₁]
theorem Follows.greet (h : Follows C G S core began u v) (grow : ∀ j a, began j a → began' j a) (hi : i ∉ C) (new : ¬ began i r)
    (named : (core i).names = names) (g new' sg d) : let q : Request L := ⟨.ofNat _ g.com.label, d, sg, .ofNat _ new'.label⟩
    Trk F C i (Prod.map .inr id <$> greet (core i) r q (if i.1 = q.old then oldNo i.2 else newNo i.2)) v fun (y : Moved E L kem.CT) v' =>
      let z := S.after F C names i r (.inl (.reshare g new' (.inr (sg, d)))) y.1
      z.1 = y.1 ∧ (∀ t, y.1 ≠ .inr (.stored t)) ∧ Follows C G z.2 (update core i y.2) began' u v' := by
  intro q
  generalize hme : (if i.1 = q.old then oldNo i.2 else newNo i.2) = me
  refine Trk.map (P := fun y v' => ∃ n sent f, y = (.greeting n sent, (core i).put r (.greeted ⟨q, me, f⟩ (F.hash (.inr (q.task names))) n)) ∧
    (∀ j a, ¬ (j = i ∧ a = r) → (v'.ring j).sent a = (v.ring j).sent a) ∧ (∀ j, (v'.ring j).made = (v.ring j).made) ∧
    (∀ n x, x.name = .stored → ((n, x) ∈ v'.sent ↔ (n, x) ∈ v.sent)) ∧
    (∀ e, e ∈ v'.caps ↔ e ∈ v.caps ∨ ∃ k, q.seat k ∉ C ∧ sent k = some e.2 ∧ e.1 = q.seat k) ∧
    ∀ k, q.Keyed me k → ∃ c h, (v'.ring i).sent r k = some (c, h, q.seat k) ∧ sent k = some c ∧ (h.isRight ↔ q.seat k ∉ C)) ?_ ?_
  · rintro f - n v₁ (still : Still v v₁)
    refine (trk_each (fun (y : Number → Option (Option kem.CT)) v' =>
      (∀ j a, ¬ (j = i ∧ a = r) → (v'.ring j).sent a = (v.ring j).sent a) ∧ (∀ j, (v'.ring j).made = (v.ring j).made) ∧
      (∀ n x, x.name = .stored → ((n, x) ∈ v'.sent ↔ (n, x) ∈ v.sent)) ∧
      (∀ e, e ∈ v'.caps ↔ e ∈ v.caps ∨ ∃ k, q.seat k ∉ C ∧ y k = some (some e.2) ∧ e.1 = q.seat k) ∧
      ∀ k b, y k = some b → q.Keyed me k → ∃ c h, (v'.ring i).sent r k = some (c, h, q.seat k) ∧ b = some c ∧ (h.isRight ↔ q.seat k ∉ C))
      (fun k y w free ⟨a1, a2, a3, a4, a5⟩ => ?_)
      ⟨fun j a _ => congrFun (still.2.1 j).1 a, fun j => (still.2.1 j).2, still.2.2, by simp [still.1], nofun⟩).bind
      fun sent v' ⟨a1, a2, a3, a4, a5⟩ => ⟨n, sent, f, by rw [named], a1, a2, a3, by simpa using a4, fun k key => a5 k _ rfl key⟩
    have old {j b} (e : y j = some b) : j ≠ k := fun z => by rw [z, free] at e; cases e
    split_ifs with key
    · rintro c w' ⟨b1, b2, hid, b3, b4⟩
      have sent := ring_at (r := r) (·.sent) b4 rfl
      refine ⟨fun j a e => (funext fun b => (sent j a b).trans (if_neg fun z => e ⟨z.1, z.2.1⟩)).trans (a1 j a e),
        fun j => (ring_same (·.made) b4 rfl j).trans (a2 j), b2 ▸ a3, fun e => ?_, fun j b e key' => ?_⟩
      · rw [b1]
        have split : (∃ j, q.seat j ∉ C ∧ update y k (some (some c)) j = some (some e.2) ∧ e.1 = q.seat j) ↔
            (q.seat k ∉ C ∧ e = (q.seat k, c)) ∨ ∃ j, q.seat j ∉ C ∧ y j = some (some e.2) ∧ e.1 = q.seat j := by
          constructor
          · rintro ⟨j, x1, x2, x3⟩
            by_cases z : j = k
            · subst z; rw [update_self] at x2; cases x2; exact .inl ⟨x1, Prod.ext x3 rfl⟩
            · rw [update_of_ne z] at x2; exact .inr ⟨j, x1, x2, x3⟩
          · rintro (⟨x1, rfl⟩ | ⟨j, x1, x2, x3⟩)
            exacts [⟨k, x1, update_self .., rfl⟩, ⟨j, x1, (update_of_ne (old x2) ..).trans x2, x3⟩]
        rw [split]
        split_ifs with shut
        · rw [List.mem_cons, a4, and_iff_right shut.2]; exact or_left_comm
        · rw [a4, or_iff_right fun z : _ ∧ _ => shut ⟨hi, z.1⟩]
      · by_cases z : j = k
        · subst z
          rw [update_self] at e; cases e
          exact ⟨c, hid, (sent ..).trans (if_pos ⟨rfl, rfl, rfl⟩), rfl, b3.trans ⟨(·.2), fun z => ⟨hi, z⟩⟩⟩
        · rw [update_of_ne z] at e
          rw [sent, if_neg fun w => z w.2.2]
          exact a5 j b e key'
    · refine ⟨a1, a2, a3, fun e => (a4 e).trans (or_congr_right (exists_congr fun j => ?_)), fun j b e key' => ?_⟩
      · by_cases z : j = k
        · subst z; simp [free]
        · rw [update_of_ne z]
      · exact a5 j b ((update_of_ne (fun z : j = k => key (z ▸ key')) ..).symm.trans e) key'
  · rintro _ v' ⟨n, sent, f, rfl, a1, a2, a3, a4, a5⟩
    have runs (a) (e : a ≠ r) : ((core i).put r (.greeted ⟨q, me, f⟩ (F.hash (.inr (q.task names))) n)).runs a = (core i).runs a :=
      update_of_ne e ..
    have ring (j a) (e : ¬ (j = i ∧ a = r)) := And.intro (a1 j a e) (congrFun (a2 j) a)
    refine ⟨rfl, nofun, h.step grow runs ring put_other ?_ (fun e => ?_) (fun n x e => (a3 n x e).trans (h.tags n x e)) h.vals
      (fun _ _ => ⟨rfl, rfl⟩) (h.own grow runs ring fun b _ => (new b).elim)⟩
    · simp only [Prod.map, id, Core.put, update_self]
      exact ⟨_, put_self, rfl, hme, rfl, a5⟩
    · rw [a4, h.caps]
      refine Iff.trans ?_ (List.mem_append.trans or_comm).symm
      refine or_congr_right ?_
      simp only [List.mem_filterMap, List.mem_finRange, true_and]
      refine exists_congr fun k => ?_
      show _ ↔ (if q.seat k ∈ C then none else (sent k).map (q.seat k, ·)) = some e
      split_ifs with z
      · simp [z]
      · obtain ⟨e1, e2⟩ := e
        cases sent k <;> simp [z, eq_comm, and_comm]

/-! ## Round 2 -/
theorem Follows.join (h : Follows C G S core began u v) (grow : ∀ j a, began j a → began' j a) (hi : i ∉ C) {o tid n w got}
    (now : (core i).runs r = .greeted o tid n) (full : On (o.q.Keyed o.me) got) :
    Trk F C i (Prod.map .inr id <$> joining (core i) r o tid w got) v fun (y : Moved E L kem.CT) v' =>
      let z := S.after F C names i r (.inr (.inr (.greetings w got))) y.1
      z.1 = y.1 ∧ (∀ t, y.1 ≠ .inr (.stored t)) ∧ Follows C G z.2 (update core i y.2) began' u v' := by
  have fit := h.runs i r
  rw [now] at fit
  obtain ⟨a, ea, e1, e2, e3, sent⟩ := fit
  have tags (rid) : Law.Calls busy (o.tags r o.q.Old rid .joined rid : Steps E L kem.CT _) 0 :=
    free_whenever fun _ => free_call (by simp [busy, late, Role.tagIn])
  let want (k : Number) := if a.q.seat k ∈ C then none else (a.sent k).bind fun c => (got k).map fun c' => a.name ((i, c') ∈ S.caps) k c c'
  refine Trk.map (P := fun y v' => ∃ t, y = (.tags t, (core i).put r (.joined o (F.hash (.inr (.run tid w))))) ∧
    (∀ j b, ¬ (j = i ∧ b = r) → (v'.ring j).sent b = (v.ring j).sent b ∧ (v'.ring j).made b = (v.ring j).made b) ∧ v'.caps = v.caps ∧
    (∀ n x, x.name = .stored → ((n, x) ∈ v'.sent ↔ (n, x) ∈ v.sent)) ∧
    ∀ k, o.q.Keyed o.me k → ((v'.ring i).made r k).getRight? = want k) ?_ ?_
  · refine (trk_each (fun (y : Number → Option Unit) v' =>
      (∀ j b, ¬ (j = i ∧ b = r) → (v'.ring j).sent b = (v.ring j).sent b ∧ (v'.ring j).made b = (v.ring j).made b) ∧ v'.caps = v.caps ∧
      v'.sent = v.sent ∧ (∀ k, y k = none → (v'.ring i).sent r k = (v.ring i).sent r k) ∧
      ∀ k, y k ≠ none → o.q.Keyed o.me k → ((v'.ring i).made r k).getRight? = want k)
      (fun k y w free ⟨a1, a2, a3, a4, a5⟩ => ?_) ⟨fun _ _ _ => ⟨rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, fun _ e => (e rfl).elim⟩).bind
      fun _ v₁ ⟨a1, a2, a3, _, a5⟩ => (trk_quiet (tags _)).map
        fun t v' still => ⟨t, rfl, fun j b e => ⟨(congrFun (still.2.1 j).1 b).trans (a1 j b e).1, (congrFun (still.2.1 j).2 b).trans (a1 j b e).2⟩,
          still.1.trans a2, a3 ▸ still.2.2, fun k key => (still.2.1 i).2 ▸ a5 k nofun key⟩
    cases e : got k with
    | none =>
      have no : ¬ o.q.Keyed o.me k := fun key => by simpa [e] using (full k).2 key
      refine ⟨a1, a2, a3, fun j z => a4 j ?_, fun j z key => a5 j ?_ key⟩
      · by_cases b : j = k
        · exact b ▸ free
        · rwa [update_of_ne b] at z
      · rwa [update_of_ne fun b : j = k => no (b ▸ key)] at z
    | some c' =>
      have key : o.q.Keyed o.me k := (full k).1 (by rw [e]; rfl)
      obtain ⟨c, hid, s1, s2, s3⟩ := sent k key
      rintro _ w' ⟨b1, b2, b3⟩
      obtain ⟨made, m1, m2⟩ := b3 hi key.1.symm c hid _ ((a4 k free).trans s1)
      have sent := ring_at (r := r) (·.sent) m2 rfl
      have mades := ring_at (r := r) (·.made) m2 rfl
      refine ⟨fun j b z => ⟨(funext fun l => (sent j b l).trans (if_neg fun x => z ⟨x.1, x.2.1⟩)).trans (a1 j b z).1,
        (funext fun l => (mades j b l).trans (if_neg fun x => z ⟨x.1, x.2.1⟩)).trans (a1 j b z).2⟩, b1.trans a2, b2.trans a3,
        fun j z => ?_, fun j z key' => ?_⟩
      · have b : j ≠ k := fun b => by rw [b, update_self] at z; cases z
        rw [update_of_ne b] at z
        rw [sent, if_neg fun x => b x.2.2]
        exact a4 j z
      · by_cases b : j = k
        · subst b
          rw [mades, if_pos ⟨rfl, rfl, rfl⟩, m1]
          simp only [want, e1, s2, e, s3, a2, h.caps, Option.bind_some, Option.map_some, ite_not, Shown.name, naming, e2, e3]
        · rw [update_of_ne b] at z
          rw [mades, if_neg fun x => b x.2.2]
          exact a5 j z key'
  · rintro _ v' ⟨t, rfl, a1, a2, a3, a4⟩
    have runs (b) (e : b ≠ r) : ((core i).put r (.joined o (F.hash (.inr (.run tid w))))).runs b = (core i).runs b := update_of_ne e ..
    simp only [Prod.map, Shadow.after, Option.mem_def.1 ea, Option.elim, id]
    refine ⟨trivial, nofun, h.step grow runs a1 put_other ?_ (a2 ▸ h.caps) (fun n x e => (a3 n x e).trans (h.tags n x e)) h.vals
      (fun _ _ => ⟨rfl, rfl⟩) (h.own grow runs a1 fun _ idle => nomatch idle.symm.trans now)⟩
    simp only [Core.put, update_self]
    exact ⟨_, put_self, e1, e2, by rw [← e3], a4⟩
end Graupel.Reshare.Out.Late
