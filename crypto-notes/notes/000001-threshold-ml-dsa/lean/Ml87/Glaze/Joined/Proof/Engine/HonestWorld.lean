import Ml87.Glaze.Joined.Proof.Engine.HonestTail
import Ml87.Glaze.Joined.Statement.Driver
-- A copy of `Glaze.Joined.Proof.Engine.HonestWorld` at the constants of ML-DSA-87.
/-! # Rounds of honest members in the engine's game -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Mode World Crs PartyProg Got Sent Task Echo Moves Var)
open Moulin.Engine.Redraw (runAfter tagsAfter after_eq)
open MoulinUnaided.Engine.Witness.Enter (Stop)
variable {G : Setup} {ρ : Moulin.Engine.Rules G} {s : Crs G} {t : Task G} {w w' : World G}

abbrev Halted (G : Setup) := Stop G (Option (Ended G))
def bodyOf (y : Halted G) : Moulin.Engine.Body G := y.elim (fun _ => {}) (·.1.body)
def echoOf (y : Halted G) : Option Echo := y.elim (fun _ => some .final) (·.1.echo)
def Alive (y : Halted G) : Prop := y ≠ .inl none ∧ ∀ q, y = .inr q → Calm q.1
def resume (y : Halted G) : PartyProg G (Option (Ended G)) := y.elim .ret fun q => .ask (.send q.1) q.2
theorem Trace.resume {p l} {y : Halted G} (h : Trace p l y) : ∃ y', Hop₁ p y' ∧ Trace (resume y') l y := by
  cases h with
  | stop h => exact ⟨_, h, .stop (by cases y; exacts [.ret _, .fly ..])⟩
  | fly h t => exact ⟨_, h, .fly (.fly ..) t⟩
theorem resume_nil {y y' : Halted G} (h : Trace (resume y) [] y') : y' = y := by cases h with | stop h => cases y <;> cases h <;> rfl
theorem resume_cons {y y' : Halted G} {m r l} (h : Trace (resume y) ((m, r) :: l) y') : ∃ k, y = .inr (m, k) ∧ Trace (k r) l y' := by
  cases h with | fly h t => cases y <;> cases h; exact ⟨_, rfl, t⟩
variable (t) in
structure Placed (a : Lane G) (j : Moulin.Engine.Party G) (cs : List (Moulin.Engine.Common G)) (y : Halted G) : Prop where
  (party : a.party = j) (dg : a.dg = (t, cs)) (given : a.given = 0) (rest : a.rest = none) (kept : a.kept = y.elim id fun _ => none)
  wait : a.wait = y.elim (fun _ => none) fun q => some (q.1.echo, q.2)
variable (t) in
def Marked (w : World G) (j : Moulin.Engine.Party G) (cs : List (Moulin.Engine.Common G)) (y : Halted G) : Prop :=
  ∀ e ∈ echoOf y, j ∈ e.senders t → ∃ τ ∈ w.tags, τ.party = j ∧ τ.echo = e ∧ τ.dg = (t, cs)
def Level (w : World G) : Prop := (∀ τ ∈ w.tags, τ.dealing = 0 ∧ ∀ c ∈ τ.coin, c = (0, 0, 1, 0)) ∧ w.passed = []
theorem landed (hl : Level w) {c : ℕ} {a : Lane G} {y : Halted G} (hc : c < w.runs.length) (ht : a.dg.1 = t) (hg : a.given = 0) (hr : a.rest = none) (hk : a.kept = none) (al : Alive y) :
    let u := w.after (Moulin.Engine.real ρ s : Mode (bare G)) c a y
    u.1.map (·.1) = some (bodyOf y) ∧ Level u.2 ∧ (∃ b, u.2.runs = w.runs.set c b ∧ Placed t b a.party a.dg.2 y) ∧ Marked t u.2 a.party a.dg.2 y ∧ w.tags ⊆ u.2.tags := by
  subst ht
  rcases y with (_ | κ) | ⟨m, k⟩
  · exact absurd rfl al.1
  · have e : w.after (Moulin.Engine.real ρ s : Mode (bare G)) c a (.inl (some κ)) = _ := if_neg id
    dsimp only; rw [e]
    refine ⟨rfl, ⟨List.forall_mem_cons.2 ⟨⟨rfl, nofun⟩, hl.1⟩, hl.2⟩, ⟨_, rfl, rfl, rfl, hg, hr, rfl, rfl⟩, fun e he _ => ⟨_, .head _, rfl, Option.some.inj he, rfl⟩, List.subset_cons_self ..⟩
  · have c := al.2 _ rfl
    refine ⟨rfl, ⟨fun τ h => (List.mem_append.1 h).elim (fun h => ?_) (hl.1 τ), hl.2⟩, ⟨_, rfl, rfl, rfl, hg, hr, hk, rfl⟩, fun e he hj => ?_, List.subset_append_right ..⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact ⟨c.1, c.2.1⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨e, Option.mem_toList.2 (Option.mem_filter_iff.2 ⟨he, decide_eq_true hj⟩), rfl⟩), rfl, rfl, rfl⟩
theorem step_reply (hl : Level w) {c : ℕ} {a j cs m k x held y} (ha : w.runs[c]? = some a) (p : Placed t a j cs (.inr (m, k))) (cm : Calm m) (hj : j ∈ t.old)
    (first : cs = [] → x.nonces j = .inl c ∧ ∀ j i, x.nonces j = .inl i → i < w.runs.length) (tag : ∀ e ∈ m.echo, w.Tagged e (t, cs))
    (hop : Hop₁ (k ⟨x.body, held, 0, (0, 0, 1, 0), 0, none⟩) y) (al : Alive y) : ∃ u ∈ (replied (Moulin.Engine.real ρ s) c x held w).support,
      u.1.map (·.1) = some (bodyOf y) ∧ Level u.2 ∧ (∃ b, u.2.runs = w.runs.set c b ∧ Placed t b j (x :: cs) y) ∧ Marked t u.2 j (x :: cs) y ∧ w.tags ⊆ u.2.tags := by
  have ok : w.Admits c a m.echo x := ⟨by rw [p.dg, p.party]; exact first, fun e he => by rw [p.dg, p.party]; exact (if_pos hj).mpr (tag e he)⟩
  have given : (w.heard (Moulin.Engine.real ρ s : Mode (bare G)) a m.echo x 0).given = 0 := by
    simp only [World.heard, p.given, zero_add, ite_eq_right_iff]
    refine fun _ => sum_eq_zero fun i _ => ?_
    rcases e : w.nearTag .one a.dg i with _ | τ
    exacts [rfl, congrFun (hl.1 τ (List.mem_of_find?_eq_some e)).1 _]
  have rest : (w.heard (Moulin.Engine.real ρ s : Mode (bare G)) a m.echo x 0).rest = none := by simp only [World.heard, p.rest, Moulin.Engine.real, ite_self]
  have coin (e) : w.coin e a.dg = (0, 0, 1, 0) := by
    unfold World.coin
    rcases q : (Moulin.Engine.honest a.dg.1.old).head?.bind (w.tag e a.dg) with _ | τ
    · rfl
    obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 q
    rcases c : τ.coin with _ | c'
    exacts [by simp [c], by simp [c, (hl.1 τ (List.mem_of_find?_eq_some q)).2 c' c]]
  have := landed (ρ := ρ) (s := s) hl (List.getElem?_eq_some_iff.1 ha).1 (a := w.heard (Moulin.Engine.real ρ s : Mode (bare G)) a m.echo x 0) (t := t) (show a.dg.1 = t from congrArg Prod.fst p.dg) given rest p.kept al
  rw [show (w.heard (Moulin.Engine.real ρ s : Mode (bare G)) a m.echo x 0).party = j from p.party, show (w.heard (Moulin.Engine.real ρ s : Mode (bare G)) a m.echo x 0).dg.2 = x :: cs from
    congrArg (fun d : Moulin.Engine.Digest G => x :: d.2) p.dg] at this
  refine ⟨_, ?_, this⟩
  simp only [replied, ha, p.wait, Sum.elim_inr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_pos ok, if_neg cm.2.2]
  refine (PMF.mem_support_map_iff ..).2 ⟨y, ?_, rfl⟩
  rw [World.got, given, rest, coin, show (Moulin.Engine.real ρ s : Mode (bare G)).exact c = false from rfl, Bool.and_false]
  exact hops_upTo hop

/-- Moves that start only batches. -/
def Flow (ρ : Moulin.Engine.Rules G) (s : Crs G) : World G → World G → Prop :=
  Relation.ReflTransGen fun w w' => ∃ x, Moves ρ s (Moulin.Engine.real ρ s : Mode (bare G)) x w w' ∧ ∀ j t, x = .start j t → t.to = none
theorem Flow.orderly (hρ : ρ.Ok) (h : Flow ρ s w w') (o : Orderly ρ s w) : Orderly ρ s w' := by
  induction h with
  | refl => exact o
  | tail _ m ih => obtain ⟨_, m, b⟩ := m; exact ih.moves hρ (fun _ => rfl) m b
theorem Flow.stands (hρ : ρ.Ok) (h : Flow ρ s w w') (o : Orderly ρ s w) {c : ℕ} {a σ} (ha : w.runs[c]? = some a) (st : Stands ρ s σ a) : ∀ b, w'.runs[c]? = some b → Stands ρ s σ b ∧ a.dg.2 <:+ b.dg.2 := by
  induction h with
  | refl => intro b hb; cases ha.symm.trans hb; exact ⟨st, List.suffix_refl _⟩
  | @tail v _ f m ih =>
    obtain ⟨_, m, -⟩ := m
    intro b hb
    have len : c < v.runs.length := by
      clear ih m; induction f with
      | refl => exact (List.getElem?_eq_some_iff.1 ha).1
      | tail _ m ih => obtain ⟨_, m, -⟩ := m; exact ih.trans_le m.length
    obtain ⟨q, u⟩ := ih _ (List.getElem?_eq_getElem len)
    obtain ⟨_, hb', la⟩ := m.grows.runs c _ (List.getElem?_eq_getElem len)
    cases hb.symm.trans hb'
    exact ⟨q.moves (Flow.orderly hρ f o).sane m (List.getElem?_eq_getElem len) hb, u.trans la.dg⟩

variable [Cap]
variable {Γ : Setting} {T : Finset (Party Γ.ρ)} {B : Order Γ} {r : ℕ} {s : Crs (setup Γ ∅)} {w : World (setup Γ ∅)} {cs : List (Moulin.Engine.Common (setup Γ ∅))} {st st' : Party Γ.ρ → Halted (setup Γ ∅)}
theorem seatOf_inj {i j} (hi : i ∈ T) (e : seatOf T i = seatOf T j) : i = j := (List.idxOf_inj ((mem_sort _).2 hi)).1 e
theorem seatOf_lt {i} (hi : i ∈ T) : seatOf T i < #T := length_sort (s := T) (· ≤ ·) ▸ List.idxOf_lt_length_iff.2 ((mem_sort _).2 hi)
variable (T B) in
/-- All members stand at `st`, on the digest `cs`. -/
structure Lock (w : World (setup Γ ∅)) (cs : List (Moulin.Engine.Common (setup Γ ∅))) (st : Party Γ.ρ → Halted (setup Γ ∅)) : Prop where
  (level : Level w) (len : w.runs.length = #T) (seat : ∀ j ∈ T, ∃ a, w.runs[seatOf T j]? = some a ∧ Placed (task T B) a j cs (st j)) (mark : ∀ j ∈ T, Marked (task T B) w j cs (st j))
theorem tagged {e} (h : ∀ j ∈ T, Marked (task T B) w j cs (st j)) (he : ∀ j ∈ T, echoOf (st j) = some e) : w.Tagged e (task T B, cs) := fun j hj => by
  have hj := (mem_sdiff.1 hj).1
  have old : j ∈ T := by cases e <;> simp_all [Echo.senders, task, Task.old, Task.new, Task.to]
  exact (World.tag_isSome_old (d := (task T B, cs)) old).2 (h j old e (he j old) hj)
variable (T B r s cs st') in
/-- Member `j` gets the reply `x`. -/
def Turn (x : Moulin.Engine.Common (setup Γ ∅)) (held : Party Γ.ρ → Fin 192 → Moulin.Engine.Cell → Fp) (j : Party Γ.ρ) (w w' : World (setup Γ ∅)) : Prop :=
  (∃ a, w.runs[seatOf T j]? = some a ∧ a.dg = (task T B, cs)) ∧ ∃ y, (y, w') ∈ (replied (Moulin.Engine.real (rules r) s) (seatOf T j) x (held j) w).support ∧ y.map (·.1) = some (bodyOf (st' j))
theorem Lock.round (h : Lock T B w cs st) {x held e} (first : cs = [] → ∀ j, x.nonces j = if j ∈ T then .inl (seatOf T j) else .inr 0)
    (hop : ∀ j ∈ T, ∃ m k, st j = .inr (m, k) ∧ Calm m ∧ m.echo = e ∧ Hop₁ (k ⟨x.body, held j, 0, (0, 0, 1, 0), 0, none⟩) (st' j) ∧ Alive (st' j))
    {l : List (Party Γ.ρ)} (nd : l.Nodup) (all : ∀ i, i ∈ l ↔ i ∈ T) : ∃ w', InTurn (Turn T B r s cs st' x held) l w w' ∧ Lock T B w' (x :: cs) st' := by
  suffices ∀ (l : List (Party Γ.ρ)) w, l.Nodup → (∀ i ∈ l, i ∈ T) → Level w → w.runs.length = #T → (∀ j ∈ T, Marked (task T B) w j cs (st j)) →
      (∀ j ∈ T, ∃ a, w.runs[seatOf T j]? = some a ∧ if j ∈ l then Placed (task T B) a j cs (st j) else Placed (task T B) a j (x :: cs) (st' j) ∧ Marked (task T B) w j (x :: cs) (st' j)) →
      ∃ w', InTurn (Turn T B r s cs st' x held) l w w' ∧ Lock T B w' (x :: cs) st' from
    this l w nd (fun i => (all i).1) h.level h.len h.mark fun j hj => by simpa only [if_pos ((all j).2 hj)] using h.seat j hj
  intro l
  induction l with
  | nil => exact fun w _ _ lv len _ p => ⟨w, rfl, lv, len, fun j hj => (p j hj).imp fun _ q => ⟨q.1, q.2.1⟩, fun j hj => let ⟨_, q⟩ := p j hj; q.2.2⟩
  | cons i l ih =>
    intro w nd sub lv len mk p
    have hi := sub i (.head _)
    obtain ⟨a, ha, pa⟩ := p i hi
    rw [if_pos (.head _)] at pa
    obtain ⟨m, k, e₁, cm, em, hp, al⟩ := hop i hi
    obtain ⟨u, hu, body, lv', ⟨b, runs, pb⟩, mb, tags⟩ := step_reply (ρ := rules r) (s := s) lv ha (e₁ ▸ pa) cm hi
      (fun n => ⟨by rw [first n, if_pos hi], fun j c q => by
        rw [first n] at q; split at q <;> cases q; exact len ▸ seatOf_lt ‹_›⟩)
      (fun e' he => tagged mk fun j hj => by obtain ⟨_, _, q, -, q', -⟩ := hop j hj; rw [q]; exact q'.trans (em.symm.trans he)) hp al
    have more {j cs y} (q : Marked (task T B) w j cs y) : Marked (task T B) u.2 j cs y := fun e he hj => let ⟨τ, h, q⟩ := q e he hj; ⟨τ, tags h, q⟩
    obtain ⟨w', f, lk⟩ := ih u.2 (List.nodup_cons.1 nd).2 (fun j hj => sub j (.tail _ hj)) lv' (by rw [runs, List.length_set, len]) (fun j hj => more (mk j hj)) fun j hj => by
      by_cases n : j = i
      · subst n; exact ⟨b, by rw [runs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1], by rw [if_neg (List.nodup_cons.1 nd).1]; exact ⟨pb, mb⟩⟩
      · obtain ⟨a', ha', q⟩ := p j hj
        refine ⟨a', by rw [runs, List.getElem?_set_ne fun e => n (seatOf_inj hi e).symm, ha'], ?_⟩
        simp only [List.mem_cons, n, false_or] at q
        split <;> simp only [*, if_true, if_false] at q
        exacts [q, ⟨q.1, more q.2⟩]
    exact ⟨w', ⟨u.2, ⟨⟨a, ha, pa.dg⟩, u.1, hu, body⟩, f⟩, lk⟩
theorem turns_flow {x held l w w'} (h : InTurn (Turn T B r s cs st' x held) l w w') : Flow (rules r) s w w' := by
  induction l generalizing w with
  | nil => cases h; exact .refl
  | cons i l ih => obtain ⟨_, ⟨-, _, hy, -⟩, h⟩ := h; exact .head ⟨_, (moves_replied hy).1, nofun⟩ (ih h)

end Glaze.Game.Joined.OnEngine
