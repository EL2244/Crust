import Graupel.Proof.Resharing.BookSign
import Graupel.Proof.Resharing.BookTurn
import Graupel.Proof.Resharing.Plan
/-! # Graupel across resharing: each step keeps what holds of all runs -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {P : Past L}
  {core : Seat L → Core E L} {a b : Now E L kem.CT} {table : Table} {Begun Begun' : Seat L → ℕ → Prop} {s : Seat L} {r : ℕ}
  {o : Role L} {d w : Digest} {l l' : Trace E L}

/-- The lists of the trace only grow. -/
def Grown (l l' : Trace E L) : Prop := l.base ⊆ l'.base ∧ l.runs <:+ l'.runs
theorem Grown.refl (l : Trace E L) : Grown l l := ⟨List.Subset.refl _, List.suffix_refl _⟩
theorem Grown.both (g : Grown l l') (h : Both F l') : Both F l := by
  have sub : l.hashed ⊆ l'.hashed := List.append_subset.2 ⟨List.subset_append_of_subset_left _ (List.map_subset _ g.1),
    List.subset_append_of_subset_right _ (List.map_subset _ (List.filterMap_subset _ g.2.subset))⟩
  exact ⟨fun x m y n => h.1 x (sub m) y (sub n), h.2.sublist g.2.sublist⟩
variable (F C P core a table Begun' s r) in
/-- After a step of the run r of s that ends with the state c, all that held still holds, unless the game is lost. -/
def Ends (c : Core E L) (b : Now E L kem.CT) : Prop := Grown a.trace b.trace ∧ (Both F b.trace → ∃ P',
  Book F C P' (update core s c) b.trace b.vault table Begun' ∧ After P core a.vault P' (update core s c) b.vault ∧
  Near s r P P' ∧ (((P.nonce s r).isSome → P'.nonce s r = P.nonce s r) ∧
    (c.runs r = (core s).runs r ∨ c.runs r = .idle → P' = P)) ∧
  ∀ e ∈ b.reads, e ∈ a.reads ∨ Fair C P' (update core s c) b.vault e)
theorem paths_ite {α : Type} {c : Prop} {_ : Decidable c} {p q : Steps E L kem.CT α} {Q} (h : c → Paths F C s p a Q)
    (h' : ¬ c → Paths F C s q a Q) : Paths F C s (if c then p else q) a Q := by split_ifs with u; exacts [h u, h' u]
namespace Book
variable (B : Book F C P core a.trace a.vault table Begun) (begun : ∀ s r, Begun s r → Begun' s r)
include B
theorem started {x} (j : P.joined s r = some x) : P.nonce s r ≠ none := fun n => absurd ((B.idle _ _ n).2.symm.trans j) nofun
/-- Tags on the view from all other new parties passed. -/
theorem heard (ap : Apart F a.trace) (j : P.joined s r = some (o, d)) (h : ∀ k, o.q.New k → k ≠ o.me → ∀ n,
    (a.vault.ring s).key (o.ref r k) = .inr n → (n, o.tagIn d .weights w k k) ∈ a.vault.sent) : Heard C P a.vault s r o d w :=
  fun k new ne good => by
    obtain ⟨n, e⟩ := Sum.isRight_iff.1 (((B.joined _ _ _ _ j).2.2 k ⟨ne, .inl new⟩).2 good)
    obtain ⟨r', o', x, y, z, u⟩ := B.sender ap j new.1 (h k new ne n (by rw [Role.ref, if_pos ⟨ne, .inl new⟩]; exact e))
    exact ⟨r', o', x, y, u rfl, z.trans e.symm⟩
include begun
/-- A step that changes only the stage of its run. -/
theorem calm {G} {x : Stage L} (st : Still a b G) (idle : P.nonce s r = none → x = .idle)
    (tie : Both F a.trace → Tie F C P core a.trace a.vault s r x) (rd : Both F a.trace → ∀ e, G e → Fair C P core a.vault e) :
    Ends F C P core a table Begun' s r ((core s).put r x) b := by
  refine ⟨st.1 ▸ .refl _, fun ok => ?_⟩
  rw [st.1] at ok
  rw [st.1, st.2.1]
  have put : ((core s).put r x).runs r = x := update_self ..
  obtain ⟨u, after⟩ := B.turn (fresh := fun _ _ _ _ => id) (c' := (core s).put r x) (s := s) (r := r) .refl (.same rfl) (List.Subset.refl _) (List.Subset.refl _)
    begun ⟨rfl, rfl⟩ (fun _ n => update_of_ne n ..) (.inl rfl) (fun n => ⟨put.trans (idle n), (B.idle _ _ n).2⟩) (.inl ⟨rfl, rfl⟩)
    (.inl rfl) (fun _ => .inl) (fun l s => put.symm ▸ (tie ok).later l s (List.Subset.refl _) rfl rfl rfl rfl)
    (.inl ⟨rfl, rfl, rfl⟩) fun _ _ => .inl
  exact ⟨P, u, after, .refl, ⟨fun _ => rfl, fun _ => rfl⟩, fun e m => (st.2.2 e m).imp id fun g => (rd ok e g).after after⟩
theorem stop {G} (st : Still a b G) (rd : ∀ e, ¬ G e) : Ends F C P core a table Begun' s r ((core s).put r .idle) b :=
  B.calm begun st (fun _ => rfl) (fun _ => trivial) fun _ e g => (rd e g).elim
theorem refuse : Ends F C P core a table Begun' s r (core s) a := by
  have := B.calm begun (s := s) (r := r) (x := (core s).runs r) (.refl a fun _ => False) (fun n => (B.idle _ _ n).1)
    (fun _ => B.stage s r) fun _ _ => False.elim
  rwa [Core.put, update_eq_self] at this
omit B begun in
/-- Tags of the run r of s, as the book lists them. -/
theorem tagged {Q : Number → Prop} {P' : Past L} {c : Now E L kem.CT} {name} (j : P'.joined s r = some (o, d))
    (t : Tagged c b fun e => ∃ k, Q k ∧ k ≠ o.me ∧ (c.vault.ring s).key (o.ref r k) = .inr e.1 ∧ e.2 = o.tagIn d name w k o.me)
    (sent : c.vault.sent = a.vault.sent) (among : ∀ k, Q k → o.q.Old k ∨ o.q.New k) (vw : name = .weights → P'.view s r = some w) :
    ∀ e ∈ b.vault.sent, e ∈ a.vault.sent ∨ (∃ o, P'.joined s r = some (o, e.2.rid) ∧ o.me = e.2.sender) ∧ (128 ≤ e.2.sender.val → ∃ o k, P'.joined s r = some (o, e.2.rid) ∧
      o.me = e.2.sender ∧ e.2.lo = min o.me k ∧ e.2.hi = max o.me k ∧ (b.vault.ring s).made r k = .inr e.1 ∧
      (e.2.name = .weights → P'.view s r = some e.2.view)) := fun e m =>
  (t.2.2.2 e m).imp (sent ▸ ·) fun ⟨k, q, ne, key, x⟩ => by
    rw [x]
    refine ⟨⟨o, j, rfl⟩, fun new => ?_⟩
    rw [Role.ref, if_pos ⟨ne, (among k q).symm.imp id fun u => ⟨u, new⟩⟩] at key
    exact ⟨o, k, j, rfl, rfl, rfl, by rw [t.2.1]; exact key, vw⟩

/-- A step that ends its run with tags. -/
theorem closing {G} {c : Now E L kem.CT} {Q : Number → Prop} {name} (st : Still a c G) (j : P.joined s r = some (o, d))
    (t : Tagged c b fun e => ∃ k, Q k ∧ k ≠ o.me ∧ (c.vault.ring s).key (o.ref r k) = .inr e.1 ∧ e.2 = o.tagIn d name w k o.me)
    (among : ∀ k, Q k → o.q.Old k ∨ o.q.New k) (other : name ≠ .weights)
    (rd : Both F a.trace → ∀ e, G e → Fair C P core a.vault e) : Ends F C P core a table Begun' s r ((core s).put r .idle) b := by
  have tr : b.trace = a.trace := t.1.trans st.1
  have ring : b.vault.ring = a.vault.ring := t.2.1.trans (by rw [st.2.1])
  refine ⟨tr ▸ .refl _, fun ok => ?_⟩
  rw [tr] at ok ⊢
  have put : ((core s).put r .idle).runs r = .idle := update_self ..
  obtain ⟨u, after⟩ := B.turn (fresh := fun _ _ _ _ => id) (c' := (core s).put r .idle) (s := s) (r := r) (v' := b.vault) .refl
    (.same ring) (List.Subset.refl _) (List.Subset.refl _) begun ⟨rfl, rfl⟩ (fun _ n => update_of_ne n ..) (.inl rfl)
    (fun n => (B.started j n).elim) (.inl ⟨rfl, by rw [ring]⟩) (.inl rfl)
    (tagged j t (by rw [st.2.1]) among fun n => (other n).elim) (fun _ _ => put.symm ▸ trivial)
    (.inl ⟨rfl, by rw [ring]; exact ⟨rfl, rfl⟩⟩) fun _ _ => .inl
  exact ⟨P, u, after, .refl, ⟨fun _ => rfl, fun _ => rfl⟩, fun e m => (st.2.2 e (t.2.2.1 m)).imp id fun g => (rd ok e g).after after⟩
theorem advance (x : Msg kem.CT) :
    Paths F C s (Reshare.advance (core s) r x) a fun y b => Ends F C P core a table Begun' s r y.2 b := by
  have tie := B.stage s r
  have halt := B.stop begun (s := s) (r := r) (.refl a fun _ => False) fun _ => id
  unfold Reshare.advance
  dsimp only
  split
  next o tid u v caps h =>
    rw [h] at tie
    obtain ⟨valid, owns, task, nonce, fresh, sent⟩ := tie
    split_ifs with ok
    swap; · exact halt
    refine (paths_hash _).bind fun d a₁ ⟨hd, e₁⟩ => (paths_links ok.2.2 (by rw [e₁]; exact sent)).bind fun _ a₂ ⟨k, made⟩ =>
      paths_tags.map fun _ b t => ?_
    subst e₁
    have tr : b.trace = { a.trace with runs := .inl (.run tid v) :: a.trace.runs } := t.1.trans k.trace
    have sub : a.trace.runs ⊆ b.trace.runs := tr ▸ List.subset_cons_self ..
    refine ⟨tr ▸ ⟨List.Subset.refl _, List.suffix_cons ..⟩, fun _ => ?_⟩
    let P' : Past L := { P with joined := set P.joined s r (some (o, d)) }
    have j : P'.joined s r = some (o, d) := set_same ..
    have vw : P.view s r = none := by
      cases e : P.view s r with
      | none => rfl
      | some w => obtain ⟨_, _, _, z, -⟩ := B.view _ _ _ e; exact absurd (fresh.symm.trans z) nofun
    have put : ((core s).put r (.joined o d)).runs r = .joined o d := update_self ..
    obtain ⟨u, after⟩ := B.turn (fresh := fun _ _ _ _ m => by rw [tr] at m; simpa [Request.task] using m)
      (c' := (core s).put r (.joined o d)) (P' := P') (l' := b.trace) (v' := b.vault)
      (fun _ _ n => ⟨rfl, set_ne _ _ n, rfl⟩) (k.within.trans (.same t.2.1)) sub (tr ▸ List.Subset.refl _) begun ⟨rfl, rfl⟩
      (fun _ n => update_of_ne n ..) (.inl rfl) (fun n => absurd (nonce.symm.trans n) nofun)
      (.inr ⟨fresh, o, d, j, valid, ⟨v, ⟨tid, task.mono sub, ⟨tr ▸ List.mem_cons_self, hd⟩, ok.1⟩, ok.2.1.trans nonce.symm⟩,
        by rw [t.2.1]; exact made⟩) (.inl rfl) (tagged j t k.sent (fun _ => .inl) nofun)
      (fun _ st => put.symm ▸ ⟨j, vw, owns.stay st⟩) (.inl ⟨rfl, by rw [t.2.1]; exact ⟨k.held, k.rid⟩⟩) fun _ _ m => .inl (tr ▸ m :)
    exact ⟨P', u, after, fun _ _ n => ⟨rfl, set_ne _ _ n, rfl⟩, ⟨fun _ => rfl, by rw [put, h]; nofun⟩,
      fun e m => .inl (k.reads (t.2.2.1 m))⟩
  next o d t h =>
    rw [h] at tie
    split_ifs with me
    · exact halt
    refine (paths_heard fun _ => False).bind fun y a₁ ⟨s₁, heard⟩ => ?_
    split_ifs with ok
    swap; · exact B.stop begun s₁ fun _ => id
    refine (paths_draw (d := .blinds) nofun fun _ => False).bind fun _ a₂ s₂ => paths_points.bind fun _ a₃ s₃ =>
      paths_tags.map fun _ b tg => ?_
    refine B.closing begun (((s₁.trans s₂).mono fun _ => False.elim).trans s₃) tie.1 tg (fun _ => .inr) nofun
      fun both e ⟨i, lt, x, key, y⟩ => ?_
    rw [s₂.2.1, s₁.2.1] at key
    have new : o.q.New (newNo i) := ⟨new_ge i, by rwa [party_new]⟩
    have lt' : o.me < newNo i := by have := new_ge i; exact Fin.lt_def.2 (by omega)
    obtain ⟨r', o', j, m, z, -⟩ := B.sender both.1 tie.1 new.1 (heard ok _ (.inr new) lt'.ne' _
      (by rw [Role.ref, if_pos ⟨lt'.ne', .inl new⟩]; exact key))
    exact .inr ⟨d, _, _, _, _, r', o', x, y, j, by rw [m, max_eq_right lt'.le], by rwa [min_eq_left lt'.le]⟩
  next o d x t h =>
    rw [h] at tie
    refine paths_ite (fun ok => ?_) fun _ => halt
    refine (paths_heard fun _ => False).bind fun y a₀ ⟨s₀, _⟩ => paths_ite (fun _ => ?_) fun _ => B.stop begun s₀ fun _ => id
    refine paths_points.bind fun _ a₁ s₁ => (paths_draw (d := .bytes) nofun fun _ => False).bind fun _ b s₂ => ?_
    refine B.calm begun (((s₀.mono fun _ => False.elim).trans s₁).trans (s₂.mono fun _ => False.elim))
      (fun n => (B.started tie.1 n).elim) (fun _ => ⟨tie.1, tie.2.1, ok.1⟩) fun _ e ⟨i, _, x, key, y⟩ => ?_
    rw [s₀.2.1] at key
    have lt : oldNo i < o.me := by have := old_lt i; have := ok.1; exact Fin.lt_def.2 (by omega)
    exact .inr ⟨d, _, _, _, s, r, o, x, y, tie.1, (max_eq_left lt.le).symm, by rwa [min_eq_right lt.le]⟩
  next o d p z x h =>
    rw [h] at tie
    split_ifs with ok
    swap; · exact halt
    refine (paths_hash _).bind fun w a₁ ⟨hd, e₁⟩ y a₂ e₂ => paths_tags.map fun _ b t => ?_
    obtain rfl : a₂ = a₁ := e₂
    subst e₁
    have sub : a.trace.runs ⊆ b.trace.runs := t.1 ▸ List.subset_cons_self ..
    refine ⟨t.1 ▸ ⟨List.Subset.refl _, List.suffix_cons ..⟩, fun _ => ?_⟩
    let P' : Past L := { P with view := set P.view s r (some w) }
    have vw : P'.view s r = some w := set_same ..
    obtain ⟨u, after⟩ := B.turn (fresh := fun _ _ _ _ m => by rw [t.1] at m; simpa [Request.task] using m)
      (c' := (core s).put r (.weighed o d w p fun l k => (y l k).val - 128)) (P' := P') (l' := b.trace)
      (v' := b.vault) (fun _ _ n => ⟨rfl, rfl, set_ne _ _ n⟩) (.same t.2.1) sub (t.1 ▸ List.Subset.refl _) begun ⟨rfl, rfl⟩
      (fun _ n => update_of_ne n ..) (.inl rfl) (fun n => (B.started tie.1 n).elim) (.inl ⟨rfl, by rw [t.2.1]⟩)
      (.inr ⟨tie.2.1, w, o, d, x, vw, tie.1, tie.2.2, t.1 ▸ List.mem_cons_self, hd⟩)
      (tagged tie.1 t rfl (fun _ => .inr) fun _ => vw)
      (fun _ _ => by rw [Core.put]; dsimp only; rw [update_self]; exact ⟨tie.1, vw⟩) (.inl ⟨rfl, by rw [t.2.1]; exact ⟨rfl, rfl⟩⟩)
      fun _ _ m => .inl (t.1 ▸ m :)
    exact ⟨P', u, after, fun _ _ n => ⟨rfl, rfl, set_ne _ _ n⟩,
      ⟨fun _ => rfl, by rw [h, Core.put]; dsimp only; rw [update_self]; nofun⟩, fun e m => .inl (t.2.2.1 m)⟩
  next o d w p ws t h =>
    rw [h] at tie
    refine (paths_heard fun _ => False).bind fun y b ⟨s₁, heard⟩ => ?_
    split_ifs with ok
    swap; · exact B.stop begun s₁ fun _ => id
    exact B.calm begun s₁ (fun n => (B.started tie.1 n).elim) (fun both => ⟨tie.1, tie.2, B.heard both.1 tie.1 (heard ok)⟩)
      fun _ _ => False.elim
  next o d w x z ls h =>
    rw [h] at tie
    split_ifs with ok
    swap; · exact halt
    refine (paths_hash _).bind fun hd a₁ ⟨e, e₁⟩ => (paths_keys _).bind fun _ a₂ ⟨t₂, ⟨sent, held, stores, ring⟩, rd⟩ =>
      (paths_hash _).bind fun nm a₃ ⟨e', e₃⟩ => paths_tags.map fun _ b t => ?_
    subst e₁ e₃
    obtain ⟨o', d', _, j, me, -⟩ := B.view _ _ _ tie.2.1
    cases j.symm.trans tie.1
    have seat : s = (o.q.new, o.me.party) := (B.joined _ _ _ _ j).1.2.2.1.trans (seat_new _ me)
    have tr : b.trace = ⟨a.trace.base, .inl (.group (core s).table.toPublished (L.t o.q.new) (L.n o.q.new) hd) ::
        .inl (.handle w ls) :: a.trace.runs⟩ := by rw [t.1]; dsimp only; rw [t₂]; rfl
    have sub : a.trace.runs ⊆ b.trace.runs := tr ▸ List.subset_cons_of_subset _ (List.subset_cons_self ..)
    have mine : b.vault.ring s = { a.vault.ring s with rid := d, held := held } := by rw [t.2.1]; dsimp only; rw [ring, update_self]
    refine ⟨tr ▸ ⟨List.Subset.refl _, (List.suffix_cons ..).trans (List.suffix_cons ..)⟩, fun _ => ?_⟩
    obtain ⟨u, after⟩ := B.turn (fresh := fun _ _ _ _ m => by rw [tr] at m; simpa [Request.task] using m)
      (c' := { (core s).put r .idle with held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new,
        (core s).table, nm, x, 0⟩, fun _ => .idle, fun _ => none⟩ }) (l' := b.trace) (v' := b.vault) .refl
      ⟨fun s' n => by rw [t.2.1]; dsimp only; rw [ring, update_of_ne n], fun _ _ => mine ▸ ⟨rfl, rfl⟩, mine ▸ rfl⟩ sub
      (tr ▸ List.Subset.refl _) begun ⟨rfl, rfl⟩ (fun _ n => update_of_ne n ..) (.inl rfl) (fun n => (B.started j n).elim)
      (.inl ⟨rfl, mine ▸ rfl⟩) (.inl rfl) (tagged j t sent (fun _ => .inr) nofun)
      (fun _ _ => by rw [Core.put]; dsimp only; rw [update_self]; trivial)
      (.inr ⟨Option.isNone_iff_eq_none.1 ok.2.2.2, by rw [mine]; dsimp only; rw [stores.1]; rfl, fun later st m => by
        cases m
        rw [(B.seat s).2] at tr ⊢
        refine ⟨by rw [seat], by rw [seat], by rw [seat], rfl, rfl, .inr ⟨r, o, w, hd, ls, ?_⟩⟩
        rw [show (b.vault.ring s).rid = d by rw [mine]]
        refine ⟨j, by rw [seat, new_party me], tie.2.1, tie.2.2.later later j,
          ⟨tr ▸ List.mem_cons_of_mem _ List.mem_cons_self, e⟩, ?_, by rw [mine]; exact stores⟩
        rw [show s.1 = o.q.new by rw [seat]]
        exact ⟨tr ▸ List.mem_cons_self, (B.seat s).2 ▸ e'⟩⟩) fun _ _ m => .inl (tr ▸ m :)
    exact ⟨P, u, after, .refl, ⟨fun _ => rfl, fun _ => rfl⟩, fun e m => .inl ((rd e (t.2.2.1 m)).resolve_right id)⟩
  next => exact B.refuse begun
omit begun in
theorem role (hs : s ∉ C) {q : Request L} {me fresh} (ok : q.Admits) (e : (core s).role q = some me) :
    Valid C s ⟨q, me, fresh⟩ ∧ Owns core s ⟨q, me, fresh⟩ ∧ (128 ≤ me.val → (core s).held = none) := by
  unfold Core.role at e
  rw [(B.seat s).1] at e
  split_ifs at e with u w <;> cases e
  · refine ⟨⟨hs, ok, by rw [seat_old _ (old_lt _), party_old, ← u.1], .inl ⟨old_lt _, by rw [party_old]; exact u.2.1⟩⟩,
      fun _ => Option.map_eq_some_iff.1 u.2.2, fun n => absurd (old_lt s.2) (by omega)⟩
  · exact ⟨⟨hs, ok, by rw [seat_new _ (new_ge _), party_new, ← w.1], .inr ⟨new_ge _, by rw [party_new]; exact w.2.1⟩⟩,
      fun n => absurd (new_ge s.2) (by dsimp only at n; omega), fun _ => Option.isNone_iff_eq_none.1 w.2.2⟩
theorem greet (hs : s ∉ C) (new : ¬ Begun s r) (now : Begun' s r) {q : Request L} {me} (ok : q.Admits)
    (e : (core s).role q = some me) : Paths F C s (Reshare.greet (core s) r q me) a fun y b => Ends F C P core a table Begun' s r y.2 b ∧
      ∃ fresh tid u caps, y = (.greeting u caps, (core s).put r (.greeted ⟨q, me, fresh⟩ tid u)) ∧
        b.trace.runs = .inr u :: .inl (q.task (core s).names) :: a.trace.runs := by
  intro fresh _
  refine (paths_hash _).bind fun tid a₁ ⟨ht, e₁⟩ u a₂ ⟨t₂, v₂, rd⟩ => paths_sends.bind fun caps b ⟨k, made, sent⟩ => ?_
  subst e₁
  have v₂ : a₂.vault = a.vault := v₂
  have tr : b.trace = ⟨a.trace.base, .inr u :: .inl (q.task (core s).names) :: a.trace.runs⟩ := k.trace.trans t₂
  have sub : a.trace.runs ⊆ b.trace.runs := tr ▸ List.subset_cons_of_subset _ (List.subset_cons_self ..)
  refine ⟨⟨tr ▸ ⟨List.Subset.refl _, (List.suffix_cons ..).trans (List.suffix_cons ..)⟩, fun both => ?_⟩, fresh, tid, u, caps, rfl,
    by rw [tr]⟩
  have none : P.nonce s r = none := by
    cases n : P.nonce s r with
    | none => rfl
    | some x => exact (new (B.begun _ _ _ n).1).elim
  let P' : Past L := { P with nonce := set P.nonce s r (some u) }
  have n : P'.nonce s r = some u := set_same ..
  have novel : .inr u ∉ a.trace.runs := fun m => by
    have := both.2
    rw [Novel, tr] at this
    exact (List.rel_of_pairwise_cons this (List.mem_cons_of_mem _ m) u rfl).1 rfl
  obtain ⟨valid, owns, -⟩ := B.role (fresh := fresh) hs ok e
  have put : ((core s).put r (.greeted ⟨q, me, fresh⟩ tid u)).runs r = .greeted ⟨q, me, fresh⟩ tid u := update_self ..
  obtain ⟨z, after⟩ := B.turn (fresh := fun _ _ _ _ m => by rw [tr] at m; simpa [Request.task] using m)
    (c' := (core s).put r (.greeted ⟨q, me, fresh⟩ tid u)) (P' := P') (l' := b.trace) (v' := b.vault)
    (fun _ _ n => ⟨set_ne _ _ n, rfl, rfl⟩) (v₂ ▸ k.within) sub (tr ▸ List.Subset.refl _) begun ⟨rfl, rfl⟩
    (fun _ n => update_of_ne n ..) (.inr ⟨none, u, n, now, tr ▸ List.mem_cons_self, novel⟩) (fun z => absurd (n.symm.trans z) nofun)
    (.inl ⟨rfl, v₂ ▸ made⟩) (.inl rfl) (fun e m => .inl (v₂ ▸ k.sent ▸ m))
    (fun _ st => put.symm ▸ ⟨valid, owns.stay st, ⟨_, (B.titled s).mono sub, tr ▸ List.mem_cons_of_mem _ List.mem_cons_self, ht⟩, n, (B.idle _ _ none).2, sent⟩)
    (.inl ⟨rfl, v₂ ▸ k.held, v₂ ▸ k.rid⟩) fun _ _ m => .inl (tr ▸ m :)
  exact ⟨P', z, after, fun _ _ n => ⟨set_ne _ _ n, rfl, rfl⟩, ⟨by simp [none], by rw [put, (B.idle _ _ none).1]; nofun⟩,
    fun e m => .inl ((rd e (k.reads m)).resolve_right id)⟩
theorem signed (hs : s ∉ C) {st st' : State E} (held : (core s).held = some st) (same : st'.secrets = st.secrets)
    (h : Signed s st.secrets.handle a b) : Ends F C P core a table Begun' s r { core s with held := some st' } b := by
  refine ⟨⟨h.base, h.runs ▸ List.suffix_refl _⟩, fun _ => ?_⟩
  rw [h.vault]
  obtain ⟨z, after⟩ := B.turn (fresh := fun _ _ _ _ m => h.runs ▸ m) (c' := { core s with held := some st' }) (l' := b.trace) (s := s) (r := r) .refl (.same rfl)
    (h.runs ▸ List.Subset.refl _) h.base begun ⟨rfl, rfl⟩ (fun _ _ => rfl) (.inl rfl) (B.idle _ _) (.inl ⟨rfl, rfl⟩) (.inl rfl)
    (fun _ => .inl) (fun l t => (B.stage s r).later l t (h.runs ▸ List.Subset.refl _) rfl rfl rfl rfl)
    (.inl ⟨by rw [held]; exact congrArg some same, rfl, rfl⟩) fun k t m => (h.tasks k t m).imp id fun e =>
      ⟨hs, st', rfl, by rw [same, e]⟩
  exact ⟨P, z, after, .refl, ⟨fun _ => rfl, fun _ => rfl⟩, fun e m => (h.reads e m).imp id fun u =>
    .inl ⟨s, hs, by rw [update_self]; rfl, u⟩⟩
omit B begun in
theorem start_left {c : Core E L} {x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT} {q} (e : action c x = some (.start q)) :
    ∃ h new aux, x = .inl (.reshare h new aux) := by
  unfold action at e
  split at e <;> first | exact ⟨_, _, _, rfl⟩ | cases e | (split_ifs at e; cases e)
/-- Each step of an honest machine. -/
theorem step (hs : s ∉ C) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT)
    (once : ∀ h new aux, x = .inl (.reshare h new aux) → ¬ Begun s r ∧ Begun' s r) :
    Paths F C s ((core s).step r x) a fun y b => Ends F C P core a table Begun' s r y.2 b := by
  unfold Core.step
  dsimp only
  split
  · exact B.refuse begun
  · cases h : (core s).held with
    | none => exact B.refuse begun
    | some st =>
      exact (paths_signing _ (even_step ..) (step_secrets ..) a ⟨rfl, rfl, List.Subset.refl _, fun _ _ => .inl, fun _ => .inl⟩).map
        fun y b e => B.signed begun hs h e.1 e.2
  next q e =>
    obtain ⟨_, _, _, rfl⟩ := start_left e
    refine paths_ite (fun ok => ?_) fun _ => B.refuse begun
    cases h : (core s).role q with
    | none => exact B.refuse begun
    | some me => exact (B.greet begun hs (once _ _ _ rfl).1 (once _ _ _ rfl).2 ok h).map fun _ _ e => e.1
  · exact (B.advance begun _).map fun _ _ e => e
end Book
/-- At the start. -/
theorem book_start (x : Party → RQ) (g : Seat L → Ring kem) {ek : Seat L → kem.EK} : Book F C ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩
    (cores F ek table x) (.first ek table) (.start C 6 g) table fun _ _ => False := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, Out.hid_start (by decide) g, List.mem_cons_self, nofun, fun _ _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun,
    nofun, nofun, nofun, fun _ _ => trivial, fun s hs st e => ?_, fun h t m => by simp [Trace.first] at m, Out.titled_first ek table x,
    fun _ _ _ _ _ _ _ a b => ?_⟩
  swap
  · obtain ⟨r, e⟩ := Out.mem_first a; obtain ⟨r', e'⟩ := Out.mem_first b
    obtain ⟨-, -, u, rfl⟩ := RunInput.committee.inj (Sum.inl.inj e); obtain ⟨-, -, u', rfl⟩ := RunInput.committee.inj (Sum.inl.inj e')
    rw [show r = r' from Fin.ext (u.symm.trans u')]
  simp only [cores] at e
  split_ifs at e with z <;> cases e
  refine ⟨rfl, by rw [z]; rfl, by rw [z]; rfl, rfl, rfl, .inl ⟨z, rfl, rfl, fun j => ?_⟩⟩
  by_cases c : (0, j) ∈ C <;> simp [Vault.start, c, z, hs]
end Graupel.Reshare.Runs
