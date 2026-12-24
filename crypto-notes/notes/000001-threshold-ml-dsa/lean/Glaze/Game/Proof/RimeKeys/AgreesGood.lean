import Glaze.Game.Proof.RimeKeys.AgreesDefs
import Glaze.Game.Proof.Generated.PlantAgreesGood
/-! # Calls in order: single changes keep the invariant -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant.Order (upd_some upd_ne_none of_upd of_upd_some)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {runs : Party Γ.ρ → ℕ} {w : Logs Γ test} {st : Views Γ} {m m' : Mach Γ R}
  {i : Party Γ.ρ} {run : ℕ} {v : Entries Γ.ρ}

/-! ## Tables, logs and runs -/
theorem mem_move {r' : Option (Run Γ.ρ)} {l run' r} (h : r ∈ update st i (update (st i) run r') l run') :
    l = i ∧ run' = run ∧ r ∈ r' ∨ (l, run') ≠ (i, run) ∧ r ∈ st l run' := by
  by_cases e : l = i
  · subst e
    rw [update_self] at h
    by_cases e' : run' = run
    · subst e'; rw [update_self] at h; exact .inl ⟨rfl, rfl, h⟩
    · rw [update_of_ne e'] at h; exact .inr ⟨fun c => e' (Prod.mk.inj c).2, h⟩
  · rw [update_of_ne e] at h; exact .inr ⟨fun c => e (Prod.mk.inj c).1, h⟩
theorem Found.mono {y} (h : Found m v y) (t : ∀ z a, m.table z = some a → m'.table z = some a) (c : m'.coins v = m.coins v) : Found m' v y := by
  unfold Found; rw [c]; exact ⟨t _ _ h.1, t _ _ h.2⟩
theorem Found.unique {y y'} (h : Found m v y) (h' : Found m v y') : y = y' := by
  obtain ⟨a, b, c⟩ := y; obtain ⟨a', b', c'⟩ := y'
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h.1.symm.trans h'.1
  obtain rfl : c = c' := by simpa using h.2.symm.trans h'.2
  rfl
theorem mem_signing {x y l} : y ∈ (signing m i x).board.signed l ↔ y ∈ m.board.signed l ∨ l = i ∧ y = x := by
  by_cases e : l = i
  · subst e; simp [signing, or_comm]
  · simp [signing, e]
theorem corrupt_add {l x y ns} : (w.add (.step i run x y ns)).Corrupt l ↔ w.Corrupt l := by simp [Log.Corrupt, Log.add]
theorem started_add {l run' t} (e) (h : w.Started l run' t) : (w.add e).Started l run' t :=
  let ⟨o, n, h⟩ := h; ⟨o, n, List.mem_cons_of_mem _ h⟩
theorem good_start : Good C j runs (⟨(), C.toList.map .corrupt⟩ : Logs Γ test) (fun _ _ => none) ({} : Mach Γ R) where
  corrupt i := by simp [Log.Corrupt]
  tosses _ := Nat.zero_le _
  cap := Nat.zero_le _
  few S h := by rw [eq_empty_of_forall_notMem (s := S) fun a ha => h a ha rfl]; rfl
  count := ⟨∅, le_rfl, fun _ h => by simp at h⟩
  started _ _ h := (h rfl).elim
  owner _ _ _ h := nomatch h
  said _ _ h := h.elim
  ids _ _ _ h := h.elim
  made _ _ _ _ h := nomatch h
  shown _ _ h := h.elim
  boxes _ _ h := (h rfl).elim
  number _ h := (h rfl).elim
  logs x := by simp [under, List.filterMap_map]
  approved _ _ _ _ := fun ⟨_, _, h⟩ => nomatch h
  live _ _ _ h := nomatch h
theorem ok_start : Ok j ({} : Mach Γ R) := by
  refine ⟨id, fun z _ _ h => ?_, fun _ _ _ h => (h rfl).elim, fun _ _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  cases z <;> exact nomatch h

namespace Base
theorem frame (h : Base C j runs w st m) (f : Frame m m') : Base C j runs w st m' := by
  obtain ⟨t, T, ⟨sg, ks, cs⟩, c, s, hb, rfl⟩ := f
  obtain rfl : sg = m.board.signed := hb
  exact { h with
    made := fun v l u o a => let ⟨p, q, r, z⟩ := h.made v l u o a
      ⟨p, ⟨q.1, q.2.mono t rfl⟩, r, fun x hx run e => (z x hx run e).imp fun _ b => ⟨t _ _ b.1, b.2⟩⟩ }
theorem logged (h : Base C j runs w st m) (i run x y ns) (L : Data Γ.ρ → List (Event (scheme₃ Γ))) (H ld)
    (logs : ∀ x', (under x' (w.add (.step i run x y ns))).events = (L x').filter isMessage)
    (approved : ∀ x' l run' t o n, .step l run' (.inl t) o n ∈ L x' → .step l run' (.inl t) o n ∈ m.logs x' ∨
      ∃ q, t = .sign (plainRequest q) ∧ q.aux = x' ∧ (w.add (.step i run x y ns)).Started l run' (.sign q)) :
    Base C j runs (w.add (.step i run x y ns)) st { m with logs := L, holder := H, loaded := ld } :=
  { h with
    corrupt := fun l => corrupt_add.trans (h.corrupt l)
    tosses := fun l => (h.tosses l).trans (List.sublist_cons_self _ _).countP_le
    started := fun l run' a => (h.started l run' a).imp fun _ => started_add _
    logs := logs
    approved := fun x' l run' t ⟨o, n, a⟩ => (approved x' l run' t o n a).elim
      (fun a => (h.approved x' l run' t ⟨o, n, a⟩).imp fun _ b => ⟨b.1, b.2.1, started_add _ b.2.2⟩) id }
theorem note (h : Base C j runs w st m) (i run x y ns) (q : ∀ x', (under x' (w.add (.step i run x y ns))).events = (under x' w).events) :
    Base C j runs (w.add (.step i run x y ns)) st m :=
  h.logged i run x y ns m.logs m.holder m.loaded (fun x' => (q x').trans (h.logs x')) fun _ _ _ _ _ _ => .inl
theorem move (h : Base C j runs w st m) (r' : Option (Run Γ.ρ))
    (grow : ∀ v, m.owner (v, i) = some run → ∀ r₁ ∈ r', (r₁.trail ≠ [] ∧ r₁.trail.step 1 = v) ∧ ∃ r ∈ st i run, r.trail.length ≤ r₁.trail.length) :
    Base C j runs w (update st i (update (st i) run r')) m := by
  have reach {v l k} : Reached m.owner st v l k → Reached m.owner (update st i (update (st i) run r')) v l k := fun ⟨run', o, a⟩ =>
    ⟨run', o, fun r hr => by
      obtain ⟨rfl, rfl, h'⟩ | ⟨-, h'⟩ := mem_move hr
      · obtain ⟨-, r₀, h₀, le⟩ := grow v o r h'; exact (a r₀ h₀).trans le
      · exact a r h'⟩
  exact { h with
    owner := fun v l run' o => ⟨(h.owner v l run' o).1, fun r hr => by
      obtain ⟨rfl, rfl, h'⟩ | ⟨-, h'⟩ := mem_move hr
      exacts [(grow v o r h').1, (h.owner v l run' o).2 r h']⟩
    made := fun v l t d a => let ⟨p, q⟩ := h.made v l t d a; ⟨reach p, q⟩
    shown := fun v l a => reach (h.shown v l a)
    boxes := fun l x a => reach (h.boxes l x a) }
/-- The piece and the opening of a run that has sent no padded image may change. -/
theorem reset (h : Base C j runs w st m) (no : ∀ v t o, m.made (v, i) = some (t, o) → m.owner (v, i) ≠ some run) (p op) :
    Base C j runs w st { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op } :=
  { h with
    made := fun v l t o a => let ⟨p', q, r, z⟩ := h.made v l t o a
      ⟨p', q, r, fun x hx run' e => by
        have ne : (l, run') ≠ (i, run) := by rintro ⟨⟩; exact no v t o a e
        show ∃ pad : Dig × Image, m.table (.pad t l (update m.op (i, run) op (l, run'))) = some pad ∧
          x = (pad.1, image (m.seed v).2.2 (update m.piece (i, run) p (l, run')) + pad.2)
        rw [update_of_ne ne, update_of_ne ne]; exact z x hx run' e⟩ }
theorem toss (h : Base C j runs w st m) (free : m.sent (i, run) = none) (count : m.tosses i < w.events.countP (isStart i))
    (cap : m.tosses i < runs i) (start : ∃ t, w.Started i run t) (d) : Base C j runs w st (m.after (.act i run .toss) d) := by
  show Base C j runs w st { m with tosses := update m.tosses i (m.tosses i + 1), sent := update m.sent (i, run) (some d) }
  exact { h with
    tosses := fun l => by
      by_cases e : l = i
      · subst e; exact (update_self l (m.tosses l + 1) m.tosses).le.trans count
      · exact (update_of_ne e _ _).le.trans (h.tosses l)
    cap := by
      by_cases e : j = i
      · subst e; exact (update_self j (m.tosses j + 1) m.tosses).le.trans cap
      · exact (update_of_ne e _ _).le.trans h.cap
    few := fun S a => by
      show #S ≤ update m.tosses i (m.tosses i + 1) j
      by_cases e : j = i
      · subst e; rw [update_self]
        refine (card_le_card (subset_insert_iff.2 (Subset.refl (S.erase run)))).trans ((card_insert_le ..).trans (Nat.succ_le_succ (h.few _ fun r hr => ?_)))
        exact (of_upd (a r (mem_of_mem_erase hr))).resolve_left fun c => ne_of_mem_erase hr (Prod.mk.inj c).2
      · rw [update_of_ne e]; exact h.few S fun r hr => (of_upd (a r hr)).resolve_left fun c => e (Prod.mk.inj c).1
    started := fun l run' a => by
      obtain e | a := of_upd a
      · cases e; exact start
      · exact h.started l run' a
    owner := fun v l run' o => ⟨upd_some free (h.owner v l run' o).1, (h.owner v l run' o).2⟩ }
/-- A run takes a view. -/
theorem own (h : Base C j runs w st m) {r} (hr : st i run = some r) (nil : r.trail = []) (free : m.owner (v, i) = none)
    (sent : m.sent (i, run) = some (v i).digest) (b) :
    Base C j runs w (update st i (update (st i) run (some ⟨[v], b⟩))) { m with owner := update m.owner (v, i) (some run) } := by
  have reach {v' l k} : Reached m.owner st v' l k → Reached (update m.owner (v, i) (some run))
      (update st i (update (st i) run (some ⟨[v], b⟩))) v' l k := fun ⟨run', o, a⟩ =>
    ⟨run', upd_some free o, fun r₁ h₁ => by
      obtain ⟨rfl, rfl, -⟩ | ⟨-, h₁⟩ := mem_move h₁
      exacts [(((h.owner v' l run' o).2 r hr).1 nil).elim, a r₁ h₁]⟩
  exact { h with
    count := h.count.imp fun S a => ⟨a.1, fun r hr => (a.2 r hr).imp fun _ => upd_some free⟩
    owner := fun v' l run' o => by
      obtain ⟨e, rfl⟩ | o' := of_upd_some o
      · cases e
        refine ⟨sent, fun r₁ h₁ => ?_⟩
        rw [update_self, update_self] at h₁; cases h₁; exact ⟨List.cons_ne_nil _ _, rfl⟩
      · refine ⟨(h.owner v' l run' o').1, fun r₁ h₁ => ?_⟩
        obtain ⟨rfl, rfl, h₂⟩ | ⟨-, h₁⟩ := mem_move h₁
        · exact (((h.owner v' l run' o').2 r hr).1 nil).elim
        · exact (h.owner v' l run' o').2 r₁ h₁
    made := fun v' l t d a => by
      obtain ⟨p, q, r, z⟩ := h.made v' l t d a
      refine ⟨reach p, q, r, fun x hx run' e => z x hx run' ?_⟩
      obtain ⟨_, o, -⟩ := p
      exact (of_upd_some e).resolve_left fun c => by rw [c.1, free] at o; cases o
    shown := fun v l a => reach (h.shown v l a)
    boxes := fun l x a => reach (h.boxes l x a)
    number := fun v a => upd_ne_none (h.number v a) }
/-- A view gets its number. -/
theorem numbered (h : Base C j runs w st m) (num : m.number v = none) (own : m.owner (v, j) ≠ none)
    (room : ∃ S : Finset ℕ, m.count < #S ∧ ∀ run ∈ S, ∃ v, m.owner (v, j) = some run) (r K) :
    Base C j runs w st { m with count := m.count + 1, number := update m.number v (some r), coins := update m.coins v K } := by
  have ne {v'} (a : m.number v' ≠ none) : v' ≠ v := by rintro rfl; exact a num
  exact { h with
    count := room
    said := fun v' b a => let ⟨p, q⟩ := h.said v' b a; ⟨upd_ne_none p, q.trans (congrFun (update_of_ne (ne p) K m.coins).symm j)⟩
    made := fun v' l t d a => let ⟨p, q, r, z⟩ := h.made v' l t d a
      ⟨p, ⟨upd_ne_none q.1, q.2.mono (fun _ _ => id) (update_of_ne (ne q.1) _ _)⟩,
        fun l' => (r l').trans (congrFun (update_of_ne (ne q.1) K m.coins).symm l'), z⟩
    number := fun v' a => by
      obtain rfl | a := of_upd a
      exacts [own, h.number v' a] }
theorem seed (h : Base C j runs w st m) {y} (found : Found m v y) : Base C j runs w st { m with seed := update m.seed v y } := by
  have same {v'} (a : Seeded m v') : update m.seed v y v' = m.seed v' := by
    by_cases e : v' = v
    · subst e; rw [update_self]; exact found.unique a.2
    · exact update_of_ne e _ _
  exact { h with
    made := fun v' l u d a => let ⟨p, q, r, z⟩ := h.made v' l u d a
      ⟨p, ⟨q.1, show Found m v' (update m.seed v y v') from (same q).symm ▸ q.2⟩, r, by simpa only [same q] using z⟩ }
theorem hide (h : Base C j runs w st m) (reach : Reached m.owner st v i 2) (seeded : Seeded m v) {t : Trail Γ.ρ}
    (bytes : ∀ l, (t.step 2 l).bytes = m.coins v l) (o) (pad : ∀ h ∈ o, ∀ run, m.owner (v, i) = some run → ∃ pad,
      m.table (.pad t i (m.op (i, run))) = some pad ∧ h = (pad.1, image (m.seed v).2.2 (m.piece (i, run)) + pad.2)) :
    Base C j runs w st { m with made := update m.made (v, i) (some (t, o)) } :=
  { h with
    made := fun v' l t' d' a => by
      obtain ⟨e, e'⟩ | a := of_upd_some a
      · cases e; cases e'; exact ⟨reach, seeded, bytes, pad⟩
      · exact h.made v' l t' d' a }
theorem opens (h : Base C j runs w st m) (reach : Reached m.owner st v i 3) (E) :
    Base C j runs w st { m with echo := E, shown := insert (v, i) m.shown } :=
  { h with
    shown := fun v' l a => by
      obtain e | a := a
      · cases e; exact reach
      · exact h.shown v' l a }
theorem keep (h : Base C j runs w st m) {x : Data Γ.ρ} (reach : Reached m.owner st x.first i 4) (p) :
    Base C j runs w st { m with boxes := update m.boxes (i, x) (some p) } :=
  { h with
    ids := fun l hl x a => upd_ne_none (h.ids l hl x a)
    boxes := fun l x' a => by
      obtain e | a := of_upd a
      · cases e; exact reach
      · exact h.boxes l x' a }
theorem message (h : Base C j runs w st m) (x y) (o : Option (scheme₃ Γ).Out) (ns) :
    Base C j runs (w.add (.step i run (.inr (.session x y)) (o.elim .quiet .inner) ns)) st (m.after (.act i run (.session x (.inr y))) o) := by
  rcases o with _ | o
  · exact h.note _ _ _ _ _ fun _ => rfl
  · refine h.logged _ _ _ _ _ (update m.logs x (.step i run (.inr y) o [] :: m.logs x)) _ m.loaded (fun x' => ?_) fun x' l run' t o' n a => .inl ?_
    · have := h.logs x'
      by_cases e : x' = x
      · subst e; simpa [under, Log.add, List.filter_cons, isMessage] using this
      · simpa [under, Log.add, e, Ne.symm e] using this
    · by_cases e : x' = x
      · subst e; simpa using a
      · rwa [update_of_ne e] at a
theorem approve (h : Base C j runs w st m) (q) (o : Option (scheme₃ Γ).Out) (ns) :
    Base C j runs (w.add (.step i run (.inl (.sign q)) (o.elim .quiet .inner) ns)) st
      (m.after (.act i run (.session q.aux (.inl (.sign (plainRequest q))))) o) := by
  rcases o with _ | o
  · exact h.note _ _ _ _ _ fun _ => rfl
  · refine h.logged _ _ _ _ _ (update m.logs q.aux (.step i run (.inl (.sign (plainRequest q))) o [] :: m.logs q.aux)) _ m.loaded
      (fun x' => Eq.trans (b := (under x' w).events) rfl ((h.logs x').trans ?_)) fun x' l run' t o' n a => ?_
    · by_cases e : x' = q.aux
      · subst e; rw [update_self]; rfl
      · rw [update_of_ne e]
    · by_cases e : x' = q.aux
      · subst e
        rw [update_self] at a
        obtain e | a := List.mem_cons.1 a
        · cases e; exact .inr ⟨q, rfl, rfl, _, _, List.mem_cons_self⟩
        · exact .inl a
      · rw [update_of_ne e] at a; exact .inl a
/-- A signature. -/
theorem sign (h : Base C j runs w st m) (x : Item Γ.ρ) (one : i = j → ∀ v b, x = .inl (v, b) → m.number v ≠ none ∧ b.bytes = m.coins v j)
    (two : i ∉ C → ∀ y, x = .inr y → m.boxes (i, y) ≠ none) : Base C j runs w st (signing m i x) :=
  { h with
    said := fun v b a => by
      obtain a | ⟨e, e'⟩ := mem_signing.1 a
      exacts [h.said v b a, one e.symm v b e'.symm]
    ids := fun l hl y a => by
      obtain a | ⟨rfl, e⟩ := mem_signing.1 a
      exacts [h.ids l hl y a, two hl y e.symm] }
theorem allows (h : Base C j runs w st m) {Qa Qs Qr x y} (a : (model₃ Γ Qa Qs Qr).allows (under x w) i run (.inr y)) :
    (model₃ Γ Qa Qs Qr).allows (m.log x) i run (.inr y) := by
  have e {β : Type} (f : Event (scheme₂ Γ) → Option β) (h₁ : ∀ i run t o n, f (.step i run (.inl t) o n) = none) (h₂ : ∀ i, f (.corrupt i) = none) :
      (plainLog (under x w)).events.filterMap f = (plainLog (m.log x)).events.filterMap f := by
    simp only [plainLog, h.logs x, Mach.log]
    induction m.logs x with
    | nil => rfl
    | cons e l ih => rcases e with ⟨i, run, t | y, o, n⟩ | i <;> simp [isMessage, List.filter_cons, List.filterMap_cons, h₁, h₂, ih]
  obtain ⟨y, os⟩ := y
  cases y <;> first | trivial | (simp only [model₃, model₂, Sum.map_inr] at a ⊢; rwa [← e _ (fun _ _ _ _ _ => rfl) fun _ => rfl])
theorem won (h : Base C j runs w st m) (ok : ¬ m.stop) (hj : j ∉ C) {f} (win : Wins f (w, st) m) : m.Won j f.1 f.2.1 :=
  ⟨ok, h.ids j hj _ (win.1 j), fun l run r s e => by
    obtain ⟨q, c, a, s'⟩ := h.approved _ l run _ s
    cases c; exact win.2 l run q s' a e⟩
/-- There is room for the view of a further run of `j`. -/
theorem room (h : Base C j runs w st m) (sent : m.sent (j, run) ≠ none) (no : ∀ v, m.owner (v, j) ≠ some run) :
    ∃ S : Finset ℕ, run ∉ S ∧ m.count ≤ #S ∧ #S < runs j ∧ ∀ run ∈ S, ∃ v, m.owner (v, j) = some run := by
  obtain ⟨S, le, a⟩ := h.count
  have new : run ∉ S := fun c => let ⟨v, e⟩ := a _ c; no v e
  refine ⟨S, new, le, ?_, a⟩
  have := h.few (insert run S) fun r hr => by
    obtain rfl | hr := mem_insert.1 hr
    · exact sent
    · obtain ⟨v, e⟩ := a r hr; simp [(h.owner _ _ _ e).1]
  rw [card_insert_of_notMem new] at this
  exact lt_of_lt_of_le this h.cap
end Base

/-- What a change may touch, so that the open runs of other labels stay as they are. -/
structure Spares (m m' : Mach Γ R) (l : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) : Prop where
  sent : ∀ d, m.sent (l, run) = some d → m'.sent (l, run) = some d
  owner : ∀ r, m.owner (v, l) = some r → m'.owner (v, l) = some r
  made : ∀ d, m.made (v, l) = some d → m'.made (v, l) = some d
  shown : (v, l) ∈ m.shown → (v, l) ∈ m'.shown
  op : m'.op (l, run) = m.op (l, run)
  echo : l = j → m.owner (v, l) = some run → m'.echo v = m.echo v
theorem Live.spare {r : Run Γ.ρ} (h : Live j m i run r) (s : Spares (j := j) m m' i run (r.trail.step 1)) : Live j m' i run r :=
  ⟨fun a => s.sent _ (h.first a), fun a => s.owner _ (h.owned a), fun a => s.made _ (h.two a), fun a => let ⟨p, q, x, y⟩ := h.three a
    ⟨s.shown p, q.trans s.op.symm, s.made _ x, fun e => s.echo e (h.owned (by rintro c; simp [c] at a)) ▸ y e⟩⟩
theorem Spares.of_frame (f : Frame m m') (l run v) : Spares (j := j) m m' l run v := by
  obtain ⟨-, T, b, c, s, -, rfl⟩ := f
  exact ⟨fun _ => id, fun _ => id, fun _ => id, id, rfl, fun _ _ => rfl⟩
theorem Good.frame (h : Good C j runs w st m) (f : Frame m m') : Good C j runs w st m' :=
  ⟨h.toBase.frame f, fun l run r hr => (h.live l run r hr).spare (.of_frame f ..)⟩
theorem Good.of_base {w' : Logs Γ test} (h : Good C j runs w st m) (b : Base C j runs w' st m') (s : ∀ l run v, Spares (j := j) m m' l run v) :
    Good C j runs w' st m' := ⟨b, fun l run r hr => (h.live l run r hr).spare (s ..)⟩
/-- The invariant after a step of the run `run` of `i`. -/
theorem Good.next {w' : Logs Γ test} {r' : Option (Run Γ.ρ)} (h : Good C j runs w st m) (b : Base C j runs w' (update st i (update (st i) run r')) m')
    (others : ∀ l run', (l, run') ≠ (i, run) → ∀ r ∈ st l run', Spares (j := j) m m' l run' (r.trail.step 1)) (own : ∀ r ∈ r', Live j m' i run r) :
    Good C j runs w' (update st i (update (st i) run r')) m' :=
  ⟨b, fun l run' r hr => by
    obtain ⟨rfl, rfl, a⟩ | ⟨ne, a⟩ := mem_move hr
    exacts [own r a, (h.live l run' r a).spare (others l run' ne r a)]⟩

end Glaze.Game.RimeKeys.Plant.Order
