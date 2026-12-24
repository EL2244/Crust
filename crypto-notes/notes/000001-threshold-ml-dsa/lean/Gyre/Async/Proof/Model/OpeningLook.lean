import Gyre.Async.Proof.Model.OpeningServe
import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {x : Proc P A} {r : Res P A}

theorem filter_some {α : Type} {o : Option α} {p : α → Bool} {a : α} (h : o.filter p = some a) :
    o = some a ∧ p a = true := by
  cases o with
  | none => simp [Option.filter] at h
  | some b =>
    by_cases hb : p b = true
    · simp only [Option.filter, hb, if_true, Option.some.injEq] at h
      subst h
      exact ⟨rfl, hb⟩
    · simp [Option.filter, hb] at h

theorem running_get {σ : State P A} {pid : ℕ} {x : Proc P A} (h : σ.running pid = some x) :
    σ.procs[pid]? = some x :=
  (filter_some h).1

theorem heldDec_mem {x : Proc P A} {s : Sid P A} {k : Dec} {e : Entry P A} (h : x.heldDec s k = some e) :
    .held e ∈ x.mem ∧ e.dec = some (s, k) := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨h1, rfl⟩ := hf
    exact ⟨ha, h1⟩
  · cases hf

theorem openedAt_mem {x : Proc P A} {s : Sid P A} {st : Step} {xs : List A} (h : x.openedAt s st = some xs) :
    .opened s st xs ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem ptsOn_mem {x : Proc P A} {s : Sid P A} {i : ℕ} {H : Header P A} {xs : List A}
    (h : x.ptsOn s i H = some xs) : .pts s i H xs ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem ptsOn_some {s : Sid P A} {i : ℕ} {H : Header P A} {xs : List A} (h : .pts s i H xs ∈ x.mem) :
    ∃ ys, x.ptsOn s i H = some ys :=
  Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, h, by simp⟩)

theorem joinedAt_mem {s : Sid P A} {y : ℕ × Share A} (h : x.joinedAt s = some y) :
    .joined s y.1 y.2 ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ha
  · cases hf

theorem goodOn_mem {s : Sid P A} {i : ℕ} {H : Header P A} {z : List A × List A} (h : x.goodOn s i H = some z) :
    .good s i H z.1 z.2 ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem dealtAt_mem {s : Sid P A} {b : ℕ} {z : List (List A) × Header P A} (h : x.dealtAt s b = some z) :
    .dealt s z.1 z.2 ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem startedOn_mem {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A} (h : x.startedOn s st run = some pub) :
    .used s st run pub ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem heldProof_mem {s : Sid P A} {st : Step} {run j : ℕ} {pf : Proof P A}
    (h : x.heldProof s st run j = some pf) : .proofHeld s st run j pf ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem endsAt_mem {s : Sid P A} {st : Step} {run j : ℕ} {e : List A}
    (h : x.endsAt s st run j = some e) : .ends s st run j e ∈ x.mem := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hf
    exact ha
  · cases hf

theorem frame_mem {x : Proc P A} {s : Sid P A} {h : ℕ} {nm : Name} {pay : Pay P A}
    (hf : x.frame s h nm = some pay) : .got s h pay ∈ x.mem ∧ pay.name = nm := by
  have h1 := List.mem_of_find?_eq_some hf
  have h2 := List.find?_some hf
  refine ⟨?_, by simpa using h2⟩
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 h1
  split at e
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ha
  · cases e

theorem live_spec {x : Proc P A} {s : Sid P A} {y : ℕ × Share A} (h : c.live x s = some y) :
    c.current x s = true ∧ .joined s y.1 y.2 ∈ x.mem := by
  unfold Ctx.live at h
  split_ifs at h with hc
  exact ⟨hc, joinedAt_mem h⟩

theorem vecOf_toKing {s : Sid P A} {h : ℕ} {st : Step} {xs : List A}
    (hv : x.vecOf s h (10, some st, 1, 0) = some xs) : .got s h (.toKing st xs) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay <;> simp_all [Pay.name]

theorem vecOf_fromKing {s : Sid P A} {h : ℕ} {st : Step} {run : ℕ} {xs : List A}
    (hv : x.vecOf s h (11, some st, run, 0) = some xs) : .got s h (.fromKing st run xs) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay <;> simp_all [Pay.name]

theorem vecOf_shown {s : Sid P A} {h : ℕ} {st : Step} {xs : List A}
    (hv : x.vecOf s h (16, some st, 1, 0) = some xs) : .got s h (.shown st xs) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay <;> simp_all [Pay.name]

theorem vecOf_part {s : Sid P A} {h : ℕ} {st : Step} {xs : List A}
    (hv : x.vecOf s h (19, some st, 1, 0) = some xs) : .got s h (.part st xs) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay <;> simp_all [Pay.name]

theorem vecOf_ends {s : Sid P A} {h : ℕ} {st : Step} {run j : ℕ} {xs : List A}
    (hv : x.vecOf s h (15, some st, run, j) = some xs) : .got s h (.ends st run j xs) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay <;> simp_all [Pay.name]

def proofPay (st : Step) (run : ℕ) (pf : Proof P A) : Pay P A := if run = 1 then .check st pf else .proof st pf

theorem firstProof_mem {s : Sid P A} {st : Step} {run j : ℕ} {pf : Proof P A}
    (h : x.firstProof s st run j = some pf) : .got s j (proofPay st run pf) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hm, hn⟩ := frame_mem hp
  unfold proofPay
  split_ifs at hn ⊢ <;> cases pay <;> simp_all [Pay.name]

theorem openedAll_spec {x : Proc P A} {s : Sid P A} : ∀ {sts : List Step} {vals : List (Step × List A)},
    x.openedAll s sts = some vals → vals.map (·.1) = sts ∧ ∀ y ∈ vals, x.openedAt s y.1 = some y.2
  | [], vals, h => by
    simp only [Proc.openedAll, List.mapM_nil] at h
    cases h
    simp
  | st :: sts, vals, h => by
    unfold Proc.openedAll at h
    rw [List.mapM_cons] at h
    cases hxs : x.openedAt s st with
    | none => simp [hxs] at h
    | some xs =>
    cases hvs : List.mapM (fun st => (x.openedAt s st).map fun xs => (st, xs)) sts with
    | none => simp [hxs, hvs] at h
    | some vs =>
    simp only [hxs, hvs, Option.map_some, Option.bind_some, Option.pure_def, Option.some.injEq, bind,
      Option.bind, pure] at h
    subst h
    obtain ⟨e1, e2⟩ := openedAll_spec hvs
    refine ⟨by simp [e1], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hxs
    · exact e2 y hy

theorem getD_map_idxOf {β : Type} [DecidableEq β] {l : List β} {v : β} (g : β → A) (hv : v ∈ l) :
    (l.map g).getD (l.idxOf v) 0 = g v := by
  have hl := List.idxOf_lt_length_iff.2 hv
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf]

theorem gateDec_none {x : Proc P A} {g : Flag} {s : Sid P A} {k : Dec} :
    Ctx.gateDec Faults.none x g s k = x.heldDec s k := by
  simp [Ctx.gateDec, Faults.none]

theorem flag_off (g : Flag) : Faults.none g = false := rfl

theorem mapM_spec {α β : Type} {f : α → Option β} : ∀ {l : List α} {ms : List β}, l.mapM f = some ms →
    ms.length = l.length ∧ ∀ (i : ℕ) (b : β), ms[i]? = some b → ∃ a, l[i]? = some a ∧ f a = some b
  | [], ms, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | a :: l, ms, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_some, Option.pure_def, Option.some.injEq, bind, Option.bind, pure] at h
        subst h
        obtain ⟨e1, e2⟩ := mapM_spec hl
        refine ⟨by simp [e1], fun i b' hb' => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb' ⊢
          exact ⟨a, rfl, hb' ▸ ha⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hb' ⊢
          exact e2 i b' hb'

theorem gateMsg_held {x : Proc P A} {s : Sid P A} {i m : ℕ} (h : Ctx.gateMsg Faults.none x s i = some m) :
    .held (.msg s i m) ∈ x.mem := by
  simp only [Ctx.gateMsg, gateDec_none, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨hm, hd⟩ := heldDec_mem he
  cases e
  case msg s' i' m' =>
    simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq, Dec.msg.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [Option.some.injEq] at h
    subst h
    exact hm
  all_goals simp [Entry.dec] at hd

theorem gateDeal_held {s : Sid P A} {b : ℕ} {D : Stmts P A} (h : Ctx.gateDeal Faults.none x s b = some D) :
    .held (.deal s b D) ∈ x.mem := by
  simp only [Ctx.gateDeal, gateDec_none, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨hm, hd⟩ := heldDec_mem he
  cases e <;> simp_all [Entry.dec, Faults.none]

theorem gateFix_held {s : Sid P A} {g : Flag} {acks : Acks A} (h : Ctx.gateFix Faults.none x g s = some acks) :
    .held (.fix s acks) ∈ x.mem := by
  simp only [Ctx.gateFix, gateDec_none, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨hm, hd⟩ := heldDec_mem he
  cases e <;> simp_all [Entry.dec]

theorem mapM_range' {β : Type} {f : ℕ → Option β} {k : ℕ} {ms : List β} (h : (List.range' 1 k).mapM f = some ms) :
    ms.length = k ∧ ∀ (i : ℕ) (b : β), ms[i]? = some b → f (i + 1) = some b := by
  obtain ⟨hl, hget⟩ := mapM_spec h
  simp only [List.length_range'] at hl
  refine ⟨hl, fun i b hi => ?_⟩
  obtain ⟨a, ha, hg⟩ := hget i b hi
  have hi' : i < k := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    omega
  rw [List.getElem?_range' hi'] at ha
  obtain rfl := Option.some.inj ha
  rwa [show 1 + 1 * i = i + 1 by omega] at hg

theorem shapes_take {F : Faults} {s : Sid P A} (ds : List (Stmts P A)) (k : ℕ) :
    c.shapes F s (ds.take k) = (c.shapes F s ds).take k := by
  apply List.ext_getElem (by simp [Ctx.shapes])
  intro i h1 h2
  simp [Ctx.shapes]

theorem dealsFor_spec {s : Sid P A} {run : ℕ} {ds : List (Stmts P A)} (h : c.dealsFor Faults.none x s run = some ds) :
    (∀ (b : ℕ) (D : Stmts P A), ds[b]? = some D → .held (.deal s (b + 1) D) ∈ x.mem) ∧
      if run = 1 then ds.length = 1 else c.readsM s (c.shapes Faults.none s ds) = true := by
  unfold Ctx.dealsFor at h
  rw [show Faults.none Flag.mulDealsShort = false from rfl, if_neg Bool.false_ne_true] at h
  split_ifs at h ⊢
  · exact ⟨fun b D k => gateDeal_held ((mapM_range' h).2 b D k), (mapM_range' h).1⟩
  · obtain ⟨d2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l2, g2⟩ := mapM_range' h2
    split_ifs at h with hz
    · cases h
      refine ⟨fun b D k => gateDeal_held (g2 b D k), ?_⟩
      simp only [Ctx.readsM, ← shapes_take, List.take_of_length_le l2.le, hz, if_true, decide_eq_true_eq]
      simpa [Ctx.shapes] using l2
    · obtain ⟨l3, g3⟩ := mapM_range' h
      refine ⟨fun b D k => gateDeal_held (g3 b D k), ?_⟩
      have e : ds.take 2 = d2 := by
        apply List.ext_getElem (by simp [l2, l3])
        intro i h1 h2
        have k1 := g3 i _ (List.getElem?_eq_getElem (by omega))
        have k2 := g2 i _ (List.getElem?_eq_getElem h2)
        simpa using Option.some.inj (k1.symm.trans k2)
      simp only [Ctx.readsM, ← shapes_take, e, hz, if_false, decide_eq_true_eq]
      simpa [Ctx.shapes] using l3

theorem dealsFor_ne {s : Sid P A} {run : ℕ} {ds : List (Stmts P A)} (h : c.dealsFor Faults.none x s run = some ds) :
    ds ≠ [] := by
  rintro rfl
  have k := (dealsFor_spec h).2
  by_cases hr : run = 1
  · simp [hr] at k
  · by_cases hz : c.circ.rows s [] = 0 <;> simp [hr, Ctx.readsM, Ctx.shapes, hz] at k

theorem needs_spec {F : Faults} {s : Sid P A} {η : Shape} {f : ℕ → Option ℕ} {look : Step → Option (List A)}
    {st : Step} {j : ℕ} {sts : List Step} : c.needs F s η f look st = some (j, sts) ↔
      sts = c.needList F s η (Ctx.valuation look) st ∧ (∀ u ∈ sts, (look u).isSome = true) ∧
        c.servedBy F s η f (Ctx.valuation look) st = some j := by
  simp only [Ctx.needs, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq, List.all_eq_true]
  constructor
  · rintro ⟨h1, a, h2, rfl, rfl⟩
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨h1, j, h2, rfl, rfl⟩

theorem needsOn_spec {F : Faults} {s : Sid P A} {D : Stmts P A} {ms : List ℕ} {vals : List (Step × List A)}
    {st : Step} {j : ℕ} : c.needsOn F s D ms vals st = some (j, vals.map (·.1)) ↔
      vals.map (·.1) = c.needList F s (c.shape F s 1 D) (valsAt vals) st ∧
        c.servedBy F s (c.shape F s 1 D) (msgAt ms) (valsAt vals) st = some j := by
  rw [Ctx.needsOn, needs_spec]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun u hu => Option.isSome_iff_exists.2 (lookup_some hu), h.2⟩⟩

theorem pubFor_spec {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A}
    (h : c.pubFor Faults.none x s st run = some pub) :
    c.dealsFor Faults.none x s run = some pub.deals ∧
    c.needsOn Faults.none s pub.deal pub.msgs pub.vals st = some (pub.msgs.length, pub.vals.map (·.1)) ∧
    (∀ y ∈ pub.vals, .opened s y.1 y.2 ∈ x.mem) ∧
    (∀ (i m : ℕ), pub.msgs[i]? = some m → .held (.msg s (i + 1) m) ∈ x.mem) ∧
    (st.attemptNo = none → pub.msgs = []) ∧
    (if st.needs = some .fix then ∃ acks, pub.acks = some acks ∧ .held (.fix s acks) ∈ x.mem
      else pub.acks = none) := by
  simp only [Ctx.pubFor, flag_off, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
  obtain ⟨ds, hds, ⟨j, sts⟩, hz, vals, hv, h⟩ := h
  obtain ⟨rfl, -, hserv⟩ := needs_spec.1 hz
  obtain ⟨hkeys, hvals⟩ := openedAll_spec hv
  have hη : Shape.first (c.shapes Faults.none s ds) = c.shape Faults.none s 1 (ds.headD []) := by
    cases ds with
    | nil => exact absurd rfl (dealsFor_ne hds)
    | cons D ds => rfl
  rw [hη] at hkeys hserv
  have hV : ∀ l', Both (Ctx.valuation (x.openedAt s)) (valsAt vals)
      (c.needList Faults.none s (c.shape Faults.none s 1 (ds.headD [])) (Ctx.valuation (x.openedAt s)) st) l' := by
    intro l' u hu _
    have k := hvals _ (valsAt_mem (u := u) (by rw [hkeys]; exact hu))
    simp only [Ctx.valuation, k, Option.getD_some]
  have key : ∀ ms : List ℕ, ms.length = j → (∀ i, 1 ≤ i → i ≤ j → msgAt ms i = Ctx.gateMsg Faults.none x s i) →
      c.needsOn Faults.none s (ds.headD []) ms vals st = some (ms.length, vals.map (·.1)) := fun ms hl hm =>
    needsOn_spec.2 ⟨hkeys.trans (needList_congr (hV _)).1, hl ▸ servedBy_ext hserv hm (hV _)⟩
  have hop : ∀ y ∈ vals, Fact.opened s y.1 y.2 ∈ x.mem := fun y hy => openedAt_mem (hvals y hy)
  have plain : st.needs ≠ some .msg → j = 0 := fun hn => by
    cases hr : st.attemptNo with
    | none =>
      rw [servedBy_other hr] at hserv
      exact (Option.some.inj hserv).symm
    | some r => exact absurd (needs_msg_iff.2 ⟨r, hr⟩) hn
  rcases hn : st.needs with _ | k
  · simp only [hn, Option.some.injEq] at h
    subst h
    obtain rfl := plain (by simp [hn])
    exact ⟨hds, key [] rfl (by omega), hop, by simp, fun _ => rfl, by simp⟩
  · cases k
    · simp only [hn, Option.map_eq_some_iff] at h
      obtain ⟨ms, hms, rfl⟩ := h
      obtain ⟨hl, hget⟩ := mapM_range' hms
      refine ⟨hds, key ms hl fun i h1 h2 => ?_, hop, fun i m hi => gateMsg_held (hget i m hi), fun ht => ?_, by simp⟩
      · have k := hget (i - 1) _ (List.getElem?_eq_getElem (by omega))
        rw [show i - 1 + 1 = i by omega] at k
        rw [k, msgAt, if_neg (by omega), List.getElem?_eq_getElem (by omega)]
      · obtain ⟨r, hr⟩ := needs_msg_iff.1 hn
        rw [hr] at ht
        cases ht
    · simp only [hn, Option.map_eq_some_iff] at h
      obtain ⟨acks, ha, rfl⟩ := h
      obtain rfl := plain (by simp [hn])
      exact ⟨hds, key [] rfl (by omega), hop, by simp, fun _ => rfl, by simp [gateFix_held ha]⟩

theorem gate_spec {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A} (h : c.gate Faults.none x s st run = some pub) :
    c.pubFor Faults.none x s st run = some pub ∧ c.hasStep Faults.none s pub st = true ∧
      c.runsOn Faults.none s pub st = true ∧ (run = 1 ∨ (run = 2 ∧ c.modeOn Faults.none s pub st = .mul)) ∧
      ∀ D ∈ Ctx.countedAll Faults.none s pub.deals, ∀ d ∈ D, ∃ xs, .pts s d.1 d.2 xs ∈ x.mem := by
  unfold Ctx.gate at h
  obtain ⟨h1, h2⟩ := filter_some h
  simp only [flag_off, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  refine ⟨h1, h2.1.1.1, h2.1.1.2, h2.1.2, fun D hD d hd => ?_⟩
  obtain ⟨xs, e⟩ := Option.isSome_iff_exists.1 (h2.2 D hD d hd)
  exact ⟨xs, ptsOn_mem e⟩

theorem mem_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} {y : Fact P A} (h : y ∈ toAll s j pay) :
    y = .got s j (pay j) ∨ ∃ l, y = .made s l (pay l) := by
  simp only [toAll, List.mem_map] at h
  obtain ⟨l, _, rfl⟩ := h
  split_ifs with hl
  · subst hl
    exact Or.inl rfl
  · exact Or.inr ⟨l, rfl⟩

theorem takeFrame_spec {au : P → Signed P A → Bool} {q : P} {fr : Frame P A} {y : Fact P A}
    (h : y ∈ c.takeFrame Faults.none au x q fr) :
    (∃ z, c.live x fr.sid = some z ∧ z.1 = fr.dst) ∧ fr.sid.party fr.src = some q ∧
      (y = .got fr.sid fr.src fr.pay ∨ ∃ H, y = .first fr.sid fr.src H) := by
  unfold Ctx.takeFrame at h
  split_ifs at h with hg
  · simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, Faults.none, Bool.false_or] at hg
    obtain ⟨⟨⟨z, hz, hz1, -⟩, hq⟩, -⟩ := hg
    refine ⟨⟨z, hz, hz1⟩, hq, ?_⟩
    split at h
    · split_ifs at h
      · exact Or.inl (List.mem_singleton.1 h)
      · simp at h
    · split_ifs at h
      · split at h
        · split_ifs at h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inr ⟨_, rfl⟩
            · exact Or.inl (List.mem_singleton.1 h)
          · exact Or.inl (List.mem_singleton.1 h)
          · simp at h
        · exact Or.inl (List.mem_singleton.1 h)
      · simp at h
  · simp at h

end Opening

end Gyre.Async
