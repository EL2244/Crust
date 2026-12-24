import GyreHelped.Links.Proof.Follow.OpsCore
/-! # What keeps `Wire` -/
noncomputable section
namespace GyreHelped.Links.OpsProof
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w : St p L κ}

/-- A cell that makes no digest and no nonce. -/
def Inert (x : Own p L κ) : Prop := (∀ y, x ≠ .inl (.hash y)) ∧ ∀ a n, x ≠ .inr (.inr (.nonce a n))
theorem quiet (h : Wire X w) {b b' : (net p L).Book κ} {l : List (Own p L κ)} (I) (hl : ∀ x ∈ l, Inert x) (e1 : b'.ends = b.ends)
    (e2 : b'.made = b.made) (e3 : b'.nonces = b.nonces) (e3' : b'.started = b.started) (e4 : w.b.nonces ≤ b.nonces)
    (e5 : ∀ r a, b.ends r a matches .idle ∨ a ∈ (net p L).honest) (e6 : ∀ e ∈ b.used, e ∈ w.b.used ∨ w.c.runIn e.2.2.2 = some e.1) :
    Wire X ⟨b, { w.u with seen := l ++ w.u.seen }, b', w.c, I⟩ :=
  { h with
    ends := e1, made := e2, count := e3, started := e3', honest := e5
    seen := fun y => by
      rw [h.seen y]; exact ⟨fun k => List.mem_append_right _ k, fun k => (List.mem_append.1 k).elim (fun k => ((hl _ k).1 y rfl).elim) id⟩
    fresh := fun a n k => (List.mem_append.1 k).elim (fun k => ((hl _ k).2 a n rfl).elim) fun k => (h.fresh a n k).trans_le e4
    used := fun e k => (e6 e k).elim (h.used e) id }

theorem get_snoc (c : Core p) (l : List (Digest × Meaning p)) (hs) (d : Digest) :
    Core.get { c with hashed := hs, means := c.means ++ l } d = (c.get d).or ((l.find? (·.1 = d)).map (·.2)) := by
  simp only [Core.get, List.find?_append]
  cases c.means.find? _ <;> simp
theorem get_none (h : Wire X w) {d : Digest} (hd : ∀ e ∈ w.u.made, e.2 ≠ d) : w.c.get d = none := by
  rw [Core.get, Option.map_eq_none_iff, List.find?_eq_none]
  intro e he k
  obtain ⟨y, hy, e'⟩ := h.means e he
  exact hd _ (h.outs y hy) (e'.trans (by simpa using k))
theorem get_hashed (h : Wire X w) {d m} (e : w.c.get d = some m) : ∃ y ∈ w.c.hashed, X.h y = d := by
  obtain ⟨x, e1, -⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨y, hy, e'⟩ := h.means x (List.mem_of_find?_eq_some e1)
  exact ⟨y, hy, e'.trans (by simpa using List.find?_some e1)⟩
/-- A new digest. -/
theorem wire_hash (h : Wire X w) {y : Node p} (hy : y ∉ w.c.hashed) (h1 : ∀ e ∈ w.u.made, e.2 ≠ X.h y)
    (h2 : ∀ x ∈ (.inl (.hash y) : Own p L κ) :: w.u.seen, Own.names x ≠ some (X.h y)) {bad : Prop} (hb : ¬ bad) :
    let c := w.c.note X.cap y (X.h y)
    Wire X ⟨w.b, ⟨c, .inl (.hash y) :: w.u.seen, (y, X.h y) :: w.u.made, w.u.drawn, bad⟩, w.b', c, w.I⟩ ∧ w.c.Le c ∧
      y ∈ c.hashed ∧ c.starts = w.c.starts ∧ c.nonces = w.c.nonces ∧ c.kids = w.c.kids := by
  intro c
  have ec : c = { w.c with hashed := y :: w.c.hashed, means := w.c.means ++ ((w.c.meaning X.cap y).map (X.h y, ·)).toList } :=
    if_neg hy
  have g0 := get_none h h1
  have gnew : c.get (X.h y) = w.c.meaning X.cap y := by
    rw [ec, get_snoc, g0]; cases w.c.meaning X.cap y <;> simp
  have gold (d) (hd : d ≠ X.h y) : c.get d = w.c.get d := by
    rw [ec, get_snoc]; cases w.c.meaning X.cap y <;> simp [hd.symm]
  have le : w.c.Le c := ⟨fun d m e => by rw [gold d fun k => by rw [k, g0] at e; cases e]; exact e,
    fun y' k => by rw [ec]; exact List.mem_cons_of_mem _ k, fun r k e => by rw [ec]; exact e, by rw [ec], by rw [ec]⟩
  have same (y') (hy' : y' ∈ y :: w.c.hashed) : c.meaning X.cap y' = w.c.meaning X.cap y' := by
    refine meaning_congr (L := L) (κ := κ) y' (fun k => by rw [ec]; rfl) (fun d e => gold d fun k => h2 (.inl (.hash y')) ?_ (k ▸ e))
      (fun _ _ _ _ => by rw [ec]; exact ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩) fun _ _ _ _ _ => by rw [ec]; exact ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩
    rcases List.mem_cons.1 hy' with rfl | k
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((h.seen y').1 k)
  have eh : c.hashed = y :: w.c.hashed := by rw [ec]
  have ne (y') (k : y' ∈ w.c.hashed) : X.h y' ≠ X.h y := h1 _ (h.outs y' k)
  have one (d m) (e : w.c.get d = some m) (e' : w.c.meaning X.cap y = some m) (hm : ∀ r, m ≠ .stray r) : False := by
    obtain ⟨y', k, rfl⟩ := get_hashed h e
    rw [h.current y' k] at e
    exact hy (gives_inj h.apart (gives e') (gives e) rfl hm ▸ k)
  refine ⟨{ h with
    good := hb, core := rfl
    seen := fun y' => by simp only [eh, List.mem_cons, h.seen y', Sum.inl.injEq, In.hash.injEq]
    outs := fun y' k => by
      rcases List.mem_cons.1 (eh ▸ k) with rfl | k
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (h.outs y' k)]
    inj := fun a ha b hb e => by
      have ha' : a = y ∨ a ∈ w.c.hashed := List.mem_cons.1 (eh ▸ ha)
      have hb' : b = y ∨ b ∈ w.c.hashed := List.mem_cons.1 (eh ▸ hb)
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      exacts [ha'.trans hb'.symm, (ne _ hb' (ha' ▸ e.symm)).elim, (ne _ ha' (hb' ▸ e)).elim, h.inj a ha' b hb' e]
    means := fun e k => ?_
    current := fun y' k => ?_
    apart := fun d d' m e e' hm => ?_
    fresh := fun a n k => h.fresh a n (by simpa using k)
    starts := by rw [ec]; exact h.starts
    nonces := by rw [ec]; exact h.nonces
    startsOnce := by rw [ec]; exact h.startsOnce
    noncesOnce := by rw [ec]; exact h.noncesOnce
    kids := fun r k e => ?_
    keyed := fun d b V e => ?_
    used := fun e k => le.runIn (h.used e k) }, le, eh ▸ List.mem_cons_self, by rw [ec], by rw [ec], by rw [ec]⟩
  · dsimp only at k ⊢
    rw [ec] at k
    rcases List.mem_append.1 k with k | k
    · obtain ⟨y', a, b⟩ := h.means e k; exact ⟨y', le.hashed _ a, b⟩
    · obtain ⟨m, -, rfl⟩ : ∃ m, _ ∧ (X.h y, m) = e := by simpa using k
      exact ⟨y, eh ▸ List.mem_cons_self, rfl⟩
  · dsimp only at k ⊢
    rw [same y' (eh ▸ k)]
    rcases List.mem_cons.1 (eh ▸ k) with rfl | k
    exacts [gnew, (gold _ (ne _ k)).trans (h.current y' k)]
  · dsimp only at e e'
    by_cases a : d = X.h y <;> by_cases a' : d' = X.h y
    · rw [a, a']
    · rw [a, gnew] at e; rw [gold _ a'] at e'; exact (one _ _ e' e hm).elim
    · rw [a', gnew] at e'; rw [gold _ a] at e; exact (one _ _ e e' hm).elim
    · rw [gold _ a] at e; rw [gold _ a'] at e'; exact h.apart d d' m e e' hm
  · obtain ⟨dg, pk, a, b⟩ := h.kids r k (by rw [ec] at e; exact e)
    exact ⟨dg, pk, le.hashed _ a, b⟩
  · dsimp only at e ⊢
    rw [show c.kids = w.c.kids by rw [ec]]
    by_cases a : d = X.h y
    · rw [a, gnew] at e
      generalize em : Meaning.batch b V = m at e
      cases gives e <;> cases em
      · next k _ => obtain ⟨V, e⟩ := runOf_some k; simp [e]
      · next k => exact h.keyed _ _ _ k
    · rw [gold _ a] at e; exact h.keyed d b V e

/-- A helper's new nonce. -/
theorem wire_start (h : Wire X w) {j r v n} {b b' : (net p L).Book κ} (hk : (w.c.kids r).isSome)
    (h1 : (party (.inl j), v) ∉ w.u.drawn) (h2 : ∀ x ∈ w.u.seen, ¬ x.Nonced (party (.inl j)) v) {bad : Prop} (hb : ¬ bad)
    (eb : b = { w.b with nonces := w.b.nonces + 1 }) (eb' : b' = { w.b' with nonces := w.b'.nonces + 1 }) (en : n = w.b.nonces) (I) :
    let c : Core p := { w.c with starts := w.c.starts ++ [(j, r, v)] }
    Wire X ⟨b, ⟨c, .inr (.inr (.nonce (party (.inl j)) n)) :: w.u.seen, w.u.made, (party (.inl j), v) :: w.u.drawn, bad⟩, b', c, I⟩ := by
  subst eb eb' en
  exact { h with
    good := hb, core := rfl
    count := congrArg (· + 1) h.count
    seen := fun y => by simp only [List.mem_cons, reduceCtorEq, false_or]; exact h.seen y
    current := fun y k => (h.current y k).trans (meaning_congr (L := L) (κ := κ) (cap := X.cap) (c := w.c)
      (c' := { w.c with starts := w.c.starts ++ [(j, r, v)] }) y (fun _ => rfl) (fun _ _ => rfl)
      (fun kid t ns e => by
        subst e
        have no (a) : ¬ (j = a ∧ v = ns a) := fun ⟨e1, e2⟩ => h2 _ ((h.seen _).1 k) ⟨a, by rw [e1], e2.symm⟩
        refine ⟨fun a => number_snoc _ _ _ _ _ (no a), fun r' a => ?_⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, or_iff_left_iff_imp]
        exact fun ⟨e1, _, e2⟩ => (no a ⟨e1.symm, e2.symm⟩).elim) fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩).symm
    fresh := fun a n k => by
      rcases List.mem_cons.1 k with e | k
      · cases e; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.fresh a n k)
    starts := fun y k => by
      rcases List.mem_append.1 k with k | k
      · exact ⟨List.mem_cons_of_mem _ (h.starts y k).1, (h.starts y k).2⟩
      · cases List.mem_singleton.1 k; exact ⟨List.mem_cons_self, hk⟩
    nonces := fun y k => ⟨List.mem_cons_of_mem _ (h.nonces y k).1, (h.nonces y k).2⟩
    startsOnce := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h.startsOnce, List.nodup_singleton _, fun a ha b hb e => ?_⟩
      obtain ⟨y, k, rfl⟩ := List.mem_map.1 ha
      cases List.mem_singleton.1 hb
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact h1 (e1 ▸ e2 ▸ (h.starts y k).1) }
/-- A holder's new nonce. -/
theorem wire_nonce (h : Wire X w) {i r v n} {b b' : (net p L).Book κ} (hk : (w.c.kids r).isSome)
    (h1 : (party (.inr i), v) ∉ w.u.drawn) (h2 : ∀ x ∈ w.u.seen, ¬ x.Nonced (party (.inr i)) v) {bad : Prop} (hb : ¬ bad)
    (eb : b = { w.b with nonces := w.b.nonces + 1 }) (eb' : b' = { w.b' with nonces := w.b'.nonces + 1 }) (en : n = w.b.nonces) (I) :
    let c : Core p := { w.c with nonces := w.c.nonces ++ [(i, r, v)] }
    Wire X ⟨b, ⟨c, .inr (.inr (.nonce (party (.inr i)) n)) :: w.u.seen, w.u.made, (party (.inr i), v) :: w.u.drawn, bad⟩, b', c, I⟩ := by
  subst eb eb' en
  exact { h with
    good := hb, core := rfl
    count := congrArg (· + 1) h.count
    seen := fun y => by simp only [List.mem_cons, reduceCtorEq, false_or]; exact h.seen y
    current := fun y k => (h.current y k).trans (meaning_congr (L := L) (κ := κ) (cap := X.cap) (c := w.c)
      (c' := { w.c with nonces := w.c.nonces ++ [(i, r, v)] }) y (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩) fun kid rid rq pub e => by
        subst e
        have no (a) : ¬ (i = a ∧ v = rq.nonces a) := fun ⟨e1, e2⟩ => h2 _ ((h.seen _).1 k) ⟨a, by rw [e1], e2.symm⟩
        refine ⟨fun a => number_snoc _ _ _ _ _ (no a), fun r' a => ?_⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, or_iff_left_iff_imp]
        exact fun ⟨e1, _, e2⟩ => (no a ⟨e1.symm, e2.symm⟩).elim).symm
    fresh := fun a n k => by
      rcases List.mem_cons.1 k with e | k
      · cases e; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.fresh a n k)
    nonces := fun y k => by
      rcases List.mem_append.1 k with k | k
      · exact ⟨List.mem_cons_of_mem _ (h.nonces y k).1, (h.nonces y k).2⟩
      · cases List.mem_singleton.1 k; exact ⟨List.mem_cons_self, hk⟩
    starts := fun y k => ⟨List.mem_cons_of_mem _ (h.starts y k).1, (h.starts y k).2⟩
    noncesOnce := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h.noncesOnce, List.nodup_singleton _, fun a ha b hb e => ?_⟩
      obtain ⟨y, k, rfl⟩ := List.mem_map.1 ha
      cases List.mem_singleton.1 hb
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact h1 (e1 ▸ e2 ▸ (h.nonces y k).1) }
/-- The name of a run's key. -/
theorem wire_kid (h : Wire X w) {r dg pk V} (hy : .kid r dg pk ∈ w.c.hashed) (h0 : w.c.kids r = none) :
    let c : Core p := { w.c with kids := update w.c.kids r (some (X.h (.kid r dg pk), V)) }
    Wire X ⟨w.b, { w.u with core := c }, w.b', c, w.I⟩ ∧ w.c.Le c := by
  intro c
  have mono (r' k) (e : w.c.kids r' = some k) : c.kids r' = some k := by
    show update _ _ _ _ = _
    rw [update_of_ne fun a => by rw [a, h0] at e; cases e]; exact e
  have mono' (r') (e : (w.c.kids r').isSome) : (c.kids r').isSome := by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 e; rw [mono r' k e]; rfl
  have le : w.c.Le c := ⟨fun _ _ e => e, fun _ e => e, mono, List.prefix_rfl, List.prefix_rfl⟩
  have other (k) (hk : k ≠ X.h (.kid r dg pk)) : c.runOf k = w.c.runOf k := by
    unfold Core.runOf
    congr 1; funext r'
    by_cases a : r' = r
    · subst a; simp [c, h0, hk.symm]
    · simp [c, update_of_ne a]
  have old : w.c.runOf (X.h (.kid r dg pk)) = none := by
    cases e : w.c.runOf (X.h (.kid r dg pk)) with
    | none => rfl
    | some r' =>
      obtain ⟨V', e⟩ := runOf_some e
      obtain ⟨dg', pk', a, b⟩ := h.kids r' _ e
      cases h.inj _ a _ hy b
      rw [h0] at e; cases e
  have new (r') (e : c.runOf (X.h (.kid r dg pk)) = some r') : r' = r := by
    by_contra a
    obtain ⟨V', e⟩ := runOf_some e
    have e' : w.c.kids r' = some (X.h (.kid r dg pk), V') := by rw [← e]; exact (update_of_ne a ..).symm
    obtain ⟨dg', pk', a', b⟩ := h.kids r' _ e'
    cases h.inj _ a' _ hy b
    exact a rfl
  have no {r'} (k : (w.c.kids r').isSome) : r' ≠ r := fun a => by rw [a, h0] at k; cases k
  refine ⟨{ h with
    core := rfl
    current := fun y hy' => (h.current y hy').trans ?_
    starts := fun y k => ⟨(h.starts y k).1, mono' _ (h.starts y k).2⟩
    nonces := fun y k => ⟨(h.nonces y k).1, mono' _ (h.nonces y k).2⟩
    kids := fun r' k e => ?_
    keyed := fun d b V e => mono' _ (h.keyed d b V e)
    used := fun e k => le.runIn (h.used e k) }, le⟩
  · clear hy'
    show w.c.meaning X.cap y = c.meaning X.cap y
    have key (k) (m) (e : k = X.h (.kid r dg pk)) (y) (hy : (∃ t ns, y = .batch k t ns) ∨ ∃ rid rq pub, y = .label k rid rq pub) :
        ¬ Gives X.cap c y m := fun g => by
      subst e
      rcases hy with ⟨t, ns, rfl⟩ | ⟨rid, rq, pub, rfl⟩ <;> cases g
      · next a b => obtain ⟨j, b⟩ := b; exact no (h.starts _ b).2 (new _ a)
      · next a b => exact no (h.keyed _ _ _ b) (new _ a)
      · next a b => obtain ⟨j, b⟩ := b; exact no (h.nonces _ b).2 (new _ a)
    have none' (k) (e : k = X.h (.kid r dg pk)) (y) (hy : (∃ t ns, y = .batch k t ns) ∨ ∃ rid rq pub, y = .label k rid rq pub) :
        w.c.meaning X.cap y = c.meaning X.cap y := by
      cases e' : c.meaning X.cap y with
      | some m => exact (key k m e y hy (gives e')).elim
      | none => rcases hy with ⟨t, ns, rfl⟩ | ⟨rid, rq, pub, rfl⟩ <;> simp only [Core.meaning, e, old, Option.bind_none]
    cases y with
    | batch k t ns =>
      by_cases e : k = X.h (.kid r dg pk)
      · exact none' k e _ (.inl ⟨_, _, rfl⟩)
      · simp only [Core.meaning, other k e]; rfl
    | label k rid rq pub =>
      by_cases e : k = X.h (.kid r dg pk)
      · exact none' k e _ (.inr ⟨_, _, _, rfl⟩)
      · simp only [Core.meaning, other k e]; rfl
    | _ => rfl
  · by_cases a : r' = r
    · subst a
      have : k = (X.h (.kid r' dg pk), V) := by simpa [c] using e.symm
      subst this; exact ⟨dg, pk, hy, rfl⟩
    · exact h.kids r' k (by rw [← e]; exact (update_of_ne a ..).symm)
end GyreHelped.Links.OpsProof
