import Refine.MoulinMajorityFull.Proof.ReplayTake
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits gots csOf' psOf handOf handedAt lockAt)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {H : Here G} {j : Party G} {parts nonce seeds runs} {e : Road.Flown G}

theorem take_step (K : Kem) (hb : Batch t) (I : Holds X t j nonce seeds runs h e.1 H) (A : After X t parts h e.1) (F : Flew X e)
    (hn : h.length ≤ lockAt t) (sp : H.spread = false)
    (t2 : ∀ y ∈ (cutCommon e.1 e.2.2.1.common).listed j, y.2 = entryV X H H.l.last y.1)
    (li : H.lists = true → e.2.2.2.list j = H.l.last.entry j) (deal : t.slots = 0 → h.length = 1 → H.l.last.entry j = 0) :
    ∃ H', Computes X ((Here.take K e.2.2.1.common (bareAt e j)).run H) ((e.2.2.2, e.2.2.2.list), H') ∧
      Holds X t j nonce seeds runs (h ++ [e]) (nextV X e.1 e.2.2.1.common) H' := by
  have hF : H.l.fields = e.1.fields := by rw [fields_of I.attempts, fields_of A.attempts, I.t', A.t, I.n]
  obtain ⟨w, g, w1, w2, -⟩ := F.word
  obtain ⟨c1, -⟩ := cutAt_bare (l := H.l) (A.t ▸ hb) F.fitted w1 w2 (I.t'.trans A.t.symm) hF
  have cut := (cutAt_bare (l := { e.1 with party := j }) (A.t ▸ hb) F.fitted w1 w2 rfl rfl).2
  have bf := before hb hn
  rw [← A.n, ← A.t, ← fields_of A.attempts, A.n, A.t] at bf
  rw [I.party] at c1
  clear w1 w2
  have hn' : H.l.n = h.length := I.n.trans A.n
  have tr : t.attempts ≠ 0 := by obtain ⟨S, key, K, rfl⟩ := hb.form; have := hb.1.2.2.2.1; exact fun c => by simp only [Task.attempts] at c; omega
  generalize hc : e.2.2.1.common = c at *
  generalize hx : (⟨(cutCommon e.1 c).cs, bares (psOf e.1 e.2.1 g j)⟩ : Cut G) = x at c1
  have xb : x.bytes = (cutCommon e.1 c).bytes := by subst hx; rfl
  have xw : x.word = (cutCommon e.1 c).word := by subst hx; rfl
  have xl : x.listed j = (cutCommon e.1 c).listed j := by subst hx; rfl
  let l₁ : Link G := { H.l with sid := sidV X e.1 c, n := H.l.n + 1, digest := (midV X e.1 c).digest }
  let a : MoulinMajority.Stream := if e.1.n + 1 = 3 then X.gOf "audit" [sidV X e.1 c, x.word] else 0
  let r := l₁.common x { pk := fun _ => [] } a c
  have hr : r = e.2.2.2 := by
    rw [F.heard, hc, heardV, ← xw]; subst hx; simp only [r, Link.common, l₁, midV, I.t', A.t, I.n]; rfl
  let l₂ : Link G := { l₁ with ditherSalt := if H.l.n = 1 then x.word else H.l.ditherSalt, audited := if H.l.n = 2 then r.audited else H.l.audited }
  have nu : l₂.ditherSalt = (nextV X e.1 c).ditherSalt := by simp only [l₂, nextV, xw, I.n, I.nu, Nat.add_eq_right, Nat.reduceEqDiff]
  have aud : l₂.audited = (nextV X e.1 c).audited := by
    simp only [l₂, nextV, hr, F.heard, hc, I.n, I.audited, Nat.reduceEqDiff]
  choose arc arc1 arc2 using fun o a b => computes_arc (X := X) (H := { H with l := l₂ }) o a b
  let named := if H.l.n = 0 then ((t.partyList ++ t.receiverList).erase j).map fun a => (a, arc a j a, arc a a j) else []
  let d := if H.l.n = 1 then seeds.zipIdx.map (ditherV X t l₂.sid l₂.ditherSalt j) else []
  rw [← hr] at li ⊢
  refine ⟨{ H with
    l := { l₂ with taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range l₂.live).countP fun n => (y 0 n).1 = 1 }
    streams := if H.l.n = 0 then fun a => named.lookup a else H.streams, received := t.receives H.l.n H.received (l₂.received x)
    dither := if H.l.n = 1 then fun c => d.getD c 0 else H.dither, past := r :: H.past }, ?_, ?_⟩
  · have e1 : Computes X (if H.l.n = 0 then hashAt "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else pure H.l.sid)
        (sidV X e.1 c) := by
      rw [sidV, I.n, I.parts, I.t', hb.news, List.append_nil, xb, I.sid, A.t]; exact computes_if (computes_hash _ _) (computes_pure _)
    have e2 : Computes X (hashAt "view" [if H.l.n = 0 then sidV X e.1 c else H.l.digest, c]) (midV X e.1 c).digest := by
      rw [I.n, I.dg]; exact computes_hash _ _
    have e3 : Computes X (if H.l.n = 0 ∧ H.bare = false then { H with l := l₂ }.keyed K x else pure { H with l := l₂ }) { H with l := l₂ } := by
      rw [if_neg (by simp [I.bare])]; exact computes_pure _
    have e4 : Computes X (if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 then gAt "audit" [sidV X e.1 c, x.word] else pure 0) a := by
      simp only [a, I.n, I.t', tr, ne_eq, not_false_eq_true, and_true, Nat.reduceEqDiff]
      exact computes_if (computes_g _ _) (computes_pure _)
    have e0 : Computes X (if H.bare then pure ∅ else H.spoiled x) ∅ := by rw [if_pos I.bare]; exact computes_pure _
    have ht := I.t'; have hj := I.party; have hs := I.seeds'
    subst ht hj hs
    rw [Here.take, StateT.run_bind]
    refine Computes.bind (a := (⟨H.l.n, x, r, r.list⟩, { H with l := l₂ })) ?_ ?_
    · unfold Here.takeHead
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      rw [show cutAt H.bare H.l c _ = some x from I.bare ▸ c1]
      dsimp only
      rw [xl]
      split
      all_goals
        try (refine computes_lift (computes_entry _) ?_; refine computes_lift (computes_need (t2 _ ‹_›)) ?_)
        refine computes_lift e0 ?_
        refine computes_lift e1 ?_
        refine computes_lift e2 ?_
        refine computes_lift e4 ?_
        refine computes_lift (computes_need ?_) ?_
        · exact fun u => u.2 ((congrFun (if_neg (by simp [sp])) _).trans (li u.1))
        simp only [Finset.notMem_empty, Finset.filter_false, Finset.min_empty, sp, Bool.false_eq_true, if_false]
        exact computes_pure _
    · unfold Here.takeTail
      simp only [StateT.run_bind (x := get), StateT.run_get, pure_bind]
      refine computes_lift e3 ?_
      refine computes_lift (computes_if (computes_mapM _ fun o _ => ((arc1 _ _ _).map _).seq (arc1 _ _ _)) (computes_pure _)) ?_
      refine computes_lift (computes_if (computes_mapM _ fun y _ => (computes_each 8 _ _ fun _ => computes_g _ _).map _) (computes_pure _)) ?_
      refine computes_lift (a := H.wide) (by rw [if_neg fun u => by have := u.1; have := (commit_le H.l.task).1; omega]; exact computes_pure _) ?_
      exact computes_pure _
  · refine ⟨I.t', I.party, I.parts, I.nonce', by simp only [l₂, l₁, nextV, midV, I.n], rfl, rfl, nu, aud, I.attempts, I.bare, I.seeds', I.runs', I.picks,
      fun _ a ha u hu => ?_, ?_, fun two => ?_⟩
    · by_cases z : H.l.n = 0
      · have := Road.lookup_map (fun a => (arc a j a, arc a a j)) (partners_sub hb ha)
        simp only [Here.own, named, if_pos z, this, Option.getD_some]
        rw [arc2 _ _ _ (by simpa only [l₂, l₁, I.t', I.party] using ha) u hu, arc2 _ _ _ (by simpa only [l₂, l₁, I.t', I.party] using ha) u hu]
        simp only [l₂, l₁, I.t', I.runs', and_self]
      · simpa only [Here.own, if_neg z] using I.named (by rintro rfl; exact z hn') a ha u hu
    · show t.receives H.l.n H.received (l₂.received x) = _
      rw [Road.handedAt_append, hn', I.received]
      have ho : handOf e j = ({ e.1 with party := j } : Link G).received ⟨(cutCommon e.1 c).cs, psOf e.1 e.2.1 g j⟩ := by
        simp only [handOf, hc]; erw [cut]; rfl
      rw [ho]
      subst hx
      by_cases k0 : t.slots = 0
      · simp only [Task.receives, if_pos k0]
        split_ifs with one
        swap; · rfl
        have all : bares (psOf e.1 e.2.1 g j) = psOf e.1 e.2.1 g j := List.filter_eq_self.2 fun y m => by
          obtain ⟨⟨f, q⟩, a, b⟩ := List.mem_flatMap.1 m
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 b
          have := bf f (List.fst_mem_of_mem_zipIdx a)
          cases f <;> first | rfl | (simp only [Before] at this; omega)
        funext b a
        simp only [Link.received, l₂, l₁, I.party, I.t', A.t, A.last, k0, ne_eq, not_true, if_false, all]
        split_ifs with w
        · rw [w, deal k0 one]; rfl
        · rfl
      · congr 1
        funext b a
        simp only [Link.received, l₂, l₁, I.party, I.t', A.t, k0, ne_eq, not_false_eq_true, if_true, bares]
        congr 1
        generalize psOf e.1 e.2.1 g j = L
        induction L with
        | nil => rfl
        | cons y L ih => obtain ⟨⟨f, i⟩, y⟩ := y; cases f <;> simp [List.filter_cons, List.findSome?_cons, ih]
    · by_cases z : H.l.n = 1
      · simp only [if_pos z, d, ← nu]; rfl
      · have two : 2 ≤ h.length := by simp at two; omega
        have a : sidV X e.1 c = e.1.sid := if_neg (by rw [A.n]; omega)
        have b : (nextV X e.1 c).ditherSalt = e.1.ditherSalt := if_neg (by rw [A.n]; omega)
        simp only [if_neg z, I.dither two, b]; rw [← a]; rfl
end Refine.MoulinMajorityFull.Coordinator.Again
