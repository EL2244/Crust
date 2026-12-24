import Refine.MoulinMajorityFull.Proof.LinkK1RoundBase
import Refine.MoulinMajorityFull.Proof.LinkK1Tail
import Refine.MoulinMajorityFull.Proof.LinkKeysBase
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem pairBytes_keyed (ok : G.Ok) {H : Here G} (ht : H.l.task.Ok) {p q : ℕ} (hp : p < (allParties H.l.task).length)
    (hq : q < (allParties H.l.task).length) (hseat : (allParties H.l.task)[p] = H.l.party) (ctx theirs : Bytes) (dec : Coins) :
    pairBytes H.l.task p q ctx (H.sent (allParties H.l.task)[q]).1 theirs (List.ofFn (H.sent (allParties H.l.task)[q]).2) dec =
      keyedPairAt H ctx (allParties H.l.task)[q] theirs dec := by
  unfold pairBytes keyedPairAt partAt
  rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq]
  simp only [Option.elim, ← hseat, number_lt_iff ok ht hp hq]

omit X in
theorem find_key_nodup {α β : Type} [DecidableEq α] (l : List (α × β)) (hl : (l.map Prod.fst).Nodup) (k : ℕ)
    (hk : k < l.length) : l.find? (fun x => decide (x.1 = l[k].1)) = some l[k] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, k, hk, rfl, fun i hi => ?_⟩
  have hi' : i < l.length := by omega
  have : l[i].1 ≠ l[k].1 := by
    intro e
    have h2 : (l.map Prod.fst)[i]'(by simpa using hi') = (l.map Prod.fst)[k]'(by simpa using hk) := by simpa using e
    have := hl.getElem_inj_iff.1 h2
    omega
  simpa using this

theorem sentAt_capsList (keyOf : Party G → Bytes) (u : MoulinMajority.Stream) (ts : List (Party G)) (hnd : ts.Nodup) (k : ℕ)
    (hk : k < ts.length) :
    sentAt (capsList keyOf u ts) ts[k] = X.K.enc (keyOf ts[k]) (fix 32 (u.read (0 + 32 * k) 32)) := by
  have hfst : (capsList keyOf u ts).map Prod.fst = ts := by
    rw [capsList, List.map_map]; exact map_fst_zipIdx' ts 0
  have hlen : (capsList keyOf u ts).length = ts.length := by simpa using congrArg List.length hfst
  have hk' : k < (capsList keyOf u ts).length := hlen ▸ hk
  have e1 : (capsList keyOf u ts)[k].1 = ts[k] := by
    have := congrArg (·[k]?) hfst
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk, Option.map_some,
      Option.some.injEq] at this
    exact this
  have hnd' : ((capsList keyOf u ts).map Prod.fst).Nodup := by rw [hfst]; exact hnd
  have hf := find_key_nodup (capsList keyOf u ts) hnd' k hk'
  rw [e1] at hf
  unfold sentAt
  rw [hf]
  simp [capsList, List.getElem_zipIdx]

omit X in
theorem cut_flatMap {α : Type} (w : ℕ) (f : α → Bytes) (L : List α) (hw : ∀ a ∈ L, (f a).length = w) (k : ℕ)
    (hk : k < L.length) : cut w k (L.flatMap f) = f L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    have ha := hw a (by simp)
    rcases k with _ | k
    · simp [cut, List.take_append_of_le_length (by omega : w ≤ (f a).length),
        List.take_of_length_le (by omega : (f a).length ≤ w)]
    · rw [List.flatMap_cons, cut, show w * (k + 1) = (f a).length + w * k by rw [ha]; ring, List.drop_append]
      simp only [List.drop_eq_nil_of_le (by omega : (f a).length ≤ (f a).length + w * k), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih (fun b hb => hw b (by simp [hb])) k (by simpa using hk)

omit X in
theorem lookup_nodup {α β : Type} [DecidableEq α] (l : List (α × β)) (hl : (l.map Prod.fst).Nodup) (k : ℕ)
    (hk : k < l.length) : l.lookup l[k].1 = some l[k].2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases k with _ | k
    · simp [List.lookup]
    · have hk' : k < l.length := by simpa using hk
      have hne : l[k].1 ≠ a.1 := fun e => hl.1 (e ▸ List.mem_map_of_mem (List.getElem_mem hk'))
      simp only [List.getElem_cons_succ, List.lookup]
      rw [show (l[k].1 == a.1) = false by simpa using hne]
      exact ih hl.2 k hk'

theorem capsOf_getElem (keyAt : ℕ → Bytes) (u : MoulinMajority.Stream) (made : List ℕ) (kk : ℕ) (hk : kk < made.length) :
    (capsOf keyAt u 0 made)[kk]'(by simpa [capsOf] using hk) =
      X.K.enc (keyAt made[kk]) (fix 32 (u.read (0 + 32 * kk) 32)) := by
  simp [capsOf, List.getElem_zipIdx]

theorem capsOf_length (keyAt : ℕ → Bytes) (u : MoulinMajority.Stream) (made : List ℕ) :
    (capsOf keyAt u 0 made).length = made.length := by simp [capsOf]

theorem k1_keys_blocks (ok : G.Ok) {H : Here G} (ht : H.l.task.Ok) {p : ℕ} (hp : p < (allParties H.l.task).length)
    (hseat : (allParties H.l.task)[p] = H.l.party) (keyOf : Party G → Bytes) (u : MoulinMajority.Stream) (x : Cut G) (got : Bytes)
    (ks : List Coins) (a keysRow : Bytes) (ctx : Bytes) (hctx : keyedCtx H = ctx)
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (hmadeLt : ∀ q ∈ madePlaces H.l.task p, q < (allParties H.l.task).length)
    (hnd : ((madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party).Nodup)
    (hsent : ∀ j, H.sent j =
      sentAt (capsList keyOf u ((madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party)) j)
    (hps1 : x.ps.map (·.1.2) = (madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party)
    (hps2 : x.ps.map (·.2) = ctsOf got (madePlaces H.l.task p).length)
    (hks : ks.length = (madePlaces H.l.task p).length)
    (hblk : ∀ kk (hk : kk < (madePlaces H.l.task p).length), blockAt 64 (madePlaces H.l.task p)[kk] a =
        pairBytes H.l.task p (madePlaces H.l.task p)[kk] ctx
          (cut 1568 kk ((capsOf (fun q => keyOf ((allParties H.l.task).getD q H.l.party)) u 0 (madePlaces H.l.task p)).flatMap (·.1)))
          (cut 1568 kk got)
          (cut 32 kk ((capsOf (fun q => keyOf ((allParties H.l.task).getD q H.l.party)) u 0 (madePlaces H.l.task p)).flatMap
            fun y => List.ofFn y.2))
          (ks.getD kk 0))
    (hrest : ∀ q, q ∉ madePlaces H.l.task p → blockAt 64 q a = blockAt 64 q keysRow)
    (hrow : ∀ q (hq : q < (allParties H.l.task).length), (allParties H.l.task)[q] ≠ H.l.party → H.keys (allParties H.l.task)[q] ≠ [] →
      blockAt 64 q keysRow = H.keys (allParties H.l.task)[q]) :
    ∀ q (hq : q < (allParties H.l.task).length), (allParties H.l.task)[q] ≠ H.l.party →
      keyedKeys H x ks (allParties H.l.task)[q] ≠ [] → blockAt 64 q a = keyedKeys H x ks (allParties H.l.task)[q] := by
  intro q hq hne hnz
  have hpsl : x.ps.length = (madePlaces H.l.task p).length := by simpa using congrArg List.length hps1
  have hZl : (List.zipWith (fun (e : (MoulinMajority.Field G × Party G) × Bytes) k => (e.1.2, keyedPairAt H (keyedCtx H) e.1.2 e.2 k))
      x.ps ks).length = (madePlaces H.l.task p).length := by simp [hpsl, hks]
  have hZf : (List.zipWith (fun (e : (MoulinMajority.Field G × Party G) × Bytes) k => (e.1.2, keyedPairAt H (keyedCtx H) e.1.2 e.2 k))
      x.ps ks).map Prod.fst = (madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party := by
    rw [← hps1]
    apply List.ext_getElem (by simp [hpsl, hks])
    intro i h1 h2
    simp [List.getElem_zipWith]
  by_cases hm : q ∈ madePlaces H.l.task p
  ·
    obtain ⟨kk, hkk, hq'⟩ := List.getElem_of_mem hm
    subst hq'
    have hjk : ((madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party)[kk]'(by simpa using hkk) =
        (allParties H.l.task)[(madePlaces H.l.task p)[kk]] := by
      simp [List.getElem?_eq_getElem hq]
    have hlk : keyedKeys H x ks (allParties H.l.task)[(madePlaces H.l.task p)[kk]] =
        keyedPairAt H ctx (allParties H.l.task)[(madePlaces H.l.task p)[kk]] (cut 1568 kk got) (ks.getD kk 0) := by
      unfold keyedKeys keyedKeysAt
      have hnd' := hZf ▸ hnd
      have e1 := lookup_nodup _ hnd' kk (by rw [hZl]; exact hkk)
      have e2 := congrArg (·[kk]?) hZf
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by rw [hZl]; exact hkk),
        List.getElem?_eq_getElem (by simpa using hkk : kk < ((madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party).length),
        Option.map_some, Option.some.injEq, hjk] at e2
      rw [← e2, e1, Option.getD_some]
      have hkp : kk < x.ps.length := by rw [hpsl]; exact hkk
      have e3 : x.ps[kk].2 = cut 1568 kk got := by
        have := congrArg (·[kk]?) hps2
        simp [ctsOf, hkk, List.getElem?_eq_getElem hkp] at this
        exact this
      have e4 : x.ps[kk].1.2 = (allParties H.l.task)[(madePlaces H.l.task p)[kk]] := by
        have := congrArg (·[kk]?) hps1
        simp [hkk, List.getElem?_eq_getElem hkp, List.getElem?_eq_getElem hq] at this
        exact this
      have e5 : ks.getD kk 0 = ks[kk]'(by rw [hks]; exact hkk) := List.getD_eq_getElem _ _ _
      simp only [List.getElem_zipWith, e3, e4, hctx, e5]
    rw [hlk, hblk kk hkk]
    have hcl : kk < (capsOf (fun q => keyOf ((allParties H.l.task).getD q H.l.party)) u 0 (madePlaces H.l.task p)).length := by
      rw [capsOf_length]; exact hkk
    rw [cut_flatMap 1568 (fun y : Bytes × Coins => y.1) _ (fun y hy => by
          simp only [capsOf, List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; exact henc _ _) kk hcl,
      cut_flatMap 32 (fun y : Bytes × Coins => List.ofFn y.2) _ (fun y _ => by simp) kk hcl, capsOf_getElem _ _ _ kk hkk]
    have hsj : H.sent (allParties H.l.task)[(madePlaces H.l.task p)[kk]] =
        X.K.enc (keyOf ((allParties H.l.task).getD (madePlaces H.l.task p)[kk] H.l.party))
          (fix 32 (u.read (0 + 32 * kk) 32)) := by
      rw [hsent, ← hjk, sentAt_capsList keyOf u _ hnd kk (by simpa using hkk)]
      simp
    rw [← hsj]
    exact pairBytes_keyed ok ht hp hq hseat ctx (cut 1568 kk got) (ks.getD kk 0)
  ·
    have hjn : (allParties H.l.task)[q] ∉ (madePlaces H.l.task p).map fun q => (allParties H.l.task).getD q H.l.party := by
      intro hmem
      obtain ⟨q', hq'm, e⟩ := List.mem_map.1 hmem
      rw [List.getD_eq_getElem _ _ (hmadeLt q' hq'm)] at e
      have := ((allParties_nodup ht).getElem_inj_iff).1 e
      exact hm (this ▸ hq'm)
    have hlk : keyedKeys H x ks (allParties H.l.task)[q] = H.keys (allParties H.l.task)[q] := by
      unfold keyedKeys keyedKeysAt
      rw [← hZf] at hjn
      suffices h : ∀ (l : List (Party G × Bytes)) (a : Party G), a ∉ l.map Prod.fst → l.lookup a = none by
        rw [h _ _ hjn]; rfl
      intro l a ha
      induction l with
      | nil => rfl
      | cons b l ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at ha
        simp only [List.lookup, show (a == b.1) = false by simpa using ha.1]
        exact ih ha.2
    rw [hlk] at hnz ⊢
    rw [hrest q hm, hrow q hq hne hnz]
end Refine.MoulinMajorityFull
