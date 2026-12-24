import Gyre.Party.Proof.NamingPlan
import Gyre.Party.Proof.NamingDeal
/-! # Naming: the test of the dealings -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem mapM_pairs {α β : Type} (F : α → Option β) : ∀ (l : List α) v, l.mapM F = some v → List.Forall₂ (fun a b => F a = some b) l v
  | [], v, h => by cases h; exact .nil
  | a :: l, v, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, h1, u, h2, rfl⟩ := h
    exact .cons h1 (mapM_pairs F l u h2)
/-- The polynomial of the extracted value number `t`. -/
def tapeOf (D : List ℕ) (f : ℕ) (Q : ℕ → ℕ → Fq[X]) (t : ℕ) : Fq[X] :=
  (D.map fun j : ℕ => C ((j : Fq) ^ (t % (D.length - f))) * Q j (t / (D.length - f))).sum
theorem tapeOf_low {D f n Q} (h : ∀ j ∈ D, ∀ t, (Q j t).natDegree ≤ n) (t : ℕ) : (tapeOf D f Q t).natDegree ≤ n :=
  (natDegree_list_sum_le _).trans (List.max_le_of_forall_le _ _ fun x hx => by
    obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact (natDegree_C_mul_le ..).trans (h j hj _))
theorem tape_tapeOf {D : List ℕ} {v : List (List Fq)} {Q : ℕ → ℕ → Fq[X]} {i : ℕ}
    (h : List.Forall₂ (fun j u => ∀ t, u.getD t 0 = (Q j t).eval (i : Fq)) D v) (f : ℕ) : tape D v f = fun t => (tapeOf D f Q t).eval (i : Fq) := by
  funext t
  rw [tape, tapeOf, eval_listSum, List.map_map]
  generalize D.length - f = m
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih, h, Function.comp, eval_mul, eval_C]
/-- The test as member `i` reads it, in the state `c` that has sent it. -/
structure Reads (w : World) (c : Lead) (i : ℕ) (b : Bytes) : Prop where
  (parties : parties b 0 c.batch.listed = some c.members) (view : w.x.firstView w.O w.E c.batch c.members.length b = c.view)
  (request : ∀ y : Member, y.batch = c.batch → y.me = i → request b (y.parcelAt c.members c.members.length) c.members c.batch.f = some c.request)
  (parts : ∀ y : Member, y.batch = c.batch → y.me = i → ∀ k (hk : k < c.members.length), y.parcel c.members b k = c.brought c.members[k] i ∧
    (y.signedHeader c.members b k).take c.batch.headerLen = c.headers.getD (c.members.idxOf c.members[k]) [])
  (honest : ∀ j ∈ c.members, j ∉ w.C → j ≠ i → c.brought j i = parcelOf w.O (w.cast c.batch) j i)
  (long : ∀ j ∈ c.members, j ≠ i → sealBytes ≤ (c.brought j i).length)
/-- A member begins with the first node, or complains. -/
theorem begin_at (hO : Sound w.O) {i} (nd : c.members.Nodup) (hi : i ∈ c.members) {y : Member} (hy : w.Is c.batch i (bare y)) (hm : c.mode = .running) (hl : c.locked = false) (h0 : c.shown = 0)
    (hM : tagOf M ∈ [0, 2]) (sums : ∀ v k, M = .sum v k → c.sums.length = v.length) (hb : Among c.request.blocks (upTo c.members.length))
    (few : c.members.length ≤ 128) {got : List Bytes} (hg : got.length = c.members.length) (id) {Q : Plan Fq} (hQ : Q = .stop ∨ Q = M.map (pt i)) :
    let r := y.enter w.O w.E w.Ends id c.request ⟨c.members, got, c.view, .stop, false, 0, .none⟩ Q
    w.At c M i (bare r.2) ∧ (y.last = true → w.Good c M i r.1) ∧ r.2.stored = y.stored := by
  intro r
  unfold World.At World.Good
  rw [hm]
  dsimp only
  rcases hQ with rfl | rfl
  · refine ⟨⟨{ hy with }, .inr ⟨_, rfl, rfl, hg, rfl, .inr ⟨rfl, rfl⟩⟩⟩, fun _ => ⟨nofun, ?_⟩, rfl⟩
    cases M <;> simp [tagOf] at hM
    exacts [.inr (.inl rfl), .inr (.inl ⟨hl, rfl⟩)]
  cases M <;> simp [tagOf] at hM
  · rename_i v k
    refine ⟨⟨{ hy with }, .inr ⟨_, rfl, rfl, hg, rfl, .inl ⟨rfl, hl.symm, h0.symm⟩⟩⟩, fun e => ?_, rfl⟩
    rw [show r.1 = _ from if_pos e]
    refine ⟨nofun, .inl ⟨_, rfl, ?_⟩⟩
    have e1 : y.batch = c.batch := hy.batch
    have e2 : y.me = i := hy.me
    rw [World.owes, sums v k rfl, e1, e2, List.length_map]
    exact length_pieces (fun b => i ∈ c.request.group c.batch.f b) _ _ fun a ha => by have := (mem_upTo.1 (hb.2 a ha)).2; omega
  · exact ⟨⟨{ hy with }, .inr ⟨_, rfl, rfl, hg, rfl, .inl ⟨rfl, hl.symm, h0.symm⟩⟩⟩, fun _ => ⟨nofun,
      .inl (echo_tags hO nd (by rw [show y.me = i from hy.me]; exact hi) rfl hg _)⟩, rfl⟩
theorem unseal_short {O : Oracles} (hO : Sound O) {B : Batch} {sp j i} {s x n k : Bytes} (hx : sealBytes ≤ x.length)
    (h : B.unseal O sp j i s (x.take sealBytes) n = some k) : k.length = 32 := by
  simp only [Batch.unseal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  swap; · cases h
  rw [← Option.some.inj h, xor, List.length_zipWith, hO.short.2.2.2.2.2.2.1, cut, List.length_take, List.length_drop, List.length_take]
  simp only [sealBytes, kemBytes] at *
  omega
/-- The objections of `i` against a rising list parse. -/
theorem objections_parse {O : Oracles} {who : Committee} {D l : List ℕ} {i : ℕ} (σ : ℕ → Bytes) (hi : i ∈ D) (small : ∀ j ∈ D, j < 256)
    (rise : l.Pairwise (· < ·)) (h : ∀ j ∈ l, j ∈ D ∧ j ≠ i ∧ (σ j).length = sigBytes ∧
      who.signed O i "gyre/objection" (objectionText O who i j) (σ j)) :
    objections O who D (11 :: l.flatMap fun j => byte i :: byte j :: σ j) 1 = some (l.map (i, ·)) := by
  have len (j) (hj : j ∈ l) : (byte i :: byte j :: σ j).length = 2 + sigBytes := by simp [(h j hj).2.2.1]; omega
  have e : (List.range (((11 :: l.flatMap fun j => byte i :: byte j :: σ j).length - 1) / (2 + sigBytes))).map
      (fun k => cut (11 :: l.flatMap fun j => byte i :: byte j :: σ j) (1 + k * (2 + sigBytes)) (2 + sigBytes)) =
      l.map fun j => byte i :: byte j :: σ j := by
    rw [List.length_cons, Nat.add_sub_cancel, length_flat len, Nat.mul_div_cancel _ (by decide)]
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have := cut_block _ [11] [] l len (k := k) (by simpa using h2) rfl
    simpa using this
  have pi := val_byte (small i hi)
  have pj (j) (hj : j ∈ l) := val_byte (small j (h j hj).1)
  unfold objections
  dsimp only
  rw [e, if_pos, List.map_map]
  · exact congrArg some (List.map_congr_left fun j hj => by simp [pi, pj j hj])
  refine ⟨by simp, by rw [List.length_cons, Nat.add_sub_cancel, length_flat len, Nat.mul_mod_left], ?_, fun r hr => ?_⟩
  · rw [List.map_map, List.pairwise_map]
    exact rise.imp_of_mem fun ha hb lt => by simp [pj _ ha, pj _ hb, lt]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    simpa [pi, pj j hj, hi] using ⟨(h j hj).2.1.symm, (h j hj).1, (h j hj).2.2.2⟩
theorem test_step (hw : w.Fine) (F : Fit w.O (w.cast c.batch)) (f : Firm w.O c) (hc : c.task = w.x) (hd : d.mode = .dealing) (hB : d.batch = c.batch)
    (hm : c.mode = .running) (h2 : c.log.length = 2) (hl : c.locked = false) (h0 : c.shown = 0) {N : Plan Two} (hM : tagOf N ∈ [0, 2])
    (sums : ∀ v k, N = .sum v k → c.sums.length = v.length) {i b} (hi : i ∈ c.members) (hC : i ∉ w.C) (R : Reads w c i b) {Q : ℕ → ℕ → Fq[X]}
    (q1 : ∀ j ∈ c.members, j ∉ w.C → ∀ t, ((w.cast c.batch).point w.O j i).getD t 0 = (Q j t).eval (i : Fq))
    (q2 : ∀ j ∈ c.members, j ∈ w.C → ∀ k, k.length = 32 ∧ w.O.keyName k c.batch.sid j i = cut (c.brought j i) sealBytes 64 →
      ∀ u ∈ c.batch.receive w.O j i (c.headers.getD (c.members.idxOf j) []) (c.brought j i) k, ∀ t, u.getD t 0 = (Q j t).eval (i : Fq))
    (hN : ∀ s1, (w.x.sharing.isSome → ∀ t, s1 t = (w.P t).eval (i : Fq)) → N.map (pt i) = w.x.program w.H w.E
      ((c.batch.len - 16) * (c.members.length - c.batch.f)) s1 fun t => (tapeOf c.members c.batch.f Q t).eval (i : Fq)) :
    w.Step i (w.At d M i) (2 :: b) (w.At c N i) (w.Good c N i) (w.Certifies c N i) := by
  intro y coins rep z hy ht
  unfold World.At at hy
  rw [hd, hB] at hy
  obtain ⟨hy, e3, ho⟩ := hy
  have e0 : y.task = w.x := hy.task
  have e1 : y.batch = c.batch := hy.batch
  have e2 : y.me = i := hy.me
  have e4 : y.link = w.link i := hy.link
  replace e3 : y.phase = .dealt _ _ [] := e3
  have mem (k) (hk : k < c.members.length) : c.members.getD k 0 = c.members[k] := List.getD_eq_getElem _ _ hk
  have all (j) (hj : j ∈ c.members) : j ∈ w.x.who.all := hc ▸ f.within j (f.members.2 j hj)
  have pts (got : List Bytes) (g1 : ∀ k (hk : k < c.members.length), c.members[k] ∉ w.C → c.members[k] ≠ i →
      got.getD k [] = (w.cast c.batch).key w.O c.members[k] i) (g2 : got.length = c.members.length) (g3 : ∀ k ∈ got, k.length = 32)
      (g4 : ∀ k (hk : k < c.members.length), c.members[k] ≠ i →
        w.O.keyName (got.getD k []) c.batch.sid c.members[k] i = cut (c.brought c.members[k] i) sealBytes 64) (v)
      (hv : v ∈ w.points y ((w.cast c.batch).deal w.O i).own got c.members b) : w.x.program w.H w.E
        ((c.batch.len - 16) * (c.members.length - c.batch.f)) y.s1 (tape c.members v c.batch.f) = N.map (pt i) := by
    have p := mapM_pairs _ _ _ hv
    have lv : v.length = c.members.length := by simpa using p.length_eq.symm
    rw [hN y.s1 hy.share, tape_tapeOf (Q := Q) (i := i) (List.forall₂_of_length_eq_of_get lv.symm fun k hk hk' => ?_)]
    have := List.Forall₂.get p (by simpa using hk) hk'
    simp only [List.get_eq_getElem, List.getElem_range, mem k hk, e1, e2, R.parts y e1 e2 k hk] at this ⊢
    have mk := List.getElem_mem hk
    split at this <;> rename_i e
    · rw [← Option.some.inj this, e]; exact q1 i hi hC
    by_cases k1 : c.members[k] ∈ w.C
    · exact q2 _ mk k1 _ ⟨g3 _ (by rw [List.getD_eq_getElem _ _ (g2 ▸ hk)]; exact List.getElem_mem _), g4 k hk e⟩ _ this
    · rw [R.honest _ mk k1 e, g1 k hk k1 e] at this
      rw [F.receive (f.members.2 i hi) (Ne.symm e) _ _ this]
      exact q1 _ mk k1
  simp only [World.take, List.headD_cons, List.tail_cons, Member.handle, e3, Member.test] at ht
  change (match y.wellFormed w.O _ b with | some (D, req) => _ | _ => _) = _ at ht
  split at ht
  swap; · cases ht
  rename_i D req wf
  obtain ⟨rfl, rfl⟩ : D = c.members ∧ req = c.request := by
    simp only [Member.wellFormed, e1, R.parties, R.request y e1 e2, Option.bind_eq_bind, Option.bind_some] at wf
    split at wf
    · cases wf; exact ⟨rfl, rfl⟩
    · cases wf
  rw [if_neg (by have := List.length_pos_of_mem hi; simp; omega)] at ht
  simp only [e1, e2, e4] at ht
  generalize hk : List.mapIdx _ c.members = keys at ht
  have lk : keys.length = c.members.length := by rw [← hk, List.length_mapIdx]
  have key (k) (h : k < c.members.length) : keys[k] = if c.members[k] = i then some (zeros 32) else c.batch.unseal w.O
      (decide ((i, c.members[k]) ∈ c.batch.objections)) c.members[k] i (if (i, c.members[k]) ∈ c.batch.objections then y.spareSeed else
        w.O.linkKemSeed (w.link i)) ((c.brought c.members[k] i).take sealBytes) (cut (c.brought c.members[k] i) sealBytes 64) := by
    simp only [← hk, List.getElem_mapIdx, (R.parts y e1 e2 k h).1]
  have good (k) (h : k < c.members.length) (k1 : c.members[k] ∉ w.C) (e : c.members[k] ≠ i) :
      keys[k] = some ((w.cast c.batch).key w.O c.members[k] i) := by
    have mk := List.getElem_mem h
    have no : (i, c.members[k]) ∉ c.batch.objections := fun m => k1 (ho _ m)
    rw [key k h, if_neg e, if_neg no, decide_eq_false no, R.honest _ mk k1 e]
    exact F.opens (f.members.2 i hi) (Ne.symm e) no (hw.links _ (all _ mk) i (all i hi) k1 hC e)
  have g1 (k) (h : k < c.members.length) (k1 : c.members[k] ∉ w.C) (e : c.members[k] ≠ i) :
      (keys.map (·.getD (zeros 32))).getD k [] = (w.cast c.batch).key w.O c.members[k] i := by
    rw [List.getD_eq_getElem _ _ (by simpa [lk] using h), List.getElem_map, good k h k1 e]; rfl
  have g2 : (keys.map (·.getD (zeros 32))).length = c.members.length := by rw [List.length_map, lk]
  have g3 (u : Bytes) (hu : u ∈ keys.map (·.getD (zeros 32))) : u.length = 32 := by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hu
    obtain ⟨k, h, rfl⟩ := List.mem_iff_getElem.1 ho
    cases e : keys[k] with
    | none => exact List.length_replicate
    | some u =>
      rw [key k (lk ▸ h)] at e
      split at e
      · rw [← Option.some.inj e]; exact List.length_replicate
      · exact unseal_short hw.whole.toSound (R.long _ (List.getElem_mem _) ‹_›) e
  generalize hmiss : List.map Prod.fst (List.filter _ (c.members.zip keys)) = missing at ht
  have miss (j) (hj : j ∈ missing) : j ∈ c.members ∧ j ≠ i ∧ j ∈ w.C ∧ (i, j) ∉ c.batch.objections := by
    obtain ⟨⟨_, o⟩, m, rfl⟩ := List.mem_map.1 (hmiss ▸ hj)
    obtain ⟨m1, m2⟩ := List.mem_filter.1 m
    obtain ⟨k, h, e⟩ := List.mem_iff_getElem.1 m1
    have h' : k < c.members.length := by simp at h; omega
    rw [List.getElem_zip] at e
    cases e
    obtain ⟨n1, n2⟩ := of_decide_eq_true m2
    have ne : c.members[k] ≠ i := fun e => by rw [key k h', if_pos e] at n1; cases n1
    exact ⟨List.getElem_mem _, ne, by_contra fun k1 => by (rw [good k h' k1 ne] at n1; cases n1), n2⟩
  have rise : missing.Pairwise (· < ·) := by
    rw [← hmiss]
    refine f.members.1.sublist ((List.filter_sublist.map _).trans ?_)
    rw [List.map_fst_zip lk.ge]
  have g4 (nf : ¬ ∃ a ∈ c.members.zip keys, a.2 = none ∧ (i, a.1) ∈ c.batch.objections) (k) (h : k < c.members.length) (e : c.members[k] ≠ i)
      (nm : c.members[k] ∉ missing) : w.O.keyName ((keys.map (·.getD (zeros 32))).getD k []) c.batch.sid c.members[k] i =
        cut (c.brought c.members[k] i) sealBytes 64 := by
    have mz : (c.members[k], keys[k]) ∈ c.members.zip keys := List.mem_iff_getElem.2 ⟨k, by simp; omega, List.getElem_zip⟩
    rw [List.getD_eq_getElem _ _ (by simpa [lk] using h), List.getElem_map]
    cases q : keys[k] with
    | none => exact absurd (hmiss ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨mz, decide_eq_true ⟨q, fun m => nf ⟨_, mz, q, m⟩⟩⟩)) nm
    | some u => rw [key k h, if_neg e] at q; exact World.unseal_named q
  split at ht
  · rename_i em
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show _ = (rep, z) from Except.ok.inj ht)
    rw [e0, e1, R.view]
    have := fun Q hQ => begin_at (c := c) (M := N) hw.whole.toSound f.members.nodup hi hy hm hl h0 hM sums f.blocks f.small g2 (some { w.me i with fresh := coins }) (Q := Q) hQ
    suffices q : _ from ⟨(this _ q).1, fun e _ => (this _ q).2.1 e, fun s hs => .inl ((this _ q).2.2 ▸ hs)⟩
    have := fun nf => pts _ g1 g2 g3 fun k h e => g4 nf k h e (by rw [em]; nofun)
    unfold World.points at this
    rw [e1] at this
    generalize List.mapM (m := Option) _ (List.range _) = o at this ⊢
    cases o with
    | none => exact .inl rfl
    | some v => dsimp only [Option.elim]; split_ifs with nf; exacts [.inl rfl, .inr (this (fun q => nf (decide_eq_true q)) v rfl)]
  rename_i ne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht)
  refine ⟨?_, fun _ v => ?_, fun s => .inl⟩
  · unfold World.At
    rw [hm]
    refine ⟨{ hy with me := rfl, link := rfl, batch := rfl }, .inl ⟨.inl h2, h0, _, _, _, _, _, rfl, R.parties, g2, g3, R.view, fun got l1 l2 l3 nf l4 v hv => ?_⟩⟩
    refine pts got (fun k h k1 e => ?_) l1 l3 (fun k h e => ?_) v (by
      simp only [World.points, Member.signedHeader, Member.parcel, Member.parcelAt, bare, e1, e2] at hv ⊢; exact hv)
    · rw [l2 k h (by rw [mem k h]; exact fun m => k1 (miss _ m).2.2.1), g1 k h k1 e]
    by_cases m : c.members[k] ∈ missing
    · have := l4 k h (mem k h ▸ m)
      rw [mem k h] at this
      exact this.trans (congrArg (cut · sealBytes 64) (R.parts _ rfl rfl k h).1)
    · rw [l2 k h (mem k h ▸ m)]; exact g4 (of_decide_eq_false nf) k h e m
  have ob : w.Objects c i (11 :: missing.flatMap fun j => byte i :: byte j ::
      ({ w.me i with fresh := coins } : Identity).sign w.O "gyre/objection" (objectionText w.O y.task.who i j)) := by
    rw [e0] at v ⊢
    refine ⟨h2, rfl, missing.map (i, ·), ?_, by simpa using ne, fun u hu => ?_⟩
    · rw [hc]
      refine objections_parse _ hi (fun j hj => by have := (f.entry (f.members.2 j hj)).2.2; omega) rise fun j hj =>
        ⟨(miss j hj).1, (miss j hj).2.1, hw.whole.signature .., ?_⟩
      obtain ⟨l1, l2, e⟩ := List.append_of_mem hj
      rw [e, List.flatMap_append, List.flatMap_cons] at v
      refine v coins _ _ (11 :: l1.flatMap _ ++ [byte i, byte j]) (hw.whole.long.1 ..) (by decide) (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩))))
        ⟨l2.flatMap _, by simp; rfl⟩
      rw [List.length_append, List.length_cons, length_flatMap_const _ (2 + sigBytes) _ fun _ _ => by
        simp only [List.length_cons, Identity.sign, hw.whole.signature]; omega]
      show ((2 + sigBytes) * l1.length + 3) % (2 + sigBytes) = 3
      rw [Nat.mul_add_mod]; decide
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
      exact ⟨rfl, (miss j hj).2.2.2, (miss j hj).2.2.1⟩
  unfold World.Good
  rw [hm]
  refine ⟨nofun, ?_⟩
  cases N <;> simp [tagOf] at hM
  exacts [.inr (.inr ob), .inr (.inr ob)]
end Gyre.Party.Naming
