import MoulinCores.Witness.Engine.Beside.Turns
import MoulinCores.Witness.Engine.Beside.Facts

/-! # Joins and passes on one side of a batch -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C C₀ : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {c : p.Crew} {write : ℕ → (F.setting C C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V}
  {hash : (z : (F.setting C C').Hash) → Hash.Ans _ z} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key key' : Key}
  {s : F.Home C₀ C'} {u : (F.setting C C').Real} {k : Program} {n : ℕ} {g rid : F.Dg} {hid : (F.setting C C').Table} {st : (F.setting C C').Store}
  {D D' : Finset p.Party} {pk : Public}
  {E : Ports F C₀ C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call}
  {h : (z : (F.setting C C').Call) → (F.setting C C').Real → PMF (Call.Ans _ z × (F.setting C C').Real)}

variable (c D pk n hid st) in
/-- The state of one side before batch `n`, for its preparers `D`. -/
structure Waiting (s : F.Home C₀ C') (u : (F.setting C C').Real) : Prop where
  keyed : s.desk.book.key = some pk ∧ s.named = default
  sizes : (∃ j ∈ D, j ∈ p.signers c) → s.orders.length = n ∧ s.desk.book.requests.length = n
  counts : ∀ j ∈ D, s.salts j = n ∧ u.count j = n
  idle : ∀ j m, n ≤ m → s.desk.book.status j m = .idle
  calm : Calm s.desk
  known : u.hid = hid ∧ u.known = some (fun _ => blank F C C') ∧ u.store = st
variable (c D' k n g rid) in
/-- What batch `n` changes in the memory of one side, for its signers `D'`. -/
structure Moved (s s' : F.Home C₀ C') : Prop where
  orders : ∀ x ∈ s'.orders, x ∈ s.orders ∨ x.program = k
  book : let r := reqOf F c k ((s.batch g).getD n)
    (D'.Nonempty → s'.desk.book.requests = s.desk.book.requests ++ [r]) ∧ s'.desk.book.tries ≤ s.desk.book.tries + (if k = .attempts then 1 else 0) ∧
    (D'.Nonempty → k = .attempts → (n, 0) ∈ s'.desk.book.rounded) ∧
    ∀ j ∈ D', loc s'.desk.book j = loc (((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j) j
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ (D'.Nonempty → s'.batch = update s.batch rid (some n))

theorem live_congr {w w' : p.Party → F.Index → Vec 6 Fq} {j} (e : w j = w' j) (ν v) :
    (truePlan X c write lead back key k g w).live ν j v = (truePlan X c write lead back key k g w').live ν j v := by
  simp only [Plan.live, Honest.plan, e]

/-- The preparers of one side join. -/
theorem side_starts (ok : p.Ok) (plain : F.tagged = false) (most : 0 < F.most) (y₀ : p.Party → Pair) {salt}
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (w : Waiting c n hid st D pk s u) (sub : D ⊆ F.preparers c)
    (dis : Disjoint D C₀) (new : ∀ o ∈ s.orders, o.program ≠ k) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ D, j ∈ p.signers c → ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (name : hash (.name (.inl (order c k g salt))) = rid) (hE : ∀ j x v u, lawWith h (E.start j x v) u = parties X hash (.start j x v) u)
    (hst : (∀ i, (st (.short ⟨16, by omega⟩) i).isSome) ∧ ∀ j ∈ D, st.at (some j) = (keyStore F C C' key).at (some j))
    {b₁ b₂ d e} (hd : ∀ j ∈ D, b₁ j = n + 1 ∧ b₂ j = n + 1 ∧ d j = some (salt j) ∧ e j = u.store) (t₀ : F.Dg × (p.Party → p.Party → F.Mac)) 
    (w₀ : p.Party → F.Index → Vec 6 Fq) :
    Meet false (lawWith (stepIn N H T E h key') (D.toList.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) =>
      a.elim t fun y => (y.1, update t.2 j y.2)) <$> mail (C := C) (C' := C') (.inr (.start j (.inl (order c k g salt))))) t₀)
      ({ s with salts := b₁ }, { u with count := b₂, salt := d, stood := e })) fun x => ∃ v, (∀ j ∉ D, v j = w₀ j ∧ x.1.2 j = t₀.2 j) ∧
      (∃ d' ru, x.2.2 = { u with count := b₂, salt := d', stood := e, runs := ru } ∧
        ∀ j ∈ D, ru j (n + 1) = .joining ((truePlan X c write lead back key k g v).live salt j ⟨rid, []⟩)) ∧ (D.Nonempty ∨ t₀.1 = rid → x.1.1 = rid) ∧
      (∀ j ∈ D, ∀ i ∈ F.preparers c, i ≠ j → x.1.2 j i = (hid.mix (blank F C C')).join rid j i) ∧
      JoinedIn key' (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b₁ } D.toList x.2.1 v := by
  let tb := hid.mix (blank F C C')
  let I (l : List p.Party) (t : F.Dg × (p.Party → p.Party → F.Mac)) (u' : (F.setting C C').Real) (v : p.Party → F.Index → Vec 6 Fq) : Prop :=
    (∀ j ∉ D, v j = w₀ j ∧ t.2 j = t₀.2 j) ∧ (∃ d' ru, u' = { u with count := b₂, salt := d', stood := e, runs := ru } ∧ (∀ j ∉ l, d' j = d j) ∧
      ∀ j ∈ l, ru j (n + 1) = .joining ((truePlan X c write lead back key k g v).live salt j ⟨rid, []⟩)) ∧ (l ≠ [] ∨ t₀.1 = rid → t.1 = rid) ∧
    ∀ j ∈ l, ∀ i ∈ F.preparers c, i ≠ j → t.2 j i = tb.join rid j i
  refine (startsIn (s := { s with salts := b₁ }) (E := E) (h := h) (g₁ := g) (salt := salt) ok most y₀ w.keyed.1 w.sizes new
    (fun j => w.idle j n le_rfl) room dis free (fun j hj => (hd j hj).1) (fun t j y => (y.1, update t.2 j y.2)) t₀ w₀ I
    ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨d, u.runs, rfl, fun _ _ => rfl, nofun⟩, fun z => z.resolve_left fun y => y rfl, nofun⟩
    fun l j t u' v hj hl ⟨out, ⟨d', ru, hu, hd', hru⟩, _, mc⟩ => ?_).mono fun x _ ⟨v, ⟨out, ⟨d', ru, hu, _, hru⟩, hr, mc⟩, jn⟩ =>
      ⟨v, out, ⟨d', ru, hu, fun j hj => hru j (mem_toList.2 hj)⟩, fun z => hr (z.imp_left fun z => by simpa using z.ne_empty), fun j hj => mc j (mem_toList.2 hj), jn⟩
  subst hu
  have tbl (P) : Real.table { u with count := b₂, salt := d', stood := e, runs := ru } P = tb := by
    simp only [Real.table, w.known.1, w.known.2.1]; rfl
  refine ⟨(rid, fun i => if i ∈ F.preparers c ∧ i ≠ j then tb.join rid j i else 0), fun w' => { u with
    count := b₂, salt := update d' j none, stood := e
    runs := put ru j (n + 1) (.joining ((truePlan X c write lead back key k g (update v j w')).live salt j ⟨rid, []⟩)) }, fun w' => ⟨?_,
      fun i hi => ?_, ⟨_, _, rfl, fun i hi => ?_, fun i hi => ?_⟩, fun _ => rfl, fun i hi i' hv ne => ?_⟩⟩
  · rw [hE]
    have pa : X.profile.parse (.inl (order c k g salt)) = some ⟨(truePlan X c write lead back key k g 0).prog, salt, (truePlan X c write lead back key k g 0).source⟩ :=
      (if_pos most).trans (by rw [lay]; rfl)
    simp only [parties, engine, pa]
    rw [if_pos ⟨sub hj, (hd' j hl).trans (hd j hj).2.2.1, trivial, fun k' l z => by
        rw [(hd j hj).2.2.2, w.known.2.2]
        cases k' with
        | short m => obtain ⟨m, hm⟩ := m; obtain rfl : m = 16 := z.2; exact hst.1 l
        | low | high => exact absurd z.1 (by simp [plain])
        | _ => exact l.elim,
      fun k x a z => (nomatch (reads_none _ _ k x).symm.trans z), fun k x _ z => by erw [reads_none] at z; cases z⟩]
    refine congrArg PMF.pure ?_
    simp only [name, tbl, (hd j hj).2.1, Plan.live, lasting_plan]
    congr 5
    · exact (update_self j w' v).symm
    · funext k x; erw [reads_none]; rfl
    · funext k x; erw [reads_none]; rfl
    · rw [w.known.2.2, hst.2 j hj]
  · have ne : i ≠ j := fun z => hi (z ▸ hj)
    exact ⟨(update_of_ne ne ..).trans (out i hi).1, (update_of_ne ne ..).trans (out i hi).2⟩
  · simp only [List.mem_append, List.mem_singleton, not_or] at hi
    exact (update_of_ne hi.2 ..).trans (hd' i hi.1)
  · by_cases z : i = j
    · subst z; exact Proof.Honest.put_self ..
    · rw [Proof.Honest.put_ne _ z, hru i (by simpa [z] using hi), live_congr (update_of_ne z ..)]
  · by_cases z : i = j
    · subst z; simp [hv, ne]
    · exact (congrFun (update_of_ne z ..) i').trans (mc i (by simpa [z] using hi) i' hv ne)

/-- The signers of one side take their results. -/
theorem side_collects {y₀ : p.Party → Pair} {salt b₁ s₂ v} {u₃ : (F.setting C C').Real} {out : p.Party → (F.setting C₀ C').Result} {a₀ : F.Index} (ha : a₀.val = 0)
    (w : Waiting c n hid st D pk s u) (two : k = .attempts → n = 2) (hD : ∀ j, j ∈ D' ↔ j ∈ D ∧ j ∈ p.signers c) (dg : D'.Nonempty → s.batch rid = none)
    (jn : JoinedIn key' (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b₁ } D.toList s₂ v)
    (hb : ∀ j ∈ D, b₁ j = n + 1 ∧ u₃.count j = n + 1) (kn : u₃.hid = u.hid ∧ u₃.known = u.known ∧ u₃.store = u.store)
    (res : ∀ j ∈ D', lawWith h (E.result j (n + 1)) u₃ = .pure (some (out j), u₃) ∧ (out j).digest = rid) :
    Meet false (lawWith (stepIn N H T E h key') (D'.toList.forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j (n + 1)))) (s₂, u₃))
      fun x => x.2.2 = u₃ ∧ Waiting c (n + 1) hid st D pk x.2.1 u₃ ∧ Moved c k n g rid D' s x.2.1 ∧ ∀ j ∈ D', x.2.1.results j n = some (out j) ∧
        (k = .attempts → x.2.1.noise (n, 0) j = modq (y₀ j).1) := by
  obtain ⟨B, os, ru', no, hs, same, lst, lo, run⟩ := jn
  obtain rfl | ne := D'.eq_empty_or_nonempty
  · have no' : ¬ ∃ j ∈ D, j ∈ p.signers c := fun ⟨j, z⟩ => notMem_empty j ((hD j).2 z)
    rw [if_neg fun ⟨j, a, b⟩ => no' ⟨j, mem_toList.1 a, b⟩] at lst
    have lj (j) : loc B j = loc s.desk.book j := (lo j).trans (if_neg fun z => no' ⟨j, mem_toList.1 z.1, z.2⟩)
    subst hs
    rw [toList_empty]
    exact .ret ⟨rfl, ⟨⟨same.1.trans w.keyed.1, w.keyed.2⟩, fun z => (no' z).elim, hb, fun j m hm => (congrArg (·.status m) (lj j)).trans (w.idle j m (by omega)),
      ⟨same.2.1.trans w.calm.1, same.2.2.1.trans w.calm.2.1, same.2.2.2.trans w.calm.2.2.1, w.calm.2.2.2.1, w.calm.2.2.2.2.1,
        fun j a z => (congrArg (·.phase a) (lj j)).trans (w.calm.2.2.2.2.2 j a z)⟩, kn.1.trans w.known.1, kn.2.1.trans w.known.2.1, kn.2.2.trans w.known.2.2⟩,
      ⟨fun x z => .inl (lst.1 ▸ z), ⟨nofun, lst.2.2.le.trans (Nat.le_add_right ..), nofun, nofun⟩, fun _ _ _ => rfl, nofun⟩, nofun⟩
  obtain ⟨j₀, hj₀⟩ := id ne
  have sz := w.sizes ⟨j₀, (hD j₀).1 hj₀⟩
  have mem (j) (hj : j ∈ D') : j ∈ D.toList ∧ j ∈ p.signers c := ⟨mem_toList.2 ((hD j).1 hj).1, ((hD j).1 hj).2⟩
  rw [if_pos ⟨j₀, mem j₀ hj₀⟩] at lst
  subst hs
  have lo' (j) (hj : j ∈ D') := (lo j).trans (if_pos (mem j hj))
  refine (collectsIn (s := { ({ s with salts := b₁ } : F.Home C₀ C') with
      toFront := { ({ s with salts := b₁ } : F.Home C₀ C').book B with orders := os, runs := ru' }, noise := no }) (n := n)
      (r := reqOf F c k ((s.batch g).getD n)) (g := rid) (out := out) (by simp [Front.book, lst.2.1, ← sz.2]) (dg ne) rfl
    (fun j hj => ⟨(run j (mem j hj).1 (mem j hj).2).1, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]), res j hj⟩) ne).mono
    fun x _ ⟨B', rs, hx, same', ro, lo₂, res⟩ => ?_
  rw [hx]
  have other (j) (hj : j ∉ D') : loc B' j = loc s.desk.book j :=
    ((lo₂ j).trans (if_neg hj)).trans ((lo j).trans (if_neg fun z => hj ((hD j).2 ⟨mem_toList.1 z.1, z.2⟩)))
  have mine (j) (hj : j ∈ D') := ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n _)
  refine ⟨rfl, ⟨⟨same'.1.trans (same.1.trans w.keyed.1), w.keyed.2⟩, fun _ => ⟨by simp [Front.book, lst.1, sz.1], ?_⟩, hb, fun j m hm => ?_,
      ⟨same'.2.1.trans (same.2.1.trans w.calm.1), same'.2.2.1.trans (same.2.2.1.trans w.calm.2.1),
        same'.2.2.2.1.trans (same.2.2.2.trans w.calm.2.2.1), w.calm.2.2.2.1, w.calm.2.2.2.2.1, fun j a ne => ?_⟩,
      kn.1.trans w.known.1, kn.2.1.trans w.known.2.1, kn.2.2.trans w.known.2.2⟩,
    ⟨fun x z => (List.mem_append.1 (lst.1 ▸ z)).imp_right fun y => by rw [List.mem_singleton.1 y]; rfl, ⟨fun _ => same'.2.2.2.2.1.trans lst.2.1,
      (same'.2.2.2.2.2.trans lst.2.2).le, fun _ => ro, mine⟩, fun j m hm => (res j m).trans (if_neg fun z => hm z.2), fun _ => rfl⟩,
    fun j hj => ⟨(res j n).trans (if_pos ⟨hj, rfl⟩), fun hk => ((run j (mem j hj).1 (mem j hj).2).2 hk a₀ ha).2⟩⟩
  · exact (congrArg List.length (same'.2.2.2.2.1.trans lst.2.1)).trans (by simp [sz.2])
  · have ne : m ≠ n := by omega
    have := w.idle j m (by omega)
    by_cases hj : j ∈ D'
    · refine (congrArg (·.status m) (mine j hj)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) (other j hj)).trans this
  · have := w.calm.2.2.2.2.2 j a ne
    by_cases hj : j ∈ D'
    · refine (congrArg (·.phase a) (mine j hj)).trans ?_
      simp only [loc, Book.pass, update_self]
      refine (if_neg fun z => ne (Prod.ext (z.1.trans (two z.2.1)) (Nat.lt_one_iff.1 z.2.2.1))).trans this
    · exact (congrArg (·.phase a) (other j hj)).trans this

end MoulinCores.Run.Mixed
