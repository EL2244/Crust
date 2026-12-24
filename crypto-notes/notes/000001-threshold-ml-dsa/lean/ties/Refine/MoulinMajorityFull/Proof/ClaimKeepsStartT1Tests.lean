import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1
import Refine.MoulinMajorityFull.Proof.OrderNo
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Finset
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem ofNat256_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : (Fin.ofNat 256 a : Fin 256) = Fin.ofNat 256 b) : a = b := by
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

theorem le1_t1b (a : ℕ) : le 1 a = [(Fin.ofNat 256 a : Fin 256)] := by simp [le]
theorem le2_t1b (a : ℕ) : le 2 a = [(Fin.ofNat 256 a : Fin 256), Fin.ofNat 256 (a / 256)] := by
  simp [le, List.range_succ]

theorem counted_contains {l : List ℕ} (hl : ∀ x ∈ l, x < 256) {v : ℕ} (hv : v < 256) :
    (MoulinMajority.counted l).tail.contains (Fin.ofNat 256 v) = decide (v ∈ l) := by
  have e1 : (MoulinMajority.counted l).tail = l.map fun x => (Fin.ofNat 256 x : Fin 256) := by
    have e0 : (MoulinMajority.counted l).tail = l.flatMap (le 1) := by simp [MoulinMajority.counted, le1_t1b]
    rw [e0]
    have : (le 1 : ℕ → Bytes) = fun x => [(Fin.ofNat 256 x : Fin 256)] := funext le1_t1b
    rw [this]
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append]; rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by simp [MoulinMajority.counted, le1_t1b])]
  rw [e1]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, ex⟩; rw [← ofNat256_inj (hl x hx) hv ex]; exact hx
  · intro h; exact ⟨v, h, rfl⟩

theorem widened_contains {l : List ℕ} (hl : ∀ x ∈ l, x < 256) {v : ℕ} (hv : v < 256) (hv1 : 1 ≤ v) :
    (widened l).tail.contains (Fin.ofNat 256 v) = decide (v ∈ l) := by
  have e1 : (widened l).tail = l.flatMap fun x => [(Fin.ofNat 256 x : Fin 256), Fin.ofNat 256 (x / 256)] := by
    have e0 : (widened l).tail = l.flatMap (le 2) := by simp [widened, le1_t1b]
    rw [e0]
    have : (le 2 : ℕ → Bytes) = fun x => [(Fin.ofNat 256 x : Fin 256), Fin.ofNat 256 (x / 256)] := funext le2_t1b
    rw [this]
  rw [e1]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, ex | ex⟩
    · rw [← ofNat256_inj (hl x hx) hv ex.symm]; exact hx
    · have : x / 256 = 0 := Nat.div_eq_of_lt (hl x hx)
      rw [this] at ex
      have := ofNat256_inj hv (by norm_num) ex
      omega
  · intro h; exact ⟨v, h, Or.inl rfl⟩

theorem parties_S (hG : G.Ok) {ρ : ℕ} {rb : Bytes} (hL : Laid G ρ rb)
    (hlaid : ∀ m, 1 ≤ m → m ≤ committeeSize rb → ∃ j, partyAt (G := G) ρ m = some j) {seats : List ℕ} (hr : Rising seats)
    (hhold : committeeHolds rb seats = true) :
    ((((G.members ρ).filter fun i => G.point i ∈ seats).sort (· ≤ ·)).map G.point) = seats := by
  set S := (G.members ρ).filter fun i => G.point i ∈ seats with hS
  have hSsub : S ⊆ G.members ρ := Finset.filter_subset _ _
  have hsorted : ((S.sort (· ≤ ·)).map G.point).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (Finset.sortedLT_sort S).pairwise.imp_of_mem fun {a b} ha hb hab => ?_
    exact (hG.2 ρ).1 (hSsub ((Finset.mem_sort _).1 ha)) (hSsub ((Finset.mem_sort _).1 hb)) hab
  have hmem : ∀ v, v ∈ (S.sort (· ≤ ·)).map G.point ↔ v ∈ seats := by
    intro v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      exact (Finset.mem_filter.1 ((Finset.mem_sort _).1 hi)).2
    · intro hv
      have hb : 1 ≤ v ∧ v ≤ committeeSize rb := by
        simp only [committeeHolds, List.all_eq_true, decide_eq_true_eq] at hhold
        exact hhold v hv
      obtain ⟨j, hj⟩ := hlaid v hb.1 hb.2
      obtain ⟨e1, e2⟩ := partyAt_point hj
      refine List.mem_map.2 ⟨j, (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨?_, by rw [e2]; exact hv⟩), e2⟩
      simp [Setup.members, e1]
  exact ((List.perm_ext_iff_of_nodup hsorted.nodup hr.2.1.nodup).2 hmem).eq_of_sortedLE
    (hsorted.imp le_of_lt).sortedLE (hr.2.1.imp le_of_lt).sortedLE

theorem point_byte (hG : G.Ok) (i : Party G) : 1 ≤ G.point i ∧ G.point i < 256 := ⟨(hG.1 i).1, by have := (hG.1 i).2; omega⟩

theorem stored_key_same {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (hkh : ∀ i, k.host (k.host i) = k.host i)
    {e e' : KeptShare G} (he : e ∈ t.st.stored) (he' : e' ∈ t.st.stored) (hc : e.called = e'.called) :
    e.rho = e'.rho ∧ e.t = e'.t := by
  have grab : ∀ f ∈ t.st.stored, ∃ a r, w.HoldsShare k f.host a r ∧ r.called = f.called ∧ r.rho = f.rho ∧ r.t = f.t := by
    intro f hf
    obtain ⟨a, b, ea, hb⟩ := (ht.disks f.host).ofStored f hf rfl
    obtain ⟨f', hf', e1, e2, e3, r', hr', hh', hrho, hT, -⟩ := (ht.disks f.host).toStored a b hb
    have ff : f' = f := ht.stored.once f' hf' f hf e1 (e3.trans ea)
    subst ff
    have hsv := savedIn_eq_some.1 hr'
    refine ⟨a, r', ⟨?_, by rw [hh', e3], b, hb, by rw [hsv.2.2.1]; exact hr'⟩, hsv.2.2.1, hrho, hT⟩
    rw [← e2]; exact hkh f'.party
  obtain ⟨a, r1, hr1, c1, p1, q1⟩ := grab e he
  obtain ⟨a', r2, hr2, c2, p2, q2⟩ := grab e' he'
  have hrep := ht.ledger.oneReport _ a r1 _ a' r2 hr1 hr2 (by rw [c1, c2, hc])
  simp only [Saved.report, Report.mk.injEq] at hrep
  exact ⟨by rw [← p1, ← p2, hrep.2.2.1], by rw [← q1, ← q2, hrep.2.2.2.1]⟩

theorem held_of_stored {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (hkh : ∀ i, k.host (k.host i) = k.host i)
    {e : ℕ × Bytes × Bytes} (hem : e ∈ t.st.committees) {e1 : KeptShare G} (he1 : e1 ∈ t.st.stored) (hh1 : e1.committee = e.2.2)
    {nm : Bytes} (hnm : e1.called = nm) (P : Party G → Prop) (hP : P e1.party) :
    ∃ xr, t.wires.stored.find? (fun y => decide (y.2.1 = nm ∧ y.2.2.1.committee = e.1 ∧ P y.1)) = some xr ∧
      startKeyHash X xr.2.2.1 = X.keyHash e1.rho e1.t ∧ P xr.1 := by
  obtain ⟨y, hym, hy1, hy2, hy3, hy4, xy, hxym, hxy1, hxy2⟩ := ht.wire.recs e1 he1
  have hxye : xy = e := ht.committees.inj xy hxym e hem (by rw [hxy1, hh1])
  rw [hxye] at hxy2
  have hyp : decide (y.2.1 = nm ∧ y.2.2.1.committee = e.1 ∧ P y.1) = true := by
    simp only [decide_eq_true_eq]; exact ⟨hy2.trans hnm, hxy2, by rw [hy1]; exact hP⟩
  have hsome : (t.wires.stored.find? fun y => decide (y.2.1 = nm ∧ y.2.2.1.committee = e.1 ∧ P y.1)).isSome :=
    List.find?_isSome.2 ⟨y, hym, hyp⟩
  obtain ⟨xr, hfxr⟩ := Option.isSome_iff_exists.1 hsome
  have hxrp := List.find?_some hfxr
  simp only [decide_eq_true_eq] at hxrp
  obtain ⟨e'', he'', -, h2, h3, h4, -⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hfxr)
  obtain ⟨kr, kT⟩ := stored_key_same k N fin out last pq ht hkh he'' he1 (by rw [← h2, hxrp.1, hnm])
  refine ⟨xr, hfxr, ?_, hxrp.2.2⟩
  show X.keyHash xr.2.2.1.rho xr.2.2.1.t = _
  rw [h3, h4, kr, kT]

theorem admit_tests' (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (hh : k.host h = h) (p : Proc G) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes) {x : TaskOf} {j : Party G}
    (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hrest : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j)
    (hkh : ∀ i, k.host (k.host i) = k.host i)
    (hnewN : x.kind = 3 → ∀ ρ' d', (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.new = some (ρ', d') → 1 ≤ committeeSize d')
    (hjoinS : x.kind = 3 → new = true → ∃ e ∈ t.st.stored, e.called = x.keyShare ∧ e.committee = x.committee ∧
      some e.key = ((decodeParts dd).bind fun q => q[7]?)) :
    ∃ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) ∧ task.Ok ∧
      j ∈ (task.parties ∪ task.receivers) \ G.corrupt := by
  have hstC : ∀ e ∈ t.st.stored, e.party ∉ G.corrupt := ht.stored.honest
  obtain ⟨tk, x', ρ, rb, htk, hx', hrb, hhold, hf2, htl, hros, hjs, hk1, hk2, hk3o, hk3n, hk4⟩ := hrest
  have hxx : x' = x := Option.some.inj (hx'.symm.trans hx)
  subst hxx
  have hfits := (taskIn_eq_some.1 htk).1
  have hdec := taskIn_decode htk
  have hxr : x' = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ :=
    Option.some.inj (hx.symm.trans (readTask_of_taskIn htk))
  simp only [St.committeeBy, St.put, Option.map_eq_some_iff] at hrb
  obtain ⟨e, hfe, he⟩ := hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hem : e ∈ t.st.committees := List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = x'.committee := by simpa using List.find?_some hfe
  have hhome : (t.wires.committees.find? (·.2.2 = x'.committee)).map (·.1) = some e.1 := by rw [ht.wire.committees, hfe]; rfl
  have hL : Laid G e.1 e.2.1 := ht.committees.bytes e hem
  have hlaid := ht.committees.laid e hem
  have hseats : ((((G.members e.1).filter fun i => G.point i ∈ tk.parties).sort (· ≤ ·)).map G.point) = tk.parties :=
    parties_S hG hL hlaid hfits.parties hhold
  have hsl : ∀ v ∈ tk.parties, v < 256 := hfits.parties.2.2
  rcases hfits.kind with ⟨hk, hrec, hnew, hkey⟩ | ⟨hk, hrec, hnew, hkey⟩ | ⟨hk, hrec, hnew, hkey⟩ | ⟨hk, hrec, hnew, hkey⟩
  ·
    have hk1' := hk1 hk
    cases new
    swap
    · simp [hx, St.partyFor, hxr, hk] at hj
    rw [hx, Option.bind_some] at hj
    simp only [St.partyFor, hxr, hk, St.put, Fin.val_one, true_and, Bool.false_eq_true, not_false_eq_true, if_true,
      St.committeeBy, hfe, Option.map_some, Option.bind_some] at hj
    have hfe' : List.find? (fun x => decide (x.2.2 = tk.committee)) t.st.committees = some e := by rw [hxr] at hfe; exact hfe
    rw [hfe'] at hj
    simp only [Option.map_some, Option.bind_some] at hj
    split_ifs at hj with hpr
    obtain ⟨sp, hsp, hsj⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨hjhome, hjpt⟩ := partyAt_point hsj
    have hjon : j ∈ G.members e.1 := by simp [Setup.members, hjhome]
    set S := (G.members e.1).filter fun i => G.point i ∈ tk.parties with hSdef
    have hcard := card_on_le hG e.1
    have hN : committeeSize e.2.1 = #(G.members e.1) := laid_n hL (by omega)
    have hSall : S = G.members e.1 := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      have : (S.sort (· ≤ ·)).length = #S := Finset.length_sort _
      rw [← this, ← List.length_map (f := G.point), hseats, hk1'.1, hN]
    simp only [partyOf, Option.map_eq_some_iff] at hsp
    obtain ⟨pp, hpp, hpp1⟩ := hsp
    have hkeyj : hostAt e.2.1 pp = t.st.pk h := by simpa using List.find?_some hpp
    have hpt : G.point j - 1 = pp := by omega
    have hjC : j ∉ G.corrupt := by
      intro hjC
      obtain ⟨hc1, -⟩ := ht.committeeKeys e hem j hjon
      rw [hpt] at hc1
      exact hc1 hjC h (hkeyj.trans (by rw [hh]))
    have hS' : ((G.members e.1).filter fun i => (MoulinMajority.counted tk.parties).tail.contains (Fin.ofNat 256 (G.point i))) = S := by
      refine Finset.filter_congr fun i _ => ?_
      rw [counted_contains hsl (point_byte hG i).2]; simp
    have hhome' : (t.wires.committees.find? (·.2.2 = tk.committee)).map (·.1) = some e.1 := by rw [hxr] at hhome; exact hhome
    have hkb : tk.attempts = 0 := hk1'.2
    have hT : testsOf (Tables.of k r d) t.wires j dd = some (tk.parts, .keygen e.1, 0) := by
      unfold testsOf
      rw [hdec]
      have hp : tk.parts = [version, [tk.kind], [tk.attempts], tk.committee, MoulinMajority.counted tk.parties, []] := by
        simp [Asked.parts, hk, hrec, hnew, hkey, hfits.pack_none (by rw [hk]; decide)]
      rw [hp]
      have hs2 : (List.map G.point ((G.members e.1).sort (· ≤ ·))) = tk.parties := by rw [← hSall]; exact hseats
      simp only [hhome', hS', hk, hkb, Fin.val_one, hSall, hs2, and_self, if_true, true_and]
      rfl
    refine ⟨tk.parts, .keygen e.1, 0, hT, ⟨?_, ⟨j, hjon⟩, ?_, trivial⟩, ?_⟩
    · simp [Task.parties, Task.committee]
    · have hne : (G.members e.1).Nonempty := ⟨j, hjon⟩
      have htle : G.threshold e.1 ≤ #(G.members e.1) := by
        rcases (hG.2 e.1).2.2 with h0 | ⟨-, h1, -⟩
        · exact absurd h0 hne.ne_empty
        · exact h1
      simp only [Task.parties, Task.committee]; exact htle
    · simp only [Task.parties, Task.receivers, Finset.union_empty, Finset.mem_sdiff]; exact ⟨hjon, hjC⟩
  ·
    obtain ⟨hbt, -, e0, hfe0, hky⟩ := hk2 hk
    obtain ⟨rn, hrn⟩ := Option.isSome_iff_exists.1 hrec
    obtain ⟨ky, hky'⟩ := Option.isSome_iff_exists.1 hkey
    cases new
    swap
    · simp [hx, St.partyFor, hxr, hk] at hj
    rw [hx, Option.bind_some] at hj
    simp only [St.partyFor, St.put, hxr, hk] at hj hfe0
    simp only [show ((2 : Fin 256) : ℕ) = 2 from rfl, OfNat.ofNat_ne_one, false_and, if_false, true_or, Bool.false_eq_true,
      not_false_eq_true, and_true, if_true] at hj
    obtain ⟨e1, hfe1, hseat⟩ := Option.map_eq_some_iff.1 hj
    rw [hfe1] at hfe0
    obtain rfl := Option.some.inj hfe0
    subst hseat
    have he0 : e1 ∈ t.st.stored := List.mem_of_find?_eq_some hfe1
    have hp0 : e1.committee = tk.committee ∧ e1.called = rn ∧ e1.host = h := by
      have := List.find?_some hfe1; simp only [hrn, Option.getD_some, decide_eq_true_eq] at this; exact this
    have hjC : e1.party ∉ G.corrupt := hstC e1 he0
    have hxr2 : x'.committee = tk.committee := by rw [hxr]
    have hek : e.2.2 = tk.committee := he2.trans hxr2
    obtain ⟨xh, hxhm, hxh1, hxh2⟩ := stored_home ht he0
    have hxe : xh = e := ht.committees.inj xh hxhm e hem (by rw [hxh2, hp0.1, hek])
    rw [hxe] at hxh1 hxh2
    have hjon : e1.party ∈ G.members e.1 := by simp [Setup.members, hxh1]
    set S := (G.members e.1).filter fun i => G.point i ∈ tk.parties with hSdef
    have hjS : e1.party ∈ S := Finset.mem_filter.2 ⟨hjon, hjs rfl⟩
    have hS' : ((G.members e.1).filter fun i => (MoulinMajority.counted tk.parties).tail.contains (Fin.ofNat 256 (G.point i))) = S := by
      refine Finset.filter_congr fun i _ => ?_
      rw [counted_contains hsl (point_byte hG i).2]; simp
    obtain ⟨y, hym, hy1, hy2, hy3, hy4, xy, hxym, hxy1, hxy2⟩ := ht.wire.recs e1 he0
    have hxye : xy = e := ht.committees.inj xy hxym e hem (by rw [hxy1, hp0.1, hek])
    rw [hxye] at hxy1 hxy2
    let pred : Party G × Bytes × KeyInfo × (Party G → ℕ) → Bool :=
      fun y => decide (y.2.1 = tk.keyShare.getD [] ∧ y.2.2.1.committee = e.1 ∧ (e1.party ∈ S → y.1 = e1.party))
    have hyp : pred y = true := by
      simp only [pred, decide_eq_true_eq, hrn, Option.getD_some]
      exact ⟨hy2.trans hp0.2.1, hxy2, fun _ => hy1⟩
    obtain ⟨xr, hfxr⟩ : ∃ xr, t.wires.stored.find? pred = some xr :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hym, hyp⟩)
    have hxrp := List.find?_some hfxr
    simp only [pred, decide_eq_true_eq, hrn, Option.getD_some] at hxrp
    obtain ⟨hxr1, hxr2, hxr3⟩ := hxrp
    obtain ⟨e', he'm, he'1, he'2, he'3, he'4, xz, hxzm, hxz1, hxz2⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hfxr)
    have hxze : xz = e := by
      have := ht.ledger.committeesOnce
      rw [← ht.committees.world] at this
      have h1 := this (xz.1, xz.2.1) (List.mem_map.2 ⟨xz, hxzm, rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
        (Or.inl (hxz2.symm.trans hxr2))
      simp only [Prod.mk.injEq] at h1
      have h2 : xz.2.2 = e.2.2 := by rw [ht.committees.hashes xz hxzm, ht.committees.hashes e hem, h1.2]
      exact Prod.ext h1.1 (Prod.ext h1.2 h2)
    rw [hxze] at hxz1 hxz2
    have hee : e' = e1 := stored_eq ht he'm he0 (by rw [← he'1, hxr3 hjS]) (by rw [← hxz1, hxy1])
    subst hee
    have hkeyeq : ky = startKeyHash (Tables.of k r d) xr.2.2.1 := by
      have : tk.key = some ky := hky'
      rw [hky] at this
      rw [← Option.some.inj this]
      show (Tables.of k r d).keyHash e'.rho e'.t = _
      rw [← he'3, ← he'4]; rfl
    have hkb : tk.kind = 2 := hk
    have hT : testsOf (Tables.of k r d) t.wires e'.party dd = some (tk.parts, .batch S xr.2.2.1 tk.attempts, xr.2.2.2) := by
      unfold testsOf
      rw [hdec]
      have hp : tk.parts = [version, [tk.kind], [tk.attempts], tk.committee, MoulinMajority.counted tk.parties, rn, ky] := by
        simp [Asked.parts, hk, hrn, hnew, hky', hfits.pack_none (by rw [hk]; decide)]
      rw [hp]
      have hhome' : (t.wires.committees.find? (·.2.2 = tk.committee)).map (·.1) = some e.1 := by rw [hxr] at hhome; exact hhome
      simp only [hhome', hS', hk]
      have hfxr' : t.wires.stored.find? (fun x => decide (x.2.1 = rn ∧ x.2.2.1.committee = e.1 ∧ (e'.party ∈ S → x.1 = e'.party))) =
          some xr := by simpa [pred, hrn] using hfxr
      rw [hfxr']
      simp only [show ((2 : Fin 256) : ℕ) = 2 from rfl, hseats, ← hkeyeq, and_self, if_true]
      rfl
    have hcard := card_on_le hG e.1
    have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
    have hlenS : #S = tk.parties.length := by
      rw [← hseats, List.length_map, Finset.length_sort]
    have hTt : committeeThreshold e.2.1 = G.threshold e.1 := by
      have h1 : G.threshold e.1 ≤ #(G.members e.1) := by
        rcases (hG.2 e.1).2.2 with h0 | ⟨-, h1, -⟩
        · exact absurd h0 (Finset.nonempty_of_ne_empty (by intro h0; rw [h0] at hjon; simp at hjon)).ne_empty
        · exact h1
      exact laid_t hL (by omega)
    refine ⟨tk.parts, .batch S xr.2.2.1 tk.attempts, xr.2.2.2, hT, ⟨?_, ⟨e'.party, hjS⟩, ?_, ?_⟩, ?_⟩
    · simpa [Task.parties, Task.committee, hxr2] using hSsub
    · simp only [Task.parties, Task.committee, hxr2]; rw [hlenS, ← hTt]; exact htl
    · simp only [batchAttempts, decide_eq_true_eq] at hbt
      exact ⟨by omega, by omega, by omega, .inl ⟨rfl, rfl⟩⟩
    · simp only [Task.parties, Task.receivers, Finset.union_empty, Finset.mem_sdiff]; exact ⟨hjS, hjC⟩
  ·
    obtain ⟨rn, hrn⟩ := Option.isSome_iff_exists.1 hrec
    obtain ⟨nw, hnw⟩ := Option.isSome_iff_exists.1 hnew
    obtain ⟨ky, hky'⟩ := Option.isSome_iff_exists.1 hkey
    have hxr2 : x'.committee = tk.committee := by rw [hxr]
    have hek : e.2.2 = tk.committee := he2.trans hxr2
    have hxk : x'.kind = 3 := by rw [hxr, hk]; rfl
    have hxrec : x'.keyShare = rn := by rw [hxr, hrn]; rfl
    have hxnew : x'.new = nw := by rw [hxr, hk, hnw]; rfl
    set S := (G.members e.1).filter fun i => G.point i ∈ tk.parties with hSdef
    have hS' : ((G.members e.1).filter fun i => (widened tk.parties).tail.contains (Fin.ofNat 256 (G.point i))) = S := by
      refine Finset.filter_congr fun i _ => ?_
      rw [widened_contains hsl (point_byte hG i).2 (point_byte hG i).1]; simp
    have hcard := card_on_le hG e.1
    have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
    have hlenS : #S = tk.parties.length := by rw [← hseats, List.length_map, Finset.length_sort]
    have hseatsne : tk.parties ≠ [] := by intro h0; rw [h0] at hf2; simp at hf2
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h0; rw [h0] at hlenS; simp at hlenS; exact hseatsne hlenS
    have hne : (G.members e.1).Nonempty := hSne.mono hSsub
    obtain ⟨-, hTt, hNr, hC⟩ := Laid.fits hL hG hne
    have hhome' : (t.wires.committees.find? (·.2.2 = tk.committee)).map (·.1) = some e.1 := by rw [hxr] at hhome; exact hhome
    have hpart : tk.parts = [version, [tk.kind], [tk.attempts], tk.committee, widened tk.parties, rn, nw, ky] := by
      simp [Asked.parts, hfits.pack_none (by rw [hk]; decide), hk, hrn, hnw, hky']
    obtain ⟨ρ', d', hrb', hio, e1, he1, hc1, hh1, hkey1, hjS1, hjC, hjside⟩ :
        ∃ ρ' d', (t.st.put h { p with calls := p.calls + 1 }).committeeBy x'.new = some (ρ', d') ∧
          (labelOf e.2.1 ≠ labelOf d' ∧ titleOf e.2.1 = titleOf d' ∧ tk.attempts = 0) ∧
          ∃ e1 ∈ t.st.stored, e1.called = rn ∧ e1.committee = tk.committee ∧
            tk.key = some ((Tables.of k r d).keyHash e1.rho e1.t) ∧ (j ∈ S → e1.party = j) ∧ j ∉ G.corrupt ∧
            (j ∈ S ∨ G.committee j = ρ') := by
      cases new
      · obtain ⟨e1, ρ', d', hfe1, hrb', hio⟩ := hk3o hk rfl
        simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hio
        rw [hx, Option.bind_some] at hj
        simp only [St.partyFor, St.put, hxk] at hj hfe1
        simp only [show ¬ ((3 : ℕ) = 1 ∧ ¬ false = true) from by decide, if_false,
          show ((3 : ℕ) = 2 ∨ (3 : ℕ) = 3 ∨ (3 : ℕ) = 4) ∧ ¬ false = true from by decide, if_true] at hj
        obtain ⟨e1', hfe1', hseat⟩ := Option.map_eq_some_iff.1 hj
        rw [hfe1'] at hfe1
        obtain rfl := Option.some.inj hfe1
        subst hseat
        have he1 : e1' ∈ t.st.stored := List.mem_of_find?_eq_some hfe1'
        have hp0 : e1'.committee = x'.committee ∧ e1'.called = x'.keyShare ∧ e1'.host = h := by simpa using List.find?_some hfe1'
        obtain ⟨xh, hxhm, hxh1, hxh2⟩ := stored_home ht he1
        have hxe : xh = e := ht.committees.inj xh hxhm e hem (by rw [hxh2, hp0.1, he2])
        rw [hxe] at hxh1
        have hjS : e1'.party ∈ S := Finset.mem_filter.2 ⟨by simp [Setup.members, hxh1], hjs rfl⟩
        exact ⟨ρ', d', hrb', ⟨label_ne_of_order hio.1, hio.2.1, hio.2.2.1⟩, e1', he1, hp0.2.1.trans hxrec, hp0.1.trans hxr2,
          hio.2.2.2, fun _ => rfl, hstC e1' he1, Or.inl hjS⟩
      · obtain ⟨-, ρ', d', hrb', hio⟩ := hk3n hk rfl
        simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hio
        obtain ⟨e1, he1, hc1, hh1, hk1e⟩ := hjoinS hxk rfl
        have hky7 : e1.key = ky := by
          rw [hdec, hpart] at hk1e; simpa using hk1e
        have hkeq : e1.key = (Tables.of k r d).keyHash e1.rho e1.t := ht.stored.keys e1 he1
        rw [hx, Option.bind_some] at hj
        simp only [St.partyFor, St.put, hxk] at hj
        try simp only [show ¬ ((3 : ℕ) = 1 ∧ ¬ true = true) from by decide, if_false,
          show ¬ (((3 : ℕ) = 2 ∨ (3 : ℕ) = 3 ∨ (3 : ℕ) = 4) ∧ ¬ true = true) from by decide, show (3 : ℕ) = 3 ∧ true = true from by decide,
          if_true] at hj
        obtain ⟨⟨ρ2, d2⟩, hrb2, hj2⟩ := Option.bind_eq_some_iff.1 hj
        obtain ⟨sp, hsp, hsj⟩ := Option.bind_eq_some_iff.1 hj2
        obtain ⟨hjhome, hjpt⟩ := partyAt_point hsj
        have hrbe : (ρ2, d2) = (ρ', d') := by
          have : (t.st.put h { p with calls := p.calls + 1 }).committeeBy x'.new = some (ρ2, d2) := hrb2
          rw [hrb'] at this; exact (Option.some.inj this).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrbe
        simp only [St.committeeBy, St.put, Option.map_eq_some_iff] at hrb2
        obtain ⟨x2, hx2, ex2⟩ := hrb2
        have hx2m : x2 ∈ t.st.committees := List.mem_of_find?_eq_some hx2
        obtain ⟨e21, e22⟩ := Prod.mk.inj ex2
        simp only [partyOf, Option.map_eq_some_iff] at hsp
        obtain ⟨pp, hpp, hpp1⟩ := hsp
        have hkeyj : hostAt x2.2.1 pp = t.st.pk h := by rw [e22]; simpa using List.find?_some hpp
        have hjx : j ∈ G.members x2.1 := by simp [Setup.members, hjhome, e21]
        have hjC : j ∉ G.corrupt := by
          intro hjC
          obtain ⟨hc1', -⟩ := ht.committeeKeys x2 hx2m j hjx
          rw [show G.point j - 1 = pp by omega] at hc1'
          exact hc1' hjC h (hkeyj.trans (by rw [hh]))
        refine ⟨_, _, hrb', ⟨label_ne_of_order hio.1, hio.2.1, hio.2.2.1⟩, e1, he1,
          hc1.trans hxrec, hh1.trans hxr2, ?_, ?_, hjC, Or.inr hjhome⟩
        · rw [hky', ← hky7, hkeq]
        · intro hjS
          exfalso
          have hjh : G.committee j = e.1 := by simpa [Setup.members] using hSsub hjS
          have hxe : (x2.1, x2.2.1) = (e.1, e.2.1) := by
            have := ht.ledger.committeesOnce
            rw [← ht.committees.world] at this
            exact this (x2.1, x2.2.1) (List.mem_map.2 ⟨x2, hx2m, rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
              (Or.inl (by rw [← hjh, hjhome, e21]))
          apply label_ne_of_order hio.1
          rw [← e22, (Prod.mk.inj hxe).2]
    simp only [St.committeeBy, St.put, Option.map_eq_some_iff] at hrb'
    obtain ⟨x3, hx3, ex3⟩ := hrb'
    have hx3m : x3 ∈ t.st.committees := List.mem_of_find?_eq_some hx3
    obtain ⟨e31, e32⟩ := Prod.mk.inj ex3
    have hx3h : x3.2.2 = nw := by have := List.find?_some hx3; simpa [hxnew] using this
    have hhomeN : (t.wires.committees.find? (·.2.2 = nw)).map (·.1) = some ρ' := by
      rw [ht.wire.committees, show (t.st.committees.find? fun x => decide (x.2.2 = nw)) = some x3 by rw [← hxnew]; exact hx3]
      simp [e31]
    have hne' : ρ' ≠ e.1 := by
      intro h0
      have hxe : (x3.1, x3.2.1) = (e.1, e.2.1) := by
        have := ht.ledger.committeesOnce
        rw [← ht.committees.world] at this
        exact this (x3.1, x3.2.1) (List.mem_map.2 ⟨x3, hx3m, rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
          (Or.inl (by rw [e31, h0]))
      apply hio.1
      rw [← e32, (Prod.mk.inj hxe).2]
    have hL' : Laid G ρ' d' := by rw [← e31, ← e32]; exact ht.committees.bytes x3 hx3m
    have hnon' : (G.members ρ').Nonempty := by
      have h1 := hnewN hxk ρ' d' (by simp only [St.committeeBy, St.put]; rw [hx3]; simp [e31, e32])
      have h2 : committeeSize d' = #(G.members ρ') := laid_n hL' (by have := card_on_le hG ρ'; omega)
      rw [Finset.nonempty_iff_ne_empty]; intro h0; rw [h0] at h2; simp at h2; omega
    have hcls : G.params ρ' = G.params e.1 := by
      rw [((hG.2 ρ').2.2.resolve_left hnon'.ne_empty).2.2, ((hG.2 e.1).2.2.resolve_left hne.ne_empty).2.2]
    obtain ⟨xr, hfxr, hkx, hPx⟩ := held_of_stored k N fin out last pq ht hkh hem he1 (hh1.trans hek.symm) hc1
      (fun s => j ∈ S → s = j) hjS1
    beta_reduce at hfxr hPx
    have hkyx : ky = startKeyHash (Tables.of k r d) xr.2.2.1 := by
      rw [hkx]; rw [hkey1] at hky'; exact (Option.some.inj hky').symm
    have hxrh : xr.2.2.1.committee = e.1 := by have := List.find?_some hfxr; simp only [decide_eq_true_eq] at this; exact this.2.1
    have hT : testsOf (Tables.of k r d) t.wires j dd =
        some (tk.parts, .reshare S xr.2.2.1 ρ', if j ∈ S then xr.2.2.2 else 0) := by
      unfold testsOf
      rw [hdec, hpart]
      simp only [hhome', hS', hk]
      have hfxr' : t.wires.stored.find? (fun x => decide (x.2.1 = rn ∧ x.2.2.1.committee = e.1 ∧ (j ∈ S → x.1 = j))) = some xr := by
        convert hfxr using 3
      rw [hfxr']
      simp only [show ((3 : Fin 256) : ℕ) = 3 from rfl, hhomeN, hio.2.2, hlenS, hseats, ← hkyx, widened, and_self, if_true]
      rfl
    refine ⟨tk.parts, .reshare S xr.2.2.1 ρ', _, hT, ⟨?_, hSne, ?_, ?_⟩, ?_⟩
    · simpa [Task.parties, Task.committee, hxrh] using hSsub
    · simp only [Task.parties, Task.committee, hxrh]; rw [hlenS, ← hTt]; exact htl
    · simp only [Task.committee, hxrh]; exact ⟨hne', hcls, hnon'⟩
    · simp only [Task.parties, Task.receivers, Finset.mem_sdiff, Finset.mem_union]
      refine ⟨?_, hjC⟩
      rcases hjside with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Setup.members, h1])
  ·
    obtain ⟨hfr, -, e0, hfe0, hky⟩ := hk4 hk
    obtain ⟨⟨a1, a2⟩, hpk⟩ := Option.isSome_iff_exists.1 (hfits.pack.2 hk)
    simp only [framedPacked, hpk, Option.elim_some, packsQ, Bool.and_eq_true, decide_eq_true_eq] at hfr
    obtain ⟨⟨-, hbt, hsh⟩, -⟩ := hfr
    have ha1 : a1 ≠ 0 := fun z => by rw [z] at hsh; exact absurd hsh.1 (by decide)
    obtain ⟨rn, hrn⟩ := Option.isSome_iff_exists.1 hrec
    obtain ⟨ky, hky'⟩ := Option.isSome_iff_exists.1 hkey
    cases new
    swap
    · simp [hx, St.partyFor, hxr, hk] at hj
    rw [hx, Option.bind_some] at hj
    simp only [St.partyFor, St.put, hxr, hk] at hj hfe0
    simp only [show ((4 : Fin 256) : ℕ) = 4 from rfl, OfNat.ofNat_ne_one, false_and, if_false, or_true, Bool.false_eq_true,
      not_false_eq_true, and_true, if_true] at hj
    obtain ⟨e1, hfe1, hseat⟩ := Option.map_eq_some_iff.1 hj
    rw [hfe1] at hfe0
    obtain rfl := Option.some.inj hfe0
    subst hseat
    have he0 : e1 ∈ t.st.stored := List.mem_of_find?_eq_some hfe1
    have hp0 : e1.committee = tk.committee ∧ e1.called = rn ∧ e1.host = h := by
      have := List.find?_some hfe1; simp only [hrn, Option.getD_some, decide_eq_true_eq] at this; exact this
    have hjC : e1.party ∉ G.corrupt := hstC e1 he0
    have hxr2 : x'.committee = tk.committee := by rw [hxr]
    have hek : e.2.2 = tk.committee := he2.trans hxr2
    obtain ⟨xh, hxhm, hxh1, hxh2⟩ := stored_home ht he0
    have hxe : xh = e := ht.committees.inj xh hxhm e hem (by rw [hxh2, hp0.1, hek])
    rw [hxe] at hxh1 hxh2
    have hjon : e1.party ∈ G.members e.1 := by simp [Setup.members, hxh1]
    set S := (G.members e.1).filter fun i => G.point i ∈ tk.parties with hSdef
    have hjS : e1.party ∈ S := Finset.mem_filter.2 ⟨hjon, hjs rfl⟩
    have hS' : ((G.members e.1).filter fun i => (MoulinMajority.counted tk.parties).tail.contains (Fin.ofNat 256 (G.point i))) = S := by
      refine Finset.filter_congr fun i _ => ?_
      rw [counted_contains hsl (point_byte hG i).2]; simp
    obtain ⟨y, hym, hy1, hy2, hy3, hy4, xy, hxym, hxy1, hxy2⟩ := ht.wire.recs e1 he0
    have hxye : xy = e := ht.committees.inj xy hxym e hem (by rw [hxy1, hp0.1, hek])
    rw [hxye] at hxy1 hxy2
    let pred : Party G × Bytes × KeyInfo × (Party G → ℕ) → Bool :=
      fun y => decide (y.2.1 = tk.keyShare.getD [] ∧ y.2.2.1.committee = e.1 ∧ (e1.party ∈ S → y.1 = e1.party))
    have hyp : pred y = true := by
      simp only [pred, decide_eq_true_eq, hrn, Option.getD_some]
      exact ⟨hy2.trans hp0.2.1, hxy2, fun _ => hy1⟩
    obtain ⟨xr, hfxr⟩ : ∃ xr, t.wires.stored.find? pred = some xr :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hym, hyp⟩)
    have hxrp := List.find?_some hfxr
    simp only [pred, decide_eq_true_eq, hrn, Option.getD_some] at hxrp
    obtain ⟨hxr1, hxr2, hxr3⟩ := hxrp
    obtain ⟨e', he'm, he'1, he'2, he'3, he'4, xz, hxzm, hxz1, hxz2⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hfxr)
    have hxze : xz = e := by
      have := ht.ledger.committeesOnce
      rw [← ht.committees.world] at this
      have h1 := this (xz.1, xz.2.1) (List.mem_map.2 ⟨xz, hxzm, rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
        (Or.inl (hxz2.symm.trans hxr2))
      simp only [Prod.mk.injEq] at h1
      have h2 : xz.2.2 = e.2.2 := by rw [ht.committees.hashes xz hxzm, ht.committees.hashes e hem, h1.2]
      exact Prod.ext h1.1 (Prod.ext h1.2 h2)
    rw [hxze] at hxz1 hxz2
    have hee : e' = e1 := stored_eq ht he'm he0 (by rw [← he'1, hxr3 hjS]) (by rw [← hxz1, hxy1])
    subst hee
    have hkeyeq : ky = startKeyHash (Tables.of k r d) xr.2.2.1 := by
      have : tk.key = some ky := hky'
      rw [hky] at this
      rw [← Option.some.inj this]
      show (Tables.of k r d).keyHash e'.rho e'.t = _
      rw [← he'3, ← he'4]; rfl
    have hT : testsOf (Tables.of k r d) t.wires e'.party dd = some (tk.parts, .batch S xr.2.2.1 ⟨tk.attempts, a1, a2⟩, xr.2.2.2) := by
      unfold testsOf
      rw [hdec]
      have hp : tk.parts = [version, [tk.kind], [tk.attempts], tk.committee, MoulinMajority.counted tk.parties, rn, [a1, a2], ky] := by
        simp [Asked.parts, hk, hrn, hnew, hky', hpk]
      rw [hp]
      have hhome' : (t.wires.committees.find? (·.2.2 = tk.committee)).map (·.1) = some e.1 := by rw [hxr] at hhome; exact hhome
      simp only [hhome', hS', hk]
      have hfxr' : t.wires.stored.find? (fun x => decide (x.2.1 = rn ∧ x.2.2.1.committee = e.1 ∧ (e'.party ∈ S → x.1 = e'.party))) =
          some xr := by simpa [pred, hrn] using hfxr
      rw [hfxr']
      simp only [show ((4 : Fin 256) : ℕ) = 4 from rfl, hseats, ← hkeyeq, and_self, if_true, ne_eq, ha1, not_false_eq_true]
      rfl
    have hcard := card_on_le hG e.1
    have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
    have hlenS : #S = tk.parties.length := by
      rw [← hseats, List.length_map, Finset.length_sort]
    have hTt : committeeThreshold e.2.1 = G.threshold e.1 := by
      have h1 : G.threshold e.1 ≤ #(G.members e.1) := by
        rcases (hG.2 e.1).2.2 with h0 | ⟨-, h1, -⟩
        · exact absurd h0 (Finset.nonempty_of_ne_empty (by intro h0; rw [h0] at hjon; simp at hjon)).ne_empty
        · exact h1
      exact laid_t hL (by omega)
    refine ⟨tk.parts, .batch S xr.2.2.1 ⟨tk.attempts, a1, a2⟩, xr.2.2.2, hT, ⟨?_, ⟨e'.party, hjS⟩, ?_, ?_⟩, ?_⟩
    · simpa [Task.parties, Task.committee, hxr2] using hSsub
    · simp only [Task.parties, Task.committee, hxr2]; rw [hlenS, ← hTt]; exact htl
    · simp only [batchAttempts, decide_eq_true_eq] at hbt
      rw [hTt, ← hlenS, ← hxr2] at hsh
      exact ⟨by omega, by omega, by omega, .inr hsh⟩
    · simp only [Task.parties, Task.receivers, Finset.union_empty, Finset.mem_sdiff]; exact ⟨hjS, hjC⟩

theorem admit_host (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (hh : k.host h = h) (hkh : ∀ i, k.host (k.host i) = k.host i) (p : Proc G) (new : Bool) (dd : Bytes) {j : Party G}
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j) :
    k.host j = h := by
  cases new
  swap
  · exact newParty_host k N fin out last pq r hkh d n hist w t ht h hh p dd hj
  obtain ⟨x, hx, hj'⟩ := Option.bind_eq_some_iff.1 hj
  simp only [St.partyFor, St.put] at hj'
  by_cases h1 : x.kind = 1
  ·
    rw [if_pos (by simp [h1])] at hj'
    obtain ⟨⟨ρ0, d0⟩, hrb0, hj2⟩ := Option.bind_eq_some_iff.1 hj'
    split_ifs at hj2
    obtain ⟨⟨ρ', d'⟩, hrb, hj3⟩ := Option.bind_eq_some_iff.1 hj2
    obtain ⟨sp, hsp, hsj⟩ := Option.bind_eq_some_iff.1 hj3
    obtain ⟨hjhome, hjpt⟩ := partyAt_point hsj
    simp only [St.committeeBy, Option.map_eq_some_iff] at hrb
    obtain ⟨x', hx', ex'⟩ := hrb
    have hx'm : x' ∈ t.st.committees := List.mem_of_find?_eq_some hx'
    obtain ⟨e1, e2⟩ := Prod.mk.inj ex'
    simp only [partyOf, Option.map_eq_some_iff] at hsp
    obtain ⟨pp, hpp, hpp1⟩ := hsp
    have hkey : hostAt d' pp = t.st.pk h := by simpa using List.find?_some hpp
    have hjx : j ∈ G.members x'.1 := by simp [Setup.members, hjhome, e1]
    have hpt : G.point j - 1 = pp := by omega
    obtain ⟨hc1, hc2⟩ := ht.committeeKeys x' hx'm j hjx
    rw [e2, hpt] at hc1 hc2
    by_cases hjC : j ∈ G.corrupt
    · exact absurd (hkey.trans (by rw [hh])) (hc1 hjC h)
    · have hpk := (hc2 hjC).symm.trans hkey
      by_contra hne
      apply ht.noClash
      refine ⟨k.host j, h, hkh j, hh, hne, ?_⟩
      rw [ht.pk.2.2, ht.pk.2.2, ← ht.pk.1]
      exact hpk
  rw [if_neg (by simp [h1])] at hj'
  by_cases h2 : x.kind = 2 ∨ x.kind = 3 ∨ x.kind = 4
  swap
  · rw [if_neg (by simp [h2]), if_neg (by simp)] at hj'; cases hj'
  ·
    rw [if_pos (by simp [h2])] at hj'
    obtain ⟨e0, hfe0, hseat⟩ := Option.map_eq_some_iff.1 hj'
    have he0 : e0 ∈ t.st.stored := List.mem_of_find?_eq_some hfe0
    have hp0 : e0.committee = x.committee ∧ e0.called = x.keyShare ∧ e0.host = h := by simpa using List.find?_some hfe0
    rw [← hseat, (stored_on ht he0).1, hp0.2.2]
end Refine.MoulinMajorityFull
