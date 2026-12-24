import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartLive
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Wire
import Refine.MoulinMajorityFull.Proof.RelayPackedFacts
open _root_.Rust Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Finset
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

def StartNeeds (X : Tables) (d : Hosts G) (j : Party G) (dd : Bytes) (g : Option (Grant G)) (rr : Report) :
    Prop :=
  ∃ v kind K roster sts nm more, decodeParts dd = some (v :: [kind] :: K :: roster :: sts :: nm :: more) ∧
    let new := if kind = 3 then more.headD [] else roster
    let joins := decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees)
    g = (if kind = 2 ∨ kind = 4 then none else d.grants.find? fun g => g.host = k.host j ∧ g.joins = joins ∧ g.r.name = nm ∧ g.new = new) ∧
    ((kind = 2 ∨ kind = 4) ∨ ∃ x ∈ g, x.apart) ∧
    some rr = (if joins then g.map (·.r) else ((d.read k (k.host j) roster).filter (·.1 = j)).map (·.2)) ∧
    (kind ≠ 1 → rr.committee = roster ∧ rr.name = nm ∧ more.getLast? = some (X.keyHash rr.rho rr.t))

def afterStart (d : Hosts G) (j : Party G) (dd : Bytes) (g : Option (Grant G)) (rr : Report) : Hosts G :=
  match decodeParts dd with
  | some parts@(_ :: [kind] :: _ :: roster :: _ :: _ :: more) =>
    let new := if kind = 3 then more.headD [] else roster
    { d with
      grants := g.elim d.grants d.grants.erase
      spent := g.toList.map (j, ·) ++ d.spent
      traces := d.traces ++ [{ party := j, parts := parts, r := rr, new := new, makes := kind = 1, joins := decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees) }] }
  | _ => d

def StartPost (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (j : Party G) (dd : Bytes)
    (d : Hosts G) (b : Lower k last) (l : List Point) (y : Option Bytes) (d' : Hosts G) (b' : Lower k last)
    (l' : List Point) : Prop :=
  ((¬ ∃ g rr, StartNeeds k X d j dd g rr) ∧ y = none ∧ d' = { d with seen := d'.seen } ∧ b' = b ∧ ∃ q, l' = l ++ q) ∨
  (∃ g rr, StartNeeds k X d j dd g rr ∧ ∃ q, LowerAct k last X (.start j dd) (b, l ++ q) none (b', l') ∧ y = none ∧
    d' = { d with seen := d'.seen }) ∨
  (∃ g rr, StartNeeds k X d j dd g rr ∧ ∃ q m, LowerAct k last X (.start j dd) (b, l ++ q) (some m) (b', l') ∧
    y = some m ∧ d' = { afterStart d j dd g rr with seen := d'.seen })

theorem startNeeds_iff {X : Tables} {d : Hosts G} {j : Party G} {dd v K roster sts nm : Bytes} {kind : Fin 256}
    {more : List Bytes} (hdec : decodeParts dd = some (v :: [kind] :: K :: roster :: sts :: nm :: more))
    (g : Option (Grant G)) (rr : Report) :
    StartNeeds k X d j dd g rr ↔
      g = (if kind = 2 ∨ kind = 4 then none else d.grants.find? fun g => g.host = k.host j ∧
        g.joins = decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, if kind = 3 then more.headD [] else roster) ∈ d.committees) ∧ g.r.name = nm ∧
        g.new = if kind = 3 then more.headD [] else roster) ∧
      ((kind = 2 ∨ kind = 4) ∨ ∃ x ∈ g, x.apart) ∧
      some rr = (if decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, if kind = 3 then more.headD [] else roster) ∈ d.committees) then g.map (·.r)
        else ((d.read k (k.host j) roster).filter (·.1 = j)).map (·.2)) ∧
      (kind ≠ 1 → rr.committee = roster ∧ rr.name = nm ∧ more.getLast? = some (X.keyHash rr.rho rr.t)) := by
  constructor
  · rintro ⟨v', kind', K', roster', sts', nm', more', hdec', hrest⟩
    rw [hdec] at hdec'
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hdec'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hdec'
    exact hrest
  · intro hrest
    exact ⟨v, kind, K, roster, sts, nm, more, hdec, hrest⟩

theorem starting_post (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (j : Party G) (dd : Bytes)
    (d : Hosts G) (b : Lower k last) (l : List Point) (y : Option Bytes) (d' : Hosts G) (b' : Lower k last)
    (l' : List Point) (h : Approvals.Path (LowerAct k last X) (starting k j dd d) (b, l) (y, d') (b', l')) :
    StartPost k last X j dd d b l y d' b' l' := by
  suffices hw : WpL k last X (starting k j dd) d (b, l)
      (fun y d' z' => StartPost k last X j dd d b l y d' z'.1 z'.2) from hw y d' (b', l') h
  unfold starting
  rw [wpL_bind, wpL_get]
  simp only
  split
  · rename_i parts v kind K roster sts nm more hdec
    rw [wpL_bind, wpL_need]
    refine ⟨fun hap => ?_, fun hap => ?_⟩
    · simp only
      split
      · rename_i r hr
        by_cases hk1 : kind ≠ 1
        · rw [if_pos hk1, wpL_bind]
          unfold Report.keyHash
          rw [wpL_bind]
          refine wpL_ora ?_
          simp only
          rw [wpL_bind]
          refine wpL_hashed _ _ fun q1 => ?_
          simp only
          refine wpL_hashed _ _ fun q2 => ?_
          simp only
          rw [wpL_bind, wpL_need]
          refine ⟨fun hn => ?_, fun hn => ?_⟩
          · simp only
            rw [wpL_bind, wpL_pass]
            intro y0 z' hact
            have hneeds : StartNeeds k X d j dd _ r :=
              (startNeeds_iff k hdec _ _).2 ⟨rfl, hap, hr.symm, fun _ => ⟨hn.1, hn.2.1, hn.2.2⟩⟩
            cases y0 with
            | none =>
              simp only [id]
              exact Or.inr (Or.inl ⟨_, r, hneeds, _, by simpa [List.append_assoc] using hact, rfl, rfl⟩)
            | some m =>
              simp only [id]
              rw [wpL_bind, wpL_modify]
              simp only
              rw [wpL_pure]
              refine Or.inr (Or.inr ⟨_, r, hneeds, _, m, by simpa [List.append_assoc] using hact, rfl, ?_⟩)
              simp only [afterStart, hdec, Hosts.saw]
          · refine Or.inl ⟨?_, rfl, rfl, rfl, [Sum.inl (Ora.a r.rho)] ++ q1 ++ q2, by simp [List.append_assoc]⟩
            rintro ⟨g', rr, hN⟩
            obtain ⟨hg', -, hrr, hkh⟩ := (startNeeds_iff k hdec _ _).1 hN
            subst hg'
            rw [← hrr] at hr
            obtain rfl := Option.some_inj.1 hr
            exact hn (hkh hk1)
        · have hk1' : kind = 1 := not_not.1 hk1
          rw [if_neg hk1, wpL_bind, wpL_pass]
          intro y0 z' hact
          have hneeds : StartNeeds k X d j dd _ r :=
            (startNeeds_iff k hdec _ _).2 ⟨rfl, hap, hr.symm, fun h1 => absurd hk1' h1⟩
          cases y0 with
          | none =>
            simp only [id]
            exact Or.inr (Or.inl ⟨_, r, hneeds, [], by simpa using hact, rfl, rfl⟩)
          | some m =>
            simp only [id]
            rw [wpL_bind, wpL_modify]
            simp only
            rw [wpL_pure]
            refine Or.inr (Or.inr ⟨_, r, hneeds, [], m, by simpa using hact, rfl, ?_⟩)
            simp only [afterStart, hdec]
      · rename_i hr
        rw [wpL_failure]
        refine Or.inl ⟨?_, rfl, rfl, rfl, [], by simp⟩
        rintro ⟨g', rr, hN⟩
        obtain ⟨hg', -, hrr, -⟩ := (startNeeds_iff k hdec _ _).1 hN
        subst hg'
        rw [← hrr] at hr
        exact hr rr rfl
    · simp only
      refine Or.inl ⟨?_, rfl, rfl, rfl, [], by simp⟩
      rintro ⟨g', rr, hN⟩
      obtain ⟨hg', hap', -⟩ := (startNeeds_iff k hdec _ _).1 hN
      subst hg'
      exact hap hap'
  · rename_i hno
    rw [wpL_failure]
    refine Or.inl ⟨?_, rfl, rfl, rfl, [], by simp⟩
    rintro ⟨g, rr, v, kind, K, roster, sts, nm, more, hdec, -⟩
    exact hno _ _ _ _ _ _ _ hdec

theorem testsOf_some {X : Tables} {ws : Wires G} {j : Party G} {dd : Bytes} {parts : List Bytes} {task : MoulinMajority.Task G}
    {keys : Party G → ℕ} (hT : testsOf X ws j dd = some (parts, task, keys)) :
    ∃ kd kb ros sts nm more ρ, decodeParts dd = some (text "moulin-m-1" :: [kd] :: [kb] :: ros :: sts :: nm :: more) ∧
      parts = text "moulin-m-1" :: [kd] :: [kb] :: ros :: sts :: nm :: more ∧
      (ws.committees.find? (·.2.2 = ros)).map (·.1) = some ρ ∧
      let S := (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i))
      let numbers := (S.sort (· ≤ ·)).map G.point
      let held := ws.stored.find? fun y => y.2.1 = nm ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
      (kd.val = 1 ∧ more = [] ∧ kb = 0 ∧ nm = [] ∧ S = G.members ρ ∧ sts = MoulinMajority.counted numbers ∧ task = .keygen ρ ∧ keys = 0) ∨
      (∃ y x, kd.val = 2 ∧ more = [y] ∧ held = some x ∧ sts = MoulinMajority.counted numbers ∧ y = startKeyHash X x.2.2.1 ∧
        task = .batch S x.2.2.1 ⟨kb, 0, 0⟩ ∧ keys = x.2.2.2) ∨
      (∃ slots w y x, kd.val = 4 ∧ more = [[slots, w], y] ∧ slots ≠ 0 ∧ held = some x ∧ sts = MoulinMajority.counted numbers ∧
        y = startKeyHash X x.2.2.1 ∧ task = .batch S x.2.2.1 ⟨kb, slots, w⟩ ∧ keys = x.2.2.2) ∨
      (∃ new y x ρ', kd.val = 3 ∧ more = [new, y] ∧ held = some x ∧ (ws.committees.find? (·.2.2 = new)).map (·.1) = some ρ' ∧
        kb = 0 ∧ sts = MoulinMajority.le 1 #S ++ numbers.flatMap (MoulinMajority.le 2) ∧ y = startKeyHash X x.2.2.1 ∧ task = .reshare S x.2.2.1 ρ' ∧
        keys = if j ∈ S then x.2.2.2 else 0) := by
  unfold testsOf at hT
  split at hT
  · rename_i parts0 ver kd kb ros sts nm more hdec
    cases hρ : (ws.committees.find? (·.2.2 = ros)).map (·.1) with
    | none => simp [hρ] at hT
    | some ρ =>
      simp only [hρ] at hT
      split at hT
      · rename_i hheld hk
        split_ifs at hT with hc hv <;> simp only [bind, Option.bind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hT
        obtain ⟨rfl, rfl, rfl⟩ := hT
        subst hv
        exact ⟨kd, kb, ros, sts, nm, [], ρ, hdec, rfl, hρ, Or.inl ⟨hk, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, rfl, rfl⟩⟩
      · rename_i y x hk hheld
        split_ifs at hT with hc hv <;> simp only [bind, Option.bind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hT
        obtain ⟨rfl, rfl, rfl⟩ := hT
        subst hv
        exact ⟨kd, kb, ros, sts, nm, [y], ρ, hdec, rfl, hρ, Or.inr (Or.inl ⟨y, x, hk, rfl, hheld, hc.1, hc.2, rfl, rfl⟩)⟩
      · rename_i slots w y x hk hheld
        split_ifs at hT with hc hv <;> simp only [bind, Option.bind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hT
        obtain ⟨rfl, rfl, rfl⟩ := hT
        subst hv
        exact ⟨kd, kb, ros, sts, nm, [[slots, w], y], ρ, hdec, rfl, hρ,
          Or.inr (Or.inr (Or.inl ⟨slots, w, y, x, hk, rfl, hc.1, hheld, hc.2.1, hc.2.2, rfl, rfl⟩))⟩
      · rename_i new y x hk hheld
        cases hρ' : (ws.committees.find? (·.2.2 = new)).map (·.1) with
        | none => simp [hρ'] at hT
        | some ρ' =>
          simp only [hρ'] at hT
          split_ifs at hT with hc hjS hv hv' <;> simp only [bind, Option.bind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hT
          · obtain ⟨rfl, rfl, rfl⟩ := hT
            subst hv
            exact ⟨kd, kb, ros, sts, nm, [new, y], ρ, hdec, rfl, hρ,
              Or.inr (Or.inr (Or.inr ⟨new, y, x, ρ', hk, rfl, hheld, hρ', hc.1, hc.2.1, hc.2.2, rfl, (if_pos hjS).symm⟩))⟩
          · obtain ⟨rfl, rfl, rfl⟩ := hT
            subst hv'
            exact ⟨kd, kb, ros, sts, nm, [new, y], ρ, hdec, rfl, hρ,
              Or.inr (Or.inr (Or.inr ⟨new, y, x, ρ', hk, rfl, hheld, hρ', hc.1, hc.2.1, hc.2.2, rfl, (if_neg hjS).symm⟩))⟩
      · simp at hT
  · simp at hT

theorem take_getD (d : Bytes) (i : ℕ) (hi : i < 3) : d.getD i 0 = (d.take 3).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, if_true]
theorem laid_t {ρ : ℕ} {d : Bytes} (hL : Laid G ρ d) (ht : G.threshold ρ < 256) : committeeThreshold d = G.threshold ρ := by
  unfold committeeThreshold; rw [take_getD d 0 (by omega), hL.1]; simp [Fin.ofNat, Nat.mod_eq_of_lt ht]
theorem laid_n {ρ : ℕ} {d : Bytes} (hL : Laid G ρ d) (hn : #(G.members ρ) < 256) : committeeSize d = #(G.members ρ) := by
  unfold committeeSize; rw [take_getD d 1 (by omega), hL.1]; simp [Fin.ofNat, Nat.mod_eq_of_lt hn]

theorem point_le_card (hG : G.Ok) {ρ : ℕ} {dr : Bytes} (hL : Laid G ρ dr)
    (hlaid : ∀ m, 1 ≤ m → m ≤ committeeSize dr → ∃ j, partyAt (G := G) ρ m = some j) : ∀ j ∈ G.members ρ, G.point j ≤ #(G.members ρ) := by
  have hn : committeeSize dr = #(G.members ρ) := laid_n hL (by have := card_on_le hG ρ; omega)
  have hsub : Finset.Icc 1 #(G.members ρ) ⊆ (G.members ρ).image G.point := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    obtain ⟨j, hj⟩ := hlaid m h1 (by rw [hn]; exact h2)
    obtain ⟨e1, e2⟩ := partyAt_point hj
    exact Finset.mem_image.2 ⟨j, by simp [Setup.members, e1], e2⟩
  have hinj : Set.InjOn G.point (G.members ρ : Set (Party G)) := (hG.2 ρ).1.injOn
  have hcard : ((G.members ρ).image G.point).card = #(G.members ρ) := Finset.card_image_of_injOn hinj
  have heq : Finset.Icc 1 #(G.members ρ) = (G.members ρ).image G.point :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp)
  intro j hj
  have : G.point j ∈ Finset.Icc 1 #(G.members ρ) := by rw [heq]; exact Finset.mem_image_of_mem _ hj
  exact (Finset.mem_Icc.1 this).2

theorem numbers_rising (hG : G.Ok) (ρ : ℕ) (S : Finset (Party G)) (hS : S ⊆ G.members ρ) :
    Rising ((S.sort (· ≤ ·)).map G.point) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_sort]
    have := Finset.card_le_card hS; have := card_on_le hG ρ; omega
  · rw [List.pairwise_map]
    refine (Finset.sortedLT_sort S).pairwise.imp_of_mem fun {a b} ha hb hab => ?_
    have ha' : a ∈ G.members ρ := hS ((Finset.mem_sort _).1 ha)
    have hb' : b ∈ G.members ρ := hS ((Finset.mem_sort _).1 hb)
    exact (hG.2 ρ).1 ha' hb' hab
  · intro v hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    have := (hG.1 j).2; omega

theorem readTask_parts {dd v ros sts nm : Bytes} {kd kb : Fin 256} {more : List Bytes} {x : TaskOf}
    (hdec : decodeParts dd = some (v :: [kd] :: [kb] :: ros :: sts :: nm :: more)) (hx : readTask dd = some x) :
    x.kind = kd.val ∧ x.committee = ros ∧ x.keyShare = nm ∧ x.new = (if kd.val = 3 then more.getD 0 [] else []) := by
  simp only [readTask, hdec, Option.bind_some, List.getD_cons_succ, List.getD_cons_zero] at hx
  split_ifs at hx with hk hk3
  · obtain rfl := Option.some_inj.1 hx.symm
    exact ⟨rfl, rfl, rfl, by simp [hk3]⟩
  · obtain rfl := Option.some_inj.1 hx.symm
    exact ⟨rfl, rfl, rfl, by simp [hk3]⟩

theorem t1_kind1 (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (p : Proc G) (new : Bool) (dd : Bytes) {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hjin : j ∈ (task.parties ∪ task.receivers) \ G.corrupt) (hkind : x.kind = 1) :
    T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  obtain ⟨hxk, hxr, hxn, -⟩ := readTask_parts hdec hx
  rcases hcase with ⟨hk1, hm, hkb, hnm, hS, hsts, htask, -⟩ | ⟨y, xr, hk2, -⟩ | ⟨_, _, _, _, hk4, -⟩ | ⟨nw, y, xr, ρ', hk3, -⟩
  rotate_left; · omega
  · omega
  · omega
  subst hm hkb hnm htask
  cases new
  swap
  · simp [hx, St.partyFor, hkind] at hj
  rw [ht.wire.committees] at hρ
  obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
  have hem : e ∈ t.st.committees := List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = ros := by simpa using List.find?_some hfe
  subst he1
  have hL : Laid G e.1 e.2.1 := ht.committees.bytes e hem
  have hne : (G.members e.1).Nonempty := by
    obtain ⟨hsub, hnon, -⟩ := hok
    exact hnon.mono hsub
  have hcard := card_on_le hG e.1
  have htle : G.threshold e.1 ≤ #(G.members e.1) := by
    rcases (hG.2 e.1).2.2 with h0 | ⟨-, h1, -⟩
    · exact absurd h0 hne.ne_empty
    · exact h1
  have hN : committeeSize e.2.1 = #(G.members e.1) := laid_n hL (by omega)
  have hTt : committeeThreshold e.2.1 = G.threshold e.1 := laid_t hL (by omega)
  let numbers := ((G.members e.1).sort (· ≤ ·)).map G.point
  have hsts' : sts = MoulinMajority.counted numbers := by rw [hsts, hS]
  have hlen : (((G.members e.1).sort (· ≤ ·)).map G.point).length = #(G.members e.1) := by simp
  let tA : Asked := ⟨kd, 0, ros, numbers, none, none, none, none⟩
  have hkd : kd = 1 := Fin.ext hk1
  have hfits : tA.Fits := by
    refine ⟨?_, numbers_rising hG e.1 _ (subset_refl _), fun z hz => by simp [tA] at hz, Or.inl ⟨hkd, rfl, rfl, rfl⟩, by simp [tA, hkd]⟩
    show ros.length = 64
    rw [← he2, ht.committees.hashes e hem]; simp [hashOf, Tables.hashed]
  have hparts : decodeParts dd = some tA.parts := by
    rw [hdec]; simp [tA, Asked.parts, version, hkd, hsts']
  refine ⟨tA, x, e.1, e.2.1, taskIn_of_decode hfits hparts, hx, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_,
    fun h2 => by simp [tA, hkd] at h2, fun h3 => by simp [tA, hkd] at h3, fun h3 => by simp [tA, hkd] at h3,
    fun h4 => by simp [tA, hkd] at h4⟩
  · simp only [St.committeeBy, St.put, hxr, ← he2]
    rw [show (t.st.committees.find? fun x => decide (x.2.2 = e.2.2)) = some e from he2 ▸ hfe]; rfl
  · simp only [committeeHolds, List.all_eq_true, decide_eq_true_eq]
    intro v hv
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hv
    have hj'' : j' ∈ G.members e.1 := (Finset.mem_sort _).1 hj'
    exact ⟨(hG.1 j').1, hN ▸ point_le_card hG hL (ht.committees.laid e hem) j' hj''⟩
  · have h3 : 3 ≤ G.threshold e.1 := by
      rcases (hG.2 e.1).2.2 with h0 | ⟨h1, -⟩
      · exact absurd h0 hne.ne_empty
      · exact h1
    have : 2 * ((G.threshold e.1 - 1) / 2) < #(G.members e.1) := by omega
    show 2 * ((committeeThreshold e.2.1 - 1) / 2) < (((G.members e.1).sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; exact this
  · show committeeThreshold e.2.1 ≤ (((G.members e.1).sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; exact htle
  · show ros = Tables.hashed (Tables.of k r d) "cohort" [e.2.1]; rw [← he2, ht.committees.hashes e hem]; rfl
  · show G.point j ∈ numbers
    have : j ∈ G.members e.1 := by
      have := (Finset.mem_sdiff.1 hjin).1
      simpa [Task.parties, Task.receivers] using this
    exact List.mem_map.2 ⟨j, (Finset.mem_sort _).2 this, rfl⟩
  · exact ⟨by rw [hlen, hN], rfl⟩

theorem usize_max_big_t1 (hw : System.Platform.numBits = 64) : 2 ^ 32 ≤ Aeneas.Std.Usize.max := by
  simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits, Aeneas.Std.Usize.numBits, hw]

section
variable {k N fin out last pq}
theorem stored_on {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {e : KeptShare G} (he : e ∈ t.st.stored) :
    k.host e.party = e.host ∧ e.called.length = 64 := by
  obtain ⟨a, b, ea, hb⟩ := (ht.disks e.host).ofStored e he rfl
  obtain ⟨e', he', e1, e2, e3, r', hr', -, -, -, -⟩ := (ht.disks e.host).toStored a b hb
  have ee : e' = e := ht.stored.once e' he' e he e1 (e3.trans ea)
  subst ee
  exact ⟨e2, by rw [← (savedIn_eq_some.1 hr').2.2.1]; exact (savedIn_eq_some.1 hr').1.called⟩
theorem stored_eq {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {e e' : KeptShare G} (he : e ∈ t.st.stored) (he' : e' ∈ t.st.stored)
    (hs : k.host e.party = k.host e'.party) (hh : e.committee = e'.committee) : e = e' :=
  ht.stored.once e he e' he' (by rw [← (stored_on ht he).1, ← (stored_on ht he').1, hs]) hh
theorem stored_home {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {e : KeptShare G} (he : e ∈ t.st.stored) :
    ∃ x ∈ t.st.committees, x.1 = G.committee e.party ∧ x.2.2 = e.committee := by
  obtain ⟨rep, -, -, -, -, -, hr⟩ := ht.ledger.storedRep e he
  rw [ht.committees.duty] at hr
  obtain ⟨x, hx, ex⟩ := List.mem_map.1 hr
  exact ⟨x, hx, (Prod.mk.inj ex).1, (Prod.mk.inj ex).2⟩
end

theorem t1_kind2 (hpq : pq.Sound) (hG : G.Ok) (hw : System.Platform.numBits = 64) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (p : Proc G) (new : Bool) (dd : Bytes) {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hcar : x.kind = 2 → ∃ tk ∈ (t.st.put h { p with calls := p.calls + 1 }).batchTask dd, Carried' tk)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hjin : j ∈ (task.parties ∪ task.receivers) \ G.corrupt) (hkind : x.kind = 2) :
    T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  obtain ⟨hxk, hxr, hxn, -⟩ := readTask_parts hdec hx
  rcases hcase with ⟨hk1, -⟩ | ⟨y, xr, hk2, hm, hheld, hsts, hy, htask, -⟩ | ⟨_, _, _, _, hk4, -⟩ | ⟨nw, y, xr, ρ', hk3, -⟩
  · omega
  rotate_left; · omega
  · omega
  subst hm htask
  cases new
  swap
  · simp [hx, St.partyFor, hkind] at hj
  rw [hx, Option.bind_some] at hj
  simp only [St.partyFor, hkind, St.put, Bool.false_eq_true, not_false_eq_true, and_true, OfNat.ofNat_ne_one,
    false_and, if_false, true_or, if_true] at hj
  obtain ⟨e0, hfe0, hseat⟩ := Option.map_eq_some_iff.1 hj
  have he0 : e0 ∈ t.st.stored := List.mem_of_find?_eq_some hfe0
  have hp0 : e0.committee = x.committee ∧ e0.called = x.keyShare ∧ e0.host = h := by simpa using List.find?_some hfe0
  rw [ht.wire.committees] at hρ
  obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
  have hem : e ∈ t.st.committees := List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = ros := by simpa using List.find?_some hfe
  subst he1
  have hL : Laid G e.1 e.2.1 := ht.committees.bytes e hem
  set S := (G.members e.1).filter fun i => sts.tail.contains (Fin.ofNat 256 (G.point i)) with hSdef
  obtain ⟨hsub0, hnon, htS, hK⟩ := hok
  have hxh : xr.2.2.1.committee = e.1 ∧ xr.2.1 = nm ∧ (j ∈ S → xr.1 = j) := by
    have := List.find?_some hheld; simp only [decide_eq_true_eq] at this; exact ⟨this.2.1, this.1, this.2.2⟩
  have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
  have hjS : j ∈ S := by simpa [Task.parties, Task.receivers] using (Finset.mem_sdiff.1 hjin).1
  have hcard := card_on_le hG e.1
  have hN : committeeSize e.2.1 = #(G.members e.1) := laid_n hL (by omega)
  have hTt : committeeThreshold e.2.1 = G.threshold e.1 := by
    have : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
    have := Finset.card_le_card hSsub
    exact laid_t hL (by omega)
  obtain ⟨e', he', hs', hc', hr', hT', x', hx', hxh', hh'⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hheld)
  have hx'e : x' = e := by
    have := ht.ledger.committeesOnce
    rw [← ht.committees.world] at this
    have h1 := this (x'.1, x'.2.1) (List.mem_map.2 ⟨x', hx', rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
      (Or.inl (hh'.symm.trans hxh.1))
    simp only [Prod.mk.injEq] at h1
    have h2 : x'.2.2 = e.2.2 := by rw [ht.committees.hashes x' hx', ht.committees.hashes e hem, h1.2]
    exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  rw [hx'e] at hxh'
  have hee : e' = e0 := stored_eq ht he' he0 (by rw [← hs', hxh.2.2 hjS, hseat]) (by rw [← hxh', hp0.1, hxr, ← he2])
  subst hee
  have hlen : (((S.sort (· ≤ ·)).map G.point)).length = #S := by simp
  let tA : Asked := ⟨kd, kb, ros, (S.sort (· ≤ ·)).map G.point, some nm, none, some y, none⟩
  have hkd : kd = 2 := Fin.ext hk2
  have hfits : tA.Fits := by
    refine ⟨?_, numbers_rising hG e.1 S hSsub, fun z hz => ?_, Or.inr (Or.inl ⟨hkd, rfl, rfl, rfl⟩), by simp [tA, hkd]⟩
    · show ros.length = 64; rw [← he2, ht.committees.hashes e hem]; simp [hashOf, Tables.hashed]
    · simp only [tA, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [← hxn, ← hp0.2.1]; exact (stored_on ht he').2
      · rw [hy]; simp [startKeyHash]
  have hparts : decodeParts dd = some tA.parts := by
    rw [hdec]; simp [tA, Asked.parts, version, hkd, hsts]
  have hkey : y = (Tables.of k r d).keyHash e'.rho e'.t := by rw [hy, ← hr', ← hT']; rfl
  refine ⟨tA, x, e.1, e.2.1, taskIn_of_decode hfits hparts, hx, ?_, ?_, ?_, ?_, ?_, fun _ => ?_,
    fun h1 => by simp [tA, hkd] at h1, fun _ => ?_, fun h3 => by simp [tA, hkd] at h3, fun h3 => by simp [tA, hkd] at h3,
    fun h4 => by simp [tA, hkd] at h4⟩
  · simp only [St.committeeBy, St.put, hxr, ← he2]
    rw [show (t.st.committees.find? fun x => decide (x.2.2 = e.2.2)) = some e from he2 ▸ hfe]; rfl
  · simp only [committeeHolds, List.all_eq_true, decide_eq_true_eq]
    intro v hv
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hv
    have hj'' : j' ∈ G.members e.1 := hSsub ((Finset.mem_sort _).1 hj')
    exact ⟨(hG.1 j').1, hN ▸ point_le_card hG hL (ht.committees.laid e hem) j' hj''⟩
  · have h3 : 3 ≤ G.threshold e.1 := by
      rcases (hG.2 e.1).2.2 with h0 | ⟨h1, -⟩
      · exact absurd h0 (hnon.mono (by simpa [Task.parties, Task.committee, hxh.1] using hsub0)).ne_empty
      · exact h1
    have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
    show 2 * ((committeeThreshold e.2.1 - 1) / 2) < ((S.sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; omega
  · have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
    show committeeThreshold e.2.1 ≤ ((S.sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; exact htS'
  · show ros = Tables.hashed (Tables.of k r d) "cohort" [e.2.1]; rw [← he2, ht.committees.hashes e hem]; rfl
  · exact List.mem_map.2 ⟨j, (Finset.mem_sort _).2 hjS, rfl⟩
  · refine ⟨?_, ?_, e', hfe0, by show some y = _; rw [hkey]⟩
    · obtain ⟨h4, h32, h4d, -⟩ : 4 ≤ kb.val ∧ kb.val ≤ 32 ∧ 4 ∣ kb.val ∧ _ := hK
      simp only [batchAttempts, tA, decide_eq_true_eq]; omega
    · obtain ⟨tk, htk, hct⟩ := hcar hkind
      have hS' : ((G.members e.1).filter fun i => G.point i ∈ tA.parties) = S := by
        ext i
        simp only [Finset.mem_filter, tA, List.mem_map]
        constructor
        · rintro ⟨hi, i', hi', hpi⟩
          have hi'' : i' ∈ S := (Finset.mem_sort _).1 hi'
          have := (hG.2 e.1).1.injOn (hSsub hi'') hi hpi
          subst this; exact hi''
        · intro hi; exact ⟨hSsub hi, i, (Finset.mem_sort _).2 hi, rfl⟩
      have hseatsT : ∀ s ∈ tA.parties, ∃ i ∈ G.members e.1, G.point i = s := fun s hs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs; exact ⟨i, hSsub ((Finset.mem_sort _).1 hi), rfl⟩
      have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
      have hokT : (Task.batch ((G.members e.1).filter fun i => G.point i ∈ tA.parties) ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).Ok := by
        rw [hS']
        exact ⟨hSsub, by simpa [Task.parties] using hnon, htS', hK.1, hK.2.1, hK.2.2.1, .inl ⟨rfl, rfl⟩⟩
      have hsmT : ((Task.batch ((G.members e.1).filter fun i => G.point i ∈ tA.parties) ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).partyList ++
          (Task.batch ((G.members e.1).filter fun i => G.point i ∈ tA.parties) ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).receiverList).length +
          2 * (Task.batch ((G.members e.1).filter fun i => G.point i ∈ tA.parties) ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).f + 1 ≤
            Aeneas.Std.Usize.max := by
        rw [hS']
        have h1 := usize_max_big_t1 hw
        have h2 : #S ≤ 128 := (Finset.card_le_card hSsub).trans hcard
        have h3 : G.threshold e.1 ≤ 128 := htS'.trans h2
        simp only [Task.partyList, Task.receiverList, Task.parties, Task.receivers, Task.f, Task.committee, Finset.sort_empty, List.append_nil,
          Finset.length_sort, Setup.f]
        omega
      rw [hpq.carried G (Tables.of k r d) tA e.1 e.2.1 hfits hkd hL hG hw hseatsT hokT hsmT]
      rw [hS']
      simp only [St.batchTask, hdec, Option.bind_some, List.getD_cons_succ, List.getD_cons_zero, St.committeeBy, St.put,
        ← he2] at htk
      rw [show (t.st.committees.find? fun x => decide (x.2.2 = e.2.2)) = some e from he2 ▸ hfe] at htk
      simp only [Option.map_some, Option.mem_def, Option.some.injEq, hkd, List.cons.injEq, and_true,
        show ¬ ((2 : Fin 256) = 4) by decide, if_false] at htk
      subst htk
      exact hct

theorem t1_kind4 (hpq : pq.Sound) (hG : G.Ok) (hw : System.Platform.numBits = 64) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (p : Proc G) (new : Bool) (dd : Bytes) {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (hcar : x.kind = 4 → ∃ tk ∈ (t.st.put h { p with calls := p.calls + 1 }).batchTask dd, CarriedPacked tk)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hjin : j ∈ (task.parties ∪ task.receivers) \ G.corrupt) (hkind : x.kind = 4) :
    T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  obtain ⟨hxk, hxr, hxn, -⟩ := readTask_parts hdec hx
  rcases hcase with ⟨hk1, -⟩ | ⟨_, _, hk2, -⟩ | ⟨slots, wk, y, xr, hk2, hm, hsl, hheld, hsts, hy, htask, -⟩ | ⟨nw, y, xr, ρ', hk3, -⟩
  · omega
  · omega
  swap; · omega
  subst hm htask
  cases new
  swap
  · simp [hx, St.partyFor, hkind] at hj
  rw [hx, Option.bind_some] at hj
  simp only [St.partyFor, hkind, St.put, Bool.false_eq_true, not_false_eq_true, and_true, OfNat.ofNat_ne_one,
    false_and, if_false, or_true, if_true] at hj
  obtain ⟨e0, hfe0, hseat⟩ := Option.map_eq_some_iff.1 hj
  have he0 : e0 ∈ t.st.stored := List.mem_of_find?_eq_some hfe0
  have hp0 : e0.committee = x.committee ∧ e0.called = x.keyShare ∧ e0.host = h := by simpa using List.find?_some hfe0
  rw [ht.wire.committees] at hρ
  obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
  have hem : e ∈ t.st.committees := List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = ros := by simpa using List.find?_some hfe
  subst he1
  have hL : Laid G e.1 e.2.1 := ht.committees.bytes e hem
  set S := (G.members e.1).filter fun i => sts.tail.contains (Fin.ofNat 256 (G.point i)) with hSdef
  obtain ⟨hsub0, hnon, htS, hK⟩ := hok
  have hxh : xr.2.2.1.committee = e.1 ∧ xr.2.1 = nm ∧ (j ∈ S → xr.1 = j) := by
    have := List.find?_some hheld; simp only [decide_eq_true_eq] at this; exact ⟨this.2.1, this.1, this.2.2⟩
  have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
  have hjS : j ∈ S := by simpa [Task.parties, Task.receivers] using (Finset.mem_sdiff.1 hjin).1
  have hcard := card_on_le hG e.1
  have hN : committeeSize e.2.1 = #(G.members e.1) := laid_n hL (by omega)
  have hTt : committeeThreshold e.2.1 = G.threshold e.1 := by
    have : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
    have := Finset.card_le_card hSsub
    exact laid_t hL (by omega)
  obtain ⟨e', he', hs', hc', hr', hT', x', hx', hxh', hh'⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hheld)
  have hx'e : x' = e := by
    have := ht.ledger.committeesOnce
    rw [← ht.committees.world] at this
    have h1 := this (x'.1, x'.2.1) (List.mem_map.2 ⟨x', hx', rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
      (Or.inl (hh'.symm.trans hxh.1))
    simp only [Prod.mk.injEq] at h1
    have h2 : x'.2.2 = e.2.2 := by rw [ht.committees.hashes x' hx', ht.committees.hashes e hem, h1.2]
    exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  rw [hx'e] at hxh'
  have hee : e' = e0 := stored_eq ht he' he0 (by rw [← hs', hxh.2.2 hjS, hseat]) (by rw [← hxh', hp0.1, hxr, ← he2])
  subst hee
  have hlen : (((S.sort (· ≤ ·)).map G.point)).length = #S := by simp
  let tA : Asked := ⟨kd, kb, ros, (S.sort (· ≤ ·)).map G.point, some nm, none, some y, some (slots, wk)⟩
  have hkd : kd = 4 := Fin.ext hk2
  have hfits : tA.Fits := by
    refine ⟨?_, numbers_rising hG e.1 S hSsub, fun z hz => ?_, Or.inr (Or.inr (Or.inr ⟨hkd, rfl, rfl, rfl⟩)), by simp [tA, hkd]⟩
    · show ros.length = 64; rw [← he2, ht.committees.hashes e hem]; simp [hashOf, Tables.hashed]
    · simp only [tA, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [← hxn, ← hp0.2.1]; exact (stored_on ht he').2
      · rw [hy]; simp [startKeyHash]
  have hparts : decodeParts dd = some tA.parts := by
    rw [hdec]; simp [tA, Asked.parts, version, hkd, hsts]
  have hkey : y = (Tables.of k r d).keyHash e'.rho e'.t := by rw [hy, ← hr', ← hT']; rfl
  have hhold : committeeHolds e.2.1 tA.parties = true := by
    simp only [committeeHolds, List.all_eq_true, decide_eq_true_eq]
    intro v hv
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hv
    have hj'' : j' ∈ G.members e.1 := hSsub ((Finset.mem_sort _).1 hj')
    exact ⟨(hG.1 j').1, hN ▸ point_le_card hG hL (ht.committees.laid e hem) j' hj''⟩
  obtain ⟨h4, h32, h4d, hshape⟩ : 4 ≤ kb.val ∧ kb.val ≤ 32 ∧ 4 ∣ kb.val ∧ (slots.val = 0 ∧ wk.val = 0 ∨ 2 ≤ slots.val ∧
      2 * (G.f xr.2.2.1.committee + slots.val - 1) + 1 ≤ #S ∧ G.threshold xr.2.2.1.committee ≤ wk.val ∧ wk.val ≤ #S) := hK
  rw [hxh.1] at hshape
  have hshape := hshape.resolve_left fun z => hsl (Fin.ext z.1)
  refine ⟨tA, x, e.1, e.2.1, taskIn_of_decode hfits hparts, hx, ?_, hhold, ?_, ?_, ?_, fun _ => ?_,
    fun h1 => by simp [tA, hkd] at h1, fun h2 => by simp [tA, hkd] at h2, fun h3 => by simp [tA, hkd] at h3,
    fun h3 => by simp [tA, hkd] at h3, fun _ => ?_⟩
  · simp only [St.committeeBy, St.put, hxr, ← he2]
    rw [show (t.st.committees.find? fun x => decide (x.2.2 = e.2.2)) = some e from he2 ▸ hfe]; rfl
  · have h3 : 3 ≤ G.threshold e.1 := by
      rcases (hG.2 e.1).2.2 with h0 | ⟨h1, -⟩
      · exact absurd h0 (hnon.mono (by simpa [Task.parties, Task.committee, hxh.1] using hsub0)).ne_empty
      · exact h1
    have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
    show 2 * ((committeeThreshold e.2.1 - 1) / 2) < ((S.sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; omega
  · have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
    show committeeThreshold e.2.1 ≤ ((S.sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; exact htS'
  · show ros = Tables.hashed (Tables.of k r d) "cohort" [e.2.1]; rw [← he2, ht.committees.hashes e hem]; rfl
  · exact List.mem_map.2 ⟨j, (Finset.mem_sort _).2 hjS, rfl⟩
  · refine ⟨?_, ?_, e', hfe0, by show some y = _; rw [hkey]⟩
    · have e1 : tA.parties.length = #S := hlen
      have f : G.f e.1 = (G.threshold e.1 - 1) / 2 := rfl
      simp only [framedPacked, hhold, e1, hTt, batchAttempts, packsQ, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      simp only [tA, Option.elim_some, decide_eq_true_eq]
      omega
    · obtain ⟨tk, htk, hct⟩ := hcar hkind
      have hS' : ((G.members e.1).filter fun i => G.point i ∈ tA.parties) = S := by
        ext i
        simp only [Finset.mem_filter, tA, List.mem_map]
        constructor
        · rintro ⟨hi, i', hi', hpi⟩
          have hi'' : i' ∈ S := (Finset.mem_sort _).1 hi'
          have := (hG.2 e.1).1.injOn (hSsub hi'') hi hpi
          subst this; exact hi''
        · intro hi; exact ⟨hSsub hi, i, (Finset.mem_sort _).2 hi, rfl⟩
      have hseatsT : ∀ s ∈ tA.parties, ∃ i ∈ G.members e.1, G.point i = s := fun s hs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs; exact ⟨i, hSsub ((Finset.mem_sort _).1 hi), rfl⟩
      have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
      have hokT : (Task.batch ((G.members e.1).filter fun i => G.point i ∈ tA.parties) ⟨0, 0, e.1, 0, 0⟩
          ⟨tA.attempts.val, slots.val, wk.val⟩ : MoulinMajority.Task G).Ok := by
        rw [hS']
        exact ⟨hSsub, by simpa [Task.parties] using hnon, htS', h4, h32, h4d, .inr hshape⟩
      rw [hpq.carriedPacked G (Tables.of k r d) tA e.1 e.2.1 slots wk hfits hkd rfl hL hG hw hseatsT hsl hokT]
      rw [hS']
      simp only [St.batchTask, hdec, Option.bind_some, List.getD_cons_succ, List.getD_cons_zero, St.committeeBy, St.put,
        ← he2] at htk
      rw [show (t.st.committees.find? fun x => decide (x.2.2 = e.2.2)) = some e from he2 ▸ hfe] at htk
      simp only [Option.map_some, Option.mem_def, Option.some.injEq, hkd, if_true, sizeOf, List.getD_cons_succ,
        List.getD_cons_zero] at htk
      subst htk
      exact hct

theorem lower_start_some {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}
    (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y)) {j : Party G} {dd m : Bytes}
    {b b' : Lower k last} {l l' : List Point} (h : LowerAct k last X (.start j dd) (b, l) (some m) (b', l')) :
    ∃ parts task keys, testsOf X b.1.1 j dd = some (parts, task, keys) ∧ task.Ok ∧ j ∈ (task.parties ∪ task.receivers) \ G.corrupt := by
  obtain ⟨ch, -, pts, hby, -⟩ := lowerAct_by k last X _ b l _ b' l' h
  obtain ⟨e1, -⟩ := lowerBy_wireAt k last X ch hsafe (.start j dd) b 0
  rw [hby] at e1
  exact wireAt_start_some k X (fun n _ p => ch n p) _ _ _ j dd e1.symm

def KeysReached (k : Kit G) (t : Wires G) (task : MoulinMajority.Task G) (j : Party G) : Prop :=
  ∀ i ∈ openTargets task j, k.K.key (committeeKey t i) = true

set_option maxRecDepth 8000 in
theorem t1_kind3 (hpq : pq.Sound) (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes)
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hhost : new = true → k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hjin : j ∈ (task.parties ∪ task.receivers) \ G.corrupt) (hkind : x.kind = 3) :
    T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  obtain ⟨hxk, hxr, hxn, hxnew⟩ := readTask_parts hdec hx
  rcases hcase with ⟨hk1, -⟩ | ⟨y, xr, hk2, -⟩ | ⟨_, _, _, _, hk4, -⟩ | ⟨nw, y, xr, ρ', hk3, hm, hheld, hρ', hkb, hsts, hy, htask, -⟩
  · omega
  · omega
  · omega
  subst hm htask hkb
  have hxnew' : x.new = nw := by rw [hxnew, if_pos hk3]; rfl
  rw [ht.wire.committees] at hρ hρ'
  obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
  have hem : e ∈ t.st.committees := List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = ros := by simpa using List.find?_some hfe
  subst he1
  obtain ⟨e', hfe', he1'⟩ := Option.map_eq_some_iff.1 hρ'
  have hem' : e' ∈ t.st.committees := List.mem_of_find?_eq_some hfe'
  have he2' : e'.2.2 = nw := by simpa using List.find?_some hfe'
  subst he1'
  have hL : Laid G e.1 e.2.1 := ht.committees.bytes e hem
  have hL' : Laid G e'.1 e'.2.1 := ht.committees.bytes e' hem'
  set S := (G.members e.1).filter fun i => sts.tail.contains (Fin.ofNat 256 (G.point i)) with hSdef
  obtain ⟨hsub0, hnon, htS, hK⟩ := hok
  have hxh : xr.2.2.1.committee = e.1 ∧ xr.2.1 = nm ∧ (j ∈ S → xr.1 = j) := by
    have := List.find?_some hheld; simp only [decide_eq_true_eq] at this; exact ⟨this.2.1, this.1, this.2.2⟩
  obtain ⟨hne', hcls, hnon'⟩ : e'.1 ≠ e.1 ∧ G.params e'.1 = G.params e.1 ∧ (G.members e'.1).Nonempty := by
    simpa [Task.committee, hxh.1] using hK
  have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
  have hnonS : S.Nonempty := by simpa [Task.parties] using hnon
  have hne : (G.members e.1).Nonempty := hnonS.mono hSsub
  obtain ⟨-, hTt, hNr, hC⟩ := Laid.fits hL hG hne
  obtain ⟨-, hTt', -, hC'⟩ := Laid.fits hL' hG hnon'
  have hlen : (((S.sort (· ≤ ·)).map G.point)).length = #S := by simp
  have hkd : kd = 3 := Fin.ext hk3
  obtain ⟨e'', he'', -, hc'', -, -, -⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hheld)
  have hnm64 : nm.length = 64 := by rw [← hxh.2.1, hc'']; exact (stored_on ht he'').2
  have hnw64 : nw.length = 64 := by rw [← he2', ht.committees.hashes e' hem']; simp [hashOf, Tables.hashed]
  let tA : Asked := ⟨kd, 0, ros, (S.sort (· ≤ ·)).map G.point, some nm, some nw, some y, none⟩
  have hfits : tA.Fits := by
    refine ⟨?_, numbers_rising hG e.1 S hSsub, fun z hz => ?_, Or.inr (Or.inr (Or.inl ⟨hkd, rfl, rfl, rfl⟩)), by simp [tA, hkd]⟩
    · show ros.length = 64; rw [← he2, ht.committees.hashes e hem]; simp [hashOf, Tables.hashed]
    · simp only [tA, Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hnm64
      · exact hnw64
      · rw [hy]; simp [startKeyHash]
  have hparts : decodeParts dd = some tA.parts := by
    rw [hdec]; simp [tA, Asked.parts, version, hkd, widened, hsts, hlen]
  have htS' : G.threshold e.1 ≤ #S := by simpa [Task.parties, Task.committee, hxh.1] using htS
  have h3 : 3 ≤ G.threshold e.1 := by
    rcases (hG.2 e.1).2.2 with h0 | ⟨h1, -⟩
    · exact absurd h0 hne.ne_empty
    · exact h1
  have hold : new = false → ∃ e0 ∈ t.st.stored,
      (t.st.stored.find? fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e0 ∧ e0.party = j ∧
        e0.committee = ros ∧ e0.called = nm ∧ e0.host = h ∧ j ∈ S := by
    intro hnew
    subst hnew
    have hj' := hj
    rw [hx, Option.bind_some] at hj'
    simp only [St.partyFor, hkind, St.put] at hj'
    simp only [show ¬ ((3 : ℕ) = 1 ∧ ¬ false = true) from by decide, if_false,
      show ((3 : ℕ) = 2 ∨ (3 : ℕ) = 3 ∨ (3 : ℕ) = 4) ∧ ¬ false = true from by decide, if_true] at hj'
    obtain ⟨e0, hfe0, hseat⟩ := Option.map_eq_some_iff.1 hj'
    have he0 : e0 ∈ t.st.stored := List.mem_of_find?_eq_some hfe0
    have hp0 : e0.committee = x.committee ∧ e0.called = x.keyShare ∧ e0.host = h := by simpa using List.find?_some hfe0
    obtain ⟨x0, hx0, hx01, hx02⟩ := stored_home ht he0
    have hx0e : x0 = e := ht.committees.inj x0 hx0 e hem (by rw [hx02, hp0.1, hxr, ← he2])
    subst hx0e
    have hjh : G.committee j = x0.1 := by rw [← hseat, hx01]
    have hjS : j ∈ S := by
      have hj2 := (Finset.mem_sdiff.1 hjin).1
      simp only [Task.parties, Task.receivers, Finset.mem_union] at hj2
      rcases hj2 with h1 | h1
      · exact h1
      · exfalso; apply hne'; have : G.committee j = e'.1 := by simpa [Setup.members] using h1
        rw [← this, hjh]
    exact ⟨e0, he0, hfe0, hseat, hp0.1.trans hxr, hp0.2.1.trans hxn, hp0.2.2, hjS⟩
  refine ⟨tA, x, e.1, e.2.1, taskIn_of_decode hfits hparts, hx, ?_, ?_, ?_, ?_, ?_, fun hnew => ?_,
    fun h1 => by simp [tA, hkd] at h1, fun h2 => by simp [tA, hkd] at h2, fun _ hnew => ?_, fun _ hnew => ?_,
    fun h4 => by simp [tA, hkd] at h4⟩
  · simp only [St.committeeBy, St.put, hxr, ← he2]
    rw [show (t.st.committees.find? fun x => decide (x.2.2 = e.2.2)) = some e from he2 ▸ hfe]; rfl
  · simp only [committeeHolds, List.all_eq_true, decide_eq_true_eq]
    intro v hv
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hv
    have hj'' : j' ∈ G.members e.1 := hSsub ((Finset.mem_sort _).1 hj')
    exact ⟨(hG.1 j').1, hNr ▸ point_le_card hG hL (ht.committees.laid e hem) j' hj''⟩
  · show 2 * ((committeeThreshold e.2.1 - 1) / 2) < ((S.sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; omega
  · show committeeThreshold e.2.1 ≤ ((S.sort (· ≤ ·)).map G.point).length
    rw [hTt, hlen]; exact htS'
  · show ros = Tables.hashed (Tables.of k r d) "cohort" [e.2.1]; rw [← he2, ht.committees.hashes e hem]; rfl
  · obtain ⟨e0, -, -, -, -, -, -, hjS⟩ := hold hnew
    exact List.mem_map.2 ⟨j, (Finset.mem_sort _).2 hjS, rfl⟩
  ·
    obtain ⟨e0, he0, hfe0, hseat, hh0, hc0, hho, hjS⟩ := hold hnew
    obtain ⟨hg, hap, hrr, hkh⟩ := (startNeeds_iff k hdec g rr).1 hN
    have hjh : G.committee j = e.1 := by simpa [Setup.members] using hSsub hjS
    have hjoins : ¬ (¬ (kd = 2 ∨ kd = 4) ∧ (G.committee j, nw) ∈ t.held.committees) := by
      rintro ⟨-, hin⟩
      rw [ht.committees.duty] at hin
      obtain ⟨x1, hx1, ex1⟩ := List.mem_map.1 hin
      have ha : x1 = e' := ht.committees.inj x1 hx1 e' hem' (by rw [(Prod.mk.inj ex1).2, he2'])
      subst ha
      exact hne' ((Prod.mk.inj ex1).1.trans hjh)
    have hmh : (if kd = 3 then [nw, y].headD [] else ros) = nw := by rw [if_pos hkd]; rfl
    rw [hmh] at hg hrr
    rw [if_neg (by simpa using hjoins)] at hrr
    obtain ⟨gr, hgr, hapart⟩ := hap.resolve_left (by rw [hkd]; decide)
    rw [hg, if_neg (by rw [hkd]; decide)] at hgr
    have hgrm : gr ∈ t.held.grants := List.mem_of_find?_eq_some (Option.mem_def.1 hgr)
    have hgrp : gr.host = k.host j ∧ gr.joins = decide (¬ (kd = 2 ∨ kd = 4) ∧ (G.committee j, nw) ∈ t.held.committees) ∧ gr.r.name = nm ∧
        gr.new = nw := by simpa using List.find?_some (Option.mem_def.1 hgr)
    have hgj : gr.joins = false := by rw [hgrp.2.1]; simpa using hjoins
    obtain ⟨hrro, hrrn, -⟩ := hkh (by rw [hkd]; decide)
    obtain ⟨yd, hyd, hyh, hyr⟩ := ht.grantFacts.own gr hgrm hgj (by rw [hgrp.2.2.1]; intro h0; rw [h0] at hnm64; simp at hnm64)
    obtain ⟨jr, hjr⟩ : ∃ jr, ((Hosts.read k t.held (k.host j) ros).filter (·.1 = j)) = some (jr, rr) := by
      cases hrd : (Hosts.read k t.held (k.host j) ros).filter (·.1 = j) with
      | none => rw [hrd] at hrr; cases hrr
      | some v => rw [hrd] at hrr; exact ⟨v.1, by rw [Option.some_inj.1 hrr]⟩
    have hrd := Option.filter_eq_some_iff.1 hjr
    have hrdm : (jr, rr) ∈ t.held.disk := List.mem_of_find?_eq_some hrd.1
    have hrdp : k.host jr = k.host j ∧ rr.committee = ros := by simpa using List.find?_some hrd.1
    have hgrr : gr.r = rr := by
      have := ht.grantFacts.names yd hyd (jr, rr) hrdm (by rw [hyh, hgrp.1, hrdp.1]) (by rw [hyr, hgrp.2.2.1, hrrn])
      rw [← hyr, this]
    obtain ⟨e'', he'', hs'', hc''', hr'', hT'', x'', hx'', hxh'', hh''⟩ := ht.wire.recsOf xr (List.mem_of_find?_eq_some hheld)
    have hx''e : x'' = e := by
      have := ht.ledger.committeesOnce
      rw [← ht.committees.world] at this
      have h1 := this (x''.1, x''.2.1) (List.mem_map.2 ⟨x'', hx'', rfl⟩) (e.1, e.2.1) (List.mem_map.2 ⟨e, hem, rfl⟩)
        (Or.inl (hh''.symm.trans hxh.1))
      simp only [Prod.mk.injEq] at h1
      have h2 : x''.2.2 = e.2.2 := by rw [ht.committees.hashes x'' hx'', ht.committees.hashes e hem, h1.2]
      exact Prod.ext h1.1 (Prod.ext h1.2 h2)
    rw [hx''e] at hxh''
    have hee : e'' = e0 := stored_eq ht he'' he0 (by rw [← hs'', hxh.2.2 hjS, hseat]) (by rw [← hxh'', hh0, he2])
    subst hee
    refine ⟨e'', e'.1, e'.2.1, hfe0, ?_, ?_⟩
    · simp only [St.committeeBy, St.put, hxnew', ← he2']
      rw [show (t.st.committees.find? fun x => decide (x.2.2 = e'.2.2)) = some e' from he2' ▸ hfe']; rfl
    · have hap' := ht.grantBytes.rises gr hgrm (by rw [hgrp.2.2.1]; intro h0; rw [h0] at hnm64; simp at hnm64) e hem e' hem'
        (by rw [hgrr, hrdp.2, he2]) (by rw [hgrp.2.2.2, he2'])
      have htit := ht.titles gr hgrm (by rw [hgrp.2.2.1]; intro h0; rw [h0] at hnm64; simp at hnm64) e hem e' hem'
        (by rw [hgrr, hrdp.2, he2]) (by rw [hgrp.2.2.2, he2'])
      simp only [inOrder, decide_eq_true_eq]
      refine ⟨hap', htit, rfl, ?_⟩
      show some y = some _
      rw [hy, ← hr'', ← hT'']; rfl
  ·
    subst hnew
    have hjh := hhost rfl
    obtain ⟨hg, hap, hrr, hkh⟩ := (startNeeds_iff k hdec g rr).1 hN
    have hmh : (if kd = 3 then [nw, y].headD [] else ros) = nw := by rw [if_pos hkd]; rfl
    rw [hmh] at hg hrr
    have hj' := hj
    rw [hx, Option.bind_some] at hj'
    simp only [St.partyFor, hkind, St.put, hxnew'] at hj'
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)] at hj'
    have hrb : (t.st.committees.find? fun x => decide (x.2.2 = nw)) = some e' := he2' ▸ hfe'
    simp only [St.committeeBy, hrb, Option.map_some, Option.bind_some] at hj'
    obtain ⟨sp, hsp, hsj⟩ := Option.bind_eq_some_iff.1 hj'
    obtain ⟨hjhome, hjpt⟩ := partyAt_point hsj
    have happ' : 0 < (p.joining.lookup (nm, nw)).elim 0 (·.1) := by
      have := happ; simp only [Proc.Approves, hkind, if_true, if_neg (by decide : ¬ (3 : ℕ) = 1),
        if_neg (by decide : ¬ (3 : ℕ) = 2)] at this
      rw [← hxn, ← hxnew']; exact this
    obtain ⟨eJ, hJ⟩ : ∃ eJ, p.joining.lookup (nm, nw) = some eJ := by
      cases hl : p.joining.lookup (nm, nw) with
      | none => rw [hl] at happ'; simp at happ'
      | some eJ => exact ⟨eJ, rfl⟩
    obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
    obtain ⟨hcnt, hmj⟩ := hpt.mem.joining nm nw hnm64 hnw64
    obtain ⟨jq, nn, hjq⟩ : ∃ jq nn, q.party.approvals.new (digOf nm, digOf nw) = some (jq, nn) := by
      cases hq2 : q.party.approvals.new (digOf nm, digOf nw) with
      | none => rw [hq2, hJ] at hcnt; simp at hcnt; rw [hJ] at happ'; simp at happ'; omega
      | some v => exact ⟨v.1, v.2, rfl⟩
    obtain ⟨-, eJ', hJ', hroJ, -, hkeyJ⟩ := hmj jq nn hjq
    rw [hJ] at hJ'
    have hJe : eJ' = eJ := (Option.some_inj.1 hJ').symm
    subst hJe
    have hjoins : ¬ (kd = 2 ∨ kd = 4) ∧ (G.committee j, nw) ∈ t.held.committees := by
      refine ⟨by rw [hkd]; decide, ?_⟩
      rw [ht.committees.duty]; exact List.mem_map.2 ⟨e', hem', by rw [hjhome, he2']⟩
    rw [if_pos (by simpa using hjoins)] at hrr
    obtain ⟨gr, hgr, hgrr⟩ : ∃ gr, g = some gr ∧ gr.r = rr := by
      cases hgg : g with
      | none => rw [hgg] at hrr; cases hrr
      | some gr => rw [hgg] at hrr; exact ⟨gr, rfl, (Option.some_inj.1 hrr).symm⟩
    rw [hgr, if_neg (by rw [hkd]; decide)] at hg
    have hgrm : gr ∈ t.held.grants := List.mem_of_find?_eq_some hg.symm
    have hgrp : gr.host = k.host j ∧ gr.joins = decide (¬ (kd = 2 ∨ kd = 4) ∧ (G.committee j, nw) ∈ t.held.committees) ∧ gr.r.name = nm ∧
        gr.new = nw := by simpa using List.find?_some hg.symm
    obtain ⟨hrro, hrrn, hrrk⟩ := hkh (by rw [hkd]; decide)
    have hmarks : Marks h true (digOf nm, digOf nw) gr :=
      ⟨hgrp.1.trans hjh, by rw [hgrp.2.1]; simpa using hjoins, by rw [hgrp.2.2.1]; exact (ofFn_fix 64 nm hnm64).symm,
        by rw [hgrp.2.2.2]; exact (ofFn_fix 64 nw hnw64).symm⟩
    obtain ⟨nG, -, hGA⟩ := hpt.grants
    obtain ⟨hNo, zz, hzk, hzh⟩ := hGA.file (digOf nm, digOf nw) gr hgrm hmarks (jq, nn) (by rw [hjq]; rfl)
    have hro : eJ'.2.1 = ros := by
      rw [hroJ, ← hrro, ← hgrr, ← hNo]; rfl
    refine ⟨⟨eJ', by rw [hxn, hxnew']; exact hJ, by rw [hro, hxr]⟩, e'.1, e'.2.1, ?_, ?_⟩
    · simp only [St.committeeBy, St.put, hxnew', hrb]; rfl
    · have hnm0 : gr.r.name ≠ [] := by rw [hgrp.2.2.1]; intro h0; rw [h0] at hnm64; simp at hnm64
      obtain ⟨ga, hga, hgap⟩ := hap.resolve_left (by rw [hkd]; decide)
      rw [hgr] at hga; have hgag : ga = gr := (Option.some_inj.1 hga).symm; subst hgag
      have hap' := ht.grantBytes.rises ga hgrm hnm0 e hem e' hem' (by rw [hgrr, hrro, he2]) (by rw [hgrp.2.2.2, he2'])
      have htit := ht.titles ga hgrm hnm0 e hem e' hem' (by rw [hgrr, hrro, he2]) (by rw [hgrp.2.2.2, he2'])
      have hzJ : (zz.rho, zz.t) = (eJ'.2.2.rho, eJ'.2.2.t) := by
        have := keyOf_eq zz.rho zz.t
        rw [show List.ofFn zz.rho ++ packT zz.t = jq.key from hzk, hkeyJ] at this
        exact (Option.some_inj.1 this).symm
      simp only [inOrder, decide_eq_true_eq]
      refine ⟨hap', htit, rfl, ?_⟩
      show some y = some _
      have hyk : y = (Tables.of k r d).keyHash rr.rho rr.t := by simpa using hrrk
      simp only [Proc.keyFor, if_true, hxn, hxnew', hJ, Option.elim]
      rw [hyk, ← hgrr, ← hzh, (Prod.mk.inj hzJ).1, (Prod.mk.inj hzJ).2]

theorem readTask_kind {dd : Bytes} {x : TaskOf} (hx : readTask dd = some x) : x.kind = 1 ∨ x.kind = 2 ∨ x.kind = 3 ∨ x.kind = 4 := by
  unfold readTask at hx
  simp only [Option.bind_eq_some_iff] at hx
  obtain ⟨ps, -, hps⟩ := hx
  split at hps
  · split_ifs at hps with hk hk3 <;> (obtain rfl := Option.some_inj.1 hps.symm; exact hk)
  · cases hps

theorem newParty_host (hk : ∀ i, k.host (k.host i) = k.host i) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (hh : k.host h = h) (p : Proc G)
    (dd : Bytes) {j : Party G}
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } true) = some j) :
    k.host j = h := by
  obtain ⟨x, hx, hj'⟩ := Option.bind_eq_some_iff.1 hj
  simp only [St.partyFor, St.put] at hj'
  split_ifs at hj' with h1 h2 h3
  · exact absurd h1.2 (by simp)
  · exact absurd h2.2 (by simp)
  · obtain ⟨⟨ρ', d'⟩, hrb, hj2⟩ := Option.bind_eq_some_iff.1 hj'
    obtain ⟨sp, hsp, hsj⟩ := Option.bind_eq_some_iff.1 hj2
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
      refine ⟨k.host j, h, hk j, hh, hne, ?_⟩
      rw [ht.pk.2.2, ht.pk.2.2, ← ht.pk.1]
      exact hpk

theorem t1_accept (hpq : pq.Sound) (hG : G.Ok) (hw : System.Platform.numBits = 64) (hsafe : ∀ (s : Safe G) (y : SecretCall G), SixtyUniform (s.answer k true y))
    (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (hdead : p.dead = false)
    (new : Bool) (dd : Bytes) (c : ℕ) (u : Fin 3 → Sixty) {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hhost : new = true → k.host j = h)
    (hcar : (t.st.put h { p with calls := p.calls + 1 }).Capped dd x)
    {z1 z2 : Hosts G × Lower k last × List Point} {yh} {m : Bytes}
    (hh : GateRun k last (Tables.of k r d) (.inl (.inr (.hedge p.hedge c))) (t.held, feedBelow t u, []) yh z1)
    (hs : GateRun k last (Tables.of k r d) (.inl (.inr (.start j dd))) z1 (some m) z2) :
    T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j := by
  obtain ⟨d1, b1, l1⟩ := z1
  obtain ⟨d2, b2, l2⟩ := z2
  obtain ⟨rfl, rfl, rfl⟩ := gateRun_hedged hh
  have hpost := starting_post k last (Tables.of k r d) j dd t.held _ _ (some m) d2 b2 l2 hs
  rcases hpost with ⟨-, hy, -⟩ | ⟨-, -, -, -, -, hy, -⟩ | ⟨g, rr, hN, qpts, m', hact, -, -⟩
  · cases hy
  · cases hy
  obtain ⟨parts, task, keys, hT, hok, hjin⟩ := lower_start_some hsafe hact
  rcases readTask_kind hx with hk | hk | hk | hk
  · exact t1_kind1 k N fin out last pq r hG d n hist w t ht h p new dd hx hj hT hok hjin hk
  · exact t1_kind2 k N fin out last pq r hpq hG hw d n hist w t ht h p new dd hx hj hcar.1 hT hok hjin hk
  · exact t1_kind3 k N fin out last pq r hpq hG d n hist w t ht h q p hq hp new dd hx hj happ hhost hN hT hok hjin hk
  · exact t1_kind4 k N fin out last pq r hpq hG hw d n hist w t ht h p new dd hx hj hcar.2.1 hT hok hjin hk

theorem partyTie_moved_t1 {X : Tables} {D B' : Type} {s : St G} {h : Party G} {p p' : Proc G} {q q' : PartyQ D B' ApprovalsQ}
    (hm : PartyTie X s h p q) (s' : St G) (hs : s'.committees = s.committees ∧ s'.stored = s.stored ∧ s'.pk = s.pk)
    (hr : q'.committee = q.committee ∧ p'.committee = p.committee) (hd : q'.host.sound = q.host.sound ∧ p'.dead = p.dead)
    (he : q'.host.seed = q.host.seed) (hf : q'.host.files = q.host.files) (hk : q'.keyGens = p'.keygens)
    (ha : q'.approvals = q.approvals ∧ p'.resharing = p.resharing ∧ p'.joining = p.joining) : PartyTie X s' h p' q' := by
  have hby : ∀ y, s'.committeeBy y = s.committeeBy y := fun y => by simp only [St.committeeBy, hs.1]
  have hek : q'.host.ek X = q.host.ek X := by simp only [Host.ek, he]
  have hrec : ∀ y nm, q'.keyShareOf X y nm = q.keyShareOf X y nm := fun y nm => by
    simp only [PartyQ.keyShareOf, PartyQ.partyIn, hf, hek]
  obtain ⟨r1, d1, o1, -, hh, hj, rc, ro, hm1, la⟩ := hm
  refine ⟨hr.1.trans (r1.trans hr.2.symm), by rw [hd.2, d1, hd.1], by rw [hek, o1, hs.2.2], hk, fun nm y l1 l2 => ?_,
    fun nm y l1 l2 => ?_, fun y nm l1 l2 => ?_, fun y nm r' b hl e => ?_, ?_, fun y ρ d e => ?_⟩
  · rw [ha.1, ha.2.1]; obtain ⟨a, b⟩ := hh nm y l1 l2; exact ⟨a, fun d n e => by rw [hby]; exact b d n e⟩
  · rw [ha.1, ha.2.2]; obtain ⟨a, b⟩ := hj nm y l1 l2
    refine ⟨a, fun jq n e => ?_⟩
    obtain ⟨c1, c2⟩ := b jq n e
    refine ⟨fun ρ d' e' => c1 ρ d' (by rw [← hby]; exact e'), ?_⟩
    obtain ⟨e0, x1, x2, x3, x4⟩ := c2
    exact ⟨e0, x1, x2, fun ρ d' e' => x3 ρ d' (by rw [← hby]; exact e'), x4⟩
  · rw [hrec, hs.2.1]; exact rc y nm l1 l2
  · rw [hrec] at e; rw [hby]; exact ro y nm r' b hl e
  · rw [hby, hr.1]; exact hm1
  · rw [hby] at e; exact la y ρ d e

theorem admit_rest {D B' : Type} (rd : AdmitReads) (X : Tables) {s : St G} {h : Party G} {p : Proc G}
    {q : PartyQ D B' ApprovalsQ} (hT : PartyTie X s h p q) (dd : Bytes) (new : Bool) {t : Asked} {place : ℕ} {need : NeedQ}
    (ht : taskIn dd = some t) (ha : q.admitAny rd X dd t new = some (place, need, true))
    (hroster : ∃ ρ r, s.committeeBy t.committee = some (ρ, r))
    (hnew : ∀ nw, t.new = some nw → ∃ ρ d', s.committeeBy nw = some (ρ, d'))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x) (hj : (readTask dd).bind (s.partyFor h p new) = some j)
    (hpl : new = false → t.parties.getD place 0 = G.point j) :
    T1Rest rd X s h p new dd j := by
  have fits := (taskIn_eq_some.1 ht).1
  have hx0 := readTask_of_taskIn ht
  rw [hx0] at hx; cases hx
  by_cases h4 : t.kind = 4
  · rw [PartyQ.admitAny, if_pos ((packedTask_iff ht).2 h4)] at ha
    obtain ⟨rfl, nm, r0, b, hnm, hrec, -, hi, hfr, hkey, hcar, hTl, hhash⟩ := admitPacked_iff.1 ha
    obtain ⟨ρ, hρ⟩ := hT.committees t.committee nm r0 b fits.committee hrec
    have hm := hT.keyShares t.committee nm fits.committee (fits.long nm (by simp [hnm]))
    rw [hrec] at hm
    simp only [Option.map_some] at hm
    obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.1 hm.symm
    simp only [Prod.mk.injEq] at hee
    have fr := hfr
    simp only [framedPacked, Bool.and_eq_true, decide_eq_true_eq] at fr
    have no {c : Fin 256} (hc : c ≠ 4) {P : Prop} : t.kind = c → P := fun u => absurd (u.symm.trans h4) hc
    refine ⟨t, _, ρ, r0.committee, ht, hx0, hρ, fr.1.1, fr.2, hTl, hhash, fun _ => ?_, no (by decide), no (by decide),
      no (by decide), no (by decide), fun _ => ⟨hfr, hcar, e, by simpa [hnm] using he, by rw [hkey, hee.2.1, hee.2.2]⟩⟩
    rw [← hpl rfl]
    obtain ⟨hlt, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  rw [PartyQ.admitAny, if_neg fun e => h4 ((packedTask_iff ht).1 e)] at ha
  simp only [PartyQ.admit, Option.bind_eq_some_iff] at ha
  obtain ⟨need', hn, ⟨roster, seat, fits'⟩, hsf, place', hpl', hif⟩ := ha
  split_ifs at hif with hfr
  simp only [Option.some.injEq, Prod.mk.injEq] at hif
  obtain ⟨rfl, rfl, hp⟩ := hif
  simp only [PartyQ.passes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hfits, hcar⟩, hTl⟩, hhash⟩, happ⟩ := hp
  simp only [framed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨⟨hholds, hbt⟩, h2f⟩ := hfr
  have hby : ∀ ρ' r', s.committeeBy t.committee = some (ρ', r') → r' = roster → s.committeeBy t.committee = some (ρ', roster) :=
    fun ρ' r' e er => by rw [e, er]
  have hmem : new = false → G.point j ∈ t.parties := fun hn0 => by
    have hpl2 : t.parties.findIdx? (· = seat) = some place' := by simpa [placeIn, hn0] using hpl'
    rw [← hpl hn0, findIdx_getD hpl2]
    by_contra hc
    have hnone : t.parties.findIdx? (· = seat) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro y hy
      simp only [decide_eq_false_iff_not]
      rintro rfl; exact hc hy
    rw [hnone] at hpl2; cases hpl2
  rcases fits.kind with ⟨hk, hr, hnw, hkey⟩ | ⟨hk, hr, hnw, hkey⟩ | ⟨hk, hr, hnw, hkey⟩ | ⟨hk, -⟩
  rotate_left 3
  · exact absurd hk h4
  · have hkv : t.kind.val = 1 := by rw [hk]; rfl
    cases new
    · simp only [PartyQ.needOf, hkv, Option.some.injEq] at hn
      subst hn
      simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq] at hsf
      obtain ⟨seat', hseat, rfl, rfl, rfl⟩ := hsf
      obtain ⟨ρ, hρ⟩ := hT.home
      refine ⟨t, _, ρ, q.committee, ht, hx0, by show s.committeeBy t.committee = _; rw [hhash]; exact hρ, hholds, h2f, hTl, hhash,
        hmem, fun _ => of_decide_eq_true (Bool.and_eq_true_iff.1 hfits).1, fun h2 => by rw [hk] at h2; exact absurd h2 (by decide),
        fun h3 => by rw [hk] at h3; exact absurd h3 (by decide), fun h3 => by rw [hk] at h3; exact absurd h3 (by decide),
        fun u => absurd u h4⟩
    · simp [PartyQ.needOf, hkv] at hn
  · have hkv : t.kind.val = 2 := by rw [hk]; rfl
    cases new
    · simp only [PartyQ.needOf, hkv, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hn
      obtain ⟨⟨r0, b⟩, ⟨nm, hnm, hrec⟩, rfl⟩ := hn
      simp only [PartyQ.partyFits, Option.some.injEq, Prod.mk.injEq] at hsf
      obtain ⟨rfl, rfl, rfl⟩ := hsf
      obtain ⟨ρ, hρ⟩ := hT.committees t.committee nm r0 b fits.committee hrec
      have hm := hT.keyShares t.committee nm fits.committee (fits.long nm (by simp [hnm]))
      rw [hrec] at hm
      simp only [Option.map_some] at hm
      obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.1 hm.symm
      simp only [Prod.mk.injEq] at hee
      refine ⟨t, _, ρ, r0.committee, ht, hx0, hρ, hholds, h2f, hTl, hhash, hmem,
        fun h1 => by rw [hk] at h1; exact absurd h1 (by decide), fun _ => ⟨?_, ?_, e, ?_, ?_⟩,
        fun h3 => by rw [hk] at h3; exact absurd h3 (by decide), fun h3 => by rw [hk] at h3; exact absurd h3 (by decide),
        fun u => absurd u h4⟩
      · rcases hbt with h0 | h0
        · simp [hk] at h0
        · exact h0
      · rcases hcar with h0 | h0
        · simp [hk] at h0
        · exact h0
      · simpa [hnm] using he
      · have := hfits; simp only [decide_eq_true_eq] at this; rw [this, hee.2.1, hee.2.2]
    · simp [PartyQ.needOf, hkv] at hn
  · have hkv : t.kind.val = 3 := by rw [hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr
    obtain ⟨nw, hnw'⟩ := Option.isSome_iff_exists.1 hnw
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw'])
    have hpair : ApprovalsQ.pairOf t = some (digOf nm, digOf nw) := by simp [ApprovalsQ.pairOf, hnm, hnw']
    cases new
    · simp only [PartyQ.needOf, hkv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
      obtain ⟨⟨r0, b⟩, ⟨nm', hnm', hrec⟩, nr, hnr, rfl⟩ := hn
      rw [hnm, Option.some.injEq] at hnm'
      subst hnm'
      simp only [PartyQ.partyFits, Option.some.injEq, Prod.mk.injEq] at hsf
      obtain ⟨rfl, rfl, rfl⟩ := hsf
      obtain ⟨ρ, hρ⟩ := hT.committees t.committee nm r0 b fits.committee hrec
      have hm := hT.keyShares t.committee nm fits.committee lnm
      rw [hrec] at hm
      simp only [Option.map_some] at hm
      obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.1 hm.symm
      simp only [Prod.mk.injEq] at hee
      simp only [ApprovalsQ.resharedTo, hpair, Option.bind_some, Option.map_eq_some_iff] at hnr
      obtain ⟨⟨nr', n⟩, hold, rfl⟩ := hnr
      obtain ⟨ρ', d', hρ'⟩ := hnew nw hnw'
      have hd' : d' = nr' := (hT.resharing nm nw lnm lnw).2 nr' n hold ρ' d' hρ'
      subst hd'
      refine ⟨t, _, ρ, r0.committee, ht, hx0, hρ, hholds, h2f, hTl, hhash, hmem,
        fun h1 => by rw [hk] at h1; exact absurd h1 (by decide), fun h2 => by rw [hk] at h2; exact absurd h2 (by decide),
        fun _ _ => ⟨e, ρ', d', by simpa [hnm] using he, by simpa [hnw', hkv] using hρ', ?_⟩, (fun _ h0 => by cases h0), fun u => absurd u h4⟩
      rw [hee.2.1, hee.2.2]; exact (Bool.and_eq_true_iff.1 hfits).2
    · simp only [PartyQ.needOf, hkv, Option.map_eq_some_iff] at hn
      obtain ⟨jq, hjq, rfl⟩ := hn
      simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq] at hsf
      obtain ⟨seat', hseat, rfl, rfl, rfl⟩ := hsf
      simp only [ApprovalsQ.joined, hpair, Option.bind_some, Option.map_eq_some_iff] at hjq
      obtain ⟨⟨jq', n⟩, hjn, rfl⟩ := hjq
      obtain ⟨hjnew, e, hle, he1, hjold, hkey'⟩ := (hT.joining nm nw lnm lnw).2 jq' n hjn
      obtain ⟨ρ0, r0, hr0⟩ := hroster
      have hr0' : r0 = jq'.old := hjold ρ0 r0 (by rw [he1, ← hhash]; exact hr0)
      subst hr0'
      obtain ⟨ρ', d', hρ'⟩ := hnew nw hnw'
      have hd' : d' = jq'.new := hjnew ρ' d' hρ'
      subst hd'
      refine ⟨t, _, ρ0, jq'.old, ht, hx0, hr0, hholds, h2f, hTl, hhash, (fun h0 => by cases h0),
        (fun h1 => by rw [hk] at h1; exact absurd h1 (by decide)), (fun h2 => by rw [hk] at h2; exact absurd h2 (by decide)),
        (fun _ h0 => by cases h0), fun _ _ => ⟨⟨e, ?_, ?_⟩, ρ', jq'.new, by simpa [hnw', hkv] using hρ', ?_⟩, fun u => absurd u h4⟩
      · simpa [hnm, hnw', hkv] using hle
      · rw [he1, ← hhash]
      simp only [Proc.keyFor, if_true, hnm, hnw', hkv, Option.getD_some, if_true]
      rw [show (p.joining.lookup (nm, nw)) = some e from hle]
      simp only [Option.elim]
      rw [hkey'] at hfits
      exact (Bool.and_eq_true_iff.1 hfits).1

theorem t1_admit_forward (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h) {tk : Asked} {place : ℕ} {need : NeedQ}
    (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    (hnewr : new = true → ∀ nw, tk.new = some nw → ∃ ρ d', t.st.committeeBy nw = some (ρ, d')) :
    ∃ x j, readTask dd = some x ∧
      (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j ∧
      ({ p with calls := p.calls + 1 } : Proc G).Approves new x ∧ (new = false → tk.parties.getD place 0 = G.point j) := by
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hmt : PartyTie (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 }
      { q.party with host := q.party.host.enter box } :=
    partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hbox.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  exact admit_forwards (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new htk hadm hnewr

theorem admit_committees (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (p : Proc G) (new : Bool) (dd : Bytes) (hpass : w.Passes k N h (if new then .join dd else .start dd)) {tk : Asked}
    (htk : taskIn dd = some tk) :
    (∃ ρ rb, (t.st.put h { p with calls := p.calls + 1 }).committeeBy tk.committee = some (ρ, rb)) ∧
      ∀ nw, tk.new = some nw → ∃ ρ d', (t.st.put h { p with calls := p.calls + 1 }).committeeBy nw = some (ρ, d') := by
  have hA : ∃ pp ∈ decodeParts dd, w.Holds (pp.getD 3 []) ∧ (pp.getD 1 [] = [3] → w.Holds (pp.getD 6 [])) := by
    have := hpass.2.2.2.2.2.1
    cases new <;> (obtain ⟨pp, a, b⟩ := this; exact ⟨pp, a, by tauto, by tauto⟩)
  obtain ⟨pp, hpp, h3, h6⟩ := hA
  rw [taskIn_decode htk] at hpp
  obtain rfl := Option.some_inj.1 hpp
  have hold : ∀ y, w.Holds y → ∃ ρ d', (t.st.put h { p with calls := p.calls + 1 }).committeeBy y = some (ρ, d') := by
    rintro y ⟨x, hx, e⟩
    obtain ⟨hw, hh, -⟩ := ht.committees
    rw [← hw] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    have hx2 : x'.2.2 = y := by rw [hh x' hx']; exact e
    obtain ⟨z, hz⟩ : ∃ z, (t.st.committees.find? fun x => decide (x.2.2 = y)) = some z :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x', hx', by simp [hx2]⟩)
    exact ⟨z.1, z.2.1, by simp only [St.committeeBy, St.put]; rw [hz]; rfl⟩
  have fits := (taskIn_eq_some.1 htk).1
  refine ⟨hold _ (by simpa [Asked.parts] using h3), fun nw hnw => hold _ ?_⟩
  have hk3 : tk.kind = 3 := by
    rcases fits.kind with ⟨-, -, h0, -⟩ | ⟨-, -, h0, -⟩ | ⟨h3', -⟩ | ⟨-, -, h0, -⟩
    · rw [h0] at hnw; cases hnw
    · rw [h0] at hnw; cases hnw
    · exact h3'
    · rw [h0] at hnw; cases hnw
  have := h6 (by simp [Asked.parts, hk3])
  simpa [Asked.parts, hk3, hnw] using this

theorem counted_tail_contains (l : List ℕ) (hl : ∀ x ∈ l, x < 256) (v : ℕ) (hv : v < 256) :
    (MoulinMajority.counted l).tail.contains (.ofNat 256 v) = decide (v ∈ l) := by
  have hfl : ∀ l : List ℕ, l.flatMap (MoulinMajority.le 1) = l.map fun x => (Fin.ofNat 256 x : Fin 256) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, ih, MoulinMajority.le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one,
        List.singleton_append]
  have ht : (MoulinMajority.counted l).tail = l.map fun x => (Fin.ofNat 256 x : Fin 256) := by
    simp only [MoulinMajority.counted, MoulinMajority.le, List.range_one, List.map_cons, List.map_nil, List.singleton_append, List.tail_cons]
    exact hfl l
  rw [ht]
  by_cases hm : v ∈ l
  · simp only [hm, decide_true]
    exact List.contains_iff_mem.2 (List.mem_map.2 ⟨v, hm, rfl⟩)
  · simp only [hm, decide_false]
    refine Bool.eq_false_iff.2 fun hc => hm ?_
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
    have e' : x % 256 = v % 256 := by simpa [Fin.ext_iff, Fin.ofNat] using e
    rw [Nat.mod_eq_of_lt (hl x hx), Nat.mod_eq_of_lt hv] at e'
    exact e' ▸ hx

theorem counted_tail_bytes (l : List ℕ) : (MoulinMajority.counted l).tail = l.map fun x => (Fin.ofNat 256 x : Fin 256) := by
  have hfl : ∀ l : List ℕ, l.flatMap (MoulinMajority.le 1) = l.map fun x => (Fin.ofNat 256 x : Fin 256) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, ih, MoulinMajority.le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one,
        List.singleton_append]
  simp only [MoulinMajority.counted, MoulinMajority.le, List.range_one, List.map_cons, List.map_nil, List.singleton_append, List.tail_cons]
  exact hfl l
theorem admit_carried (hpq : pq.Sound) (hG : G.Ok) (hw : System.Platform.numBits = 64) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (p : Proc G) (new : Bool) (dd : Bytes)
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hrest : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j) :
    (t.st.put h { p with calls := p.calls + 1 }).Capped dd x := by
  obtain ⟨tA, x', ρ, rb, htk, hx', hρ, hhold, h2f, htl, hrh, -, -, hb2, -, -, hb4⟩ := hrest
  rw [hx] at hx'
  obtain rfl := Option.some_inj.1 hx'
  have hx0 := readTask_of_taskIn htk
  rw [hx] at hx0
  have hkA : x.kind = tA.kind.val := congrArg TaskOf.kind (Option.some_inj.1 hx0)
  have fits := (taskIn_eq_some.1 htk).1
  simp only [St.committeeBy, St.put, Option.map_eq_some_iff] at hρ
  obtain ⟨e, hfe, he⟩ := hρ
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hem : e ∈ t.st.committees := List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = x.committee := by simpa using List.find?_some hfe
  have hL : Laid G e.1 e.2.1 := ht.committees.bytes e hem
  have hcard := card_on_le hG e.1
  have hN : committeeSize e.2.1 = #(G.members e.1) := laid_n hL (by omega)
  have hseatsT : ∀ s ∈ tA.parties, ∃ i ∈ G.members e.1, G.point i = s := by
    intro s hs
    simp only [committeeHolds, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hhold
    obtain ⟨h1, h2⟩ := hhold s hs
    obtain ⟨i, hi⟩ := ht.committees.laid e hem s h1 h2
    obtain ⟨e1, e2⟩ := partyAt_point hi
    exact ⟨i, by simp [Setup.members, e1], e2⟩
  let S : Finset (Party G) := (G.members e.1).filter fun i => G.point i ∈ tA.parties
  have hSsub : S ⊆ G.members e.1 := Finset.filter_subset _ _
  have hcardS : #S = tA.parties.length := by
    have hinj : Set.InjOn G.point (G.members e.1 : Set (Party G)) := (hG.2 e.1).1.injOn
    have himg : S.image G.point = tA.parties.toFinset := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, S]
      constructor
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi
      · intro hv; obtain ⟨i, hi, rfl⟩ := hseatsT v hv; exact ⟨i, ⟨hi, hv⟩, rfl⟩
    rw [← List.toFinset_card_of_nodup fits.parties.2.1.nodup, ← himg,
      Finset.card_image_of_injOn (hinj.mono (by intro i hi; exact hSsub hi))]
  have hTt : committeeThreshold e.2.1 = G.threshold e.1 := by
    have : G.threshold e.1 ≤ #(G.members e.1) := by
      rcases (hG.2 e.1).2.2 with h0 | ⟨-, h1, -⟩
      · have : tA.parties = [] := by
          cases hs : tA.parties with
          | nil => rfl
          | cons s l => obtain ⟨i, hi, -⟩ := hseatsT s (by simp [hs]); simp [h0] at hi
        simp [this] at h2f
      · exact h1
    exact laid_t hL (by omega)
  have htS : G.threshold e.1 ≤ #S := by rw [hcardS, ← hTt]; exact htl
  have hnon : S.Nonempty := by
    rw [← Finset.card_pos, hcardS]; omega
  have hdec := taskIn_decode htk
  have hroster : x.committee = tA.committee := congrArg TaskOf.committee (Option.some_inj.1 hx0)
  have hfind : (t.st.committees.find? fun x => decide (x.2.2 = tA.committee)) = some e := by rw [← hroster, ← he2]; exact he2 ▸ hfe
  have hS : ((G.members e.1).filter fun i => (MoulinMajority.counted tA.parties).tail.contains (.ofNat 256 (G.point i))) = S := by
    refine Finset.filter_congr fun i _ => ?_
    rw [counted_tail_contains tA.parties fits.parties.2.2 (G.point i) (by have := (hG.1 i).2; omega)]; simp
  have tries (hbt : batchAttempts tA.attempts.val = true) : 4 ≤ tA.attempts.val ∧ tA.attempts.val ≤ 32 ∧ 4 ∣ tA.attempts.val := by
    simp only [batchAttempts, decide_eq_true_eq] at hbt; omega
  refine ⟨fun hk2 => ?_, fun hk4 => ?_, fun hk4 => ?_⟩
  · have hkd : tA.kind = 2 := Fin.ext (hkA.symm.trans hk2)
    obtain ⟨hbt, hcar, -⟩ := hb2 hkd
    obtain ⟨a, b, c⟩ := tries hbt
    have hokT : (Task.batch S ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).Ok := ⟨hSsub, hnon, htS, a, b, c, .inl ⟨rfl, rfl⟩⟩
    have hsmT : ((Task.batch S ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).partyList ++
        (Task.batch S ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).receiverList).length +
        2 * (Task.batch S ⟨0, 0, e.1, 0, 0⟩ tA.attempts.val : MoulinMajority.Task G).f + 1 ≤ Aeneas.Std.Usize.max := by
      have h1 := usize_max_big_t1 hw
      have h2 : #S ≤ 128 := (Finset.card_le_card hSsub).trans hcard
      have h3 : G.threshold e.1 ≤ 128 := htS.trans h2
      simp only [Task.partyList, Task.receiverList, Task.parties, Task.receivers, Task.f, Task.committee, Finset.sort_empty, List.append_nil,
        Finset.length_sort, Setup.f]
      omega
    rw [hpq.carried G (Tables.of k r d) tA e.1 e.2.1 fits hkd hL hG hw hseatsT hokT hsmT] at hcar
    refine ⟨_, ?_, hcar⟩
    simp only [St.batchTask, hdec, Option.bind_some, Asked.parts, hkd, St.committeeBy, St.put, List.getD_cons_succ,
      List.getD_cons_zero, List.cons_append, List.nil_append, if_neg (by decide : ¬ (2 : Fin 256) = 3), hfind, Option.map_some,
      hS, if_neg (by decide : ¬ ([2] : Bytes) = [4])]
    rfl
  · have hkd : tA.kind = 4 := Fin.ext (hkA.symm.trans hk4)
    obtain ⟨hfr, hcar, -⟩ := hb4 hkd
    obtain ⟨⟨a1, a2⟩, hp⟩ := Option.isSome_iff_exists.1 (fits.pack.2 hkd)
    have hnw : tA.new = none := by
      rcases fits.kind with ⟨u, -⟩ | ⟨u, -⟩ | ⟨u, -⟩ | ⟨-, -, u, -⟩
      iterate 3 (rw [hkd] at u; cases u)
      exact u
    simp only [framedPacked, hp, Option.elim_some, packsQ, Bool.and_eq_true, decide_eq_true_eq, hTt, ← hcardS] at hfr
    obtain ⟨⟨-, hbt, hsh⟩, -⟩ := hfr
    obtain ⟨a, b, c⟩ := tries hbt
    have hokT : (Task.batch S ⟨0, 0, e.1, 0, 0⟩ ⟨tA.attempts.val, a1.val, a2.val⟩ : MoulinMajority.Task G).Ok := ⟨hSsub, hnon, htS, a, b, c, .inr hsh⟩
    rw [hpq.carriedPacked G (Tables.of k r d) tA e.1 e.2.1 a1 a2 fits hkd hp hL hG hw hseatsT
      (fun z => by rw [z] at hsh; exact absurd hsh.1 (by decide)) hokT] at hcar
    refine ⟨_, ?_, hcar⟩
    simp only [St.batchTask, hdec, Option.bind_some, Asked.parts, hkd, St.committeeBy, St.put, List.getD_cons_succ,
      List.getD_cons_zero, List.cons_append, List.nil_append, if_neg (by decide : ¬ (4 : Fin 256) = 3), hfind, Option.map_some,
      hS, if_true, sizeOf, hp, hnw, Option.toList_none, Option.toList_some]
    rfl
  · have hkd : tA.kind = 4 := Fin.ext (hkA.symm.trans hk4)
    obtain ⟨hfr, -, -⟩ := hb4 hkd
    obtain ⟨⟨a1, a2⟩, hp⟩ := Option.isSome_iff_exists.1 (fits.pack.2 hkd)
    have hnw : tA.new = none := by
      rcases fits.kind with ⟨u, -⟩ | ⟨u, -⟩ | ⟨u, -⟩ | ⟨-, -, u, -⟩
      iterate 3 (rw [hkd] at u; cases u)
      exact u
    simp only [framedPacked, hp, Option.elim_some, packsQ, Bool.and_eq_true, decide_eq_true_eq, hTt, ← hcardS] at hfr
    obtain ⟨⟨-, -, hsh⟩, -⟩ := hfr
    have hnum : (S.sort (· ≤ ·)).map G.point = tA.parties := by
      have hr := numbers_rising hG e.1 S hSsub
      refine ((List.perm_ext_iff_of_nodup hr.2.1.nodup fits.parties.2.1.nodup).2 fun v => ?_).eq_of_sortedLE
        (hr.2.1.imp le_of_lt).sortedLE (fits.parties.2.1.imp le_of_lt).sortedLE
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
        exact (Finset.mem_filter.1 ((Finset.mem_sort _).1 hi)).2
      · intro hv
        obtain ⟨i, hi, rfl⟩ := hseatsT v hv
        exact List.mem_map.2 ⟨i, (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨hi, hv⟩), rfl⟩
    have h4 : tA.parts.getD 4 [] = MoulinMajority.counted tA.parties := by simp [Asked.parts, hkd]
    have h3 : tA.parts.getD 3 [] = tA.committee := by simp [Asked.parts]
    have h6 : (sizeOf tA.parts).1 = a1.val := by simp [sizeOf, Asked.parts, hnw, hp]
    rw [hdec, Option.getD_some]
    refine ⟨by rw [h6]; have := hsh.1; omega, e, hem, by rw [h3, he2, hroster], ?_⟩
    rw [h4, hS, counted_tail_bytes]
    conv_lhs => rw [← hnum]
    rw [List.map_map]; rfl
theorem disk_report_unique {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {j j' : Party G} {rep rep' : Report}
    (h1 : (j, rep) ∈ t.held.disk) (h2 : (j', rep') ∈ t.held.disk) (hh : k.host j = k.host j') (hr : rep.committee = rep'.committee) :
    rep = rep' := by
  obtain ⟨a, r1, ⟨-, ha, b, hb, hs⟩, e1⟩ := ht.ledger.dutyRec j rep h1
  obtain ⟨a', r2, ⟨-, ha', b', hb', hs'⟩, e2⟩ := ht.ledger.dutyRec j' rep' h2
  have haa : a = a' := by
    apply List.ofFn_injective
    rw [ha, ha']
    have e1' := congrArg Report.committee e1
    have e2' := congrArg Report.committee e2
    simp only [Saved.report] at e1' e2'
    exact e1'.trans (hr.trans e2'.symm)
  subst haa
  rw [hh, hb'] at hb
  obtain rfl := Option.some_inj.1 hb
  obtain ⟨f1, c1, -, y1⟩ := savedIn_eq_some.1 hs
  obtain ⟨f2, c2, -, y2⟩ := savedIn_eq_some.1 hs'
  have := Saved.bytes_inj f1 f2 c1 c2 (y1.trans y2.symm)
  rw [← e1, ← e2, this]

theorem stored_read {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {e : KeptShare G} (he : e ∈ t.st.stored) :
    k.host e.party = e.host ∧ ∃ rep, Hosts.read k t.held e.host e.committee = some (e.party, rep) ∧ rep.committee = e.committee ∧
      rep.name = e.called ∧ rep.rho = e.rho ∧ rep.t = e.t := by
  have hD := ht.disks e.host
  obtain ⟨a, b, ea, eb⟩ := hD.ofStored e he rfl
  obtain ⟨e', he', eh, ek, ehome, -⟩ := hD.toStored a b eb
  have hee : e' = e := ht.stored.once e' he' e he (by rw [eh]) (by rw [ehome, ea])
  subst hee
  refine ⟨ek, ?_⟩
  obtain ⟨rep0, hm0, r1, r2, r3, r4, -⟩ := ht.ledger.storedRep e' he
  have hsome : (Hosts.read k t.held e'.host e'.committee).isSome := by
    simp only [Hosts.read]
    exact List.find?_isSome.2 ⟨_, hm0, by simp [ek, r1]⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hym := List.mem_of_find?_eq_some hy
  have hyp := List.find?_some hy
  simp only [decide_eq_true_eq] at hyp
  obtain ⟨e2, he2, es2, eh2, eho2⟩ := hD.ofDuty y hym hyp.1
  have h22 : e2 = e' := ht.stored.once e2 he2 e' he (by rw [eho2]) (by rw [eh2, hyp.2])
  subst h22
  have hrep : y.2 = rep0 := disk_report_unique k N fin out last pq ht hym hm0 (by rw [hyp.1, ek]) (by rw [hyp.2, r1])
  refine ⟨rep0, ?_, r1, r2, r3, r4⟩
  rw [hy]
  exact congrArg some (Prod.ext es2.symm hrep)

def Asked.more (a : Asked) : List Bytes := a.new.toList ++ (a.pack.map fun x => [x.1, x.2]).toList ++ a.key.toList
theorem Asked.Fits.pack_none {a : Asked} (h : a.Fits) (k : a.kind ≠ 4) : a.pack = none :=
  Option.not_isSome_iff_eq_none.1 fun u => k (h.pack.1 u)
theorem decode_asked {dd : Bytes} {tA : Asked} (htk : taskIn dd = some tA) :
    decodeParts dd = some (version :: [tA.kind] :: [tA.attempts] :: tA.committee ::
      (if tA.kind = 3 then widened tA.parties else MoulinMajority.counted tA.parties) :: tA.keyShare.getD [] :: tA.more) := by
  rw [taskIn_decode htk]; simp [Asked.parts, Asked.more]

theorem needs_read {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {dd : Bytes} {tA : Asked}
    (htk : taskIn dd = some tA) {nm : Bytes} (hnm : tA.keyShare = some nm) {e : KeptShare G} (he : e ∈ t.st.stored)
    (hp : e.committee = tA.committee ∧ e.called = nm ∧ e.host = h) (hkey : tA.key = some (X.keyHash e.rho e.t)) :
    ∃ rep, ((Hosts.read k t.held (k.host e.party) tA.committee).filter (·.1 = e.party)).map (·.2) = some rep ∧
      rep.committee = tA.committee ∧ rep.name = nm ∧ tA.more.getLast? = some (X.keyHash rep.rho rep.t) := by
  obtain ⟨hk', rep, hread, r1, r2, r3, r4⟩ := stored_read k N fin out last pq ht he
  refine ⟨rep, ?_, by rw [r1, hp.1], by rw [r2, hp.2.1], ?_⟩
  · rw [hk', ← hp.1, hread]; simp
  · rw [Asked.more, hkey, r3, r4]; simp

theorem needs_batch {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {dd : Bytes} {tA : Asked}
    (htk : taskIn dd = some tA) (hk : tA.kind = 2 ∨ tA.kind = 4) {nm : Bytes} (hnm : tA.keyShare = some nm) {e : KeptShare G}
    (he : e ∈ t.st.stored) (hp : e.committee = tA.committee ∧ e.called = nm ∧ e.host = h)
    (hkey : tA.key = some (X.keyHash e.rho e.t)) :
    ∃ rr, StartNeeds k X t.held e.party dd none rr := by
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨rep, hr, r1, r2, r3⟩ := needs_read k N fin out last pq ht htk hnm he hp hkey
  have hdec := decode_asked htk
  rw [hnm, Option.getD_some] at hdec
  refine ⟨rep, (startNeeds_iff k hdec none rep).2 ⟨(if_pos hk).symm, Or.inl hk, ?_, fun _ => ⟨r1, r2, r3⟩⟩⟩
  rw [if_neg (by simp [hk])]
  exact hr.symm

theorem needs_key {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h j : Party G} (hhost : k.host j = h)
    {q : SignerQ B W} {p : Proc G} (hq : w.proc h = some q) (hp : t.st.procs h = some p) {dd : Bytes} {tA : Asked}
    (htk : taskIn dd = some tA) (hk : tA.kind = 1) (hroster : tA.committee = hashOf X p.committee)
    (hjr : (G.committee j, tA.committee) ∈ t.held.committees) (hkg : 0 < p.keygens) :
    ∃ g rr, StartNeeds k X t.held j dd g rr := by
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨-, hrec, hnw, hkey⟩ : tA.kind = 1 ∧ tA.keyShare = none ∧ tA.new = none ∧ tA.key = none := by
    rcases fits.kind with h1 | ⟨h2, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h1
    · rw [hk] at h2; cases h2
    · rw [hk] at h3; cases h3
    · rw [hk] at h3; cases h3
  have hdec := decode_asked htk
  rw [Asked.more, fits.pack_none (by rw [hk]; decide), hk, hrec, hnw, hkey] at hdec
  simp only [show ((1 : Fin 256) = 3) = False from by decide, if_false, Option.getD_none, Option.toList_none, Option.map_none,
    List.append_nil] at hdec
  obtain ⟨hpt, -⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨hcount, hall⟩ := hpt.keyed
  have hex : ∃ g0 ∈ t.held.grants, g0.host = h ∧ g0.r.name = [] := by
    have hpos : 0 < (t.held.grants.filter fun g => g.host = h ∧ g.r.name = []).length := by rw [hcount]; exact hkg
    obtain ⟨g0, hg0⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨hm, hd⟩ := List.mem_filter.1 hg0
    simp only [decide_eq_true_eq] at hd
    exact ⟨g0, hm, hd⟩
  obtain ⟨g0, hg0, hh0, hn0⟩ := hex
  obtain ⟨hj0, hnew0, -⟩ := hall g0 hg0 hh0 hn0
  have hsome : (t.held.grants.find? fun g => g.host = k.host j ∧ g.joins = true ∧ g.r.name = [] ∧ g.new = tA.committee).isSome :=
    List.find?_isSome.2 ⟨g0, hg0, by simp [hhost, hh0, hj0, hn0, hnew0, hroster]⟩
  obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.1 hsome
  have hm1 := List.mem_of_find?_eq_some hg1
  have hp1 := List.find?_some hg1
  simp only [decide_eq_true_eq] at hp1
  refine ⟨some g1, g1.r, (startNeeds_iff k hdec (some g1) g1.r).2 ⟨?_, Or.inr ⟨g1, rfl, (hall g1 hm1 (by rw [hp1.1, hhost]) hp1.2.2.1).2.2.1⟩, ?_, fun h1 => absurd rfl h1⟩⟩
  · simp only [show ((1 : Fin 256) = 2 ∨ (1 : Fin 256) = 4) = False from by decide, if_false, show ((1 : Fin 256) = 3) = False from by decide]
    rw [← hg1]; congr 1; funext g; simp [hjr]
  · simp only [show ((1 : Fin 256) = 3) = False from by decide, if_false]
    rw [if_pos (by simp [hjr])]; rfl

theorem grant_of_runs {X : Tables} {h : Party G} {gs : List (Grant G)} {s : ℕ} {a : ApprovalsQ} (hg : GrantsAre X h gs s a)
    (b : Bool) (pr : Dig × Dig) (hpos : 0 < (if b then runsAt a.new pr else runsAt a.old pr)) :
    ∃ g ∈ gs, Marks h b pr g := by
  have hle : (if b then runsAt a.new pr else runsAt a.old pr) ≤ grantsLeft gs h b pr := by
    cases b
    · exact (hg.old pr).1
    · exact (hg.new pr).1
  have : 0 < grantsLeft gs h b pr := lt_of_lt_of_le hpos hle
  obtain ⟨g, hm, hd⟩ := List.countP_pos_iff.1 this
  exact ⟨g, hm, by simpa using hd⟩

theorem needs_reshare {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {dd : Bytes} {tA : Asked} (htk : taskIn dd = some tA)
    (hk : tA.kind = 3) {nm nw : Bytes} (hnm : tA.keyShare = some nm) (hnw : tA.new = some nw) {e : KeptShare G}
    (he : e ∈ t.st.stored) (hp' : e.committee = tA.committee ∧ e.called = nm ∧ e.host = h) {ρ ρ' : ℕ} {rb d' : Bytes}
    (hρ : t.st.committeeBy tA.committee = some (ρ, rb)) (hρ' : t.st.committeeBy nw = some (ρ', d'))
    (hin : inOrder X tA rb d' (e.rho, e.t) = true) (happ : 0 < (p.resharing.lookup (nm, nw)).getD 0) :
    ∃ g rr, StartNeeds k X t.held e.party dd g rr := by
  have fits := (taskIn_eq_some.1 htk).1
  have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
  have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
  obtain ⟨key, hkey⟩ : ∃ key, tA.key = some key := by
    rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, -, h3⟩ | ⟨h2, -⟩
    rotate_left 3; · rw [hk] at h2; cases h2
    · rw [hk] at h1; cases h1
    · rw [hk] at h2; cases h2
    · exact Option.isSome_iff_exists.1 h3
  simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hlab, -, -, hkk⟩ := hin
  rw [hkey] at hkk
  obtain ⟨rep, hr, r1, r2, r3⟩ := needs_read k N fin out last pq ht htk hnm he hp' (by rw [hkey, hkk])
  have hdec := decode_asked htk
  rw [Asked.more, (taskIn_eq_some.1 htk).1.pack_none (by rw [hk]; decide), hk, hnm, hnw, hkey] at hdec
  simp only [if_true, Option.getD_some, Option.toList_some, Option.map_none, Option.toList_none, List.append_nil, List.singleton_append, List.cons_append, List.nil_append] at hdec
  obtain ⟨hpt, -⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨s0, -, hga⟩ := hpt.grants
  have hrun : 0 < runsAt q.party.approvals.old (digOf nm, digOf nw) := by
    rw [runsAt, (hpt.mem.resharing nm nw lnm lnw).1]; exact happ
  obtain ⟨g0, hg0, hm0⟩ := grant_of_runs hga false _ (by simpa using hrun)
  obtain ⟨hh0, hj0, hn0, hw0⟩ := hm0
  have ed : ∀ y : Bytes, y.length = 64 → List.ofFn (digOf y) = y := fun y hy => ofFn_fix 64 y hy
  simp only [ed nm lnm, ed nw lnw] at hn0 hw0
  obtain ⟨hk', -⟩ := stored_read k N fin out last pq ht he
  have hjoins : ¬ ((G.committee e.party, nw) ∈ t.held.committees) := by
    intro hmem
    obtain ⟨rep0, -, -, -, -, -, hro⟩ := ht.ledger.storedRep e he
    rw [ht.committees.duty] at hmem hro
    obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hmem
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 hro
    simp only [Prod.mk.injEq] at hy' hx'
    have hw := ht.ledger.committeesOnce (y.1, y.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨y, hy, rfl⟩)
      (x.1, x.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨x, hx, rfl⟩) (Or.inl (hy'.1.trans hx'.1.symm))
    simp only [Prod.mk.injEq] at hw
    have hyx : y.2.2 = x.2.2 := by rw [ht.committees.hashes y hy, ht.committees.hashes x hx, hw.2]
    have hsame : nw = tA.committee := by rw [← hy'.2, hyx, hx'.2, hp'.1]
    rw [hsame, hρ] at hρ'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some_inj.1 hρ')
    exact lt_irrefl _ hlab
  have hsome : (t.held.grants.find? fun g => g.host = k.host e.party ∧ g.joins = false ∧ g.r.name = nm ∧ g.new = nw).isSome :=
    List.find?_isSome.2 ⟨g0, hg0, by simp [hk', hp'.2.2, hh0, hj0, hn0, hw0]⟩
  obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.1 hsome
  have hm1 := List.mem_of_find?_eq_some hg1
  have hp1 := List.find?_some hg1
  simp only [decide_eq_true_eq] at hp1
  have hap : g1.apart := hga.apart false (digOf nm, digOf nw) g1 hm1
    ⟨by rw [hp1.1, hk', hp'.2.2], hp1.2.1, by simp only [ed nm lnm, hp1.2.2.1], by simp only [ed nw lnw, hp1.2.2.2]⟩
  refine ⟨some g1, rep, (startNeeds_iff k hdec (some g1) rep).2 ⟨?_, Or.inr ⟨g1, rfl, hap⟩, ?_, fun _ => ⟨r1, r2, ?_⟩⟩⟩
  · simp only [show ((3 : Fin 256) = 2 ∨ (3 : Fin 256) = 4) = False from by decide, if_false, if_true, List.headD_cons]
    rw [← hg1]; congr 1; funext g; simp [hjoins]
  · simp only [show ((3 : Fin 256) = 2 ∨ (3 : Fin 256) = 4) = False from by decide, if_true, List.headD_cons, ne_eq, not_false_eq_true,
      true_and, hjoins, decide_false, Bool.false_eq_true, if_false]
    exact hr.symm
  · rw [Asked.more, fits.pack_none (by rw [hk]; decide), hnw, hkey] at r3; simpa using r3

theorem needs_join {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {h j : Party G} (hhost : k.host j = h)
    {q : SignerQ B W} {p : Proc G} (hq : w.proc h = some q) (hp : t.st.procs h = some p) {dd : Bytes} {tA : Asked}
    (htk : taskIn dd = some tA) (hk : tA.kind = 3) {nm nw : Bytes} (hnm : tA.keyShare = some nm) (hnw : tA.new = some nw)
    (hjr : (G.committee j, nw) ∈ t.held.committees) (happ : 0 < (p.joining.lookup (nm, nw)).elim 0 (·.1))
    (hjoin : ∃ e, p.joining.lookup (nm, nw) = some e ∧ e.2.1 = tA.committee)
    (hkk : tA.key = some (X.keyHash ((p.joining.lookup (nm, nw)).elim (0, 0) fun e => (e.2.2.rho, e.2.2.t)).1
      ((p.joining.lookup (nm, nw)).elim (0, 0) fun e => (e.2.2.rho, e.2.2.t)).2)) :
    ∃ g rr, StartNeeds k X t.held j dd g rr := by
  have fits := (taskIn_eq_some.1 htk).1
  have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
  have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
  obtain ⟨key, hkey⟩ : ∃ key, tA.key = some key := ⟨_, hkk⟩
  have hdec := decode_asked htk
  rw [Asked.more, (taskIn_eq_some.1 htk).1.pack_none (by rw [hk]; decide), hk, hnm, hnw, hkey] at hdec
  simp only [if_true, Option.getD_some, Option.toList_some, Option.map_none, Option.toList_none, List.append_nil, List.singleton_append, List.cons_append, List.nil_append] at hdec
  obtain ⟨hpt, -⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨s0, -, hga⟩ := hpt.grants
  obtain ⟨hcnt, hjq⟩ := hpt.mem.joining nm nw lnm lnw
  have hrun : 0 < runsAt q.party.approvals.new (digOf nm, digOf nw) := by rw [runsAt, hcnt]; exact happ
  obtain ⟨⟨jq, m⟩, hqn⟩ : ∃ v, q.party.approvals.new (digOf nm, digOf nw) = some v := by
    cases hv : q.party.approvals.new (digOf nm, digOf nw) with
    | none => rw [runsAt, hv] at hrun; simp at hrun
    | some v => exact ⟨v, rfl⟩
  obtain ⟨-, e', he', he'1, -, hkey'⟩ := hjq jq m hqn
  obtain ⟨e, he, he1⟩ := hjoin
  rw [he] at he'; obtain rfl := Option.some_inj.1 he'
  obtain ⟨g0, hg0, hm0⟩ := grant_of_runs hga true _ (by simpa using hrun)
  have ed : ∀ y : Bytes, y.length = 64 → List.ofFn (digOf y) = y := fun y hy => ofFn_fix 64 y hy
  obtain ⟨hh0, hj0, hn0, hw0⟩ := hm0
  simp only [ed nm lnm, ed nw lnw] at hn0 hw0
  have hsome : (t.held.grants.find? fun g => g.host = k.host j ∧ g.joins = true ∧ g.r.name = nm ∧ g.new = nw).isSome :=
    List.find?_isSome.2 ⟨g0, hg0, by simp [hhost, hh0, hj0, hn0, hw0]⟩
  obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.1 hsome
  have hm1 := List.mem_of_find?_eq_some hg1
  have hp1 := List.find?_some hg1
  simp only [decide_eq_true_eq] at hp1
  have hmk : Marks h true (digOf nm, digOf nw) g1 :=
    ⟨by rw [hp1.1, hhost], hp1.2.1, by simp only [ed nm lnm, hp1.2.2.1], by simp only [ed nw lnw, hp1.2.2.2]⟩
  have hap : g1.apart := hga.apart true _ g1 hm1 hmk
  obtain ⟨hro, z, hz, hzk⟩ := hga.file _ g1 hm1 hmk (jq, m) (by rw [hqn]; rfl)
  have hze : (z.rho, z.t) = (e.2.2.rho, e.2.2.t) := by
    rw [← hz, Words.keyBytes, keyOf_eq] at hkey'; exact Option.some_inj.1 hkey'
  obtain ⟨hzr, hzt⟩ := Prod.mk.inj hze
  refine ⟨some g1, g1.r, (startNeeds_iff k hdec (some g1) g1.r).2 ⟨?_, Or.inr ⟨g1, rfl, hap⟩, ?_, fun _ => ⟨?_, hp1.2.2.1, ?_⟩⟩⟩
  · have hd : decide (¬ ((3 : Fin 256) = 2 ∨ (3 : Fin 256) = 4) ∧ (G.committee j, nw) ∈ t.held.committees) = true := decide_eq_true ⟨by decide, hjr⟩
    rw [if_neg (by decide)]
    simp only [if_true, List.headD_cons]
    simp only [hd]
    exact hg1.symm
  · have hd : decide (¬ ((3 : Fin 256) = 2 ∨ (3 : Fin 256) = 4) ∧ (G.committee j, nw) ∈ t.held.committees) = true := decide_eq_true ⟨by decide, hjr⟩
    simp only [show ((3 : Fin 256) = 3) = True from by decide, if_true, List.headD_cons]
    simp only [hd, if_true, Option.map_some]
  · rw [← hro, ← he1, he'1]; rfl
  · have hk2 : key = X.keyHash e.2.2.rho e.2.2.t := by
      have := hkey.symm.trans hkk; rw [he] at this; simpa using this
    simp only [List.getLast?_cons_cons, List.getLast?_singleton]
    rw [hk2, ← hzr, ← hzt, hzk]

theorem committeeBy_held_t1 {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {y : Bytes} {ρ : ℕ} {dr : Bytes}
    (hy : t.st.committeeBy y = some (ρ, dr)) : (ρ, y) ∈ t.held.committees := by
  simp only [St.committeeBy, Option.map_eq_some_iff] at hy
  obtain ⟨e, hfe, he⟩ := hy
  simp only [Prod.mk.injEq] at he
  rw [ht.committees.duty]
  refine List.mem_map.2 ⟨e, List.mem_of_find?_eq_some hfe, ?_⟩
  rw [he.1]; simpa using List.find?_some hfe

theorem admit_needs (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p) (new : Bool) (dd : Bytes)
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hhost : k.host j = h)
    (hrest : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j) :
    ∃ g rr, StartNeeds k (Tables.of k r d) t.held j dd g rr := by
  obtain ⟨tA, x', ρ, rb, htk, hx', hρ, -, -, -, hrh, -, -, hk2, hk3o, hk3n, hk4⟩ := hrest
  rw [hx] at hx'
  obtain rfl := Option.some_inj.1 hx'
  have fits := (taskIn_eq_some.1 htk).1
  have hxe : x = ⟨tA.kind.val, tA.committee, tA.keyShare.getD [], if tA.kind.val = 3 then tA.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  rw [hx, Option.bind_some] at hj
  have hρ0 : t.st.committeeBy tA.committee = some (ρ, rb) := by rw [← hρ, hxe]; rfl
  rcases fits.kind with ⟨hk, hr0, hn0, hk0⟩ | ⟨hk, hr0, hn0, hk0⟩ | ⟨hk, hr0, hn0, hk0⟩ | ⟨hk, hr0, hn0, hk0⟩
  rotate_left 3
  ·
    have hkv : x.kind = 4 := by rw [hxe, hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr0
    obtain ⟨-, -, e, hfe, hkey⟩ := hk4 hk
    have he := List.mem_of_find?_eq_some hfe
    have hpe := List.find?_some hfe
    simp only [decide_eq_true_eq] at hpe
    cases new
    · rw [partyFor_four _ _ _ _ hkv, hfe] at hj
      obtain rfl := Option.some_inj.1 hj
      exact ⟨none, needs_batch k N fin out last pq ht htk (.inr hk) hnm he
        ⟨by rw [hpe.1, hxe], by rw [hpe.2.1, hxe, hnm]; rfl, hpe.2.2⟩ hkey⟩
    · simp [St.partyFor, hkv] at hj
  ·
    have hkv : x.kind = 1 := by rw [hxe, hk]; rfl
    cases new
    · simp only [St.partyFor, hkv, Bool.false_eq_true, not_false_eq_true, and_true, if_true] at hj
      rw [show (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.committee = some (ρ, rb) from hρ] at hj
      simp only [Option.bind_some] at hj
      split_ifs at hj with hd
      obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.1 hj
      have hhome := (partyAt_point hm).1
      have hkg : 0 < p.keygens := by simpa [Proc.Approves, hkv] using happ
      have hro : tA.committee = hashOf (Tables.of k r d) p.committee := by rw [hrh, show rb = p.committee from hd]; rfl
      exact needs_key k N fin out last pq ht hhost hq hp htk hk hro (by rw [hhome]; exact committeeBy_held_t1 k N fin out last pq ht hρ0) hkg
    · simp [St.partyFor, hkv] at hj
  ·
    have hkv : x.kind = 2 := by rw [hxe, hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr0
    obtain ⟨-, -, e, hfe, hkey⟩ := hk2 hk
    have he := List.mem_of_find?_eq_some hfe
    have hpe := List.find?_some hfe
    simp only [decide_eq_true_eq] at hpe
    cases new
    · simp only [St.partyFor, hkv] at hj
      simp only [show ¬ ((2 : ℕ) = 1 ∧ ¬ false = true) from by decide, if_false, show ((2 : ℕ) = 2 ∨ (2 : ℕ) = 3 ∨ (2 : ℕ) = 4) ∧ ¬ false = true from by decide, if_true] at hj
      rw [show ((t.st.put h { p with calls := p.calls + 1 }).stored.find? fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e from hfe] at hj
      obtain rfl := Option.some_inj.1 hj
      exact ⟨none, needs_batch k N fin out last pq ht htk (.inl hk) hnm he
        ⟨by rw [hpe.1, hxe], by rw [hpe.2.1, hxe, hnm]; rfl, hpe.2.2⟩ hkey⟩
    · simp [St.partyFor, hkv] at hj
  ·
    have hkv : x.kind = 3 := by rw [hxe, hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr0
    obtain ⟨nw, hnw⟩ := Option.isSome_iff_exists.1 hn0
    have hxr : x.keyShare = nm := by rw [hxe, hnm]; rfl
    have hxn : x.new = nw := by rw [hxe, hnw, hk]; rfl
    cases new
    · obtain ⟨e, ρ', d', hfe, hρ', hin⟩ := hk3o hk rfl
      have he := List.mem_of_find?_eq_some hfe
      have hpe := List.find?_some hfe
      simp only [decide_eq_true_eq] at hpe
      simp only [St.partyFor, hkv] at hj
      simp only [show ¬ ((3 : ℕ) = 1 ∧ ¬ false = true) from by decide, if_false, show ((3 : ℕ) = 2 ∨ (3 : ℕ) = 3 ∨ (3 : ℕ) = 4) ∧ ¬ false = true from by decide, if_true] at hj
      rw [show ((t.st.put h { p with calls := p.calls + 1 }).stored.find? fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e from hfe] at hj
      obtain rfl := Option.some_inj.1 hj
      have happ' : 0 < (p.resharing.lookup (nm, nw)).getD 0 := by
        simpa [Proc.Approves, hkv, hxr, hxn] using happ
      exact needs_reshare k N fin out last pq ht hq hp htk hk hnm hnw he
        ⟨by rw [hpe.1, hxe], by rw [hpe.2.1, hxr], hpe.2.2⟩ hρ0 (by rw [← hxn]; exact hρ') hin happ'
    · obtain ⟨⟨e, he, he1⟩, ρ', d', hρ', hin⟩ := hk3n hk rfl
      simp only [St.partyFor, hkv] at hj
      rw [show (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.new = some (ρ', d') from hρ'] at hj
      simp only [Option.bind_some] at hj
      obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.1 hj
      have hhome := (partyAt_point hm).1
      have happ' : 0 < (p.joining.lookup (nm, nw)).elim 0 (·.1) := by
        simpa [Proc.Approves, hkv, hxr, hxn] using happ
      have hjr : (G.committee j, nw) ∈ t.held.committees := by
        rw [hhome, ← hxn]; exact committeeBy_held_t1 k N fin out last pq ht hρ'
      refine needs_join k N fin out last pq ht hhost hq hp htk hk hnm hnw hjr happ' ⟨e, by rw [← hxr, ← hxn]; exact he, by rw [he1, hxe]⟩ ?_
      simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hin
      rw [hin.2.2.2]
      simp only [Proc.keyFor, if_true, hxr, hxn]

end Refine.MoulinMajorityFull
