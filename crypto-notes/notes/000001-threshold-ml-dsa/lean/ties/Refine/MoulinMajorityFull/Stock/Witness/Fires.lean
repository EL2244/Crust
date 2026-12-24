import Refine.MoulinMajorityFull.Stock.Witness.Consent
/-! # Worlds in which the clause on consent fires alone

Each world is written by hand. Two hosts approve the empty message, start a batch and open a session on it, as in
Witness.Consent, and one thing is changed. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Fires
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority TopWitness Excused

/-! ## The log -/
section
variable {G : Setup} (h₁ h₂ : Party G) (D : Dig → Option Bytes) (f d o : Bytes)
/-- Both hosts approve the empty message, the first withdraws its approval if the flag is set, and both start the batch. -/
def early (back : Bool) : List (Logged G) :=
  ⟨h₂, 1, [], .start d, .started (some (1, 0)) (some []), D⟩ :: ⟨h₁, 0, [], .start d, .started (some (0, 0)) (some []), D⟩ ::
    ((if back then [⟨h₁, 0, [], .withdraw [] [], .word true, D⟩] else []) ++
      [⟨h₂, 1, [], .approve f [] [], .word true, D⟩, ⟨h₁, 0, [], .approve f [] [], .word true, D⟩])
/-- The opening of a session at host h in process p. -/
def opening (h : Party G) (p : ℕ) : Logged G := ⟨h, p, [], .openSigning (p, 0) o, .started (some (p, 1)) (some []), D⟩
/-- The whole log, newest first. -/
def entries (back : Bool) : List (Logged G) := opening D o h₂ 1 :: opening D o h₁ 0 :: early h₁ h₂ D f d back
variable {h₁ h₂ D f d o} {g : Tables} {rep : Approvals.Report} {q : List Bytes} (ne : h₁ ≠ h₂) (hf : fileReport f = some rep)
  (hd : decodeParts d = some q) (hq : q.getD 1 [] = [2])
include ne hf hd hq in
theorem ledger_early (back : Bool) : (ledgerOf g (early h₁ h₂ D f d back)).runs = [(h₂, 1, (1, 0), d), (h₁, 0, (0, 0), d)] ∧
    (ledgerOf g (early h₁ h₂ D f d back)).approved =
      (h₂, 1, rep.name, formatted [] []) :: if back then [] else [(h₁, 0, rep.name, formatted [] [])] := by
  have hq' : q[1]?.getD [] = [2] := by simpa using hq
  cases back <;> simp [early, ledgerOf, Ledger.step, Ledger.files, Ledger.drop, hf, hd, hq', ne.symm]
theorem opening_keeps (h : Party G) (p : ℕ) (l : List (Logged G)) : (ledgerOf g (opening D o h p :: l)).runs = (ledgerOf g l).runs ∧
    (ledgerOf g (opening D o h p :: l)).approved = (ledgerOf g l).approved := by
  rw [ledgerOf_cons]
  generalize ledgerOf g l = L
  simp only [Ledger.step, opening]
  split
  · have k (c : Prop) (I : Decidable c) (A B : Ledger G) (h1 : A.runs = B.runs) (h2 : A.approved = B.approved) :
        (@ite _ c I A B).runs = B.runs ∧ (@ite _ c I A B).approved = B.approved := by split_ifs <;> simp [*]
    exact k _ _ _ (L.files _) rfl rfl
  · exact ⟨rfl, rfl⟩
theorem split_log {back : Bool} {newer older : List (Logged G)} {e : Logged G} {b o'}
    (h : entries h₁ h₂ D f d o back = newer ++ e :: older) (he : e.call = .openSigning b o') :
    e = opening D o h₁ 0 ∧ older = early h₁ h₂ D f d back ∨ e = opening D o h₂ 1 ∧ older = opening D o h₁ 0 :: early h₁ h₂ D f d back := by
  match newer, h with
  | [], h => exact .inr ⟨(List.cons.inj h).1.symm, (List.cons.inj h).2.symm⟩
  | [_], h => exact .inl ⟨(List.cons.inj (List.cons.inj h).2).1.symm, (List.cons.inj (List.cons.inj h).2).2.symm⟩
  | _ :: _ :: rest, h =>
    have : e ∈ early h₁ h₂ D f d back := by
      rw [show early h₁ h₂ D f d back = rest ++ e :: older from (List.cons.inj (List.cons.inj h).2).2]; simp
    cases back <;> simp only [early, if_true, Bool.false_eq_true, if_false, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at this
    · rcases this with rfl | rfl | rfl | rfl <;> cases he
    · rcases this with rfl | rfl | rfl | rfl | rfl <;> cases he
variable {P : Program G} {k : Kit G} {w : World P g}
include ne hf hd hq in
/-- What a start in such a world says. -/
theorem of_starts {back : Bool} (hw : w.log = entries h₁ h₂ D f d o back) {h s S m} (st : Starts k w h s S m) :
    (∀ i, w.SignsIn d i ↔ i ∈ S) ∧ (∃ a, w.HoldsShare k h a s ∧ List.ofFn a = q.getD 3 []) ∧ (back = true → h ≠ h₁) := by
  obtain ⟨newer, e, older, b, o', d', a, hl, hh, hc, -, -, run, signs, holds, ⟨q', hq', ha, -⟩, ap⟩ := st
  obtain ⟨r1, a1⟩ := ledger_early (g := g) (D := D) ne hf hd hq back
  have both : (ledgerOf g older).runs = [(h₂, 1, (1, 0), d), (h₁, 0, (0, 0), d)] ∧ (ledgerOf g older).approved =
      (h₂, 1, rep.name, formatted [] []) :: if back then [] else [(h₁, 0, rep.name, formatted [] [])] := by
    rcases split_log (hw.symm.trans hl) hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨r1, a1⟩
    · exact ⟨(opening_keeps ..).1.trans r1, (opening_keeps ..).2.trans a1⟩
  obtain rfl : d' = d := by
    have := List.mem_of_find?_eq_some run
    rw [both.1] at this
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with h | h <;> exact h.2.2.2
  obtain rfl : q' = q := Option.some.inj ((Option.mem_def.1 hq').symm.trans hd)
  refine ⟨signs, ⟨a, holds, ha⟩, ?_⟩
  rintro rfl rfl
  rw [both.2] at ap
  exact ne (congrArg Prod.fst (List.mem_singleton.1 ap))
include ne hf hd hq in
/-- With no withdrawal, both hosts started a session under a standing approval. -/
theorem starts (hw : w.log = entries h₁ h₂ D f d o false) (ho : openingOf o = formatted [] []) {a s S}
    (signs : ∀ i, w.SignsIn d i ↔ i ∈ S) (holds : ∀ h, h = h₁ ∨ h = h₂ → w.HoldsShare k h a s) (ha : List.ofFn a = q.getD 3 [])
    (hs : s.called = q.getD 5 []) (hn : rep.name = s.called) {h} (hh : h = h₁ ∨ h = h₂) : Starts k w h s S (formatted [] []) := by
  obtain ⟨r1, a1⟩ := ledger_early (g := g) (D := D) ne hf hd hq false
  have held := holds h hh
  rcases hh with rfl | rfl
  · refine ⟨[opening D o h₂ 1], opening D o h 0, early h h₂ D f d false, (0, 0), o, d, a, hw, rfl, rfl, ho, ⟨_, _, rfl⟩, ?_, signs, held,
      ⟨q, hd, ha, hs⟩, ?_⟩
    · rw [r1]; simp [opening, ne.symm]
    · rw [a1, hn]; exact .tail _ (.head _)
  · refine ⟨[], opening D o h 1, opening D o h₁ 0 :: early h₁ h D f d false, (1, 0), o, d, a, hw, rfl, rfl, ho, ⟨_, _, rfl⟩, ?_, signs, held,
      ⟨q, hd, ha, hs⟩, ?_⟩
    · rw [(opening_keeps ..).1, r1]; simp [opening]
    · rw [(opening_keeps ..).2, a1, hn]; exact .head _
theorem approved {back : Bool} (hw : w.log = entries h₁ h₂ D f d o back) {h} (hh : h = h₁ ∨ h = h₂) : Approved w h [] [] := by
  rcases hh with rfl | rfl
  · exact ⟨⟨h, 0, [], .approve f [] [], .word true, D⟩, by rw [hw]; simp [entries, early], rfl, rfl, f, rfl⟩
  · exact ⟨⟨h, 1, [], .approve f [] [], .word true, D⟩, by rw [hw]; simp [entries, early], rfl, rfl, f, rfl⟩
theorem one_share {h a r r'} (x : w.HoldsShare k h a r) (y : w.HoldsShare k h a r') : r = r' := by
  obtain ⟨-, -, b, hb, x⟩ := x
  obtain ⟨-, -, b', hb', y⟩ := y
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  obtain ⟨f1, c1, -, e1⟩ := savedIn_eq_some.1 x
  obtain ⟨f2, c2, -, e2⟩ := savedIn_eq_some.1 y
  exact Saved.bytes_inj f1 f2 c1 c2 (e1.trans e2.symm)
/-- Two honest approvals and one corrupt party are enough at threshold 3. -/
theorem enough {r : Saved} {ρ : ℕ} {i j c : Party G} (ij : i ≠ j) (hi : i ∈ G.members ρ \ G.corrupt) (hj : j ∈ G.members ρ \ G.corrupt)
    (hc : c ∈ G.members ρ ∩ G.corrupt) (ai : Approved w (k.host i) [] []) (aj : Approved w (k.host j) [] []) (T : G.threshold ρ = 3)
    (key : HoldsKey k w r ρ) : ¬ Underapproved k w r [] [] := fun hu => by
  have := hu ρ ⟨c, (Finset.mem_inter.1 hc).1⟩ key
  have two : ({i, j} : Finset (Party G)) ⊆ Finset.filter (fun x => Approved w (k.host x) [] []) (G.members ρ \ G.corrupt) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨hi, ai⟩
    · obtain rfl := Finset.mem_singleton.1 hx
      exact Finset.mem_filter.2 ⟨hj, aj⟩
  have n := Finset.card_le_card two
  rw [Finset.card_pair ij] at n
  have one : 1 ≤ (G.members ρ ∩ G.corrupt).card := Finset.card_pos.2 ⟨c, hc⟩
  rw [T] at this
  exact absurd (lt_of_le_of_lt (Nat.add_le_add (by convert n) one) this) (by decide : ¬ 2 + 1 < 3)
theorem unconsented {x : Forgery G} {r : Saved} (v : Valid k g x w r) (hu : ¬ Underapproved k w r x.context x.message)
    (hc : ¬ Consented k w r (formatted x.context x.message)) : ApprovedForgery k g x w r :=
  ⟨v, ⟨r, v, .inr hc⟩, fun ⟨_, v', u⟩ => hu (one_share v'.1 v.1 ▸ u)⟩
end

/-! ## Shares, tasks and bytes -/
/-- A stored share of the key (rho, t) on the committee R. -/
def share (R : Bytes) (rho : Shared.Gauss.Key) (t : Vec 6 Fq) : Saved := { rec0 R with rho := rho, t := t }
theorem share_fits {R : Bytes} (hR : CommitteeFits R) (rho t) : (share R rho t).Fits :=
  let h := rec0_fits R hR; ⟨h.1, h.2, h.3, h.4, h.5⟩
/-- The parts of the task of a batch on the committee R among the listed points. -/
def task (g : Tables) (R set : Bytes) : List Bytes := [[], [2], [], hashOf g R, set, List.replicate 64 0]
theorem bytes_met (g : Tables) (R set : Bytes) (hs : set.length ≤ 4) : ∃ f d o rep, fileReport f = some rep ∧
    rep.name = List.replicate 64 0 ∧ decodeParts d = some (task g R set) ∧ openingOf o = formatted [] [] := by
  obtain ⟨f, -, o, rep, hf, hn, -, ho⟩ := met g
  exact ⟨f, encode (task g R set), o, rep, hf, hn, _root_.Refine.MoulinMajorityFull.Code.decodeParts_encode
    (short _ (by simp [task, hashOf, Tables.hashed]; omega) (by simp [task])), ho⟩
/-- A program that does nothing. The worlds below are not its plays. -/
def still (G : Setup) : Program G := ⟨fun _ => Unit, fun _ _ _ _ _ _ => .ok none, fun _ _ _ _ => .ok (.word false, ()), fun _ _ _ => none⟩

/-! ## One committee -/
/-- The world on one committee, whose hosts hold a share of the zero key. -/
def single (g : Tables) (l : List (Logged big)) : World (still big) g :=
  { pk := keysOf seed0, seeds := seed0, committees := [(0, members3)], disk := fun _ => stored g, log := l }
theorem single_holds (g l) (h : Party big) : (single g l).HoldsShare kitB h (g.hashOf "cohort" [members3]) (rec0 members3).clear :=
  holds g [] [] [] h
theorem single_signs {g l d set} (hd : decodeParts d = some (task g members3 set)) (i : Party big) :
    (single g l).SignsIn d i ↔ Fin.ofNat 256 (i.val + 1) ∈ set.tail := by
  have kind : (task g members3 set).getD 1 [] ≠ [4] := by simp [task]
  refine ⟨fun ⟨p, hp, _, _, _, _, h⟩ => ?_, fun h => ⟨_, hd, (0, members3), List.mem_cons_self .., rfl, rfl, by rw [if_neg kind]; exact h⟩⟩
  obtain rfl : p = task g members3 set := Option.some.inj ((Option.mem_def.1 hp).symm.trans hd)
  rw [if_neg kind] at h
  exact h
theorem all3 : big.members 0 = Finset.univ := by rw [big_on]; rfl
theorem whole {ρ : ℕ} {S : Finset (Party big)} (h : big.threshold ρ ≤ S.card) : S = Finset.univ :=
  Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ((Fintype.card_fin 3).le.trans h))
theorem j2_honest : j2 ∉ big.corrupt := fun h => absurd (congrArg Fin.val (Finset.mem_singleton.1 h)) (by simp [j2])
theorem single_unconsented {g : Tables} (hg : ∀ y, g.H y = fun _ => 0) {f d o back}
    (hc : ¬ Consented kitB (single g (entries j1 j2 (stored g) f d o back)) (rec0 members3).clear (formatted [] [])) :
    ApprovedForgery kitB g ⟨j1, g.hashOf "cohort" [members3], [], [], zeroSignature⟩ (single g (entries j1 j2 (stored g) f d o back))
      (rec0 members3).clear :=
  unconsented ⟨single_holds .., zero_accepts g (fun y _ => hg y) _ (by simp only [Saved.clear, rec0]) (by simp only [Saved.clear, rec0])⟩
    (enough (ρ := 0) (c := ⟨0, by decide⟩) apart (by rw [all3]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, j1_honest⟩)
      (by rw [all3]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, j2_honest⟩)
      (by rw [all3]; exact Finset.mem_inter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩) (approved rfl (.inl rfl))
      (approved rfl (.inr rfl)) rfl ⟨j1, _, _, single_holds .., rfl, rfl, (0, members3), List.mem_cons_self .., rfl, rfl⟩) hc
theorem called0 : (rec0 members3).clear.called = List.replicate 64 0 := by rw [clear_called]; rfl
theorem withdrawn : ∃ (P : Program big) (g : Tables) (w : World P g) (o : Forgery big) (r : Saved), ApprovedForgery kitB g o w r ∧
    Consented kitB { w with log := w.log.filter fun e => ∀ c m, e.call ≠ .withdraw c m } r (formatted o.context o.message) := by
  obtain ⟨g, hg⟩ := some_tables
  obtain ⟨f, d, o, rep, hf, hn, hd, ho⟩ := bytes_met g members3 [3, 1, 2, 3] (by simp)
  refine ⟨_, g, _, _, _, single_unconsented hg (f := f) (d := d) (o := o) (back := true) fun ⟨ρ, S, _, _, hT, all⟩ => ?_, ?_⟩
  · obtain ⟨s, -, -, st⟩ := all j1 (by rw [whole hT]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, j1_honest⟩)
    exact (of_starts apart hf hd rfl rfl st).2.2 rfl rfl
  · have e : (entries j1 j2 (stored g) f d o true).filter (fun e => ∀ c m, e.call ≠ .withdraw c m) = entries j1 j2 (stored g) f d o false := by
      simp [entries, early, opening, List.filter_cons]
    show Consented kitB (single g ((entries j1 j2 (stored g) f d o true).filter fun e => ∀ c m, e.call ≠ .withdraw c m)) _ _
    rw [e]
    refine ⟨0, Finset.univ, by rw [all3], ⟨j1, Finset.mem_univ _⟩, (Fintype.card_fin 3).ge, fun j hj => ⟨_, rfl, rfl,
      starts apart hf hd rfl rfl ho (fun i => (single_signs hd i).trans ?_) (fun h _ => single_holds g _ h) rfl called0 (hn.trans called0.symm) ?_⟩⟩
    · have all : ∀ i : Fin 3, (Fin.ofNat 256 (i.val + 1)) ∈ ([1, 2, 3] : List (Fin 256)) := by decide
      exact iff_of_true (all i) (Finset.mem_univ _)
    · have : ∀ j : Fin 3, j ∉ ({0} : Finset (Fin 3)) → j = 1 ∨ j = 2 := by decide
      exact this j (Finset.mem_sdiff.1 hj).2
theorem fewer : ∃ (P : Program big) (g : Tables) (w : World P g) (o : Forgery big) (r : Saved) (S : Finset (Party big)),
    ApprovedForgery kitB g o w r ∧ S ⊆ big.members 0 ∧ S.card + 1 = big.threshold 0 ∧
      ∀ j ∈ S, Starts kitB w (kitB.host j) r S (formatted o.context o.message) := by
  obtain ⟨g, hg⟩ := some_tables
  obtain ⟨f, d, o, rep, hf, hn, hd, ho⟩ := bytes_met g members3 [2, 2, 3] (by simp)
  have two : ∀ i : Fin 3, (Fin.ofNat 256 (i.val + 1)) ∈ ([2, 3] : List (Fin 256)) ↔ i = 1 ∨ i = 2 := by decide
  refine ⟨_, g, _, _, _, {j1, j2}, single_unconsented hg (f := f) (d := d) (o := o) (back := false) fun ⟨ρ, S, _, _, hT, all⟩ => ?_,
    by rw [all3]; exact Finset.subset_univ _, by rw [Finset.card_pair apart]; rfl, fun j hj =>
      starts apart hf hd rfl rfl ho (fun i => (single_signs hd i).trans ((two i).trans ?_)) (fun h _ => single_holds g _ h) rfl called0
        (hn.trans called0.symm) ?_⟩
  · obtain ⟨s, -, -, st⟩ := all j1 (by rw [whole hT]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, j1_honest⟩)
    have := ((of_starts apart hf hd rfl rfl st).1 ⟨0, by decide⟩).2 (by rw [whole hT]; exact Finset.mem_univ _)
    exact absurd ((two 0).1 ((single_signs hd _).1 this)) (by decide)
  · exact (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).symm
  · exact (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).1 hj

/-! ## Two committees on the same hosts -/
/-- The seeds of the two hosts, in the other order. -/
def swapped : Party big → Dig := fun j => if j = j1 then seed0 j2 else seed0 j1
theorem swapped_at : swapped j1 = seed0 j2 ∧ swapped j2 = seed0 j1 := ⟨if_pos rfl, if_neg apart.symm⟩
/-- The bytes of the second committee. -/
def second : Bytes := committeeOf (keysOf swapped)
theorem second_fits (g : Tables) : CommitteeFits second :=
  committee_form g swapped (by rw [swapped_at.1, swapped_at.2]; exact seed0_ne.symm)
theorem second_ne : second ≠ members3 := fun h => by
  simp only [second, members3, committeeOf, keysOf, swapped_at.1, swapped_at.2, List.append_cancel_left_eq] at h
  exact seed0_ne (pk_inj (List.append_inj h (by rw [pk_length, pk_length])).1).symm
/-- Tables whose H is zero at each input, and whose hash is zero at x alone. -/
def parting (x : Bytes) : Tables := ⟨fun | .hash y => if y = x then 0 else 1 | f => (Fun.law f).support_nonempty.some,
  fun | .h _ => fun _ => 0 | z => z.law.support_nonempty.some, kem2, fun _ => true, 0, fun _ => Classical.arbitrary _, 0, 0, 0⟩
theorem parting_hash (x y : Bytes) : (parting x).call (.hash y) = if y = x then (0 : Dig) else 1 := rfl
theorem parted_tables : ∃ g : Tables, (∀ y, g.H y = fun _ => 0) ∧ g.hashOf "cohort" [second] ≠ g.hashOf "cohort" [members3] := by
  refine ⟨parting (encode [label "cohort", members3]), fun _ => rfl, ?_⟩
  have l (s) : (committeeOf (keysOf s)).length = 4803 := committee_length s
  have dec (R : Bytes) (hR : R.length = 4803) : decodeParts (encode [label "cohort", R]) = some [label "cohort", R] :=
    _root_.Refine.MoulinMajorityFull.Code.decodeParts_encode (short _ (by
      simp only [List.forall_mem_cons, hR]; exact ⟨by decide, by norm_num, by simp⟩) (by simp))
  have ne : encode [label "cohort", second] ≠ encode [label "cohort", members3] := fun h => second_ne (by
    have := (dec second (l _)).symm.trans ((congrArg decodeParts h).trans (dec members3 (l _)))
    exact (List.cons.inj (List.cons.inj (Option.some.inj this)).2).1)
  rw [Tables.hashOf, Tables.hashOf, parting_hash, parting_hash, if_neg ne, if_pos rfl]
  exact fun h => absurd (congrFun h 0) (by decide)
theorem twin_on (ρ : ℕ) (j : Fin 6) : j ∈ twin.members ρ ↔ j.val / 3 = ρ :=
  (@Finset.mem_filter _ (fun j => twin.committee j = ρ) (_) _ j).trans (and_iff_right (Finset.mem_univ _))
theorem twin_members (ρ : ℕ) : twin.members ρ = if ρ = 0 then ({0, 1, 2} : Finset (Fin 6)) else if ρ = 1 then {3, 4, 5} else ∅ := by
  ext j
  refine (twin_on ρ j).trans ?_
  have k0 : ∀ j : Fin 6, j.val / 3 = 0 ↔ j ∈ ({0, 1, 2} : Finset (Fin 6)) := by decide
  have k1 : ∀ j : Fin 6, j.val / 3 = 1 ↔ j ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide
  split_ifs with h0 h1
  · exact h0 ▸ k0 j
  · exact h1 ▸ k1 j
  · have : j.val < 6 := j.isLt
    exact iff_of_false (by omega) (Finset.notMem_empty _)
theorem twinKit_ok : twinKit.Ok := by
  have host : ∀ j : Fin 6, (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 6) (![0, 1, 2, 3, 2, 1] j) = ![0, 1, 2, 3, 2, 1] j := by decide
  refine ⟨⟨fun j => ⟨by simp [twin], by simp only [twin]; omega⟩, fun ρ => ⟨fun a ha b hb hab => ?_, ?_, ?_⟩⟩, fun j => ?_,
    host, kitB_ok.2.2.2⟩
  · have h1 := (twin_on ρ a).1 ha
    have h2 := (twin_on ρ b).1 hb
    have h3 : a.val < b.val := hab
    show a.val % 3 + 1 < b.val % 3 + 1
    omega
  · rw [twin_members]; split_ifs
    · exact show (({0, 1, 2} : Finset (Fin 6)) ∩ {0, 3}).card ≤ (3 - 1) / 2 by decide
    · exact show (({3, 4, 5} : Finset (Fin 6)) ∩ {0, 3}).card ≤ (3 - 1) / 2 by decide
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_empty.le.trans (Nat.zero_le _))
  · rw [twin_members]; split_ifs
    · exact .inr ⟨le_rfl, show 3 ≤ ({0, 1, 2} : Finset (Fin 6)).card by decide, rfl⟩
    · exact .inr ⟨le_rfl, show 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card by decide, rfl⟩
    · exact .inl rfl
  · rw [twin_members]
    revert j
    show ∀ j : Fin 6, j.val % 3 + 1 ≤ (if j.val / 3 = 0 then ({0, 1, 2} : Finset (Fin 6)) else if j.val / 3 = 1 then {3, 4, 5} else ∅).card
    decide
/-- A disk with a share of the zero key on the first committee, and a share of the key (rho, t) on the second. -/
def files (g : Tables) (rho : Shared.Gauss.Key) (t : Vec 6 Fq) : Dig → Option Bytes := fun a =>
  some (if a = g.hashOf "cohort" [members3] then (rec0 members3).bytes g else (share second rho t).bytes g)
theorem files_first (g rho t) : files g rho t (g.hashOf "cohort" [members3]) = some ((rec0 members3).bytes g) := by
  rw [files, if_pos rfl]
theorem files_second {g a} (h : a ≠ g.hashOf "cohort" [members3]) (rho t) : files g rho t a = some ((share second rho t).bytes g) := by
  rw [files, if_neg h]
/-- The world on both committees. -/
def double (g : Tables) (rho : Shared.Gauss.Key) (t : Vec 6 Fq) (l : List (Logged twin)) : World (still twin) g :=
  { pk := fun _ => [], seeds := 0, committees := [(1, second), (0, members3)], disk := fun _ => files g rho t, log := l }
theorem otherKey (rho : Shared.Gauss.Key) (t : Vec 6 Fq) (ne : (rho, t) ≠ (0, 0)) : ∃ (P : Program twin) (g : Tables) (w : World P g)
    (o : Forgery twin) (r r' : Saved), (r.rho, r.t) = (0, 0) ∧ (r'.rho, r'.t) = (rho, t) ∧ ApprovedForgery twinKit g o w r ∧
      Consented twinKit w r' (formatted o.context o.message) := by
  obtain ⟨g, hg, part⟩ := parted_tables
  obtain ⟨f, d, o, rep, hf, hn, hd, ho⟩ := bytes_met g second [3, 1, 2, 3] (by simp)
  let a : Party twin := (1 : Fin 6)
  let b : Party twin := (2 : Fin 6)
  have ab : a ≠ b := by show (1 : Fin 6) ≠ 2; decide
  let w := double g rho t (entries a b (files g rho t) f d o false)
  have first : w.HoldsShare twinKit a (g.hashOf "cohort" [members3]) (rec0 members3).clear :=
    ⟨rfl, by rw [clear_committee]; rfl, (rec0 members3).bytes g, files_first g rho t,
      by rw [clear_called]; exact rec0_read g members3 (committee_form g seed0 seed0_ne)⟩
  have other (h : Party twin) (hh : twinKit.host h = h) : w.HoldsShare twinKit h (g.hashOf "cohort" [second]) (share second rho t).clear :=
    ⟨hh, rfl, (share second rho t).bytes g, files_second part rho t, by
      rw [show (share second rho t).clear.called = (share second rho t).called by simp only [Saved.clear]]
      exact savedIn_bytes g (share_fits (second_fits g) rho t)⟩
  have signs (i : Party twin) : w.SignsIn d i ↔ i ∈ twin.members 1 := by
    have kind : (task g second [3, 1, 2, 3]).getD 1 [] ≠ [4] := by simp [task]
    have all : ∀ i : Fin 6, (Fin.ofNat 256 (i.val % 3 + 1)) ∈ ([1, 2, 3] : List (Fin 256)) := by decide
    refine ⟨fun ⟨p, hp, x, hx, e, c, _⟩ => (twin_on 1 i).2 ?_,
      fun h => ⟨_, hd, (1, second), List.mem_cons_self .., rfl, (twin_on 1 i).1 h, by rw [if_neg kind]; exact all i⟩⟩
    obtain rfl : p = task g second [3, 1, 2, 3] := Option.some.inj ((Option.mem_def.1 hp).symm.trans hd)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact c
    · obtain rfl := List.mem_singleton.1 hx
      exact absurd (List.ofFn_injective e).symm part
  have m0 : twin.members 0 = ({0, 1, 2} : Finset (Fin 6)) := twin_members 0
  have m1 : twin.members 1 = ({3, 4, 5} : Finset (Fin 6)) := twin_members 1
  refine ⟨_, g, w, ⟨a, g.hashOf "cohort" [members3], [], [], zeroSignature⟩, (rec0 members3).clear, (share second rho t).clear, rfl, rfl,
    unconsented ⟨first, zero_accepts g (fun y _ => hg y) _ rfl rfl⟩
      (enough (ρ := 0) (c := (0 : Fin 6)) ab (by rw [m0]; show (1 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) \ {0, 3}; decide)
        (by rw [m0]; show (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) \ {0, 3}; decide)
        (by rw [m0]; show (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) ∩ {0, 3}; decide) (approved rfl (.inl rfl)) (approved rfl (.inr rfl)) rfl
        ⟨a, _, _, first, rfl, rfl, (0, members3), .tail _ (.head _), rfl, rfl⟩) fun ⟨ρ, S, hS, _, hT, all⟩ => ?_,
    1, twin.members 1, subset_rfl, ⟨(3 : Fin 6), (twin_on 1 3).2 rfl⟩, by rw [m1]; exact show 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card by decide,
    fun j hj => ⟨_, rfl, rfl, starts ab hf hd rfl rfl ho signs (fun h hh => other h (by rcases hh with rfl | rfl <;> rfl)) rfl rfl hn ?_⟩⟩
  · obtain ⟨j, hj⟩ : (S \ twin.corrupt).Nonempty := by
      refine Finset.sdiff_nonempty.2 fun h => absurd (hT.trans (Finset.card_le_card h)) ?_
      show ¬ 3 ≤ ({0, 3} : Finset (Fin 6)).card
      decide
    obtain ⟨s, h1, h2, st⟩ := all j hj
    obtain ⟨x, hx, e⟩ := (of_starts ab hf hd rfl rfl st).2.1
    obtain rfl : x = g.hashOf "cohort" [second] := List.ofFn_injective e
    obtain rfl := one_share hx (other _ hx.1)
    exact ne (Prod.ext h1 h2)
  · rw [m1] at hj
    have : ∀ j : Fin 6, j ∈ ({3, 4, 5} : Finset (Fin 6)) \ {0, 3} →
      (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 6) j = 1 ∨ (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 6) j = 2 := by decide
    exact this j hj
end Fires
theorem consent_fires : ConsentFires := ⟨⟨Fires.twinKit_ok, Fires.otherKey⟩, Fires.withdrawn, Fires.fewer⟩
end Refine.MoulinMajorityFull.Stock
