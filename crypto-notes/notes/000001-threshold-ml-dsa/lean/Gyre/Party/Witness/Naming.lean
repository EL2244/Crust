import Gyre.Party.Witness.Honest
import Gyre.Party.Proof.NamingMain
/-! # Witness and control for the claim on naming -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical Polynomial Naming
variable (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)

/-- The toy world, in which a name begins with its key. -/
def named : Oracles := { world 0 with keyName := fun k _ _ _ => (k ++ zeros 64).take 64 }
def scene (C : List ℕ) : Naming.World := ⟨named, H, E, Ends, decoder, assemble, C, keyTask, me, link, fresh, 0⟩
theorem named_whole : Whole named := have s := sound 0
  ⟨⟨s.long, ⟨s.short.1, s.short.2.1, s.short.2.2.1, s.short.2.2.2.1, s.short.2.2.2.2.1, fun k a i l => ⟨(s.short.2.2.2.2.2.1 k a i l).1,
    by simp [named, zeros], (s.short.2.2.2.2.2.1 k a i l).2.2⟩, s.short.2.2.2.2.2.2⟩, s.kem, s.sig⟩,
    fun _ _ _ _ => by simp only [named, oracles, toy]; split_ifs <;> exact List.length_replicate, fun _ _ _ _ => ⟨_, _, rfl, List.length_replicate⟩⟩
theorem scene_fine {C : List ℕ} (h : C.length ≤ 1) : (scene H E Ends assemble C).Fine :=
  ⟨named_whole, h, fun _ _ _ _ _ _ _ _ e => by cases e; rfl, fun _ => by simp [scene], fun f n l nd b _ _ =>
    decodes f n l (points_of_le nd fun a ha => let ⟨y, hy, e⟩ := List.mem_map.1 ha; e ▸ (b y hy).1)⟩
theorem objections_count {O c w b i l} (h : objections O c w b i = some l) : l.length = (b.length - i) / (2 + sigBytes) := by
  unfold objections at h
  dsimp only at h
  split_ifs at h
  cases h; simp
/-- The list, with four hellos. -/
theorem scene_start : ∃ c xs c' xs', (∀ C, (scene H E Ends assemble C).Meets c xs) ∧ c.Framed ∧ c.mode = .dealing ∧ c.batch.listed = [1, 2, 3, 4] ∧
    c.served = [1, 2, 3, 4] ∧ c.log.length = 1 ∧ c.side = .none ∧ c.task = keyTask ∧ (∀ k, c.away.getD k false = false) ∧ (c.book.lied.length = 4 ∧ c.book.lied.getD 3 false = false) ∧
    round named H E Ends decoder assemble me c xs = (.next, c', xs') ∧ c'.mode = .running ∧ c'.locked = false ∧ c'.members = [1, 2, 3, 4] ∧
    c'.objections = [] ∧ c'.batch.objections = [] := by
  have k := committed 0 (x := keyTask) rfl (key_valid 0)
  obtain ⟨c, xs, st, ⟨hl, -⟩, hK, -, go⟩ := start_step (fresh := fresh) (O := named) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble)
    named_whole.toSound ⟨k.valid, k.enough, k.keys, k.links, fun _ _ _ => ⟨⟨by decide, trivial⟩, named_whole.signature ..⟩⟩ (fun _ => none) (fun _ => 0) fun _ => ⟨rfl, rfl⟩
  obtain ⟨⟨v, g, e⟩, p1, p2, -⟩ := pair_keygen E _ (tapePoly_low hK)
  obtain ⟨c', xs', r, ready, -⟩ := go (.sum v g) (.inl ⟨_, _, rfl⟩) (fun _ _ _ => ⟨⟨by decide, trivial⟩, named_whole.signature ..⟩) (by rw [← e]; exact p1)
    fun i _ => by rw [← e]; exact p2 i
  have ld := start_lead st
  have hl : c.batch.listed = [1, 2, 3, 4] := hl
  have ms (C) : (scene H E Ends assemble C).Meets c xs :=
    .start (fun _ => none) 0 _ _ _ _ ld ⟨⟨rfl, rfl, rfl, nofun, .nil⟩, fun i _ _ => getD_const .., nofun⟩ (fun _ => by simp) nofun fun i hi _ h hh => by
      obtain ⟨y, q, ey⟩ := start_member st hi
      rw [show keyTask.who.all = upTo 4 from rfl, getD_upTo _ (n := 4) hi, q] at hh
      cases hh
      exact q.trans (by rw [ey])
  obtain ⟨P, -, o | ⟨M, A, inv⟩⟩ := meets_live named_whole (Nat.zero_le _) (scene_fine H E Ends assemble (C := []) (Nat.zero_le _)).links
    (scene_fine H E Ends assemble (C := []) (Nat.zero_le _)).dec (ms [])
  all_goals obtain ⟨hv, L, B, -, fit, hB, rfl⟩ := lead_some ld
  · cases o
  obtain rfl : L = [1, 2, 3, 4] := ((inv.shape.tidy.live nofun).2.2.2.1.1 rfl).1.2.1.trans hl
  have ln : (opening ⟨keyTask.who.all.map fun _ => false, keyTask.who.all.map fun _ => false, keyTask.who.all.map fun _ => false, []⟩
      (keyTask.who.all.map fun i => (join named (me i) keyTask i (link i) none (fresh i)).map (·.2)) [1, 2, 3, 4]).length = 25041 := by
    generalize List.map (fun i => Option.map _ (join _ _ _ i _ _ _)) keyTask.who.all = hs at fit ⊢
    have := length_flat (F := fun i => (hs.getD (i - 1) none).getD []) (s := helloHead + sigBytes) fun i hi =>
      let ⟨_, _, _, b, hb, e, _⟩ := fit i hi; by rw [Option.mem_def.1 hb]; exact e
    simp only [opening, List.append_nil, List.length_append, this, length_putParties, List.filter_nil, List.flatten_nil]
    decide
  refine ⟨_, _, c', xs', ms, ⟨show 1 < _ by decide, fun e he k => ?_⟩, rfl, hl, List.filter_eq_self.2 fun i _ =>
    decide_eq_true ⟨.inl rfl, fun q => Bool.false_ne_true ((getD_const ..).symm.trans q), fun q => Bool.false_ne_true ((getD_const ..).symm.trans q)⟩, rfl, rfl, rfl, fun k => getD_const .., ⟨rfl, rfl⟩, r,
    ready.mode, ready.lock, ready.calm.members.trans hl, ready.calm.objections, ready.calm.batch ▸ ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    rw [List.getD_nil, List.append_nil, List.length_cons, ln]; decide
  have q := objections_count (batchOf_facts hv hB).2.1
  rw [ln, show B.listed = [1, 2, 3, 4] from hl] at q
  exact List.eq_nil_of_length_eq_zero q
theorem verified (i b) : Verified named keyTask me i b := fun _ _ _ _ _ h _ _ => ⟨h, trivial⟩
theorem bound {e : Lead} (lg : (scene H E Ends assemble []).Logged e) (fc : Firm named e) (d' : e.members = [1, 2, 3, 4]) (o1 : e.objections = [])
    (o2 : e.batch.objections = []) (xs) : ∃ b, (e.dealtAgain named [(4, b)] (e.members.idxOf 4)).isSome ∧ e.Bound named [4] xs 4 b := by
  let K := (scene H E Ends assemble []).cast e.batch
  have hj : 4 ∈ e.members := by rw [d']; decide
  obtain ⟨h1, h2, h3⟩ := lg.honest 4 hj nofun
  have dl : e.batch.deal named 4 (K.seed named 4) (sealsAgain named e 4 (K.seed named 4)) = K.deal named 4 :=
    deal_congr (by simp [sealsAgain, Batch.seals, K, World.cast]) fun k k1 k2 ne => by
      have := h2 _ (List.getElem_mem k1) ne
      rw [Lead.place, fc.sane.nodup.idxOf_getElem] at this
      simp only [sealsAgain, List.getElem_mapIdx, Batch.seals, K, World.cast, List.getElem_map, if_neg ne, this, sealOf]
      split <;> simp only [*, if_true, if_false] <;> rfl
  have ag : e.dealtAgain named [(4, 6 :: K.seed named 4)] (e.members.idxOf 4) = some (K.seed named 4, K.deal named 4) := by
    unfold Lead.dealtAgain
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hj), List.getElem_idxOf]
    dsimp only
    rw [List.find?_cons_of_pos (by
      exact decide_eq_true ⟨rfl, rfl, congrArg (· + 1) (named_whole.short.2.2.2.2.1 ..)⟩)]
    exact (if_pos ⟨(congrArg Dealing.header dl).trans h1.symm, fun o => absurd o1 o⟩).trans (congrArg (fun x => some (_, x)) dl)
  refine ⟨_, Option.isSome_iff_exists.2 ⟨_, ag⟩, fun z hz i hi hC => ?_⟩
  cases ag.symm.trans hz
  refine ⟨(h3 i hi fun q => hC (q ▸ List.mem_singleton.2 rfl)).trans ?_, by rw [o2]; nofun, by rw [o1]; nofun⟩
  rw [parcels_eq]; exact (map_place _ (fc.members.2 i hi)).symm
/-- Four parties deal, and a corrupt dealer whose points are straight is among the members when the test goes out. Its seed gives
its header and its parcels. -/
theorem tested : let w := scene H E Ends assemble [4]; w.Fine ∧ ∃ c xs, w.Meets c xs ∧ c.mode = .running ∧ c.members = [1, 2, 3, 4] ∧
    c.Straight w.O w.C ∧ ∃ b, (c.dealtAgain w.O [(4, b)] (c.members.idxOf 4)).isSome ∧ c.Bound w.O w.C xs 4 b := by
  obtain ⟨c, xs, c', xs', ms, fr, md, hl, -, -, sd, -, -, -, r, m', l', d', o1, o2⟩ := scene_start H E Ends assemble
  have f0 := scene_fine H E Ends assemble (C := []) (Nat.zero_le _)
  unfold round at r
  extract_lets out go got replies y at r
  split at r
  swap; · cases r; cases md.symm.trans m'
  simp only [Prod.mk.injEq] at r
  obtain ⟨-, rfl, rfl⟩ := r
  have honest (i : ℕ) : (((go i).map (·.2)).getD (xs i) = xs i ∧ ∀ b, (i, some b) ∈ replies → c.Ended b) ∨ ∃ d, (i, d) ∈ c.outgoing ∧
      ((go i).map (·.2)).getD (xs i) = (respond named H E Ends (me i) (xs i) d).2 ∧
      ∀ b, (i, some b) ∈ replies → b ∈ (respond named H E Ends (me i) (xs i) d).1 ∧ Verified named keyTask me i b := by
    have mem (b) (hb : (i, some b) ∈ replies) : got i = some b := by
      obtain ⟨a, -, e⟩ := List.mem_map.1 hb; obtain ⟨rfl, e'⟩ := Prod.mk.inj e; exact e'
    cases q : out.find? (·.1 = i) with
    | none => exact .inl ⟨by simp only [go, q]; rfl, fun b hb => by have := mem b hb; simp [got, go, q] at this⟩
    | some a =>
      refine .inr ⟨a.2, by rw [← show a.1 = i by simpa using List.find?_some q]; exact List.mem_of_find?_eq_some q, by simp only [go, q]; rfl,
        fun b hb => ⟨?_, verified i b⟩⟩
      have := mem b hb
      simp only [got, go, q, Option.map_some, Option.bind_some] at this
      unfold respond
      dsimp only
      generalize Member.step _ _ _ _ _ _ _ = s at this ⊢
      cases e : s.2.stored <;> simp_all
  have m0 : (scene H E Ends assemble []).Meets _ _ := .collect replies _ (ms []) fr (fun i _ => honest i) (fun _ => nofun) nofun
  obtain o | o | o | ⟨lg, -⟩ := meets_tracks f0 m0
  · cases m'.symm.trans o
  · cases l'.symm.trans o
  · cases m'.symm.trans o
  obtain ⟨P', f', o | ⟨_, _, inv'⟩⟩ := meets_live named_whole (Nat.zero_le _) f0.links f0.dec m0
  · cases m'.symm.trans o
  have fc := inv'.shape.tidy.toFirm
  obtain ⟨e₁, -, -, -, hB'⟩ := fc.start
  have F := fit_of f0 (inv'.shape.task ▸ fc.valid) (inv'.shape.task ▸ hB')
  suffices st : y.2.Straight named [4] from ⟨scene_fine H E Ends assemble (C := [4]) le_rfl, _, _, .collect replies _ (ms [4]) fr
    (fun i _ => honest i) (fun _ => st) (fun s => nomatch md.symm.trans s), m', d', st, bound H E Ends assemble lg fc d' o1 o2 _⟩
  intro j hj _
  choose Q q1 q2 using F.curve (fc.members.2 j hj)
  refine ⟨Q, q1, fun i hi hC => ?_⟩
  have ne : i ≠ j := fun e => hC (e ▸ ‹j ∈ [4]›)
  have inj {k k' : Bytes} (h : k.length = 32) (h' : k'.length = 32) (e : (k ++ zeros 64).take 64 = (k' ++ zeros 64).take 64) : k = k' := by
    have := congrArg (List.take 32) e
    rwa [List.take_take, List.take_take, show min 32 64 = 32 from rfl, List.take_left' h, List.take_left' h'] at this
  obtain ⟨h1, -, h3⟩ := lg.honest j hj nofun
  refine fun k hk => ⟨fun k' hk' => inj hk'.1 hk.1 (hk'.2.trans hk.2.symm), fun u hu t => ?_⟩
  obtain rfl := inj hk.1 (F.key j i) (hk.2.trans ((congrArg (cut · sealBytes 64) (h3 i hi ne)).trans (F.named (fc.members.2 i hi) ne)))
  rw [F.receive (fc.members.2 i hi) ne _ u (h3 i hi ne ▸ hu)]; exact q2 t i
theorem marks_mem : ∀ (l : List ℕ) (b : List Bool) {i}, i ∈ l → i - 1 < b.length → (l.foldl (fun b i => b.set (i - 1) true) b).getD (i - 1) false = true
  | j :: l, b, i, h, hi => (List.mem_cons.1 h).elim (fun e => by subst e; exact marks_keep l (b.set (i - 1) true) (getD_set_self _ hi ..)) fun m => marks_mem l _ m (by simpa using hi)
/-- Control: in that world a corrupt party that sends a malformed dealing is marked as a liar. -/
theorem names : let w := scene H E Ends assemble [4]; w.Fine ∧ ∃ c xs, w.Meets c xs ∧ c.book.lied.getD 3 false = false ∧
    w.Meets (w.incoming c [(4, some [0])]).2 xs ∧ (w.incoming c [(4, some [0])]).2.book.lied.getD 3 false = true := by
  obtain ⟨c, xs, -, -, ms, fr, md, hl, sv, l1, sd, tk, aw, ⟨ll, l0⟩, -⟩ := scene_start H E Ends assemble
  have f := scene_fine H E Ends assemble (C := [4]) le_rfl
  obtain ⟨P, f', o | ⟨M, A, inv⟩⟩ := meets_live named_whole le_rfl f.links f.dec (ms [4])
  · cases md.symm.trans o
  have sb := sorted_by (O := named) c (arranged c [(4, some [0])])
  have hF := inv.shape.tidy.toFirm
  have ar : arranged c [(4, some [0])] = [(1, none), (2, none), (3, none), (4, some [0])] := by rw [arranged, sv]; rfl
  set s := c.sort named (arranged c [(4, some [0])])
  have no (y) (hy : y ∈ s.1) : ¬ s.2.Dealt named y.1 y.2 := fun q => by
    obtain ⟨n, z, hz, e⟩ := sb.bodies y hy
    have := q.1
    rw [ar] at hz; rw [← e] at n this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp at n this
  have four : (4, [0]) ∈ s.1 := by
    obtain ⟨r₁, sub, e1, e2⟩ := (notes_sort hF (r := arranged c [(4, some [0])]) (arranged_fst c _ ▸ hF.served) (i := 4) (by decide)).2 (some [0])
      (by rw [ar]; simp)
    have b1 := sorted_by (O := named) c r₁
    have := notes_answer (hF.noted b1.noted (((arranged_fst c _ ▸ (served_members hF (by rw [sd]; nofun)).1).sub (sub.map _)).sub b1.lacking))
      (i := 4) (by rw [b1.noted.rest]; show 4 ∈ c.batch.listed; rw [hl]; decide) (o := some [0]) e1 nofun (by decide) (fun q => nomatch q.1) (aw _)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (show [0] ∈ (notes s 4).said from (e2.trans this).symm ▸ List.mem_singleton.2 rfl)
    obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
    rwa [← e, ← of_decide_eq_true y2]
  have e : ((scene H E Ends assemble [4]).incoming c [(4, some [0])]).2 = (s.2.name ((s.1.filter fun x => ¬ s.2.Dealt named x.1 x.2).map (·.1))).fail.2 := by
    have m : s.2.mode = .dealing := by rw [sb.noted.rest]; exact md
    have v : s.2.side = .none := by rw [sb.noted.rest]; exact sd
    have k : s.2.lacking = [] := by_contra fun q => by
      obtain ⟨e, he, hh⟩ := sb.first q
      obtain ⟨e', he', hh', -⟩ := hF.start
      rw [l1] at he; cases Option.some.inj (he.symm.trans he'); exact hh hh'
    rw [incoming_eq, if_neg fun q : Waits c => (nomatch md.symm.trans q.1), if_neg (by rw [md]; nofun), if_neg (by rw [sd]; nofun)]
    show (if s.2.side = _ then _ else if s.2.side = _ ∧ Short s.2 _ then _ else Party.dispatch _ _ _ _ _ _ s.2 s.1 : Event × Lead).2 = _
    rw [if_neg (by rw [v]; nofun), if_neg fun q => q.2.2.1 k, Party.dispatch, m]
    refine congrArg Prod.snd (if_pos (.inl ?_))
    refine (congrArg List.length (List.filter_eq_nil_iff.2 fun y hy q => no y hy (of_decide_eq_true q))).trans_lt ?_
    show 0 < s.2.task.who.T
    rw [sb.noted.rest]; show 0 < c.task.who.T; rw [tk]; decide
  refine ⟨f, c, xs, ms [4], l0, .collect [(4, some [0])] xs (ms [4]) fr (fun i hi => .inl ⟨rfl, fun b hb => absurd ?_ hi⟩)
    (fun _ j _ _ => ⟨0, fun _ => by simp, fun i _ _ k hk => ?_⟩) (fun s => nomatch md.symm.trans s), ?_⟩
  · simp_all [scene]
  · have := congrArg List.length hk.2
    rw [show Lead.incoming _ _ _ _ _ _ c _ = (scene H E Ends assemble [4]).incoming c _ from rfl, e, Lead.brought,
      show (Lead.fail (Lead.name _ _)).2.log[1]? = none from List.getElem?_eq_none (sb.noted.length.trans l1).le] at this
    simp [scene, named, zeros, cut] at this
  · rw [e]
    exact marks_mem _ _ (i := 4) (List.mem_map_of_mem (List.mem_filter.2 ⟨four, decide_eq_true (no _ four)⟩)) (by rw [sb.noted.lengths.1, ll]; decide)
/-- A book of four parties with one objection, of party 1 to dealer `j`. -/
def objecting (j : Fin 256) : Book := ⟨.replicate 4 false, .replicate 4 false, .replicate 4 false, [1 :: j :: zeros sigBytes]⟩
/-- Objections to two dealers pass `f = 1` at the merge, and the same objection twice does not. -/
theorem merged : [1].length ≤ keyTask.who.f ∧ (∀ j, (objecting j).Fair [1] keyTask) ∧
    ((objecting 3).merge (objecting 4) keyTask.who.f).lied = [true, false, false, false] ∧
    ((objecting 4).merge (objecting 4) keyTask.who.f).lied = [false, false, false, false] := by
  have f : keyTask.who.f = 1 := rfl
  refine ⟨le_rfl, fun j => ⟨⟨rfl, rfl, rfl, by simp [objecting, zeros, add_comm, ← add_assoc], by simp [objecting]⟩, fun i _ _ => ?_,
    by simp [objecting]⟩, ?_, ?_⟩
  · simp only [objecting, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · rw [f]; simp [Book.merge, objecting, List.countP_eq_length_filter, (List.merge_perm_append _).filter _ |>.length_eq]
  · rw [f]; simp [Book.merge, objecting]
end Gyre.Party.Witness
