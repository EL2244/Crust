import HostLayer.StateIsCache
import HostLayer.BlockBodyReading
import LedgerRules.Upgrades
import LedgerRules.StaticMemoCredit
/-! Laws of the host core for the design with the static-memo model: held = credit; advice is blind; an approval dies. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open List LedgerRules.ChainCircuits
theorem box_nodup {S : Sys} {k : S.K} : ∀ ch, ((boxOf k ch).map (S.nid ·.x)).Nodup
  | [] => nodup_nil
  | b :: ch => by
    have i : (((boxOf k ch).map (·.mark k b (ch.length + 1))).map (S.nid ·.x)).Nodup := by
      simpa only [map_map, Function.comp_def, mark_x] using box_nodup (k := k) ch
    rw [boxOf, grow]; generalize (boxOf k ch).map _ = box at i
    induction S.scan k b generalizing box with
    | nil => exact i
    | cons x xs ih =>
      refine ih _ ?_; unfold learn; split <;> rename_i h
      · exact i
      · rw [map_append, nodup_append]; refine ⟨i, by simp, fun a m c n e => h ?_⟩
        obtain ⟨y, my, rfl⟩ := mem_map.1 m; simp at n; exact any_eq_true.2 ⟨y, my, by simp [e, n]⟩
theorem nd_erase [DecidableEq α] : ∀ n (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [eraseDups_cons, nodup_cons]
    exact ⟨by simp, nd_erase n _ (Nat.le_trans (length_filter_le ..) (by simpa using h))⟩
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {sch : Sched} {ch : List (MB W)} {s : ChainCircuits.St W (Hs.S W)}
def prs (b : Blk W) : List (U × W × W) := b.flatten.flatMap fun y => y.1.pairs.map (y.1.x, ·)
/-- a block as a host keeps it (packs, or bodies alone; mints as empty bodies) against the true block -/
def Kept (b : Blk W) (m : MB W) : Prop := (∀ g, g ∈ prs b ↔ g ∈ prs m.1) ∧ ∀ w, w ∈ b.leaves ↔ w ∈ m.1.leaves ++ m.2
def KeptL (bs : List (Blk W)) (ch : List (MB W)) : Prop := (∀ b ∈ bs, ∃ m ∈ ch, Kept b m) ∧ ∀ m ∈ ch, ∃ b ∈ bs, Kept b m
theorem x_mono {a b} (h : a ≤ b) : P.x a ≤ P.x b := Nat.div_le_div_right (by omega)
theorem idx_le (ok : ∀ t, (P.re (sch t).1).Ok) (c : ChainS o P Hs sch ch s) :
    s.n = ch.length ∧ (∀ y ∈ s.ancs, y.1 ≤ s.n) ∧ ∀ m ∈ ch, ∀ g ∈ prs m.1, g.1.toNat ≤ P.x ch.length := by
  induction c with
  | nil => simp [genesis]
  | @cons ch s b s' _ a ih =>
    obtain ⟨-, k, hs, -, rfl⟩ := (apply_iff (ok _)).1 a
    refine ⟨congrArg (· + 1) ih.1, fun y m => ?_, fun m mm g mg => ?_⟩
    · rcases mem_cons.1 m with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (ih.2.1 y (mem_filter.1 m).1)
    · rcases mem_cons.1 mm with rfl | mm
      · obtain ⟨y, my, mg⟩ := mem_flatMap.1 mg; obtain ⟨_, _, rfl⟩ := mem_map.1 mg
        have k := k y my; simp only [ChainCircuits.St.cks, forall_mem_cons, decide_eq_true_eq, contains_iff_mem] at k
        have := ih.2.1 _ k.2.2.2.2.2.2.2.1
        exact Nat.le_trans k.2.2.2.2.2.2.1 (x_mono (P := P) (by have := ih.1; simp; omega))
      · exact Nat.le_trans (ih.2.2 m mm g mg) (x_mono (Nat.le_succ _))
theorem hitK_false {k b m} : hitK o P Hs k b m = false ↔ ∀ g ∈ prs b, g.2.1 ≠ Hs.Nf (val o) (k.mkk o P m) g.1 := by
  simp only [hitK, prs, any_eq_false, mem_flatMap, mem_map, Bool.and_eq_true, any_eq_true, beq_iff_eq]
  refine ⟨fun h g ⟨y, my, u, mu, e⟩ q => h y my ⟨by cases p : y.1.pairs <;> simp_all, u, mu, by subst e; exact q⟩, fun h y my ⟨_, u, mu, q⟩ => h _ ⟨y, my, u, mu, rfl⟩ q⟩
theorem live_iff (ok : ∀ t, (P.re (sch t).1).Ok) (c : ChainS o P Hs sch ch s) {mk} :
    (archS o P Hs sch ch).live o P Hs mk = true ↔ ∀ m ∈ ch, ∀ g ∈ prs m.1, g.2.1 ≠ Hs.Nf (val o) mk g.1 := by
  have i := (idx_le ok c).2.2
  simp only [Arch.live, c.arch.2.1, viewsM, all_eq_true, mem_map, mem_reverse, length_map, length_reverse, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Blk.view, mem_flatMap, bne_iff_ne]
  refine forall₂_congr fun m mm => ⟨fun h g mg q => ?_, fun h g y my u mu e q => ?_⟩
  · have l := i m mm g mg; obtain ⟨y, my, mg⟩ := mem_flatMap.1 mg; obtain ⟨u, mu, rfl⟩ := mem_map.1 mg
    exact h _ y my u mu rfl (by simp [getElem?_range (Nat.lt_succ_of_le l)]; exact q.symm)
  · subst e; have mg : (y.1.x, u) ∈ prs m.1 := mem_flatMap.2 ⟨y, my, mem_map_of_mem mu⟩
    simp [getElem?_range (Nat.lt_succ_of_le (i m mm _ mg))] at q; exact h _ mg q.symm
/-- the model's accept, on any schedule and with mints, read off the kept bodies -/
theorem accept_kept (ok : ∀ t, (P.re (sch t).1).Ok) (c : ChainS o P Hs sch ch s) {bs} (h : KeptL bs ch) {k m} :
    accept o P Hs (archS o P Hs sch ch) k m = true ↔ m.pk = k.pk o P ∧ (∃ b ∈ bs, m.cm o ∈ b.leaves) ∧ ∀ b ∈ bs, hitK o P Hs k b m = false := by
  have on : ∀ c, P.off c = false := (ok 0).on
  simp only [accept, on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, live_iff ok c, c.arch.2.2, leavesM, any_eq_true, contains_iff_mem, hitK_false, and_assoc]
  refine and_congr Iff.rfl (and_congr ⟨fun ⟨l, ml, e⟩ => ?_, fun ⟨b, mb, e⟩ => ?_⟩ ⟨fun a b mb g mg => ?_, fun a u mu g mg => ?_⟩)
  · obtain ⟨u, mu, rfl⟩ := mem_map.1 ml; obtain ⟨b, mb, q⟩ := h.2 u (mem_reverse.1 mu); exact ⟨b, mb, (q.2 _).2 e⟩
  · obtain ⟨u, mu, q⟩ := h.1 b mb; exact ⟨_, mem_map_of_mem (mem_reverse.2 mu), (q.2 _).1 e⟩
  · obtain ⟨u, mu, q⟩ := h.1 b mb; exact a u mu g ((q.1 g).1 mg)
  · obtain ⟨b, mb, q⟩ := h.2 u mu; exact a b mb g ((q.1 g).2 mg)
theorem accept_re {X} (Q G) (a : Arch W X) : accept o (P.re Q) (Hs.re G) a = accept o P Hs a := rfl
variable (o P Hs) in
/-- a host system over the design: its blocks, notes and names read as the design's -/
structure IsK (S : Sys) (k : S.K) (blk : S.B → Blk W) (nt : S.N → Nat × Note W) (key : Nat → PK W) (f : Body W → List (Nat × Note W)) : Prop where
  hit : ∀ b x, S.hit k b x = hitK o P Hs (key (nt x).1) (blk b) (nt x).2
  scan : ∀ b, (S.scan k b).map nt = scanK o P (fun j => some (key j)) f (blk b)
  nid : ∀ x y, S.nid x = S.nid y ↔ (nt x).2.cm o = (nt y).2.cm o
variable (o P Hs) in
/-- the stateless wallet: all that the reader finds and the archive accepts (the form of the static-memo model's credit) -/
def creditF (key : Nat → PK W) (f : Body W → List (Nat × Note W)) (a : Arch W X) (bs : List (Blk W)) : List (Note W) :=
  (((bs.flatMap (·.flatten.flatMap (f ·.1))).filter fun y => accept o P Hs a (key y.1) y.2).map (·.2)).eraseDups
theorem mem_scanK {key : Nat → PK W} {f b x} : x ∈ scanK o P (fun j => some (key j)) f b ↔ ∃ y ∈ b.flatten, x ∈ f y.1 ∧ x.2.pk = (key x.1).pk o P ∧ x.2.cm o ∈ y.1.leaves := by
  simp only [scanK, mem_flatMap, mem_filter, Option.any_some, Bool.and_eq_true, beq_iff_eq, contains_iff_mem]
variable (o P) in
def Same (key : Nat → PK W) (x y : Nat × Note W) : Prop := x.2 = y.2 ∧ (key x.1).mkk o P x.2 = (key y.1).mkk o P y.2
variable (o) in
def sealC (k : PK W) (m : Note W) : List (Safe.Call W) :=
  [(DomainTagNumber.cm, [kOf (val o) m.rcm m.pk, m.psi, (val o).n m.v]), (DomainTagNumber.k, [m.rcm, m.pk]), (DomainTagNumber.pk, [k.hd o, o.H DomainTagNumber.nk [k.nk]]), (DomainTagNumber.nk, [k.nk])]
/-- one seal, one note and one nullifier key, unless the listed calls collide -/
theorem same_of_nc {D} (c : Safe.NC o.H (zero o) D) (n : Safe.NumInj o) (on : ∀ c, P.off c = false) {key : Nat → PK W} {x y : Nat × Note W}
    (a : sealC o (key x.1) x.2 ⊆ D) (b : sealC o (key y.1) y.2 ⊆ D) (p : x.2.pk = (key x.1).pk o P) (q : y.2.pk = (key y.1).pk o P)
    (e : x.2.cm o = y.2.cm o) : Same o P key x y := by
  simp only [sealC, cons_subset] at a b
  have e1 := (c.args a.1 b.1 e).2; simp only [cons.injEq, and_true] at e1
  have e2 := (c.args a.2.1 b.2.1 e1.1).2; simp only [cons.injEq, and_true] at e2
  have e0 : x.2 = y.2 := by have := (n.pk e1.2.2).1; obtain ⟨_, _, _, _, _⟩ := x; obtain ⟨_, _, _, _, _⟩ := y; simp_all
  have e3 := p.symm.trans (e2.2.trans q); simp only [PK.pk, u, on, Bool.false_eq_true, ite_false] at e3
  have e4 := (c.args a.2.2.1 b.2.2.1 e3).2; simp only [cons.injEq, and_true] at e4
  have e5 := (c.args a.2.2.2.1 b.2.2.2.1 e4.2).2; simp only [cons.injEq, and_true] at e5
  exact ⟨e0, by simp only [PK.mkk, e0, e4.1, e5]⟩
/-- held = credit. lf: the reader finds leaves of the body (scan_sound). one: two readings with one seal and good keys are one (else H collides). -/
theorem held_credit {S : Sys} {k blk nt key f} (I : IsK o P Hs S k blk nt key f) (ok : ∀ t, (P.re (sch t).1).Ok) (c : ChainS o P Hs sch ch s)
    (L : Ch S) (h : KeptL (L.map (blk ·.2)) ch) (lf : ∀ z ∈ L, ∀ y ∈ (blk z.2).flatten, ∀ x ∈ f y.1, x.2.cm o ∈ y.1.leaves) :
    (∀ e ∈ (viewOf k L).held, (nt e.x).2 ∈ creditF o P Hs key f (archS o P Hs sch ch) (L.map (blk ·.2))) ∧
    ((∀ z ∈ L, ∀ z' ∈ L, ∀ x ∈ S.scan k z.2, ∀ x' ∈ S.scan k z'.2, (nt x).2.cm o = (nt x').2.cm o → Same o P key (nt x) (nt x')) →
      ((viewOf k L).held.map fun e => (nt e.x).2).Perm (creditF o P Hs key f (archS o P Hs sch ch) (L.map (blk ·.2)))) := by
  obtain ⟨a, b⟩ := held_spec k L
  have sub : ∀ e ∈ (viewOf k L).held, (nt e.x).2 ∈ creditF o P Hs key f (archS o P Hs sch ch) (L.map (blk ·.2)) := fun e m => by
    obtain ⟨⟨z, mz, u⟩, v⟩ := a e m
    obtain ⟨y, my, q, pk, l⟩ := mem_scanK.1 (I.scan z.2 ▸ mem_map_of_mem (f := nt) u)
    refine mem_eraseDups.2 (mem_map_of_mem (mem_filter.2 ⟨mem_flatMap.2 ⟨_, mem_map_of_mem mz, mem_flatMap.2 ⟨y, my, q⟩⟩, (accept_kept ok c h).2
      ⟨pk, ⟨_, mem_map_of_mem mz, mem_flatMap.2 ⟨y, my, l⟩⟩, fun b mb => ?_⟩⟩))
    obtain ⟨t, mt, rfl⟩ := mem_map.1 mb; exact (I.hit ..).symm.trans (v t mt)
  refine ⟨sub, fun one => (perm_ext_iff_of_nodup ?_ (nd_erase _ _ (Nat.le_refl _))).2 fun m => ⟨fun g => ?_, fun g => ?_⟩⟩
  · have n := box_nodup (k := k) (L.map (·.2)); rw [nodup_iff_pairwise_ne, pairwise_map] at n ⊢
    rw [viewOf_eq]; exact (n.filter _).imp fun q e => q ((I.nid ..).2 (by rw [e]))
  · obtain ⟨e, me, rfl⟩ := mem_map.1 g; exact sub e me
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 (mem_eraseDups.1 g); obtain ⟨mx, ac⟩ := mem_filter.1 mx
    obtain ⟨_, mb, mx⟩ := mem_flatMap.1 mx; obtain ⟨z, mz, rfl⟩ := mem_map.1 mb; obtain ⟨y, my, mx⟩ := mem_flatMap.1 mx
    obtain ⟨pk, -, nh⟩ := (accept_kept ok c h).1 ac
    obtain ⟨x', mx', rfl⟩ := mem_map.1 (I.scan z.2 ▸ mem_scanK.2 ⟨y, my, mx, pk, lf z mz y my x mx⟩ : x ∈ (S.scan k z.2).map nt)
    obtain ⟨e, me, n, g⟩ := b z mz x' mx'
    obtain ⟨-, _, mb, u⟩ := (box_spec (k := k) (L.map (·.2))).1 e (by rwa [viewOf_eq] at me); obtain ⟨t, mt, rfl⟩ := mem_map.1 mb
    have q := one t mt z mz _ u _ mx' ((I.nid ..).1 n)
    exact mem_map.2 ⟨e, g fun r mr => by rw [I.hit, hitK, q.2]; exact nh _ (mem_map_of_mem mr), q.1⟩
/-- the static-memo model's reader on kept bodies (scanS): an empty body is a mint row -/
def rdS (X : PS W) (o : Ops W) (P : Par) (Pb : Body W → Par) (row : Body W → Nat × Nat × W × U) (au vr : W) (b : Body W) : List (Nat × Note W) :=
  (if b.n == 0 then (X.minted o P au vr (row b)).toList else X.scan o (Pb b) au vr b).map fun y => (y.j, y.nt)
theorem rdS_leaf {X : PS W} {Pb row au vr b x} (on : ∀ c, P.off c = false) (on' : ∀ c, (Pb b).off c = false)
    (mt : b.n = 0 → mintCm o (row b).2 ∈ b.leaves) (h : x ∈ rdS X o P Pb row au vr b) : x.2.cm o ∈ b.leaves := by
  obtain ⟨g, m, rfl⟩ := mem_map.1 h; split at m <;> rename_i z
  · obtain ⟨rfl, e⟩ := (PS.minted_iff on).1 (Option.mem_toList.1 m)
    have := mt (beq_iff_eq.1 z); rw [mintCm, ← e] at this; exact this
  · exact (PS.scan_sound on' m).2
/-- on one row of dials creditF is the static-memo model's credit -/
theorem creditF_payS {X : PS W} {row au vr Z} {a : Arch W Z} {bs : List (Blk W)} : (creditF o P Hs (pakV o au vr) (rdS X o P (fun _ => P) row au vr) a bs).Perm
    (credit o P Hs [X] au vr a (bs.map (·.map (·.filter (·.1.n != 0)))) (((bs.flatten.flatten.map (·.1)).filter (·.n == 0)).map row)) := by
  refine (perm_ext_iff_of_nodup (nd_erase _ _ (Nat.le_refl _)) (nd_erase _ _ (Nat.le_refl _))).2 fun m => ?_
  simp only [mem_eraseDups, mem_map, mem_filter, PS.mem_found, mem_singleton, exists_eq_left, mem_flatMap, rdS, mem_flatten]
  constructor
  · rintro ⟨_, ⟨⟨b, mb, y, ⟨k, mk, my⟩, g, mg, rfl⟩, ac⟩, rfl⟩
    refine ⟨g, ⟨?_, ac⟩, rfl⟩; split at mg <;> rename_i z
    · exact .inr ⟨_, ⟨y.1, ⟨⟨y, ⟨k, ⟨b, mb, mk⟩, my⟩, rfl⟩, z⟩, rfl⟩, Option.mem_toList.1 mg⟩
    · exact .inl ⟨_, ⟨b, mb, rfl⟩, y, ⟨_, mem_map_of_mem mk, mem_filter.2 ⟨my, by simpa using z⟩⟩, mg⟩
  · rintro ⟨g, ⟨⟨_, ⟨b, mb, rfl⟩, y, ⟨_, mk, my⟩, mg⟩ | ⟨_, ⟨_, ⟨⟨y, ⟨k, ⟨b, mb, mk⟩, my⟩, rfl⟩, z⟩, rfl⟩, mg⟩, ac⟩, rfl⟩
    · obtain ⟨k, mk', rfl⟩ := mem_map.1 mk; obtain ⟨my, z⟩ := mem_filter.1 my
      exact ⟨(g.j, g.nt), ⟨⟨b, mb, y, ⟨k, mk', my⟩, g, by rwa [ite_eq_right (by simpa using z)], rfl⟩, ac⟩, rfl⟩
    · exact ⟨(g.j, g.nt), ⟨⟨b, mb, y, ⟨k, mk, my⟩, g, by rw [ite_eq_left z]; exact Option.mem_toList.2 mg, rfl⟩, ac⟩, rfl⟩
theorem balance_eq {l l' : List (Note W)} (p : l.Perm l') : (l.map (·.v.toNat)).sum = (l'.map (·.v.toNat)).sum := (p.map _).sum_nat

theorem pth {c : Bool} {f : Option (Path W Bool)} {p u : Pos W U Bool} (h : (if c then f.map ({ p with path := · }) else some p) = some u) :
    ∃ t, u = { p with path := t } := by
  split at h
  · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨t, rfl⟩
  · cases h; exact ⟨_, rfl⟩
/-- advice is blind, forms: for every plan, any openings, paths, rows and spent tests: one length and one anchor word give one pack -/
theorem prove_blind {an an' : Anc W} {find hist live find' hist' live' nk p sig sig' fee x x'} (n : an.n = an'.n) (w : an.word o P = an'.word o P)
    (a : proveWith o P Hs an find hist live nk p sig fee = some x) (b : proveWith o P Hs an' find' hist' live' nk p sig' fee = some x') : x.1 = x'.1 := by
  have mm {α β γ : Type} {f g : α → Option β} (r : β → γ) (h : ∀ a x y, f a = some x → g a = some y → r x = r y) :
      ∀ {l : List α} {u v}, l.mapM f = some u → l.mapM g = some v → u.map r = v.map r := by
    intro l; induction l with
    | nil => intro u v a b; cases a; cases b; rfl
    | cons c l ih =>
      intro u v a b; simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a b
      obtain ⟨x, a1, _, a2, rfl⟩ := a; obtain ⟨y, b1, _, b2, rfl⟩ := b; rw [map_cons, map_cons, h _ _ _ a1 b1, ih a2 b2]
  rw [proveWith_eq] at a b
  obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨ws', hw', rfl⟩ := Option.map_eq_some_iff.1 b
  have e := mm (fun w : VWit W U Bool × SWit W U Bool => w.1.pos.map fun y => (y.g0 (val o) P Hs w.1.rho w.1.e, y.g1 (val o) P Hs w.1.rho w.1.e)) ?_
    (Option.filter_eq_some_iff.1 hw).1 (Option.filter_eq_some_iff.1 hw').1
  · simp only [Plan.body, flatMap_def, e, n, w]
  · rintro ⟨⟨c, hx, lk, pv⟩, i⟩ u v a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a b
    obtain ⟨q, a, _, _, rfl⟩ := a; obtain ⟨q', b, _, _, rfl⟩ := b
    rw [← n] at b ⊢; refine mm _ ?_ a b
    rintro ⟨bl, j⟩ u v a b
    obtain ⟨_, rfl⟩ := pth a; obtain ⟨_, rfl⟩ := pth b; rfl
/-- advice is blind, plans: the spent test can only refuse -/
theorem draft_blind {live live' ks x q z vs ca ln d d'} (a : draft o P live ks x q z vs ca ln = some d) (b : draft o P live' ks x q z vs ca ln = some d') : d = d' := by
  simp only [draft, Option.bind_eq_bind, Option.bind_eq_some_iff] at a b
  obtain ⟨_, _, a⟩ := a; obtain ⟨_, _, b⟩ := b; exact Option.some.inj (a.symm.trans b)
theorem part_blind {low ar ar' ks ch ch' q co r r'} (l : ch.length = ch'.length) (a : (coreAt o P Hs low ar).part ks () ch q co = some r)
    (b : (coreAt o P Hs low ar').part ks () ch' q co = some r') : r = r' := by
  obtain ⟨_, a1, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨_, b1, rfl⟩ := Option.map_eq_some_iff.1 b
  obtain ⟨d, a, e⟩ := Option.bind_eq_some_iff.1 a1; obtain ⟨d', b, e'⟩ := Option.bind_eq_some_iff.1 b1; erw [l] at a; cases draft_blind a b; cases e.symm.trans e'; rfl

/-- an approval dies: Hs.exp is monotone -/
theorem exp_mono (law : ChainCircuits.Sound o P Hs) {a b} (h : a ≤ b) : Hs.exp a ≤ Hs.exp b := by
  have := law.exp.2 a; have := law.exp.2 b; have := Nat.mul_le_mul_right P.E (Nat.add_le_add_right h 2); omega
theorem lives_anti {x1 l} (h : replan Hs (l + 1) x1 ([] : List W) [] = false) : replan Hs l x1 ([] : List W) [] = false := by
  simp [replan] at *; omega
/-- a body mined above a chain of length s.n, with a true V fact whose link holds x1: s.n ≤ exp x1, so lives -/
theorem mined_lives (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) {Au b ms s' y j ls w r} (a : apply o P Hs s b ms = .ok s') (m : y ∈ b.flatten)
    (t : R o P Hs Au (.v (y.1.vpub o P y.2.2 j)) (.v ls w) = some r) : s.n ≤ Hs.exp w.x1.toNat ∧ replan Hs s.n w.x1.toNat ([] : List W) [] = false := by
  have k := ((apply_iff hP).1 a).2.1 y m; simp only [ChainCircuits.St.cks, forall_mem_cons, decide_eq_true_eq] at k
  simp only [R, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at t
  obtain ⟨_, _, t, -⟩ := t; have v := (Safe.V_ok hP.on t.2).2
  have : y.1.x.toNat ≤ w.x1.toNat := UInt64.le_iff_toNat_le.1 ((show w.e = y.1.x from v.xe) ▸ v.win)
  have := Nat.le_trans k.2.2.2.2.2.1 (exp_mono law this); exact ⟨this, by simp [replan]; omega⟩
/-- a draft made at a tip of epoch x with expiry 0 carries x1 = x + win -/
theorem draft_x1 {live ks x q z vs ca ln d} (w : P.win ≠ 0) (t : q.ext.till = 0) (a : draft o P live ks x q z vs ca ln = some d) : d.x1.toNat = x + P.win.toNat := by
  simp only [draft, Option.bind_eq_bind, Option.bind_eq_some_iff, PS.gd, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨_, g, a⟩ := a; have g := g.1.1.1.2
  have e : d.x1 = .ofNat x + P.win := by
    have f {g : Option W} {k : W → Draft W} (h : g.bind (fun r => pure (k r)) = some d) : ∃ r, d = k r := by
      obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.1 h; exact ⟨r, (Option.some.inj h).symm⟩
    split at a
    · obtain ⟨_, rfl⟩ := f a; simp [w, t]
    · split at a <;> obtain ⟨_, rfl⟩ := f a <;> simp [w, t]
  rw [e, UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.size] at g; omega
theorem cells_x1 {co : Nat → W} {rho x1 fee} : ∀ {ls j s ow}, ∀ c ∈ mkCells P co rho x1 fee j s ow ls, c.x1 = x1
  | _ :: _, _, _, _, c, m => (mem_cons.1 m).elim (· ▸ rfl) (cells_x1 c)
/-- the file's x1, which lives reads, is the signed one of every cell (Safe.Shown.win binds a mined body to it) -/
theorem close_x1 {Au low ord p} {d : Draft W} (a : d.close o P Au low ord = some p) : p.dr.x1 = d.x1 ∧ ∀ c ∈ p.q.cells, c.x1 = d.x1 := by
  simp only [Draft.close, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a
  obtain ⟨_, _, _, _, rfl⟩ := a; exact ⟨rfl, cells_x1⟩
variable (P Hs) in
def horK (l : Nat) : Nat := Hs.exp ((l - 1) / P.E + P.win.toNat)
theorem horK_mono (law : ChainCircuits.Sound o P Hs) (a b) (h : a ≤ b) : horK P Hs a ≤ horK P Hs b :=
  exp_mono law (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)
/-- life of the doubt on a plan, for part and for any later closing of its draft (expiry 0; a public expiry ends the plan by till) -/
theorem part_life {low ar ks ch q co r l} (w : P.win ≠ 0) (t : (Req.ext q).till = 0) (a : (coreAt o P Hs low ar).part ks () ch q co = some r) {p : Plan W} (e : p.dr.x1 = r.1.dr.x1)
    (h : replan Hs l p.dr.x1.toNat ([] : List W) [] = false) : l ≤ horK P Hs ch.length := by
  obtain ⟨_, a1, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 a1
  rw [e, (close_x1 c).1, draft_x1 w t a] at h; simp [replan] at h; exact h
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.held_credit
#print axioms LedgerRules.HostCore.prove_blind
#print axioms LedgerRules.HostCore.mined_lives
