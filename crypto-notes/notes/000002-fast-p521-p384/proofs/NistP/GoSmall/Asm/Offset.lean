import NistP.GoSmall.Asm.Lemmas
import NistP.GoSmall.Check.Leaf
/-! # One run for all offsets into the planes: the proof of `split` -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

variable {env : Env} {p : Program}

theorem byPlace_mem : ∀ {l k e}, (byPlace l).get k = some e → e ∈ l
  | [], _, _, h => by simp [byPlace] at h
  | a :: r, k, e, h => by
    rw [byPlace, Trie.get_set] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (byPlace_mem h)

theorem underWith_sound (hl : Loaded env p) {uses c k f} (h : underWith p uses c k = some f) (F : Calls) (hF : ∀ i x, F.pre i x)
    (hu : ∀ u ∈ uses, u.Valid env p F) : Valid env p c (f.eval F) fun _ => True := by
  unfold underWith at h
  split at h
  · rename_i d g e
    split at h
    · rename_i k
      cases h
      simp only [weaker, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Option.any_eq_true] at k
      rw [← k.1.1]
      refine ((check_sound hl e hu).mono (fun x _ s hs => ?_) fun _ _ => rfl).weaken ?_
      · have := List.all_eq_true.1 k.2 s hs
        cases s <;> first | trivial | exact hF _ _ | cases this
      · simp only [Contract.coarser, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
        exact ⟨fun e m => (k.1.2.1 e m).imp id byPlace_mem, fun e m => let ⟨a, b, c⟩ := k.1.2.2 e m; ⟨a, byPlace_mem b, c⟩⟩
    · cases h
  · cases h

theorem under_sound (hl : Loaded env p) {c k f} (h : under p c k = some f) (F : Calls) : Valid env p c (f.eval F) fun _ => True := by
  obtain ⟨e, na⟩ := Option.filter_eq_some_iff.1 h
  exact (underWith_sound hl e (total f) (fun _ _ => trivial) nofun).mono (fun _ _ => trivial) fun x _ => noAsserts_eval na _ _ x

def shiftR (b d : Nat) (r : Region) : Region := if r.base = b then { r with lo := r.lo + 8 * d, hi := r.hi + 8 * d } else r
def shiftP (b d : Nat) : Place → Place
  | .cell a k => .cell a (if a = b then k + d else k)
  | x => x

/-- c is c0 with the window in the planes (base nD + 1) moved by d words, and the offsets on the stack larger by d. -/
structure Moved (nD d w : Nat) (offs : List (Nat × Nat)) (c0 c : Contract) : Prop where
  entry : c.entry = c0.entry
  regions : c.regions = c0.regions.map (shiftR (nD + 1) d)
  aligns : c.aligns = c0.aligns
  post : c.post = c0.post.map fun e => (shiftP (nD + 1) d e.1, e.2)
  exit : c.exit = c0.exit
  pub : c.pub = c0.pub
  pre : ∀ e ∈ c0.pre, e.1 ∉ args nD w offs → (shiftP (nD + 1) d e.1, e.2) ∈ c.pre
  planes : (.cell nD w, .ptr (nD + 1) 0) ∈ c.pre
  places : c.pre.map (·.1) = (c0.pre.map (·.1)).map (shiftP (nD + 1) d)
  offsets : ∀ e ∈ offs, (.cell nD e.1, .c (.ofNat 64 (e.2 + d))) ∈ c.pre

def lift (β : Nat → W) (b d : Nat) : Nat → W := fun a => if a = b then β a + .ofNat 64 (8 * d) else β a

theorem addr_lift (β : Nat → W) (b d a o : Nat) : addr (lift β b d) a o = addr β a (if a = b then o + 8 * d else o) := by
  unfold addr lift; split
  · rw [plus, Nat.add_comm]
  · rfl

theorem apart_is {β : Nat → W} {b d v x y w} (h : apart b v = true) : Val.Is env (lift β b d) x y v w ↔ v.Is env β x y w := by
  cases v <;> try rfl
  simp only [apart, bne_iff_ne] at h
  simp [Val.Is, lift, h]

theorem shift_has {b d a o} {r : Region} : (shiftR b d r).Has a (if a = b then o + 8 * d else o) ↔ r.Has a o := by
  unfold shiftR Region.Has
  split <;> split <;> simp_all <;> omega

theorem shift_all {c0 c : Contract} {d} (h : c.regions = c0.regions.map (shiftR (p.data.length + 1) d)) :
    c.all p = (c0.all p).map (shiftR (p.data.length + 1) d) := by
  rw [Contract.all, Contract.all, List.map_append, h]
  congr 1
  refine (List.map_id _).symm.trans (List.map_congr_left fun r hr => ?_)
  obtain ⟨j, x, e, rfl⟩ := Abi.mem_dataRegions hr
  have := (List.getElem?_eq_some_iff.1 e).1
  exact (if_neg (by dsimp only; omega)).symm

theorem shift_cell {β : Nat → W} {b d rs m a k w} :
    CellIs β (rs.map (shiftR b d)) m a (if a = b then k + d else k) w ↔ CellIs (lift β b d) rs m a k w := by
  have e (j) : 8 * (if a = b then k + d else k) + j = if a = b then 8 * k + j + 8 * d else 8 * k + j := by split <;> omega
  simp only [CellIs, List.forall_mem_map, addr_lift, e, shift_has]

theorem shift_place {β : Nat → W} {b d rs x y s} {e : Place × Val} (h : apart b e.2 = true) :
    Place.Is env β (rs.map (shiftR b d)) x y s (shiftP b d e.1, e.2) ↔ Place.Is env (lift β b d) rs x y s e := by
  obtain ⟨_ | _, v⟩ := e
  · exact (apart_is h).symm
  · simp only [Place.Is, shiftP, shift_cell, apart_is h]

theorem offsets_eval (F : Calls) (w : W) (d : Nat) (more : List W) : ∀ offs : List (Nat × Nat), offs.length = 1 ∨ offs.length = 2 → ∀ j e, offs[j]? = some e →
    ((offsets offs.length).eval F (w :: offs.map (fun e => .ofNat 64 (e.2 + d)) ++ more)).getD j 0 = w + .ofNat 64 (8 * (e.2 + d)) := by
  have s (i : Nat) : Op.eval .shl (BitVec.ofNat 64 i) 3 0 = BitVec.ofNat 64 (8 * i) := BitVec.eq_of_toNat_eq (by
    simp [Op.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
  intro offs h j e he
  rw [← s]
  match offs, h, j, he with
  | [_], _, 0, rfl => rfl
  | [_, _], _, 0, rfl => rfl
  | [_, _], _, 1, rfl => rfl

theorem lift_toNat {c0 c : Contract} {β d} (h : c.regions = c0.regions.map (shiftR (p.data.length + 1) d)) (L : Layout env p c β)
    (ne : ∀ r ∈ c0.regions, r.lo < r.hi) {r} (hr : r ∈ c0.all p) :
    (lift β (p.data.length + 1) d r.base).toNat + r.lo = (β r.base).toNat + (shiftR (p.data.length + 1) d r).lo ∧
    (lift β (p.data.length + 1) d r.base).toNat + r.hi = (β r.base).toNat + (shiftR (p.data.length + 1) d r).hi ∧
    (shiftR (p.data.length + 1) d r).base = r.base ∧ (shiftR (p.data.length + 1) d r).w = r.w := by
  have nw := L.nowrap _ (shift_all h ▸ List.mem_map_of_mem hr)
  unfold lift shiftR at *
  split
  · rename_i e
    have : r.lo < r.hi := by
      rcases List.mem_append.1 hr with m | m
      · obtain ⟨j, x, e', rfl⟩ := Abi.mem_dataRegions m
        have := (List.getElem?_eq_some_iff.1 e').1
        dsimp only at e; omega
      · exact ne r m
    rw [if_pos e] at nw
    dsimp only at nw ⊢
    rw [toNat_plus (by omega)]
    exact ⟨by omega, by omega, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem split_sound (hl : Loaded env p) {S : Split} {c0 c f d} (h : split p S c0 = some f) (M : Moved p.data.length d S.w S.offs c0 c) (F : Calls) :
    Valid env p c (f.eval F) fun _ => True := by
  unfold split at h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i H g eH
  split at h
  case isFalse => cases h
  rename_i k
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩, k15⟩, k16⟩ := k
  obtain ⟨T1, V1⟩ := (check_sound hl eH (F := F) nofun).mono (P' := fun _ => True) (fun x _ => noAsserts_pre k7 F x) fun _ _ => rfl
  obtain ⟨T2, V2⟩ := under_sound hl h F
  simp only [Split.job] at k2 k4
  generalize hn : p.data.length = nD at *
  let os : List W := S.offs.map fun e => .ofNat 64 (e.2 + d)
  refine ⟨fun β y => T1 β (β (nD + 1) :: os) ++ T2 (lift β (nD + 1) d) y, fun β x s u L P _ => ?_⟩
  let β' := lift β (nD + 1) d
  let x1 := β (nD + 1) :: os ++ S.keep.map fun e => x.getD e.2 0
  have all : c.all p = (c0.all p).map (shiftR (nD + 1) d) := hn ▸ shift_all (hn ▸ M.regions)
  have num {r} (hr : r ∈ c0.all p) := hn ▸ lift_toNat (hn ▸ M.regions) L (fun r hr => (k12 r hr).1) hr
  have sub (r) (hr : r ∈ H.all p) : r ∈ c.all p := by
    rcases List.mem_append.1 hr with m | m
    · exact List.mem_append_left _ m
    · rw [k2, List.mem_filter, beq_iff_eq] at m
      refine List.mem_append_right _ (M.regions ▸ List.mem_map.2 ⟨r, m.1, if_neg (by omega)⟩)
  have stack (r) (hr : r ∈ c0.all p) (b : r.base = nD) : r ∈ H.all p := by
    rcases List.mem_append.1 hr with m | m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (k2 ▸ List.mem_filter.2 ⟨m, by simpa using b⟩)
  have down {e : Place × Val} {x y} (h : Place.Is env β (c.all p) x y s e) : Place.Is env β (H.all p) x y s e := by
    obtain ⟨_ | _, v⟩ := e
    · exact h
    · exact h.imp fun w h => ⟨h.1, fun r hr => h.2 r (sub r hr)⟩
  have fix {pl : Place} (h : onStack nD pl = true) : shiftP (nD + 1) d pl = pl := by
    cases pl <;> simp_all [shiftP, onStack]
  have L1 : Layout env p H β := ⟨L.data, fun r hr => L.nowrap r (sub r hr), by rw [k3]; nofun, fun r hr r' hr' => L.sep r (sub r hr) r' (sub r' hr')⟩
  have len : (args nD S.w S.offs).length = 1 + S.offs.length := by simp [args, Nat.add_comm]
  have P1 : H.Pre env p β x1 s := by
    refine ⟨by rw [k1, ← M.entry]; exact P.rip, P.data, fun e he => ?_⟩
    rw [k4] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨⟨pl, i⟩, hi, rfl⟩ := List.mem_map.1 he
      rw [List.mem_zipIdx_iff_getElem?] at hi
      dsimp only at hi ⊢
      match i, hi with
      | 0, hi =>
        cases hi
        obtain ⟨w, a, b⟩ := down (P.places _ M.planes)
        exact ⟨w, by simpa [Val.Is, x1] using a, b⟩
      | i + 1, hi =>
        simp only [args, List.cons_append, List.getElem?_cons_succ] at hi
        by_cases lt : i < S.offs.length
        · rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, List.getElem?_eq_getElem lt] at hi
          cases hi
          obtain ⟨w, a, b⟩ := down (P.places _ (M.offsets _ (List.getElem_mem lt)))
          exact ⟨w, by simpa [Val.Is, x1, os, List.getElem?_append_left, lt] using a, b⟩
        · rw [List.getElem?_append_right (by simpa using lt), List.getElem?_map, List.length_map, Option.map_eq_some_iff] at hi
          obtain ⟨e, hk, rfl⟩ := hi
          have m := k16 e (List.mem_of_getElem? hk)
          have := P.places _ (M.pre _ m (by simp [args]))
          refine Eq.trans this ?_
          simp only [x1, List.cons_append, List.getD_eq_getElem?_getD]
          rw [List.getElem?_cons_succ, List.getElem?_append_right (by simpa [os] using lt), List.getElem?_map, show os.length = S.offs.length from List.length_map _, hk]; rfl
    · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at he
      have := down (P.places _ (M.pre e he.1 he.2.2))
      rw [fix he.2.1.2] at this
      obtain ⟨_ | _, v⟩ := e
      · exact closed_is he.2.1.1 this
      · exact this.imp fun w h => ⟨closed_is he.2.1.1 h.1, h.2⟩
  obtain ⟨n1, s1, r1, Q1, E1⟩ := V1 β x1 s u L1 P1 trivial
  have pub1 : H.pub.map (x1.getD · 0) = β (nD + 1) :: os := by
    rw [k5]
    refine List.ext_getElem (by simp [os, Nat.add_comm]) fun i a b => ?_
    simp only [List.getElem_map, List.getElem_range, x1, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left b, List.getElem?_eq_getElem b, Option.getD_some]
  rw [pub1] at r1 E1
  rw [sameFn_sound (Inlines.nil _) k9] at Q1
  -- what the first part leaves alone
  have same (r) (hr : r ∈ c.all p) (o) (ho : r.Has r.base o) (no : ∀ v, r.base = nD → (Place.cell nD (o / 8), v) ∉ H.post) :
      s1.mem (addr β r.base o) = s.mem (addr β r.base o) := by
    refine (Q1.mem _).resolve_right fun ⟨r', hr', w, o', ho', e, v, hv⟩ => ?_
    have m' := sub r' (List.mem_append_right _ hr')
    have b' : r'.base = nD := by rw [k2] at hr'; simpa using (List.mem_filter.1 hr').2
    have n1 := L.nowrap r hr; have n2 := L.nowrap r' m'
    obtain ⟨_, a1, a2⟩ := ho; obtain ⟨_, a3, a4⟩ := ho'
    have := plus_inj (by omega) (by omega) e
    by_cases q : r'.base = r.base
    · rw [q] at this hv
      exact no v (q ▸ b') (by rw [show o = o' by omega, ← b', q]; exact hv)
    · have := L.sep r' m' r hr w q; omega
  have L2 : Layout env p (S.rest nD c0 H.post) β' := by
    refine ⟨fun j x e => ?_, fun r hr => ?_, by show ∀ a ∈ c0.aligns, _; rw [k11]; nofun, fun r hr r' hr' w ne => ?_⟩
    · have := (List.getElem?_eq_some_iff.1 e).1
      rw [show β' j = β j from if_neg (by omega)]; exact L.data j x e
    · have a := num (r := r) hr
      have := L.nowrap _ (all ▸ List.mem_map_of_mem (show r ∈ c0.all p from hr))
      rw [a.2.2.1] at this; show (lift β (nD + 1) d r.base).toNat + r.hi ≤ _; omega
    · have a := num (r := r) hr; have b := num (r := r') hr'
      have := L.sep _ (all ▸ List.mem_map_of_mem (show r ∈ c0.all p from hr)) _ (all ▸ List.mem_map_of_mem (show r' ∈ c0.all p from hr'))
        (a.2.2.2.trans w) (by rw [a.2.2.1, b.2.2.1]; exact ne)
      rw [a.2.2.1, b.2.2.1] at this
      show (lift β (nD + 1) d r.base).toNat + r.hi ≤ (lift β (nD + 1) d r'.base).toNat + r'.lo ∨ (lift β (nD + 1) d r'.base).toNat + r'.hi ≤ (lift β (nD + 1) d r.base).toNat + r.lo
      omega
  have P2 : (S.rest nD c0 H.post).Pre env p β' x s1 := by
    refine ⟨by have := Q1.rip; rwa [k6] at this, fun j y e o ho => ?_, fun e he => ?_⟩
    · have lt := (List.getElem?_eq_some_iff.1 e).1
      rw [addr_lift, if_neg (by omega), ← P.data j y e o ho]
      have := same _ (List.mem_append_left _ (Abi.dataRegions_mem (k := 0) e)) o ⟨rfl, Nat.zero_le _, ho⟩ fun _ b => by dsimp only at b; omega
      simpa using this
    · show Place.Is env β' (c0.all p) x [] s1 e
      rcases List.mem_append.1 he with he | he
      · obtain ⟨⟨pl, v⟩, m, q⟩ := List.mem_filterMap.1 he
        obtain ⟨v', q', rfl⟩ := Option.map_eq_some_iff.1 q
        have val (w) (h : v.Is env β x1 ((offsets S.offs.length).eval F x1) w) : v'.Is env β' x [] w := by
          replace q : S.after nD v = some v' := q'
          unfold Split.after at q
          split at q
          · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 q
            rw [show w = _ from h, offsets_eval F _ d _ _ k8 _ _ ha]
            simp only [Val.Is, β', lift, if_true, plus]; congr 2; omega
          · split at q
            · rename_i i _ le
              obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 q
              rw [show w = _ from h]
              simp only [Val.Is, x1, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by simp [os]; omega), List.getElem?_map,
                show i - (β (nD + 1) :: os).length = i - (1 + S.offs.length) by simp [os, Nat.add_comm], ha]; rfl
            · cases q
          · split at q
            · rename_i a; cases q
              rw [Bool.and_eq_true] at a
              exact (apart_is a.2).2 (closed_is a.1 h)
            · cases q
        have := Q1.places _ m
        cases pl with
        | reg l => exact val _ this
        | cell a k =>
          obtain ⟨w, h1, h2⟩ := this
          have : a = nD := by simpa [onStack] using (k10 _ m).1
          subst this
          exact ⟨w, val w h1, fun r hr j hj ha => by rw [addr_lift, if_neg (by omega)]; exact h2 r (stack r hr ha.1) j hj ha⟩
      · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true, bne_iff_ne] at he
        obtain ⟨m, na, fr⟩ := he
        rw [← shift_place ((k15 e m).resolve_left na), ← all]
        have := P.places _ (M.pre e m na)
        obtain ⟨_ | ⟨a, k⟩, v⟩ := e
        · rename_i l
          show v.Is env β x [] (s1.reg l)
          rw [Q1.regs l fun v hv => fr _ hv rfl]; exact this
        · refine this.imp fun w h => ⟨h.1, fun r hr j hj ha => ?_⟩
          rw [← h.2 r hr j hj ha, ← ha.1]
          refine same r hr _ (ha.1 ▸ ha) fun v b hv => fr _ hv ?_
          rw [← ha.1, b, if_neg (by omega)]; dsimp only; congr 1; omega
  obtain ⟨n2, s2, r2, Q2, E2⟩ := V2 β' x s1 (fun i => u (i + n1)) L2 P2 trivial
  rw [show (S.rest nD c0 H.post).pub = c.pub from M.pub.symm] at r2 E2
  have named (e) (he : e ∈ H.post) : ∃ v, (e.1, v) ∈ c.post := by
    obtain ⟨on, e', m, q⟩ := k10 e he
    exact ⟨e'.2, M.post ▸ List.mem_map.2 ⟨e', m, by rw [q, fix on]⟩⟩
  refine ⟨_, s2, Abi.run_append env _ _ u _ _ _ _ _ r1 r2, ⟨?_, fun e he => ?_, fun l hn => ?_, fun a => ?_⟩, fun e he => ?_⟩
  · rw [M.exit]; exact (apart_is k13).1 Q2.rip
  · rw [M.post] at he
    obtain ⟨e, m, rfl⟩ := List.mem_map.1 he
    rw [all, shift_place (k14 e m)]; exact Q2.places e m
  · rw [Q2.regs l fun v hv => hn v (M.post ▸ List.mem_map.2 ⟨_, hv, rfl⟩), Q1.regs l fun v hv => (named _ hv).elim hn]
  · rcases Q2.mem a with e | ⟨r, hr, w, o, ho, e, v, hv⟩
    · rw [e]
      refine (Q1.mem a).imp id fun ⟨r, hr, w, o, ho, e, v, hv⟩ => ⟨r, ?_, w, o, ho, e, named _ hv⟩
      rw [k2, List.mem_filter, beq_iff_eq] at hr
      exact M.regions ▸ List.mem_map.2 ⟨r, hr.1, if_neg (by omega)⟩
    · have b := num (r := r) (List.mem_append_right _ hr)
      refine .inr ⟨_, M.regions ▸ List.mem_map_of_mem (show r ∈ c0.regions from hr), b.2.2.2.trans w, _, b.2.2.1 ▸ shift_has.2 ho,
        by rw [e, addr_lift, b.2.2.1], v, ?_⟩
      rw [M.post, b.2.2.1]
      refine List.mem_map.2 ⟨_, hv, ?_⟩
      simp only [shiftP]; congr 2; split <;> omega
  · rcases List.mem_append.1 he with he | he
    · exact (E1 e he).imp id fun ⟨r, hr, h⟩ => ⟨r, sub r hr, h⟩
    · refine (E2 e he).imp id fun ⟨r, hr, o, l1, l2, a, w⟩ => ?_
      have b := num (r := r) hr
      refine ⟨_, all ▸ List.mem_map_of_mem (show r ∈ c0.all p from hr), if r.base = nD + 1 then o + 8 * d else o, ?_, ?_, by rw [a, addr_lift, b.2.2.1],
        fun h => b.2.2.2.trans (w h)⟩ <;> unfold shiftR <;> split <;> (try dsimp only) <;> omega

/-! The four forms of contract -/

def cellsOf (nD : Nat) (all : Bool) : Param × Nat → List Place
  | (.buf rs w, i) => if all || w then rs.flatMap fun r => (List.range' r.1 r.2).map (Place.cell (nD + 1 + i)) else []
  | _ => []
def regionsOf (nD : Nat) : Param × Nat → List Region
  | (.buf rs w, i) => rs.map fun r => ⟨nD + 1 + i, 8 * r.1, 8 * (r.1 + r.2), w⟩
  | (.words l, i) => [⟨nD + 1 + i, 0, 8 * l.length, false⟩]
  | _ => []
def argsOf (nD : Nat) : Param × Nat → List (Place × Val)
  | (.word v, i) => [(.cell nD (i + 1), .c (.ofNat 64 v))]
  | (.buf .., i) => [(.cell nD (i + 1), .ptr (nD + 1 + i) 0)]
  | (.words l, i) => (.cell nD (i + 1), .ptr (nD + 1 + i) 0) :: l.zipIdx.map fun e => (.cell (nD + 1 + i) e.2, .c e.1)
  | _ => []

theorem leaf_eq (nD e ps) : leaf false nD e ps =
    ⟨e, ⟨nD, 0, 8 * (ps.length + 1), false⟩ :: ps.zipIdx.flatMap (regionsOf nD), [],
      (.reg 4, .ptr nD 0) :: ps.zipIdx.flatMap (argsOf nD) ++ (ps.zipIdx.flatMap (cellsOf nD true) ++ [Place.cell nD 0]).zipIdx.map fun e => (e.1, .inp e.2),
      (ps.zipIdx.flatMap (cellsOf nD false)).zipIdx.map (fun e => (e.1, .out e.2)) ++ (.reg 4, .ptr nD 8) :: regs uppers ++
        ((List.range Loc.count).filter (![4, 5, Loc.mxcsr].contains ·)).map fun l => (.reg l, .any),
      .inp (ps.zipIdx.flatMap (cellsOf nD true)).length, []⟩ := rfl

theorem fix_flat {α β : Type} {l : List α} {F : α → List β} {f : β → β} (h : ∀ x ∈ l, ∀ y ∈ F x, f y = y) : (l.flatMap F).map f = l.flatMap F :=
  (List.map_congr_left fun y hy => let ⟨x, a, b⟩ := List.mem_flatMap.1 hy; h x a y b).trans (List.map_id _)

theorem leaf_moved (nD e d : Nat) (rs : List (Nat × Nat)) (rest : List Param) (ws : List Nat) (h : ws.length = 1 ∨ ws.length = 2) :
    Moved nD d 1 ((ws.zipIdx 2).map fun x => (x.2, x.1)) (leaf false nD e (.buf rs true :: ws.map .word ++ rest))
      (leaf false nD e (.buf (rs.map fun r => (r.1 + d, r.2)) true :: ws.map (fun a => .word (a + d)) ++ rest)) := by
  have far {k x} (hx : x ∈ rest.zipIdx (k + 1)) : x.2 ≠ 0 := by have := (List.mem_zipIdx hx).1; omega
  have R (k) : ((rest.zipIdx (k + 1)).flatMap (regionsOf nD)).map (shiftR (nD + 1) d) = _ := fix_flat fun x hx y hy => by
    have := far hx
    obtain ⟨_ | _ | _ | _, i⟩ := x <;> simp only [regionsOf, List.mem_map, List.mem_singleton, List.not_mem_nil] at hy
    · subst hy; exact if_neg (by simpa)
    · obtain ⟨_, _, rfl⟩ := hy; exact if_neg (by simpa)
  have C (k a) : ((rest.zipIdx (k + 1)).flatMap (cellsOf nD a)).map (shiftP (nD + 1) d) = _ := fix_flat fun x hx y hy => by
    have := far hx
    obtain ⟨_ | _ | _ | _, i⟩ := x <;> simp only [cellsOf, List.not_mem_nil] at hy
    split at hy
    · simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨_, _, _, _, rfl⟩ := hy
      simp only [shiftP]; rw [if_neg (by simpa)]
    · cases hy
  have A (k) : ∀ y ∈ (rest.zipIdx (k + 1)).flatMap (argsOf nD), shiftP (nD + 1) d y.1 = y.1 := fun y hy => by
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    have := far hx
    obtain ⟨_ | _ | _ | _, i⟩ := x <;> simp only [argsOf, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
    · subst hy; simp [shiftP]
    · rcases hy with rfl | ⟨_, _, rfl⟩
      · simp [shiftP]
      · simp only [shiftP]; rw [if_neg (by simpa)]
    · subst hy; simp [shiftP]
  have R0 : regionsOf nD (.buf (rs.map fun r => (r.1 + d, r.2)) true, 0) = (regionsOf nD (.buf rs true, 0)).map (shiftR (nD + 1) d) := by
    simp only [regionsOf, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp [shiftR]; omega
  have C0 (a) : cellsOf nD a (.buf (rs.map fun r => (r.1 + d, r.2)) true, 0) = (cellsOf nD a (.buf rs true, 0)).map (shiftP (nD + 1) d) := by
    simp only [cellsOf, Bool.or_true, if_true, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun k _ => List.ext_getElem (by simp) fun i _ _ => ?_
    simp [shiftP]; omega
  have cells (a) : (Param.buf (rs.map fun r => (r.1 + d, r.2)) true :: ws.map (fun a => .word (a + d)) ++ rest).zipIdx.flatMap (cellsOf nD a) =
      ((Param.buf rs true :: ws.map .word ++ rest).zipIdx.flatMap (cellsOf nD a)).map (shiftP (nD + 1) d) := by
    match ws, h with
    | [_], _ | [_, _], _ => simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipIdx_cons, List.flatMap_cons, List.map_append, C0, C]; rfl
  rw [leaf_eq, leaf_eq]
  refine ⟨rfl, ?_, rfl, ?_, by simp only [cells, List.length_map], rfl, fun x hx na => ?_, ?_, ?_, ?_⟩
  · match ws, h with
    | [_], _ | [_, _], _ =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipIdx_cons, List.flatMap_cons, List.map_append, R0, R, List.length_cons]
      simp [shiftR, regionsOf]
  · simp only [cells, List.zipIdx_map, List.map_map, List.map_append, List.map_cons, regs]; rfl
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx | hx
    · exact .inl rfl
    · refine .inr (.inl ?_)
      match ws, h with
      | [_], _ =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipIdx_cons, List.flatMap_cons, List.mem_append, argsOf,
          List.mem_cons, List.not_mem_nil, or_false, args, List.zipIdx_nil, not_or] at hx na ⊢
        rcases hx with rfl | rfl | hx
        exacts [absurd rfl na.1, absurd rfl na.2, .inr (.inr (by rw [A _ x hx]; exact hx))]
      | [_, _], _ =>
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipIdx_cons, List.flatMap_cons, List.mem_append, argsOf,
          List.mem_cons, List.not_mem_nil, or_false, args, List.zipIdx_nil, not_or] at hx na ⊢
        rcases hx with rfl | rfl | rfl | hx
        exacts [absurd rfl na.1, absurd rfl na.2.1, absurd rfl na.2.2, .inr (.inr (.inr (by rw [A _ x hx]; exact hx)))]
    · refine .inr (.inr ?_)
      rw [← List.cons_append, cells, show [Place.cell nD 0] = [Place.cell nD 0].map (shiftP (nD + 1) d) by simp [shiftP], ← List.map_append, List.zipIdx_map,
        List.map_map]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨y, hy, rfl⟩
  · simp [argsOf]
  · have z (l : List Place) : (l.zipIdx.map fun e => (e.1, Val.inp e.2)).map (·.1) = l := by simp [Function.comp_def]
    have A' (k) : (((rest.zipIdx (k + 1)).flatMap (argsOf nD)).map (·.1)).map (shiftP (nD + 1) d) = ((rest.zipIdx (k + 1)).flatMap (argsOf nD)).map (·.1) := by
      rw [List.map_map]; exact List.map_congr_left (A k)
    simp only [List.map_append, List.map_cons, z, cells]
    match ws, h with
    | [_], _ | [_, _], _ =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipIdx_cons, List.flatMap_cons, List.map_append, A']
      simp [shiftP, argsOf]
  · match ws, h with
    | [_], _ | [_, _], _ => simp [argsOf]

end NistP.GoSmall.Asm
