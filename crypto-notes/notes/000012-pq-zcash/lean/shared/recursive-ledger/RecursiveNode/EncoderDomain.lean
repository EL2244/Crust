import RecursiveNode.ChildLogEvent
/-! Only calls in their encoder's domain count, so the finder ends in a break on distinct encoded inputs. Every demand of the objects passes to wf D. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
def wQuad : LedgerRules.Safe.Call W4 → Bool
  | (t, [_, _, _, _]) => t = DomainTagNumber.leaf ∨ t = DomainTagNumber.quad
  | (t, [_, x, _, _, _, _]) => t = DomainTagNumber.record ∧ x.d = 0 ∧ x.a.toNat < 2^24 ∧ x.b.toNat < 2^24 ∧ x.c.toNat < 2^8
  | _ => false
def Pl (t : ℕ) : Prop := t < 64 ∨ 68 < t ∧ t < 2 ^ 64
instance : DecidablePred Pl := fun _ => inferInstanceAs (Decidable (_ ∨ _))
/-- plain tags, or history calls of the right shape and widths; never ka, fin -/
def wf (D : Cs W4) : Cs W4 := D.filter fun c => Pl c.1 ∨ wQuad c
/-- the input as hashed: BLAKE3 words, TurboSHAKE lanes, or (kx) key, value, index of the keyed step -/
def enc3 (net : UInt64) (chid : W4) (kx : Bool) (c : LedgerRules.Safe.Call W4) : List W4 ⊕ List U ⊕ W4 × W4 × U :=
  if kx ∧ c.1 = 1044 then .inr (.inr (c.2.getD 0 .z, c.2.getD 1 .z, (c.2.getD 2 .z).a)) else if Pl c.1 then .inl (b3in net chid c) else .inr (.inl (lanesQuad chid c.1 c.2))
def encHash : List W4 ⊕ List U ⊕ W4 × W4 × U → W4 := Sum.elim ByteBridge.hash (Sum.elim QuadByteHash.p12 fun x => ChildRows.dgB x.1 x.2.1 x.2.2)
/-- the finder outputs two different inputs with one value (one function: a collision; two: a claw) or a preimage of 0 -/
def Brk (net : UInt64) (chid : W4) (kx : Bool) (H : ℕ → List W4 → W4) (X : Cs W4) : Prop := ∃ b, find H .z X = some b ∧ b.Enc encHash (enc3 net chid kx) .z
variable {D C l : Cs W4} {a : LedgerRules.Safe.Call W4} {net : UInt64} {chid : W4}
theorem wQuad_iff : wQuad a = true ↔ WfQuad a.1 a.2 := by
  refine ⟨fun h => ?_, fun h => by obtain ⟨_, _⟩ := a; cases h <;> simp_all [wQuad]⟩
  unfold wQuad at h; split at h
  · obtain rfl | rfl := of_decide_eq_true h <;> constructor
  · next x _ _ _ _ => obtain ⟨_, _, _, _⟩ := x; obtain ⟨rfl, rfl, h⟩ := of_decide_eq_true h; exact .link _ _ _ _ _ _ _ _ h
  · cases h
theorem wf_pl (m : a ∈ D) (n : Pl a.1) : a ∈ wf D := mem_filter.2 ⟨m, decide_eq_true (.inl n)⟩
theorem wf_Q (t : ∀ c ∈ l, WfQuad c.1 c.2) (s : l ⊆ D) : l ⊆ wf D := fun c m => mem_filter.2 ⟨s m, decide_eq_true (.inr (wQuad_iff.2 (t c m)))⟩
theorem wf_mono (s : D ⊆ C) : wf D ⊆ wf C := filter_subset _ s
theorem wf_t2 (t : T2 l) (s : l ⊆ D) : l ⊆ wf D := fun c m => wf_pl (s m) (by have := t c m; unfold Pl; omega)
theorem wf_tg (t : Tg l) (s : l ⊆ D) : l ⊆ wf D := wf_t2 (fun c m => by have := t c m; unfold ledgerTag at this; omega) s
theorem brk_of {kx H} {X : Cs W4} (w : X ⊆ wf X) (k : kx = true → ∀ c ∈ X, c.1 = 1044 → ∃ k g x, c.2 = [k, g, ⟨x, 0, 0, 0⟩] ∧ H 1044 c.2 = ChildRows.dgB k g x)
    (e : ∀ t xs, ¬ (kx = true ∧ t = 1044) → H t xs = (opsQuadK net chid chid QuadByteHash.p12).H t xs) (n : ¬ Brk net chid kx H X) : NC H .z X := nc_of fun ⟨b, f, v⟩ => n ⟨b, f, by
  have d : ∀ c ∈ X, ¬ Pl c.1 → WfQuad c.1 c.2 := fun c m p => wQuad_iff.1 ((of_decide_eq_true (mem_filter.1 (w m)).2).resolve_left p)
  have g : ∀ c ∈ X, H c.1 c.2 = encHash (enc3 net chid kx c) := fun c m => by
    unfold enc3; split
    · next z => obtain ⟨_, _, _, q, r⟩ := k z.1 c m z.2; rw [z.2, r, q]; rfl
    · next z =>
      rw [e _ _ z]; split
      · next p => exact opsQuad_other _ _ _ _ (p.imp_right (·.1)) _
      · next p => exact (readsQuad ..).g c (d c m p)
  have i : ∀ x ∈ X, ∀ y ∈ X, enc3 net chid kx x = enc3 net chid kx y → x = y := fun x m y u q => by
    unfold enc3 at q; split_ifs at q with z z' p p p' p' p' <;> simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at q
    · obtain ⟨_, _, _, r, -⟩ := k z.1 x m z.2; obtain ⟨_, _, _, s, -⟩ := k z.1 y u z'.2
      rw [r, s] at q; cases q; exact Prod.ext (z.2.trans z'.2.symm) (r.trans s.symm)
    · have := input_inj (t := x.1) (t' := y.1) (by unfold Pl at *; omega) (by unfold Pl at *; omega) (congrArg (·.flatMap w4.enc) q); exact Prod.ext this.2.2.2.1 this.2.2.2.2
    · have := lanesQuad_inj chid (d x m ‹_›) (d y u ‹_›) q; exact Prod.ext this.1 this.2
  have m := find_mem f
  cases b
  · exact ⟨fun q => v.1 (i _ m.1 _ m.2 q), g _ m.1 ▸ g _ m.2 ▸ v.2⟩
  · exact (g _ m).symm.trans v⟩
theorem wf_wf : wf D ⊆ wf (wf D) := fun _ m => mem_filter.2 ⟨m, (mem_filter.1 m).2⟩
theorem nc_led (n : ¬ Brk net chid false (opsQuadK net chid chid QuadByteHash.p12).H (wf D)) : NC (opsQuadK net chid chid QuadByteHash.p12).H (zero (opsQuadK net chid chid QuadByteHash.p12)) (wf D) :=
  (show zero (opsQuadK net chid chid QuadByteHash.p12) = .z from pk_eq net chid 0 0 0 0) ▸ brk_of (kx := false) wf_wf nofun (fun _ _ _ => rfl) n
variable {c : Cfg} {h : c.ts = 1}
variable (c h C) in
/-- a break among the cache's calls; keyed steps only on chains from KA0 (CachedHistory.rt_key, rt_coll) -/
def BrkC : Prop := Brk c.nt c.chid true (c.IQ h).x.o.H (rtc (c.IQ h).x.o (·.a) ChildRows.KA0 (wf C))
theorem Fits.wdW {P v} (f : Fits c D C net chid P v) (n : ¬ c.BrkC C h) : Wd c h (wf D) (wf C) net chid P v := ⟨⟨f.fit, f.ka, wf_mono f.sub⟩, by
  rw [BrkC, rtc_eq (o := (c.IQ h).x.o) fun w => congrArg (·.a) (n2_quad c.nt c.chid c.chid QuadByteHash.p12 w 0)] at n
  refine (show zero (c.IQ h).o = .z from pk_eq c.nt c.chid 0 0 0 0) ▸ brk_of (fun _ m => mem_filter.2 ⟨m, (mem_filter.1 (rt_sub m)).2⟩) (fun _ y m t => ?_) (fun _ _ z => x_other _ (fun e => z ⟨rfl, e⟩) _) n
  obtain ⟨x, r, -, rfl⟩ := rt_key m t
  exact ⟨_, x.1, x.2, congrArg (fun z => [_, _, z]) (n2_quad c.nt c.chid c.chid QuadByteHash.p12 _ 0), dg_ok h ..⟩⟩
section
variable {o : LedgerRules.Ops W4} {P : LedgerRules.ChainCircuits.Par} {E : ℕ → W4} {v : Vars W4 U Bool} {I : Inst} {x : Ob}
theorem un_wf {f : CachedHistory.Un W4} (m : f.c o ∈ D) : f.c o ∈ wf D := wf_pl m (by unfold CachedHistory.Un.c; split <;> simp [Pl])
theorem cr_wf {a b c} (m : cr a b c ∈ D) : cr a b c ∈ wf D := wf_pl m (by simp [cr, Pl])
theorem ca_wf {a b} (m : ca a b ∈ D) : ca a b ∈ wf D := wf_pl m (by simp [ca, Pl])
theorem dg_wf {a b c} (m : CachedHistory.dg o a b c ∈ D) : CachedHistory.dg o a b c ∈ wf D := wf_pl m (by simp [CachedHistory.dg, Pl])
theorem lift_wf {ls} (s : liftC o ls ⊆ D) : liftC o ls ⊆ wf D := wf_tg (by unfold liftC LedgerRules.ChainCircuits.ancC; tg) s
theorem ev_wf : ∀ {p x}, CachedHistory.Ev o D x p → CachedHistory.Ev o (wf D) x p
  | [], _, _ => trivial | _ :: _, _, e => ⟨wf_pl e.1 (by unfold CachedHistory.st; split <;> simp [ca, Pl]), ev_wf e.2⟩
theorem full_wf {f} : ∀ {k i}, CachedHistory.Full o D f k i → CachedHistory.Full o (wf D) f k i
  | 0, _, _ => trivial | _ + 1, _, e => ⟨ca_wf e.1, full_wf e.2.1, full_wf e.2.2⟩
theorem page_wf {f} (g : Page o 5 D f) : Page o 5 (wf D) f := ⟨full_wf g.1, fun l z => ca_wf (g.2 l z)⟩
theorem ln_wf {n} : ∀ {i}, lnE P E o D v n i → lnE P E o (wf D) v n i
  | 0, e => fun j l => dg_wf (e j l) | _ + 1, e => ⟨ln_wf e.1, fun j l => dg_wf (e.2 j l)⟩
theorem opn_wf {t bs r} (n : Pl t) : Opn I t D x bs r → Opn I t (wf D) x bs r := fun ⟨pc, p, L, a, b, e, f⟩ => ⟨pc, p, L, a, b, e, wf_pl f n⟩
theorem bot_wf {sv r u} : Bot x I D P E sv r u → Bot x I (wf D) P E sv r u := fun ⟨a, b, m, bs, v, e, f, g, i1, i2, i3, i4, i5⟩ => have n : Pl (if sv then 1042 else 1040) := by split <;> decide
  ⟨a, wf_pl b n, m, bs, v, e, opn_wf n f, wf_pl g n, wf_pl i1 (by decide : Pl DomainTagNumber.an), lift_wf i2, fun j l => un_wf (i3 j l), page_wf i4, cr_wf i5⟩
theorem CObj.wf {Bt y} : c.CObj h D E Bt y → c.CObj h (wf D) E Bt y := .imp_right <| .imp_right <| .imp_right <| .imp_right <| .imp
  (fun ⟨n, v, g, a, b, c, e, f, i, j, k⟩ => ⟨n, v, g, cr_wf a, cr_wf b, fun y l => let ⟨p, q, r, s⟩ := c y l; ⟨un_wf p, un_wf q, un_wf r, ev_wf s⟩, full_wf e, full_wf f, ev_wf i, ev_wf j, cr_wf k⟩)
  fun ⟨n, m, l, v, g, a, b, c, e, f⟩ => ⟨n, m, l, v, g, cr_wf a, ln_wf b, fun y l => let ⟨p, q, r⟩ := c y l; ⟨un_wf p, ev_wf q, un_wf r⟩, page_wf e, cr_wf f⟩
theorem Obj.wf {Pay sg lk rr a cl y} : c.Obj h D Pay sg lk rr a cl y → c.Obj h (wf D) Pay sg lk rr a cl y := .imp_right <| .imp_right <| .imp_right
  fun ⟨s, l, i, ⟨n, R, j, p, L, bs, v, a, b, e, f, ⟨g1, g2, g3, g4⟩, u⟩, r⟩ => ⟨s, l, i, ⟨n, R, j, p, L, bs, v, a, b, e, opn_wf (by decide) f,
    ⟨cr_wf g1, lift_wf g2, fun j l => ⟨un_wf (g3 j l).1, ev_wf (g3 j l).2⟩, wf_pl g4 (by simp [Pl])⟩, wf_pl u (by simp [Pl])⟩, r⟩
theorem ownB_t2 {m p} : T2 (ownB o P m p) := by
  simp only [T2, ownB, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map]
  refine ⟨by decide, ⟨⟨⟨T2.of (by simp [trE, LedgerRules.RecursiveRows.parts, LedgerRules.RecursiveRows.full]), fun _ _ => T2.of tree_tc⟩, fun _ _ => by simp [Ce.l, Ce.p]⟩, fun f u => ?_⟩, fun _ _ => .inl (by decide : DomainTagNumber.it < 64), fun _ _ => .inl (by decide : DomainTagNumber.it < 64)⟩
  cases f
  · exact .inl (by decide : DomainTagNumber.DV < 64)
  · simp [gC]
  · obtain ⟨_, _, u⟩ := mem_flatMap.1 u; exact (fact_vs u _ _ rfl).elim
theorem own_wf {X d g} {s : List (StStep W4)} (t : T2 X) (u : X ++ s.flatMap (·.calls o d g) ⊆ D) : X ++ s.flatMap (·.calls o d g) ⊆ wf D := wf_t2 (forall_mem_append.2 ⟨t, forall_mem_flatMap.2 fun _ _ => st_t2 _⟩) u
theorem gc_wf {y i} (u : [gC o y, cC o i] ⊆ D) : [gC o y, cC o i] ⊆ wf D := wf_t2 (by simp [T2, gC, cC]) u
end
open LedgerRules.ChainCircuits.PrunedWindows in
theorem files_wf {P : LedgerRules.ChainCircuits.Par} {d m vs as} (hP : P.Ok) (w : P.dH - P.lgE ≤ 24) : let o := opsQuadK net chid chid QuadByteHash.p12; (∃ K s, Run o P (hQuad P false true d m K) vs s ∧ Ancs o P (hQuad P false true d m K) vs as) →
    filesCQuad o false (setOf P false vs) (P.x vs.length) ⊆ D → filesCQuad o false (setOf P false vs) (P.x vs.length) ⊆ wf D := fun ⟨_, _, r, _⟩ => wf_Q fun y u => by
  obtain ⟨_, r0, -⟩ := runQuad_hist _ (two := false) hP nofun r
  exact calls_wf' net chid chid QuadByteHash.p12 (d := 0) (rs := []) (Nat.le_trans (Nat.le_of_lt (x_lt hP (run_inv _ false hP r0).len)) (Nat.pow_le_pow_right (by omega) w)) nofun y (mem_append_left _ u)
theorem rows_wf {rs} (w : ∀ r ∈ rs, LedgerRules.ChainCircuits.Row.Wid (c.IQ h).o r) : ∀ y ∈ rowsC (c.IQ h).o 13 rs, WfQuad y.1 y.2 := fun y u =>
  calls_wf' c.nt c.chid c.chid QuadByteHash.p12 (two := false) (files := fun _ => []) (n := 0) (Nat.zero_le _) w y (mem_append_right _ u)
theorem PayL.wf (hP : c.P.Ok) {y} : c.PayL h D y → c.PayL h (wf D) y := fun ⟨s, p, L, k, e, r, rs, a, b⟩ => ⟨s, p, L, k, e, r, rs, a, wf_Q (rows_wf ((innerQuad_iff _ true 13 hP ..).1 a).1.1) b⟩
/-- w, lo, f are slices of one word: every row of every table has the widths -/
theorem wid_s (t : ChildRows.Tab) (o i) : LedgerRules.ChainCircuits.Row.Wid o (t.row i) := by
  have a : ∀ x m : UInt64, (x &&& m).toNat ≤ m.toNat := fun x m => UInt64.toNat_and .. ▸ Nat.and_le_right
  exact ⟨Nat.lt_succ_of_le (a _ 0xffffff), Nat.lt_succ_of_le (a _ 0xffffff), Nat.lt_succ_of_le (a _ 0xff)⟩
theorem rows_x (I : Inst) (rs) : rowsC I.x.o 13 rs = rowsC I.o 13 rs := rfl
theorem row_x (I : Inst) (r) : rowCQuad I.x.o 13 r = rowCQuad I.o 13 r := rfl
theorem calls_s (t : ChildRows.Tab) : t.calls (ox h) ⊆ wf (t.calls (ox h)) := fun y m => by
  obtain ⟨i, -, u⟩ := mem_flatMap.1 m
  split at u
  · obtain rfl | u := mem_cons.1 u; exact dg_wf m
    rw [row_x] at u
    exact wf_Q (l := [y]) (forall_mem_singleton.2 (rows_wf (h := h) (rs := [t.row i]) (forall_mem_singleton.2 (wid_s t _ i)) y (by rw [rowsC, flatMap_singleton]; exact u))) (cons_subset.2 ⟨m, nofun⟩) (.head _)
  · cases u
variable (c h C) in
/-- BtL, the child's calls in the domain -/
def BtW (x : Ob) : Prop := FrameRows.Fill x ∧ ∃ (sv : Bool) (p : Prog) (L : Lay), (if sv then c.CkS else c.CkQ) (hR sv) x p L ∧ let u := wit L decW x.2
  Bot x (c.IQ h).x C c.P c.Eb sv ((p.port.map (·.2)).take 4) u ∧ CachedHistory.Kid (c.IQ h).x.o c.P true 13 (c.rtS h (wf C)) (u.w 0) ((range 8).map (frow u)) sv
theorem BtW.loc {x} : c.BtW C h x → c.BtL h (wf C) x := fun ⟨s, sv, p, L, k, b, u⟩ => ⟨s, sv, p, L, k, bot_wf b, u⟩
theorem BtJ.wf {pk G tb x} (t : Tabs pk G tb) (e : c.chid = pk) (tw : c.two = 0) (hP : c.P.Ok) : c.BtJ h G C tb x → c.BtW C h x
  | ⟨false, p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => have i := (CkQ.cut tw ⟨_, _, _, _, k⟩).2.2.1 _ _ _ ((t.2 c h e _ _ _ _ _ _ _ _ (h_nat false) o).1 k).2
    ⟨t.1.fill o, false, p, L, ⟨_, _, _, _, k⟩, b, _, (inn_x i).2 _ _ rfl rfl, rows_rt (wf_Q (by rw [rows_x]; exact rows_wf ((innerQuad_iff _ true 13 hP ..).1 (i.2 _ _ rfl rfl)).1.1) u)⟩
  | ⟨true, p, L, ⟨o, _, _, _, _, k, u⟩, b⟩ => ⟨t.1.fill o, true, p, L, ⟨_, _, _, _, k⟩, b, ((t.2 c h e _ _ _ _ _ _ _ _ (h_nat true) o).2 k).2.kid (rt_rt fun _ m => mem_filter.2 ⟨u m, (mem_filter.1 (calls_s _ (rt_sub m))).2⟩)⟩
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.brk_of
#print axioms CompiledCircuits.Cfg.BtJ.wf
