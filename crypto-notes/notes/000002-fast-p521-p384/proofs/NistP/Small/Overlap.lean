import NistP.Small.Check.Overlap
import Isa.Sym.Sound
/-! # Runs whose output may overlap their inputs -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym
variable {env : Env} {p : Program} {F : Calls}

/-- Valid for all inputs and without public ones, where the base out need not lie apart from the bases ins. -/
def ValidOver (env : Env) (p : Program) (c : Contract) (out : Nat) (ins : List Nat) (f : List W → List W) : Prop :=
  ∃ T : (Nat → W) → List W → List Event, ∀ β x s u, Layout env p { c with regions := apartFrom [out] c.regions } β → Layout env p { c with regions := apartFrom ins c.regions } β → c.Pre env p β x s →
    ∃ n s', run env n u s = some (s', T β (c.pub.map (x.getD · 0))) ∧ c.Post env p β x (f x) s s' ∧ ∀ e ∈ T β (c.pub.map (x.getD · 0)), Event.Safe β (c.all p) e

theorem declare_sound {cx : Ctx} {k x rs m0 m} (I : cx.Inputs k x) {s : State} (hs : s.mem = m) : ∀ {l sm sm'}, declare k l sm = some sm' →
    (∀ e ∈ l, Place.Is cx.env cx.β rs x [] s e) → SMem.Rel cx rs m0 sm m → SMem.Rel cx rs m0 sm' m
  | [], _, _, e, _, R => by cases e; exact R
  | (.reg _, _) :: _, _, _, e, _, _ => by cases e
  | (.cell b i, v) :: r, sm, sm', e, h, R => by
    obtain ⟨w, ew, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, h1, h2⟩ := h _ (.head _)
    exact declare_sound I hs e (fun e he => h e (.tail _ he)) (SMem.setCell_sound R (preVal_sound I ew h1) (hs ▸ h2))

theorem all_without {c : Contract} {l r} : r ∈ Contract.all { c with regions := apartFrom l c.regions } p ↔ r ∈ dataRegions 0 p.data ∨ r ∈ c.regions ∧ r.base ∉ l := by
  simp [Contract.all, apartFrom]

theorem place_less {β rs rs' x y s e} (h : ∀ r ∈ rs', r ∈ rs) (k : Place.Is env β rs x y s e) : Place.Is env β rs' x y s e := by
  obtain ⟨_ | _, v⟩ := e
  · exact k
  · obtain ⟨w, a, b⟩ := k; exact ⟨w, a, fun r hr => b r (h r hr)⟩

theorem over_code {c out ins f} (k : small p c = true) (h : ∃ T : (Nat → W) → List W → List Event, ∀ β x s u, CodeOk env β → Layout env p { c with regions := apartFrom [out] c.regions } β →
    Layout env p { c with regions := apartFrom ins c.regions } β → c.Pre env p β x s →
    ∃ n s', run env n u s = some (s', T β (c.pub.map (x.getD · 0))) ∧ c.Post env p β x (f x) s s' ∧ ∀ e ∈ T β (c.pub.map (x.getD · 0)), Event.Safe β (c.all p) e) : ValidOver env p c out ins f := by
  simp only [small, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at k
  obtain ⟨⟨⟨⟨⟨kd, kr⟩, ka⟩, kp⟩, kq⟩, ke⟩ := k
  have dlt : ∀ j d, p.data[j]? = some d → j < codeBase := fun j d e => Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 kd
  have all : ∀ r ∈ c.all p, r.base < codeBase := fun r m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem m
      simpa using dlt i d e
    · exact kr r m
  obtain ⟨T, hT⟩ := h
  refine ⟨fun β => T (withCode env β), fun β x s u L1 L2 Pr => ?_⟩
  have h : ∀ b, b < codeBase → withCode env β b = β b := fun b hb => ite_eq_left hb
  have h' : ∀ b, b < codeBase → β b = withCode env β b := fun b hb => (h b hb).symm
  have lay {l} (L : Layout env p { c with regions := apartFrom l c.regions } β) : Layout env p { c with regions := apartFrom l c.regions } (withCode env β) :=
    have a : ∀ r ∈ Contract.all { c with regions := apartFrom l c.regions } p, r.base < codeBase := fun r m => all r (List.mem_append.2 ((all_without.1 m).imp id (·.1)))
    ⟨fun j d e => by rw [h j (dlt j d e)]; exact L.data j d e, fun r m => by rw [h _ (a r m)]; exact L.nowrap r m,
      fun a m => by rw [h _ (ka a m)]; exact L.align a m, fun r m r' m' => by rw [h _ (a r m), h _ (a r' m')]; exact L.sep r m r' m'⟩
  obtain ⟨n, s', hr, po, sf⟩ := hT (withCode env β) x s u (withCode_ok env β) (lay L1) (lay L2)
    ⟨Pr.rip, fun j d e o ho => by rw [addr_congr h (dlt j d e)]; exact Pr.data j d e o ho, fun e m => place_congr h all (kp e m) (Pr.places e m)⟩
  refine ⟨n, s', hr, ⟨val_congr h' ke po.rip, fun e m => place_congr h' all (kq e m) (po.places e m), po.regs, fun a => ?_⟩, fun e m => ?_⟩
  · rcases po.mem a with q | ⟨r, m, w, o, hh, ea, q⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, m, w, o, hh, by rw [ea, addr_congr h (kr r m)], q⟩
  · rcases sf e m with q | ⟨r, m, o, q1, q2, q3, q4⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, m, o, q1, q2, by rw [q3, addr_congr h (all r m)], q4⟩

/-- STATUS: what check2 accepts holds also if the output overlaps the inputs. -/
theorem check2_sound (hl : Loaded env p) {j : Job} {out ins n m c fn} (h : check2 p j out ins n m = some (c, fn)) (hu : ∀ u ∈ j.uses, u.Valid env p F) (hP : ∀ x, fn.Pre F x) :
    ValidOver env p c out ins (fn.eval F) := by
  simp only [check2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq, Option.isNone_iff_eq_none, Bool.or_eq_true] at h
  obtain ⟨S0, e0, ⟨S1, G1⟩, e1, mem, ed, ⟨S, G⟩, e2, _, ef, ⟨⟨⟨⟨h0, ho⟩, none⟩, sm⟩, hpost⟩, rfl⟩ := h
  refine over_code sm ?_
  unfold Job.finish at ef
  split at ef
  · cases ef
  rename_i outs B eo
  dsimp only at ef
  split at ef
  case isFalse => cases ef
  rename_i k
  simp only [Bool.and_eq_true] at k
  obtain ⟨hc, hf⟩ := Prod.mk.inj (Option.some.inj ef)
  have wf {l pre} : (Job.cfg p { j with regions := apartFrom l j.regions, pre := pre }).WF env F :=
    ⟨hl, rfl, fun i => Trie.get_ofList _ i, rfl, rfl, List.all_eq_true.2 fun r hr => (h0 r (List.mem_filter.1 hr).1).1, fun i l e u h => hu u (usesTrie_get e u h), rfl⟩
  unfold Job.init at e0
  split at e0
  · cases e0
  rename_i regs m0 ei
  cases e0
  obtain ⟨l1, k1, T1, o1, f1⟩ := runG_sound wf e1
  obtain ⟨l2, k2, T2, o2, f2⟩ := runG_sound wf e2
  obtain ⟨l3, so⟩ := outAtoms_sound eo
  have base : B.base = j.nArg := l3.1.trans (l2.1.trans l1.1)
  have nIn : fn.nIn = j.nArg := by rw [← hf]
  have body : fn.body = B.body := by rw [← hf]
  have sat : ∀ x, Sat F (fn.nodes F.fn x) j.nArg B.body := fun x => nIn ▸ body ▸ fn.nodes_sat F x (by rw [nIn, body]; exact k.1.1)
  have seen (x : List W) : ∃ z : List W, j.pub.map (z.getD · 0) = j.pub.map (x.getD · 0) := ⟨x, rfl⟩
  have same (x) : ∀ a ∈ S.leaks, a.eval (fn.nodes F.fn x) = a.eval (fn.nodes F.fn (seen x).choose) := fun a ha =>
    pubNodes_sound (sat x) (sat _) (fun i hi lt => by
      rw [fn.nodes_in F x i (nIn ▸ lt), fn.nodes_in F _ i (nIn ▸ lt)]; exact (List.map_inj_left.1 (seen x).choose_spec i hi).symm) (List.all_eq_true.1 k.2 a ha)
  classical
  refine ⟨fun β y => if h : ∃ z : List W, j.pub.map (z.getD · 0) = y then T1 β (fn.nodes F.fn h.choose) ++ T2 β (fn.nodes F.fn h.choose) else [], fun β x s u K L1 L2 P => ?_⟩
  simp only [show c.pub = j.pub by rw [← hc], dif_pos (seen x)]
  let cx : Ctx := ⟨env, β, fn.nodes F.fn x, fun i => x.getD i 0⟩
  have I : cx.Inputs j.nArg x := ⟨fun i hi => fn.nodes_in F x i (nIn ▸ hi), fun _ => rfl⟩
  have H : B.Holds F cx.σ := B.holds_of_sat (base ▸ sat x) (body ▸ hP x)
  have ev : fn.eval F x = outs.map (·.eval cx.σ) := by
    show fn.outs.map _ = _
    rw [show fn.outs = outs by rw [← hf]]
  subst hc
  have sub {l} : ∀ r ∈ dataRegions 0 p.data ++ apartFrom l j.regions, r ∈ dataRegions 0 p.data ++ j.regions := fun r hr =>
    List.mem_append.2 ((List.mem_append.1 hr).imp id fun h => (List.mem_filter.1 h).1)
  obtain ⟨R0, M0⟩ := initPre_sound (cx := cx) (rs := dataRegions 0 p.data ++ apartFrom [out] j.regions) (s := s) I ei (fun e he => place_less sub (P.places e (List.mem_filter.1 he).1))
    ⟨fun l v e => by simp at e, fun _ _ => rfl⟩ (SMem.init_sound (c := Job.skeleton { j with regions := apartFrom [out] j.regions }) (wf (pre := [])).regions P.data)
  obtain ⟨n1, s1, r1, R1, a1⟩ := f1 cx s s u rfl ⟨L1.data, L1.nowrap, L1.align, L1.sep⟩ P.data (l2.2 _ _ (l3.2 _ _ H)) ⟨P.rip, R0, M0, K⟩
  have more {r : Region} (hr : r ∈ dataRegions 0 p.data ++ apartFrom [out] j.regions) (w : r.w = true) : r ∈ dataRegions 0 p.data ++ apartFrom ins j.regions ∧ r.base ≠ out := by
    have := List.mem_filter.1 (writable_mem (c := Job.skeleton { j with regions := apartFrom [out] j.regions }) hr w)
    exact ⟨List.mem_append_right _ (List.mem_filter.2 ⟨this.1, by simpa [w] using (h0 r this.1).2⟩), by simpa using this.2⟩
  have M1 : SMem.Rel cx (dataRegions 0 p.data ++ apartFrom ins j.regions) s.mem S1.mem s1.mem :=
    ⟨fun b i c f e => by
      obtain ⟨w, a, q⟩ := R1.mem.bytes b i c f e
      refine ⟨w, a, fun r hr t ht hh => q r ?_ t ht hh⟩
      refine List.mem_append.2 ((List.mem_append.1 hr).imp id fun h => List.mem_filter.2 ⟨(List.mem_filter.1 h).1, ?_⟩)
      have : b ≠ out := fun z => by rw [z, SMem.raw, none] at e; cases e
      simpa [hh.1] using this,
     fun a => (R1.mem.frame a).imp id fun ⟨r, hr, w, q⟩ => ⟨r, (more hr w).1, w, q⟩, R1.mem.flag, R1.mem.present⟩
  have M2 := declare_sound (s := s1) I rfl ed (fun e he => ?_) M1
  · obtain ⟨n2, s', r2, R, a2⟩ := f2 cx s s1 (fun t => u (t + n1)) rfl ⟨L2.data, L2.nowrap, L2.align, L2.sep⟩ P.data (l3.2 _ _ H) ⟨R1.rip, R1.regs, M2, K⟩
    have back {e : Place × Val} (he : inBase ins e = false) (k : Place.Is env β (dataRegions 0 p.data ++ apartFrom ins j.regions) x (fn.eval F x) s' e) :
        Place.Is env β (dataRegions 0 p.data ++ j.regions) x (fn.eval F x) s' e := by
      obtain ⟨_ | ⟨b, i⟩, v⟩ := e
      · exact k
      · obtain ⟨w, a, q⟩ := k
        exact ⟨w, a, fun r hr t ht hh => q r (List.mem_append.2 ((List.mem_append.1 hr).imp id fun h => List.mem_filter.2 ⟨h, by simpa [inBase, hh.1] using he⟩)) t ht hh⟩
    refine ⟨n2 + n1, s', ?_, ⟨toVal_sound I R.rip, fun e he => back (hpost e he) ?_, fun l hn => ?_, fun a => ?_⟩, fun e he => ?_⟩
    · rw [← o1.mono k2 β _ _ (same x), ← o2 β _ _ (same x)]; exact run_append env n1 n2 u s s1 s' _ _ r1 r2
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨k, v, h1, h2, h3⟩ := so F cx 0 H e he
        refine place_is (cx := cx) R h2 fun w hw => ?_
        rw [h1, Nat.zero_add, ev]
        exact h3 w hw
      · obtain ⟨v, h1, h2⟩ := restPost_spec he
        refine place_is (cx := cx) R h1 fun w hw => ?_
        rw [h2]
        split
        · trivial
        · exact toVal_sound I hw
    · cases e : S.regs.get l with
      | none => exact R.regs.none l e
      | some v =>
        obtain ⟨val, hv⟩ := post_covers (k := j.nArg) (hide := G.hide S) (outs := j.outs) (pl := .reg l) e
          (List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_range.2 (R.regs.some l v e).2, rfl⟩))
        exact absurd hv (hn val)
    · refine (R.mem.frame a).imp id fun ⟨r, hr, w, o, hh, e, hx⟩ => ⟨r, (List.mem_filter.1 (writable_mem (c := Job.skeleton { j with regions := apartFrom ins j.regions }) hr w)).1, w, o, hh, e, ?_⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (R.mem.present _ _ hx)
      exact post_covers (pl := .cell _ _) hv (List.mem_append_right _ (List.mem_map.2 ⟨_, hx, rfl⟩))
    · rw [← o1.mono k2 β _ _ (same x), ← o2 β _ _ (same x)] at he
      rcases List.mem_append.1 he with he | he
      · exact (a1 e he).imp id fun ⟨r, hr, q⟩ => ⟨r, sub r hr, q⟩
      · exact (a2 e he).imp id fun ⟨r, hr, q⟩ => ⟨r, sub r hr, q⟩
  · obtain ⟨he', hb⟩ := List.mem_filter.1 he
    obtain ⟨_ | ⟨b, i⟩, v⟩ := e
    · cases hb
    obtain rfl : b = out := by simpa [inBase] using hb
    obtain ⟨w, a, q⟩ := P.places _ he'
    refine ⟨w, a, fun r hr t ht hh => ?_⟩
    rw [← q r (sub r hr) t ht hh]
    refine (R1.mem.frame _).resolve_right fun ⟨r', hr', w', o, hh', e, _⟩ => ?_
    obtain ⟨m', ne⟩ := more hr' w'
    have s := L2.sep r' m' r hr w' (hh.1 ▸ ne)
    have n1 := L2.nowrap r hr
    have n2 := L2.nowrap r' m'
    have e := congrArg BitVec.toNat e
    obtain ⟨rfl, b1, b2⟩ := hh
    obtain ⟨-, c1, c2⟩ := hh'
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat, cx] at e
    omega

end NistP.Small
