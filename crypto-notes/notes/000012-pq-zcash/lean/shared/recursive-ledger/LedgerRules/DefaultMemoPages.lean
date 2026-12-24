import LedgerRules.DefaultMemo
import LedgerRules.DeviceEntryPoints
import LedgerRules.CellPayComplete
/-! The default memo: table, cap, pages, bytes on the screen, strings, ask, disclosure. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DefaultFormat
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P Q : Par} {Hs : Hist} {A A' : Tab W}
theorem row_all {br V} (m : V ∈ row A br) : V.1 ∈ all A := by
  unfold row at m; cases e : A.rows.lookup br with
  | none => rw [e] at m; cases m
  | some l => rw [e] at m; obtain ⟨a, b, u, _⟩ := lookup_eq_some_iff.1 e
              exact mem_flatMap.2 ⟨(br, l), by simp [u], mem_map_of_mem m⟩
theorem adr_par (a : ∀ c, P.off c = false) (b : ∀ c, Q.off c = false) {V : Vs W} {au vr j} : V.adr o P au vr j = V.adr o Q au vr j := by
  cases V <;> simp [Vs.adr, PS.adr, PD.adr, PK.pk, u, a, b]
/-- SHOW gives a public address of the card, of a live version -/
theorem shw_spec {d sd c en j r} (h : shw o P A d sd c en j = some r) : ∃ V ∈ row A P.branch, V.1.s.has j = true ∧
    r.1 = V.1.adr o P (c.avk o d sd) (c.view o sd) j ∧ r.2 = V.1.s.fp o r.1 ∧ c.ok o P d sd en = true ∧ lim o P A c = true := by
  obtain ⟨_, l, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨V, f⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨_, mem_of_find?_eq_some a, find?_some (p := fun V : Vs W × Bool => V.1.s.has j) a, ?_⟩
  cases V <;> obtain ⟨g, h⟩ := Option.ite_none_right_eq_some.1 h <;> cases h <;> exact ⟨rfl, rfl, (Bool.and_eq_true_iff.1 g).1, gd.1 l⟩
variable {a : Arch W (Hs.S W)} {ch : List (Blk W)} {ms : List (Nat × Nat × W × U)} {au vr : W}
variable (o P Hs A a ch ms) in
/-- credited, or found and spent -/
def Has (au vr : W) (n : Note W) : Prop := n ∈ credit o P Hs A ch ms a au vr ∨
  ∃ g ∈ found o P A ch ms au vr, g.nt = n ∧ n.cm o ∈ a.leaves.flatten ∧ a.live o P Hs ((pakV o au vr g.j).mkk o P n) = false
theorem has_of {Xs ch' ms' n} (s : foundD o P Xs au vr ch' ms' ⊆ found o P A ch ms au vr) (h : PD.Has o P Hs Xs a ch' ms' au vr n) : Has o P Hs A a ch ms au vr n :=
  h.imp (fun h => by simp only [creditD, credit, mem_eraseDups, mem_map, mem_filter] at h ⊢; exact h.imp fun _ u => ⟨⟨s u.1.1, u.1.2⟩, u.2⟩) (·.imp fun _ u => ⟨s u.1, u.2⟩)
theorem found_eq : found o P A ch ms au vr = foundD o P (all A) au vr ch [] ++ foundD o P [.inl A.m] au vr [] ms := by
  simp only [found, foundD, flatMap_nil, nil_append, filterMap_eq_flatMap_toList, flatMap_singleton]; rfl
/-- CREDIT: exactly the found notes that the chain has not spent -/
theorem credit_iff {Au D spent used} {N : Slot o P Hs} (hP : P.Ok) (ao : ArchOk o P Hs a) (G : Guard Au N D a.leaves a.views spent used) (fl : Filed o a ch ms)
    (k : ∀ g ∈ found o P A ch ms au vr, heldC N.sc (pakV o au vr g.j) g.nt (P.x a.views.length) ⊆ D) {n} :
    n ∈ credit o P Hs A ch ms a au vr ↔ (∃ g ∈ found o P A ch ms au vr, g.nt = n) ∧ ¬ spent n := by
  rw [found_eq] at k
  have x := PD.credit_iff (n := n) hP ao G (ms := []) ⟨fl.1, nofun⟩ fun g m => k g (mem_append_left _ m)
  have y := PD.credit_iff (n := n) hP ao G (ch := []) ⟨nofun, fl.2⟩ fun g m => k g (mem_append_right _ m)
  simp only [creditD, credit, found_eq, mem_eraseDups, filter_append, map_append, mem_append, or_and_right, exists_or] at x y ⊢
  rw [x, y]
/-- CAP: whatever index a host had enrolled, the wallet from the seed alone holds that account's credit -/
theorem wallet_has (b : ∀ c, Q.off c = false) {KL d sd LZ i c en ks} (e : enrol o Q A' KL d sd LZ i = some (c, en)) (le : A'.cap ≤ A.cap)
    (m : (KL, d) ∈ ks) {n} (h : n ∈ credit o P Hs A ch ms a (c.avk o d sd) (c.view o sd)) : (i, n) ∈ wallet o P Hs A ch ms a ks sd := by
  simp only [enrol, enrol1, b, Bool.false_or, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨l, l', rfl, _⟩ := e
  have l := Nat.lt_of_lt_of_le l le
  refine mem_eraseDups.2 (mem_flatMap.2 ⟨_, m, mem_flatMap.2 ⟨i, mem_range.2 l, ?_⟩⟩)
  simp only [enrol, enrol1, l, l', decide_true, Bool.or_true, ite_true, Option.toList_some, flatMap_singleton]
  exact mem_map_of_mem h
theorem wallet_sound {ks sd i n} (h : (i, n) ∈ wallet o P Hs A ch ms a ks sd) : ∃ k ∈ ks, ∃ c en, enrol o P A k.1 k.2 sd (fun _ => zero o) i = some (c, en) ∧
    n ∈ credit o P Hs A ch ms a (c.avk o k.2 sd) (c.view o sd) := by
  simp only [wallet, mem_eraseDups, mem_flatMap, mem_map, Option.mem_toList, Prod.mk.injEq] at h
  obtain ⟨k, m, _, _, c, e, _, u, rfl, rfl⟩ := h; exact ⟨k, m, c.1, c.2, e, u⟩
variable (on : ∀ c, P.off c = false)
include on
theorem enrol_one {KL d sd LZ i r} (e : enrol o P A KL d sd LZ i = some r) : i < A.cap ∧ enrol1 o P KL d sd i LZ = some r := by
  simpa only [enrol, on, Bool.false_or, decide_eq_true_eq, Option.ite_none_right_eq_some] using e
/-- a card from Enrol that SHOW or a press takes is below the cap; what it has is in the seed's wallet, or spent -/
theorem lim_wallet (num : NumInj o) (b : ∀ c, Q.off c = false) {KL d sd LZ i c en ks} (e : enrol1 o Q KL d sd i LZ = some (c, en)) (l : lim o P A' c = true) (le : A'.cap ≤ A.cap)
    (cp : A.cap ≤ 256) (m : (KL, d) ∈ ks) {n} (h : Has o P Hs A a ch ms (c.avk o d sd) (c.view o sd) n) : (i, n) ∈ wallet o P Hs A ch ms a ks sd ∨
      ∃ g ∈ found o P A ch ms (c.avk o d sd) (c.view o sd), g.nt = n ∧ a.live o P Hs ((pakV o (c.avk o d sd) (c.view o sd) g.j).mkk o P n) = false := by
  refine h.imp (wallet_has (LZ := LZ) (en := en) b ?_ le m) fun ⟨g, x, y, _, u⟩ => ⟨g, x, y, u⟩
  have e' := e
  simp only [enrol1, b, Bool.false_or, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨u, rfl, _⟩ := e'
  simp only [lim, on, Bool.not_true, Bool.false_or, any_eq_true, mem_range, beq_iff_eq] at l
  obtain ⟨k, lk, l⟩ := l
  obtain rfl : k = i := num _ _ (by omega) (by omega) l
  simp only [enrol, lk, decide_true, Bool.or_true, ite_true, e]
/-- Screen bytes: printable, so no text ends its page -/
theorem body_print {un} {p : Page W} : ∀ b ∈ body P un p, 32 ≤ b ∧ b < 127 := by
  have h : ∀ x, ∀ b ∈ hex x, 32 ≤ b ∧ b < 127 := fun x b m => by
    simp only [hex, map_cons, map_nil, mem_cons, not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> split <;> omega
  intro b m; cases p <;> rcases mem_cons.1 m with rfl | m
  · omega
  · exact let ⟨_, _, m⟩ := mem_flatMap.1 m; h _ _ m
  · split <;> omega
  · exact let ⟨_, _, m⟩ := mem_flatMap.1 m; h _ _ m
  · omega
  · exact let ⟨_, _, m⟩ := mem_flatMap.1 m; h _ _ m
  · omega
  · obtain ⟨x, _, m⟩ := mem_flatMap.1 m
    simp only [esc, on, Bool.false_or] at m; split at m
    · next g => cases mem_singleton.1 m; simp at g; omega
    · rcases mem_cons.1 m with rfl | m; omega; exact h _ _ m
omit on in
/-- what the eye does: cut at form feeds -/
def cutAt : List Nat → List Nat → List (List Nat)
  | _, [] => [] | acc, b :: l => if b = 12 then acc.reverse :: cutAt [] l else cutAt (b :: acc) l
theorem cut_draw {un} : ∀ ps : List (Page W), cutAt [] (draw P un ps) = ps.map (body P un)
  | [] => rfl
  | p :: ps => by
    have : ∀ (x acc r : List Nat), 12 ∉ x → cutAt acc (x ++ 12 :: r) = (acc.reverse ++ x) :: cutAt [] r := fun x => by
      induction x with
      | nil => simp [cutAt]
      | cons b x i => intro acc r n; simp only [mem_cons, not_or] at n; simp [cutAt, Ne.symm n.1, i _ _ n.2]
    have i := cut_draw (un := un) ps
    simp only [draw, flatMap_cons, append_assoc, singleton_append, map_cons] at i ⊢
    rw [this _ _ _ fun m => by have := body_print on _ m; omega, i]; rfl
/-- the screens titled A are exactly the fingerprint pages, whatever the texts -/
theorem titled {un} (ps : List (Page W)) : (cutAt [] (draw P un ps)).filter (·.head? == some 65) =
    (ps.filterMap fun | .to f v => some (f, v) | _ => none).map fun x => body P un (.to x.1 x.2) := by
  rw [cut_draw on]; induction ps with
  | nil => rfl
  | cons p ps i => rcases p with _ | ⟨_, _ | _⟩ | _ | _ <;> simp only [map_cons, filter_cons, filterMap_cons, i] <;> rfl
omit on in
/-- and such a screen fixes fingerprint and value -/
theorem to_inj {un} {f f' : W} {v v'} (e : body P un (.to f v) = body P un (.to f' v')) : un f % 256 ^ 32 = un f' % 256 ^ 32 ∧ v = v' := by
  have hx : ∀ l l' : List Nat, (∀ x ∈ l ++ l', x < 256) → l.flatMap hex = l'.flatMap hex → l = l' := fun l => by
    induction l with
    | nil => intro l' _ e; cases l'; rfl; cases e
    | cons a l i =>
      intro l' b e; cases l' with
      | nil => cases e
      | cons c l' =>
        have := b a (by simp); have := b c (by simp)
        obtain ⟨x, y⟩ := append_inj e rfl
        simp only [hex, map_cons, map_nil, cons.injEq, and_true] at x
        rw [i l' (fun z m => b z (by simp at m ⊢; tauto)) y, show a = c by obtain ⟨x, y⟩ := x; split at x <;> split at x <;> split at y <;> split at y <;> omega]
  have li : ∀ k a b, le k a = le k b → a % 256 ^ k = b % 256 ^ k := fun k a b => by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k i => intro e; simp only [le, range_succ, map_append] at e i
                  obtain ⟨x, y⟩ := append_inj' e rfl
                  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, i x, show a / 256 ^ k % 256 = b / 256 ^ k % 256 from (cons.inj y).1]
  obtain ⟨x, y⟩ := append_inj (hx _ _ (fun x m => by
    simp only [le, mem_append, mem_map] at m; rcases m with (m | m) | m | m <;> obtain ⟨_, _, rfl⟩ := m <;> omega) (cons.inj e).2) (by simp [le])
  have := li _ _ _ y; have := v.toNat_lt; have := v'.toNat_lt
  exact ⟨li _ _ _ x, UInt64.toNat_inj.1 (by omega)⟩
/-- STRINGS from outside: public, live, payable -/
theorem getPub_spec {l r} (h : getPub o P A l = some r) : (∃ f, (r.1, f) ∈ row A P.branch) ∧ r.1.s.putA o r.2 = l ∧ r.1.s.has r.2.j = true ∧
    r.1.okEk r.2.ek ∧ r.2.pk ≠ zero o := by
  obtain ⟨⟨V, f⟩, m, h⟩ := exists_of_findSome?_eq_some h
  obtain ⟨x, h', rfl⟩ := Option.map_eq_some_iff.1 h
  clear h; obtain ⟨h, g⟩ := Option.filter_eq_some_iff.1 h'
  simp only [on, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at g
  cases V
  · obtain ⟨h, k⟩ := Option.filter_eq_some_iff.1 h
    exact ⟨⟨f, m⟩, (PS.put_getA h).1, g.1, ⟨(PS.put_getA h).2.2, k⟩, g.2⟩
  · exact ⟨⟨f, m⟩, (PD.put_getA h).1, g.1, (PD.put_getA h).2.2, g.2⟩
/-- ASK: given payees are public; the others are made from the ck of the blanked ask -/
theorem ask_spec {V : Vs W} {x r os r'} (h : ask o P V au vr x r os = some r') : (∀ y ∈ r.to, V.s.has y.1.j = true) ∧ ∃ k,
    V.s.req o P true au vr x { r with «to» := r.to ++ os.map fun v => (⟨0, zero o, []⟩, v, replicate V.s.t (zero o)) } = some k ∧
      r' = { r with «to» := r.to ++ os.zipIdx.map fun y => (self o P V au vr (o.H DomainTagNumber.sco [k.1, o.num y.2, zero o, zero o, zero o]), y.1, replicate V.s.t (zero o)) } := by
  simp only [ask, on, Bool.false_or, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, all_eq_true, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, u, k, v, rfl⟩ := h; exact ⟨u, k, v, rfl⟩
omit on in
theorem self_ok {V : Vs W} (L : PS.Law o V.s) (ct : V.Sized) {z} : let s := self o P V au vr z
    V.s.inner s.j = true ∧ s.pk = (pakV o au vr s.j).pk o P ∧ V.okEk s.ek := by
  have : ∀ x, V.s.inner (V.s.inn x) = true := fun x => by have := L.ver; simp only [inner, inn, idx, beq_iff_eq]; omega
  cases V; exact ⟨this _, rfl, congrArg (· + 1) (ct.2 _).1, (ct.2 _).2⟩; exact ⟨this _, rfl, congrArg (· + 1) (ct.2 ..)⟩
/-- the address premise of Vs.build_answers, from getPub's tests -/
theorem ask_ad {V : Vs W} (L : PS.Law o V.s) (ct : V.Sized) {x r os r'} (h : ask o P V au vr x r os = some r') (nz : ∀ y ∈ r'.to, y.1.pk ≠ zero o)
    (g : ∀ y ∈ r.to, y.2.2.length = V.s.t ∧ V.okEk y.1.ek) : ∀ y ∈ r'.to, (V.s.has y.1.j = true ∨ V.s.inner y.1.j = true ∧ y.1.pk = (pakV o au vr y.1.j).pk o P) ∧
      y.2.2.length = V.s.t ∧ V.okEk y.1.ek ∧ y.1.pk ≠ zero o := fun y m => by
  have n := nz y m
  obtain ⟨u, k, _, rfl⟩ := ask_spec on h
  rcases mem_append.1 m with m | m
  · exact ⟨.inl (u y m), (g y m).1, (g y m).2, n⟩
  · obtain ⟨_, _, rfl⟩ := mem_map.1 m
    exact let s := self_ok L ct; ⟨.inr ⟨s.1, s.2.1⟩, length_replicate, s.2.2, n⟩
/-- DISCLOSURE. Sound: an opening of a pair of the body (one reading: PS.one_reading). Complete: each row of Sent can be told, from ovk and the body. -/
theorem opens_sound {X : PS W} {b k t g} (h : opens o P X b k t = some g) : g.nt.pk = t.2.1 ∧ Opens o X b.pairs g t.1 t.2.2 := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, u, v⟩ := opn_some on h
  obtain ⟨_, _, _⟩ := t; cases u; exact ⟨rfl, v⟩
theorem tell_opens {X : PS W} {b g} (h : g ∈ X.sent o P vr b) : ∃ k t, tell o P X (X.key o vr 1 0) b k = some t ∧ opens o P X b k t = some g := by
  simp only [sent, mem_eraseDups, mem_flatMap, mem_filterMap, Option.mem_toList] at h
  obtain ⟨m, pm, e, me, h⟩ := h
  obtain ⟨k, ek⟩ := mem_iff_getElem?.1 me
  have en : ent o X b k = some e := by rw [ent, pm]; exact ek
  refine ⟨k, _, by simp only [tell, en, h, Option.bind_eq_bind, Option.bind_some]; rfl, ?_⟩
  simp only [opens, en, Option.bind_some]
  exact (out_some on h).1
theorem fin_view {X : PS W} {ik prs e ks ek j g} {f : Nat → W} : X.fin o P ik (fun j _ => some (f j)) prs e ks ek j = some g ↔
    X.fin o P ik (fun _ u => some u) prs e ks ek j = some g ∧ g.nt.pk = f g.j := by
  have t {pk hr r} {x : Nat → W → Prop} [∀ a b, Decidable (x a b)] (h : X.opn o P prs r e (fun a b => if x a b then some (pk, hr) else none) = some g) : g.nt.pk = pk := by
    obtain ⟨_, c, _⟩ := opn_some on h
    exact (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.1 c).2)).1.symm
  refine ⟨fun h => ?_, fun ⟨h, q⟩ => ?_⟩ <;> obtain rfl := (fin_some on h).1 <;>
    simp only [fin, on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.false_or, beq_iff_eq, Option.some.injEq] at h ⊢
  · obtain ⟨x, a, _, ⟨rfl, u⟩, h⟩ := h; exact ⟨⟨x, a, _, ⟨u.symm, u⟩, h⟩, t h⟩
  · obtain ⟨x, a, _, ⟨rfl, u⟩, h⟩ := h; exact ⟨x, a, _, ⟨q.symm.trans (t h), u⟩, h⟩
/-- VIEW by ik alone: the wallet's receipts are the viewer's rows with pk = pk_j; each row has the fingerprint of the string that ik tags for (j, pk) -/
theorem view_iff {V : Vs W} {ik b g} {f : Nat → W} : g ∈ V.incoming o P ik (fun j _ => some (f j)) b ↔ g ∈ view o P V ik b ∧ g.nt.pk = f g.j := by
  cases V <;> simp only [view, Vs.incoming, PS.incoming, PD.incoming, PS.recv, PD.recv, mem_eraseDups, mem_flatMap, mem_filterMap, Option.bind_eq_bind,
    Option.bind_eq_some_iff, fin_view on (f := f), ← exists_and_right, and_assoc]
theorem view_sound {V : Vs W} {b g} (h : g ∈ view o P V (V.s.key o vr 0 0) b) : let ik := V.s.key o vr 0 0
    V.s.has g.j = true ∧ ∃ r, Opens o V.s b.pairs g r (hr o (V.s.tau o ik g.j g.nt.pk :: (V.adr o P au vr g.j).ek.tail) g.nt.pk) := by
  obtain X | X := V <;> simp only [view, PS.incoming, PD.incoming, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  · obtain ⟨m, a, e, c, i, d, h⟩ := h
    obtain ⟨rfl, u, _, w⟩ := PS.recv_some on h; exact ⟨u, w⟩
  · obtain ⟨m, a, e, c, h⟩ := h
    obtain ⟨u, _, w, _⟩ := PD.recv_some on h; exact ⟨u, w⟩
omit on in
theorem view_pressed {V : Vs W} {D b n l au' vr' j} (h : PD.Delivered o P V D au vr b n l) (nz : l.fp ≠ zero o) (hj : V.s.has j = true)
    (k : fpC o V.s (V.adr o P au' vr' j) ⊆ D) (e : l.fp = V.s.fp o (V.adr o P au' vr' j)) : (∃ g ∈ view o P V (V.s.key o vr' 0 0) b, g.nt = n ∧ g.j = j) ∨
      ∃ p : Nat, b.pairs[p]? = some (n.cm o, n.psi) ∧ V.Bad o (V.s.key o vr' 0 0) j (V.s.key o vr 1 0) l.fp (n.cm o) p b.toHd := by
  obtain ⟨g, _, a, _, _, t⟩ := h.2.resolve_left fun u => nz u.1
  obtain ⟨u, _, t⟩ := t au' vr' j hj k e
  exact (t (fun _ u => some u) rfl).imp_left fun m => ⟨g, by cases V <;> exact m, a, u⟩
end LedgerRules.ChainCircuits.DefaultFormat
#print axioms LedgerRules.ChainCircuits.DefaultFormat.credit_iff
#print axioms LedgerRules.ChainCircuits.DefaultFormat.wallet_has
#print axioms LedgerRules.ChainCircuits.DefaultFormat.titled
#print axioms LedgerRules.ChainCircuits.DefaultFormat.ask_ad
#print axioms LedgerRules.ChainCircuits.DefaultFormat.getPub_spec
#print axioms LedgerRules.ChainCircuits.DefaultFormat.tell_opens
#print axioms LedgerRules.ChainCircuits.DefaultFormat.view_sound
#print axioms LedgerRules.ChainCircuits.DefaultFormat.view_pressed
#print axioms LedgerRules.ChainCircuits.DefaultFormat.view_iff
