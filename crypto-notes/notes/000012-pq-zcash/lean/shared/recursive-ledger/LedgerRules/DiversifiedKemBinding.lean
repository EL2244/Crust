import LedgerRules.DiversifiedKemMemo
import LedgerRules.StaticMemoBinding
/-! The diversified KEM by itself: round trips, what the check gives, what readers accept, binding. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.PD
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X X' : PD W} {D : List (Call W)}
variable (o X) in
/-- the KEM fails on the account ik, index j, seed m and label ad -/
def Fails (ik : W) (j : Nat) (m ad : W) : Prop := X.raw (X.sd o ik) ad (X.wrap j (X.ek o ik j) m ad) ≠ (j, m)
theorem xx (L : Law o X.s) (a k) : X.xor (X.xor a k) k = a := L.xor a k
theorem un' (L : Law o X.s) (n : Nat) (l : n < 2 ^ 256) : X.un (o.num n) = n := L.un n l
theorem wrap_lt {j ek m ad} : (X.wrap j ek m ad).1 < 2 ^ 128 := Nat.mod_lt _ (by decide)
variable (o P X) in
structure Ln (au vr ad : W) (es : List (List W)) (y : Payee W) (n : Note W) (p : Nat) : Prop where
  j : (if y.own then X.s.inner y.a.j else X.s.has y.a.j) = true
  t : y.text.length = X.t
  ek : y.a.ek.length = X.le + 1
  nt : n = note o y.a.pk n.psi y.r (X.s.fp o y.a) n.v y.text (hr o y.a.ek y.a.pk)
  mem : X.entry o (X.s.key o vr 1 0) ad y n p ∈ es
  own : y.own = true → y.a.pk = (pakV o au vr y.a.j).pk o P
theorem Ln.lt (L : Law o X.s) {au vr ad es y n p} (h : Ln o P X au vr ad es y n p) : y.a.j < 2 ^ 128 := by
  have := L.ver; have := h.j; split at this <;> simp only [has, inner, beq_iff_eq] at this <;> omega
variable (on : ∀ c, P.off c = false)
include on
theorem line_iff {ys au vr ad es x l} : X.line o P ys au vr ad es x = some l ↔
    ∃ y, ys.find? (X.s.fits o x.1) = some y ∧ Ln o P X au vr ad es y x.1 x.2 ∧ l = face o X.s y := by
  simp only [line, on, all_cons, all_nil, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, contains_iff_mem, Option.bind_eq_bind,
    Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.or_eq_true, Bool.not_eq_true']
  exact exists_congr fun y => and_congr_right fun e => ⟨fun ⟨_, ⟨⟨⟨a, b⟩, c⟩, f, g⟩, h⟩ =>
      ⟨⟨a, b, c, beq_iff_eq.1 (show X.s.fits o x.1 y = true from find?_some e), f, fun k => g.resolve_left (by simp [k])⟩, h.symm⟩,
    fun ⟨⟨a, b, c, _, f, g⟩, h⟩ => ⟨(), ⟨⟨⟨a, b⟩, c⟩, f, by cases k : y.own; exact .inl rfl; exact .inr (g k)⟩, h.symm⟩⟩
theorem chk_iff {ys au vr q ls} : X.chk o P ys au vr q = some ls ↔ ∃ m l, X.s.parse o q.hd.memo = some m ∧ q.plain = true ∧
    (∀ n, q.chg o P = some n → ∃ y, X.s.mine o P au vr q.hd = some y ∧ y.2.1 = n) ∧ l.length = (q.outsAt P).length ∧
    (∀ x ∈ (q.outsAt P).zip l, if X.s.isMine o P au vr q.hd x.1.1 then x.2 = kept o else X.line o P ys au vr (X.lab o q.hd) m.2 x.1 = some x.2) ∧
    ls = l ++ (q.chg o P).toList.map fun _ => kept o := by
  simp only [chk, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, mapM_zip, Option.pure_def, Option.some.injEq,
    Bool.false_or, Option.all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.and_eq_true]
  exact ⟨fun ⟨m, a, _, ⟨b, c⟩, l, ⟨d, e⟩, g⟩ => ⟨m, l, a, b, c, d, fun x k => by have := e x k; split <;> simp_all, g.symm⟩,
    fun ⟨m, l, a, b, c, d, e, g⟩ => ⟨m, a, (), ⟨b, c⟩, l, ⟨d, fun x k => by have := e x k; split <;> simp_all⟩, g.symm⟩⟩
theorem chk_len {ys au vr q ls} (h : X.chk o P ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  obtain ⟨_, _, _, _, _, a, _, rfl⟩ := (chk_iff on).1 h
  simp [SReq.paid, a, ← outsAt_fst (P := P) q]
/-- Dec accepts exactly what re-encrypts -/
theorem dec_iff {ik ad c d} : X.dec o P ik ad c = some d ↔ X.raw (X.sd o ik) ad c = d ∧ X.wrap d.1 (X.ek o ik d.1) d.2 ad = c := by
  simp [dec, Option.filter_eq_some_iff, on]
omit on in
theorem uv_entry {k ad y n p} (t : y.text.length = X.t) :
    X.s.ct (X.entry o k ad y n p) = (X.wrap y.a.j y.a.ek.tail (X.coin o k ad (X.s.fp o y.a) (n.cm o) p) ad).2 := by
  simp only [PS.ct, entry, show 6 + X.s.t = 5 + X.t + 1 from by show 6 + X.t = _; omega, drop_succ_cons]
  exact drop_left' (by simp [mask_len, mid, t]; omega)
omit on in
theorem hd_entry (L : Law o X.s) {k ad y n p} (pl : p < 2 ^ 128) : let m := X.coin o k ad (X.s.fp o y.a) (n.cm o) p; let c := X.wrap y.a.j y.a.ek.tail m ad
    X.un ((X.entry o k ad y n p).headD (zero o)) % 2 ^ 128 = c.1 ∧ X.un ((X.entry o k ad y n p).headD (zero o)) / 2 ^ 128 = X.s.half o (X.ks o m ad y.a.j y.a.ek.tail c.2) 1 p := by
  intro m c
  have a : c.1 < 2 ^ 128 := wrap_lt
  have b : X.s.half o (X.ks o m ad y.a.j y.a.ek.tail c.2) 1 p < 2 ^ 128 := half_lt pl
  have : X.un ((X.entry o k ad y n p).headD (zero o)) = c.1 + 2 ^ 128 * X.s.half o (X.ks o m ad y.a.j y.a.ek.tail c.2) 1 p :=
    un' L (c.1 + 2 ^ 128 * X.s.half o (X.ks o m ad y.a.j y.a.ek.tail c.2) 1 p) (by omega)
  omega
omit on in
theorem ct_entry (L : Law o X.s) {k ad y n p} (t : y.text.length = X.t) (pl : p < 2 ^ 128) :
    X.ct o (X.entry o k ad y n p) = X.wrap y.a.j y.a.ek.tail (X.coin o k ad (X.s.fp o y.a) (n.cm o) p) ad :=
  Prod.ext (hd_entry L pl).1 (uv_entry t)
variable (L : Law o X.s) {au vr k ad ad0 : W} {es : List (List W)} {y : Payee W} {n : Note W} {p : Nat} {prs : List (W × W)}
  (h : Ln o P X au vr ad0 es y n p) (pl : p < 2 ^ 64) (pr : prs[p]? = some (n.cm o, n.psi))
include L h pl pr
theorem opn_entry {who} (w : who y.a.j (n.cm o) = some (y.a.pk, hr o y.a.ek y.a.pk)) :
    X.s.opn o P prs y.r (X.entry o k ad y n p) who = some ⟨n, y.a.j, X.s.fp o y.a, y.text⟩ := by
  have e : ((X.entry o k ad y n p).drop 5).take (1 + X.s.t) = X.s.mask o 3 [y.r, o.H DomainTagNumber.sc (X.s.ct (X.entry o k ad y n p))] (pack o n.v y.a.j p :: y.text) := by
    rw [uv_entry h.t]; simp only [entry, drop_succ_cons, append_assoc]
    rw [drop_left' (by rfl), take_left' (by simp [mask_len, h.t]; exact Nat.add_comm ..)]
  have f : note o y.a.pk n.psi y.r (X.s.fpOf o y.a.j y.a.pk (hr o y.a.ek y.a.pk)) n.v y.text (hr o y.a.ek y.a.pk) = n := h.nt.symm
  simp only [opn, e, mask_mask L, unpack_pack L (h.lt L) pl, pr, w, f, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, Bool.or_true, guard, ite_true]; rfl
theorem out_entry : X.s.out o P k prs (X.entry o k ad y n p) = some ⟨n, y.a.j, X.s.fp o y.a, y.text⟩ :=
  (both L wrap_lt pl pr (by rw [uv_entry h.t, entry, append_assoc]) (opn_entry on L h pl pr)).1
theorem recv_entry {ik pkOf} (hj : X.s.has y.a.j = true) (ek : y.a.ek = X.s.tau o ik y.a.j y.a.pk :: X.ek o ik y.a.j) (pk : pkOf y.a.j y.a.pk = some y.a.pk) :
    X.recv o P ik pkOf ad prs (X.entry o k ad y n p) = some ⟨n, y.a.j, X.s.fp o y.a, y.text⟩ ∨
    Fails o X ik y.a.j (X.coin o k ad (X.s.fp o y.a) (n.cm o) p) ad := by
  refine (Decidable.em _).imp_left fun c => ?_
  have pl' : p < 2 ^ 128 := by omega
  have e1 : X.ek o ik y.a.j = y.a.ek.tail := by rw [ek]; rfl
  have d : X.dec o P ik ad (X.ct o (X.entry o k ad y n p)) = some (y.a.j, X.coin o k ad (X.s.fp o y.a) (n.cm o) p) := by
    rw [ct_entry L h.t pl']; exact (dec_iff on).2 ⟨e1 ▸ c, by rw [e1]⟩
  have f := (both L wrap_lt pl pr (by rw [uv_entry h.t, entry, append_assoc]) (opn_entry (k := k) (ad := ad) on L h pl pr)).2 ik pkOf _ ek pk
  simp only [recv, d, e1, uv_entry h.t, hj, Option.bind_eq_bind, Option.bind_some, Bool.or_true, guard, ite_true, Option.pure_def] at f ⊢
  exact f
omit L h pl pr
/-- The trial opens only a note of an address of the account, whose ciphertext is Enc to that very address under this label. -/
theorem recv_some {ik pkOf e g} (h : X.recv o P ik pkOf ad prs e = some g) :
    X.s.has g.j = true ∧ (∃ u, pkOf g.j u = some g.nt.pk) ∧ (∃ r, Opens o X.s prs g r (hr o (X.s.tau o ik g.j g.nt.pk :: X.ek o ik g.j) g.nt.pk)) ∧
    ∃ m, X.raw (X.sd o ik) ad (X.ct o e) = (g.j, m) ∧ X.ct o e = X.wrap g.j (X.ek o ik g.j) m ad := by
  simp only [recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at h
  obtain ⟨⟨j, m⟩, dd, _, b, h⟩ := h
  obtain ⟨u, a, d⟩ := fin_some on h
  obtain ⟨d1, d2⟩ := (dec_iff on).1 dd
  obtain rfl : g.j = j := u
  exact ⟨b, a, ⟨_, d⟩, m, d1, d2.symm⟩
variable (X) in
/-- two inputs of Enc give one ciphertext -/
def Clash (a b : Nat × List W × W × W) : Prop := a ≠ b ∧ X.wrap a.1 a.2.1 a.2.2.1 a.2.2.2 = X.wrap b.1 b.2.1 b.2.2.1 b.2.2.2
/-- One ciphertext, one label and one address: a copy in another body, or a reading by another account or index, is a clash of Enc. -/
theorem recv_two {ik ik' pkOf pkOf' ad' prs' e e' g g'} (a : X.recv o P ik pkOf ad prs e = some g) (b : X.recv o P ik' pkOf' ad' prs' e' = some g')
    (c : X.ct o e = X.ct o e') : ad = ad' ∧ g.j = g'.j ∧ X.ek o ik g.j = X.ek o ik' g'.j ∨
      X.Clash (g.j, X.ek o ik g.j, (X.raw (X.sd o ik) ad (X.ct o e)).2, ad) (g'.j, X.ek o ik' g'.j, (X.raw (X.sd o ik') ad' (X.ct o e')).2, ad') := by
  obtain ⟨_, _, _, m, a1, a2⟩ := recv_some on a
  obtain ⟨_, _, _, m', b1, b2⟩ := recv_some on b
  rw [a1, b1]
  refine (Decidable.em _).imp (fun q => ?_) (⟨·, a2.symm.trans (c.trans b2)⟩)
  simp only [Prod.mk.injEq] at q; exact ⟨q.2.2.2, q.1, q.2.1⟩
theorem incoming_sound {b g} (h : g ∈ X.incoming o P (X.s.key o vr 0 0) (fun j _ => some ((pakV o au vr j).pk o P)) b) : X.s.has g.j = true ∧
    g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.fp = X.s.fp o (X.adr o P au vr g.j) ∧ ∃ r, Opens o X.s b.pairs g r (hr o (X.adr o P au vr g.j).ek g.nt.pk) := by
  simp only [incoming, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨a, ⟨_, b⟩, ⟨r, c⟩, _⟩ := recv_some on h
  have b := (Option.some.inj b).symm
  exact ⟨a, b, c.2.1.trans (by rw [b]; rfl), r, by simp only [adr, ← b]; exact c⟩
omit on in
theorem mem_scan {b g} : g ∈ X.scan o P au vr b ↔ g ∈ X.incoming o P (X.s.key o vr 0 0) (fun j _ => some ((pakV o au vr j).pk o P)) b ∨
    (g ∈ X.s.sent o P vr b ∧ (P.off (.slot 94) || X.s.inner g.j && g.nt.pk == (pakV o au vr g.j).pk o P) = true) ∨ g ∈ X.s.change o P au vr b := by
  simp only [scan, mem_eraseDups, mem_append, mem_filter, or_assoc]
theorem scan_sound {b g} (h : g ∈ X.scan o P au vr b) : g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.nt.cm o ∈ b.leaves :=
  (mem_scan.1 h).elim (fun h => let ⟨_, a, _, _, c⟩ := incoming_sound on h; ⟨a, mem_append_left _ (mem_map.2 ⟨_, c.2.2.2, rfl⟩)⟩)
    fun h => PS.scan_sound (X := X.s) on (PS.mem_scan.2 (.inr h))
omit on
variable (c : NC o.H (zero o) D) (num : NumInj o)
include c num
/-- The fingerprint fixes version, index, payment key, sg and b, across versions of either kind. -/
theorem fp_binds {V V' : Vs W} {a a'} (k : fpC o V.s a ⊆ D) (k' : fpC o V'.s a' ⊆ D) (j : a.j < 2 ^ 128) (j' : a'.j < 2 ^ 128) (e : V.s.fp o a = V'.s.fp o a') :
    V.s.par o = V'.s.par o ∧ a = a' := PS.fp_binds c num k k' j j' e
theorem one_reading {V V' : Vs W} {prs' g g' r r' s s'} (a : Opens o V.s prs g r s) (b : Opens o V'.s prs' g' r' s') (k : gotC o V.s g r s ⊆ D)
    (k' : gotC o V'.s g' r' s' ⊆ D) (e : g.nt.cm o = g'.nt.cm o) : g = g' ∧ r = r' ∧ s = s' ∧ V.s.par o = V'.s.par o := PS.one_reading c num a b k k' e
/-- The label fixes version and last cell word. -/
theorem lab_binds {h h' : Hd W} {A A'} (a : h.As.getLast? = some A) (a' : h'.As.getLast? = some A') (k : (DomainTagNumber.sk, [A, X.s.par o, o.num (9 : Nat), o.num (0 : Nat)]) ∈ D)
    (k' : (DomainTagNumber.sk, [A', X'.s.par o, o.num (9 : Nat), o.num (0 : Nat)]) ∈ D) (e : X.lab o h = X'.lab o h') : A = A' ∧ X.s.par o = X'.s.par o := by
  rw [lab, lab, a, a'] at e
  have := (c.args k k' e).2
  simp only [cons.injEq, and_true] at this; exact this
/-- One plaintext a pad: two checked entries with one digest h are one entry, unless two coin inputs give one (u, v). -/
theorem one_plain (L : Law o X.s) {au' vr' k' ad' ad1 es' y' n' p'} (a : Ln o P X au vr ad0 es y n p) (b : Ln o P X au' vr' ad1 es' y' n' p') (l : p < 2 ^ 256 ∧ p' < 2 ^ 256) :
    let m := [k, ad, X.s.fp o y.a, n.cm o, o.num p]; let m' := [k', ad', X.s.fp o y'.a, n'.cm o, o.num p']; let e := X.entry o k ad y n p; let e' := X.entry o k' ad' y' n' p'
    (DomainTagNumber.sm, m) :: (DomainTagNumber.sc, X.s.ct e) :: fpC o X.s y.a ++ gotC o X.s ⟨n, y.a.j, X.s.fp o y.a, y.text⟩ y.r (hr o y.a.ek y.a.pk) ⊆ D →
    (DomainTagNumber.sm, m') :: (DomainTagNumber.sc, X.s.ct e') :: fpC o X.s y'.a ++ gotC o X.s ⟨n', y'.a.j, X.s.fp o y'.a, y'.text⟩ y'.r (hr o y'.a.ek y'.a.pk) ⊆ D →
    o.H DomainTagNumber.sc (X.s.ct e) = o.H DomainTagNumber.sc (X.s.ct e') → e = e' ∧ k = k' ∧ ad = ad' ∧ n = n' ∧ y.r = y'.r ∨
      o.H DomainTagNumber.sm m ≠ o.H DomainTagNumber.sm m' ∧ (X.enc y.a.j y.a.ek.tail (X.mu (o.H DomainTagNumber.sm m)) ad).2 = (X.enc y'.a.j y'.a.ek.tail (X.mu (o.H DomainTagNumber.sm m')) ad').2 := by
  intro m m' e e' u u' h
  simp only [cons_append, cons_subset, append_subset] at u u'
  refine (Decidable.em _).imp (fun q => ?_) (⟨·, (uv_entry a.t).symm.trans ((c.args u.2.1 u'.2.1 h).2.trans (uv_entry b.t))⟩)
  have q := (c.args u.1 u'.1 q).2
  simp only [m, m', cons.injEq, and_true] at q
  have f := (PS.fp_binds c num u.2.2.1 u'.2.2.1 (a.lt L) (b.lt L) q.2.2.1).2
  have op {au vr ad es y n p} (a : Ln o P X au vr ad es y n p) : Opens o X.s [(n.cm o, n.psi)] ⟨n, y.a.j, X.s.fp o y.a, y.text⟩ y.r (hr o y.a.ek y.a.pk) :=
    have : n.pk = y.a.pk := congrArg Note.pk a.nt
    ⟨a.lt L, by rw [this]; rfl, by rw [this]; exact a.nt, .head _⟩
  obtain ⟨g, r, _⟩ := PS.one_reading c num (op a) (op b) u.2.2.2 u'.2.2.2 q.2.2.2.1
  obtain ⟨g1, _, _, g2⟩ := Got.mk.inj g
  exact ⟨by simp only [e, e', entry, mid, q.1, q.2.1, f, g1, g2, r, num _ _ l.1 l.2 q.2.2.2.2], q.1, q.2.1, g1, r⟩
#print axioms recv_entry
#print axioms recv_two
#print axioms one_plain
#print axioms lab_binds
end LedgerRules.ChainCircuits.PD
