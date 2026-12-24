import LedgerRules.StaticMemo
import LedgerRules.SafeNum
/-! The static memo by itself: round trips, what the check gives, what readers accept, binding, codec. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.PS
open List Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X X' : PS W} {D : List (Call W)}
variable (o X) in
structure Law : Prop where
  xor : ∀ a k, X.xor (X.xor a k) k = a
  un : ∀ n : Nat, n < 2 ^ 256 → X.un (o.num n) = n
  g : 0 < X.g
  ver : X.ver < 128
variable (X) in
/-- the KEM fails on key seed s and coin m -/
def Fails (s : W × W) (m : W) : Prop := ¬ (X.dec s (X.enc (X.ek s) m).1 = (X.enc (X.ek s) m).2 ∧ X.re s (X.enc (X.ek s) m).1 = true)
theorem gd {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by unfold guard; split <;> simp [*]
theorem mask_len {r ks l} : (X.mask o r ks l).length = l.length := length_mapIdx
theorem mask_mask (L : Law o X) {r ks l} : X.mask o r ks (X.mask o r ks l) = l := by
  simp only [mask, mapIdx_mapIdx, Function.comp_def, L.xor]; exact ext_getElem (by simp) (by simp)
theorem unpack_pack (L : Law o X) {v j p} (a : j < 2 ^ 128) (b : p < 2 ^ 64) : X.unpack (pack o v j p) = (v, j, p) := by
  have := v.toNat_lt
  rw [unpack, pack, L.un _ (by omega)]
  refine Prod.ext (UInt64.toNat_inj.1 ?_) (Prod.ext ?_ ?_) <;> simp only [UInt64.toNat_ofNat'] <;> omega
theorem Law.lt (L : Law o X) {j} (h : X.has j = true) : j < 2 ^ 128 := by have := L.ver; simp only [has, beq_iff_eq] at h; omega
theorem Law.inn (L : Law o X) {x} : X.inn x < 2 ^ 128 ∧ X.has (X.inn x) = false := by
  have := L.ver; simp only [has, PS.inn, idx, beq_eq_false_iff_ne]; omega
theorem has_out {j} (h : X.has j = true) : X.inner j = false := by simp only [has, inner, beq_iff_eq, beq_eq_false_iff_ne] at *; omega
theorem has_idx {x} : X.has (X.idx x) = true := by simp only [has, idx, beq_iff_eq]; omega
variable (o P X) in
/-- what a line of the check tested -/
structure Ln (au vr : W) (es : List (List W)) (y : Payee W) (n : Note W) (p : Nat) : Prop where
  j : (if y.own then X.inner y.a.j else X.has y.a.j) = true
  t : y.text.length = X.t
  ek : y.a.ek.length = X.len + 1 ∧ X.ok y.a.ek.tail = true
  nt : n = note o y.a.pk n.psi y.r (X.fp o y.a) n.v y.text (hr o y.a.ek y.a.pk)
  mem : X.entry o (X.key o vr 1 0) y n p ∈ es
  own : y.own = true → y.a.pk = (pakV o au vr y.a.j).pk o P
theorem Ln.lt (L : Law o X) {au vr es y n p} (h : Ln o P X au vr es y n p) : y.a.j < 2 ^ 128 := by
  have := L.ver; have := h.j; split at this <;> simp only [has, inner, beq_iff_eq] at this <;> omega
variable (o X) in
def face (y : Payee W) : Shown W := ⟨X.fp o y.a, o.H DomainTagNumber.stx y.text, !y.own, y.own⟩
variable (on : ∀ c, P.off c = false)
include on
theorem line_iff {ys au vr es x l} : X.line o P ys au vr es x = some l ↔
    ∃ y, ys.find? (X.fits o x.1) = some y ∧ Ln o P X au vr es y x.1 x.2 ∧ l = face o X y := by
  simp only [line, on, all_cons, all_nil, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, contains_iff_mem, Option.bind_eq_bind,
    Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.or_eq_true, Bool.not_eq_true']
  exact exists_congr fun y => and_congr_right fun e => ⟨fun ⟨_, ⟨⟨⟨a, b⟩, c⟩, d, f, g⟩, h⟩ =>
      ⟨⟨a, b, ⟨c, d⟩, beq_iff_eq.1 (show X.fits o x.1 y = true from find?_some e), f, fun k => g.resolve_left (by simp [k])⟩, h.symm⟩,
    fun ⟨⟨a, b, ⟨c, d⟩, _, f, g⟩, h⟩ => ⟨(), ⟨⟨⟨a, b⟩, c⟩, d, f, by cases k : y.own; exact .inl rfl; exact .inr (g k)⟩, h.symm⟩⟩
omit on in
theorem mapM_zip {α β} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m ↔ m.length = l.length ∧ ∀ x ∈ l.zip m, f x.1 = some x.2
  | [], m => by simp [eq_comm]
  | a :: l, [] => by simp [Option.bind_eq_some_iff]
  | a :: l, b :: m => by simp [Option.bind_eq_some_iff, mapM_zip (l := l), and_left_comm]
theorem chk_iff {ys au vr q ls} : X.chk o P ys au vr q = some ls ↔ ∃ m l, X.parse o q.hd.memo = some m ∧ q.plain = true ∧
    (∀ n, q.chg o P = some n → ∃ y, X.mine o P au vr q.hd = some y ∧ y.2.1 = n) ∧ l.length = (q.outsAt P).length ∧
    (∀ x ∈ (q.outsAt P).zip l, if X.isMine o P au vr q.hd x.1.1 then x.2 = kept o else X.line o P ys au vr m.2 x.1 = some x.2) ∧
    ls = l ++ (q.chg o P).toList.map fun _ => kept o := by
  simp only [chk, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, mapM_zip, Option.pure_def, Option.some.injEq,
    Bool.false_or, Option.all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.and_eq_true]
  exact ⟨fun ⟨m, a, _, ⟨b, c⟩, l, ⟨d, e⟩, g⟩ => ⟨m, l, a, b, c, d, fun x k => by have := e x k; split <;> simp_all, g.symm⟩,
    fun ⟨m, l, a, b, c, d, e, g⟩ => ⟨m, a, (), ⟨b, c⟩, l, ⟨d, fun x k => by have := e x k; split <;> simp_all⟩, g.symm⟩⟩
omit on in
theorem outsAt_fst (q : SReq W) : (q.outsAt P).map (·.1) = q.acts false := by
  simp only [SReq.outsAt, SReq.acts, map_flatMap, map_map, filter_flatMap]
  conv => rhs; rw [← zipIdx_map_fst 0 q.cells, flatMap_map]
  congr 1; funext c; conv => rhs; rw [← zipIdx_map_fst 0 c.1.acts, filter_map, map_map]
  rfl
theorem chk_len {ys au vr q ls} (h : X.chk o P ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  obtain ⟨_, _, _, _, _, a, _, rfl⟩ := (chk_iff on).1 h
  simp [SReq.paid, a, ← outsAt_fst (P := P) q]
omit on in
theorem mine_some {au vr h m} (e : X.mine o P au vr h = some m) : m.2.1.pk = (pakV o au vr m.1).pk o P ∧ h.As.getLast? = some m.2.1.psi ∧
    ∀ s, (m.2.2 s).pk = m.2.1.pk ∧ (m.2.2 s).psi = s := by
  simp only [mine, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, a, _, _, e⟩ := e
  split at e <;> cases e; exact ⟨rfl, a, fun _ => ⟨rfl, rfl⟩⟩
omit on in
theorem chunks_flat {k} (k0 : 0 < k) : ∀ {es : List (List W)}, (∀ e ∈ es, e.length = k) → chunks k (es.flatten.length / k) es.flatten = es
  | [], _ => by simp [chunks]
  | e :: es, h => by
    have a := h e (.head _)
    rw [flatten_cons, length_append, a, Nat.add_div_left _ k0, chunks, take_left' a, drop_left' a, chunks_flat k0 fun _ m => h _ (.tail _ m)]
omit on in
theorem parse_put {vr A rcm w j v es} (h : ∀ e ∈ es, e.length = X.wide) :
    X.parse o (X.par o :: X.ownRec o vr A rcm w j v ++ es.flatten) = some (X.ownRec o vr A rcm w j v, es) := by
  simp [parse, ownRec, mask, ← length_flatten, chunks_flat (show 0 < X.wide by unfold wide; omega) h]
omit on in
theorem mine_rec (L : Law o X) {au vr A rcm w j v es} {h : Hd W} (a : h.As.getLast? = some A) (l : j < 2 ^ 128)
    (e : X.parse o h.memo = some (X.ownRec o vr A rcm w j v, es)) : X.mine o P au vr h = some (j, ⟨(pakV o au vr j).pk o P, A, rcm, w⟩,
      fun s => ⟨(pakV o au vr j).pk o P, s, o.H DomainTagNumber.rcm [X.seedC o vr j v, s], v⟩) := by
  simp [mine, a, e, ownRec, mask_mask L, unpack_pack L l v.toNat_lt]
omit on in
theorem ct_entry {k y n p} (t : y.text.length = X.t) : X.ct (X.entry o k y n p) = (X.enc y.a.ek.tail (o.H DomainTagNumber.sm [k, X.fp o y.a, n.cm o, o.num p])).1 := by
  simp only [ct, entry, show 6 + X.t = 5 + X.t + 1 by omega, drop_succ_cons]
  exact drop_left' (by simp [mask_len, mid, t]; omega)
omit on in
theorem half_lt {k i x} (l : x < 2 ^ 128) : X.half o k i x < 2 ^ 128 := Nat.xor_lt_two_pow l (Nat.mod_lt _ (by decide))
omit on in
theorem half_half {k i x} : X.half o k i (X.half o k i x) = x := by simp [half, Nat.xor_assoc]
omit on in
theorem halves (L : Law o X) {a b : Nat} (u : a < 2 ^ 128) (v : b < 2 ^ 128) :
    X.un (o.num (a + 2 ^ 128 * b : Nat)) % 2 ^ 128 = a ∧ X.un (o.num (a + 2 ^ 128 * b : Nat)) / 2 ^ 128 = b := by rw [L.un _ (by omega)]; omega
omit on in
/-- both readers, on any entry that begins with word 0 and mid -/
theorem both (L : Law o X) {ovk k a p y prs g rest} {n : Note W} (la : a < 2 ^ 128) (pl : p < 2 ^ 64) (pr : prs[p]? = some (n.cm o, n.psi)) {e}
    (ee : e = o.num (a + 2 ^ 128 * X.half o k 1 p : Nat) :: (X.mid o ovk k (o.H DomainTagNumber.sc (X.ct e)) y (n.cm o) ++ rest))
    (f : ∀ {who}, who y.a.j (n.cm o) = some (y.a.pk, hr o y.a.ek y.a.pk) → X.opn o P prs y.r e who = some g) : X.out o P ovk prs e = some g ∧
    ∀ ik pkOf ek, y.a.ek = X.tau o ik y.a.j y.a.pk :: ek → pkOf y.a.j y.a.pk = some y.a.pk → X.fin o P ik pkOf prs e k ek y.a.j = some g := by
  have a0 : X.plc o k e = p := by rw [plc, ee, headD_cons, (halves L la (half_lt (by omega))).2, half_half]
  have a1 : X.rOf o k (n.cm o) e = y.r := by rw [rOf, ee]; exact L.xor ..
  have a3 : X.pkIn o k (n.cm o) e = y.a.pk := by rw [pkIn, ee]; exact L.xor ..
  have a2 : e.getD 2 ovk = X.xor k (pad o 1 0 [ovk, o.H DomainTagNumber.sc (X.ct e)]) := (congrArg (·.getD 2 ovk) ee :)
  have a4 : e.getD 4 ovk = X.xor (hr o y.a.ek y.a.pk) (pad o 2 0 [ovk, o.H DomainTagNumber.sc (X.ct e), n.cm o]) := (congrArg (·.getD 4 ovk) ee :)
  refine ⟨?_, fun ik pkOf ek u v => ?_⟩
  · simp only [out, told, a2, a4, L.xor, a0, pr, a1, a3, Option.bind_eq_bind, Option.bind_some]; exact f (by simp)
  · simp only [fin, a0, pr, a3, v, Option.filter_some, beq_self_eq_true, Bool.or_true, ite_true, ← u, a1, Option.bind_eq_bind, Option.bind_some]; exact f (by simp)
variable (L : Law o X) {au vr k : W} {es : List (List W)} {y : Payee W} {n : Note W} {p : Nat} {prs : List (W × W)}
  (h : Ln o P X au vr es y n p) (pl : p < 2 ^ 64) (pr : prs[p]? = some (n.cm o, n.psi))
include L h pl pr
theorem opn_entry {who} (w : who y.a.j (n.cm o) = some (y.a.pk, hr o y.a.ek y.a.pk)) :
    X.opn o P prs y.r (X.entry o k y n p) who = some ⟨n, y.a.j, X.fp o y.a, y.text⟩ := by
  have e : ((X.entry o k y n p).drop 5).take (1 + X.t) = X.mask o 3 [y.r, o.H DomainTagNumber.sc (X.ct (X.entry o k y n p))] (pack o n.v y.a.j p :: y.text) := by
    rw [ct_entry h.t]; simp only [entry, drop_succ_cons, append_assoc]
    rw [drop_left' (by rfl), take_left' (by simp [mask_len, h.t]; omega)]
  have f : note o y.a.pk n.psi y.r (X.fpOf o y.a.j y.a.pk (hr o y.a.ek y.a.pk)) n.v y.text (hr o y.a.ek y.a.pk) = n := h.nt.symm
  simp only [opn, e, mask_mask L, unpack_pack L (h.lt L) pl, pr, w, f, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, Bool.or_true, guard, ite_true]; rfl
theorem out_entry : X.out o P k prs (X.entry o k y n p) = some ⟨n, y.a.j, X.fp o y.a, y.text⟩ :=
  (both L (half_lt (h.lt L)) pl pr (by rw [ct_entry h.t, entry, append_assoc]) (opn_entry on L h pl pr)).1
theorem recv_entry {ik pkOf} (hj : X.has y.a.j = true) (ek : y.a.ek = X.tau o ik y.a.j y.a.pk :: X.ek (X.dk o ik (X.scope o ik y.a.j))) (pk : pkOf y.a.j y.a.pk = some y.a.pk) :
    X.recv o P ik pkOf prs (X.entry o k y n p) (X.scope o ik y.a.j) = some ⟨n, y.a.j, X.fp o y.a, y.text⟩ ∨
    X.Fails (X.dk o ik (X.scope o ik y.a.j)) (o.H DomainTagNumber.sm [k, X.fp o y.a, n.cm o, o.num p]) := by
  refine (Decidable.em _).imp_left fun c => ?_
  have e1 : X.ek (X.dk o ik (X.scope o ik y.a.j)) = y.a.ek.tail := by rw [ek]; rfl
  rw [e1] at c
  have f := (both L (half_lt (h.lt L)) pl pr (by rw [ct_entry h.t, entry, append_assoc]) (opn_entry (k := k) on L h pl pr)).2 ik pkOf _ ek pk
  have a {z} : X.un ((X.entry o k y n p).headD z) % 2 ^ 128 = _ := (halves L (half_lt (h.lt L)) (half_lt (by omega))).1
  simp only [recv, e1, ct_entry h.t, c.1, c.2, a, half_half, hj, Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, Bool.or_true, Bool.and_self, guard, ite_true, Option.pure_def] at f ⊢
  exact f
omit L h pl pr
variable (o X) in
/-- an opening: the note is made from r and hr, and its fingerprint from (j, pk, hr) -/
def Opens (prs : List (W × W)) (g : Got W) (r hr : W) : Prop := g.j < 2 ^ 128 ∧ g.fp = X.fpOf o g.j g.nt.pk hr ∧
  g.nt = note o g.nt.pk g.nt.psi r g.fp g.nt.v g.text hr ∧ (g.nt.cm o, g.nt.psi) ∈ prs
theorem opn_some {r e who g} (h : X.opn o P prs r e who = some g) : ∃ hr, who g.j (g.nt.cm o) = some (g.nt.pk, hr) ∧ Opens o X prs g r hr := by
  unfold opn at h; split at h
  · simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, b, c, d, _, e, rfl⟩ := h
    exact ⟨c.2, e ▸ d, Nat.mod_lt _ (by decide), rfl, rfl, e ▸ mem_of_getElem? b⟩
  · cases h
theorem fin_some {ik pkOf e k ek j g} (h : X.fin o P ik pkOf prs e k ek j = some g) : g.j = j ∧ (∃ u, pkOf g.j u = some g.nt.pk) ∧
    let h := hr o (X.tau o ik g.j g.nt.pk :: ek) g.nt.pk; Opens o X prs g (X.rOf o k (g.nt.cm o) e) h := by
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨pk, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, c, d⟩ := opn_some on h
  simp only [on, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at c
  obtain ⟨⟨rfl, rfl⟩, e⟩ := Option.ite_none_right_eq_some.1 c
  cases e; exact ⟨rfl, ⟨_, (Option.filter_eq_some_iff.1 a).1⟩, d⟩
theorem out_some {e g} (h : X.out o P k prs e = some g) : let t := X.told o k (g.nt.cm o) e
    X.opn o P prs t.1 e (fun _ _ => some t.2) = some g ∧ Opens o X prs g t.1 t.2.2 := by
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, c, d⟩ := opn_some on h
  simp only [on, Bool.false_or, beq_iff_eq] at c
  obtain ⟨rfl, e⟩ := Option.ite_none_right_eq_some.1 c
  refine ⟨?_, by rw [Option.some.inj e]; exact d⟩
  unfold opn at h ⊢; dsimp only at h ⊢; split at h; rotate_left; cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h ⊢
  obtain ⟨x, a, y, b, h⟩ := h; exact ⟨x, a, y, b.2, h⟩
/-- A trial under key i opens only a note of an address that key i serves: credit links no two keys. -/
theorem recv_some {ik pkOf e i g} (h : X.recv o P ik pkOf prs e i = some g) :
    X.scope o ik g.j = i ∧ X.has g.j = true ∧ (∃ u, pkOf g.j u = some g.nt.pk) ∧ ∃ r, Opens o X prs g r (hr o (X.tau o ik g.j g.nt.pk :: X.ek (X.dk o ik i)) g.nt.pk) := by
  simp only [recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at h
  obtain ⟨_, b, h⟩ := h
  obtain ⟨u, a, d⟩ := fin_some on h
  rw [← u] at b; exact ⟨b.1.1, b.1.2, a, _, d⟩
theorem sent_sound {b g} (h : g ∈ X.sent o P vr b) : ∃ r hr, Opens o X b.pairs g r hr := by
  simp only [sent, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  obtain ⟨_, _, _, _, h⟩ := h
  exact ⟨_, _, (out_some on h).2⟩
/-- A receipt names one address of the account in full, key included. -/
theorem incoming_sound {b g} (h : g ∈ X.incoming o P (X.key o vr 0 0) (fun j _ => some ((pakV o au vr j).pk o P)) b) : X.has g.j = true ∧
    g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.fp = X.fp o (X.adr o P au vr g.j) ∧ ∃ r, Opens o X b.pairs g r (hr o (X.adr o P au vr g.j).ek g.nt.pk) := by
  simp only [incoming, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  obtain ⟨_, _, _, _, i, _, h⟩ := h
  obtain ⟨rfl, a, ⟨_, b⟩, r, c⟩ := recv_some on h
  have b := (Option.some.inj b).symm
  exact ⟨a, b, c.2.1.trans (by rw [b]; rfl), r, by simp only [adr, ← b]; exact c⟩
omit on in
theorem mem_scan {b g} : g ∈ X.scan o P au vr b ↔ g ∈ X.incoming o P (X.key o vr 0 0) (fun j _ => some ((pakV o au vr j).pk o P)) b ∨
    (g ∈ X.sent o P vr b ∧ (P.off (.slot 94) || X.inner g.j && g.nt.pk == (pakV o au vr g.j).pk o P) = true) ∨ g ∈ X.change o P au vr b := by
  simp only [scan, mem_eraseDups, mem_append, mem_filter, or_assoc]
/-- Scan gives only notes of the account that the body files. -/
theorem scan_sound {b g} (h : g ∈ X.scan o P au vr b) : g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.nt.cm o ∈ b.leaves := by
  have f {r s} (c : Opens o X b.pairs g r s) : g.nt.cm o ∈ b.leaves := mem_append_left _ (mem_map.2 ⟨_, c.2.2.2, rfl⟩)
  simp only [mem_scan, on, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at h
  obtain h | h | h := h
  · exact let ⟨_, a, _, _, c⟩ := incoming_sound on h; ⟨a, f c⟩
  · exact let ⟨_, _, c⟩ := sent_sound on h.1; ⟨h.2.2, f c⟩
  · simp only [change, on, mem_flatMap, Option.mem_toList, mem_map, mem_filter, mem_cons, Bool.false_or, beq_iff_eq] at h
    obtain ⟨m, a, _, ⟨rfl | ⟨u, c, rfl⟩, e⟩, rfl⟩ := h
    · exact ⟨(mine_some a).1, mem_append_right _ (mem_singleton.2 e)⟩
    · exact ⟨((mine_some a).2.2 _).1.trans (mine_some a).1, mem_append_left _ (mem_map.2 ⟨_, c, e.symm⟩)⟩
omit on
variable (o X) in
def fpC (a : Adr W) : List (Call W) := [(DomainTagNumber.sf, [X.par o, o.num a.j, a.pk, hr o a.ek a.pk]), (DomainTagNumber.sr, o.H DomainTagNumber.se a.ek.tail :: a.pk :: a.ek.take 1), (DomainTagNumber.se, a.ek.tail)]
variable (c : NC o.H (zero o) D) (num : NumInj o)
include c num
/-- The fingerprint fixes version, index, payment key and encapsulation key. -/
theorem fp_binds {a a'} (k : fpC o X a ⊆ D) (k' : fpC o X' a' ⊆ D) (j : a.j < 2 ^ 128) (j' : a'.j < 2 ^ 128) (e : X.fp o a = X'.fp o a') :
    X.par o = X'.par o ∧ a = a' := by
  simp only [fpC, cons_subset] at k k'
  have := (c.args k.1 k'.1 e).2
  simp only [cons.injEq, and_true] at this
  have u := (c.args k.2.2.1 k'.2.2.1 (cons.inj (c.args k.2.1 k'.2.1 this.2.2.2).2).1).2
  have u : a.ek = a'.ek := by rw [← take_append_drop 1 a.ek, drop_one, u, (cons.inj (cons.inj (c.args k.2.1 k'.2.1 this.2.2.2).2).2).2, ← drop_one, take_append_drop]
  have v := num _ _ (by omega) (by omega) this.2.1
  cases a; cases a'; simp_all
variable (o X) in
def gotC (g : Got W) (r hr : W) : List (Call W) := [(DomainTagNumber.cm, [kOf (val o) g.nt.rcm g.nt.pk, g.nt.psi, (val o).n g.nt.v]), (DomainTagNumber.k, [g.nt.rcm, g.nt.pk]),
  (DomainTagNumber.rcm, [seed o r g.fp g.nt.v g.text hr, g.nt.psi]), (DomainTagNumber.ss, [r, g.fp, (val o).n g.nt.v, o.H DomainTagNumber.stx g.text, hr]), (DomainTagNumber.stx, g.text), (DomainTagNumber.sf, [X.par o, o.num g.j, g.nt.pk, hr])]
/-- One reading an output: any two openings of one cm, by any keys and versions, agree. -/
theorem one_reading {prs' g g' r r' s s'} (a : Opens o X prs g r s) (b : Opens o X' prs' g' r' s') (k : gotC o X g r s ⊆ D) (k' : gotC o X' g' r' s' ⊆ D)
    (e : g.nt.cm o = g'.nt.cm o) : g = g' ∧ r = r' ∧ s = s' ∧ X.par o = X'.par o := by
  simp only [gotC, cons_subset] at k k'
  have e1 := (c.args k.1 k'.1 e).2
  simp only [cons.injEq, and_true] at e1
  have e2 := (c.args k.2.1 k'.2.1 e1.1).2
  simp only [cons.injEq, and_true] at e2
  have e3 := (c.args k.2.2.1 k'.2.2.1 ((congrArg Note.rcm a.2.2.1).symm.trans (e2.1.trans (congrArg Note.rcm b.2.2.1)))).2
  have e4 := (c.args k.2.2.2.1 k'.2.2.2.1 (cons.inj e3).1).2
  simp only [cons.injEq, and_true] at e4
  have e5 := (c.args k.2.2.2.2.1 k'.2.2.2.2.1 e4.2.2.2.1).2
  have e6 := (c.args k.2.2.2.2.2.1 k'.2.2.2.2.2.1 (a.2.1.symm.trans (e4.2.1.trans b.2.1))).2
  simp only [cons.injEq, and_true] at e6
  have e7 := num _ _ (by have := a.1; omega) (by have := b.1; omega) e6.2.1
  have e8 := num.n e1.2.2
  obtain ⟨⟨⟩⟩ := g; obtain ⟨⟨⟩⟩ := g'; simp_all
/-- One plaintext a pad: two checked entries with one ciphertext digest are one entry, unless two (key, coin) give one ciphertext. -/
theorem one_plain (L : Law o X) {au' vr' k' es' y' n' p'} (a : Ln o P X au vr es y n p) (b : Ln o P X au' vr' es' y' n' p') (l : p < 2 ^ 256 ∧ p' < 2 ^ 256) :
    let m := [k, X.fp o y.a, n.cm o, o.num p]; let m' := [k', X.fp o y'.a, n'.cm o, o.num p']; let e := X.entry o k y n p; let e' := X.entry o k' y' n' p'
    (DomainTagNumber.sm, m) :: (DomainTagNumber.sc, X.ct e) :: fpC o X y.a ++ gotC o X ⟨n, y.a.j, X.fp o y.a, y.text⟩ y.r (hr o y.a.ek y.a.pk) ⊆ D →
    (DomainTagNumber.sm, m') :: (DomainTagNumber.sc, X.ct e') :: fpC o X y'.a ++ gotC o X ⟨n', y'.a.j, X.fp o y'.a, y'.text⟩ y'.r (hr o y'.a.ek y'.a.pk) ⊆ D →
    o.H DomainTagNumber.sc (X.ct e) = o.H DomainTagNumber.sc (X.ct e') → e = e' ∧ k = k' ∧ n = n' ∧ y.r = y'.r ∨
      o.H DomainTagNumber.sm m ≠ o.H DomainTagNumber.sm m' ∧ (X.enc y.a.ek.tail (o.H DomainTagNumber.sm m)).1 = (X.enc y'.a.ek.tail (o.H DomainTagNumber.sm m')).1 := by
  intro m m' e e' u u' h
  simp only [cons_append, cons_subset, append_subset] at u u'
  refine (Decidable.em _).imp (fun q => ?_) (⟨·, ct_entry a.t ▸ ct_entry b.t ▸ (c.args u.2.1 u'.2.1 h).2⟩)
  have q := (c.args u.1 u'.1 q).2
  simp only [m, m', cons.injEq, and_true] at q
  have f := (fp_binds c num u.2.2.1 u'.2.2.1 (a.lt L) (b.lt L) q.2.1).2
  have op {au vr es y n p} (a : Ln o P X au vr es y n p) : Opens o X [(n.cm o, n.psi)] ⟨n, y.a.j, X.fp o y.a, y.text⟩ y.r (hr o y.a.ek y.a.pk) :=
    have : n.pk = y.a.pk := congrArg Note.pk a.nt
    ⟨a.lt L, by rw [this]; rfl, by rw [this]; exact a.nt, .head _⟩
  obtain ⟨g, r, _⟩ := one_reading c num (op a) (op b) u.2.2.2 u'.2.2.2 q.2.2.1
  obtain ⟨g1, _, _, g2⟩ := Got.mk.inj g
  exact ⟨by simp only [e, e', entry, mid, q.1, f, g1, g2, r, num _ _ l.1 l.2 q.2.2.2], q.1, g1, r⟩
end LedgerRules.ChainCircuits.PS
