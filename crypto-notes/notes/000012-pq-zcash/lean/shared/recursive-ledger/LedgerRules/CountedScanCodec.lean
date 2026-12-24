import LedgerRules.CountedPayments
/-! The payment protocol: what a press gives, what readers accept, the slow scan, codec. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.PaymentProtocol
open List PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : PS W} {au vr : W}
variable (o X) in
structure Law : Prop where
  xor : ∀ a k, X.xor (X.xor a k) k = a
  un : ∀ n : Nat, n < 2 ^ 256 → X.un (o.num n) = n
  ct : ∀ s m, (X.enc (X.ek s) m).1 ≠ []
theorem gd {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by unfold guard; split <;> simp [*]
theorem mask_mask (L : Law o X) {r ks l} : X.mask o r ks (X.mask o r ks l) = l := by
  simp only [mask, mapIdx_mapIdx, Function.comp_def, L.xor]; exact ext_getElem (by simp) (by simp)
theorem mapM_zip {α β} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m ↔ m.length = l.length ∧ ∀ x ∈ l.zip m, f x.1 = some x.2
  | [], m => by simp [eq_comm]
  | a :: l, [] => by simp [Option.bind_eq_some_iff]
  | a :: l, b :: m => by simp [Option.bind_eq_some_iff, mapM_zip (l := l), and_left_comm]
/-- whatever rows, posts and servers gave: a credited note is on the wallet's key, a leaf, unspent -/
theorem credit_sound {Hs a l n} (on : ∀ c, P.off c = false) (h : n ∈ credit o P Hs au vr a l) : ∃ j, (j, n) ∈ l ∧ n.pk = (pakV o au vr j).pk o P ∧
    (∃ b ∈ a.leaves, n.cm o ∈ b) ∧ a.live o P Hs ((pakV o au vr j).mkk o P n) = true := by
  simp only [credit, mem_eraseDups, mem_map, mem_filter, accept, on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at h
  obtain ⟨⟨j, m⟩, ⟨a, ⟨b, c⟩, e⟩, rfl⟩ := h; exact ⟨j, a, b, c, e⟩
/-- What hosts do: a leaf, and nf_e absent from the true word table of every epoch from birth b. Owed by the recursive design's node: a pair that shows nf_x is mined in epoch x or x + 1,
    not before birth, and has nf_(x+1) second. -/
theorem host_credit {Hs : Hist} {Z} {a : Arch W Z} {k : PK W} {n : Note W} {b} (pk : n.pk = k.pk o P) (lf : ∃ l ∈ a.leaves, n.cm o ∈ l) : let nf (x : Nat) := Hs.Nf (val o) (k.mkk o P n) (.ofNat x)
    (∀ y ∈ a.views.zipIdx, ∀ g ∈ y.1.pairs, g.2.1 = nf g.1 → b ≤ y.2 / P.E ∧ (g.1 = y.2 / P.E ∨ g.1 + 1 = y.2 / P.E ∧ g.2.2 = nf (g.1 + 1))) →
    (∀ e, b ≤ e → nf e ∉ setOf P false a.views e) → accept o P Hs a k n = true := by
  intro nf c t
  simp only [accept, Arch.live, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem, all_eq_true, bne_iff_ne]
  refine ⟨⟨.inr pk, .inr lf⟩, .inr fun v m g p e => ?_⟩
  obtain ⟨i, q⟩ := getElem?_of_mem m; have m : (v, i) ∈ a.views.zipIdx := mk_mem_zipIdx_iff_getElem?.2 q
  rw [getElem?_map] at e; obtain ⟨j, u, e⟩ := Option.map_eq_some_iff.1 e
  have : j = g.1 := by obtain ⟨_, u⟩ := List.getElem?_eq_some_iff.1 u; simpa using u.symm
  subst this
  obtain ⟨l, w⟩ := c _ m g p e.symm
  refine t _ l (mem_reverse.2 (mem_flatMap.2 ⟨_, m, mem_filterMap.2 ⟨g, p, ?_⟩⟩))
  dsimp only at w ⊢; rcases w with w | ⟨w, z⟩ <;> simp [← w, ← e, nf]; simpa [nf] using z
theorem rows_fee {h : Hd W} {r f} (g) (m : r ∈ rowsH o X h f) : { r with fee := g } ∈ rowsH o X h g ∧ h.As.getLast? = some r.A := by
  simp only [rowsH, mem_flatMap, mem_map, Option.mem_toList] at *
  obtain ⟨p, a, A, b, y, c, rfl⟩ := m; exact ⟨⟨p, a, A, b, y, c, rfl⟩, b⟩
variable (o X) in
/-- row r carries note n for payee y of the payer with ovk -/
structure Car (ovk : W) (y : Payee W) (n : Note W) (r : Rw W) : Prop where
  nt : fits o X ovk n y = true
  e : r.e = entry o X ovk r.A y n
  ct : r.ct = if y.a.j = 0 then (chan o X ovk y).1 else []
  nz : 0 < n.v.toNat
  salt : y.r = o.num (X.un y.r % 2 ^ 20 : Nat)
variable (o P X au vr) in
/-- r is the record of its bundle and gives note n -/
def Rec (n : Note W) (r : Rw W) : Prop := r.ct = [] ∧ r.tag = some (tagO o X vr r.A) ∧ ∃ g ∈ opnO o P X au vr r, g.nt = n ∧ n.pk = (pakV o au vr g.j).pk o P
variable (o P X au vr) in
def To (a : Nat) (y : Payee W) : Prop := adr o P X au vr a = (y.a.pk, y.a.ek)
variable (o X vr) in
/-- decapsulation fails for address a on the channel's coin -/
def Fails (ovk : W) (a : Nat) (y : Payee W) : Prop := let c := X.enc y.a.ek (o.H DomainTagNumber.sm [ovk, fp o X y.a.pk y.a.ek, y.r]); X.dec (X.dk o (X.key o vr 0 0) a) c.1 ≠ c.2
variable (o X) in
def got (a : Nat) (y : Payee W) (n : Note W) : Got W := ⟨n, jx X a, fp o X y.a.pk y.a.ek, y.text⟩
theorem Car.opn (L : Law o X) {ovk y n r a} (c : Car o X ovk y n r) (t : To o P X au vr a y) : opnI o P X au vr a (chan o X ovk y).2 r = some (got o X a y n) := by
  have v : n.v.toNat < 2 ^ 64 := n.v.toNat_lt
  have u := L.un n.v.toNat (by omega); have f := beq_iff_eq.1 c.nt
  unfold To at t
  simp only [opnI, c.e, entry, box, mask_mask L, u, t, v, c.nz, decide_true, Bool.and_self, Bool.or_true, UInt64.ofNat_toNat, ← f, got]; rfl
theorem To.ct (L : Law o X) {ovk a y} (t : To o P X au vr a y) : (chan o X ovk y).1 ≠ [] := by
  have e : X.ek (X.dk o (X.key o vr 0 0) a) = y.a.ek := congrArg Prod.snd t
  simp only [chan, ← e]; exact L.ct _ _
theorem Car.tag {ovk y n r} (c : Car o X ovk y n r) : r.tag = some (tagY o X ovk y) := by simp [Rw.tag, c.e, entry]
theorem Car.key {ovk y n r a} (c : Car o X ovk y n r) (t : To o P X au vr a y) (z : y.a.j = 0) (k : ¬ Fails o X vr ovk a y) : keyF o X vr a r = (chan o X ovk y).2 := by
  have e : X.ek (X.dk o (X.key o vr 0 0) a) = y.a.ek := congrArg Prod.snd t
  simp only [Fails, ne_eq, Decidable.not_not] at k
  simp only [keyF, c.ct, z, if_true, chan, e, k]
theorem opnR_pk {r m} (h : opnR o P X au vr r = some m) : m.2.1.pk = (pakV o au vr m.1).pk o P ∧ m.2.2.pk = (pakV o au vr m.1).pk o P := by
  unfold opnR at h; split at h; split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  all_goals cases h
/-- A passed check: at any fee, each output with its line, and the fee note, has its row in the signed head -/
theorem pressed (on : ∀ c, P.off c = false) {ys q ls} (h : chk o P X ys au vr q = some ls) (fee : U) :
    ls.length = (q.paid o P).length ∧ (∀ x ∈ (q.acts false).zip ls, ∃ r ∈ rowsH o X q.hd fee, x.2 = kept o ∧ Rec o P X au vr x.1 r ∨
      ∃ y ∈ ys, x.2 = ⟨fp o X y.a.pk y.a.ek, o.H DomainTagNumber.stx y.text, true, false⟩ ∧ X.ok y.a.ek = true ∧ Car o X (X.key o vr 1 0) y x.1 r) ∧
    ∀ n, q.chg o P = some n → ∃ r ∈ rowsH o X q.hd fee, Rec o P X au vr (atFee n fee.toNat) r := by
  simp only [chk, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, mapM_zip, Option.pure_def, Option.some.injEq,
    Bool.false_or, Option.all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  obtain ⟨A, hA, _, ⟨-, c⟩, l, ⟨d, e⟩, rfl⟩ := h
  have R {r m} (a : (rowsH o X q.hd 0).find? (fun r => r.ct == [] && r.tag == some (tagO o X vr A)) = some r) (b : opnR o P X au vr r = some m) :
      ∃ r ∈ rowsH o X q.hd fee, Rec o P X au vr m.2.2 r ∧ Rec o P X au vr (atFee m.2.1 fee.toNat) r := by
    have t := find?_some a; simp only [Bool.and_eq_true, beq_iff_eq] at t
    cases Option.some.inj (hA.symm.trans (rows_fee fee (mem_of_find?_eq_some a)).2)
    have b' : opnR o P X au vr { r with fee } = some m := b
    exact ⟨_, (rows_fee fee (mem_of_find?_eq_some a)).1, ⟨t.1, t.2, ⟨m.2.2, m.1, zero o, []⟩, by simp [opnO, b'], rfl, (opnR_pk b).2⟩,
      ⟨t.1, t.2, ⟨atFee m.2.1 fee.toNat, m.1, zero o, []⟩, by simp [opnO, b'], rfl, (opnR_pk b).1⟩⟩
  refine ⟨by simp [SReq.paid, d], fun x k => ?_, fun n k => ?_⟩
  · have k : x ∈ (q.acts false).zip l := by rw [← append_nil (q.acts false), zip_append d.symm] at k; simpa using k
    have := e x k; split at this
    · rename_i w; simp only [Option.any_eq_true, Option.bind_eq_some_iff, beq_iff_eq] at w; obtain ⟨m, ⟨r, a, b⟩, f⟩ := w; obtain ⟨r, a, b, -⟩ := R a b
      exact ⟨r, a, .inl ⟨(Option.some.inj this).symm, f ▸ b⟩⟩
    · simp only [line, on, all_cons, all_nil, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Option.bind_eq_bind,
        Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, any_eq_true] at this
      obtain ⟨y, a, _, ⟨nz, b, r, m, f, g⟩, t⟩ := this
      have u := rows_fee fee m; have : A = r.A := Option.some.inj (hA.symm.trans u.2); subst this
      exact ⟨_, u.1, .inr ⟨y, mem_of_find?_eq_some a, t.symm, b, find?_some a, f, g, Nat.pos_of_ne_zero fun z => by simp [show x.1.v = 0 from UInt64.toNat_inj.1 z] at nz, nz.1.1.2⟩⟩
  · obtain ⟨m, ⟨r, a, b⟩, rfl⟩ := c n k; obtain ⟨r, a, -, b⟩ := R a b; exact ⟨r, a, b⟩
/-- the slow scan: own records with NO premise on counters -/
theorem full_own {on k rs n r} (m : r ∈ rs) (h : Rec o P X au vr n r) (c : on (n.cm o) = true) :
    ∃ g ∈ full o P X au vr on k rs, g.nt = n ∧ n.pk = (pakV o au vr g.j).pk o P := by
  obtain ⟨-, -, g, a, rfl, b⟩ := h
  exact ⟨g, by simp only [full, mem_eraseDups, mem_filter, mem_flatMap, mem_append]; exact ⟨⟨r, m, .inl a⟩, c⟩, rfl, b⟩
/-- payments, at any number: the address is below k and the first contact y0 of the same salt is among the rows -/
theorem full_pay (L : Law o X) {on k rs ovk a y n r y0 n0 r0} (m : r ∈ rs) (h : Car o X ovk y n r) (t : To o P X au vr a y) (c : on (n.cm o) = true) (lt : a < k)
    (m0 : r0 ∈ rs) (h0 : Car o X ovk y0 n0 r0) (t0 : To o P X au vr a y0) (z : y0.a.j = 0) (e : y0.r = y.r) :
    got o X a y n ∈ full o P X au vr on k rs ∨ Fails o X vr ovk a y0 := by
  refine (Decidable.em (X.dec _ _ ≠ _)).symm.imp_left fun f => ?_
  have p := Prod.mk.inj (t0.symm.trans t)
  have ch : chan o X ovk y0 = chan o X ovk y := by simp only [chan, p.1, p.2, e]
  simp only [full, mem_eraseDups, mem_filter, mem_flatMap, mem_append, mem_filterMap, mem_map, wantF, mem_range]
  refine ⟨⟨r, m, .inr ⟨(a, keyF o X vr a r0), ⟨r0, ⟨m0, by simp [h0.ct, z, t0.ct L]⟩, _, ⟨⟨a, lt, rfl⟩, ?_⟩, rfl⟩, ?_⟩⟩, c⟩
  · unfold To at t0; simp [h0.tag, tagY, z, t0]
  · rw [h0.key t0 z f, ch]; exact h.opn L t
/-- No state: an address that the device showed is below 2^20, so full (2^20) finds each payment to it whose opening is mined, or the KEM fails on the first contact y0 -/
theorem shown_full (L : Law o X) {d sd c en a f on rs ovk y n r y0 n0 r0} (s : shw o P X d sd c en a = some ((y.a.pk, y.a.ek), f)) (m : r ∈ rs) (h : Car o X ovk y n r) (k : on (n.cm o) = true)
    (m0 : r0 ∈ rs) (h0 : Car o X ovk y0 n0 r0) (e : (y0.a.pk, y0.a.ek) = (y.a.pk, y.a.ek) ∧ y0.a.j = 0 ∧ y0.r = y.r) :
    got o X a y n ∈ full o P X (c.avk o d sd) (c.view o sd) on (2 ^ 20) rs ∨ Fails o X (c.view o sd) ovk a y0 := by
  simp only [shw, Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq] at s
  have t : To o P X (c.avk o d sd) (c.view o sd) a y := congrArg Prod.fst s.2
  exact full_pay L m h t k s.1.2 m0 h0 (t.trans e.1.symm) e.2.1 e.2.2
/-- A payer with seed and address: a salt below 2^20 opens the row, and once any first contact on that salt is mined the slow scan finds the note, or the KEM fails -/
theorem payer_finds (L : Law o X) {ovk y n r} (h : Car o X ovk y n r) : ∃ z < 2 ^ 20, y.r = o.num (z : Nat) ∧ (∀ t l, r.e = t :: l → box o X (chan o X ovk y).2 t r.A l = o.num n.v.toNat :: n.psi :: y.text) ∧
    ∀ {on k rs a y0 n0 r0}, r ∈ rs → To o P X au vr a y → on (n.cm o) = true → a < k → r0 ∈ rs → Car o X ovk y0 n0 r0 → To o P X au vr a y0 → y0.a.j = 0 → y0.r = o.num (z : Nat) →
      got o X a y n ∈ full o P X au vr on k rs ∨ Fails o X vr ovk a y0 :=
  ⟨_, Nat.mod_lt _ (by decide), h.salt, fun t l e => by rw [h.e, entry] at e; obtain ⟨rfl, rfl⟩ := cons.inj e; exact mask_mask L,
    fun m t c lt m0 h0 t0 z e => full_pay L m h t c lt m0 h0 t0 z (e.trans h.salt.symm)⟩
/-- a row under no asked tag opens to nothing, so reads on asks give the same round -/
def asked (a : List W × List W) (r : Rw W) : Bool := (if r.ct != [] then a.1 else a.2).any (r.tag == some ·)
theorem opens_asked {ga seen as s r} (h : asked (asks o P X ga au vr seen as s) r = false) (n : ∀ t ∈ seen, r.tag ≠ some t) : opens o P X ga au vr as s r = [] := by
  have k {l : List W} (h : (l.filter (!seen.contains ·)).any (r.tag == some ·) = false) t (m : t ∈ l) : ¬ (r.tag == some t) = true := fun e =>
    any_eq_false.1 h t (mem_filter.2 ⟨m, by simpa using fun z => n t z (beq_iff_eq.1 e)⟩) e
  unfold asked asks at h; simp only [opens]; split <;> rename_i c <;> simp only [c, if_true, if_false, Bool.false_eq_true] at h
  · rw [filter_eq_nil_iff.2 fun x m => k h _ (mem_map.2 ⟨x, m, rfl⟩)]; rfl
  · rw [if_neg fun e => by rw [Bool.and_eq_true] at e; exact k h _ (mem_append_left _ (mem_map.2 ⟨_, contains_iff_mem.1 e.1, rfl⟩)) e.2]
    exact flatMap_eq_nil_iff.2 fun c u => by rw [filter_eq_nil_iff.2 fun x m => k h _ (mem_append_right _ (mem_map.2 ⟨x, mem_flatMap.2 ⟨c, u, m⟩, rfl⟩))]; rfl
theorem split_spec : ∀ {l : List (Rw W)} {old}, (∀ r ∈ (split old l).1, r.tag ∉ old) ∧ ((split old l).1.map (·.tag)).Nodup ∧ (split old l).1 ++ (split old l).2 ~ l ∧ ∀ r ∈ l, r.tag ∈ old → r ∈ (split old l).2
  | [], _ => by simp [split]
  | r :: l, old => by
    obtain ⟨a, b, c, d⟩ := split_spec (l := l) (old := r.tag :: old)
    simp only [split]; split <;> rename_i e <;> simp only [contains_iff_mem] at e
    · exact ⟨fun x m t => a x m (mem_cons_of_mem _ t), b, perm_middle.trans (c.cons r), fun x m t => (mem_cons.1 m).elim (· ▸ mem_cons_self) fun m => mem_cons_of_mem _ (d x m (mem_cons_of_mem _ t))⟩
    · refine ⟨fun x m t => (mem_cons.1 m).elim (fun u => e (u ▸ t)) fun m => a x m (mem_cons_of_mem _ t), nodup_cons.2 ⟨fun m => ?_, b⟩, c.cons r,
        fun x m t => (mem_cons.1 m).elim (fun u => absurd (u ▸ t) e) fun m => d x m (mem_cons_of_mem _ t)⟩
      obtain ⟨x, m, u⟩ := mem_map.1 m; exact a x m (u ▸ mem_cons_self)
/-- keep: first rows in hand (any set that holds those asked now). seen: tags of EARLIER tables of this chain. One row a tag (split_spec), so no second turn. -/
theorem round_asked {ga on old l hit s} {seen : List W} {keep : Rw W → Bool} (n : ∀ t ∈ seen, some t ∈ old) (kp : ∀ r, asked (asks o P X ga au vr seen (hit s.2) s.1) r = true → keep r = true) :
    round o P X ga au vr on ⟨(split old l).1.filter keep, (split old l).2, hit⟩ s = round o P X ga au vr on ⟨(split old l).1, (split old l).2, hit⟩ s := by
  have a := (split_spec (l := l) (old := old)).1
  have : ((split old l).1.filter keep).flatMap (opens o P X ga au vr (hit s.2) s.1) = (split old l).1.flatMap (opens o P X ga au vr (hit s.2) s.1) := by
    generalize (split old l).1 = rs at a
    induction rs with
    | nil => rfl
    | cons r l ih =>
      have ih := ih fun x m => a x (mem_cons_of_mem _ m)
      cases k : keep r <;> simp [filter_cons, k, ih]
      exact opens_asked (Bool.eq_false_iff.2 fun e => by simp [kp r e] at k) fun t m e => a r mem_cons_self (e ▸ n t m)
  simp only [round, flatMap_append, this]
/-- a pressed memo has the one shape, and no tag twice -/
theorem pressed_shape (on : ∀ c, P.off c = false) {ys q ls} (h : chk o P X ys au vr q = some ls) : (rowsH o X q.hd 0).length = slots q.hd ∧ ((rowsH o X q.hd 0).map (·.tag)).Nodup := by
  simp only [chk, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, -, _, ⟨⟨-, c⟩, -⟩, -⟩ := h; exact c
theorem build_chk {Au low live x r p} (h : build o P Au X low live au vr x r = some p) : (chk o P X (r.to.map (·.1)) au vr p.q).isSome = true ∧ p.q.hd.memo.length ≤ 32768 := by
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Option.pure_def, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, -, _, -, m, -, _, ⟨a, b⟩, rfl⟩ := h; exact ⟨b, a⟩
theorem next_rule {g F busy i} (h : next g F busy = some i) : F < i ∧ i ≤ F + g ∧ busy i = false := by
  have a := mem_of_find?_eq_some h; have b := find?_some h
  simp only [mem_map, mem_range] at a; obtain ⟨k, c, rfl⟩ := a; exact ⟨by omega, by omega, by simpa using b⟩
/-- the post -/
theorem shut_opn (L : Law o X) {A pt} (h : pt ≠ []) : opnS o P X vr A (shut o X vr A pt) = some pt := by simp [opnS, shut, h, mask_mask L]
variable (o) in
def Coll (t : Nat) (a b : List W) : Prop := a ≠ b ∧ o.H t a = o.H t b
/-- a post that keeps an honest post's tag opens only under the same key and A with the same digest, or shows a collision on these inputs -/
theorem post_bound (on : P.off (.slot 121) = false) {vr' A A' c c' pt} (h : opnS o P X vr' A' (mac o X vr A c :: c') = some pt) :
    (X.key o vr 12 0 = X.key o vr' 12 0 ∧ A = A' ∧ (c = c' ∨ Coll o DomainTagNumber.stx c c')) ∨
    Coll o DomainTagNumber.sk [X.key o vr 12 0, X.par o, o.num 15, A, o.H DomainTagNumber.stx c] [X.key o vr' 12 0, X.par o, o.num 15, A', o.H DomainTagNumber.stx c'] := by
  simp only [opnS, on, Bool.false_or, beq_iff_eq, Option.ite_none_right_eq_some] at h
  refine (Decidable.em _).imp (fun e => ?_) fun e => ⟨e, h.1⟩
  simp only [cons.injEq, true_and, and_true] at e; exact ⟨e.1, e.2.1, (Decidable.em _).imp_right fun n => ⟨n, e.2.2⟩⟩
theorem chunks_flat {α β} {f : α → List β} {k t} : ∀ {l : List α}, (∀ x ∈ l, (f x).length = k) → chunks k l.length (l.flatMap f ++ t) = l.map f ∧ (l.flatMap f).length = k * l.length
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, h => by
    have e := h a mem_cons_self; have i := chunks_flat (f := f) (k := k) (t := t) (l := l) fun x m => h x (mem_cons_of_mem _ m)
    simp only [flatMap_cons, length_cons, chunks, append_assoc, map_cons, length_append, i.2, e, take_left' e, drop_left' e, i.1, Nat.mul_succ]; exact ⟨trivial, by omega⟩
theorem unpack_pack (L : Law o X) {v j p} (a : j < 2 ^ 128) (b : p < 2 ^ 64) : X.unpack (pack o v j p) = (v, j, p) := by
  have := v.toNat_lt
  rw [unpack, pack, L.un _ (by omega)]
  refine Prod.ext (UInt64.toNat_inj.1 ?_) (Prod.ext ?_ ?_) <;> simp only [UInt64.toNat_ofNat'] <;> omega
variable (o P au vr) in
structure Small (s : St W) (last : Nat) (ns : List (Nat × Note W × Nat)) : Prop where
  n : s.na < 2 ^ 48 ∧ last < 2 ^ 48 ∧ s.chs.length < 2 ^ 48 ∧ ns.length < 2 ^ 48
  c : ∀ c ∈ s.chs, c.1 < 2 ^ 128 ∧ c.2.2 < 2 ^ 128
  m : ∀ n ∈ ns, n.1 < 2 ^ 128 ∧ n.2.2 < 2 ^ 64 ∧ n.2.1.pk = (pakV o au vr n.1).pk o P
theorem get_put (L : Law o X) {s last ns} (B : Small o P au vr s last ns) : getS o P X au vr (putS o s last ns) = some (s, last, ns) := by
  obtain ⟨⟨a, c, d, e⟩, f, g⟩ := B
  simp only [putS, getS, cons_append, append_assoc]
  generalize replicate _ (zero o) = z
  rw [L.un _ (by omega)]
  generalize hN : s.na + 2 ^ 96 * last + 2 ^ 144 * s.chs.length + 2 ^ 192 * ns.length = N
  have h0 : N / 2 ^ (48 * 0) % 2 ^ 48 = s.na := by omega
  have h2 : N / 2 ^ (48 * 2) % 2 ^ 48 = last := by omega
  have h3 : N / 2 ^ (48 * 3) % 2 ^ 48 = s.chs.length := by omega
  have h4 : N / 2 ^ (48 * 4) % 2 ^ 48 = ns.length := by omega
  rw [h0, h2, h3, h4]
  have p (t) := chunks_flat (f := fun c : Nat × W × Nat => [o.num (c.1 + 2 ^ 128 * c.2.2 : Nat), c.2.1]) (k := 2) (t := t) (l := s.chs) fun _ _ => rfl
  have q := chunks_flat (f := fun n : Nat × Note W × Nat => [pack o n.2.1.v n.1 n.2.2, n.2.1.psi, n.2.1.rcm]) (k := 3) (t := z) (l := ns) fun _ _ => rfl
  rw [if_pos (by simp only [length_append, (p []).2, q.2]; omega), (p _).1, drop_left' (p []).2, q.1, map_map, map_map]
  congr 3
  · refine (map_congr_left fun c m => ?_).trans (map_id _)
    have := f c m; simp only [Function.comp, headD_cons, id]; rw [L.un _ (by omega)]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> omega
  · refine (map_congr_left fun n m => ?_).trans (map_id _)
    have := g n m; simp only [Function.comp, headD_cons, id, unpack_pack L this.1 this.2.1, ← this.2.2]; rfl
/-- recovery returns the state of the newest post that opens -/
theorem recover_post (L : Law o X) {new old h s last ns} (B : Small o P au vr s last ns) (n : ∀ x ∈ new, (post o P X vr x).bind (getS o P X au vr) = none)
    (p : post o P X vr h = some (putS o s last ns)) : recover o P X au vr (new ++ h :: old) = (s, last, ns) := by
  simp only [recover, findSome?_append, findSome?_eq_none_iff.2 n, findSome?_cons, p, Option.bind_some, get_put L B]; rfl
theorem chunks_tail {α} {k} {t : List α} : ∀ {c} {l : List α}, k * c ≤ l.length → chunks k c (l ++ t) = chunks k c l
  | 0, _, _ => rfl
  | c + 1, l, h => by
    have : k ≤ l.length := by rw [Nat.mul_succ] at h; omega
    simp only [chunks, take_append_of_le_length this, drop_append_of_le_length this]
    rw [chunks_tail (by rw [Nat.mul_succ] at h; simp; omega)]
/-- a tail of the memo moves no row, and no post that is whole -/
theorem parse_tail {m t p} (h : parse o X m = some p) : ∃ u, parse o X (m ++ t) = some (p.1, p.2.1, u) ∧ (p.2.2.length = X.un (m.getD 1 (zero o)) / 2 ^ 64 → u = p.2.2) := by
  match m, h with
  | a :: c :: r, h =>
    simp only [parse, Option.ite_none_right_eq_some, Option.some.injEq] at h; obtain ⟨⟨a, b, d⟩, rfl⟩ := h
    refine ⟨((r ++ t).drop (wide X * (X.un c / 2 ^ 32 % 2 ^ 32) + X.len * (X.un c % 2 ^ 32))).take (X.un c / 2 ^ 64), ?_, fun e => ?_⟩
    · simp only [parse, cons_append]; rw [if_pos ⟨a, b, by rw [length_append]; omega⟩, chunks_tail (by omega), drop_append_of_le_length (by omega), chunks_tail (by rw [length_drop]; omega)]
    · rw [drop_append_of_le_length d, take_append_of_le_length]; simp at e ⊢; omega
theorem ins_perm {α} {f : α → W} {x} : ∀ {l}, insBy o f x l ~ x :: l
  | [] => .refl _
  | y :: r => by unfold insBy; split; exact (ins_perm.cons y).trans (.swap ..); exact .refl _
theorem srt_perm : ∀ {l}, srt o l ~ l
  | [] => .refl _
  | x :: l => (ins_perm (l := srt o l)).trans (srt_perm.cons x)
/-- An honest memo parses to max(slots, payees + 1) entries, f ciphertexts and its post: its length is a function of (n, id = 0, f, post length) -/
theorem memo_shape (L : Law o X) (t1 : 1 ≤ X.t) {j pk co ys pt q m} (ty : ∀ y ∈ ys, y.text.length = X.t) (cl : ∀ y ∈ ys, (chan o X (X.key o vr 1 0) y).1.length = X.len)
    (h : memo o P X vr j pk co ys pt q = some m) (sm : m.length < 2 ^ 32) : ∃ A p k, q.hd.As.getLast? = some A ∧ parse o X m = some p ∧ p.2.2 = shut o X vr A pt ∧
      k = ((q.acts false).filter fun n => ys.any (fits o X (X.key o vr 1 0) n)).length ∧ p.1.length = max (slots q.hd) (k + 1) ∧
      m.length = 2 + wide X * p.1.length + X.len * p.2.1.length + p.2.2.length := by
  simp only [memo, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨f, -, A, hA, c, -, h⟩ := h
  generalize hes : filterMap _ (q.acts false) = es at h
  generalize hfs : srt o (filter _ es) = fs at h
  generalize hgs : srt o (_ :: _ ++ _) = gs at h
  have e1 : ∀ x ∈ es, x.1.length = wide X ∧ (x.2 ≠ [] → x.2.length = X.len) := fun x k => by
    simp only [← hes, mem_filterMap, Option.map_eq_some_iff] at k; obtain ⟨n, -, y, a, rfl⟩ := k
    exact ⟨by simp [entry, box, mask, wide, ty y (mem_of_find?_eq_some a)]; omega, by dsimp only; split <;> simp [cl y (mem_of_find?_eq_some a)]⟩
  have e2 : es.length = ((q.acts false).filter fun n => ys.any (fits o X (X.key o vr 1 0) n)).length := by
    rw [← hes, length_filterMap_eq_countP, countP_eq_length_filter]; simp only [Option.isSome_map, isSome_find?]
  have pf := (Perm.of_eq hfs.symm).trans srt_perm; have pg := (Perm.of_eq hgs.symm).trans srt_perm
  have f1 : ∀ x ∈ fs, x ∈ es ∧ x.2 ≠ [] := fun x k => by have := mem_filter.1 (pf.subset k); exact ⟨this.1, bne_iff_ne.1 this.2⟩
  have g1 : ∀ x ∈ fs ++ gs, x.1.length = wide X := fun x k => (mem_append.1 k).elim (fun k => (e1 x (f1 x k).1).1) fun k => by
    have := pg.subset k
    simp only [cons_append, mem_cons, mem_append, mem_filter, mem_map] at this
    obtain rfl | k | ⟨_, -, rfl⟩ := this
    · simp [record, box, mask, wide]; omega
    · exact (e1 x k.1).1
    · simp
  have ln : fs.length + gs.length = max (slots q.hd) (es.length + 1) := by
    have a := pf.length_eq; have b := pg.length_eq
    have c := length_eq_countP_add_countP (fun x : List W × List W => x.2 == []) (l := es)
    simp only [countP_eq_length_filter, cons_append, length_cons, length_append, length_map, length_range, bne, Bool.not_eq_true, Bool.decide_eq_false] at a b c; omega
  have p (t) := chunks_flat (t := t) g1; have u (t) := chunks_flat (f := (·.2)) (t := t) fun x k => (e1 x (f1 x k).1).2 (f1 x k).2
  have w : 1 * (fs ++ gs).length ≤ wide X * (fs ++ gs).length := Nat.mul_le_mul_right _ (by unfold wide; omega)
  subst h
  simp only [length_cons, length_append, (p []).2, (u []).2] at sm w p
  generalize hz : shut o X vr A pt = z at sm ⊢
  have a0 : (fs.length + 2 ^ 32 * (fs.length + gs.length) + 2 ^ 64 * z.length) % 2 ^ 32 = fs.length := by omega
  have a1 : (fs.length + 2 ^ 32 * (fs.length + gs.length) + 2 ^ 64 * z.length) / 2 ^ 32 % 2 ^ 32 = fs.length + gs.length := by omega
  have a2 : (fs.length + 2 ^ 32 * (fs.length + gs.length) + 2 ^ 64 * z.length) / 2 ^ 64 = z.length := by omega
  have b := (chunks_flat (t := []) g1).2; rw [length_append] at b
  refine ⟨A, ((fs ++ gs).map (·.1), fs.map (·.2), z), _, hA, ?_, hz.symm, rfl, by simp [ln, e2], by simp only [length_cons, length_append, length_map, b, (u []).2]; omega⟩
  simp only [parse]; rw [L.un _ (by omega), a0, a1, a2, if_pos ⟨trivial, by omega, by simp only [length_append, b, (u []).2]; omega⟩,
    drop_left' (i := _ + _) (by rw [length_append, b, (u []).2]), append_assoc, (p _).1, drop_left' b, (u _).1, take_length]
end LedgerRules.ChainCircuits.PaymentProtocol
