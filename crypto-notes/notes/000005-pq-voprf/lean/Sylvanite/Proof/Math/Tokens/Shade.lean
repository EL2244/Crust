import Sylvanite.Proof.Math.Tokens.HideRel
import Sylvanite.Proof.Math.Tokens.Handles
/-! Two runs of the client that differ in nonces, requests and authenticators, and in digests, which `s` relates. -/
namespace Sylvanite.Tok.Shade
open Client Hide Pub

variable {pd : ℕ → Bytes}

abbrev Dig := Bytes → Bytes → Prop
/-- Digests are equal on one side if and only if they are on the other. -/
def Bij (s : Dig) : Prop := ∀ a a' b b', s a a' → s b b' → (a = b ↔ a' = b')
theorem bij_eq : Bij Eq := fun _ _ _ _ h h' => h ▸ h' ▸ .rfl

structure CfgR (s : Dig) (c c' : Cfg pd) : Prop where
  eq : c' = { c with cells := c'.cells }
  cells : List.Forall₂ (fun x y => x.ext = y.ext ∧ s (digest c x) (digest c y)) c.cells c'.cells

structure PR (s : Dig) (p p' : Plan) : Prop where
  eq : p' = { p with digest := p'.digest }
  len : p.digest.length = 32
  len' : p'.digest.length = 32
  ext : p.ext.length ≤ 256
  same : s p.digest p'.digest

structure PE (s : Dig) (p p' : Plan) (e : Entry) : Prop extends PR s p p' where
  na : p.till < 2 ^ 64

abbrev BCred := Cred Bytes Bytes
def CR (s : Dig) (x x' : BCred) : Prop :=
  x'.inp.kind = x.inp.kind ∧ x'.inp.keyId = x.inp.keyId ∧ x'.ext = x.ext ∧ s x.inp.digest x'.inp.digest ∧
    x'.ends = x.ends
def WR (s : Dig) (b b' : Bytes) : Prop :=
  ∃ v v', decWallet b = some v ∧ decWallet b' = some v' ∧ v.version = v'.version ∧
    List.Forall₂ (CR s) v.held v'.held ∧ (b = [] ↔ b' = [])
structure SwapR (s : Dig) (cur cur' old : Bytes) (new : Wal) (old' : Bytes) (new' : Wal) : Prop where
  wr : WR s old old'
  old1 : Old old cur
  old2 : Old old' cur'
  succ1 : Succ old new
  succ2 : Succ old' new'
  ver : new.version = new'.version
  held : List.Forall₂ (CR s) new.held new'.held

def Got (s : Dig) (g g' : List BCred) : Prop := List.Forall₂ (CR s) g g' ∧ (∀ x ∈ g, COk x) ∧ ∀ x ∈ g', COk x
def tag : End Bytes Bytes → Option (ℕ ⊕ Err)
  | .show _ => none
  | .count n => some (.inl n)
  | .fail e => some (.inr e)
def Ns (ns ns' : List Bytes) : Prop := All 32 ns ∧ All 32 ns' ∧ ns.length = ns'.length

inductive NR (s : Dig) (c : Cfg pd) (cur cur' : Bytes) : Pos pd → Act → Pos pd → Act → Prop
  | idle {a a'} : a.ends = true → a'.ends = true → NR s c cur cur' .idle a .idle a'
  | dueRead {g g' a} : PR s g g' → Ext a → NR s c cur cur' (.dueRead g) a (.dueRead g') a
  | list {g g' o w a} : PR s g g' → Ext a → NR s c cur cur' (.list g o w) a (.list g' o w) a
  | dueSwap {g g' a} : PR s g g' → (∀ e, g.key = some e → g.till < 2 ^ 64) → Ext a →
      NR s c cur cur' (.dueSwap g) a (.dueSwap g') a
  | takeRead {p p'} : PR s p p' → NR s c cur cur' (.takeRead p) .readW (.takeRead p') .readW
  | takeSwap {x x' o w o' w'} : CR s x x' → SwapR s cur cur' o w o' w' →
      NR s c cur cur' (.takeSwap x) (.swapW o w) (.takeSwap x') (.swapW o' w')
  | keyRead {p p' e a} : PE s p p' e → Ext a → NR s c cur cur' (.keyRead p e) a (.keyRead p' e) a
  | keyCheck {p p' e o a} : PE s p p' e → Ext a → NR s c cur cur' (.keyCheck p e o) a (.keyCheck p' e o) a
  | keyOld {p p' e o k d} : PE s p p' e → NR s c cur cur' (.keyOld p e o) (.validate k d) (.keyOld p' e o) (.validate k d)
  | keyLoad {p p' e o k d} : PE s p p' e → NR s c cur cur' (.keyOld p e o) (.load k d) (.keyOld p' e o) (.load k d)
  | keyGet {p p' e o a} : PE s p p' e → Ext a → NR s c cur cur' (.keyGet p e o) a (.keyGet p' e o) a
  | keyNew {p p' e o k x d} : PE s p p' e → NR s c cur cur' (.keyNew p e o k) (.validate x d) (.keyNew p' e o k) (.validate x d)
  | keySeal {p p' e o k a} : PE s p p' e → Ext a → NR s c cur cur' (.keySeal p e o k) a (.keySeal p' e o k) a
  | keySwap {p p' e a} : PE s p p' e → Ext a → NR s c cur cur' (.keySwap p e) a (.keySwap p' e) a
  | beginRead {p p' e n a} : PE s p p' e → Ext a → NR s c cur cur' (.beginRead p e n) a (.beginRead p' e n) a
  | beginSwap {p p' e n a} : PE s p p' e → Ext a → NR s c cur cur' (.beginSwap p e n) a (.beginSwap p' e n) a
  | nonces {p p' e} : PE s p p' e → NR s c cur cur' (.nonces p e) (.random (c.kind.outputs * c.count))
      (.nonces p' e) (.random (c.kind.outputs * c.count))
  | blind {p p' e ns ns' r r' xs xs' t t'} : PE s p p' e → Ns ns ns' → r.length = r'.length →
      NR s c cur cur' (.blind p e ns r) (.blind xs t) (.blind p' e ns' r') (.blind xs' t')
  | post {p p' e ns ns' a a'} : PE s p p' e → Ns ns ns' → Ext a → Ext a' → NR s c cur cur' (.post p e ns) a (.post p' e ns') a'
  | finalize {p p' e ns ns' ys ys' ps i r} : PE s p p' e → Ns ns ns' → All num(digestBytes) ys → All num(digestBytes) ys' → ys.length = ys'.length →
      NR s c cur cur' (.finalize p e ns ys ps i) (.finalize r) (.finalize p' e ns' ys' ps i) (.finalize r)
  | addRead {p p' g g'} : PR s p p' → Got s g g' → NR s c cur cur' (.addRead p g) .readW (.addRead p' g') .readW
  | addSwap {p p' g g' o w o' w'} : PR s p p' → Got s g g' → SwapR s cur cur' o w o' w' →
      NR s c cur cur' (.addSwap p g) (.swapW o w) (.addSwap p' g') (.swapW o' w')
  | refundRead {t e e' n a} : tag e = tag e' → Ext a → NR s c cur cur' (.refundRead t e n) a (.refundRead t e' n) a
  | refundSwap {t e e' n a} : tag e = tag e' → Ext a → NR s c cur cur' (.refundSwap t e n) a (.refundSwap t e' n) a
  | forgetRead : NR s c cur cur' .forgetRead .readW .forgetRead .readW
  | forgetSwap {o w o' w'} : SwapR s cur cur' o w o' w' →
      NR s c cur cur' .forgetSwap (.swapW o w) .forgetSwap (.swapW o' w')

def XR (s : Dig) (c : Cfg pd) (cur cur' : Bytes) (x y : Next (lib pd) Bytes Bytes Bytes) : Prop :=
  x.1 = y.1 ∧ NR s c cur cur' x.2.1 x.2.2 y.2.1 y.2.2

inductive ER (s : Dig) (c : Cfg pd) (cur cur' : Bytes) : Act → Ev → Ev → Prop
  | failed (a e) : ER s c cur cur' a (.failed e) (.failed e)
  | plain {a} (ev : BEvent) : a ≠ .readW → (∀ n, a ≠ .random n) → (∀ r, a ≠ .finalize r) → ER s c cur cur' a ev.plain ev.plain
  | request {xs t b b'} : b.length ≤ c.kind.maxRequest → b'.length ≤ c.kind.maxRequest →
      ER s c cur cur' (.blind xs t) (.bytes b) (.bytes b')
  | wallet : WR s cur cur' → ER s c cur cur' .readW (.wallet cur (decWallet cur)) (.wallet cur' (decWallet cur'))
  | nonces {n l l'} : Ns l l' → ER s c cur cur' (.random n) (.nonces l) (.nonces l')
  | outputs {r l l'} : All num(digestBytes) l → All num(digestBytes) l' → l.length = l'.length → ER s c cur cur' (.finalize r) (.outputs l) (.outputs l')

variable {s : Dig} {c : Cfg pd} {cur cur' : Bytes} {m : Memory}

theorem xr_stop (e) : XR s c cur cur' (stop m e) (stop m e) := ⟨rfl, .idle rfl rfl⟩
theorem xr_finish {e e'} (_ : tag e = tag e') : XR s c cur cur' (finish m e) (finish m e') := by
  cases e <;> cases e' <;> exact ⟨rfl, .idle rfl rfl⟩
theorem xr_refund {e e'} (t) (h : tag e = tag e') : XR s c cur cur' (refund m t e) (refund m t e') :=
  ⟨rfl, .refundRead h (by simp [refund, Pub.Ext])⟩
theorem xr_ite {p : Prop} [Decidable p] {a b a' b'} (h : p → XR s c cur cur' a a') (h' : ¬ p → XR s c cur cur' b b') :
    XR s c cur cur' (if p then a else b) (if p then a' else b') := by
  split <;> simp_all
theorem xr_retry {n a b a' b'} (h : XR s c cur cur' a a') (h' : XR s c cur cur' b b') :
    XR s c cur cur' (retry n a b) (retry n a' b') := xr_ite (fun _ => h) fun _ => h'
theorem xr_orStop {α} {x : Except Err α} {k k'} (h : ∀ a, x = .ok a → XR s c cur cur' (k a) (k' a)) :
    XR s c cur cur' (orStop m x k) (orStop m x k') := by
  cases x
  · exact xr_stop _
  · exact h _ rfl
theorem xr_orRefund {α} {t} {x : Except Err α} {k k'} (h : ∀ a, x = .ok a → XR s c cur cur' (k a) (k' a)) :
    XR s c cur cur' (orRefund m t x k) (orRefund m t x k') := by
  cases x
  · exact xr_refund _ rfl
  · exact h _ rfl

theorem PR.now {p p'} (h : PR s p p') : p'.now = p.now := by rw [h.eq]
theorem PR.till {p p'} (h : PR s p p') : p'.till = p.till := by rw [h.eq]
theorem PR.key {p p'} (h : PR s p p') : p'.key = p.key := by rw [h.eq]
theorem PR.ext' {p p'} (h : PR s p p') : p'.ext = p.ext := by rw [h.eq]
theorem PR.cell {p p'} (h : PR s p p') : p'.cell = p.cell := by rw [h.eq]
theorem xr_haveKey {p p' e} (h : PE s p p' e) : XR s c cur cur' (haveKey m p e) (haveKey m p' e) := by
  exact ⟨rfl, .beginRead h (by simp [haveKey, Pub.Ext])⟩

theorem xr_needKey {p p'} (h : PR s p p') (hn : ∀ e, p.key = some e → p.till < 2 ^ 64) :
    XR s c cur cur' (needKey c m p) (needKey c m p') := by
  unfold needKey; rw [h.key]; split
  · exact xr_stop _
  · rename_i e _
    have h : PE s p p' e := ⟨h, hn _ ‹_›⟩
    exact xr_ite (fun _ => xr_stop _) fun _ => xr_ite (fun _ => xr_haveKey h)
      fun _ => ⟨rfl, .keyRead h (by simp [Pub.Ext])⟩

theorem xr_keyGet {p p' e o} (h : PE s p p' e) : XR s c cur cur' (keyGet c m p e o) (keyGet c m p' e o) :=
  ⟨rfl, .keyGet h trivial⟩

theorem xr_listed {g g' o w t} (h : PR s g g') : XR s c cur cur' (listed c m g o w t) (listed c m g' o w t) := by
  unfold listed
  rw [h.now]
  split
  · exact xr_stop _
  split
  · exact xr_stop _
  · rw [show lasting c g' = lasting c g by funext; simp only [lasting, h.now, h.till]]
    exact ⟨rfl, .dueSwap ⟨by rw [h.eq], h.len, h.len', h.ext, h.same⟩ (fun _ e => (lasting_na ‹_› e).2)
      (by simp [Pub.Ext])⟩

theorem CfgR.refl (c : Cfg pd) : CfgR Eq c c := ⟨rfl, List.forall₂_same.2 fun _ _ => ⟨rfl, rfl⟩⟩

theorem CfgR.plan {c' : Cfg pd} (hc : ConfigOk c) (h : CfgR s c c') {i} (hi : i < c.cells.length) (op now) :
    PR s (plan c op i now) (plan c' op i now) := by
  have hi' : i < c'.cells.length := h.cells.length_eq ▸ hi
  have r := h.cells.get hi hi'
  have e : digest c' = digest c := by rw [h.eq]; rfl
  refine ⟨?_, (plan_ok hc ..).1, Impl.Tok.length_sha256 _, (plan_ok hc ..).2, ?_⟩ <;>
    simp only [Client.plan, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', e,
      show till c' = till c by rw [h.eq]; rfl]
  · exact congrArg _ r.1.symm
  · exact r.2

theorem xr_start {c' : Cfg pd} (hc : ConfigOk c) (h : CfgR s c c') {op f o now} (h0 : op ≠ 0) :
    XR s c cur cur' (start c m op f o now) (start c' m op f o now) := by
  simp only [start, if_neg h0, ← h.cells.length_eq]
  exact xr_ite (fun _ => ⟨rfl, .forgetRead⟩) fun _ =>
    xr_ite (fun z => ⟨rfl, .dueRead (h.plan hc z.2.2 ..) (by simp [Pub.Ext])⟩) fun _ => xr_stop _

theorem xr_start_eq (hc : ConfigOk c) {op f o now} : XR Eq c cur cur' (start c m op f o now) (start c m op f o now) := by
  by_cases h0 : op = 0
  · simp only [start, h0, if_true, show ¬ (0 = 3) by decide, if_false]
    split
    · exact xr_stop _
    · exact xr_ite (fun _ => xr_stop _) fun _ =>
        ⟨rfl, .takeRead ⟨rfl, (plan_ok hc ..).1, (plan_ok hc ..).1, (plan_ok hc ..).2, rfl⟩⟩
  · exact xr_start hc (.refl c) h0

theorem ER.eq {a ev ev'} (h : ER s c cur cur' a ev ev') (ha : a ≠ .readW) (hf : ∀ r, a ≠ .finalize r)
    (hr : ∀ n, a ≠ .random n) (hb : ∀ x t, a ≠ .blind x t) : ev' = ev := by
  cases h <;> simp_all

theorem ext_eq {a ev ev'} (ha : Ext a) (h : ER s c cur cur' a ev ev') : ev' = ev :=
  h.eq (by rintro rfl; exact ha) (by rintro _ rfl; exact ha) (by rintro _ rfl; exact ha) (by rintro _ _ rfl; exact ha)

theorem CR.live {k p p' x x'} (h : PR s p p') (r : CR s x x') : p'.Live k x' ↔ p.Live k x := by
  simp only [Plan.Live, r.1, r.2.2.2.2, h.now]

theorem CR.fit (b : Bij s) {p p' x x'} (h : PR s p p') (r : CR s x x') : p'.Fit x' ↔ p.Fit x := by
  simp only [Plan.Fit, r.2.2.1, h.ext', b _ _ _ _ r.2.2.2.1 h.same]

theorem filter_rel {P P' : BCred → Bool} (hP : ∀ x x', CR s x x' → P' x' = P x) {l l'} (h : List.Forall₂ (CR s) l l') :
    List.Forall₂ (CR s) (l.filter P) (l'.filter P') := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    simp only [List.filter_cons, hP _ _ r]
    split
    exacts [.cons r ih, ih]

theorem pick_rel (b : Bij s) {k} {p p' : Plan} (h : PR s p p') {l l'} (hl : List.Forall₂ (CR s) l l') :
    Option.Rel (CR s) (pick k p l).1 (pick k p' l').1 ∧ List.Forall₂ (CR s) (pick k p l).2 (pick k p' l').2 := by
  induction hl with
  | nil => exact ⟨.none, .nil⟩
  | cons r t ih =>
    have tk : p'.Takes _ ↔ p.Takes _ := and_congr (by rw [h.till, r.2.2.2.2]) (r.fit b h)
    simp only [pick, r.live h, tk]
    split_ifs
    exacts [⟨.some r, filter_rel (fun _ _ r => by simp only [r.live h]) t⟩, ⟨ih.1, .cons r ih.2⟩, ih]

theorem others_rel (b : Bij s) {k} {p p' : Plan} (h : PR s p p') {l l'} (hl : List.Forall₂ (CR s) l l') :
    List.Forall₂ (CR s) (others k p l) (others k p' l') :=
  filter_rel (fun _ _ r => by simp only [r.live h, r.fit b h, h.till, r.2.2.2.2]) hl

theorem pick_sub (k p) (l : List BCred) : (pick k p l).2.Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold pick; split_ifs
    exacts [List.filter_sublist.cons _, ih.cons_cons _, ih.cons _]

theorem signed_rel {p p' e ns ns' ys ys'} (h : PR s p p') (hn : ns.length = ns'.length) (hy : ys.length = ys'.length) :
    List.Forall₂ (CR s) (signed c p e ns ys) (signed c p' e ns' ys') := by
  induction ns generalizing ns' ys ys' with
  | nil => obtain rfl := List.length_eq_zero_iff.1 hn.symm; exact .nil
  | cons a l ih =>
    obtain _ | ⟨a', l'⟩ := ns'; · cases hn
    obtain _ | ⟨y, t⟩ := ys <;> obtain _ | ⟨y', t'⟩ := ys' <;> first | exact .nil | cases hy | skip
    exact .cons ⟨rfl, rfl, h.ext', h.same, h.till⟩ (ih (by simpa using hn) (by simpa using hy))

theorem xr_blinded {p p' e ns ns' r r'} (h : PE s p p' e) (hn : Ns ns ns') (hr : r.length = r'.length) :
    XR s c cur cur' (blinded c m p e ns r) (blinded c m p' e ns' r') := by
  simp only [blinded, hr]
  exact xr_ite (fun _ => ⟨rfl, .blind h hn hr⟩) fun _ => ⟨rfl, .post h hn trivial trivial⟩

theorem add_rel {a a' b b'} (h : List.Forall₂ (CR s) a a') (h' : List.Forall₂ (CR s) b b') :
    List.Forall₂ (CR s) (add a b) (add a' b') := by
  have := List.rel_append h h'
  simp only [add, this.length_eq]
  exact List.forall₂_drop _ this

attribute [local irreducible] add in
theorem xr_step (hc : ConfigOk c) (b : Bij s) {p a p' a' ev ev'} (h : NR s c cur cur' p a p' a') (he : ER s c cur cur' a ev ev') :
    XR s c cur cur' (step c m p ev) (step c m p' ev') := by
  cases h
  case idle => exact xr_stop _
  case dueRead h ha =>
    rw [ext_eq ha he]
    simp only [step, h.now, h.cell]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .idle rfl rfl⟩) fun _ => ⟨rfl, .list h trivial⟩
  case list h ha => rw [ext_eq ha he]; exact xr_orStop fun _ _ => xr_listed h
  case dueSwap h hn ha => rw [ext_eq ha he]; exact xr_orStop fun _ _ => xr_ite (fun _ => xr_needKey h hn) fun _ => xr_stop _
  case takeRead p p' h =>
    cases he
    case failed => exact xr_stop _
    case plain h1 _ _ => exact (h1 rfl).elim
    case wallet hw =>
      obtain ⟨v, v', e, e', h1, h2, h3⟩ := hw
      simp only [step, e, e', Event.toWallet, ← h1]
      split
      · rename_i ht
        have ht' : v.version + 1 < 2 ^ 64 := by unfold top at ht; omega
        have k : ∀ {b u} q, decWallet b = some u → WOk ⟨v.version + 1, (pick c.kind.value q u.held).2⟩ :=
          fun q e => ⟨ht', (pick_sub ..).length_le.trans (dec_ok e).2.1, fun y hy => (dec_ok e).2.2 y ((pick_sub ..).subset hy)⟩
        obtain ⟨r1, r2⟩ := pick_rel (k := c.kind.value) b h h2
        simp only [orStop, ← h1]
        generalize (pick c.kind.value p v.held).1 = y, (pick c.kind.value p' v'.held).1 = y' at r1
        cases r1 with
        | none => exact xr_stop _
        | some r1 => exact ⟨rfl, .takeSwap r1 ⟨⟨v, v', e, e', h1, h2, h3⟩, old_self e, old_self e',
            ⟨v, e, k _ e, .inl (Nat.lt_succ_self _)⟩, ⟨v', e', k _ e', .inl (h1 ▸ Nat.lt_succ_self _)⟩, rfl, r2⟩⟩
      · exact xr_stop _
  case takeSwap =>
    rw [he.eq (by simp) (by simp) (by simp) (by simp)]
    exact xr_orStop fun _ _ => xr_ite (fun _ => xr_finish (e := .show _) (e' := .show _) rfl) fun _ => xr_stop _
  case keyRead h ha =>
    rw [ext_eq ha he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => xr_keyGet h) fun _ =>
      xr_ite (fun _ => ⟨rfl, .keyCheck h trivial⟩) fun _ => ⟨rfl, .keyOld h⟩
  case keyCheck h ha =>
    rw [ext_eq ha he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .keyLoad h⟩) fun _ => xr_keyGet h
  case keyOld h | keyLoad h =>
    rw [he.eq (by simp) (by simp) (by simp) (by simp)]
    rcases ev with _ | _ | _ | (_ | _) | _ | _ | _ <;> first | exact xr_haveKey h | exact xr_keyGet h
  case keyGet h ha => rw [ext_eq ha he]; exact xr_orStop fun _ _ => ⟨rfl, .keyNew h⟩
  case keyNew h =>
    rw [he.eq (by simp) (by simp) (by simp) (by simp)]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .keySeal h trivial⟩) fun _ => ⟨rfl, .keySwap h (by simp [Pub.Ext])⟩
  case keySeal h ha => rw [ext_eq ha he]; exact xr_orStop fun _ _ => ⟨rfl, .keySwap h (by simp [Pub.Ext])⟩
  case keySwap h ha => rw [ext_eq ha he]; exact xr_orStop fun _ _ => xr_haveKey h
  case beginRead h ha =>
    rw [ext_eq ha he]
    simp only [step, h.now]
    exact xr_orStop fun _ _ => xr_ite (fun _ => xr_stop _) fun _ => ⟨rfl, .beginSwap h (by simp [Pub.Ext])⟩
  case beginSwap h ha =>
    rw [ext_eq ha he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .nonces h⟩) fun _ =>
      xr_retry ⟨rfl, .beginRead h (by simp [Pub.Ext])⟩ (xr_stop _)
  case nonces h =>
    cases he
    case failed => simp only [step, h.now]; exact xr_refund _ rfl
    case plain h1 _ => exact (h1 _ rfl).elim
    case nonces hl =>
      simp only [step, h.now, hl.2.2]
      exact xr_ite (fun _ => ⟨rfl, .blind h hl rfl⟩) fun _ => xr_refund _ rfl
  case blind h hn hr =>
    cases he
    case failed => exact xr_stop _
    case plain => exact xr_orStop fun _ _ => xr_blinded h hn (by simp [hr])
    case request h1 h2 =>
      simp only [step, Event.toBytes, if_pos h1, if_pos h2, orStop]
      exact xr_blinded h hn (by simp [hr])
  case post h hn ha _ =>
    rw [ext_eq ha he]
    simp only [step, h.now]
    exact xr_orRefund fun _ _ => ⟨rfl, .finalize h hn (by simp [All]) (by simp [All]) rfl⟩
  case finalize h hn h1 h2 h3 =>
    cases he
    case failed => exact xr_stop _
    case plain h1 => exact (h1 _ rfl).elim
    case outputs k1 k2 k3 =>
      have a1 : All num(digestBytes) (_ ++ _) := fun x hx => (List.mem_append.1 hx).elim (h1 x) (k1 x)
      have a2 : All num(digestBytes) (_ ++ _) := fun x hx => (List.mem_append.1 hx).elim (h2 x) (k2 x)
      simp only [step, ← k3]
      refine xr_ite (fun _ => xr_stop _) fun _ => xr_ite (fun _ => ⟨rfl, .finalize h hn a1 a2 (by simp [h3, k3])⟩)
        fun _ => ⟨rfl, .addRead h.toPR ⟨signed_rel h.toPR hn.2.2 (by simp [h3, k3]), signed_ok hc h.len h.ext h.na hn.1 a1,
          signed_ok hc h.len' (h.ext' ▸ h.ext) (h.toPR.till ▸ h.na) hn.2.1 a2⟩⟩
  case addRead h hg =>
    cases he
    case failed => simp only [step, h.now]; exact xr_refund _ rfl
    case plain h1 _ _ => exact (h1 rfl).elim
    case wallet hw =>
      obtain ⟨v, v', e, e', h1, h2, h3⟩ := hw
      simp only [step, h.now, e, e', Event.toWallet, ← h1]
      split
      · have k := fun q => add_ok (others_ok (k := c.kind.value) (p := q) (dec_ok e).2.2) hg.2.1
        have k' := fun q => add_ok (others_ok (k := c.kind.value) (p := q) (dec_ok e').2.2) hg.2.2
        rename_i ht
        have ht' : v.version + 1 < 2 ^ 64 := by unfold top at ht; omega
        simp only [orRefund, ← h1]
        exact ⟨rfl, .addSwap h hg ⟨⟨v, v', e, e', h1, h2, h3⟩, old_self e, old_self e',
          ⟨v, e, add_wok ht' (k _), .inl (Nat.lt_succ_self _)⟩, ⟨v', e', add_wok ht' (k' _), .inl (h1 ▸ Nat.lt_succ_self _)⟩,
          rfl, add_rel (others_rel b h h2) hg.1⟩⟩
      · exact xr_refund _ rfl
  case addSwap h hg _ =>
    rw [he.eq (by simp) (by simp) (by simp) (by simp)]
    simp only [step, h.now, hg.1.length_eq]
    exact xr_orRefund fun _ _ => xr_refund _ rfl
  case refundRead h ha =>
    rw [ext_eq ha he]
    simp only [step]
    split
    · exact xr_finish h
    · exact ⟨rfl, .refundSwap h (by simp [Pub.Ext])⟩
  case refundSwap h ha =>
    rw [ext_eq ha he]
    rcases ev with _ | _ | _ | (_ | _) | _ | _ | _ <;>
      first | exact xr_finish h | exact xr_retry ⟨rfl, .refundRead h (by simp [Pub.Ext])⟩ (xr_finish h)
  case forgetRead =>
    cases he
    case failed => exact xr_stop _
    case plain h1 _ _ => exact (h1 rfl).elim
    case wallet hw =>
      obtain ⟨v, v', e, e', h1, h2, h3⟩ := hw
      simp only [step, e, e', Option.elim, ← h1]
      have ht : min (v.version + 1) top < 2 ^ 64 := by unfold top; omega
      have hs : v.version < min (v.version + 1) top ∨ min (v.version + 1) top = top := by
        unfold top; omega
      exact ⟨rfl, .forgetSwap ⟨⟨v, v', e, e', h1, h2, h3⟩, old_self e, old_self e',
        ⟨v, e, ⟨ht, by simp, by simp⟩, hs.imp_right (⟨·, rfl⟩)⟩,
        ⟨v', e', ⟨ht, by simp, by simp⟩, hs.imp (h1 ▸ ·) (⟨·, rfl⟩)⟩, rfl, .nil⟩⟩
  case forgetSwap =>
    rw [he.eq (by simp) (by simp) (by simp) (by simp)]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .idle rfl rfl⟩) fun _ => xr_stop _

theorem bytes_ne (w : Wal) : w.bytes ≠ [] := by
  simp [Wallet.bytes, Rec.encWallet, be]

theorem SwapR.new {o w o' w'} (h : SwapR s cur cur' o w o' w') : WR s w.bytes w'.bytes := by
  obtain ⟨_, _, h1, _⟩ := h.succ1; obtain ⟨_, _, h2, _⟩ := h.succ2
  exact ⟨w, w', dec_bytes h1, dec_bytes h2, h.ver, h.held, iff_of_false (bytes_ne _) (bytes_ne _)⟩

theorem NR.next {p a p' a' w w'} (h : NR s c cur cur' p a p' a') (hs : Succ cur w) (hs' : Succ cur' w') :
    NR s c w.bytes w'.bytes p a p' a' := by
  cases h
  case takeSwap h1 h3 => exact .takeSwap h1 { h3 with old1 := h3.old1.next hs, old2 := h3.old2.next hs' }
  case addSwap h1 h2 h3 => exact .addSwap h1 h2 { h3 with old1 := h3.old1.next hs, old2 := h3.old2.next hs' }
  case forgetSwap h3 => exact .forgetSwap { h3 with old1 := h3.old1.next hs, old2 := h3.old2.next hs' }
  all_goals constructor <;> assumption

end Sylvanite.Tok.Shade
