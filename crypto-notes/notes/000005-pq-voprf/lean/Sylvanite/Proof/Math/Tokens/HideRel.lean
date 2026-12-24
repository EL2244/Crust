import Sylvanite.Proof.Math.Tokens.Ends
import Sylvanite.Proof.Impl.Tokens.Sha256
/-! Two runs of the client that differ in the challenge and in the authenticators only. -/
namespace Sylvanite.Tok.Hide
open Client

variable {pd : ℕ → Bytes}
abbrev Cfg (pd) := Config (lib pd)
abbrev Pos (pd) := At (lib pd) Bytes Bytes
abbrev Act := Action Bytes Bytes Bytes
abbrev Ev := Event Bytes Bytes Bytes
abbrev Wal := Wallet Bytes Bytes

/-- The configurations differ at most in the origin_info of their cells, and if `s` not at all. -/
structure CfgR (s : Prop) (c c' : Cfg pd) : Prop where
  eq : c' = { c with cells := c'.cells }
  ext : List.Forall₂ (fun x y => x.ext = y.ext) c.cells c'.cells
  same : s → c' = c

/-- If `s`, the challenge is the same too. -/
structure PR (s : Prop) (p p' : Plan) : Prop where
  eq : p' = { p with digest := p'.digest }
  len : p.digest.length = 32
  len' : p'.digest.length = 32
  ext : p.ext.length ≤ 256
  same : s → p'.digest = p.digest

structure PE (s : Prop) (p p' : Plan) (e : Entry) : Prop extends PR s p p' where
  na : p.till < 2 ^ 64

def COk (x : Cred Bytes Bytes) : Prop := Rec.HeldOk x.row
def WOk (w : Wal) : Prop := w.version < 2 ^ 64 ∧ w.held.length ≤ 1024 ∧ ∀ x ∈ w.held, COk x
def WR (b b' : Bytes) : Prop :=
  ∃ v v', decWallet b = some v ∧ decWallet b' = some v' ∧ v.version = v'.version ∧ (v.held = [] ↔ v'.held = [])
/-- `old` is a state that the wallet has had; `cur` is its state now. -/
def Old (old cur : Bytes) : Prop := ∃ v w, decWallet old = some v ∧ decWallet cur = some w ∧
  (v.version < w.version ∨ old = cur ∨ (w.version = top ∧ w.held = []))
def Succ (old : Bytes) (new : Wal) : Prop := ∃ v, decWallet old = some v ∧ WOk new ∧
  (v.version < new.version ∨ (new.version = top ∧ new.held = []))
structure SwapR (cur cur' old : Bytes) (new : Wal) (old' : Bytes) (new' : Wal) : Prop where
  wr : WR old old'
  old1 : Old old cur
  old2 : Old old' cur'
  succ1 : Succ old new
  succ2 : Succ old' new'
  ver : new.version = new'.version
  len : new.held = [] ↔ new'.held = []

def Calm : Act → Prop
  | .read r | .swap r _ _ => r ≠ 2
  | .swapW .. | .blind .. | .header _ | .readW | .random _ | .finalize _ => False
  | _ => True

def All (n : ℕ) (l : List Bytes) : Prop := ∀ x ∈ l, x.length = n
def Got (g g' : List (Cred Bytes Bytes)) : Prop := g.length = g'.length ∧ (∀ x ∈ g, COk x) ∧ (∀ x ∈ g', COk x) ∧ g ≠ []
def Some (l : List Bytes) : Prop := All 32 l ∧ l ≠ []
def Quiet : End Bytes Bytes → Prop
  | .show _ => False
  | _ => True

inductive NR (s : Prop) (c : Cfg pd) (cur cur' : Bytes) : Pos pd → Act → Pos pd → Act → Prop
  | idle {a} : Calm a → NR s c cur cur' .idle a .idle a
  | dueRead {g g' a} : PR s g g' → Calm a → NR s c cur cur' (.dueRead g) a (.dueRead g') a
  | list {g g' o w a} : PR s g g' → Calm a → NR s c cur cur' (.list g o w) a (.list g' o w) a
  | dueSwap {g g' a} : PR s g g' → (∀ e, g.key = some e → g.till < 2 ^ 64) → Calm a →
      NR s c cur cur' (.dueSwap g) a (.dueSwap g') a
  | keyRead {p p' e a} : PE s p p' e → Calm a → NR s c cur cur' (.keyRead p e) a (.keyRead p' e) a
  | keyCheck {p p' e o a} : PE s p p' e → Calm a → NR s c cur cur' (.keyCheck p e o) a (.keyCheck p' e o) a
  | keyOld {p p' e o a} : PE s p p' e → Calm a → NR s c cur cur' (.keyOld p e o) a (.keyOld p' e o) a
  | keyGet {p p' e o a} : PE s p p' e → Calm a → NR s c cur cur' (.keyGet p e o) a (.keyGet p' e o) a
  | keyNew {p p' e o k a} : PE s p p' e → Calm a → NR s c cur cur' (.keyNew p e o k) a (.keyNew p' e o k) a
  | keySeal {p p' e o k a} : PE s p p' e → Calm a → NR s c cur cur' (.keySeal p e o k) a (.keySeal p' e o k) a
  | keySwap {p p' e a} : PE s p p' e → Calm a → NR s c cur cur' (.keySwap p e) a (.keySwap p' e) a
  | beginRead {p p' e n a} : PE s p p' e → Calm a → NR s c cur cur' (.beginRead p e n) a (.beginRead p' e n) a
  | beginSwap {p p' e n a} : PE s p p' e → Calm a → NR s c cur cur' (.beginSwap p e n) a (.beginSwap p' e n) a
  | nonces {p p' e} : PE s p p' e → NR s c cur cur' (.nonces p e) (.random (c.kind.outputs * c.count))
      (.nonces p' e) (.random (c.kind.outputs * c.count))
  | blind {p p' e ns r i} : PE s p p' e → Some ns →
      NR s c cur cur' (.blind p e ns r) (.blind (inputs c p e ns i) p.ext) (.blind p' e ns r) (.blind (inputs c p' e ns i) p.ext)
  | post {p p' e ns a} : PE s p p' e → Some ns → Calm a → NR s c cur cur' (.post p e ns) a (.post p' e ns) a
  | finalize {p p' e ns ys ys' ps i r} : PE s p p' e → Some ns → All num(digestBytes) ys → All num(digestBytes) ys' → ys.length = ys'.length →
      NR s c cur cur' (.finalize p e ns ys ps i) (.finalize r) (.finalize p' e ns ys' ps i) (.finalize r)
  | addRead {p p' g g'} : PR s p p' → Got g g' → NR s c cur cur' (.addRead p g) .readW (.addRead p' g') .readW
  | addSwap {p p' g g' o w o' w'} : PR s p p' → Got g g' → SwapR cur cur' o w o' w' →
      NR s c cur cur' (.addSwap p g) (.swapW o w) (.addSwap p' g') (.swapW o' w')
  | refundRead {t e n a} : Quiet e → Calm a → NR s c cur cur' (.refundRead t e n) a (.refundRead t e n) a
  | refundSwap {t e n a} : Quiet e → Calm a → NR s c cur cur' (.refundSwap t e n) a (.refundSwap t e n) a
  | forgetRead : NR s c cur cur' .forgetRead .readW .forgetRead .readW
  | forgetSwap {o w o' w'} : SwapR cur cur' o w o' w' →
      NR s c cur cur' .forgetSwap (.swapW o w) .forgetSwap (.swapW o' w')

def XR (s : Prop) (c : Cfg pd) (cur cur' : Bytes) (x y : Next (lib pd) Bytes Bytes Bytes) : Prop :=
  x.1 = y.1 ∧ NR s c cur cur' x.2.1 x.2.2 y.2.1 y.2.2

/-- The events that answer the action `a`. -/
inductive ER (cur cur' : Bytes) : Act → Ev → Ev → Prop
  | failed (a e) : ER cur cur' a (.failed e) (.failed e)
  | plain {a} (ev : BEvent) : a ≠ .readW → (∀ n, a ≠ .random n) → (∀ r, a ≠ .finalize r) → ER cur cur' a ev.plain ev.plain
  | wallet : WR cur cur' → ER cur cur' .readW (.wallet cur (decWallet cur)) (.wallet cur' (decWallet cur'))
  | nonces {n l} : All 32 l → ER cur cur' (.random n) (.nonces l) (.nonces l)
  | outputs {r l l'} : All num(digestBytes) l → All num(digestBytes) l' → l.length = l'.length → ER cur cur' (.finalize r) (.outputs l) (.outputs l')

variable {s : Prop} {c : Cfg pd} {cur cur' : Bytes} {m : Memory}

theorem xr_stop (e) : XR s c cur cur' (stop m e) (stop m e) := ⟨rfl, .idle trivial⟩
theorem xr_finish {e} (h : Quiet e) : XR s c cur cur' (finish m e) (finish m e) := by
  cases e <;> first | exact h.elim | exact ⟨rfl, .idle trivial⟩
theorem xr_refund {e} (t) (h : Quiet e) : XR s c cur cur' (refund m t e) (refund m t e) :=
  ⟨rfl, .refundRead h (by simp [refund, Calm])⟩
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
  · exact xr_refund _ trivial
  · exact h _ rfl

theorem PR.cell {p p'} (h : PR s p p') : p'.cell = p.cell := by rw [h.eq]
theorem PR.now {p p'} (h : PR s p p') : p'.now = p.now := by rw [h.eq]
theorem PR.till {p p'} (h : PR s p p') : p'.till = p.till := by rw [h.eq]
theorem PR.key {p p'} (h : PR s p p') : p'.key = p.key := by rw [h.eq]
theorem PR.url {p p'} (h : PR s p p') : p'.url = p.url := by rw [h.eq]
theorem PR.ext' {p p'} (h : PR s p p') : p'.ext = p.ext := by rw [h.eq]

theorem xr_haveKey {p p' e} (h : PE s p p' e) : XR s c cur cur' (haveKey m p e) (haveKey m p' e) := by
  exact ⟨rfl, .beginRead h (by simp [haveKey, Calm])⟩

theorem xr_needKey {p p'} (h : PR s p p') (hn : ∀ e, p.key = some e → p.till < 2 ^ 64) :
    XR s c cur cur' (needKey c m p) (needKey c m p') := by
  unfold needKey; rw [h.key]; split
  · exact xr_stop _
  · rename_i e _
    have h : PE s p p' e := ⟨h, hn _ ‹_›⟩
    exact xr_ite (fun _ => xr_stop _) fun _ => xr_ite (fun _ => xr_haveKey h)
      fun _ => ⟨rfl, .keyRead h (by simp [Calm])⟩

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
    exact ⟨rfl, .dueSwap ⟨by rw [h.eq], h.len, h.len', h.ext, h.same⟩ (fun _ e => (lasting_na ‹_› e).2) (by simp [Calm])⟩

theorem getD_rel {α} {r : α → α → Prop} {l l' : List α} (h : List.Forall₂ r l l') {d} (hd : r d d) (i) :
    r (l.getD i d) (l'.getD i d) := by
  induction h generalizing i with
  | nil => exact hd
  | cons a _ ih => cases i; exacts [a, ih _]

theorem CfgR.step {c' : Cfg pd} (h : CfgR s c c') (m) (p : Pos pd) (ev : Ev) : step c' m p ev = step c m p ev := by
  rw [h.eq]; exact step_cells c h.ext.length_eq.symm ..

theorem xr_start {c' : Cfg pd} (hc : ConfigOk c) (h : CfgR s c c') {op f o now} (h0 : op ≠ 0) :
    XR s c cur cur' (start c m op f o now) (start c' m op f o now) := by
  simp only [start, if_neg h0, ← h.ext.length_eq]
  refine xr_ite (fun _ => ⟨rfl, .forgetRead⟩) fun _ => xr_ite (fun _ => ⟨rfl, .dueRead ?_ (by simp [Calm])⟩) fun _ => xr_stop _
  exact ⟨by simp only [plan, getD_rel h.ext (d := ⟨[], []⟩) rfl, show till c' = till c by rw [h.eq]; rfl], (plan_ok hc ..).1, Impl.Tok.length_sha256 _, (plan_ok hc ..).2,
    fun x => by rw [h.same x]⟩

theorem dec_ok {b v} (h : decWallet b = some v) : WOk v := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := Rec.readWallet_ok hw
  refine ⟨h1, by simpa using h2, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h3 y hy

theorem WOk.rec {w : Wal} (h : WOk w) : Rec.WalletOk (w.version, w.held.map Cred.row) :=
  ⟨h.1, by simpa using h.2.1, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.2.2 y hy⟩

theorem dec_bytes {w : Wal} (h : WOk w) : decWallet w.bytes = some w := by
  rw [decWallet, Wallet.bytes, Rec.readWallet_enc h.rec]
  simp only [Option.map_some, List.map_map]
  have : (credOf ∘ Cred.row) = id := rfl
  rw [this, List.map_id]

theorem dec_len {b v} (h : decWallet b = some v) : b.length ≤ 2 ^ 19 := by
  obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, -⟩ | ⟨h1, rfl⟩ := (Rec.readWallet_iff ..).1 hw
  · simp
  · exact Rec.length_encWallet h1

theorem old_self {b v} (h : decWallet b = some v) : Old b b := ⟨v, v, h, h, .inr (.inl rfl)⟩

theorem signed_ok (hc : ConfigOk c) {p : Plan} {e : Entry} {ns ys} (h1 : p.digest.length = 32) (h2 : p.ext.length ≤ 256)
    (h3 : p.till < 2 ^ 64) (hn : All 32 ns) (ha : All num(digestBytes) ys) : ∀ x ∈ signed c p e ns ys, COk x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [signed, List.getElem_zipWith]
  exact ⟨⟨(kinds_bounds _ hc.kind).1, hn _ (List.getElem_mem _), h1, Impl.Tok.length_sha256 _,
    ha _ (List.getElem_mem _)⟩, h2, h3⟩

theorem add_ok {a b : List (Cred Bytes Bytes)} (ha : ∀ x ∈ a, COk x) (hb : ∀ x ∈ b, COk x) :
    (add a b).length ≤ 1024 ∧ ∀ x ∈ add a b, COk x := by
  refine ⟨by simp [add, maxHeld]; omega, fun x hx => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_drop hx) with hx | hx
  exacts [ha x hx, hb x hx]

theorem add_wok {v} {a b : List (Cred Bytes Bytes)} (hv : v < 2 ^ 64)
    (k : (add a b).length ≤ 1024 ∧ ∀ x ∈ add a b, COk x) : WOk ⟨v, add a b⟩ := by
  generalize add a b = l at k; exact ⟨hv, k⟩

theorem others_ok {k p} {a : List (Cred Bytes Bytes)} (ha : ∀ x ∈ a, COk x) : ∀ x ∈ others k p a, COk x :=
  fun x hx => ha x (List.mem_filter.1 hx).1

theorem ER.eq {a ev ev'} (h : ER cur cur' a ev ev') (ha : a ≠ .readW) (hf : ∀ r, a ≠ .finalize r) : ev' = ev := by
  cases h <;> simp_all

theorem Calm.eq {a ev ev'} (ha : Calm a) (h : ER cur cur' a ev ev') : ev' = ev :=
  h.eq (by rintro rfl; exact ha) (by rintro _ rfl; exact ha)

attribute [local irreducible] add in
theorem xr_step (hc : ConfigOk c) {p a p' a' ev ev'} (h : NR s c cur cur' p a p' a') (he : ER cur cur' a ev ev') :
    XR s c cur cur' (step c m p ev) (step c m p' ev') := by
  cases h
  case idle => exact xr_stop _
  case dueRead h ha =>
    rw [ha.eq he]
    simp only [step, h.now, h.cell]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .idle trivial⟩) fun _ => ⟨rfl, .list h trivial⟩
  case list h ha => rw [ha.eq he]; exact xr_orStop fun _ _ => xr_listed h
  case dueSwap h hn ha => rw [ha.eq he]; exact xr_orStop fun _ _ => xr_ite (fun _ => xr_needKey h hn) fun _ => xr_stop _
  case keyRead h ha =>
    rw [ha.eq he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => xr_keyGet h) fun _ =>
      xr_ite (fun _ => ⟨rfl, .keyCheck h trivial⟩) fun _ => ⟨rfl, .keyOld h trivial⟩
  case keyCheck h ha =>
    rw [ha.eq he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .keyOld h trivial⟩) fun _ => xr_keyGet h
  case keyOld h ha =>
    rw [ha.eq he]
    rcases ev with _ | _ | _ | (_ | _) | _ | _ | _ <;> first | exact xr_haveKey h | exact xr_keyGet h
  case keyGet h ha => rw [ha.eq he]; exact xr_orStop fun _ _ => ⟨rfl, .keyNew h trivial⟩
  case keyNew h ha =>
    rw [ha.eq he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .keySeal h trivial⟩) fun _ => ⟨rfl, .keySwap h (by simp [Calm])⟩
  case keySeal h ha => rw [ha.eq he]; exact xr_orStop fun _ _ => ⟨rfl, .keySwap h (by simp [Calm])⟩
  case keySwap h ha => rw [ha.eq he]; exact xr_orStop fun _ _ => xr_haveKey h
  case beginRead h ha =>
    rw [ha.eq he]
    simp only [step, h.now]
    exact xr_orStop fun _ _ => xr_ite (fun _ => xr_stop _) fun _ => ⟨rfl, .beginSwap h (by simp [Calm])⟩
  case beginSwap h ha =>
    rw [ha.eq he]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .nonces h⟩) fun _ =>
      xr_retry ⟨rfl, .beginRead h (by simp [Calm])⟩ (xr_stop _)
  case nonces h =>
    cases he
    case failed => simp only [step, h.now]; exact xr_refund _ trivial
    case plain h1 _ => exact (h1 _ rfl).elim
    case nonces hl =>
      simp only [step, h.now, h.ext']
      refine xr_ite (fun z => ⟨rfl, .blind h ⟨hl, ?_⟩⟩) fun _ => xr_refund _ trivial
      have := hc.batch.1; have := (kinds_bounds _ hc.kind).2.1
      rw [← List.length_pos_iff, z]; unfold Config.count; split_ifs <;> positivity
  case blind h hn =>
    rw [he.eq (by simp) (by simp)]
    refine xr_orStop fun _ _ => ?_
    simp only [blinded, request, h.ext', h.url]
    exact xr_ite (fun _ => ⟨rfl, .blind h hn⟩) fun _ => ⟨rfl, .post h hn trivial⟩
  case post h hn ha =>
    rw [ha.eq he]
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
      refine xr_ite (fun _ => xr_stop _) fun z => xr_ite (fun _ => ⟨rfl, .finalize h hn a1 a2 (by simp [h3, k3])⟩)
        fun _ => ⟨rfl, .addRead h.toPR ⟨by simp [signed, h3, k3], signed_ok hc h.len h.ext h.na hn.1 a1,
          signed_ok hc h.len' (h.ext' ▸ h.ext) (h.toPR.till ▸ h.na) hn.1 a2, ?_⟩⟩
      have := List.length_pos_iff.2 hn.2; have := (kinds_bounds _ hc.kind).2.1
      rw [← List.length_pos_iff]; simp only [signed, List.length_zipWith, List.length_append]; omega
  case addRead h hg =>
    cases he
    case failed => simp only [step, h.now]; exact xr_refund _ trivial
    case plain h1 _ _ => exact (h1 rfl).elim
    case wallet hw =>
      obtain ⟨v, v', e, e', h1, h2⟩ := hw
      simp only [step, h.now, e, e', Event.toWallet, ← h1]
      split
      · have k := fun q => add_ok (others_ok (k := c.kind.value) (p := q) (dec_ok e).2.2) hg.2.1
        have k' := fun q => add_ok (others_ok (k := c.kind.value) (p := q) (dec_ok e').2.2) hg.2.2.1
        rename_i ht
        have ht' : v.version + 1 < 2 ^ 64 := by unfold top at ht; omega
        simp only [orRefund, ← h1]
        exact ⟨rfl, .addSwap h hg ⟨⟨v, v', e, e', h1, h2⟩, old_self e, old_self e',
          ⟨v, e, add_wok ht' (k _), .inl (Nat.lt_succ_self _)⟩, ⟨v', e', add_wok ht' (k' _), .inl (h1 ▸ Nat.lt_succ_self _)⟩,
          rfl, iff_of_false (add_ne hg.2.2.2) (add_ne fun z => hg.2.2.2 (List.length_eq_zero_iff.1 (by rw [hg.1, z]; rfl)))⟩⟩
      · exact xr_refund _ trivial
  case addSwap h hg _ =>
    rw [he.eq (by simp) (by simp)]
    simp only [step, h.now, hg.1]
    exact xr_orRefund fun ok _ => xr_refund _ (by cases ok <;> trivial)
  case refundRead h ha =>
    rw [ha.eq he]
    simp only [step]
    split
    · exact xr_finish h
    · exact ⟨rfl, .refundSwap h (by simp [Calm])⟩
  case refundSwap h ha =>
    rw [ha.eq he]
    rcases ev with _ | _ | _ | (_ | _) | _ | _ | _ <;>
      first | exact xr_finish h | exact xr_retry ⟨rfl, .refundRead h (by simp [Calm])⟩ (xr_finish h)
  case forgetRead =>
    cases he
    case failed => exact xr_stop _
    case plain h1 _ _ => exact (h1 rfl).elim
    case wallet hw =>
      obtain ⟨v, v', e, e', h1, h2⟩ := hw
      simp only [step, e, e', Option.elim, ← h1]
      have ht : min (v.version + 1) top < 2 ^ 64 := by unfold top; omega
      have hs : v.version < min (v.version + 1) top ∨ min (v.version + 1) top = top := by
        unfold top; omega
      exact ⟨rfl, .forgetSwap ⟨⟨v, v', e, e', h1, h2⟩, old_self e, old_self e',
        ⟨v, e, ⟨ht, by simp, by simp⟩, hs.imp_right (⟨·, rfl⟩)⟩,
        ⟨v', e', ⟨ht, by simp, by simp⟩, hs.imp (h1 ▸ ·) (⟨·, rfl⟩)⟩, rfl, .rfl⟩⟩
  case forgetSwap =>
    rw [he.eq (by simp) (by simp)]
    exact xr_orStop fun _ _ => xr_ite (fun _ => ⟨rfl, .idle trivial⟩) fun _ => xr_stop _

/-! ### Wallets -/

theorem dec_canon {b b' v} (h : decWallet b = some v) (h' : decWallet b' = some v) (h0 : v.version ≠ 0) : b = b' := by
  have k : ∀ {b}, decWallet b = some v → b = v.bytes := fun {b} h => by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := (Rec.readWallet_iff ..).1 hw
    · exact (h0 rfl).elim
    · simp only [Wallet.bytes, List.map_map]
      have : (Cred.row ∘ credOf) = id := rfl
      rw [this, List.map_id]
  rw [k h, k h']

theorem Old.hit {old cur v w} (h : Old old cur) (e : decWallet old = some v) (e' : decWallet cur = some w) :
    cur = old ↔ v.version = w.version ∧ (v.held = [] ↔ w.held = []) := by
  obtain ⟨v1, w1, e1, e1', h⟩ := h
  rw [e] at e1; rw [e'] at e1'; cases e1; cases e1'
  constructor
  · rintro rfl; rw [e] at e'; cases e'; exact ⟨rfl, .rfl⟩
  · rintro ⟨h1, h2⟩
    rcases h with h | h | ⟨h3, h4⟩
    · omega
    · exact h.symm
    · have : v = w := by
        cases v; cases w; simp_all
      subst this
      exact dec_canon e' e (by rw [h3]; decide)

theorem SwapR.hit {o w o' w'} (h : SwapR cur cur' o w o' w') (hw : WR cur cur') : cur = o ↔ cur' = o' := by
  obtain ⟨v, v', e, e', h1, h2⟩ := h.wr
  obtain ⟨u, u', k, k', h3, h4⟩ := hw
  rw [h.old1.hit e k, h.old2.hit e' k', h1, h2, h3, h4]

theorem SwapR.new {o w o' w'} (h : SwapR cur cur' o w o' w') : WR w.bytes w'.bytes := by
  obtain ⟨_, _, h1, _⟩ := h.succ1; obtain ⟨_, _, h2, _⟩ := h.succ2
  exact ⟨w, w', dec_bytes h1, dec_bytes h2, h.ver, h.len⟩

theorem Old.next {old cur w} (h : Old old cur) (hs : Succ cur w) : Old old w.bytes := by
  obtain ⟨v, u, e, e', h⟩ := h
  obtain ⟨u', k, h1, h2⟩ := hs
  rw [e'] at k; cases k
  refine ⟨v, w, e, dec_bytes h1, ?_⟩
  rcases h2 with h2 | h2
  · rcases h with h | rfl | ⟨h, -⟩
    · left; omega
    · rw [e] at e'; cases e'; left; omega
    · have := h1.1; unfold top at h; omega
  · exact .inr (.inr h2)

/-- Another object changes the wallet. -/
theorem NR.next {p a p' a' w w'} (h : NR s c cur cur' p a p' a') (hs : Succ cur w) (hs' : Succ cur' w') :
    NR s c w.bytes w'.bytes p a p' a' := by
  cases h
  case addSwap h1 h2 h3 => exact .addSwap h1 h2 { h3 with old1 := h3.old1.next hs, old2 := h3.old2.next hs' }
  case forgetSwap h3 => exact .forgetSwap { h3 with old1 := h3.old1.next hs, old2 := h3.old2.next hs' }
  all_goals constructor <;> assumption

end Sylvanite.Tok.Hide
