import Sylvanite.Witness.TokDesk.Box
import Sylvanite.Proof.Impl.Tokens.VisitsFill
import Sylvanite.Proof.Math.Tokens.TraceInv
/-! What holds of the model of machine.rs with numbered nonces: sizes, the action of each position, and where nonces go. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Impl Impl.Tok Impl.Tok.Cl Client

def Sm (x : Bytes) : Prop := x.length ≤ Usize.max
def Er (e : Err) : Prop := ∃ x, errV x = e
def PO (p : Plan) : Prop := Sm p.url ∧ p.ext = [] ∧ p.digest.length = 32
def CO (x : Cred ℕ Unit) : Prop := x.inp.kind = K.value ∧ x.inp.digest.length = 32 ∧ x.inp.keyId.length = 32 ∧ x.ext = []
def WO (l : List (Cred ℕ Unit)) : Prop := ∀ x ∈ l, CO x
def EndO : End ℕ Unit → Prop | .show _ => False | .count n => n ≤ 16 | .fail e => Er e
def nums (l : List (Cred ℕ Unit)) : List ℕ := l.map (·.inp.nonce)
abbrev Ps := At L ℕ Unit

def Good (c : Config L) (o : List ℕ) : Ps → Act → Prop
  | .idle, a => match a with | .header x => CO x | .count n => n ≤ 16 | .fail e => Er e | _ => False
  | .dueRead p, a => PO p ∧ o = [] ∧ a = .read 0
  | .list p x y, a => PO p ∧ o = [] ∧ Sm x ∧ Sm y ∧ a = .list
  | .dueSwap p, a => PO p ∧ o = [] ∧ ∃ x y, Sm x ∧ Sm y ∧ a = .swap 0 x y
  | .takeRead _, a => a = .readW
  | .takeSwap z, a => ∃ x w, a = .swapW x w ∧ WO x.held ∧ w.version = x.version + 1 ∧ (z :: w.held).Subperm x.held
  | .keyRead p e, a => PO p ∧ e.key.length ≤ num(digestBytes + 1) ∧ o = [] ∧ a = .read 1
  | .keyCheck .., _ | .keySeal .., _ => False
  | .keyOld p e x, a => PO p ∧ e.key.length ≤ num(digestBytes + 1) ∧ o = [] ∧ Sm x ∧ a = .validate e.key x
  | .keyGet p e x, a => PO p ∧ e.key.length ≤ num(digestBytes + 1) ∧ o = [] ∧ Sm x ∧ a = .get (keyUrl c e) K.maxPublicKey
  | .keyNew p e x y, a => PO p ∧ e.key.length ≤ num(digestBytes + 1) ∧ o = [] ∧ Sm x ∧ Sm y ∧ a = .validate e.key y
  | .keySwap p _, a => PO p ∧ o = [] ∧ ∃ x y, Sm x ∧ Sm y ∧ a = .swap 1 x y
  | .beginRead p .., a => PO p ∧ o = [] ∧ a = .read 3
  | .beginSwap p .., a => PO p ∧ o = [] ∧ ∃ x y, Sm x ∧ Sm y ∧ a = .swap 3 x y
  | .nonces p _, a => PO p ∧ o = [] ∧ a = .random c.count
  | .blind p e ns rs, a => PO p ∧ ns.length ≤ 16 ∧ rs = o.map (fun _ => request c p e []) ∧ rs.length < 16 ∧ ∃ xs, a = .blind xs []
  | .post p _ ns, a => PO p ∧ ns.length ≤ 16 ∧ ∃ f b n, f < 8 ∧ Sm b ∧ n < 2 ^ 32 ∧ a = .post p.url f b n
  | .finalize p _ ns _ ys _, a => PO p ∧ ns.length ≤ 16 ∧ (∀ y ∈ ys, Sm y) ∧ ∃ y, Sm y ∧ a = .finalize y
  | .addRead _ g, a => WO g ∧ g.length ≤ 16 ∧ a = .readW
  | .addSwap _ g, a => WO g ∧ g.length ≤ 16 ∧ ∃ x w, a = .swapW x w ∧ WO x.held ∧ w.version = x.version + 1 ∧ w.held.Sublist (x.held ++ g)
  | .refundRead _ e _, a => EndO e ∧ a = .read 3
  | .refundSwap _ e _, a => EndO e ∧ ∃ x y, Sm x ∧ Sm y ∧ a = .swap 3 x y
  | .forgetRead, a => a = .readW
  | .forgetSwap, a => ∃ x w, a = .swapW x w ∧ w.version = min (x.version + 1) top ∧ w.held = []

/-- The nonces that are in no wallet yet. -/
def own : Ps → List ℕ
  | .blind _ _ ns _ | .post _ _ ns | .finalize _ _ ns .. => ns
  | .addRead _ g | .addSwap _ g => nums g
  | _ => []
def Taking : Ps → Prop | .takeRead _ | .takeSwap _ => True | _ => False

def Flat : Evt → Prop
  | .bytes b | .reply _ _ b => Sm b
  | .failed e => Er e
  | .wallet .. | .nonces _ => False
  | _ => True
def Fits' (o o' : List ℕ) (a : Act) (e : Evt) : Prop := match a with
  | .readW => e = .failed .store ∨ ∃ w, e = .wallet w (some w) ∧ WO w.held
  | .random n => o' = o ∧ (e = .failed (.oprf 0) ∨ ∃ ns, e = .nonces ns ∧ ns.length = n)
  | .blind .. => e = .failed (.oprf 0) ∨ e = .bytes [] ∧ ∃ j, o' = o ++ [j]
  | .finalize _ => Flat e
  | _ => o' = o ∧ Flat e
def drawnBy : Evt → List ℕ | .nonces ns => ns | _ => []

structure Set' (c : Config L) : Prop where
  ok : ConfigOk c
  kind : c.kind = K
  sealed : c.sealed = false

variable {c : Config L} {m : Memory} {o o' : List ℕ}

theorem sm {x : Bytes} (h : x.length ≤ 2 ^ 31) : Sm x := by unfold Sm; scalar_tac
theorem er {e} (h : ∀ n, e ≠ .oprf n) : Er e := let ⟨x, h, _⟩ := Visits.rust_err h; ⟨x, h⟩
theorem er0 : Er (.oprf 0) := ⟨.Oprf 0#u8, rfl⟩
theorem k_facts : K.value = 0x5303 ∧ K.outputs = 1 ∧ K.tagged = false ∧ K.maxPublicKey = num(maxKeyV192) ∧ K.response = num(fpBytes + digestBytes) ∧ K.maxRequest = num(maxReqV192) := by decide
theorem Set'.count (h : Set' c) : c.count = c.batch ∧ 1 ≤ c.count ∧ c.count ≤ 16 ∧ c.kind.outputs = 1 := by
  have := h.ok.batch; simp [Config.count, h.kind, k_facts]; omega
theorem Flat.err {e : Evt} (h : Flat e) : Er e.err := by
  cases e <;> first | exact h | exact er nofun
theorem Flat.bytes {e : Evt} (h : Flat e) (n) : match e.toBytes n with | .ok b => Sm b ∧ e = .bytes b | .error x => Er x := by
  cases e <;> simp only [Event.toBytes] <;> first | exact h.err | skip
  split_ifs; exacts [⟨h, rfl⟩, er nofun]
theorem Flat.flag {e : Evt} (h : Flat e) : match e.toFlag with | .ok b => e = .flag b | .error x => Er x := by
  cases e <;> simp only [Event.toFlag] <;> exact h.err
theorem sm_times {t : List ℕ} (h : t.length ≤ 2000) : Sm (L.writeTimes t) := sm <| by
  have : (t.flatMap (be 8)).length ≤ t.length * 8 := length_flatMap_le _ _ 8 fun x _ => (length_be 8 x).le
  simp only [Rec.encTimes, encList, List.length_append, length_be]; omega
theorem Flat.times {e : Evt} (h : Flat e) : match e.toTimes L with | .ok x => Sm x.1 ∧ x.2.length ≤ 1024 | .error x => Er x := by
  unfold Event.toTimes
  have := h.bytes maxRecord
  rcases q : e.toBytes maxRecord with x | b <;> rw [q] at this
  · exact this
  dsimp only
  rcases r : Rec.readTimes b with _ | t
  exacts [er nofun, ⟨this.1, (Rec.readTimes_ok r).1⟩]

theorem po_plan (h : Set' c) (op i t) (l : i < c.cells.length) : PO (plan c op i t) := by
  refine ⟨sm (by simp [plan]), ?_, length_sha256 _⟩
  have := (h.ok.cells.2 _ (List.getElem_mem l)).2
  simpa [plan, h.kind, k_facts, List.getD, List.getElem?_eq_getElem l] using this

theorem good_start (h : Set' c) (op f s t) : let y : Next L ℕ Unit Purse := start c m op f s t
    Good c [] y.2.1 y.2.2 ∧ own y.2.1 = [] ∧ (Taking y.2.1 → op = 0 ∧ m.shown = false ∧ y.1.shown = true) ∧
      (op = 0 → y.2.1 = .idle ∨ Taking y.2.1) ∧ (¬ Taking y.2.1 → y.1 = m) ∧ y.1.loaded = m.loaded ∧ posts y.2.2 = false ∧ (∀ x, y.2.2 ≠ .header x) ∧
      (∀ r x z, y.2.2 ≠ .swap r x z) ∧ (∀ x z, y.2.2 ≠ .swapW x z) ∧ (op = 3 → y.2.1 = .forgetRead) := by
  unfold start
  by_cases a : op = 3
  · simp [Good, own, Taking, posts, a]
  by_cases b : op = 0
  · rw [if_neg a, if_pos b]
    split
    · rename_i e q
      have : Er e := er (by rcases Visits.choose_err q with rfl | rfl <;> nofun)
      simp [Good, own, Taking, posts, stop, this, b]
    · split <;> simp_all [Good, own, Taking, posts, stop, er]
  rw [if_neg a, if_neg b]
  split <;> rename_i d
  · simp [Good, own, Taking, posts, d.1]; simpa using po_plan h 1 _ t d.2.2
  · simp [Good, own, Taking, posts, stop, er, a, b]

theorem url_sm (h : Set' c) {u x} (e : requestUrl c u = .ok x) : Sm x := sm <| by
  have := h.ok.base; have := h.ok.requestUrl
  unfold requestUrl at e
  split_ifs at e <;> cases e <;> simp [ascii] <;> omega

theorem parts_sm {l ys} (e : allParts l = .ok ys) : ∀ y ∈ ys, some y ∈ l := by
  induction l generalizing ys with
  | nil => cases e; nofun
  | cons x l ih =>
    rcases x with _ | x
    · cases e
    rcases q : allParts l with _ | z <;> simp only [allParts, q, Except.map] at e <;> cases e
    simpa using fun y a => .inr (ih q y a)

theorem Flat.responses (h : Set' c) {e : Evt} (f : Flat e) : match responses c e with | .ok ys => ∀ y ∈ ys, Sm y | .error x => Er x := by
  cases e <;> simp only [Client.responses] <;> first | exact f.err | skip
  rename_i s u b
  split_ifs
  · exact er nofun
  · exact er nofun
  · rcases q : orElse Err.malformed (readResponses (List.replicate c.count c.kind) b) with x | l <;> simp only [Except.bind]
    · rcases r : readResponses (List.replicate c.count c.kind) b with _ | _ <;> simp [r, orElse] at q
      exact q ▸ er (e := .malformed) nofun
    rcases r : allParts l with x | ys
    · have : ∀ l x, allParts l = .error x → x = .refused := fun l => by
        induction l with
        | nil => nofun
        | cons y l ih =>
          rcases y with _ | y
          · rintro _ ⟨⟩; rfl
          · intro x; rcases q : allParts l with z | z <;> simp only [allParts, q, Except.map]
            · rintro ⟨⟩; exact ih _ q
            · nofun
      exact this _ _ r ▸ er (e := .refused) nofun
    intro y hy
    rcases z : readResponses (List.replicate c.count c.kind) b with _ | l' <;> simp [z, orElse] at q
    subst q
    have a := ((readResponses_iff (by simpa using fun _ => h.ok.kind) (by simpa using h.count.2.2.1) b l').1 z).1
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (parts_sm r y hy)
    have := List.Forall₂.get a (by rw [a.length_eq]; exact hi) hi
    simp only [List.get_eq_getElem, e, List.getElem_replicate, h.kind] at this
    exact sm (by rw [this y rfl]; decide)
  · simpa [Flat] using f

theorem key_url (h : Set' c) {e : Entry} (u : e.key.length ≤ num(digestBytes + 1)) : Sm (keyUrl c e) := sm <| by
  have := h.ok.base; have := h.ok.keyBase
  have : (hex e.key).length ≤ num(2 * digestBytes + 2) := by
    refine (length_flatMap_le _ _ 2 fun _ _ => le_rfl).trans ?_; omega
  simp only [keyUrl, Dir.keyPath]; split <;> simp [ascii] <;> omega

theorem key_sm {e : Entry} (h : L.entryOk e = true) (k : e.kind = c.kind.value) (s : Set' c) : e.key.length ≤ num(digestBytes + 1) := by
  simp only [Dir.entryOk, k, s.kind, show kind K.value = some K by decide, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1]; decide

theorem nums_signed (p e ns ys) : (nums (signed c p e ns ys)).Sublist ns := by
  induction ns generalizing ys with
  | nil => exact .slnil
  | cons n ns ih => cases ys; exacts [List.nil_sublist _, (ih _).cons_cons _]

/-- What a step does with nonces, headers and wallets. -/
structure Moves (p : Ps) (m : Memory) (e : Evt) (y : Next L ℕ Unit Purse) : Prop where
  own : (own y.2.1).Sublist (own p ++ drawnBy e)
  added : ∀ q g, p = .addSwap q g → Weak.own y.2.1 = []
  shown : y.1.shown = m.shown
  header : ∀ x, y.2.2 = .header x → p = .takeSwap x ∧ e = .flag true
  wallet : ∀ x w, y.2.2 = .swapW x w → e = .wallet x (some x)
  taking : (Taking y.2.1 → Taking p) ∧ (Taking p → (y.2.1 = .idle ∨ Taking y.2.1) ∧ y.1 = m)

theorem good_step (h : Set' c) {p a e} (g : Good c o p a) (ne : p ≠ .idle) (f : Fits' o o' a e) :
    Good c o' (step c m p e).2.1 (step c m p e).2.2 ∧ Moves p m e (step c m p e) := by
  have st (m' x) (v : Er x) (s : m'.shown = m.shown) (t : Taking p → m' = m) : Good c o' (stop m' x : Next L ℕ Unit Purse).2.1 (stop m' x : Next L ℕ Unit Purse).2.2 ∧
      Moves p m e (stop m' x) := ⟨v, List.nil_sublist _, fun _ _ _ => rfl, s, nofun, nofun, nofun, fun x => ⟨.inl rfl, t x⟩⟩
  have rf (t x) (v : EndO x) (n : ¬ Taking p) : Good c o' (refund m t x : Next L ℕ Unit Purse).2.1 (refund m t x : Next L ℕ Unit Purse).2.2 ∧
      Moves p m e (refund m t x) := ⟨⟨v, rfl⟩, List.nil_sublist _, fun _ _ _ => rfl, rfl, nofun, nofun, nofun, fun x => (n x).elim⟩
  have fi (x) (v : EndO x) (n : ¬ Taking p) : Good c o' (Client.finish m x : Next L ℕ Unit Purse).2.1 (Client.finish m x : Next L ℕ Unit Purse).2.2 ∧
      Moves p m e (Client.finish m x) := by
    cases x; exacts [v.elim, ⟨v, List.nil_sublist _, fun _ _ _ => rfl, rfl, nofun, nofun, nofun, fun x => (n x).elim⟩, st _ _ v rfl fun _ => rfl]
  have mv {m' q b} (x : Good c o' q b) (s : m'.shown = m.shown) (n : ¬ Taking p) (n' : ¬ Taking q) (u : (Weak.own q).Sublist (Weak.own p ++ drawnBy e))
      (z : ∀ q g, p ≠ .addSwap q g) (k : (∀ x, b ≠ .header x) ∧ ∀ x w, b ≠ .swapW x w) :
      Good c o' (m', q, b).2.1 (m', q, b).2.2 ∧ Moves p m e (m', q, b) :=
    ⟨x, u, fun _ _ y => (z _ _ y).elim, s, fun _ y => (k.1 _ y).elim, fun _ _ y => (k.2 _ _ y).elim, fun y => (n' y).elim, fun y => (n y).elim⟩
  obtain ⟨c₀, c₁, c₂, c₃⟩ := h.count
  cases p <;> simp only [step, orStop, orRefund]
  case idle => exact (ne rfl).elim
  case keyCheck | keySeal => exact g.elim
  case dueRead p =>
    obtain ⟨a, rfl, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.times; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    split
    · exact mv (q := .idle) (Nat.zero_le _) rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
    · exact mv ⟨a, rfl, this.1, sm_times (by have := h.ok.cells.1; simp [marked]; omega), rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case list p x y =>
    obtain ⟨a, rfl, b, d, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.bytes maxList; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    unfold Client.listed
    split
    · rename_i z r
      refine st _ _ (er ?_) rfl nofun
      rintro n rfl
      simp only [orElse] at r
      split_ifs at r <;> try cases r
      rcases u : readDirectory (List.drop 8 _) with _ | d <;> rw [u] at r
      · cases r
      · rcases v : Dir.shipped d c.window with _ | _ <;> simp [v] at r
    split
    · rename_i z r
      refine st _ _ (er ?_) rfl nofun
      rintro n rfl; unfold requestUrl at r; split_ifs at r <;> cases r
    · rename_i r; exact mv ⟨⟨url_sm h r, a.2⟩, rfl, _, _, b, d, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case dueSwap p =>
    obtain ⟨a, rfl, _, _, -, -, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.flag; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    split
    swap; · exact st _ _ (er nofun) rfl nofun
    unfold needKey
    split
    · exact st _ _ (er nofun) rfl nofun
    split_ifs with u v
    · exact mv ⟨a, rfl, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
    · exact mv ⟨a, key_sm u.1 u.2 h, rfl, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
    · exact st _ _ (er nofun) rfl nofun
  case takeRead p =>
    obtain rfl : a = .readW := g
    rcases f with rfl | ⟨w, rfl, f⟩
    · exact st _ _ (er nofun) rfl fun _ => rfl
    simp only [Event.toWallet]
    split_ifs
    swap; · exact st _ _ (er nofun) rfl fun _ => rfl
    rcases q : (pick c.kind.value p w.held).1 with _ | x <;> simp only [q, Option.elim]
    · exact st _ _ (er nofun) rfl fun _ => rfl
    · exact ⟨⟨_, _, rfl, f, rfl, pick_subperm q⟩, List.nil_sublist _, nofun, rfl, nofun, by rintro _ _ ⟨⟩; rfl, id, fun _ => ⟨.inr trivial, rfl⟩⟩
  case takeSwap x =>
    obtain ⟨u, w, rfl, a, -, b⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.flag; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl fun _ => rfl
    split
    swap; · exact st _ _ (er nofun) rfl fun _ => rfl
    rename_i k; subst k
    exact ⟨a x (b.subset (.head _)), List.nil_sublist _, nofun, rfl, by rintro _ ⟨⟩; exact ⟨rfl, this⟩, nofun, nofun, fun _ => ⟨.inl rfl, rfl⟩⟩
  case keyRead p k =>
    obtain ⟨a, b, rfl, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.bytes maxRecord; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    simp only [h.sealed, keyGet, h.kind, Bool.false_eq_true, if_false]
    split <;> exact mv ⟨a, b, rfl, this.1, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case keyOld p k x =>
    obtain ⟨a, b, rfl, d, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    simp only [keyGet, h.kind, haveKey]
    split <;> first | exact mv ⟨a, rfl, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩ |
      exact mv ⟨a, b, rfl, d, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case keyGet p k x =>
    obtain ⟨a, b, rfl, d, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.bytes c.kind.maxPublicKey; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    exact mv ⟨a, b, rfl, d, this.1, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case keyNew p k x y =>
    obtain ⟨a, b, rfl, d, i, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.bytes c.kind.maxPublicKey; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    simp only [h.sealed, Bool.false_eq_true, if_false]
    exact mv ⟨a, rfl, _, _, d, i, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case keySwap p k =>
    obtain ⟨a, rfl, _, _, -, -, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.flag; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    exact mv ⟨a, rfl, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case beginRead p k n =>
    obtain ⟨a, rfl, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.times; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    split
    · exact st _ _ (er nofun) rfl nofun
    · rename_i z; have := h.ok.failures
      exact mv ⟨a, rfl, _, _, ‹_ ∧ _›.1, sm_times (by simp at z ⊢; omega), rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case beginSwap p k n =>
    obtain ⟨a, rfl, _, _, -, -, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.flag; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    simp only [retry, c₃, one_mul]
    split_ifs
    · exact mv ⟨a, rfl, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
    · exact mv ⟨a, rfl, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
    · exact st _ _ (er nofun) rfl nofun
  case nonces p k =>
    obtain ⟨a, rfl, rfl⟩ := g; obtain ⟨rfl, rfl | ⟨ns, rfl, f⟩⟩ := f
    · exact rf _ _ er0 nofun
    simp only [c₃, one_mul, f, if_true, a.2.1]
    exact mv ⟨a, f ▸ c₂, rfl, by simp, _, rfl⟩ rfl nofun nofun (.refl _) nofun ⟨nofun, nofun⟩
  case blind p k ns rs =>
    obtain ⟨a, b, rfl, d, _, rfl⟩ := g
    rcases f with rfl | ⟨rfl, j, rfl⟩
    · exact st _ _ er0 rfl nofun
    simp only [Event.toBytes, List.length_nil, Nat.zero_le, if_true, blinded, a.2.1]
    split <;> rename_i z
    · exact mv ⟨a, b, by simp, z.trans_le c₂, _, rfl⟩ rfl nofun nofun (by simp [Weak.own, drawnBy]) nofun ⟨nofun, nofun⟩
    have l : (request c p k []).length ≤ 11 := by simpa [request, a.2.1] using Request.length_enc_le ⟨c.kind, (L.sha k.key).getD 31 0, [], []⟩
    refine mv ⟨a, b, _, _, _, ?_, sm ?_, ?_, rfl⟩ rfl nofun nofun (by simp [Weak.own, drawnBy]) nofun ⟨nofun, nofun⟩
    · unfold Config.form; split_ifs <;> decide
    · split
      · refine (length_vecVar_le _).trans ?_
        simp only [List.length_map] at d
        have : o.length * (request c p k []).length ≤ 16 * 11 := Nat.mul_le_mul d.le l
        simp; omega
      · cases o <;> simp <;> omega
    · rw [h.kind, k_facts.2.2.2.2.1]; omega
  case post p k ns =>
    obtain ⟨a, b, _, _, _, -, -, -, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.responses h; split <;> rename_i q <;> rw [q] at this
    · exact rf _ _ this nofun
    rename_i ys
    exact mv ⟨a, b, this, _, by cases ys; exacts [sm (by simp), this _ (.head _)], rfl⟩ rfl nofun nofun (by simp [Weak.own]) nofun ⟨nofun, nofun⟩
  case finalize p k ns zs ys i =>
    obtain ⟨a, b, d, _, -, rfl⟩ := g
    split
    swap; · exact st _ _ (Flat.err f) rfl nofun
    split_ifs with u v
    · exact st _ _ (er nofun) rfl nofun
    · exact mv ⟨a, b, d, _, by rw [List.getD_eq_getElem _ _ v]; exact d _ (List.getElem_mem _), rfl⟩ rfl nofun nofun (by simp [Weak.own]) nofun ⟨nofun, nofun⟩
    · refine mv ⟨fun x hx => ?_, ?_, rfl⟩ rfl nofun nofun (by simpa [Weak.own, drawnBy] using nums_signed ..) nofun ⟨nofun, nofun⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [signed, List.getElem_zipWith]
        exact ⟨congrArg Kind.value h.kind, a.2.2, length_sha256 _, a.2.1⟩
      · simp [signed]; omega
  case addRead p g' =>
    obtain ⟨a, b, rfl⟩ := g
    rcases f with rfl | ⟨w, rfl, f⟩
    · exact rf _ _ (er nofun) nofun
    simp only [Event.toWallet]
    split_ifs
    swap; · exact rf _ _ (er nofun) nofun
    have : (add (others c.kind.value p w.held) g').Sublist (w.held ++ g') := (List.drop_sublist ..).trans (List.filter_sublist.append (.refl _))
    exact ⟨⟨a, b, w, ⟨w.version + 1, add (others c.kind.value p w.held) g'⟩, rfl, f, rfl, by dsimp only; exact this⟩,
      List.sublist_append_left .., nofun, rfl, nofun, fun _ _ e => by simp only [Action.swapW.injEq] at e; rw [e.1], nofun, nofun⟩
  case addSwap p g' =>
    obtain ⟨a, b, _, _, rfl, -⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.flag; split <;> rename_i q <;> rw [q] at this
    · exact rf _ _ this nofun
    · exact rf _ _ (by split; exacts [b, er nofun]) nofun
  case refundRead t x n =>
    obtain ⟨a, rfl⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.times; split <;> rename_i q <;> rw [q] at this
    · exact fi _ a nofun
    · exact mv ⟨a, _, _, this.1, sm_times (List.length_erase_le.trans (this.2.trans (by decide))), rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
  case refundSwap t x n =>
    obtain ⟨a, _, _, -, -, rfl⟩ := g
    split
    · unfold retry; split
      exacts [mv ⟨a, rfl⟩ rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩, fi _ a nofun]
    · exact fi _ a nofun
  case forgetRead =>
    obtain rfl : a = .readW := g
    rcases f with rfl | ⟨w, rfl, f⟩
    · exact st _ _ (er nofun) rfl nofun
    · exact ⟨⟨_, _, rfl, rfl, rfl⟩, List.nil_sublist _, nofun, rfl, nofun, by rintro _ _ ⟨⟩; rfl, nofun, nofun⟩
  case forgetSwap =>
    obtain ⟨_, _, rfl, -⟩ := g; obtain ⟨rfl, f⟩ := f
    have := f.flag; split <;> rename_i q <;> rw [q] at this
    · exact st _ _ this rfl nofun
    split
    · exact mv (q := .idle) (Nat.zero_le _) rfl nofun nofun (List.nil_sublist _) nofun ⟨nofun, nofun⟩
    · exact st _ _ (er nofun) rfl nofun

end Sylvanite.Tok.Desk.Weak
