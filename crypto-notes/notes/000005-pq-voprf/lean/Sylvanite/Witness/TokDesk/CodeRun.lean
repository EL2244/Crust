import Sylvanite.Witness.Tokens.HostedToy
import Sylvanite.Witness.TokDesk.TieLaws
import Sylvanite.Witness.TokDesk.Defaults
import Sylvanite.Proof.Impl.Tokens.IndReal
import Sylvanite.Proof.Impl.Tokens.DeskReal
import Sylvanite.Proof.Impl.Tokens.DeskFeeds
/-! A run of the translated desk.rs in the game of the claim, at the default settings and with consistent lists: two clients
refill, are exchanged, and one shows a token. Over an interface whose clients take the response as their output, the issuer
sees which. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
namespace Sylvanite.Tok.Desk.Run
open Final hiding Bytes
open Final.Model Final.Scheme Final.Cl Impl Impl.Tok Impl.Tok.Cl Tok.Client Tok.Whole Pub Un Un.Toy Wh.Toy Tok.Ind Sylvanite.Ind
open Weak (lists feed lim K fine older)

def C : accept.Config := usual 0x5303#u16 false
def dg : Bytes := sha256 chal.enc
def e₀ : Entry := ⟨0x5303, .replicate num(digestBytes + 1) 3, 0, 1814400⟩
def file₀ : Bytes := be 8 0 ++ older.json
theorem file_len : file₀.length ≤ 1000 := by decide +kernel
noncomputable def c₀ : Config L := ⟨K, [105], [98], [117], [], none, [⟨[111], []⟩], 1, 604800, 86400, 8, false⟩
def goal : Client.Plan := ⟨1, 43200, 0, 172800, none, [], dg, []⟩
def plan : Client.Plan := ⟨1, 43200, 0, 172800, some e₀, [117], dg, []⟩
def want : Client.Plan := ⟨0, 129600, 0, 259200, none, [], dg, []⟩

theorem C_view : cfgV C = c₀ := by
  have : kindV C.kind = K := rfl
  simp only [cfgV, this]
  simp [C, usual, Wit.cfg, c₀, Wit.vec, cellV, bytesV]

theorem c_ok : ConfigOk c₀ := by
  constructor <;> simp [c₀, show K.tagged = false from rfl]
  all_goals decide +kernel

theorem C_ok : val (accept.config_ok C) = some true := by rw [config_ok_complete C (C_view ▸ c_ok)]; rfl

theorem C_admitted : Engine.admitted 3#u8 K C = some C ∧ Engine.completed C = C := by
  have a := cfgR_admitted
  unfold Engine.admitted at a ⊢; unfold Engine.completed
  rw [show C.kind = cfgR.kind from rfl]
  rcases e : (val (kind.kind cfgR.kind.value)).join with _ | x <;> rw [e] at a
  · cases a
  simp only [Option.bind_some] at a ⊢
  split at a
  swap; · cases a
  rename_i h
  obtain rfl : x = cfgR.kind := congrArg (·.kind) (Option.some.inj a)
  exact ⟨if_pos ⟨h.1, C_ok, h.2.2⟩, rfl⟩

theorem C_roomy : val (desk.roomy C) = some true := by
  obtain ⟨b, eb, rb⟩ := WP.spec_imp_exists (roomy_spec C)
  obtain rfl : b = true := rb.2 (by simp [C, usual, Wit.cfg, Wit.vec])
  simp [eb, val]

theorem C_heads : Visits.heads C = [(dg, [])] := by
  simp [Visits.heads, C_admitted.2, C_view, c₀, digest, dg, chal, show K.value = 0x5303 from rfl]

theorem C_fits {n} (h : n < 9) : Fits lim 600 86400 fine n C 0 :=
  ⟨h, by simp [C, usual, lim], ⟨rfl, rfl⟩, by omega, by simp [C_heads], rfl⟩

variable {N A W : Type}

theorem fill_eq (m) : (start c₀ m 1 [0#8] [] 43200 : Next _ N A W) = (m, .dueRead goal, .read 0) := by
  simp [start, till, begun, Client.top, Client.plan, goal, digest, c₀, dg, chal, show K.value = 0x5303 from rfl]

theorem show_eq (l) : (start c₀ ⟨false, l⟩ 0 field [111#8] 129600 : Next _ N A W) = (⟨true, l⟩, .takeRead want, .readW) := by
  have hb : bare [111#8] = [111#8] := by decide
  have ha : AllowsOrigin [111#8] [111#8] := .inr ⟨[111#8], by decide, rfl⟩
  have hch : choose c₀ [offerOf ⟨chal, none, none, []⟩] [111#8] = .ok 0 := by
    simp [choose, first, fits, serves, List.findIdx_cons, c₀, offerOf, chal, show K.value = 0x5303 from rfl,
      show K.tagged = false from rfl, lib, hb, ha]
  simp only [start, read_field, List.map, hch]
  simp [till, begun, Client.top, Client.plan, want, digest, c₀, dg, chal, show K.value = 0x5303 from rfl]

theorem listed_eq (m o w) : (listed c₀ m goal o w file₀ : Next _ N A W) = (m, .dueSwap plan, .swap 0 o w) := by
  have r : readDirectory older.json = some older := readDirectory_json Weak.older_wf (by decide +kernel)
  have e : Dir.shipped older 604800 = some ⟨older, 0⟩ := by decide +kernel
  have l : L.list file₀ 604800 43200 = .ok ⟨older, 0⟩ := by
    rw [file₀, list_dated (by decide) (by decide)]; simp only [r, Option.elim, e, orElse]
  have hc : Dir.current ⟨older, 0⟩ 0x5303 0 = some e₀ := by decide +kernel
  unfold listed
  rw [show c₀.window = 604800 from rfl, show goal.now = 43200 from rfl, l]
  dsimp only
  rw [show requestUrl c₀ _ = .ok [117] by simp [requestUrl, c₀]]
  dsimp only
  rw [show lasting c₀ goal ⟨older, 0⟩ = some e₀ from by
    rw [lasting, show begun _ _ = 0 by simp [begun, c₀, goal]]; exact (congrArg _ hc).trans (by simp [goal, e₀])]
  rfl

theorem filed_eq : val (desk.filed C (Visits.reading 43200 0 0) (.Bytes (vec file₀ file_len))) = some (.Bytes (vec file₀ file_len)) := by
  have nv : (Visits.reading 43200 0 0).val = 43200 := by decide +kernel
  obtain ⟨o, go, vo⟩ := WP.spec_imp_exists (get64_spec (vec file₀ file_len).deref)
  obtain ⟨v, p, q⟩ := dates C (Visits.reading 43200 0 0) (vec file₀ file_len) (by simp [C, usual]) (by rw [nv]; simp [C, usual])
  have x : bytesV (vec file₀ file_len).deref.val = file₀ := by rw [deref_val]; exact vec_val ..
  rcases o with _ | ⟨δ, rest⟩
  · have := congrArg List.length x
    simp [file₀, be, Slice.length] at this vo; omega
  have : δ.val = 0 := by
    have := congrArg (fun l => beVal (List.take 8 l)) (x.symm.trans vo.2.2)
    rw [List.take_left' (length_be ..), beVal_be _ _ δ.bv.isLt, file₀, List.take_left' (length_be ..)] at this
    exact this.symm.trans (by decide)
  obtain rfl := q.2 ⟨_, _, go, by rw [nv, this]; simp [C, usual], by omega⟩
  simp [p, val]

/-! ### The layers under `coarse` -/

variable (mac : Bytes → Bytes → Comp Empty NoR Bytes) (keys : Whole.Keys (Fin (lim.stores + 1)))

abbrev Low := (Engine.Host × List (Bool × U64)) × View (Fin (lim.stores + 1)) × Gate.Keeper × BWorld pd × echo.Clients

noncomputable abbrev low {α} (c : Up M₀ Unit α) (s : Low) :=
  serve (free echo) (wrap (Pub.plain (pd := pd) Usize.max K false) (wrap Un.trans (wrap (Gate.keeper lim false)
    (wrap (sealings mac (fun j => own lim (j / 3)) keys) (wrap (Engine.front 300 3#u8 mac short₀ K) c s.1) s.2.1) s.2.2.1) ()) s.2.2.2.1) s.2.2.2.2

/-- An argument on which a `Tag` depends is left alone by `simp (dsimp := false)`: so it runs the next call first, and what follows later. -/
structure Tag {α : Sort _} (k : α) : Type

section
variable {Q : Type} {R : Q → Type} {α β : Type}
def seq (c : Comp Q R α) (f : α → Comp Q R β) (_ : Tag f) : Comp Q R β := c >>= f
def Ends (p : α → Prop) (_ : Tag p) (c : Comp Q R α) : Prop := Leaves p c
theorem bind_seq (c : Comp Q R α) (f : α → Comp Q R β) : c >>= f = seq c f ⟨⟩ := id rfl
theorem map_seq (c : Comp Q R α) (f : α → β) : f <$> c = seq c (fun a => .pure (f a)) ⟨⟩ := id rfl
theorem pure_seq (a : α) (f : α → Comp Q R β) (t) : seq (.pure a) f t = f a := id rfl
theorem ends_pure (p : α → Prop) (t a) : Ends p t (.pure a : Comp Q R α) ↔ p a := Iff.rfl
theorem ends_coin (p : α → Prop) (t x) : Ends p t (Comp.coin x : Comp Q R α) ↔ ∀ a, p a := Iff.rfl
theorem ends_seq (p : β → Prop) (t) (c : Comp Q R α) (f u) : Ends p t (seq c f u) ↔ Ends (fun a => Ends p t (f a)) ⟨⟩ c := leaves_bind ..
variable {M : Model Q R} {G G' σ : Type} {RG : G → Type} {RG' : G' → Type}
theorem wrap_seq (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) (c : M.Adv G RG α) (f : α → M.Adv G RG β) (t s) :
    wrap k (seq c f t) s = seq (wrap k c s) (fun o => wrap k (f o.1) o.2) ⟨⟩ := wrap_bind ..
theorem serve_seq (h : ∀ q, σ → Comp Q R (RG q × σ)) (c : M.Adv G RG α) (f : α → M.Adv G RG β) (t s) :
    serve h (seq c f t) s = seq (serve h c s) (fun o => serve h (f o.1) o.2) ⟨⟩ := serve_bind ..
theorem subst_seq {Q' R'} (g : ∀ q, Comp Q' R' (R q)) (c : Comp Q R α) (f : α → Comp Q R β) (t) :
    (seq c f t).subst g = seq (c.subst g) (fun a => (f a).subst g) ⟨⟩ := Comp.subst_bind ..
end

/-- Every run of `c` on the engines ends in `k`. -/
def Lo {α} (c : Up M₀ Unit α) (k : α → Low → Prop) (_ : Tag k) (s : Low) : Prop :=
  Leaves (fun o => k o.1.1.1.1.1.1 (o.1.1.1.1.1.2, o.1.1.1.1.2, o.1.1.1.2, o.1.2, o.2)) (low mac keys c s)

theorem lo_pure {α} (a : α) (k t s) : Lo mac keys (.pure a) k t s ↔ k a s := Iff.rfl
theorem lo_seq {α β} (c : Up M₀ Unit α) (f : α → Up M₀ Unit β) (u k t s) :
    Lo mac keys (seq c f u) k t s ↔ Lo mac keys c (fun a => Lo mac keys (f a) k t) ⟨⟩ s := by
  simp only [Lo, low, seq, wrap_bind, serve_bind, leaves_bind]
theorem lo_call (q k t s) : Lo mac keys (call q) k t s ↔ Ends (fun o => k o.1.1.1.1.1.1 (o.1.1.1.1.1.2, o.1.1.1.1.2, o.1.1.1.2, o.1.2, o.2)) ⟨⟩
    (serve (free echo) (wrap (Pub.plain (pd := pd) Usize.max K false) (wrap Un.trans (wrap (Gate.keeper lim false)
      (wrap (sealings mac (fun j => own lim (j / 3)) keys) (Engine.front (M := M₀) (Leak := Unit) 300 3#u8 mac short₀ K q s.1) s.2.1) s.2.2.1) ())
      s.2.2.2.1) s.2.2.2.2) := by
  simp only [Lo, low, Ends, wrap_call]

/-- The same for the calls of `hall`. -/
def Mid {α} (c : Ind.Adv M₀ α) (k : α → Ind.Sides → Low → Prop) (_ : Tag k) (t : Ind.Sides) (s : Low) : Prop :=
  Lo mac keys (wrap (Ind.top lim 300 (fun _ => True) 3#u8 K) c t) (fun o => k o.1 o.2) ⟨⟩ s

theorem mid_pure {α} (a : α) (k u t s) : Mid mac keys (.pure a) k u t s ↔ k a t s := Iff.rfl
theorem mid_seq {α β} (c : Ind.Adv M₀ α) (f : α → Ind.Adv M₀ β) (v k u t s) :
    Mid mac keys (seq c f v) k u t s ↔ Mid mac keys c (fun a => Mid mac keys (f a) k u) ⟨⟩ t s := by
  simp only [Mid, wrap_seq, lo_seq]; rfl
theorem mid_call (q k u t s) : Mid mac keys (call q) k u t s ↔
    Lo mac keys (Ind.top lim 300 (fun _ => True) 3#u8 K q t) (fun o => k o.1 o.2) ⟨⟩ s := by
  simp only [Mid, wrap_call]
theorem mid_whole (n k u t s) : Mid mac keys (whole n) k u t s ↔ k (t.1 n).whole t s := mid_call ..
theorem mid_send (n i k u t s) : Mid mac keys (send n i) k u t s ↔ Lo mac keys (relay1 lim 300 (fun _ => True) 3#u8 K i (t.1 n) t.2)
    (fun o => k o.1.head? (Function.update t.1 n o.2.1, o.2.2)) ⟨⟩ s :=
  (mid_seq _ _ _ _ ⟨⟩ ..).trans ((mid_call ..).trans (lo_seq _ _ _ _ ⟨⟩ ..))

section
variable {ι : Type} (own : ℕ → ι) (ks : Whole.Keys ι) (v : View ι)
theorem seal_new (c j) : sealings (M := M₀) (Leak := Unit) mac own ks (.new c j) v =
    (fun a : Bool => (a, v.note (Leak := Unit) own (.new c j) a)) <$> call (RG := UQ.Ans Unit) (.new c j) := rfl
theorem seal_start (n op f o t) : sealings (M := M₀) (Leak := Unit) mac own ks (.start n op f o t) v =
    (fun a => (a, v.note (Leak := Unit) own (.start n op f o t) a)) <$> call (RG := UQ.Ans Unit) (.start n op f o t) := rfl
theorem seal_reveal (j) : sealings (M := M₀) (Leak := Unit) mac own ks (.reveal j) v =
    (fun a => (a, v.note (Leak := Unit) own (.reveal j) a)) <$> call (RG := UQ.Ans Unit) (.reveal j) := rfl
theorem seal_step (n ev f) : sealings (M := M₀) (Leak := Unit) mac own ks (.step n ev f) v =
    v.1.fill (Tok.keyed mac (List.ofFn (ks (v.name own (.step n ev f))))) (.step n ev f) >>= fun e =>
      (fun a => (a, v.note (Leak := Unit) own (.step n e f) a)) <$> call (RG := UQ.Ans Unit) (.step n e f) := rfl
end

/-! ### The adversary -/

def reply (ev : machine.Event) : Reply := { ev, fault := none, broken := none, jitter := 0 }
def go (h : ℕ) (ev : machine.Event := .Flag true) : Swap lists := .ask (.go h (reply ev))
/-- A refill, until its token is stored. The issuer answers `resp x`. -/
def fill (n h : ℕ) (x : Byte) : List (Swap lists) :=
  [.ask (.make n h 1#u8 (vec [])), .ask (.start h (sl [0#8]) 0), go h, go h (.Bytes (vec file₀ file_len)), go h, go h, go h, go h, go h,
    go h (.Bytes (vec [])), go h, go h, go h, go h (.Reply 200#u16 (vec (media 0)) (vec (resp x) (by simp [resp]))), go h, go h, go h]
def moves : List (Swap lists) := [.ask (.setup 0 C 0), .ask (.setup 1 C 0), .ask (.ask (.inl 43200))] ++ fill 0 1 0 ++ fill 1 2 1 ++
  [.ask (.ask (.inl 129600)), .visits 0 1 1, .ask (.make 0 3 0#u8 (vec [111#8])), .ask (.start 3 (sl field) 0), go 3]

/-- The step shows a token with the answer that the second client was given. -/
noncomputable def marked' (o : Option (Option Out)) : Bool := open _root_.Classical in
  decide (∃ t : Token, t.WF ∧ t.kind = 0x5303 ∧ o = some (some (.header (headerOf t []))) ∧ t.auth = resp 1)

noncomputable def script : List (Swap lists) → M₀.Adv (Swap lists) (Swap.Ans lists) Bool
  | [] => marked' <$> call (RG := Swap.Ans lists) (go 3)
  | q :: qs => call q >>= fun _ => script qs

/-- The moves from number `n` on end with the right guess. -/
def Top (b : Bool) (n : ℕ) (z : Veils) (w : Hall lists) : Ind.Sides → Low → Prop :=
  Mid mac keys (wrap (hall feed lim 600 86400 fine) (wrap (veil lists 600 86400 b) (script (moves.drop n)) z) w) (fun o _ _ => o.1.1 = b) ⟨⟩

theorem top_cons (b n q z w t s) (e : moves.drop n = q :: moves.drop (n + 1)) (h : Mid mac keys (wrap (hall feed lim 600 86400 fine)
    (veil lists 600 86400 b q z) w) (fun o => Top mac keys b (n + 1) o.1.2 o.2) ⟨⟩ t s) : Top mac keys b n z w t s := by
  rw [Top, e]; simpa only [Top, script, bind_seq, wrap_seq, wrap_call, mid_seq] using h

theorem top_nil (b n z w t s) (e : moves.drop n = []) (h : Mid mac keys (wrap (hall feed lim 600 86400 fine) (veil lists 600 86400 b (go 3) z) w)
    (fun o _ _ => marked' o.1.1 = b) ⟨⟩ t s) : Top mac keys b n z w t s := by
  rw [Top, e, script]
  erw [wrap_map, map_seq, mid_seq]; exact h

theorem drive_some {M : Model Empty NoR} (n i br now f a) : Desk.drive (M := M) n i br now (f + 1) (some a) = if inward a then
    send n (.step true i failed (if br = some (16 - f) ∧ Engine.draws a then some false else none) now) >>= Desk.drive n i br now f
    else pure (some a) := rfl

theorem read₀ : Visits.reading 43200 0 0 = 43200#u64 ∧ Visits.reading 129600 0 0 = 129600#u64 := by decide +kernel

def token (ν : Bytes) (x : Byte) : Token := ⟨0x5303, ν, dg, sha256 e₀.key, resp x⟩

attribute [local irreducible] sha256 in
theorem shown {ν : Bytes} (h : ν.length = 32) (x) : marked' (some (some (.header (bytesV ((toVec (Cred.header
    ⟨inp c₀ plan e₀ ν, resp x, [], 172800⟩)).getD (.new _)).val)))) = decide (x = 1) := by
  have w : (token ν x).WF := ⟨by simp [token], h, length_sha256 _, length_sha256 _, length_resp _⟩
  have e : Cred.header ⟨inp c₀ plan e₀ ν, resp x, [], 172800⟩ = headerOf (token ν x) [] := rfl
  have l : (headerOf (token ν x) []).length < 2 ^ 32 := by
    have := b64_length_le (token ν x).enc
    simp [headerOf, extText, ascii, w.length_enc] at this ⊢; omega
  rw [e, show (toVec _).getD (.new _) = vz (headerOf (token ν x) []) from rfl, vz_val l, marked']
  classical
  refine decide_eq_decide.2 ⟨?_, fun z => ⟨_, w, rfl, rfl, z ▸ rfl⟩⟩
  rintro ⟨t, ht, hk, e1, e2⟩
  have := (headerOf_inj w rfl (.inl rfl) ht (by rw [hk]; rfl) (.inl rfl) (Out.header.inj (Option.some.inj (Option.some.inj e1)))).1
  rw [← this] at e2
  exact (List.cons.inj e2).1

theorem facts₀ : c₀.kind = K ∧ c₀.sealed = false ∧ c₀.failures = 8 ∧ c₀.count = 1 ∧ c₀.form = 0 ∧ K.value = 0x5303 ∧ K.outputs = 1 ∧
    K.tagged = false ∧ plan.op = 1 ∧ plan.now = 43200 ∧ plan.key = some e₀ ∧ plan.ext = [] ∧ plan.digest = dg ∧ plan.url = [117#8] ∧
    plan.till = 172800 ∧ Dir.entryOk e₀ = true ∧ e₀.kind = 0x5303 ∧ e₀.key ≠ [] ∧ e₀.key.length = num(digestBytes + 1) ∧
    Rec.readTimes [] = some [] ∧ file₀.length ≤ maxList ∧ C.failures.val = 8 ∧ C.sealed = false ∧ goal.now = 43200 ∧ goal.cell = 0 ∧
    c₀.cells.length = 1 ∧ Client.tick c₀ 43200 = 1 ∧ lim.stores = 9 ∧ lim.failures = 8 ∧ lim.start = 0 ∧ lim.windows = 100 ∧ lim.skew = 3600 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl, by decide, rfl, rfl,
    file_len.trans (by decide), rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem sizes₀ : (keyUrl c₀ e₀).length < 4294967296 ∧ K.maxPublicKey < 4294967296 ∧ (request c₀ plan e₀ []).length < 4294967296 ∧
    K.response + 3 + 8 < 4294967296 ∧ (Rec.encTimes [43200]).length < 4294967296 ∧ (Rec.encTimes (marked [] 1 0 1)).length < 4294967296 :=
  ⟨show ([98#8] ++ Dir.keyPath hex e₀).length < _ by decide +kernel, by decide,
    by simp [Client.request, facts₀, Request.enc, vecVar, varint, be], by decide, by decide, by decide⟩

attribute [local irreducible] sha256 in
theorem dec_one (v) (ν a : Bytes) (h : v < 10) (h1 : ν.length = 32) (h2 : a.length = num(digestBytes)) :
    decWallet (Wallet.bytes ⟨v, [⟨inp c₀ plan e₀ ν, a, [], 172800⟩]⟩) = some ⟨v, [⟨inp c₀ plan e₀ ν, a, [], 172800⟩]⟩ := by
  rw [decWallet, Wallet.bytes, Rec.readWallet_enc]
  · rfl
  · refine ⟨show v < _ by omega, by simp, fun x hx => ?_⟩
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨⟨show 0x5303 < _ by decide, h1, length_sha256 _, length_sha256 _, h2⟩, by simp [Cred.row], show 172800 < _ by decide⟩
theorem len_one (v) (ν a : Bytes) (h1 : ν.length = 32) (h2 : a.length = num(digestBytes)) :
    (Wallet.bytes ⟨v, [⟨inp c₀ plan e₀ ν, a, [], 172800⟩]⟩).length = num(digestBytes + 118) := by
  simp [Wallet.bytes, Rec.encWallet, encList, Rec.encHeld, vecN, be, Cred.row, Inp.token, inp, Token.enc, Token.input, h1, h2,
    plan, dg, length_sha256]
theorem pick_one (ν : N) (a : A) : Client.pick 0x5303 want [(⟨inp c₀ plan e₀ ν, a, [], 172800⟩ : Cred _ _)] =
    (some ⟨inp c₀ plan e₀ ν, a, [], 172800⟩, []) := by
  rw [Client.pick, if_neg (not_not.2 ⟨rfl, show 129600 < 172800 by decide⟩), if_pos ⟨show 172800 < 259200 by decide, rfl, rfl⟩]; rfl

theorem wide : 1 ≤ Usize.max ∧ 32 ≤ Usize.max ∧ num(digestBytes + 118) ≤ Usize.max := by scalar_tac
theorem of_short (x : Bytes) (h : x.length ≤ num(digestBytes + 118)) : Pub.ofBytes Usize.max (some x) = .bytes x := by
  simp [Pub.ofBytes, Option.filter_some, h.trans wide.2.2]
theorem of_nil : Tok.ofBytes (some []) = .Bytes (vec []) := by simp [Tok.ofBytes, toVec, vec]
theorem c_fine : ConfigOk (cfgV C) ∧ (cfgV C).kind = K := C_view ▸ ⟨c_ok, rfl⟩
theorem admits (p) : feed.Admits p { ev := .Bytes (vec file₀ file_len), fault := none, broken := none, jitter := 0 } := by
  rintro _ ⟨⟩; exact .inr (vec_val ..)

def clock (t : ℕ) : ℕ × lists.H := (t, ())
theorem pass₀ : feed.pass (.inl 43200) (clock 0) = clock 43200 ∧ feed.pass (.inl 129600) (clock 43200) = clock 129600 ∧
    ∀ t, (clock t).1 = t := ⟨rfl, rfl, fun _ => rfl⟩

/-- What visits can show depends on the wallets only. -/
noncomputable def counts (s : ℕ → Ind.Stock) (t c q) := (Shelf.mem 86400 {} { stock := s } none t c).now q
theorem now_eq (u a n t c q) : (Shelf.mem 86400 u a n t c).now q = counts a.stock t c q := rfl

attribute [local irreducible] field chal plan goal want file₀ Client.listed inp c₀ e₀ Client.start sha256 resp media Top Mid Lo Ends seq C Un.back vz uz dg marked' counts Desk.drive in
set_option maxHeartbeats 40000000 in
theorem wins (b) : Top mac keys b 0 {} { now := clock 0 } (fun _ => {}, {}) (({}, []), ([], []), {}, { wallets := fun _ => [] }, {}) := by
  iterate 43
    try (show Top _ _ b 39 _ _ _ _; cases b)
    all_goals
      first | (apply top_cons; case e => rfl) | (apply top_nil; case e => rfl)
      try dsimp only [go, reply]
      repeat first
        | refine (mid_call ..).2 ?_ | refine (lo_call ..).2 ?_
        | simp (maxSteps := 10000000) (dsimp := false) [↓bind_seq, ↓map_seq, pure_seq, ends_pure, ends_coin, ends_seq, wrap_seq, serve_seq, subst_seq, mid_whole, mid_send, mid_seq, mid_pure, lo_seq, lo_pure,
            go, reply, veil, hall, give.eq_def, Desk.answer.eq_def, drive_some, inward, Clerk.plan.eq_def, Clerk.emit.eq_def, passed, Hall.set.eq_def, Hall.store,
            Function.update_apply, put, C_fits, C_roomy, C_admitted, C_view, C_ok, c_ok, Within, read₀, read₀.1 ▸ filed_eq, pass₀, admits, Option.filter_some, Turn, Gate, era, Name.drop, now_eq, 
            Ind.top, relay1.eq_def, Ind.Allowed, Ind.Reads, Ind.Starts, Ind.Late, Ind.ack, Ind.handed, show'.eq_def, seat.eq_def, Ind.guess.eq_def, orNext, hollow, writes, Ind.plain, outer, access,
            Engine.front, Engine.draws, Engine.ended, Engine.asks, Engine.counts, Engine.Timely, Engine.offer, Engine.supply, Engine.Stale, Engine.Host.saw,
            short₀, hon, alone, seal_new, seal_start, seal_step, seal_reveal, Shown.fill, View.note, Shown.note, Gate.keeper, Gate.answer, Un.trans, Pub.plain, performB, Action.bytes,
            Scheme.clients, Whole.free, Pub.enter.eq_def, Action.ends, seeB, Pub.redact,
            sl_val, vec_val, vec_len, deref_val, vz_val, fill_eq, show_eq, listed_eq, eventV, errV, BEvent.typed, BEvent.wallet, BEvent.plain, BEvent.nonces, Event.map,
            of_nil, ofBytes_view, of_short, wide, sizes₀, facts₀, length_resp, show bytesV [] = [] from rfl, dec_nil, dec_empty, len_empty, dec_one, len_one, chunks_one,
            Client.step, orStop, orRefund, Event.toWallet, Event.toFlag, Event.toBytes, Client.top, pick_one, Client.others, maxHeld,
            needKey, haveKey, Event.toTimes, keyGet, recent, inputs, blinded, responses, signed, refund, Client.finish, add, maxRecord,
            back_read0, back_list, back_swap0, back_read1, back_read2, back_read3, back_swap1, back_swap2, back_random, back_blind, back_header, back_swap3,
            back_get, back_validate, Wh.Toy.back_post, back_finalize, -List.ofFn_succ]
        | intro _
  all_goals exact shown (List.length_ofFn ..) _

theorem veil_cost (b q z) : (veil (M := M₀) lists 600 86400 b q z).Cost (Sum.elim (fun _ => 0) cost) 18 := by
  have c (q : Query lists) : (call (M := M₀) (RG := Query.Ans) q).Cost (Sum.elim (fun _ => 0) cost) (cost q) :=
    Comp.Cost.ask (w := Sum.elim (fun _ => 0) cost) (.inr q)
  rcases q with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [veil] <;> repeat' first
    | exact .pure .. | exact ((c _).mono (by simp [cost])).map _
    | exact Comp.Cost.bind' (n := 0) (m := 0) (c _) (fun _ => Comp.Cost.bind' (n := 0) (m := 0) (c _) (fun _ => .pure ..) le_rfl) (by decide) | split

theorem script_cost (l) : Calls (script l) (fun _ => 18) (18 * (l.length + 1)) := by
  induction l with
  | nil => exact (Comp.Cost.ask (w := Sum.elim (fun _ => 0) fun _ => 18) (.inr _)).map _
  | cons q l ih => exact Comp.Cost.bind' (Comp.Cost.ask (w := Sum.elim (fun _ => 0) fun _ => 18) (.inr q)) (fun _ => ih) (by simp; omega)

theorem desk_played [sylvanite_core.Hasher] (A : Game M₀ lists Bool) (c : Calls A cost 800) : deskBy feed lim 600 86400 K fine echoI 3#u8 A =
    played lim 300 (fun _ => True) K echoI 3#u8 (coarse feed lim 600 86400 fine A) :=
  congrArg (keying lim) (funext fun s => by rw [@plays _ _ M₀ _ _ _ _ _ _ _ feed lim 600 86400 K fine echoI 3#u8 _ s A 800 c (by decide)]; congr 3)

/-- The hypotheses of the claim hold, and the issuer learns with certainty whether the clients were exchanged. -/
theorem echo_linked_desk {O} [Hashing O] : (lim.skew = 3600 ∧ Consistent feed 600 86400 K fine 604800 0) ∧ ∀ b,
    Calls (exchanged lists 600 86400 b (script moves)) cost 800 ∧
    deskBy feed lim 600 86400 K fine echoI 3#u8 (exchanged lists 600 86400 b (script moves)) = PMF.pure b :=
  ⟨⟨rfl, Weak.consistent⟩, fun b => by
    have c : Calls (exchanged lists 600 86400 b (script moves)) cost 800 :=
      ((Tok.cost_wrap (veil_cost b) (script_cost moves) _).map _).mono (by decide)
    refine ⟨c, ?_⟩
    rw [desk_played _ c, isHosted (Leak := Unit), Engine.joins (S := echo) (H := fun q => q.elim) (mac := fun k m => pure (macWith O k m)) (short := short₀)
      (fun q => q.elim) ⟨echoRuns⟩ (fun _ _ _ _ => ⟨_, rfl, rfl⟩) (fun _ _ => rfl) (by decide), Whole.game, rust_eq_plain refined]
    refine run_leaves ?_
    simp only [toModel, armed, Gate.kept, Engine.fronted, topped, coarse, exchanged, wrap_bind, wrap_map, wrap_coin, serve_bind, serve_map, serve_coin,
      leaves_map, leaves_bind, leaves_coin]
    exact fun keys => wins _ keys b⟩

end Sylvanite.Tok.Desk.Run
