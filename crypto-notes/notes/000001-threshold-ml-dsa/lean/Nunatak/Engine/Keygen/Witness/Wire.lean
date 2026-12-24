import Nunatak.Engine.Keygen.Proof.Wire.Accept
import Nunatak.Engine.Keygen.Proof.Control
/-! # Witnesses for the links as bytes

A code exists for every field. In the byte game, an adversary that plays the corrupt party as the protocol says and carries all
bytes unchanged sees the three shares agree, but for the failures of ML-KEM (`BytesComplete`). And as a control, if the MAC
ignores what it reads, then with fixed answers on one link a network that knows a body changes its bytes into those of any
other due body, and `unwrap` takes them. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire.Witness
open Classical Function Common Nunatak.Protocol Honest
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ}

/-! ## A code -/

/-- A body as a value of a finite type. -/
abbrev Packed (G : FieldQ) := Fin 10 × Dealt × Levels G × (Fin 6 → Str64) × Str64 × ModPair × Final G × Rho ×
  (Vec 6 Fq ⊕ Str32) × Str64
/-- Each field of a body at its place, and zeros elsewhere. -/
def pack : Body G → Packed G
  | .dealt o lv => (0, o, lv, 0, 0, 0, 0, 0, .inr 0, 0)
  | .digests g => (1, 0, 0, g, 0, 0, 0, 0, .inr 0, 0)
  | .signer δ d lv => (2, 0, lv, 0, δ, d, 0, 0, .inr 0, 0)
  | .final f => (3, 0, 0, 0, 0, 0, f, 0, .inr 0, 0)
  | .digestsFinal g f => (4, 0, 0, g, 0, 0, f, 0, .inr 0, 0)
  | .signerFinal δ d lv f => (5, 0, lv, 0, δ, d, f, 0, .inr 0, 0)
  | .rho x => (6, 0, 0, 0, 0, 0, 0, x, .inr 0, 0)
  | .rhoT x y => (7, 0, 0, 0, 0, 0, 0, x, y, 0)
  | .t y => (8, 0, 0, 0, 0, 0, 0, 0, y, 0)
  | .echo e s => (9, 0, 0, 0, e, 0, 0, 0, .inr 0, s)
theorem pack_inj : Injective (pack (G := G)) := by
  intro b b' e
  cases b <;> cases b' <;> simp only [pack, Prod.mk.injEq, Fin.reduceEq, false_and, true_and, and_true] at e <;> simp [e]
theorem into_bytes (α : Type) [Fintype α] : ∃ N, Nonempty (α ↪ (Fin N → Fin 256)) :=
  ⟨Fintype.card α, Embedding.nonempty_of_card_le (by simpa using (Nat.lt_pow_self (by norm_num : 1 < 256)).le)⟩
/-- **A code exists**, for every field of the proofs. -/
theorem code_exists (G : FieldQ) : ∃ L, Nonempty (Code G L) := by
  obtain ⟨N, ⟨e⟩⟩ := into_bytes (Packed G)
  obtain ⟨d⟩ : Nonempty (Str64 ↪ (Fin 64 → Fin 256)) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      show 256 = 2 ^ 8 from rfl, ← pow_mul])
  let enc : Body G → Bytes := fun b => List.ofFn (e (pack b))
  refine ⟨N, ⟨⟨enc, fun _ _ _ _ x => if h : ∃ b, enc b = x then some h.choose else none, fun _ _ _ _ => N,
    fun g => List.ofFn (d g), fun g g' h => d.injective (List.ofFn_injective h), by simp, fun _ _ _ _ => le_rfl,
    fun _ _ _ _ b _ => ⟨by simp [enc], ?_⟩⟩⟩⟩
  have h : ∃ b', enc b' = enc b := ⟨b, rfl⟩
  exact (dif_pos h).trans (congrArg some (pack_inj (e.injective (List.ofFn_injective h.choose_spec))))

/-! ## The two ends of a link, with fixed functions -/

variable (C : Code G L) (nm : Str64 → Bytes → Str64)
/-- The bytes that carry `m` with the tag `t`, under the answers `a`. -/
def carry (a : (x : LCall G) → x.Reply L) (sid : Str64) (m : Bytes) (t : Tag) : Bytes :=
  addPad m (a (.pad (nm sid (List.ofFn t)))) ++ List.ofFn t
theorem unwrap_carry (a : (x : LCall G) → x.Reply L) {ρ : Roles} {r : ℕ} {j i : Party} (sid : Str64) {b : Body G}
    (due : Due ρ r j i b) (t : Tag) {hd : Heads} (hh : a (.heads b) = some hd) :
    result a (unwrap (κ := κ) C nm ρ sid r j i (carry nm a sid (C.enc b) t)) =
      some (if a (.tag (C.heads hd ++ C.enc b)) = t then some (.body hd b) else none) := by
  obtain ⟨l, dec⟩ := C.reads _ _ _ _ _ due
  have nL : (C.enc b).length ≤ L := l ▸ C.len_le ..
  have l' : (addPad (C.enc b) (a (.pad (nm sid (List.ofFn t))))).length = C.len ρ r j i := (length_addPad nL _).trans l
  unfold unwrap carry
  dsimp only
  rw [if_pos (by simp [l']), List.take_left' l', List.drop_left' l']
  simp only [result_seq, call, result, Option.bind_some, addPad_addPad nL, dec, hh, List.ofFn_inj]
  rw [addPad_addPad nL]; rfl
/-- The network's change: the sum of two plain bodies, added to the bytes. -/
def change (x m m' : Bytes) : Bytes := List.zipWith (· ^^^ ·) x (List.zipWith (· ^^^ ·) m m' ++ List.replicate 32 0)
theorem change_carry (a : (x : LCall G) → x.Reply L) (sid : Str64) {m m' : Bytes} (t : Tag) (h : m'.length = m.length)
    (fit : m.length ≤ L) : change (carry nm a sid m t) m m' = carry nm a sid m' t := by
  refine List.ext_getElem (by simp [change, carry, addPad, h, fit]) fun i h1 h2 => Fin.ext ?_
  simp only [change, carry, addPad, List.getElem_zipWith, List.getElem_append, List.length_zipWith, h, min_self,
    List.length_ofFn, min_eq_left fit, Engine.Wire.xor_val]
  split
  · simp only [List.getElem_zipWith, Engine.Wire.xor_val]
    rw [Nat.xor_comm (m[i]).val, Nat.xor_assoc, Nat.xor_xor_cancel_left, Nat.xor_comm]
  · rw [List.getElem_replicate]; simp
/-- **The control.** If the MAC is one constant, the changed bytes of one due body pass as any other due body. -/
theorem forged (a : (x : LCall G) → x.Reply L) (t : Tag) (const : ∀ y, a (.tag y) = t) {ρ : Roles} {r : ℕ} {j i : Party}
    (sid : Str64) {b b' : Body G} (due : Due ρ r j i b) (due' : Due ρ r j i b') (hd : Heads) {hd' : Heads}
    (hh : a (.heads b') = some hd') : result a (wrap C nm sid hd b >>= fun x =>
      unwrap (κ := κ) C nm ρ sid r j i (change x (C.enc b) (C.enc b'))) = some (some (.body hd' b')) := by
  have wr : result a (wrap C nm sid hd b) = some (carry nm a sid (C.enc b) (a (.tag (C.heads hd ++ C.enc b)))) := rfl
  rw [result_seq, wr, Option.bind_some, change_carry nm a sid _ ((C.reads _ _ _ _ _ due').1.trans (C.reads _ _ _ _ _ due).1.symm)
    ((C.reads _ _ _ _ _ due).1 ▸ C.len_le ..), unwrap_carry C nm a sid due' _ hh, const, const, if_pos rfl]

/-! ## An adversary that follows the protocol and carries all bytes -/

section Control
variable (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)
/-- A program of an adversary of the byte game. -/
abbrev Below (G : FieldQ) (κ : Kem) (Yb : Type) := Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply)
/-- The messages of a round as they travel, by sender and receiver. -/
abbrev Travel (G : FieldQ) (κ : Kem) := Party → Party → Option (Msg G κ ⊕ Bytes)
/-- The answers to the corrupt party's calls when it follows the protocol with the coins `coins`. -/
def own (coins : Party → κ.Coins) : (x : PCall G κ) → Below G κ Yb x.Reply
  | .oracle x => call (R := Two Call.Reply Ask.Reply) (.inl x)
  | .derive _ ss s => pure (F ss (.inr s)).2.pair
  | .seed _ k s => pure (F k (.inr s)).2
  | .keypair j => pure (κ.keygen (coins j)).1
  | .encaps j ek => pure (κ.encaps ek (coins j))
  | .decaps j ct => pure (κ.decaps (κ.keygen (coins j)).2 ct)
/-- The answers to the corrupt party, in the state `st`, on its link with `j`, for the message of round `rd` sent by `v`. -/
def ownLink (coins : Party → κ.Coins) (st : PState G κ) (rd : ℕ) (j v : Party) : (x : LCall G) → Below G κ Yb (x.Reply L)
  | .tag y => pure (Mac ((F (st.keys (third c j)) (.inr st.sid)).1.2.1 (place rd v)) y)
  | .pad x => pure ((F (st.keys (third c j)) (.inr x)).1.2.2 (place rd v))
  | .heads b => (headsFrom (st.keep rd j b) rd j).run.via (own F coins)
/-- One round of the control in run 0: it gives each honest party what the others sent it last, unwraps what they sent the
corrupt party, steps that party and wraps its messages. -/
def controlRound (coins : Party → κ.Coins) (s : PState G κ × Travel G κ) : Below G κ Yb (PState G κ × Travel G κ) := do
  let (st, z) := s
  let give (i : Party) := call (R := Two Call.Reply Ask.Reply)
    (.inr (.deliver 0 i ((z c i).bind Sum.getLeft?) true fun j => (z j i).bind Sum.getRight?))
  let take (j : Party) : Below G κ Yb (Option (Option (Msg G κ))) :=
    if st.stage ≤ 2 then pure (some ((z j c).bind Sum.getLeft?)) else
    (arrive C nm st.roles st.sid (st.stage - 1) j c ((z j c).bind Sum.getRight?)).via (ownLink Mac F c coins st (st.stage - 1) j j)
  let o₁ ← give (c + 1)
  let o₂ ← give (c + 2)
  let a ← take (c + 1)
  let b ← take (c + 2)
  let y ← (a.bind fun a => b.map (pairUp (c + 1) c a)).elim (pure none) fun ib =>
    (st.step (fun _ => none) expandA ib).run.via (own F coins)
  let (st', mine) ← y.elim (pure (st.stop, fun _ => none)) fun x => do
    let put (j : Party) := (travel C nm x.2.sid (x.1 j)).via (ownLink Mac F c coins x.2 st.stage j c)
    pure (x.2, pairUp (c + 1) c (← put (c + 1)) (← put (c + 2)))
  pure (st', fun i => if i = c then mine else ((if i = c + 1 then o₁ else o₂).getD fun _ => none))
/-- The control after its draws and the start of the run. -/
def rounds (roles : Roles) (fresh : Str32) (coins : Party → κ.Coins) : Below G κ Yb Prop := do
  let fin ← (List.range 10).foldlM (fun s _ => controlRound C nm Mac F c expandA coins s)
    ((PState.init c roles fresh : PState G κ), fun _ _ => none)
  let s₁ ← call (R := Two Call.Reply Ask.Reply) (.inr (.share 0 (c + 1)))
  let s₂ ← call (R := Two Call.Reply Ask.Reply) (.inr (.share 0 (c + 2)))
  pure (AgreeShares expandA fun i => if i = c then fin.1.kept else if i = c + 1 then s₁ else s₂)
/-- **The control**: it starts one run, plays the corrupt party as the protocol says, carries all bytes unchanged, reads the
honest parties' shares and guesses that the three shares agree. -/
def control (roles : Roles) : Below G κ Yb Prop := do
  let fresh ← sample (unif Str32)
  let coins ← sample (unif (Party → κ.Coins))
  call (R := Two Call.Reply Ask.Reply) (.inr (.start roles))
  rounds C nm Mac F c expandA roles fresh coins
end Control
/-- **The byte game can be played to its end.** For every code, name of pads, MAC and function `F`, the control's guess holds
but with a chance of three times ML-KEM's rate of failure. -/
def BytesComplete : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yb × Link L) × KRec G) (expandA : Rho → Mat) (c : Party) (roles : Roles),
    1 - 3 * κ.fails ≤ realPr C nm Mac F c expandA (control (κ := κ) C nm Mac F c expandA roles)

open Keygen.Control
variable (Mac : Str32 → Bytes → Tag) (w : Setup G κ (Yb × Link L))
/-- The answers to party `i` on its link with `j` in the honest run. -/
def ends (i : Party) (st : PState G κ) (rd : ℕ) (j v : Party) : (x : LCall G) → x.Reply L
  | .tag y => Mac ((w.F (st.keys (third i j)) (.inr st.sid)).1.2.1 (place rd v)) y
  | .pad x => (w.F (st.keys (third i j)) (.inr x)).1.2.2 (place rd v)
  | .heads b => ev (w.ans i) (headsFrom (st.keep rd j b) rd j)
/-- A message of round `rd` from `i` to `j` as it travels. -/
def wired (i : Party) (st : PState G κ) (rd : ℕ) (j : Party) : Option (Msg G κ) → Option (Msg G κ ⊕ Bytes)
  | some (.body hd b) => some (.inr (carry nm (ends Mac w i st rd j i) st.sid (C.enc b)
      (ends Mac w i st rd j i (.tag (C.heads hd ++ C.enc b)))))
  | o => o.map .inl
/-- The messages are broadcasts, or those of the honest run from round 2 on. -/
def Ready (n : ℕ) (s : Stand G κ) : Prop := (n ≤ 2 → ∀ i j, bodyOf (s.2 i j) = none) ∧ (3 ≤ n → w.Phase (n - 1) s)
/-- From `s`, after `r` rounds, `n` more rounds lead to states that agree on a key. -/
def Leads : ℕ → ℕ → Stand G κ → Prop
  | 0, _, s => Agree w.expandA s.1
  | n + 1, r, s => (∀ i, s.2 i i = none) ∧ Ready w r s ∧ ∃ s', Steps w s s' ∧ Fine w (r + 1) s' ∧ Leads n (r + 1) s'
variable {C nm Mac w}
theorem leads (hg : w.Good) : Leads w 10 0 (start w) := by
  choose st₀ e₀ me₀ roles₀ stage₀ heard₀ using w.round₀
  have f₀ : Steps w (start w) (st₀, w.first) := e₀
  choose st₁ e₁ me₁ roles₁ stage₁ heard₁ heard₁' using fun i => w.round₁ (me₀ i) (roles₀ i) (heard₀ i)
  have f₁ : Steps w (st₀, w.first) (st₁, w.second) := fun i => by rw [PState.step, stage₀]; exact e₁ i
  obtain ⟨s₂, f₂, p₂⟩ := phase_of (w := w) (r := 2) (s := (st₁, w.second)) fun i => by
    obtain ⟨b, rfl⟩ := w.roles.surjective i
    rw [PState.step, stage₁, Equiv.symm_apply_apply]
    exact w.round₂ hg (me₁ _) (roles₁ _) (heard₁ _) (heard₁' _)
  obtain ⟨s₃, f₃, p₃⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₃) p₂
  obtain ⟨s₄, f₄, p₄⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₄) p₃
  obtain ⟨s₅, f₅, p₅⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₅) p₄
  obtain ⟨s₆, f₆, p₆⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₆) p₅
  obtain ⟨s₇, f₇, p₇⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₇) p₆
  obtain ⟨s₈, f₈, p₈⟩ := advance (fun i b st k e => by rw [PState.step, e]; exact k.round₈) p₇
  choose out st₉ e₉ kept using fun i => (p₈.1 i).1.last (i := i)
  have f₉ : Steps w s₈ (st₉, out) := fun i => by rw [PState.step, (p₈.1 i).2, p₈.2]; exact e₉ i
  have g₀ := fine_start.next f₀ (by omega)
  have g₁ := g₀.next f₁ (by omega)
  have g₂ := g₁.next f₂ fun _ i => (p₂.1 i).1.sid
  have g₃ := g₂.next f₃ (by omega)
  have g₄ := g₃.next f₄ (by omega)
  have g₅ := g₄.next f₅ (by omega)
  have g₆ := g₅.next f₆ (by omega)
  have g₇ := g₆.next f₇ (by omega)
  have g₈ := g₇.next f₈ (by omega)
  have late {r : ℕ} {s : Stand G κ} (p : w.Phase (r + 2) s) : Ready w (r + 3) s := ⟨fun _ => by omega, fun _ => p⟩
  exact ⟨fun _ => rfl, ⟨fun _ _ _ => rfl, fun _ => by omega⟩, _, f₀, g₀,
    fun _ => if_pos rfl, ⟨fun _ i j => by dsimp only [Setup.first]; split <;> rfl, fun _ => by omega⟩, _, f₁, g₁,
    fun _ => if_pos rfl, ⟨fun _ i j => by dsimp only [Setup.second]; split <;> rfl, fun _ => by omega⟩, _, f₂, g₂,
    phase_self p₂, late p₂, _, f₃, g₃, phase_self p₃, late p₃, _, f₄, g₄, phase_self p₄, late p₄, _, f₅, g₅,
    phase_self p₅, late p₅, _, f₆, g₆, phase_self p₆, late p₆, _, f₇, g₇, phase_self p₇, late p₇, _, f₈, g₈,
    phase_self p₈, late p₈, _, f₉, g₈.next f₉ (by omega), Setup.agree fun i => by simpa using kept i⟩
theorem body_due {r : ℕ} {a b : Role} {x : Body G} (h : w.body r a b = some x) : Due w.roles r (w.roles a) (w.roles b) x := by
  refine ⟨?_, Setup.body_fit h⟩
  have ne : w.roles a ≠ w.roles b := w.roles.injective.ne (Setup.body_ne h)
  have t : (w.tOpen (w.roles a) (w.roles b)).isLeft = decide (w.roles a = w.roles b + 1) := by
    unfold Setup.tOpen; split <;> simp [*]
  unfold Setup.body at h
  split_ifs at h <;> cases h <;> simp_all [due, Body.kind]
  all_goals first | exact decide_eq_decide.2 Iff.rfl | (fin_cases b <;> simp_all)
theorem result_travel (i : Party) (st : PState G κ) (rd : ℕ) (j : Party) (o : Option (Msg G κ)) :
    result (ends Mac w i st rd j i) (travel C nm st.sid o) = some (wired C nm Mac w i st rd j o) := by
  rcases o with _ | _ | _ | _ <;> rfl
theorem wired_left {i j : Party} {st : PState G κ} {rd : ℕ} {o : Option (Msg G κ)} (h : bodyOf o = none) :
    (wired C nm Mac w i st rd j o).bind Sum.getLeft? = o := by
  rcases o with _ | _ | _ | _ <;> first | rfl | cases h
/-- The bytes of a message of the honest run give that message at the other end. -/
theorem result_arrive {rd : ℕ} {s : Stand G κ} (p : w.Phase rd s) {i j : Party} (ne : j ≠ i) :
    result (ends Mac w i (s.1 i) rd j j) (arrive C nm (s.1 i).roles (s.1 i).sid rd j i
      ((wired C nm Mac w j (s.1 j) rd i (s.2 j i)).bind Sum.getRight?)) = some (some (s.2 j i)) := by
  obtain ⟨a, rfl⟩ := w.roles.surjective j
  obtain ⟨b, rfl⟩ := w.roles.surjective i
  have kj := (p.1 (w.roles a)).1
  have ki := (p.1 (w.roles b)).1
  simp only [p.2, Setup.out, Setup.msg, Equiv.symm_apply_apply] at kj ki ⊢
  rcases e : w.body rd a b with _ | x
  · rfl
  obtain ⟨hd, h₁, h₂, -⟩ := take_heads (ok_of_ev (ki.take (i := w.roles b) e))
  obtain rfl : w.heads rd a b = hd := by simpa [Setup.inbox, Setup.msg, e] using h₁
  have th : ∀ x y : Party, x ≠ y → third x y = third y x ∧ third x y ≠ x ∧ third x y ≠ y := by decide
  have key : (s.1 (w.roles a)).keys (third (w.roles a) (w.roles b)) = (s.1 (w.roles b)).keys (third (w.roles b) (w.roles a)) := by
    rw [kj.keys _ (th _ _ ne).2.1, ki.keys _ (th _ _ ne.symm).2.1, (th _ _ ne).1]
  have := unwrap_carry (κ := κ) C nm (ends Mac w (w.roles b) (s.1 (w.roles b)) rd (w.roles a) (w.roles a)) w.sid (body_due e)
    (ends Mac w (w.roles b) (s.1 (w.roles b)) rd (w.roles a) (w.roles a) (.tag (C.heads (w.heads rd a b) ++ C.enc x)))
    ((Calm.headsFrom ..).ok.1 h₂)
  rw [if_pos rfl] at this
  simp only [Option.map_some, wired, Option.bind_some, Sum.getRight?_inr, arrive, result_map, carry, ends, key, ki.sid, kj.sid,
    ki.roles] at this ⊢
  rw [this]; rfl

variable [Fintype Yb] [Nonempty Yb] {X α : Type} {RX : X → Type} {c : Party} {g : (x : Call G κ ⊕ X) → Two Call.Reply RX x}
theorem result_link (hg : ∀ x, g (.inl x) = w.g x) {r : Run G κ (Yb × Link L)} {i : Party} (hc : r.coins i = w.coins i) (rd : ℕ)
    (j v : Party) (q : LProg G L α) (T : Tables G (Yb × Link L)) :
    result g (q.serve (linkHost Mac w.F c (.real : Mode G κ _ X RX) .byRecord r i rd j v) T) =
      (result (ends Mac w i (r.party i) rd j v) q).map (·, T) := by
  refine result_serve g _ _ T (fun x => ?_) q
  rcases x with y | y | b
  iterate 2 simp only [linkHost, ite_self, linkAt]; split <;> rfl
  exact (result_serve g _ _ T (fun x => result_answer hg r i hc x T) _).trans (by rw [(Calm.headsFrom ..).result]; rfl)
theorem result_deliver (hg : ∀ x, g (.inl x) = w.g x) {r : Run G κ (Yb × Link L)} {i : Party} (hi : i ≠ c)
    (hc : r.coins i = w.coins i) (hd : ¬ (r.party i).done) {bad : Option (Msg G κ)} {xs : Party → Option Bytes}
    {ib out : Outbox G κ} {st : PState G κ}
    (hr : result g (receive C nm Mac w.F c (.real : Mode G κ _ X RX) .byRecord r i bad true xs) = some (some ib, r))
    (e : ev (w.ans i) ((r.party i).step (fun _ => none) w.expandA ib) = some (out, st)) :
    result g (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) (fun _ => .byRecord)
      (.inr (.deliver 0 i bad true xs)) [r]) = some (some (pairUp c i (wired C nm Mac w i st (r.party i).stage c (out c))
        (wired C nm Mac w i st (r.party i).stage (third i c) (out (third i c)))),
        [r.after i (r.party i).stage (some (out, st))]) := by
  have hc' : (r.after i (r.party i).stage (some (out, st))).coins i = w.coins i := hc
  have mine : (r.after i (r.party i).stage (some (out, st))).party i = st := update_self ..
  simp only [host, List.getElem?_cons_zero, hi, hd, or_self, if_false, deliver, runStep, send, result_seq, result_map, hr,
    Option.bind_some, Option.elim_some, result_serve g _ _ _ (fun x => result_answer hg r i hc x r.tables),
    Control.result_of_ev e, Option.map_some, result_link hg hc', mine, result_travel]
  rfl
theorem result_receive (hg : ∀ x, g (.inl x) = w.g x) {n : ℕ} {s : Stand G κ} {r : Run G κ (Yb × Link L)} {i : Party}
    (hi : i ≠ c) (hc : r.coins i = w.coins i) (rd : Ready w n s) (hself : s.2 i i = none) (hp : r.party i = s.1 i)
    (hst : (s.1 i).stage = n) (hsid : 3 ≤ n → (r.party i).sid = (r.party (third i c)).sid)
    (hsent : (if 1 ≤ n then r.sent (n - 1) (third i c) i else none) = s.2 (third i c) i) {z : Travel G κ}
    (hz : ∀ j, j ≠ i → z j i = wired C nm Mac w j (s.1 j) (n - 1) i (s.2 j i)) :
    result g (receive C nm Mac w.F c (.real : Mode G κ _ X RX) .byRecord r i ((z c i).bind Sum.getLeft?) true
      fun j => (z j i).bind Sum.getRight?) = some (some fun j => s.2 j i, r) := by
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  unfold receive
  dsimp only
  rw [hp, hst]
  split
  · rename_i l
    rw [hz c hi.symm, wired_left (rd.1 l c i), inbox_eq hi hself (by rw [hp, hst]) hsid hsent]; rfl
  rename_i l
  simp only [result_seq, result_link hg hc, hp, hz c hi.symm, hz _ n₂, result_arrive (rd.2 (by omega)) hi.symm,
    result_arrive (rd.2 (by omega)) n₂, Option.map_some, Option.bind_some]
  refine congrArg (fun o => some (some o, r)) (funext fun j => ?_)
  unfold pairUp
  split_ifs with a b
  exacts [a ▸ rfl, b ▸ rfl, by rw [by_contra fun x => b (peer_of i j c hi a x), hself]]
theorem result_own (hg : ∀ x, g (.inl x) = w.g x) (s : List (Run G κ (Yb × Link L))) (p : Prog (PCall G κ) PCall.Reply α) :
    result g ((p.via (own w.F (w.coins c))).serve (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX))
      fun _ => .byRecord) s) = (result (w.ans c) p).map (·, s) := by
  rw [serve_via]
  refine result_serve g _ _ s (fun x => ?_) p
  cases x with
  | oracle x => exact congrArg (fun y => some (y, s)) (hg x)
  | _ => rfl
theorem result_ownLink (hg : ∀ x, g (.inl x) = w.g x) (s : List (Run G κ (Yb × Link L))) (st : PState G κ) (rd : ℕ) (j v : Party)
    (q : LProg G L α) : result g ((q.via (ownLink Mac w.F c (w.coins c) st rd j v)).serve (host C nm Mac w.F c w.expandA
      (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) s) = (result (ends Mac w c st rd j v) q).map (·, s) := by
  rw [serve_via]
  refine result_serve g _ _ s (fun x => ?_) q
  rcases x with y | y | b
  exacts [rfl, rfl, (result_own hg s _).trans (by rw [(Calm.headsFrom ..).result]; rfl)]
variable (C nm Mac w c) in
/-- The host's run and the control's state stand at `s` after `n` rounds. -/
structure At (n : ℕ) (s : Stand G κ) (r : Run G κ (Yb × Link L)) (cs : PState G κ × Travel G κ) : Prop where
  coins : ∀ i, i ≠ c → r.coins i = w.coins i
  party : ∀ i, i ≠ c → r.party i = s.1 i
  sent : ∀ i, i ≠ c → ∀ j, (if 1 ≤ n then r.sent (n - 1) i j else none) = s.2 i j
  own : cs.1 = s.1 c
  wire : ∀ i j, j ≠ i → cs.2 j i = wired C nm Mac w j (s.1 j) (n - 1) i (s.2 j i)
theorem round (hg : ∀ x, g (.inl x) = w.g x) {n : ℕ} (hn : n < 10) {s s' : Stand G κ} {r : Run G κ (Yb × Link L)}
    {cs : PState G κ × Travel G κ} (h : At C nm Mac w c n s r cs) (f : Fine w n s) (hself : ∀ i, s.2 i i = none)
    (rd : Ready w n s) (e : Steps w s s') (f' : Fine w (n + 1) s') :
    ∃ r' cs', result g ((controlRound C nm Mac w.F c w.expandA (w.coins c) cs).serve (host C nm Mac w.F c w.expandA
      (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [r]) = some (cs', [r']) ∧ At C nm Mac w c (n + 1) s' r' cs' := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  obtain ⟨st, z⟩ := cs
  obtain ⟨coins, party, sent, own, wire⟩ := h
  dsimp only at own wire
  subst own
  have nd (i : Party) : ¬ (s.1 i).done := by
    rw [PState.done, (f i).1, (f i).2.1]; simp; omega
  have d1 := result_deliver hg h1 (coins _ h1) (by rw [party _ h1]; exact nd _)
    (result_receive hg h1 (coins _ h1) rd (hself _) (party _ h1) (f _).1
      (fun l => by rw [t1, party _ h1, party _ h2, (f _).2.2 l, (f _).2.2 l]) (by rw [t1]; exact sent _ h2 _) (wire _))
    (by rw [party _ h1]; exact e (c + 1))
  rw [party _ h1, (f _).1, t1] at d1
  set r₁ := r.after (c + 1) n (some (s'.2 (c + 1), s'.1 (c + 1))) with hr₁
  have p1 : r₁.party (c + 1) = s'.1 (c + 1) := update_self ..
  have p2 : r₁.party (c + 2) = s.1 (c + 2) := (update_of_ne h21 _ _).trans (party _ h2)
  have d2 := result_deliver (r := r₁) hg h2 (coins _ h2) (by rw [p2]; exact nd _)
    (result_receive (r := r₁) hg h2 (coins _ h2) rd (hself _) p2 (f _).1
      (fun l => by rw [t2, p1, p2, (f _).2.2 l, (f' _).2.2 (by omega)]) (by
        rw [t2, ← sent _ h1]
        split_ifs with l
        · exact congrFun (congrFun (update_of_ne (by omega) _ _) _) _
        · rfl) (wire _))
    (by rw [p2]; exact e (c + 2))
  rw [p2, (f _).1, t2] at d2
  have take {j : Party} (hj : j ≠ c) (l : List (Run G κ (Yb × Link L))) : result g ((if n ≤ 2 then
      pure (some ((z j c).bind Sum.getLeft?)) else (arrive C nm (s.1 c).roles (s.1 c).sid (n - 1) j c
        ((z j c).bind Sum.getRight?)).via (ownLink Mac w.F c (w.coins c) (s.1 c) (n - 1) j j) : Below G κ Yb _).serve
      (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) l) = some (some (s.2 j c), l) := by
    rw [wire c j hj]
    split
    · rename_i a; rw [wired_left (rd.1 a j c)]; rfl
    · rw [result_ownLink hg, result_arrive (rd.2 (by omega)) hj]; rfl
  have t3 : third c (c + 1) = c + 2 := (by decide : ∀ c : Party, third c (c + 1) = c + 2) c
  have ib : pairUp (c + 1) c (s.2 (c + 1) c) (s.2 (c + 2) c) = fun j => s.2 j c := funext fun j => by
    rcases all j with rfl | rfl | rfl <;> simp [pairUp, t3, *, h1.symm, h2.symm]
  let W (i j : Party) := wired C nm Mac w i (s'.1 i) n j (s'.2 i j)
  refine ⟨r₁.after (c + 2) n (some (s'.2 (c + 2), s'.1 (c + 2))), (s'.1 c, fun i =>
    if i = c then pairUp (c + 1) c (W c (c + 1)) (W c (c + 2)) else
      (if i = c + 1 then some (pairUp c (c + 1) (W (c + 1) c) (W (c + 1) (c + 2)))
        else some (pairUp c (c + 2) (W (c + 2) c) (W (c + 2) (c + 1)))).getD fun _ => none), ?_, coins, fun i hi => ?_,
    fun i hi j => ?_, rfl, fun i j ne => ?_⟩
  · simp only [controlRound, serve_seq, serve_call, result_seq, d1, d2, Option.bind_some, (f c).1, take h1, take h2,
      Option.map_some, ib, Option.elim_some, result_own hg, Control.result_of_ev (e c), result_ownLink hg, result_travel,
      serve_pure]
    rfl
  · rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact (update_of_ne h21.symm _ _).trans p1
    · exact update_self ..
  · rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · simp [hr₁, Run.after, h21.symm]
    · simp [Run.after]
  · rcases all i with rfl | rfl | rfl <;> rcases all j with a | a | a <;> subst a <;>
      first | exact absurd rfl ne | simp [W, pairUp, t1, t2, t3, h1, h2, h21, h21.symm]
theorem rounds_run (hg : ∀ x, g (.inl x) = w.g x) (l : List ℕ) {n : ℕ} (hn : n + l.length = 10) {s : Stand G κ}
    {r : Run G κ (Yb × Link L)} {cs : PState G κ × Travel G κ} (h : At C nm Mac w c n s r cs) (f : Fine w n s)
    (e : Leads w l.length n s) :
    ∃ r' cs' s', result g ((l.foldlM (fun s _ => controlRound C nm Mac w.F c w.expandA (w.coins c) s) cs).serve
      (host C nm Mac w.F c w.expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [r]) = some (cs', [r']) ∧
      At C nm Mac w c 10 s' r' cs' ∧ Agree w.expandA s'.1 := by
  induction l generalizing n s r cs with
  | nil => exact ⟨r, cs, s, rfl, by simpa [show n = 10 from hn] using h, e⟩
  | cons a l ih =>
    obtain ⟨hself, rd, s', e₁, f', e₂⟩ := e
    rw [List.length_cons] at hn
    obtain ⟨r', cs', d, h'⟩ := round hg (by omega) h f hself rd e₁ f'
    rw [List.foldlM_cons, serve_seq, result_seq, d, Option.bind_some]
    exact ih (by omega) h' f' e₂
theorem rounds_win {F : Str32 → Name → (Yb × Link L) × KRec G} {expandA : Rho → Mat} {roles : Roles}
    (g : (x : Call G κ ⊕ X) → Two Call.Reply RX x) (fr : Str32) (co : Party → κ.Coins) (fresh : Party → Str32)
    (coins : Party → Party → κ.Coins) (key : Str32)
    (hg : Setup.Good ⟨F, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩) :
    ∃ (P : Prop) (s : List (Run G κ (Yb × Link L))), result g ((rounds C nm Mac F c expandA roles fr co).serve
      (host C nm Mac F c expandA (fun _ => (.real : Mode G κ _ X RX)) fun _ => .byRecord) [started roles fresh coins key]) =
      some (P, s) ∧ P := by
  set w : Setup G κ (Yb × Link L) := ⟨F, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩ with hw
  have h : At C nm Mac w c 0 (start w) (started roles fresh coins key) (PState.init c roles fr, fun _ _ => none) :=
    ⟨fun i hi => (update_of_ne hi _ _).symm, fun i hi => congrArg (PState.init i roles) (update_of_ne hi _ _).symm,
      fun _ _ _ => rfl, congrArg (PState.init c roles) (update_self c fr fresh).symm, fun _ _ _ => rfl⟩
  obtain ⟨r, cs, s, e, h', ha⟩ := rounds_run (w := w) (g := g) (fun _ => rfl) (List.range 10) rfl h fine_start (leads hg)
  obtain ⟨h1, h2, h21, -, -, all⟩ := Control.parties c
  rw [show w.coins c = co from update_self ..] at e
  have share (i : Party) (hi : i ≠ c) : result g (host C nm Mac F c expandA (fun _ => (.real : Mode G κ _ X RX))
      (fun _ => .byRecord) (.inr (.share 0 i)) [r]) = some ((s.1 i).kept, [r]) := by
    simp only [host, Keygen.host, hi, if_false, List.getElem?_cons_zero, Option.bind_some, h'.party i hi]; rfl
  refine ⟨_, [r], ?_, ha⟩
  simp only [rounds, serve_seq, serve_call, result_seq]
  refine (congrArg (Option.bind · _) e).trans ?_
  simp only [Option.bind_some, share _ h1, share _ h2, serve_pure, h'.own]
  refine congrArg (fun o => some (AgreeShares expandA o, [r])) (funext fun i => ?_)
  rcases all i with rfl | rfl | rfl <;> simp [*]
theorem bytesComplete : BytesComplete := by
  intro G κ Yb _ _ L C nm Mac F expandA c roles
  rw [realPr, chance]
  generalize hk : (fun x : Call G κ ⊕ Empty => _) = k
  have ek (g : (x : Call G κ) → x.Reply) (x : Call G κ ⊕ Empty) :
      fixed g (k x) = .pure (match x with | .inl x => g x | .inr e => e.elim) := by
    subst hk; rcases x with x | ⟨⟨⟩⟩; rfl
  generalize hq : Prog.via k _ = q
  have bad : (Env.random Call.law).law (Not <$> q) True ≤ 3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
    refine le_trans ?_ (mean_bad κ)
    rw [← mean_update c, ← mean_ind_true, Env.law_map, mean_map]
    have e : q = sample (unif Str32) >>= fun fr => sample (unif (Party → κ.Coins)) >>= fun co =>
          sample (unif (Party → Str32)) >>= fun fresh => sample (unif (Party → Party → κ.Coins)) >>= fun coins =>
            sample (unif Str32) >>= fun key => (Prod.fst <$> (rounds C nm Mac F c expandA roles fr co).serve
              (host (X := Empty) (RX := fun e => e.elim) C nm Mac F c expandA (fun _ => .real) fun _ => .byRecord)
                [started roles fresh coins key]).via k := hq.symm
    rw [e, Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fr _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun co _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fresh _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun coins _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun key _ => mean_le _ fun P hP => ind_mono fun hn => ?_
    by_contra hg
    rw [Env.law_random] at hP
    obtain ⟨g, -, hP⟩ := lazy_support _ _ _ hP
    rw [fixed_via g _ k (ek g)] at hP
    obtain ⟨P', s, e, h⟩ := rounds_win (C := C) (nm := nm) (Mac := Mac) (F := F) (c := c) (expandA := expandA) (roles := roles)
      (RX := fun e : Empty => e.elim) (fun x => match x with | .inl x => g x | .inr e => e.elim) fr co fresh coins key
      fun i j hij => not_not.1 fun hne => hg ⟨i, j, hij, hne⟩
    rw [fixed_of_result _ _ (a := P') (by rw [result_map, e]; rfl)] at hP
    exact hn (((PMF.mem_support_pure_iff _ _).1 hP).symm ▸ h)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have h' := (Env.random Call.law).pr_not q
  have : (Env.random Call.law).Pr (Not <$> q) ≤ 3 * κ.fails := h
  linarith

end Nunatak.Engine.Keygen.Wire.Witness
