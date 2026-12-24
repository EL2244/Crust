import Sylvanite.Proof.Impl.Tokens.IndIdealRel
/-! One action, performed for the ideal tokens and by the simulator. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind
open Client (Keys)
variable {Q : Type} {R : Q → Type} {Leak : Type} {H : ∀ q, R q} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {X : S.ClientSim} (k : Kind) {mac : Bytes → Bytes → Comp Q R Bytes}
  {short : Bytes → Comp Q R (Option Bytes)} {r : ℕ∞}

structure Did' (H : ∀ q, R q) (w : World) (N : Tok.Notes) (σ : Notes) (a : Whole) (b : Busy) (o : Obj) (ra : machine.Action)
    (am : Hide.Act) (ev : machine.Event) (fault : Option Bool) (ev' : machine.Event) (w' : World) (o' : Obj)
    (N' : Tok.Notes) (bk : Back X) (e : Ev) (a' : Whole) (b' : Busy) (σ' : Notes) (c : Blinded S.CK X.St) : Prop where
  core' : bk.2 = c
  evt : erE ((eventV ev').typed (atV o.pos)) = e
  due : Due (cfgV o.cfg) (w.wallets o.wallet) am ((eventV ev').typed (atV o.pos))
  fed : Keys.Fed (keyset k N σ.valid σ.chosen o.key) (keyset k N' σ'.valid σ'.chosen o'.key) o.opened o'.opened am
    ((eventV ev').typed (atV o.pos))
  base : Base X H w' N' bk σ'
  grows : Grows N N' σ σ'
  objs : w'.objs = w.objs ∧ w'.headers = w.headers
  obj : o' = { o with key := o'.key, opened := o'.opened }
  busy : b' = { b with opened := o'.opened }
  others : ∀ j ≠ o.wallet, w'.wallets j = w.wallets j
  wallet : Wallet k N' σ' (w'.wallets o.wallet) ∧ a'.stock = Function.update a.stock (o.wallet % 3) (blanks (w'.wallets o.wallet))
  keeps : ∀ c p a, Sane c (w.wallets o.wallet) p a → Sane c (w'.wallets o.wallet) p a
  whole : a'.cfg = a.cfg ∧ a'.seats = a.seats ∧
    a'.count = (Engine.stored a.count (handed a ev fault (redact ra)) fault (redact ra)).2
  req : ∀ xs t s, am = .blind xs t → (eventV ev').typed (atV o.pos) = .bytes s →
    o'.opened = o.opened ++ [N.sess.length] ∧ σ'.reqs N.sess.length = s
  gs : ∀ r next, actionV r = (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) ((eventV ev').typed (atV o.pos))).2.2.bytes →
    next = redact r ∨ (next = .Fail .Network ∧ ∃ d, timed d (redact r) = true) →
    ∃ g, guess k (o.wallet % 3) a b ev fault σ.starts next (redact ra) = (g, a', b', σ'.starts) ∧
      Like next (Client.step (cfgV o.cfg) (memV o.mem) (erP (atV o.pos)) e)
        (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (atV o.pos))) g)

structure Did (H : ∀ q, R q) (w : World) (N : Tok.Notes) (σ : Notes) (a : Whole) (b : Busy) (o : Obj) (ra : machine.Action)
    (am : Hide.Act) (ev : machine.Event) (fault : Option Bool) (ev' : machine.Event) (w' : World) (o' : Obj)
    (N' : Tok.Notes) (bk : Back X) (e : Ev) (a' : Whole) (b' : Busy) (σ' : Notes) (c : Blinded S.CK X.St) : Prop
    extends Did' k H w N σ a b o ra am ev fault ev' w' o' N' bk e a' b' σ' c where
  more : a'.no = a.no ∧ σ'.shorts = σ.shorts ∧ (am = .list → ∀ p x y, atV o.pos = .list p x y → Client.Sel (fun t r => (t, r) ∈ σ'.chosen)
    (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) ((eventV ev').typed (atV o.pos))).2.1)

abbrev DidR (H : ∀ q, R q) (w : World) (N : Tok.Notes) (σ : Notes) (a : Whole) (b : Busy) (o : Obj) (ra : machine.Action)
    (am : Hide.Act) (ev : machine.Event) (fault : Option Bool) (x : (List Leak × machine.Event × World × Obj) × Bk X)
    (y : (Ev × Whole × Busy × Notes) × Blinded S.CK X.St) : Prop :=
  Did k H w N σ a b o ra am ev fault x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2

variable {k} {w : World} {N : Tok.Notes} {σ : Notes} {a : Whole} {b : Busy} {o : Obj} {ra : machine.Action} {am : Hide.Act}
  {ev : machine.Event} {fault : Option Bool} {bk : Back X}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- Keys and sessions stay. -/
theorem did_calm' (hb : Base X H w N bk σ) (hw : Wallet k N σ (w.wallets o.wallet)) (bo : b.opened = o.opened)
    {ev' e a'} {W' : ℕ → Bytes} (h₁ : erE ((eventV ev').typed (atV o.pos)) = e)
    (h₂ : Due (cfgV o.cfg) (w.wallets o.wallet) am ((eventV ev').typed (atV o.pos)))
    (h₃ : (∀ r d, am = .validate r d ∨ am = .load r d → (eventV ev').typed (atV o.pos) = .failed (.oprf 0)) ∧
      (∀ xs t, am = .blind xs t → (eventV ev').typed (atV o.pos) = .failed (.oprf 0)) ∧
      (∀ r, am = .finalize r → (eventV ev').typed (atV o.pos) = .failed (.oprf 0)))
    (h₄ : ∀ j ≠ o.wallet, W' j = w.wallets j) (h₅ : Wallet k N σ (W' o.wallet) ∧ a'.stock = Function.update a.stock (o.wallet % 3) (blanks (W' o.wallet)))
    (h₆ : ∀ c p a, Sane c (w.wallets o.wallet) p a → Sane c (W' o.wallet) p a)
    (h₇ : a'.cfg = a.cfg ∧ a'.seats = a.seats ∧ a'.count = (Engine.stored a.count (handed a ev fault (redact ra)) fault (redact ra)).2)
    (h₈ : ∀ next, guess k (o.wallet % 3) a b ev fault σ.starts next (redact ra) = (e, a', b, σ.starts)) :
    Did' k H w N σ a b o ra am ev fault ev' { w with wallets := W' } o N bk e a' b σ bk.2 := by
  refine ⟨rfl, h₁, h₂, ⟨fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, fun r d x => .inl ⟨_, h₃.1 r d x⟩, ?_, ?_, ?_,
    fun _ _ => rfl⟩, { hb with }, .refl, ⟨rfl, rfl⟩, rfl, by rw [← bo], h₄, h₅, h₆, h₇, ?_,
    fun _ next _ _ => ⟨e, h₈ next, h₁ ▸ like_same ..⟩⟩
  · intro old v q
    generalize (eventV ev').typed (atV o.pos) = E at h₂ q
    subst q
    generalize hq : Client.Event.wallet old (some v) = E at h₂
    cases h₂ <;> try cases hq
    · rename_i x _ _ _; cases x <;> cases hq
    · exact hw.2 v (Client.Event.wallet.inj hq).2.symm
  · intro xs t s x y; rw [h₃.2.1 xs t x] at y; cases y
  · intro x y; exact ⟨List.Subset.refl _, fun l z => by rw [h₃.2.2 x y] at z; cases z⟩
  · intro xs t s x y; rw [h₃.2.1 xs t x] at y; cases y

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Did'.calm {ev' w' e a' b' c} {bk' : Back X} (d : Did' k H w N σ a b o ra am ev fault ev' w' o N bk' e a' b' σ c)
    (h : a'.no = a.no := by rfl) (n : am ≠ .list := by nofun) : Did k H w N σ a b o ra am ev fault ev' w' o N bk' e a' b' σ c :=
  ⟨d, h, rfl, fun x => (n x).elim⟩

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- More keys are selected. -/
theorem Did'.choose {ev' w' o' N' e a' b' σ' c} {bk' : Back X} (d : Did' k H w N σ a b o ra am ev fault ev' w' o' N' bk' e a' b' σ' c) (ch)
    (h : σ'.chosen ⊆ ch) : Did' k H w N σ a b o ra am ev fault ev' w' o' N' bk' e a' b' { σ' with chosen := ch } c :=
  have g : Grows N' N' σ' { σ' with chosen := ch } := { Grows.refl (N := N') (σ := σ') with valid := ⟨.refl _, h⟩ }
  { d with
    fed := { d.fed with
      pa := fun t y x => g.pa t y (d.fed.pa t y x)
      wallet := fun u v x y z => g.pa _ _ (d.fed.wallet u v x y z)
      fin := fun r x => ⟨(d.fed.fin r x).1, fun l q e t s u y z => g.pa _ _ ((d.fed.fin r x).2 l q e t s u y z)⟩ }
    base := { d.base with }
    grows := { d.grows with valid := ⟨d.grows.valid.1, List.Subset.trans d.grows.valid.2 h⟩ }
    wallet := ⟨d.wallet.1.grow g, d.wallet.2⟩ }

theorem sel_list {c : Client.Config L} {m m' p x y s} (e : Hide.Ev) : Client.Sel
    (fun t r => (t, r) ∈ s ++ selected (Client.step c m' (erP (.list p x y)) (erE e)).2.1) (Client.step c m (.list p x y : BPos) e).2.1 := by
  have a : (Client.step c m' (.list p x y : BPos) e).2.1 = (Client.step c m (.list p x y : BPos) e).2.1 ∧
      ((Client.step c m (.list p x y : BPos) e).2.1 = .idle ∨ ∃ q, (Client.step c m (.list p x y : BPos) e).2.1 = .dueSwap q) := by
    simp only [Client.step, Client.orStop, Client.listed]
    repeat' split
    all_goals first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, .inr ⟨_, rfl⟩⟩
  rw [er_step]
  change Client.Sel (fun t r => (t, r) ∈ s ++ selected (erP (Client.step c m' (.list p x y : BPos) e).2.1)) _
  rw [a.1]
  rcases a.2 with z | ⟨q, z⟩ <;> rw [z]
  · trivial
  · intro e he
    simp [erP, Client.At.map, selected, show q.key = some e from he]

theorem bytes_view {x : Bytes} (h : x.length ≤ Usize.max) : eventV (ofBytes (some x)) = .bytes x := by
  rw [Un.ofBytes_view]; simp [Pub.ofBytes, h, Option.filter]

theorem some_bytes {x : Option Bytes} {s} (h : (eventV (ofBytes x)).plain = .bytes s) : x = some s := by
  rw [Un.ofBytes_view, Pub.ofBytes] at h
  rcases x with _ | x
  · cases h
  · simp only [Option.filter_some] at h; split at h <;> cases h; rfl

theorem ofBytes_cases (x : Option Bytes) : (eventV (ofBytes x)).plain = .failed (.oprf 0) ∨
    ∃ s, (eventV (ofBytes x)).plain = .bytes s := by
  rw [Un.ofBytes_view, Pub.ofBytes]
  cases x.filter _; exacts [.inl rfl, .inr ⟨_, rfl⟩]

noncomputable abbrev perfL (r : ℕ∞) (X : S.ClientSim) (mac : Bytes → Bytes → Comp Q R Bytes) (short) (key w o ra) (a : Whole) (ev fault N bk) :=
  supply mac short key (Engine.stored a.count (handed a ev fault (redact ra)) fault (redact ra)).1
    (some (redact ra)) >>= fun e => flat (bl r X) (Tok.perform (Leak := Leak) r w o e fault ra) (N, bk)

variable (F : Fine X mac short H) (hb : Base X H w N bk σ) (hs : Setting k o.cfg)
  (go : Going k (w.wallets o.wallet) N σ o ra am) (hw : Wallet k N σ (w.wallets o.wallet))
  (st : a.stock = Function.update a.stock (o.wallet % 3) (blanks (w.wallets o.wallet))) {t u d} (eb : b = busyOf o ra am t u d)
  [Secrets] {key : Bytes}

abbrev Goal (r : ℕ∞) (H : ∀ q, R q) (X : S.ClientSim) (k : Kind) (mac : Bytes → Bytes → Comp Q R Bytes)
    (short : Bytes → Comp Q R (Option Bytes)) (w : World) (N : Tok.Notes) (σ : Notes) (a : Whole) (b : Busy) (o : Obj) (ra : machine.Action)
    (am : Hide.Act) (ev : machine.Event) (fault : Option Bool) (bk : Back X) (key : Bytes) : Prop :=
  Lf H (DidR k H w N σ a b o ra am ev fault) (perfL r X mac short key w o ra a ev fault N bk)
    (flat (core X false r) (perform (Leak := Leak) k short (macOf mac) (o.wallet % 3) a b ev fault σ (redact ra)) bk.2)

include F hb hs go hw st eb

theorem did_outer (h : Pub.Ext am) (n : (∀ t, am ≠ .seal t) ∧ ∀ t u, am ≠ .check t u) (nl : am ≠ .list) :
    Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have ac := go.keyed.2.1
  have v := go.view
  have fin : ∀ e e' : machine.Event, e = e' → ∀ a' : Whole,
      a'.stock = a.stock → a'.no = a.no → a'.cfg = a.cfg ∧ a'.seats = a.seats ∧
        a'.count = (Engine.stored a.count (handed a ev fault (redact ra)) fault (redact ra)).2 →
      (∀ next, guess k (o.wallet % 3) a b ev fault σ.starts next (redact ra) = (plain e', a', b, σ.starts)) →
      Did k H w N σ a b o ra am ev fault e w o N bk (plain e') a' b σ bk.2 := fun e _ q a' s no x y => by
    subst q
    have p : (eventV e).typed (atV o.pos) = (eventV e).plain := by
      rw [ty]; cases am <;> first | rfl | exact h.elim
    refine Did'.calm (did_calm' hb hw (eb ▸ rfl) (p ▸ rfl) (p ▸ Shade.ER.plain _ ?_ ?_ ?_) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
      ⟨hw, s.trans st⟩ (fun _ _ _ x => x) x y) no nl
    case refine_4 => rintro _ _ (rfl | rfl) <;> exact h.elim
    all_goals intros; subst_vars; first | exact h.elim | (rintro rfl; exact h.elim)
  have bs : b.swap = none := by rw [eb]; cases am <;> first | rfl | exact h.elim
  cases ra <;> cases am <;> first | exact h.elim | exact (n.1 _ rfl).elim | exact (n.2 _ _ rfl).elim | exact (nl rfl).elim | cases v | skip
  case Read.read.refl j =>
    have n2 : j ≠ 2#u8 := mt (Un.two j).2 h
    have : j = 0#u8 ∨ j = 1#u8 ∨ j = 3#u8 := by clear st; simp only [Keys.Act] at ac; scalar_tac
    simp only [Goal, perfL, redact, supply, Tok.perform, perform, if_pos n2, pure_bind, flat_pure', bs,
      machine.Action.Read.injEq, if_neg n2]
    refine .pure (fin _ _ ?_ _ (by rfl) (by rfl) ?_ fun _ => ?_)
    · rcases this with rfl | rfl | rfl <;> simp [redact, Engine.stored, handed, outer, access]
    · simp [redact, Engine.stored, outer]
    · simp only [guess, redact, machine.Action.Read.injEq, if_neg n2, bs]
  case Swap.swap.refl j x y =>
    have n2 : j ≠ 2#u8 := mt (Un.two j).2 h
    have : j = 0#u8 ∨ j = 1#u8 ∨ j = 3#u8 := by clear st; simp only [Keys.Act] at ac; scalar_tac
    simp only [Goal, perfL, redact, if_neg n2, supply, Tok.perform, perform, if_pos n2, pure_bind, flat_pure', bs,
      reduceCtorEq, if_false]
    refine .pure (fin _ _ ?_ _ (by rfl) (by rfl) ?_ fun _ => ?_)
    · rcases this with rfl | rfl | rfl <;> simp [redact, Engine.stored, handed, outer, access]
    · rcases this with rfl | rfl | rfl <;> simp [redact, Engine.stored, handed, outer, access]
    · simp only [guess, redact, if_neg n2, reduceCtorEq, if_false, bs]
  all_goals
    simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, flat_pure', bs, reduceCtorEq, if_false]
    exact .pure (fin _ _ rfl _ (by rfl) (by rfl) ⟨rfl, rfl, rfl⟩ fun _ => by
      simp only [guess, redact, reduceCtorEq, if_false, bs]; rfl)

theorem did_list (hc : ∃ c, a.cfg = some c ∧ completed c.1 = o.cfg) (h : am = .list) :
    Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> cases v
  have bs : b.swap = none := by rw [eb]; rfl
  obtain ⟨c, hc, ec⟩ := hc
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, flat_pure']
  refine .pure ⟨Did'.choose (did_calm' (am := .list) hb hw (eb ▸ rfl) (ty _ ▸ rfl) (ty _ ▸ Shade.ER.plain _ nofun nofun nofun) ⟨nofun, nofun, nofun⟩
    (fun _ _ => rfl) ⟨hw, st⟩ (fun _ _ _ x => x) ⟨rfl, rfl, rfl⟩ fun _ => by
      simp only [guess, redact, reduceCtorEq, if_false, bs]; rfl) _ (List.subset_append_left ..), rfl, rfl, fun _ p x y ps => ?_⟩
  have bp : b.pos = erP (.list p x y) := by rw [eb, busyOf, ps]; rfl
  dsimp only
  rw [ty, ps, hc, bp, Option.toList_some, List.flatMap_singleton, ec]
  exact sel_list _

theorem did_read (h : am = .readW) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.read.injEq] at v
  obtain rfl := (Un.two _).1 v
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, flat_pure', ne_eq, not_true, if_false, if_true]
  have rd := hw.1.read (c := cfgV o.cfg)
  have e : (eventV (ofBytes (some (w.wallets o.wallet)))).wallet =
      .wallet (w.wallets o.wallet) (Client.decWallet (w.wallets o.wallet)) := by
    obtain ⟨_, _, _, l⟩ := hw.1.dec
    rw [bytes_view (by scalar_tac), Client.BEvent.wallet, if_pos (by unfold Client.maxRecord; omega)]
  refine .pure (Did'.calm <| did_calm' hb hw (eb ▸ rfl) ?_ ?_ ⟨nofun, nofun, nofun⟩ (fun _ _ => rfl) ⟨hw, st⟩
    (fun _ _ _ x => x) ⟨rfl, rfl, by simp [redact, Engine.stored]⟩ fun _ => by simp [guess, redact]) <;>
    rw [ty] <;> dsimp only <;> split
  exacts [rfl, by rw [e, rd.2, (congrFun st _).trans (Function.update_self ..)], Shade.ER.failed .., e ▸ rd.1]

theorem did_swap {old new} (h : am = .swapW old new) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.swap.injEq, vV_eq] at v
  rename_i j x y
  obtain ⟨v, rfl, vn⟩ := v
  obtain rfl := (Un.two _).1 v
  obtain ⟨hit, bn, sk, -, kp⟩ := go.sane.hit
  have st' : a.stock (o.wallet % 3) = _ := (congrFun st _).trans (Function.update_self ..)
  have dn : Client.decWallet new.bytes = some new := by obtain ⟨_, _, x, _⟩ := go.sane.swap.succ1; exact Hide.dec_bytes x
  have bs : b.swap = some (blanks (bytesV x.val), blanks new.bytes) := by rw [eb, bn]; rfl
  have ea : ∀ s, ({ a with stock := s } : Whole).cfg = a.cfg ∧ ({ a with stock := s } : Whole).seats = a.seats ∧
      ({ a with stock := s } : Whole).count = (Engine.stored a.count (handed a ev fault (redact (.Swap 2#u8 x y))) fault
        (redact (.Swap 2#u8 x y))).2 := fun _ => ⟨rfl, rfl, by simp [redact, Engine.stored]⟩
  have fin : ∀ W' s, (∀ j ≠ o.wallet, W' j = w.wallets j) → Wallet k N σ (W' o.wallet) ∧ s = Function.update a.stock (o.wallet % 3) (blanks (W' o.wallet)) →
      (∀ c p a, Sane c (w.wallets o.wallet) p a → Sane c (W' o.wallet) p a) →
      (if w.wallets o.wallet = bytesV x.val ∧ ¬ fault = some false then { a with stock := Function.update a.stock (o.wallet % 3) (blanks new.bytes) } else a) =
        { a with stock := s } →
      Did k H w N σ a b o (.Swap 2#u8 x y) (.swapW (bytesV x.val) new) ev fault
        (if fault.isSome then .Failed .Store else .Flag (decide (w.wallets o.wallet = bytesV x.val)))
        { w with wallets := W' } o N bk
        (if fault.isSome then .failed .store else .flag (decide (w.wallets o.wallet = bytesV x.val)))
        { a with stock := s } b σ bk.2 := fun W' s h₄ h₅ h₆ e => by
    refine Did'.calm <| did_calm' hb hw (eb ▸ rfl) ?_ ?_ ⟨nofun, nofun, nofun⟩ h₄ h₅ h₆ (ea s) fun _ => ?_
    · rw [ty]; dsimp only; split <;> rfl
    · rw [ty]; exact Shade.ER.plain _ nofun nofun nofun
    · simp only [guess, redact, if_true, reduceCtorEq, if_false, bs, st', ← hit, ne_eq, e]
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, flat_pure', ne_eq, not_true, if_false, if_true,
    reduceCtorEq, bs, st', ← hit, vn]
  refine .pure ?_
  by_cases c : w.wallets o.wallet = bytesV x.val ∧ ¬ fault = some false
  · have c' : (decide (w.wallets o.wallet = bytesV x.val) && fault != some false) = true := by simpa using c
    simp only [DidR, if_pos c, if_pos c']
    refine fin _ _ (fun j n => Function.update_of_ne n ..) ?_ ?_ (if_pos c) <;> rw [Function.update_self]
    · exact ⟨⟨sk, fun v e => by cases dn.symm.trans e; exact go.keyed.2.1⟩, rfl⟩
    · exact kp c.1
  · have c' : ¬ (decide (w.wallets o.wallet = bytesV x.val) && fault != some false) = true := by simpa using c
    simp only [DidR, if_neg c, if_neg c']
    exact fin _ a.stock (fun _ _ => rfl) ⟨hw, st⟩ (fun _ _ _ x => x) (if_neg c)

theorem did_random {n} (h : am = .random n) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.random.injEq] at v
  rename_i m
  have fin : ∀ e e', erE (eventV e).nonces = e' → Due (cfgV o.cfg) (w.wallets o.wallet) (.random n) (eventV e).nonces →
      e' = (if fault.isSome then plain failed else .nonces (.replicate (m.val / 32) ())) →
      Did k H w N σ a b o (.Random m) (.random n) ev fault e w o N bk e' a b σ bk.2 := fun e e' x y z =>
    Did'.calm <| did_calm' hb hw (eb ▸ rfl) (ty _ ▸ x) (ty _ ▸ y) ⟨nofun, nofun, nofun⟩ (fun _ _ => rfl) ⟨hw, st⟩ (fun _ _ _ x => x)
      ⟨rfl, rfl, rfl⟩ fun _ => by rw [z]; rfl
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, flat_pure']
  split
  · exact .pure (fin _ _ rfl (Shade.ER.failed ..) (by simp [*]))
  · simp only [flat_map, flat_coin, Functor.map_map]
    rw [map_eq_pure_bind]
    refine .left _ fun x _ => .pure ?_
    have e : (eventV (ofBytes (some (List.ofFn x)))).nonces = .nonces (Client.chunks (List.ofFn x)) := by
      rw [bytes_view (by simp; scalar_tac), Client.BEvent.nonces, if_pos (by simp [v])]
    refine fin _ _ ?_ ?_ (by simp [*])
    · rw [e]; simp [erE, Client.Event.map, Client.chunks, List.map_const', Function.comp_def]
    · have : Hide.All 32 (Client.chunks (List.ofFn x)) := fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        simp only [List.length_ofFn, List.mem_range] at hi
        simp; omega
      exact e ▸ Shade.ER.nonces ⟨this, this, rfl⟩

theorem did_validate {x y} (h : am = .validate x y) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> cases v
  rename_i ref pk
  have ps : (∃ p e u, atV o.pos = .keyOld p e u) ∨ ∃ p e u v, atV o.pos = .keyNew p e u v := by
    have := go.sane
    generalize atV o.pos = p at this
    cases this <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, rfl⟩ | contradiction
  have gs : ∀ (s : Option Bytes) r next,
      actionV r = (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) (eventV (ofBytes s)).plain).2.2.bytes →
      next = redact r ∨ (next = .Fail .Network ∧ ∃ d, timed d (redact r) = true) →
      ∃ g, guess k (o.wallet % 3) a b ev fault σ.starts next (redact (.Validate ref pk)) = (g, a, b, σ.starts) ∧
      Like next (Client.step (cfgV o.cfg) (memV o.mem) (erP (atV o.pos)) (plain (ofBytes s)))
        (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (atV o.pos))) g) := fun s r next p q => by
    refine ⟨_, rfl, like_veiled (by rcases ps with ⟨_, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] <;> trivial) p q fun f g n => ?_⟩
    rcases ofBytes_cases s with e | ⟨z, e⟩ <;> rw [e] at f g ⊢ <;>
      rcases ps with ⟨_, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] at f g ⊢
    · exact (g _ _ rfl).elim
    · exact (f _ rfl).elim
    · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · have l : z.length ≤ (cfgV o.cfg).kind.maxPublicKey := by
        by_contra l; exact f .malformed (by simp [Client.step, Client.Event.toBytes, Client.orStop, l, Client.stop])
      cases hp : (cfgV o.cfg).sealed <;>
        simp [Like, erP, erE, Client.Event.map, Client.At.map, Client.step, Client.Event.toBytes, Client.orStop, l, hp, hollow, writes]
  have gr : ∀ z (l : List (Bytes × Bytes)) l', Grows N { N with keys := N.keys ++ [z], valid := N.valid ++ l } σ
      { σ with valid := σ.valid ++ l' } := fun _ _ _ =>
    ⟨List.prefix_append .., List.prefix_rfl, ⟨List.subset_append_left .., .refl _⟩, fun _ _ => rfl, rfl, rfl, Nat.le_succ _⟩
  have nw : ∀ (s : Option Bytes) old v, (eventV (ofBytes s)).plain ≠ .wallet old v := fun s _ _ e => by
    rcases ofBytes_cases s with x | ⟨_, x⟩ <;> rw [x] at e <;> cases e
  obtain ⟨s, hs'⟩ := F.short (bytesV pk.val)
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, bind_map_left, flat_bind, flat_call, flat_pure', bl, stack,
    blank, flat_map, back_load, core, Functor.map_map, vV_eq]
  refine .givesL hs' (.same _ ?_)
  rintro ⟨lk, _ | ck⟩ hm
  · have g := gr none [] []
    simp only [List.append_nil] at g
    simp only [Option.map_none, Option.isNone_none, if_true, flat_pure', Option.toList_none, List.map_nil, List.append_nil]
    refine .pure ⟨⟨rfl, ty _ ▸ rfl, ty _ ▸ Shade.ER.failed .., ?_, ?_, g, ⟨rfl, rfl⟩, rfl, by rw [eb]; rfl, fun _ _ => rfl,
      ⟨hw.grow g, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, nofun, ty _ ▸ gs none⟩, rfl, rfl, nofun⟩
    · rw [ty]
      exact ⟨g.ses, g.pa, fun _ => g.key, fun _ _ _ => .inl ⟨_, rfl⟩, nofun, nofun, nofun, fun _ _ => rfl⟩
    · exact ⟨by simp [hb.loads], by simp [hb.refs], hb.starts, hb.valid, hb.keys⟩
  · have e := F.ref _ _ _ _ hm
    have g := gr (some (bytesV ref.val)) [(bytesV ref.val, bytesV pk.val)] [bytesV ref.val]
    simp only [Option.map_some, Option.isNone_some, Bool.false_eq_true, if_false, flat_map, flat_hon, Functor.map_map, e,
      Option.toList_some, List.map_cons, List.map_nil]
    rw [map_eq_pure_bind]
    refine .givesR hs' (.pure ⟨⟨rfl, ty _ ▸ rfl, ty _ ▸ Shade.ER.plain _ nofun nofun nofun, ?_, ?_, g, ⟨rfl, rfl⟩, rfl,
      by rw [eb]; rfl, fun _ _ => rfl, ⟨hw.grow g, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, nofun, ty _ ▸ gs s⟩, rfl, rfl, nofun⟩)
    · rw [ty]
      refine ⟨g.ses, g.pa, fun n => ((n _ _).1 rfl).elim, ?_, fun _ _ x => (nw _ _ _ x).elim, nofun, nofun, fun _ _ => rfl⟩
      rintro _ _ (q | q) <;> cases q
      exact .inr ⟨_, rfl, by simp [hb.loads], by simp⟩
    · exact ⟨by simp [hb.loads], by simp [hb.refs], hb.starts, by simp [hb.valid],
        List.rel_append hb.keys (.cons ⟨rfl, _, hm⟩ .nil)⟩

theorem did_load {x y} (h : am = .load x y) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> cases v
  rename_i ref sh
  obtain ⟨p, e, u, ps⟩ : ∃ p e u, atV o.pos = .keyOld p e u := by
    have := go.sane
    generalize atV o.pos = p at this
    cases this <;> first | exact ⟨_, _, _, rfl⟩ | contradiction
  have gs : ∀ (z : machine.Event), z = failed ∨ z = .Flag true → ∀ r next,
      actionV r = (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) (eventV z).plain).2.2.bytes →
      next = redact r ∨ (next = .Fail .Network ∧ ∃ d, timed d (redact r) = true) →
      ∃ g, guess k (o.wallet % 3) a b ev fault σ.starts next (redact (.Load ref sh)) = (g, a, b, σ.starts) ∧
      Like next (Client.step (cfgV o.cfg) (memV o.mem) (erP (atV o.pos)) (plain z))
        (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (atV o.pos))) g) := fun z hz r next p q => by
    refine ⟨_, rfl, like_veiled (by rw [ps]; trivial) p q fun f g n => ?_⟩
    rcases hz with rfl | rfl
    · rw [ps] at g; exact (g _ _ rfl).elim
    · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  have gr : ∀ z, Grows N { N with keys := N.keys ++ [z] } σ σ := fun _ =>
    ⟨List.prefix_append .., List.prefix_rfl, ⟨.refl _, .refl _⟩, fun _ _ => rfl, rfl, rfl, Nat.le_succ _⟩
  have fin : ∀ (lk : List Leak) (z : Option Bytes), (∀ y ∈ z, y = bytesV ref.val ∧ y ∈ σ.valid) → ∀ g,
      DidR k H w N σ a b o (.Load ref sh) (.load (vV ref) (vV sh)) ev fault
        (if z.isNone then (lk, failed, { w with loads := w.loads + 1, gated := g }, o) else
          (lk, .Flag true, { w with loads := w.loads + 1, gated := g, refs := bytesV ref.val :: w.refs },
            { o with key := some (w.loads + 1 - 1) }),
          { N with keys := N.keys ++ [z], valid := N.valid ++ [] }, (bk.1.1 ++ [z], bk.1.2), bk.2)
        ((if z.isNone then plain failed else .flag true, a, b, σ), bk.2) := fun lk z hz _ => by
    have g := gr z
    rw [List.append_nil]
    have bs : ∀ w' : World, w'.loads = w.loads + 1 → w'.starts = w.starts →
        Base X H w' { N with keys := N.keys ++ [z] } ((bk.1.1 ++ [z], bk.1.2), bk.2) σ := fun _ e₁ e₂ =>
      ⟨by simp [e₁, hb.loads], by simp [hb.refs], e₂ ▸ hb.starts, hb.valid, hb.keys⟩
    rcases z with _ | z
    · refine ⟨⟨rfl, ty _ ▸ rfl, ty _ ▸ Shade.ER.failed .., ?_, bs _ rfl rfl, g, ⟨rfl, rfl⟩, rfl, by rw [eb]; rfl, fun _ _ => rfl,
        ⟨hw.grow g, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, nofun, ty _ ▸ gs _ (.inl rfl)⟩, rfl, rfl, nofun⟩
      rw [ty]
      exact ⟨g.ses, g.pa, fun _ => g.key, fun _ _ _ => .inl ⟨_, rfl⟩, nofun, nofun, nofun, fun _ _ => rfl⟩
    · obtain ⟨rfl, m⟩ := hz z rfl
      refine ⟨⟨rfl, ty _ ▸ rfl, ty _ ▸ Shade.ER.plain _ nofun nofun nofun, ?_, bs _ rfl rfl, g, ⟨rfl, rfl⟩, rfl, by rw [eb]; rfl,
        fun _ _ => rfl, ⟨hw.grow g, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, nofun, ty _ ▸ gs _ (.inr rfl)⟩, rfl, rfl, nofun⟩
      rw [ty]
      refine ⟨g.ses, g.pa, fun n => ((n _ _).2 rfl).elim, ?_, nofun, nofun, nofun, fun _ _ => rfl⟩
      rintro _ _ (q | q) <;> cases q
      exact .inr ⟨_, rfl, by simp [hb.loads], m⟩
  have ks : bk.2.keys.map Prod.fst = σ.valid := by
    rw [hb.valid]
    have := hb.keys
    generalize N.valid = u, bk.2.keys = v at this
    induction this with
    | nil => rfl
    | cons x _ ih => simp [x.1, ih]
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, bind_map_left, flat_bind, flat_call, flat_pure', bl, stack,
    blank, flat_map, back_load, core, Functor.map_map, vV_eq, ks]
  split
  · exact .pure (fin _ none nofun _)
  · rw [bind_map_left, Functor.map_map, map_eq_pure_bind]
    refine .same _ fun z _ => .pure (fin _ _ (fun y hy => ?_) _)
    obtain rfl : y = bytesV ref.val := by simpa using (Option.mem_filter_iff.1 hy).2
    exact ⟨rfl, not_not.1 ‹_›⟩

theorem did_mac (hk : o.cfg.sealed = true → key = bytesV (Secrets.key a.no).val)
    (h : (∃ x, am = .seal x) ∨ ∃ x y, am = .check x y) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  have kp := go.keyed.2.2
  have fin : ∀ z : machine.Event, (eventV z).typed (atV o.pos) = (eventV z).plain → (∀ r next,
      actionV r = (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) (eventV z).plain).2.2.bytes →
      next = redact r ∨ (next = .Fail .Network ∧ ∃ d, timed d (redact r) = true) →
      ∃ g, guess k (o.wallet % 3) a b ev fault σ.starts next (redact ra) = (g, a, b, σ.starts) ∧
      Like next (Client.step (cfgV o.cfg) (memV o.mem) (erP (atV o.pos)) (plain z))
        (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (atV o.pos))) g)) →
      a.count = (Engine.stored a.count (handed a ev fault (redact ra)) fault (redact ra)).2 → Did k H w N σ a b o ra am ev fault z w o N bk (plain z) a b σ bk.2 := fun z p gs sy => by
    refine ⟨⟨rfl, p ▸ rfl, p ▸ Shade.ER.plain _ ?_ ?_ ?_, ⟨fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, ?_, fun _ _ e => ?_, ?_, ?_,
      fun _ _ => rfl⟩, hb, .refl, ⟨rfl, rfl⟩, rfl, by rw [eb]; rfl, fun _ _ => rfl, ⟨hw, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, sy⟩, ?_,
      p ▸ gs⟩, rfl, rfl, ?_⟩
    case refine_5 => rw [p] at e; cases z <;> cases e
    all_goals rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> nofun
  rcases h with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> cases ra <;> cases v
  · obtain ⟨⟨p, e, u, s, ps⟩, sl⟩ : (∃ p e u s, atV o.pos = .keySeal p e u s) ∧ o.cfg.sealed = true := by
      generalize atV o.pos = p at kp
      cases p <;> simp [Keys.Pos, Keys.Other] at kp
      exact ⟨⟨_, _, _, _, rfl⟩, kp.1⟩
    simp only [Goal, perfL, redact, supply, Tok.perform, perform, bind_map_left, flat_pure', flat_map, flat_hon, Functor.map_map,
      macOf, List.length_replicate, hk sl]
    rw [map_eq_pure_bind]
    refine .same _ fun z _ => .pure (fin _ (ty _) (fun r next p q => ?_) rfl)
    refine ⟨_, rfl, like_veiled (by rw [ps]; trivial) p q fun f g n => ?_⟩
    rw [ps] at f ⊢
    rcases ofBytes_cases (some z) with e | ⟨z, e⟩ <;> rw [e] at f ⊢
    · exact (f _ rfl).elim
    · have l : z.length ≤ num(digestBytes) := by
        by_contra l; exact f .malformed (by simp [Client.step, Client.Event.toBytes, Client.orStop, l, Client.stop])
      simp [Like, erP, erE, Client.Event.map, Client.At.map, Client.step, Client.Event.toBytes, Client.orStop, l, writes]
  · obtain ⟨⟨p, e, u, ps⟩, sl⟩ : (∃ p e u, atV o.pos = .keyCheck p e u) ∧ o.cfg.sealed = true := by
      generalize atV o.pos = p at kp
      cases p <;> simp [Keys.Pos, Keys.Other] at kp
      exact ⟨⟨_, _, _, rfl⟩, kp.1⟩
    simp only [Goal, perfL, redact, supply, Tok.perform, perform, bind_map_left, flat_pure', flat_map, flat_hon, Functor.map_map,
      macOf, List.length_replicate, hk sl]
    rw [map_eq_pure_bind]
    refine .same _ fun z _ => .pure (fin _ (ty _) (fun r next hr hn => ⟨_, rfl, ?_⟩) rfl)
    rw [ps] at hr ⊢
    revert hr
    suffices ∀ f : Bool, actionV r = (Client.step (cfgV o.cfg) (memV o.mem) (.keyCheck p e u : BPos) (eventV (.Flag f)).plain).2.2.bytes →
      Like next (Client.step (cfgV o.cfg) (memV o.mem) (erP (.keyCheck p e u)) (plain (.Flag f)))
        (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (.keyCheck p e u))) (.flag (loads next))) from this _
    intro f hr
    simp only [Client.step, Client.Event.toFlag, Client.orStop, erP, Client.At.map, hollow, eventV, Client.BEvent.plain, plain,
      Client.Event.map] at hr ⊢
    by_cases y : f = true ∧ num(digestBytes) ≤ u.length
    · rw [if_pos y] at hr ⊢
      cases r <;> try cases hr
      all_goals
        obtain rfl | ⟨-, d, t⟩ := hn
        exacts [by rw [if_pos ⟨rfl, y.2⟩]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, by cases t]
    · rw [if_neg y] at hr ⊢
      cases r <;> try cases hr
      all_goals
        obtain rfl | ⟨-, d, t⟩ := hn
        exacts [by rw [if_neg (by simp [redact, loads])]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, by cases t]

theorem did_blind {xs x} (h : am = .blind xs x) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.blind.injEq] at v
  rename_i ys tag
  obtain ⟨p, e, ns, reqs, q, pe, hn⟩ : ∃ p e ns reqs, atV o.pos = .blind p e ns reqs ∧ p.digest.length = 32 ∧ Hide.All 32 ns := by
    have := go.sane
    generalize atV o.pos = p at this
    cases this <;> first | contradiction | skip
    exact ⟨_, _, _, _, rfl, ‹Shade.PE ..›.len, ‹Shade.Ns ..›.1⟩
  have kp := go.keyed.2.2
  have iv := go.inv
  rw [q] at kp iv
  obtain ⟨ka, kl, ke, -, -⟩ := kp
  obtain ⟨i, ki, kk, kv⟩ := go.keyed.1 (kl ▸ ke)
  rw [show (memV o.mem).loaded = e.key from kl] at kk kv
  have ko : (cfgV o.cfg).kind = k := hs.kind
  have ln : (vsV ys.val).map List.length = .replicate k.outputs 98 := by
    rw [v.1, (Client.Action.blind.inj ka).1, List.eq_replicate_iff]
    obtain ⟨-, -, l1, l2, -⟩ := iv
    constructor
    · simp only [Client.inputs, List.length_map, List.length_take, List.length_drop, l1, ko]
      have : (reqs.length + 1) * k.outputs ≤ k.outputs * (cfgV o.cfg).count := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ l2
      rw [add_mul] at this; omega
    · intro n m
      simp only [Client.inputs, List.map_map, List.mem_map, Function.comp] at m
      obtain ⟨z, hz, rfl⟩ := m
      simp [Client.Inp.bytes, Client.Inp.token, Client.inp, Token.input, pe, L_sha, length_sha256,
        hn z (List.mem_of_mem_drop (List.mem_of_mem_take hz)), be]
  have bo : b.opened = o.opened := by rw [eb]; rfl
  have en : entry b.pos = some e.key := by rw [eb, busyOf, q]; rfl
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind]
  split
  · simp only [flat_pure']
    exact .pure (Did'.calm <| did_calm' hb hw bo (ty _ ▸ rfl) (ty _ ▸ Shade.ER.failed ..) ⟨nofun, fun _ _ _ => ty _, nofun⟩ (fun _ _ => rfl)
      ⟨hw, st⟩ (fun _ _ _ x => x) ⟨rfl, rfl, rfl⟩ fun _ => by simp only [guess, redact, if_pos ‹_›])
  rename_i nf
  have l' : (ys.val.map fun y => bytesV y.val).map List.length = .replicate k.outputs 98 := ln
  have l'' : ((ys.val.map fun y => bytesV y.val).map blankInput).map List.length = .replicate k.outputs 98 := by
    rw [← l']; simp [blankInput, Function.comp_def]
  have l3 : (ys.val.map fun y => bytesV y.val).length = k.outputs := by simpa using congrArg List.length l'
  have kd : N.keys.getD i none = some e.key := by simp [List.getD, kk]
  simp only [ki, flat_bind, flat_call, flat_pure', bl, stack, blank, flat_map, back_start, Functor.map_map, bind_map_left,
    hb.refs, kd, l'', l3, en, Option.getD_some]
  rw [map_eq_pure_bind]
  erw [hb.refs, kd, l'', en]
  refine .same _ ?_
  rintro ⟨⟨lk, z⟩, c⟩ hm
  have ck : c.keys = bk.2.keys := by
    simp only [core] at hm
    split at hm
    · rw [May, Comp.eval_map] at hm
      obtain ⟨_, -, x⟩ := (PMF.mem_support_map_iff ..).1 hm; cases x; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hm; rfl
  have g : Grows N { N with sess := N.sess ++ [(e.key, k.outputs)] } σ
      { σ with starts := σ.starts + 1, reqs := Function.update σ.reqs σ.starts (z.getD []) } :=
    ⟨List.prefix_rfl, List.prefix_append .., ⟨.refl _, .refl _⟩,
      fun j l => Function.update_of_ne (by have := hb.starts.2; omega) .., rfl, rfl, le_rfl⟩
  refine .pure ⟨⟨rfl, ty _ ▸ rfl, ?_, ?_, ?_, g, ⟨rfl, rfl⟩, by simp only [← ki], by simp only [bo, hb.starts.1], fun _ _ => rfl,
    ⟨hw.grow g, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩, rfl, rfl, nofun⟩ <;> dsimp only
  · rw [ty]; exact Shade.ER.plain _ nofun nofun nofun
  · rw [ty, ← ki]
    refine ⟨g.ses, g.pa, fun _ => g.key, nofun, fun _ _ x => ?_, fun _ _ _ _ _ => ⟨_, rfl, ?_⟩, nofun, fun n => (n _ _ rfl).elim⟩
    · rcases ofBytes_cases z with y | ⟨_, y⟩ <;> rw [y] at x <;> cases x
    · rintro r ⟨j, a₁, a₂, a₃⟩
      cases ki.symm.trans a₁
      cases kk.symm.trans a₂
      exact ⟨by simp [hb.starts.1, ← hb.starts.2], a₃⟩
  · exact ⟨hb.loads, rfl, ⟨by simp [hb.starts.1], by simp [hb.starts.2]⟩, hb.valid, ck ▸ hb.keys⟩
  · intro _ _ s _ x
    rw [ty] at x
    simp [some_bytes x, hb.starts.1, hb.starts.2]
  · rw [ty]
    intro r next a₁ a₂
    refine ⟨_, by simp only [guess, redact, if_neg nf]; rfl, like_veiled (q ▸ trivial) a₁ a₂ fun f _ n => ?_⟩
    rcases ofBytes_cases z with y | ⟨s, y⟩ <;> rw [y, q] at f ⊢
    · exact (f _ rfl).elim
    · have l : s.length ≤ (cfgV o.cfg).kind.maxRequest := by
        by_contra l; exact f .malformed (by simp [Client.step, Client.Event.toBytes, Client.orStop, l, Client.stop])
      simp only [Like, erP, erE, Client.Event.map, Client.At.map, Client.step, Client.Event.toBytes, Client.orStop, l,
        if_true, List.length_nil, Nat.zero_le, Client.blinded, List.length_append, List.length_singleton]
      split <;> simp [hollow, writes]

theorem did_finalize {x} (h : am = .finalize x) : Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have ty := typed_eq go.sane go.live
  have v := go.view
  subst h
  cases ra <;> cases v
  rename_i resp
  obtain ⟨p, e, ns, ys, ps, i, q⟩ : ∃ p e ns ys ps i, atV o.pos = .finalize p e ns ys ps i := by
    have := go.sane
    generalize atV o.pos = p at this
    cases this <;> first | contradiction | exact ⟨_, _, _, _, _, _, rfl⟩
  have kp := go.keyed.2.2
  rw [q] at kp
  have bo : b.opened = o.opened := by rw [eb]; rfl
  have ko : (cfgV o.cfg).kind = k := hs.kind
  have gs : ∀ (E : Hide.Ev) , E = .failed (.oprf 0) ∨ erE E = .outputs (.replicate k.outputs ()) → ∀ r next,
      actionV r = (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) E).2.2.bytes →
      next = redact r ∨ (next = .Fail .Network ∧ ∃ d, timed d (redact r) = true) →
      ∃ g, guess k (o.wallet % 3) a b ev fault σ.starts next (redact (.Finalize resp)) =
        (g, a, { b with opened := o.opened.tail }, σ.starts) ∧
      Like next (Client.step (cfgV o.cfg) (memV o.mem) (erP (atV o.pos)) (erE E))
        (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (atV o.pos))) g) := fun E hE r next a₁ a₂ => by
    refine ⟨_, by simp only [guess, redact, bo]; rfl, like_veiled (q ▸ trivial) a₁ a₂ fun f _ n => ?_⟩
    rcases hE with rfl | y
    · rw [q] at f; exact (f _ rfl).elim
    · rw [y]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  simp only [Goal, perfL, redact, supply, Tok.perform, perform, pure_bind, bo]
  rcases op : o.opened with _ | ⟨j, rest⟩ <;> rw [op] at gs
  · simp only [flat_pure']
    refine .pure ⟨⟨rfl, ty _ ▸ rfl, ty _ ▸ Shade.ER.failed .., ?_, hb, .refl, ⟨rfl, rfl⟩, rfl, by rw [← bo], fun _ _ => rfl,
      ⟨hw, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, nofun, ?_⟩, rfl, rfl, nofun⟩ <;> rw [ty]
    · exact ⟨fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, nofun, nofun, nofun, fun _ _ => ⟨List.Subset.refl _, nofun⟩,
        fun _ _ => rfl⟩
    · have : b = { b with opened := [] } := by rw [← op, ← bo]
      have z := gs _ (.inl rfl)
      simp only [List.tail_nil, ← this] at z
      exact z
  have sj : N.sess[j]? = some (e.key, k.outputs) := (kp.2.1 j (op ▸ .head _)).1
  simp only [flat_bind, flat_call, flat_pure', bl, stack, blank, flat_map, Functor.map_map, bind_map_left]
  rw [← map_eq_pure_bind]
  unfold Lf
  rw [Comp.eval_map, Comp.eval_map, eval_back_finish F.sim, PMF.map_comp]
  refine Lift.of_map _ _ _ fun ⟨⟨lk, z⟩, c⟩ hm => ?_
  have ck : c.keys = bk.2.keys := by
    simp only [core] at hm
    split at hm
    · split at hm
      · cases (PMF.mem_support_pure_iff ..).1 hm; rfl
      · rw [Comp.eval_map] at hm
        obtain ⟨_, -, x⟩ := (PMF.mem_support_map_iff ..).1 hm; cases x; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hm; rfl
  have kb : k.outputs ≤ 31 := (kinds_bounds k (ko ▸ hs.ok.kind)).2.2.1
  have l48 : (be num(digestBytes) j).length = num(digestBytes) := by simp [be]
  have ev' : ∀ z : Option (List Bytes), eventV (((((z.map fun _ => List.replicate (N.sess.getD j ([], 0)).2 (be num(digestBytes) j)).bind
      toOutputs).map .Outputs).getD failed)) = (z.map fun _ => .outputs (.replicate k.outputs (be num(digestBytes) j))).getD Pub.failedB := by
    intro z
    rw [Un.outputs_view]
    cases z
    · rfl
    · simp only [List.getD, sj, Option.map_some, Option.getD_some]
      rw [Option.filter_some, if_pos (by simp [l48]; scalar_tac)]; rfl
  refine ⟨⟨rfl, ?_, ?_, ?_, ⟨hb.loads, hb.refs, hb.starts, hb.valid, ck ▸ hb.keys⟩, .refl, ⟨rfl, rfl⟩, rfl, rfl, fun _ _ => rfl,
    ⟨hw, st⟩, fun _ _ _ x => x, ⟨rfl, rfl, rfl⟩, nofun, ?_⟩, rfl, rfl, nofun⟩ <;> dsimp only [Function.comp] <;> rw [ty, ev'] <;> cases z
  · rfl
  · simp [erE, Client.Event.map, Client.BEvent.plain]
  · exact Shade.ER.failed ..
  · have : Hide.All num(digestBytes) (.replicate k.outputs (be num(digestBytes) j)) := fun y hy => List.eq_of_mem_replicate hy ▸ l48
    exact Shade.ER.outputs this this rfl
  · exact ⟨fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, nofun, nofun, nofun,
      fun _ _ => ⟨op ▸ List.subset_cons_self .., nofun⟩, fun _ n => (n _ rfl).elim⟩
  · refine ⟨fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, nofun, nofun, nofun,
      fun _ _ => ⟨op ▸ List.subset_cons_self .., ?_⟩, fun _ n => (n _ rfl).elim⟩
    rintro _ ⟨⟩ r t hr u y hy
    exact ⟨j, r, List.eq_of_mem_replicate hy, hr j (op ▸ .head _), u⟩
  · exact gs _ (.inl rfl)
  · have : erE (.outputs (.replicate k.outputs (be num(digestBytes) j))) = .outputs (.replicate k.outputs ()) := by
      simp [erE, Client.Event.map]
    exact this ▸ gs _ (.inr this)

theorem did (hc : ∃ c, a.cfg = some c ∧ completed c.1 = o.cfg) (hk : o.cfg.sealed = true → key = bytesV (Secrets.key a.no).val) :
    Goal r H X k mac short w N σ a b o ra am ev fault bk key := by
  have := go.keyed.2.1
  have := go.live
  have := go.sane
  cases e : am <;> rw [← e]
  case list => exact did_list F hb hs go hw st eb hc e
  case readW => exact did_read F hb hs go hw st eb e
  case swapW => exact did_swap F hb hs go hw st eb e
  case random => exact did_random F hb hs go hw st eb e
  case validate => exact did_validate F hb hs go hw st eb e
  case blind => exact did_blind F hb hs go hw st eb e
  case finalize => exact did_finalize F hb hs go hw st eb e
  case load => exact did_load F hb hs go hw st eb e
  case «seal» => exact did_mac F hb hs go hw st eb hk (.inl ⟨_, e⟩)
  case check => exact did_mac F hb hs go hw st eb hk (.inr ⟨_, _, e⟩)
  all_goals subst e
  case header | count | fail => contradiction
  all_goals refine did_outer F hb hs go hw st eb ?_ ⟨nofun, nofun⟩ nofun
  any_goals trivial
  all_goals simp only [Keys.Act, Pub.Ext] at *; omega

end Sylvanite.Tok.Ind
