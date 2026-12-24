import OutsideTables.Proof.Wire.Ends.Relay.Tied

/-! # A call with its message on both sides -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp index)
open MoulinCores (coupled_binds coupled_left coupled_maps coupled_seq)
variable {p : Profile} {R : Rings p} {g : (z : U R) → UV R z} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {s : State R} {Bd : Board R} {M : Notes R} {B : Book p} {V : Vault p} {β : Type}

/-- What follows the step of the book, on both sides. -/
def tailL (r : β) (o : Option (p.Holder × Label R)) (s : State R) : Outer R ((β × Option (Message R)) × State R) :=
  o.elim (pure ((r, none), s)) fun y => (fun u => ((r, some ⟨y.2, u⟩), s)) <$> post (.inr (.send y.1 y.2))
variable (C Cs cap) in
def tailR (r : β) (o : Option (p.Holder × Label R)) (W : Desk R) (M : Notes R) : Relay R ((β × Option (Message R)) × Desk R × Notes R) :=
  o.elim (pure ((r, none), W, M)) fun y => let n := y.2.listing.coin; let i := placeOf y.2; let r' := W.book.records n
    (fun u => ((r, some ⟨y.2, u.1⟩), u.2.2, u.2.1)) <$> fake C Cs W M y.1 y.2 ((r'.map (·.seeds)).getD 0) (((r'.bind (·.masks i)).map (·.2)).getD 0)
      (fun W => (fun r => (Option.join r.1, r.2)) <$> both C Cs cap (.ask n i) W) W
theorem law_sending (x e) : lawWith (last g C Cs cap) (sending C Cs cap key x e s) Bd =
    (stepped (hashOf g) key C Cs cap True x s.desk.book s.vault).bind fun o =>
      lawWith (last g C Cs cap) (tailL o.1.1 (sends o.1.2 e x o.1.1) (s.after o.1.2 o.2)) Bd := by
  rw [sending, lawWith_seq, under_booked, PMF.bind_map]; rfl
theorem law_relaying (x e) (W : Desk R) (hk : ∀ k ∈ B.key, k = key.pub) : lawWith (upper g C Cs cap key) (relaying C Cs cap x e { W with book := B } M) (B, V) =
    (ideal' g C Cs cap key x B V).bind fun o =>
      lawWith (upper g C Cs cap key) (tailR C Cs cap (muted x o.1.1) (sends o.1.2 e x o.1.1) { W with book := o.1.2 } M) (o.1.2, o.2) := by
  rw [relaying, lawWith_seq]; erw [law_both g x { W with book := B } V hk]; rw [PMF.bind_map]
  refine congrArg _ (funext fun o => congrArg (lawWith _ · _) ?_)
  simp only [comp_apply, tailR, ← bind_pure_comp]
  rfl
theorem sends_swap (ρ e) (x : Call p) (r) : sends (R := R) (swap B ρ) e x r = sends B e x r := by cases x <;> rfl
theorem goes_pure {H ans gate} (fair : Fair key ans) (hk : ∀ k ∈ B.key, k = key.pub) {x : Call p} {r B' V'}
    (e : stepBy H C Cs cap ans gate x B V = .pure ((r, B'), V')) : Goes H key C Cs cap ans gate B V x r B' V' :=
  goes (o := ((r, B'), V')) fair hk x V (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
/-- The call behind a label of List or of Answer. -/
theorem sends_kind {e} {x : Call p} {r j l} (u : sends (R := R) B e x r = some (j, l)) : (∀ l', l = .list l' → ∃ n a b c, x = .list j n a b c) ∧
    ∀ l' i π v y, l = .answer l' i π v y → ∃ (n : Name) (r' : Prop), (⟨x, r⟩ : (x : Call p) × x.Reply) = ⟨.answer j n i, r'⟩ ∧ r' ∧
      ∃ o, B.lists j n = some o ∧ o.list = l' := by
  cases x with
  | list j n =>
    rcases r with _ | r
    · cases u
    · obtain ⟨o, -, e⟩ := Option.map_eq_some_iff.1 u; cases e; exact ⟨fun _ _ => ⟨_, _, _, _, rfl⟩, nofun⟩
  | mask j n i =>
    rcases r with _ | r
    · cases u
    · obtain ⟨o, -, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨π, -, e⟩ := Option.bind_eq_some_iff.1 u; cases e; exact ⟨nofun, nofun⟩
  | «open» | respond =>
    simp only [sends] at u; split_ifs at u
    obtain ⟨o, -, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨π, -, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 u
    cases e; exact ⟨nofun, nofun⟩
  | answer j n i =>
    simp only [sends] at u; split_ifs at u with h
    obtain ⟨o, a, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨π, -, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 u
    cases e; exact ⟨nofun, fun _ _ _ _ _ e => by cases e; exact ⟨n, r, rfl, h, o, a, rfl⟩⟩
  | _ => cases u

variable (G : Given g C C' Cs cap key) (t : Tied C Cs cap key s Bd M B V)
include G t
/-- The message under a label, on the seeds `e`. -/
theorem tail_sent {B' V' ρ j l} (r : β) (e) (al : Bd.Allows C Cs cap (.send j l)) (i : Inv C Cs cap key (s.after (swap B' ρ) (flat V')) (joins Bd j l))
    (sm : Same ρ B'.records) (st : B'.committed = B.committed ∧ V'.noise = V.noise) (k : Known Cs key B' V'.items (settledBy C Cs Bd j l e) Bd.released)
    (he : Last Cs M j l → (∃ l', l = .list l') → e = ((B'.records l.listing.coin).map (·.seeds)).getD 0)
    (hv : ∀ l' n π v y, l = .answer l' n π v y → ∀ r, B'.records l'.coin = some r → r.verdicts n = none) :
    Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel C Cs cap key (a.1.2, a.2) (b.1.2, b.2)) 1 0
      ((lockSent g C Cs Bd j l e).map fun u => (((r, some (⟨l, u.1⟩ : Message R)), s.after (swap B' ρ) (flat V')), u.2))
      (lawWith (upper g C Cs cap key) (tailR C Cs cap r (some (j, l)) { s.desk with book := B' } M) (B', V')) := by
  simp only [tailR, Option.elim, lawWith_map]
  exact Coupled.map ((sent G al i rfl sm rfl (by rw [st.1, st.2]; exact t.noise) t.notes t.images k he hv).mono
    (fun a b ⟨c, d⟩ => ⟨by simp only [c], d⟩) le_rfl le_rfl)
/-- What follows a step that completes no list. -/
theorem tail {B' V' ρ} (r : β) (o : Option (p.Holder × Label R))
    (kp : match o with
      | none => Inv C Cs cap key (s.after (swap B' ρ) (flat V')) Bd
      | some (j, l) => Bd.Allows C Cs cap (.send j l) ∧ Inv C Cs cap key (s.after (swap B' ρ) (flat V')) (joins Bd j l))
    (sm : Same ρ B'.records) (st : B'.committed = B.committed ∧ V'.noise = V.noise) (k : Known Cs key B' V'.items Bd.settled Bd.released)
    (nl : ∀ j l, o = some (j, .list l) → ¬ B'.Agreed Cs l (.list l))
    (hv : ∀ j l' n π v y, o = some (j, .answer l' n π v y) → ∀ r, B'.records l'.coin = some r → r.verdicts n = none) :
    Pair g C Cs cap key (tailL r o (s.after (swap B' ρ) (flat V'))) Bd (tailR C Cs cap r o { s.desk with book := B' } M) B' V' := by
  rcases o with _ | ⟨j, l⟩
  · exact .pure ⟨rfl, rfl, t.after kp sm st t.notes rfl rfl k⟩
  have who : Bd.who = M.who := (congrArg Notes.who t.notes :)
  have no : ¬ (l = .list l.listing ∧ (l.listing.signers \ Cs).erase j ⊆ Bd.who l) := fun ⟨a, b⟩ => nl j l.listing (by rw [← a]) fun x hx => by
    refine (kp.2.2.lists x l.listing).1 ?_
    simp only [joins, ← a, update_self, mem_insert]
    exact or_iff_not_imp_left.2 fun u => b (mem_erase.2 ⟨u, hx⟩)
  simp only [Pair, tailL, Option.elim, lawWith_map, last_send kp.1, PMF.map_bind]
  refine coupled_left _ fun u _ => tail_sent G t r _ kp.1 kp.2 sm st ?_ (fun a ⟨l', b⟩ => (no ⟨by rw [b]; rfl, who ▸ a.2⟩).elim)
    fun l' n π v y e => hv j l' n π v y (by rw [e])
  rwa [settledBy, if_neg fun a => no ⟨a.1, a.2.1⟩]

/-- A call that reads no record and has no test. -/
theorem send_blind {x : Call p} (hx : Blind x) (hk : x ≠ .key) (hc : ∀ a u, x ≠ .commit a u) (ht : ∀ j b w c, x ≠ .take j b w c) (hl : B.Lets x) (e) :
    Pair g C Cs cap key (sending C Cs cap key x e s) Bd (relaying C Cs cap x e { s.desk with book := B } M) B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  have j := joint_blind (H := hashOf g) (key := key) (C := C) (Cs := Cs) (cap := cap) hx hc (iff_of_true trivial hl) ρ V
  rw [← bk, ← t.vault] at j
  rw [Pair, law_sending, law_relaying x e _ t.pub, j, PMF.bind_map]
  refine coupled_binds _ fun o ho => ?_
  have go := goes (fair_true key) t.pub x V ho
  have na (n i) : x ≠ .ask n i := by rintro rfl; exact hx
  have kp := G.keeps.step s Bd True x _ _ _ e t.inv hk hc na (fun j b w c u => (ht j b w c u).elim) (goes (fair_half key) t.inv.1.pub x _ (mem_map j ho))
  obtain ⟨rc, k⟩ := t.known.goes t.loc (fair_true key) (t.made G) go (by cases x <;> first | exact hx.elim | exact id)
  have mu : muted x o.1.1 = o.1.1 := by cases x <;> first | exact hx.elim | rfl
  simp only [comp_apply, sends_swap, mu] at kp ⊢
  refine tail G t _ _ kp (rc ▸ sm) (go.still hc) k (fun j l u => ?_) fun j l n π v y u r hr => ?_
  · obtain ⟨_, _, _, _, rfl⟩ := (sends_kind u).1 l rfl; exact hx.elim
  · obtain ⟨m, r', a, b, o', c, rfl⟩ := (sends_kind u).2 _ _ _ _ _ rfl
    obtain ⟨rfl, a⟩ := Sigma.mk.inj a
    generalize o.1.1 = r₀, o.1.2 = B', o.2 = V' at go rc hr a c
    obtain rfl := eq_of_heq a
    clear a
    cases go with
    | answer h₁ h₂ _ d =>
      have op := t.loc.opened _ _ _ h₁
      rw [answered_lists, if_pos ⟨rfl, rfl⟩] at c
      cases c
      rw [rc] at hr
      by_contra w
      obtain ⟨z, -, ag⟩ := (t.known.verdicts _ r n hr).2 w
      obtain ⟨r', q, rl⟩ := t.known.masked _ _ _ _ ((op.masks _ _).2 h₂)
      obtain rfl : r' = r := Option.some.inj (q.symm.trans hr)
      rw [rl] at ag
      exact d ((op.answers ..).1 (ag _ (t.loc.listed _ _ op.called).signs.1)).1
    | refused | failed => exact b.elim

omit G t in
theorem finish_swap {ρ} (sm : Same ρ B.records) (d j n o π) : let a := finish Cs (fun _ => 0) (swap B ρ) j n o π; let b := finish Cs d B j n o π
    a.1 = muted (p := p) (.mask j n o.picks.length) b.1 ∧ ∃ ρ, a.2 = swap b.2 ρ ∧ Same ρ b.2.records := by
  rcases π with _ | π
  · exact ⟨rfl, ρ, rfl, sm⟩
  simp only [finish, show (swap B ρ).records n = ρ n from rfl]
  have := sm n
  cases e : B.records n with
  | none => rw [this.2 e]; exact ⟨rfl, ρ, rfl, sm⟩
  | some r =>
    obtain ⟨r', e'⟩ := Option.ne_none_iff_exists'.1 (mt this.1 (by simp [e]))
    rw [e']; dsimp only [Option.elim]
    by_cases b : (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π)
    · erw [if_pos b, if_pos b]; exact ⟨rfl, _, rfl, sm.update _ _ _⟩
    · erw [if_neg b, if_neg b]; exact ⟨rfl, ρ, rfl, sm⟩
/-- Both runs of a call come from one draw. -/
def Joint (g : (z : U R) → UV R z) (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key) (x : Call p) (B : Book p)
    (ρ : Name → Option (Record p)) (V : Vault p) : Prop :=
  ∃ (γ : Type) (ν : PMF γ) (a b : γ → (x.Reply × Book p) × Vault p), ideal' g C Cs cap key x B V = ν.map a ∧
    stepped (hashOf g) key C Cs cap True x (swap B ρ) (flat V) = ν.map b ∧
    ∀ y, (b y).2 = flat (a y).2 ∧ (b y).1.1 = muted x (a y).1.1 ∧ ∃ ρ, (b y).1.2 = swap (a y).1.2 ρ ∧ Same ρ (a y).1.2.records
omit G t in
theorem joint_mask (pub : ∀ k ∈ B.key, k = key.pub) {ρ} (sm : Same ρ B.records) (j n i) : Joint g C Cs cap key (.mask j n i) B ρ V := by
  have one (B' : Book p) (rc : B'.records = B.records) (u : ∀ gate, Book.step C Cs cap gate (.mask j n i) B = pure (none, B'))
      (w : Book.step C Cs cap True (.mask j n i) (swap B ρ) = pure (none, swap B' ρ)) : Joint g C Cs cap key (.mask j n i) B ρ V :=
    ⟨Unit, .pure (), fun _ => ((none, B'), V), fun _ => ((none, swap B' ρ), flat V), by rw [ideal', stepBy, u, PMF.pure_map]; rfl,
      by rw [stepped, stepBy, w, PMF.pure_map]; rfl, fun _ => ⟨rfl, rfl, ρ, rfl, rc ▸ sm⟩⟩
  rcases hk : B.key with _ | k
  · exact one B rfl (fun _ => by simp only [Book.step, hk]; rfl) (by simp only [Book.step, show (swap B ρ).key = none from hk]; rfl)
  obtain rfl := pub k hk
  rcases ho : B.lists j n with _ | o
  · exact one B rfl (fun _ => by simp only [Book.step, hk, act, ho]; rfl)
      (by simp only [Book.step, show (swap B ρ).key = _ from hk, act, show (swap B ρ).lists j n = _ from ho]; rfl)
  by_cases u : o.seeds ≠ none ∧ i = o.picks.length ∧ i < o.list.positions.length
  swap
  · exact one (B.close j n) rfl (fun _ => mask_shut (by simp [hk]) ho u) (mask_shut (B := swap B ρ) (show B.key ≠ none by simp [hk]) ho u)
  obtain ⟨u, rfl, lt⟩ := u
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 u
  refine ⟨_, Vault.answer key (.plus c o.list o.picks.length) V,
    fun y => (finish Cs (fun π => numberOf key y.2.items o.list o.picks.length π) B j n o (pickOn (hashOf g) key o.list o.picks.length y.1), y.2),
    fun y => (finish Cs (fun _ => 0) (swap B ρ) j n o (pickOn (hashOf g) key o.list o.picks.length y.1), flat y.2),
    law_mask (fun _ _ _ _ => rfl) (fun V a κ c => MoulinTables.statistic key.2 (V.items.nonces a) c + (V.items.kits κ).mask) (fun _ _ _ _ => rfl) hk ho hc lt V,
    ?_, fun y => ⟨rfl, finish_swap sm ..⟩⟩
  rw [stepped, law_mask (B := swap B ρ) (ans := half key) (fun _ _ _ _ => rfl) (fun _ _ _ _ => 0) (fun _ _ _ _ => rfl) hk ho hc lt]
  exact (congrArg (PMF.map _) (answer_flat (y := .plus c o.list o.picks.length) rfl V)).trans (PMF.map_comp ..)
theorem send_mask (j n i e) :
    Pair g C Cs cap key (sending C Cs cap key (.mask j n i) e s) Bd (relaying C Cs cap (.mask j n i) e { s.desk with book := B } M) B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  obtain ⟨γ, ν, a, b, e₁, e₂, h⟩ := joint_mask (g := g) (C := C) (Cs := Cs) (cap := cap) (V := V) t.pub sm j n i
  rw [← bk, ← t.vault] at e₂
  rw [Pair, law_sending, law_relaying _ e _ t.pub, e₁, e₂, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun y hy => ?_
  have go := goes (fair_true key) t.pub _ V (mem_map e₁ hy)
  have kp := G.keeps.step s Bd True (.mask j n i) _ _ _ e t.inv nofun nofun nofun nofun (goes (fair_half key) t.inv.1.pub _ _ (mem_map e₂ hy))
  obtain ⟨h₁, h₂, ρ', h₃, h₄⟩ := h y
  have sd : sends (R := R) (b y).1.2 e (.mask j n i) (b y).1.1 = sends (a y).1.2 e (.mask j n i) (a y).1.1 := by
    rw [h₂, h₃, sends_swap]; rcases (a y).1.1 with _ | _ <;> rfl
  simp only [comp_apply, sd] at kp ⊢
  rw [h₁, h₂, h₃] at *
  refine tail G t _ _ kp h₄ (go.still nofun) ?_ (fun j l u => ?_) fun j l n π v z u => ?_
  · generalize (a y).1.1 = r, (a y).1.2 = B', (a y).2 = V' at go
    by_cases q : Loud (.mask j n i) r
    swap; · exact (t.known.goes t.loc (fair_true key) (t.made G) go q).2
    cases go with
    | masks ho he _ gr _ _ hr ag d =>
      have q : V'.items = V.items := (congrArg Vault.items gr.1 :)
      rw [(Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 d)).1, q]
      exact (t.known.masking t.loc ho (by simp [he]) hr ag).2
    | _ => exact q.elim
  · obtain ⟨_, _, _, _, e⟩ := (sends_kind u).1 l rfl; cases e
  · obtain ⟨_, _, e, -⟩ := (sends_kind u).2 _ _ _ _ _ rfl; cases (Sigma.mk.inj e).1

theorem send_list (j n msg pairs nm) : Pair g C Cs cap key (sending C Cs cap key (.list j n msg pairs nm) 0 s) Bd
    (relaying C Cs cap (.list j n msg pairs (M.found C (B.listing j n msg pairs))) 0 { s.desk with book := B } M) B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  set l := B.listing j n msg pairs
  set named := M.found C l
  have keep {r B'} (e : stepped (hashOf g) key C Cs cap True (.list j n msg pairs nm) s.desk.book s.vault = .pure ((r, B'), s.vault)) :=
    G.keeps.step s Bd True _ r B' s.vault 0 t.inv nofun nofun nofun nofun
      (goes_pure (fair_half key) t.inv.1.pub e)
  have one (r : Option (Option (Seeds p))) (B' : Book p) (hr : ∀ e, r ≠ some (some e))
      (u : Book.step C Cs cap (B.Lets (.list j n msg pairs named)) (.list j n msg pairs named) B = pure (r, B'))
      (w : Book.step C Cs cap True (.list j n msg pairs nm) (swap B ρ) = pure (r, swap B' ρ)) (na : r ≠ none → ¬ B'.Agreed Cs l (.list l) ∧ B' = B.listed j l) :
      Pair g C Cs cap key (sending C Cs cap key (.list j n msg pairs nm) 0 s) Bd (relaying C Cs cap (.list j n msg pairs named) 0 { s.desk with book := B } M) B V := by
    have e₁ : ideal' g C Cs cap key (.list j n msg pairs named) B V = .pure ((r, B'), V) := by rw [ideal', stepBy, u]; rfl
    have e₂ : stepped (hashOf g) key C Cs cap True (.list j n msg pairs nm) s.desk.book s.vault = .pure ((r, swap B' ρ), s.vault) := by
      rw [stepped, stepBy, bk, w]; rfl
    have go := goes_pure (fair_true key) t.pub e₁
    obtain ⟨rc, k⟩ := t.known.goes t.loc (fair_true key) (t.made G) go (by rcases r with _ | _ | e; exacts [id, id, (hr e rfl).elim])
    have kp := keep e₂
    rw [Pair, law_sending, law_relaying _ _ _ t.pub, e₁, e₂, PMF.pure_bind, PMF.pure_bind]
    rw [t.vault] at kp ⊢
    rcases r with _ | _ | e
    · exact tail G t _ none kp (rc ▸ sm) (go.still nofun) k nofun nofun
    · obtain ⟨a, rfl⟩ := na nofun
      have sd (x) : sends (R := R) (B.listed j l) 0 (.list j n msg pairs x) (some none) = some (j, .list l) := by
        simp only [sends, listed_lists]; erw [if_pos ⟨trivial, rfl⟩]; rfl
      simp only [sends_swap, sd] at kp ⊢
      exact tail G t _ _ kp (rc ▸ sm) (go.still nofun) k (fun _ _ u => by cases u; exact a) nofun
    · exact (hr e rfl).elim
  rcases hk : B.key with _ | k
  · exact one none B nofun (by simp only [Book.step, hk]; rfl) (by simp only [Book.step, show (swap B ρ).key = none from hk]; rfl) fun u => (u rfl).elim
  have hk' : (swap B ρ).key = some k := hk
  by_cases u : pairs ≠ [] ∧ pairs.length ≤ 16 ∧ l.items.Nodup ∧ B.mark j (.coin n) = .free ∧ ∀ y ∈ l.items, B.mark j y = .free ∧ B.setOf y = B.setOf (.coin n)
  swap
  · exact one none B nofun (by simp only [Book.step, hk, act]; erw [if_neg u]) (by simp only [Book.step, hk', act]; erw [if_neg u]) fun u => (u rfl).elim
  by_cases w : (B.listed j l).Agreed Cs l (.list l)
  swap
  · exact one (some none) (B.listed j l) nofun (by simp only [Book.step, hk, act]; erw [if_pos u, if_neg w]; rfl)
      (by simp only [Book.step, hk', act]; erw [if_pos u, if_neg w]; rfl) fun _ => ⟨w, rfl⟩
  have e₁ : ideal' g C Cs cap key (.list j n msg pairs named) B V =
      (unif (Seeds p)).map fun y => ((some (some (l.mix C named y)), B.completed j l (l.mix C named y) named.isSome), V) := by
    simp only [ideal', stepBy, Book.step, hk, act]; erw [if_pos u, if_pos w, lawWith_map, law_vault]; exact PMF.map_comp ..
  have e₂ : stepped (hashOf g) key C Cs cap True (.list j n msg pairs nm) s.desk.book s.vault =
      .pure ((some (some 0), (swap B ρ).completed j l 0 nm.isSome), s.vault) := by
    simp only [stepped, stepBy, bk, Book.step, hk', act]; erw [if_pos u, if_pos w, lawWith_map, law_vault]; exact PMF.pure_map ..
  have kp := keep e₂
  have sd (X : Book p) (x e e' c) : sends (R := R) (X.completed j l e c) 0 (.list j n msg pairs x) (some e') = some (j, .list l) := by
    simp only [sends]; erw [listed_lists, if_pos ⟨rfl, rfl⟩]; rfl
  have fd : Bd.found C l = named := by rw [t.notes]; rfl
  rw [sd, t.vault] at kp
  rw [Pair, law_sending, law_relaying _ _ _ t.pub, e₁, e₂, PMF.pure_bind, PMF.bind_map]
  simp only [sd, tailL, Option.elim, lawWith_map, last_send kp.1, PMF.map_bind, t.vault]
  refine coupled_binds _ fun y _ => ?_
  simp only [comp_apply, sd, Label.listing, fd]
  refine tail_sent G t (B' := B.completed j l (l.mix C named y) named.isSome) (ρ := ((swap B ρ).completed j l 0 nm.isSome).records) _ _ kp.1 kp.2
    (sm.update _ _ _) ⟨rfl, rfl⟩ ?_ (fun _ _ => ?_) nofun
  · have := t.known.complete (e := l.mix C named y) (named := named.isSome) t.loc (lists_listing u) w
    have sub : (l.signers \ Cs).erase j ⊆ Bd.who (.list l) := fun x hx => (t.inv.2.lists x l).2 (by
      rw [bk]; exact (listed_called.1 (w x (mem_erase.1 hx).2)).resolve_left fun z => (mem_erase.1 hx).1 z.1)
    simp only [settledBy, Label.listing, fd, sub, true_and]
    convert this
  · erw [note_records, if_pos rfl]; rfl

end OutsideTables.Wire.Ends
