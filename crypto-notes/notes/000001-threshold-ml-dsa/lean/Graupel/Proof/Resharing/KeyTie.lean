import Graupel.Proof.Resharing.KeyVault
open Common Common.Hop
/-! # Graupel across resharing: two runs of the stores, where the second hides keys that the first holds as values -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg Ext)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

theorem Le.each {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (I : Tab V → Tab V' → Prop) {n : ℕ}
    {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z' V' β} {P : Fin n → Tab V' → α → β → Prop}
    (mono : ∀ j U W a b, _root_.Common.Ext U W → P j U a b → P j W a b)
    (step : ∀ j U U', I U U' → Le ν ν' (f j) U (f' j) U' fun a W b W' => I W W' ∧ _root_.Common.Ext U' W' ∧ P j W' a b) :
    ∀ T T', I T T' → Le ν ν' (_root_.Common.each n f) T (_root_.Common.each n f') T' fun a W b W' => I W W' ∧ _root_.Common.Ext T' W' ∧ ∀ j, P j W' (a j) (b j) := by
  induction n with
  | zero => exact fun T T' i => .pure ⟨i, .refl _, fun j => j.elim0⟩
  | succ n ih =>
    refine fun T T' i => (step 0 T T' i).bind fun a U b U' h => ?_
    refine (ih (P := fun j => P j.succ) (fun j => mono j.succ) (fun j => step j.succ) U U' h.1).bind fun a' W b' W' h' => ?_
    exact .pure ⟨h'.1, h.2.1.trans h'.2.1, Fin.cases (mono _ _ _ _ _ h'.2.1 h.2.2) h'.2.2⟩
theorem Le.leaves {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {p : Prog Z V α} {p' : Prog Z' V' β} {T T' P}
    {D : α → Prop} {D' : β → Prop} (h : Le ν ν' p T p' T' P) (d : Leaves D p) (d' : Leaves D' p') :
    Le ν ν' p T p' T' fun a U b U' => P a U b U' ∧ D a ∧ D' b := fun k k' e => by
  have l : wins ν (p >>= k) T ≤ wins ν (p >>= fun a => if D a then k a else Pure.pure false) T := by
    rw [wins_bind, wins_bind]; exact avg_le_avg fun r m => by rw [if_pos (leaves_of_path d r m)]
  have r : wins ν' (p' >>= fun a => if D' a then k' a else Pure.pure true) T' ≤ wins ν' (p' >>= k') T' := by
    rw [wins_bind, wins_bind]; exact avg_le_avg fun r m => by rw [if_pos (leaves_of_path d' r m)]
  refine l.trans ((h _ _ fun a U b U' m => ?_).trans r)
  split_ifs with u w
  · exact e _ _ _ _ ⟨m, u, w⟩
  · exact (PMF.coe_le_one ..).trans_eq (wins_pure true U').symm
  all_goals exact (wins_pure false U).trans_le zero_le
theorem ext_set {T : Tab V} {z} (h : T z = none) (v) : _root_.Common.Ext T (set T z v) := ext_update h v

abbrev TL (L : Line) (CT : Type) := Tab (PrfAsk.Ans (L := L) (CT := CT))
abbrev TR (L : Line) (CT : Type) := Tab (Both.Ans (L := L) (CT := CT))
/-- The level that the right side reads from uniform keys, the names that both sides read from random functions, and the
places where the left side may hold the value of a key that the right side hides. -/
structure Hop (L : Line) (kem : Kem) where
  (level : ℕ) (Ok : Name L kem.CT → Prop) (use : Use L kem.CT (PrfAsk.Ans (L := L) (CT := kem.CT)))
  (ok : ∀ n, Ok n → n.level ≠ level ∧ ∀ o x, use n o x = call (n, x)) (fh fd fs fm : Prop)
variable (H : Hop L kem)
def Hop.Rel (b : Prop) (T' : TR L kem.CT) (h h' : Hidden L kem.CT) : Prop := h = h' ∧ (∀ n, h = .inr n → H.Ok n) ∨
  b ∧ ∃ n y, h' = .inr n ∧ n.level = H.level ∧ T' (.inl n) = some y ∧ h = .inl y
def Hop.Waits (T' : TR L kem.CT) (a b : Slot L kem.CT) : Prop := a.1 = b.1 ∧ H.Rel H.fs T' a.2.1 b.2.1 ∧ a.2.2 = b.2.2
structure Hop.Store (T' : TR L kem.CT) (g g' : Named L kem.CT) : Prop where
  hk : H.Rel H.fh T' g.hk g'.hk
  held : ∀ j, H.Rel H.fd T' (g.held j) (g'.held j)
  rid : g.rid = g'.rid
  sent : ∀ r k, Option.Rel (H.Waits T') (g.sent r k) (g'.sent r k)
  made : ∀ r k, H.Rel H.fm T' (g.made r k) (g'.made r k)
structure Hop.Tie (T' : TR L kem.CT) (v v' : Vault L kem.CT) : Prop where
  (ring : ∀ s, H.Store T' (v.ring s) (v'.ring s)) (caps : v.caps = v'.caps) (coins : v.coins = v'.coins) (ends : v.ends = v'.ends)
  (kept : v.kept = v'.kept)
variable {H} {T U : TL L kem.CT} {T' U' : TR L kem.CT} {b : Prop} {h h' : Hidden L kem.CT} {v v' : Vault L kem.CT}
theorem Hop.Rel.value (y : Key) : H.Rel b T' (.inl y) (.inl y) := .inl ⟨rfl, nofun⟩
theorem Hop.Rel.name {n} (k : H.Ok n) : H.Rel b T' (.inr n) (.inr n) := .inl ⟨rfl, fun _ e => Sum.inr.inj e ▸ k⟩
theorem Hop.Rel.mono (e : _root_.Common.Ext T' U') (k : H.Rel b T' h h') : H.Rel b U' h h' :=
  k.imp_right fun ⟨a, n, y, c, d, f, g⟩ => ⟨a, n, y, c, d, e _ _ f, g⟩
theorem Hop.Rel.eq (k : H.Rel b T' h h') (nb : ¬ b) : h = h' := k.elim (·.1) fun u => (nb u.1).elim
theorem Hop.Tie.mono (e : _root_.Common.Ext T' U') (t : H.Tie T' v v') : H.Tie U' v v' :=
  ⟨fun s => ⟨(t.ring s).hk.mono e, fun j => ((t.ring s).held j).mono e, (t.ring s).rid,
    fun r k => by
      have := (t.ring s).sent r k
      generalize (v.ring s).sent r k = a, (v'.ring s).sent r k = b at this ⊢
      cases this with
      | none => exact .none
      | some u => exact .some ⟨u.1, u.2.1.mono e, u.2.2⟩,
    fun r k => ((t.ring s).made r k).mono e⟩, t.caps, t.coins, t.ends, t.kept⟩
theorem put_rel {γ δ : Type} {P : γ → δ → Prop} {f : ℕ → Number → γ} {f' : ℕ → Number → δ} (e : ∀ r k, P (f r k) (f' r k))
    {r k a b} (n : P a b) (r' k') : P (put f r k a r' k') (put f' r k b r' k') := by
  unfold put
  by_cases c : r' = r
  · subst c; rw [update_self, update_self]
    by_cases d : k' = k
    · subst d; rw [update_self, update_self]; exact n
    · rw [update_of_ne d, update_of_ne d]; exact e ..
  · rw [update_of_ne c, update_of_ne c]; exact e ..
theorem Hop.Tie.ringAt (t : H.Tie T' v v') {s g g'} (n : H.Store T' g g') (s') :
    H.Store T' (update v.ring s g s') (update v'.ring s g' s') := by
  by_cases c : s' = s
  · subst c; rw [update_self, update_self]; exact n
  · rw [update_of_ne c, update_of_ne c]; exact t.ring s'
variable {C : Finset (Seat L)} {s : Seat L}
theorem Hop.Tie.send (t : H.Tie T' v v') {r k y y' x} (n : H.Waits T' y y') :
    H.Tie T' (afterSend C v s r k y x) (afterSend C v' s r k y' x) :=
  ⟨t.ringAt ⟨(t.ring s).hk, (t.ring s).held, (t.ring s).rid, put_rel (t.ring s).sent (.some n), (t.ring s).made⟩,
    by simp only [afterSend, n.1, n.2.2, t.caps], congrArg (x :: ·) t.coins, t.ends, t.kept⟩
theorem Hop.Tie.link (t : H.Tie T' v v') {r me k tid d key key'} (n : H.Rel H.fm T' key key') :
    H.Tie T' (afterLink v s r me k tid d key) (afterLink v' s r me k tid d key') :=
  ⟨t.ringAt ⟨(t.ring s).hk, (t.ring s).held, (t.ring s).rid, put_rel (t.ring s).sent .none, put_rel (t.ring s).made n⟩,
    t.caps, t.coins, congrArg (_ :: _ :: ·) t.ends, t.kept⟩
theorem Hop.Tie.keep (t : H.Tie T' v v') {rid held held'} (n : ∀ j, H.Rel H.fd T' (held j) (held' j)) :
    H.Tie T' (afterKeep v s rid held) (afterKeep v' s rid held') :=
  ⟨t.ringAt ⟨(t.ring s).hk, n, rfl, (t.ring s).sent, (t.ring s).made⟩, t.caps, t.coins, t.ends, congrArg (s :: ·) t.kept⟩

/-! ## Reads of cells that both sides share -/
def Agree (S : PrfAsk L CT → Prop) (T : TL L CT) (T' : TR L CT) : Prop := ∀ c, ¬ S c → T c = T' (.inr c)
/-- From T and T' to U and U', both sides read the same values at cells that P marks and S does not, and nothing else. -/
structure Reads (S P : PrfAsk L CT → Prop) (T : TL L CT) (T' : TR L CT) (U : TL L CT) (U' : TR L CT) : Prop where
  (agree : Agree S U U') (left : ∀ c, ¬ P c ∨ S c → U c = T c) (right : ∀ c, ¬ P c ∨ S c → U' (.inr c) = T' (.inr c))
  (keys : ∀ n, U' (.inl n) = T' (.inl n)) (ext : _root_.Common.Ext T U) (ext' : _root_.Common.Ext T' U')
variable {S P P' : PrfAsk L kem.CT → Prop}
theorem Reads.refl (a : Agree S T T') : Reads S P T T' T T' := ⟨a, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, .refl _, .refl _⟩
theorem Reads.trans {W W'} (a : Reads S P T T' U U') (c : Reads S P U U' W W') : Reads S P T T' W W' :=
  ⟨c.agree, fun x u => (c.left x u).trans (a.left x u), fun x u => (c.right x u).trans (a.right x u),
    fun n => (c.keys n).trans (a.keys n), a.ext.trans c.ext, a.ext'.trans c.ext'⟩
variable (F : Prims E L kem.CT)
theorem ev_le {o o' x} (k : H.Rel b T' h h') (a : Agree S T T') (ns : ∀ n, h = .inr n → ¬ S (n, x) ∧ P (n, x)) :
    Le lawL lawR (ev F H.use h o x) T (ev F (useR F H.level) h' o' x) T' fun y U y' U' => y = y' ∧ Reads S P T T' U U' := by
  rcases k with ⟨rfl, k⟩ | ⟨-, n, y, rfl, l, e, rfl⟩
  · rcases h with y | n
    · exact .pure ⟨rfl, .refl a⟩
    have e1 : ev F H.use (.inr n) o x = call (n, x) := (H.ok n (k n rfl)).2 o x
    have e2 : ev F (useR F H.level) (.inr n) o' x = call (Sum.inr (n, x)) := if_neg (H.ok n (k n rfl)).1
    rw [e1, e2]
    have u := ns n rfl
    cases e : T (n, x) with
    | some y => exact Le.olds (V' := Both.Ans) (z' := Sum.inr (n, x)) e ((a _ u.1).symm.trans e) ⟨rfl, .refl a⟩
    | none =>
      have e' : T' (.inr (n, x)) = none := (a _ u.1).symm.trans e
      refine .fill e e' id (PMF.map_id _) fun y => Le.olds (V' := Both.Ans) (z' := Sum.inr (n, x)) (set_self ..) (set_self ..) ⟨rfl, fun c m => ?_,
        fun c m => set_ne _ _ ?_, fun c m => set_ne _ _ ?_, fun _ => set_ne _ _ nofun, ext_set e _, ext_set e' _⟩
      · by_cases w : c = (n, x)
        · subst w; exact (set_self ..).trans (set_self T' (.inr (n, x)) y).symm
        · exact (set_ne _ _ w).trans ((a c m).trans (set_ne _ _ fun i => w (Sum.inr.inj i)).symm)
      · rintro rfl; exact m.elim (· u.2) u.1
      · rintro ⟨⟩; exact m.elim (· u.2) u.1
  · have e2 : ev F (useR F H.level) (.inr n) o' x = (F.prf · x) <$> call (Sum.inl n) := if_pos l
    rw [e2]
    exact .mapR (Le.callR (V' := Both.Ans) (z := Sum.inl n) e ⟨rfl, .refl a⟩)

/-! ## Calls that run alike on both sides -/
variable (H) in
/-- Both sides have the same encapsulation keys and use hidden keys as H says. -/
structure Hop.Uses (m : Means L kem (PrfAsk.Ans (L := L) (CT := kem.CT))) (m' : Means L kem (Both.Ans (L := L) (CT := kem.CT))) :
    Prop where (use : m.use = H.use) (use' : m'.use = useR F H.level) (ek : m.ek = m'.ek)
variable {F} {m : Means L kem (PrfAsk.Ans (L := L) (CT := kem.CT))} {m' : Means L kem (Both.Ans (L := L) (CT := kem.CT))}
  {a a' : ℕ}
theorem Hop.Uses.ev (M : H.Uses F m m') {o o' x} (k : H.Rel b T' h h') (g : Agree S T T')
    (ns : ∀ n, h = .inr n → ¬ S (n, x) ∧ P (n, x)) :
    Le lawL lawR (Keys.ev F m.use h o x) T (Keys.ev F m'.use h' o' x) T' fun y U y' U' => y = y' ∧ Reads S P T T' U U' := by
  rw [M.use, M.use']; exact ev_le F k g ns
def PlainIn : PrfIn CT → Prop | .base _ | .draw .. | .point .. | .tag _ => True | _ => False
def PlainCall : KeyCall L CT → Prop | .sign .. | .draw .. | .point .. | .tag .. | .test .. => True | _ => False
/-- The vaults differ in the list of tags alone. -/
def Same (v w : Vault L CT) : Prop := w.ring = v.ring ∧ w.caps = v.caps ∧ w.coins = v.coins ∧ w.ends = v.ends ∧ w.kept = v.kept
theorem Hop.Store.coin {g g'} (r : H.Store T' g g') (i me) : ∃ b, H.Rel b T' (coinOf g i me) (coinOf g' i me) := by
  unfold coinOf; split_ifs; exacts [⟨_, r.held i⟩, ⟨_, r.hk⟩]
theorem Hop.Store.key {g g'} (r : H.Store T' g g') (ref) : ∃ b, H.Rel b T' (g.key ref) (g'.key ref) := by
  cases ref; exacts [⟨_, r.held _⟩, ⟨_, r.made ..⟩]
theorem plain_le (M : H.Uses F m m') (t : H.Tie T' v v') (g : Agree S T T') (ns : ∀ n x, PlainIn x → ¬ S (n, x) ∧ P (n, x))
    (x : KeyCall L kem.CT) (hx : PlainCall x) : Le lawL lawR (vault F C a false m (s, x) v) T (vault F C a' false m' (s, x) v') T'
      fun y U y' U' => y.1 = y'.1 ∧ H.Tie U' y.2 y'.2 ∧ Reads S P T T' U U' ∧ Same v y.2 ∧ Same v' y'.2 := by
  have same {v : Vault L kem.CT} : Same v v := ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases x <;> try exact hx.elim
  · rw [vault_sign, vault_sign, (t.ring s).rid]
    exact .map ((M.ev ((t.ring s).held _) g fun n _ => ns n _ (by trivial)).mono fun _ _ _ _ u => ⟨u.1, t.mono u.2.ext', u.2, same, same⟩)
  · obtain ⟨_, k⟩ := (t.ring s).coin s.2 _
    exact .map ((M.ev k g fun n _ => ns n _ (by trivial)).mono fun _ _ _ _ u => ⟨u.1, t.mono u.2.ext', u.2, same, same⟩)
  · exact .map ((M.ev ((t.ring s).made ..) g fun n _ => ns n _ (by trivial)).mono fun _ _ _ _ u => ⟨u.1, t.mono u.2.ext', u.2, same, same⟩)
  · obtain ⟨_, k⟩ := (t.ring s).key ‹_›
    exact .map ((M.ev k g fun n _ => ns n _ (by trivial)).mono fun _ _ _ _ u =>
      have w := t.mono u.2.ext'; ⟨u.1, ⟨w.ring, w.caps, w.coins, w.ends, w.kept⟩, u.2, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  · obtain ⟨_, k⟩ := (t.ring s).key ‹_›
    rw [vault_test, vault_test, if_neg (by simp), if_neg (by simp)]
    exact .map ((M.ev k g fun n _ => ns n _ (by trivial)).mono fun _ _ _ _ u =>
      ⟨congrArg (fun y => decide (y = _)) u.1, t.mono u.2.ext', u.2, same, same⟩)
/-- A capsule whose coins come from the coin key on both sides. -/
theorem send_old (M : H.Uses F m m') (t : H.Tie T' v v') (g : Agree S T T') {r me fresh k tid dest}
    (ns : ∀ n, ¬ S (n, .capsule me fresh k tid) ∧ P (n, .capsule me fresh k tid)) (l : ¬ (3 ≤ a ∧ s ∉ C ∧ dest ∉ C))
    (l' : ¬ (3 ≤ a' ∧ s ∉ C ∧ dest ∉ C)) : Le lawL lawR (vault F C a false m (s, .send r me fresh k tid dest) v) T
      (vault F C a' false m' (s, .send r me fresh k tid dest) v') T' fun y U y' U' => y.1 = y'.1 ∧ H.Tie U' y.2 y'.2 ∧
        Reads S P T T' U U' ∧ ∃ u, y.2 = afterSend C v s r k (y.1, .inl u, dest) (.capsule me fresh k tid) ∧
          y'.2 = afterSend C v' s r k (y.1, .inl u, dest) (.capsule me fresh k tid) := by
  obtain ⟨_, key⟩ := (t.ring s).coin s.2 me
  have four {a : ℕ} (l : ¬ (3 ≤ a ∧ s ∉ C ∧ dest ∉ C)) : ¬ (4 ≤ a ∧ s ∉ C ∧ dest ∉ C) := fun u => l ⟨by omega, u.2⟩
  simp only [vault_send, if_neg l, if_neg l', if_neg (four l), if_neg (four l'), ← M.ek]
  refine .map (.map ((M.ev key g fun n _ => ns n).mono ?_))
  rintro y U _ U' ⟨rfl, u⟩
  exact ⟨rfl, (t.mono u.ext').send ⟨rfl, .value _, rfl⟩, u, _, rfl, rfl⟩
/-- A capsule on fresh coins whose secret is hidden on both sides. -/
theorem send_new (t : H.Tie T' v v') {r me fresh k tid dest} (ok : ∀ c, H.Ok (.capsule c))
    (l : 4 ≤ a) (l' : 4 ≤ a') (shut : s ∉ C ∧ dest ∉ C) {ek} (e : m.enc dest = kem.encaps ek <$> sample (unif Key))
    (e' : m'.enc dest = kem.encaps ek <$> sample (unif Key)) :
    Le lawL lawR (vault F C a false m (s, .send r me fresh k tid dest) v) T
      (vault F C a' false m' (s, .send r me fresh k tid dest) v') T' fun y U y' U' => y.1 = y'.1 ∧ H.Tie U' y.2 y'.2 ∧
        U = T ∧ U' = T' ∧ y.2 = afterSend C v s r k (y.1, .inr (.capsule y.1), dest) (.capsule me fresh k tid) ∧
          y'.2 = afterSend C v' s r k (y.1, .inr (.capsule y.1), dest) (.capsule me fresh k tid) := by
  rw [vault_send, vault_send, if_pos ⟨by omega, shut⟩, if_pos ⟨by omega, shut⟩, e, e']
  simp only [if_pos (And.intro l shut), if_pos (And.intro l' shut)]
  exact .map (Le.draw fun u => .pure ⟨rfl, t.send ⟨rfl, .name (ok _), rfl⟩, rfl, rfl, rfl, rfl⟩)
/-- A link, from the simulation of its key. -/
theorem link_le (t : H.Tie T' v v') {r me k tid got} {X : Slot L kem.CT → Hidden L kem.CT → TL L kem.CT → Hidden L kem.CT → TR L kem.CT → Prop}
    {p : Slot L kem.CT → Prog _ _ (Hidden L kem.CT)} {σ : Type} (keep : σ) (next : Slot L kem.CT → Hidden L kem.CT → σ)
    (key : ∀ y y', (v.ring s).sent r k = some y → s ∉ C → H.Waits T' y y' → Le lawL lawR (p y) T
      (linkKey F a' m' v'.caps s me k tid got y'.1 y'.2.1) T' fun h U h' U' => _root_.Common.Ext T' U' ∧ H.Rel H.fm U' h h' ∧ X y h U h' U') :
    Le lawL lawR ((((v.ring s).sent r k).filter fun _ => s ∉ C).elim (pure keep) fun y => next y <$> p y) T
      (vault F C a' false m' (s, .link r me k tid got) v') T' fun y U y' U' => y = keep ∧ y'.2 = v' ∧ U = T ∧ U' = T' ∨
        ∃ z h h', (v.ring s).sent r k = some z ∧ s ∉ C ∧ y = next z h ∧ y'.2 = afterLink v' s r me k tid z.2.2 h' ∧
          H.Tie U' (afterLink v s r me k tid z.2.2 h) y'.2 ∧ X z h U h' U' := by
  rw [vault_link]
  have w := (t.ring s).sent r k
  by_cases c : s ∈ C
  · simp only [Option.filter_eq_none_iff.2 fun _ _ => (by simpa using c : ¬ decide (s ∉ C) = true), Option.elim]
    exact .pure (.inl ⟨rfl, rfl, rfl, rfl⟩)
  generalize e : (v.ring s).sent r k = y, (v'.ring s).sent r k = y' at w key
  cases w with
  | none => exact .pure (.inl ⟨rfl, rfl, rfl, rfl⟩)
  | some u =>
    simp only [Option.filter_some, c, not_false_eq_true, decide_true, if_true, Option.elim]
    refine .map ((key _ _ rfl c u).mono fun h U h' U' n => .inr ⟨_, h, h', rfl, trivial, rfl, by rw [u.2.2], ?_, n.2.2⟩)
    rw [u.2.2]; exact (t.mono n.1).link n.2.1
theorem halves_le (M : H.Uses F m m') (g : Agree S T T') {me k tid c got mine mine' theirs theirs' b'}
    (k₁ : H.Rel b T' mine mine') (k₂ : H.Rel b' T' theirs theirs')
    (n₁ : ∀ n, mine = .inr n → ¬ S (n, half me k tid c got me k) ∧ P (n, half me k tid c got me k))
    (n₂ : ∀ n, theirs = .inr n → ¬ S (n, half me k tid c got k me) ∧ P (n, half me k tid c got k me)) :
    Le lawL lawR (halves F m me k tid c got mine theirs) T (halves F m' me k tid c got mine' theirs') T' fun h U h' U' =>
      (∃ y, h = .inl y ∧ h' = .inl y) ∧ Reads S P T T' U U' :=
  (M.ev k₁ g n₁).bind fun _ _ _ _ u => (M.ev (k₂.mono u.2.ext') u.2.agree n₂).bind fun _ _ _ _ w =>
    .pure ⟨⟨_, rfl, by rw [u.1, w.1]⟩, u.2.trans w.2⟩
/-- A link where both sides take the same branches. -/
theorem link_same (M : H.Uses F m m') (t : H.Tie T' v v') (ag : Agree S T T') {r me k tid got y} (four : 4 ≤ a ↔ 4 ≤ a')
    (dec : s ∉ C → m.dec s got = pure y ∧ m'.dec s got = pure y)
    (five : ∀ z z', (v.ring s).sent r k = some z → H.Waits T' z z' →
      ((5 ≤ a ∧ z.2.1.isRight ∧ me ≠ k) ↔ (5 ≤ a' ∧ z'.2.1.isRight ∧ me ≠ k)))
    (ok : ∀ n, n.level = 4 ∨ n.level = 5 → n.level ≤ a → H.Ok n)
    (ns : ∀ z, (v.ring s).sent r k = some z → s ∉ C → ¬ (5 ≤ a ∧ z.2.1.isRight ∧ me ≠ k) →
      (∀ n, z.2.1 = .inr n → ¬ S (n, half me k tid z.1 got me k) ∧ P (n, half me k tid z.1 got me k)) ∧
      (4 ≤ a → (s, got) ∈ v.caps → ¬ S (.capsule got, half me k tid z.1 got k me) ∧ P (.capsule got, half me k tid z.1 got k me))) :
    Le lawL lawR (vault F C a false m (s, .link r me k tid got) v) T (vault F C a' false m' (s, .link r me k tid got) v') T'
      fun y U y' U' => H.Tie U' y.2 y'.2 ∧ Reads S P T T' U U' := by
  rw [vault_link]
  refine (link_le t (X := fun _ _ U _ U' => Reads S P T T' U U') ((), v) _ fun z z' e c w => ?_).mono ?_
  · rw [linkKey, linkKey, ← w.1, ← t.caps]
    by_cases u : 5 ≤ a ∧ z.2.1.isRight ∧ me ≠ k
    · rw [if_pos u, if_pos ((five z z' e w).1 u)]
      exact .pure ⟨.refl _, .name (ok _ (.inr rfl) u.1), .refl ag⟩
    rw [if_neg u, if_neg (mt (five z z' e w).2 u)]
    have fin {x x'} (k₂ : H.Rel False T' x x') (n₂) := (halves_le M ag w.2.1 k₂ (ns z e c u).1 n₂).mono
      (P' := fun h U h' U' => _root_.Common.Ext T' U' ∧ H.Rel H.fm U' h h' ∧ Reads S P T T' U U')
      fun _ _ _ _ ⟨⟨_, i, j⟩, d⟩ => ⟨d.ext', by rw [i, j]; exact .value _, d⟩
    by_cases o : 4 ≤ a ∧ (s, got) ∈ v.caps
    · rw [if_pos o, if_pos ⟨four.1 o.1, o.2⟩]
      exact fin (.name (ok _ (.inl rfl) o.1)) fun n i => Sum.inr.inj i ▸ (ns z e c u).2 o.1 o.2
    · rw [if_neg o, if_neg fun i => o ⟨four.2 i.1, i.2⟩, (dec c).1, (dec c).2]
      exact fin (.value y) nofun
  · rintro _ U y' U' (⟨rfl, i, rfl, rfl⟩ | ⟨z, h, h', -, -, rfl, -, i, j⟩)
    exacts [⟨i ▸ t, .refl ag⟩, ⟨i, j⟩]
theorem keepKey_low {m : Means L kem V} (l : a ≠ 6) {g r rid handle share N j} (n : j ≠ s.2) :
    keepKey F C a m g s r rid handle share N j =
    .inl <$> ev F m.use (g.made r (newNo j)) none (.stored rid (min s.2 j) (max s.2 j)) := by
  rw [keepKey, if_neg n, decide_eq_false l]; split
  · rename_i u; cases u
  · rfl
theorem Hop.Store.record {g g'} (t : H.Store T' g g') (h : s ∉ C → ¬ H.fm) {r rid share N} :
    g.record F C s r rid share N = g'.record F C s r rid share N := by
  unfold Named.record
  split_ifs with c
  exacts [rfl, by simp only [fun k => (t.made r k).eq (h c)]]
/-- The coin key of a new share, where both sides take the same branch. -/
theorem own_le (M : H.Uses F m m') {g g'} (t : H.Store T' g g') (ag : Agree S T T') {r rid handle share N}
    (same : 2 ≤ a ↔ 2 ≤ a') (ok : 2 ≤ a → H.Ok (.coin s handle)) (low : ¬ 2 ≤ a → ¬ H.fm)
    (ns : ∀ n x, ¬ S (n, .coinKey handle x) ∧ P (n, .coinKey handle x)) :
    Le lawL lawR (keepKey F C a m g s r rid handle share N s.2) T (keepKey F C a' m' g' s r rid handle share N s.2) T'
      fun h U h' U' => Reads S P T T' U U' ∧ H.Rel H.fd U' h h' := by
  rw [keepKey, keepKey, if_pos rfl, if_pos rfl]
  by_cases c : 2 ≤ a ∧ s ∉ C
  · rw [if_pos c, if_pos ⟨same.1 c.1, c.2⟩]; exact .pure ⟨.refl ag, .name (ok c.1)⟩
  · rw [if_neg c, if_neg fun u => c ⟨same.2 u.1, u.2⟩, ← t.record fun u => low fun l => c ⟨l, u⟩]
    exact .map ((M.ev t.hk ag fun n _ => ns n _).mono fun _ _ _ _ u => ⟨u.2, u.1 ▸ .value _⟩)
theorem pair_le (M : H.Uses F m m') {g g'} (t : H.Store T' g g') (ag : Agree S T T') {r rid handle share N j} (n : j ≠ s.2) (l : a ≠ 6)
    (l' : a' ≠ 6) (ns : ∀ n x y z, ¬ S (n, .stored x y z) ∧ P (n, .stored x y z)) :
    Le lawL lawR (keepKey F C a m g s r rid handle share N j) T (keepKey F C a' m' g' s r rid handle share N j) T'
      fun h U h' U' => Reads S P T T' U U' ∧ H.Rel H.fd U' h h' := by
  rw [keepKey_low l n, keepKey_low l' n]
  exact .map ((M.ev (t.made ..) ag fun n _ => ns ..).mono fun _ _ _ _ u => ⟨u.2, u.1 ▸ .value _⟩)
/-- A call of keep, from the simulation of each key. -/
theorem keep_le (t : H.Tie T' v v') {r rid handle share N} (I : TL L kem.CT → TR L kem.CT → Prop) (i : I T T')
    (key : ∀ j U U', I U U' → _root_.Common.Ext T' U' → Le lawL lawR (keepKey F C a m (v.ring s) s r rid handle share N j) U
      (keepKey F C a' m' (v'.ring s) s r rid handle share N j) U' fun h W h' W' => I W W' ∧ _root_.Common.Ext U' W' ∧ H.Rel H.fd W' h h') :
    Le lawL lawR (vault F C a false m (s, .keep r rid handle share N) v) T
      (vault F C a' false m' (s, .keep r rid handle share N) v') T'
      fun y U y' U' => H.Tie U' y.2 y'.2 ∧ I U U' ∧ ∃ held held', y.2 = afterKeep v s rid held ∧ y'.2 = afterKeep v' s rid held' := by
  rw [vault_keep, vault_keep]
  refine .map ((Le.each (fun U U' => I U U' ∧ _root_.Common.Ext T' U') (P := fun _ U' h h' => H.Rel H.fd U' h h') (fun _ _ _ _ _ e k => k.mono e)
    (fun j U U' u => (key j U U' u.1 u.2).mono fun _ _ _ _ w => ⟨⟨w.1, u.2.trans w.2.1⟩, w.2⟩) T T' ⟨i, .refl _⟩).mono ?_)
  exact fun _ _ _ _ u => ⟨(t.mono u.2.1).keep u.2.2, u.1.1, _, _, rfl, rfl⟩
/-- A call of keep where both sides take the same branches. -/
theorem keep_same (M : H.Uses F m m') (t : H.Tie T' v v') (ag : Agree S T T') {r rid handle share N} (l : a ≠ 6) (l' : a' ≠ 6)
    (same : 2 ≤ a ↔ 2 ≤ a') (ok : 2 ≤ a → H.Ok (.coin s handle)) (low : ¬ 2 ≤ a → ¬ H.fm)
    (ns : ∀ n x, ¬ S (n, .coinKey handle x) ∧ P (n, .coinKey handle x)) (ns' : ∀ n x y z, ¬ S (n, .stored x y z) ∧ P (n, .stored x y z)) :
    Le lawL lawR (vault F C a false m (s, .keep r rid handle share N) v) T
      (vault F C a' false m' (s, .keep r rid handle share N) v') T'
      fun y U y' U' => H.Tie U' y.2 y'.2 ∧ Reads S P T T' U U' ∧
        ∃ held held', y.2 = afterKeep v s rid held ∧ y'.2 = afterKeep v' s rid held' := by
  refine keep_le t (Reads S P T T') (.refl ag) fun j U U' u e => ?_
  by_cases c : j = s.2
  · subst c
    exact (own_le M ((t.mono e).ring s) u.agree same ok low ns).mono fun _ _ _ _ w => ⟨u.trans w.1, w.1.ext', w.2⟩
  · exact (pair_le M ((t.mono e).ring s) u.agree c l l' ns').mono fun _ _ _ _ w => ⟨u.trans w.1, w.1.ext', w.2⟩
theorem Hop.Tie.fin (t : H.Tie T' v v') (x : Bool) : (fitting x v = true → fitting x v' = true) ∧ (sound x v = true → sound x v' = true) := by
  have e : v.Fits → v'.Fits := by unfold Vault.Fits; rw [t.coins, t.ends, t.kept]; exact id
  simp only [fitting, sound, Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1, decide_eq_true (e (of_decide_eq_true h.2))⟩,
    fun h => ⟨h.1, decide_eq_true ⟨e (of_decide_eq_true h.2).1, t.caps ▸ (of_decide_eq_true h.2).2⟩⟩⟩
end Graupel.Reshare.Keys
