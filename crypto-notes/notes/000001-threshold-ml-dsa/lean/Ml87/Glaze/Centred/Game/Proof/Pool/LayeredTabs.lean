import Ml87.Glaze.Centred.Game.Proof.Pool.Flat
import Ml87.Glaze.Game.Proof.Pool.LayeredRules
-- A copy of `Glaze.Centred.Game.Proof.Pool.LayeredTabs` at the constants of ML-DSA-87.
/-! # One table of oracles against the tables of the three parts -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

abbrev Keys (Γ : Setting) := Party Γ.ρ → Party Γ.ρ → B32
abbrev Table (Γ : Setting) := Tab (Hashes₂ Γ)
abbrev Names (Γ : Setting) := Name Γ → Option B32
def laws : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → PMF (Hashes₂ Γ y) | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
/-- What answers the calls of a party or of the network in the game. -/
def bot (c : Option (Party Γ.ρ)) : Host _ (Two (Hashes₂ Γ) (Ask₂.Ans (Γ := Γ))) (Ideal Γ × Table Γ)
  | .inl y, s => (ro laws y s.2).map fun r => (r.1, s.1, r.2)
  | .inr x, s => (ideal₂ (· ∈ C) c x s.1).map fun r => (r.1, r.2, s.2)
/-- The coins over the base, with all switches off. -/
abbrev low : Host _ (Two (CoinOp.Ans (Γ := Γ)) (Rest.Ans (Γ := Γ))) (CoinSt Γ × BaseSt Γ) := lower C false false false
theorem bot_link (i : Party Γ.ρ) : under (ro laws) ((scheme₂ Γ).link (· ∈ C) i) = bot C (some i) := by
  funext y s
  cases y <;> simp only [under, bot, Scheme.link, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl
theorem bot_ora (i : Option (Party Γ.ρ)) (y) (z : Ideal Γ) (T : Table Γ) :
    lawWith (bot C i) (call (.inl y)) (z, T) = ((T y).elim (laws y) .pure).map fun v => (v, z, put T y v) := by
  rw [lawWith_call]; simp only [bot, ro_eq, PMF.map_comp]; rfl
theorem bot_ask (i : Option (Party Γ.ρ)) (x) (z : Ideal Γ) (T : Table Γ) :
    lawWith (bot C i) (ask₂ x) (z, T) = (ideal₂ (· ∈ C) i x z).map fun r => (r.1, r.2, T) := lawWith_call ..
theorem low_rest (x : Rest Γ) (c : CoinSt Γ) (b : BaseSt Γ) :
    lawWith (low C) (call (.inr x)) (c, b) = (base C false false (.inr x) b).map fun r => (r.1, c, r.2) := by
  rw [low, lower, law_under]; simp only [coinLayer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem low_keyed (x : KeyOp Γ) (c : CoinSt Γ) (b : BaseSt Γ) :
    lawWith (low C) (keyed x) (c, b) = (keyHost C false x b.1).map fun r => (r.1, c, r.2, b.2) := by
  rw [keyed, low_rest]; simp only [base, PMF.map_comp]; rfl
theorem low_sec (x : SecOp Γ) (c : CoinSt Γ) (b : BaseSt Γ) :
    lawWith (low C) (sec x) (c, b) = (secHost x b.2.1).map fun r => (r.1, c, b.1, r.2, b.2.2) := by
  rw [sec, low_rest]; simp only [base, PMF.map_comp]; rfl
theorem low_toss (x : TossOp Γ) (c : CoinSt Γ) (b : BaseSt Γ) :
    lawWith (low C) (toss x) (c, b) = (tossHost false x b.2.2).map fun r => (r.1, c, b.1, b.2.1, r.2) := by
  rw [toss, low_rest]; simp only [base, PMF.map_comp]; rfl
theorem low_coin (x : CoinOp Γ) (c : CoinSt Γ) (b : BaseSt Γ) : lawWith (low C) (coin x) (c, b) =
    (lawWith (base C false false) (coinLayer (R := Rest.Ans) C false (.inl x) c) b).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [coin, low, lower, law_under]

/-- The oracles of the pool, read from the part that holds each. -/
def view (b : BaseSt Γ) : (z : Ora₂ Γ) → Option z.Ans
  | .tossCommit id i s => b.2.1.table ((0, id, i), 0, s)
  | .checkCommit id i s => b.2.1.table ((1, id, i), 0, s)
  | .shareCommit id i x s => b.2.1.table ((2, id, i), x, s)
  | .pads key id a l n => b.1.pub (.pads key id a l n)
  | .checkPad key id v a l => b.1.pub (.checkPad key id v a l)
  | z => b.2.2.table z
structure Tabs (K : Keys Γ) (H : Bytes → Option Out) (N : Names Γ) (T : Table Γ) (b : BaseSt Γ) : Prop where
  key : b.1.K = K
  names : b.2.1.names = N
  tossed : b.2.2.tossed = fun _ => none
  hash : ∀ x, T (.inl x) = H x
  ora : ∀ z, T (.inr (.inl z)) = b.1.ora z
  pool : ∀ z, T (.inr (.inr z)) = view b z
/-- The table keeps its values. -/
def Grow (T T' : Table Γ) : Prop := ∀ y v, T y = some v → T' y = some v
theorem Grow.refl (T : Table Γ) : Grow T T := fun _ _ h => h
theorem Grow.trans {T T' T'' : Table Γ} (a : Grow T T') (b : Grow T' T'') : Grow T T'' := fun _ _ h => b _ _ (a _ _ h)
theorem Grow.cell {T : Table Γ} {y l v} (h : v ∈ ((T y).elim l PMF.pure).support) : Grow T (put T y v) := fun y' w e => by
  by_cases a : y' = y
  · subst a; rw [put_self, mem_cell h e]
  · rwa [put_ne a]
variable {C} {K : Keys Γ} {H : Bytes → Option Out} {N : Names Γ} {T : Table Γ} {b b' : BaseSt Γ}
theorem Tabs.read (t : Tabs K H N T b) {z : Ora₂ Γ} {v : z.Ans} (e : view b' = put (view b) z v) (k : b'.1.K = b.1.K)
    (o : b'.1.ora = b.1.ora) (n : b'.2.1.names = b.2.1.names) (s : b'.2.2.tossed = b.2.2.tossed) :
    Tabs K H N (put T (.inr (.inr z)) v) b' where
  key := k.trans t.key
  names := n.trans t.names
  tossed := s.trans t.tossed
  hash x := by rw [put_ne (by simp), t.hash]
  ora y := by rw [put_ne (by simp), t.ora, o]
  pool y := by
    rw [e]; by_cases a : y = z
    · subst a; rw [put_self, put_self]
    · rw [put_ne a, put_ne (by simpa using a), t.pool]
def asked (b : BaseSt Γ) (x : Point Γ) (v : Dig) : BaseSt Γ :=
  (b.1, { b.2.1 with table := put (V := fun _ => Dig) b.2.1.table x v, seen := update b.2.1.seen x (some v) }, b.2.2)
def shown (b : BaseSt Γ) (z : Ora₂ Γ) (v : z.Ans) : BaseSt Γ := ({ b.1 with pub := put b.1.pub z v }, b.2)
def thrown (b : BaseSt Γ) (z : Ora₂ Γ) (v : z.Ans) (f : Prop) : BaseSt Γ :=
  (b.1, b.2.1, { b.2.2 with table := put b.2.2.table z v, total := f })
theorem low_ask (x : Point Γ) (c : CoinSt Γ) (b : BaseSt Γ) : lawWith (low C) (sec (.ask x)) (c, b) =
    ((b.2.1.table x).elim (Common.unif Dig) .pure).map fun v => (v, c, asked b x v) := by
  rw [low_sec]; simp only [secHost, ro_eq, PMF.map_comp]; rfl
theorem low_pub (z : Ora₂ Γ) (c : CoinSt Γ) (b : BaseSt Γ) : lawWith (low C) (keyed (.pub z)) (c, b) =
    ((b.1.pub z).elim z.law .pure).map fun v => (v, c, shown b z v) := by
  rw [low_keyed]; simp only [keyHost, KeySt.readPub, ro_eq, PMF.map_comp]; rfl
theorem low_read (z : Ora₂ Γ) (c : CoinSt Γ) (b : BaseSt Γ) (s : b.2.2.tossed = fun _ => none) : ∃ f : z.Ans → Prop,
    lawWith (low C) (toss (.ask z)) (c, b) = ((b.2.2.table z).elim z.law .pure).map fun v => (v, c, thrown b z v (f v)) := by
  rw [low_toss]
  cases z <;> simp only [tossHost, s, TossSt.read, ro_eq, PMF.map_comp, thrown] <;> exact ⟨_, rfl⟩
/-- The state after a public call. -/
def after (b : BaseSt Γ) (f : Prop) : (z : Ora₂ Γ) → z.Ans → BaseSt Γ
  | .tossCommit id i s, v => asked b ((0, id, i), 0, s) v
  | .checkCommit id i s, v => asked b ((1, id, i), 0, s) v
  | .shareCommit id i x s, v => asked b ((2, id, i), x, s) v
  | .pads key id a l n, v => shown b (.pads key id a l n) v
  | .checkPad key id w a l, v => shown b (.checkPad key id w a l) v
  | z, v => thrown b z v f
theorem low_oracle (z : Ora₂ Γ) (c : CoinSt Γ) (b : BaseSt Γ) (s : b.2.2.tossed = fun _ => none) : ∃ f : z.Ans → Prop,
    lawWith (low C) (oracle z) (c, b) = ((view b z).elim z.law .pure).map fun v => (v, c, after b (f v) z v) := by
  have h := low_read (C := C) z c b s
  cases z
  case tossCommit | checkCommit | shareCommit => exact ⟨fun _ => True, low_ask ..⟩
  case pads | checkPad => exact ⟨fun _ => True, low_pub ..⟩
  all_goals exact h
theorem view_after (b : BaseSt Γ) (f : Prop) (z : Ora₂ Γ) (v : z.Ans) : view (after b f z v) = put (view b) z v := by
  funext y
  by_cases e : y = z
  · subst e; rw [put_self]; cases y <;> exact put_self ..
  · rw [put_ne e]
    cases z <;> cases y <;> first | rfl | exact put_ne e | exact put_ne (by simp_all)
theorem Tabs.after (t : Tabs K H N T b) (f : Prop) (z : Ora₂ Γ) (v : z.Ans) : Tabs K H N (put T (.inr (.inr z)) v) (after b f z v) := by
  refine t.read (view_after ..) ?_ ?_ ?_ ?_ <;> cases z <;> rfl

/-- Only tables move, and the table of the game has grown from `T₀`. -/
structure Still (K : Keys Γ) (H : Bytes → Option Out) (N : Names Γ) (z : Ideal Γ) (c : CoinSt Γ) (T₀ : Table Γ) (s : Ideal Γ × Table Γ)
    (t : CoinSt Γ × BaseSt Γ) : Prop where
  (ideal : s.1 = z) (coins : t.1 = c) (tabs : Tabs K H N s.2 t.2) (grow : Grow T₀ s.2)
variable {z : Ideal Γ} {c : CoinSt Γ} {T₀ : Table Γ} {s : Ideal Γ × Table Γ} {t : CoinSt Γ × BaseSt Γ} {w : Option (Party Γ.ρ)}
theorem sim_read (y : Ora₂ Γ) (h : Still K H N z c T₀ s t) : Sim (bot C w) (low C) (ora₂ y) s (oracle y) t fun a s' a' t' =>
    Still K H N z c T₀ s' t' ∧ Grow s.2 s'.2 ∧ a = a' ∧ s'.2 (.inr (.inr y)) = some a := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t; obtain ⟨rfl, rfl, tb, g⟩ := h
  obtain ⟨f, hf⟩ := low_oracle (C := C) y c b tb.tossed
  unfold Sim; rw [hf, ← tb.pool]
  refine (bot_ora C w (.inr (.inr y)) z T).symm ▸ Cp.maps _ fun v hv => ?_
  exact ⟨⟨rfl, rfl, tb.after .., g.trans (Grow.cell hv)⟩, Grow.cell hv, rfl, put_self ..⟩
theorem sim_oracle (y : Ora₂ Γ) (h : Still K H N z c T₀ s t) : Sim (bot C w) (low C) (ora₂ y) s (oracle y) t fun a s' a' t' =>
    a = a' ∧ Still K H N z c T₀ s' t' := (sim_read y h).mono fun _ _ _ _ e => ⟨e.2.2.1, e.1⟩
theorem sim_oracles (S : Finset (Party Γ.ρ)) {α : Type} (d : α) {f : Party Γ.ρ → Calls₂ Γ α} {g : Party Γ.ρ → Low Γ α}
    (step : ∀ l ∈ S, ∀ s t, Still K H N z c T₀ s t → Sim (bot C w) (low C) (f l) s (g l) t fun a s' a' t' => a = a' ∧ Still K H N z c T₀ s' t')
    (h : Still K H N z c T₀ s t) : Sim (bot C w) (low C) (forMembers S d f) s (forMembers S d g) t fun a s' a' t' =>
    a = a' ∧ Still K H N z c T₀ s' t' :=
  Sim.each_eq (fun l s t h => Sim.ite Iff.rfl (fun m => step l m s t h) fun _ => Sim.pure ⟨rfl, h⟩) h
theorem Tabs.ora_put (tb : Tabs K H N T b) (y : Ora Γ) (v : y.Ans) :
    Tabs K H N (put T (.inr (.inl y)) v) ({ b.1 with ora := put b.1.ora y v }, b.2) := by
  refine ⟨tb.key, tb.names, tb.tossed, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (put_ne (by simp)).trans (tb.hash x)
  · by_cases e : x = y
    · subst e; exact (put_self ..).trans (put_self ..).symm
    · exact (put_ne (by simpa using e)).trans ((tb.ora x).trans (put_ne e).symm)
  · refine (put_ne (by simp)).trans ((tb.pool x).trans ?_); cases x <;> rfl
theorem low_ora (y : Ora Γ) (c : CoinSt Γ) (b : BaseSt Γ) : lawWith (low C) (keyed (.ora y)) (c, b) =
    ((b.1.ora y).elim y.law .pure).map fun v => (v, c, { b.1 with ora := put b.1.ora y v }, b.2) := by
  rw [low_keyed]; simp only [keyHost, KeySt.readOra, ro_eq, PMF.map_comp]; rfl
theorem sim_ora (y : Ora Γ) (h : Still K H N z c T₀ s t) :
    Sim (bot C w) (low C) (call (.inl (.inr (.inl y)))) s (keyed (.ora y)) t fun a s' a' t' => a = a' ∧ Still K H N z c T₀ s' t' := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t; obtain ⟨rfl, rfl, tb, g⟩ := h
  unfold Sim; rw [low_ora, ← tb.ora]
  refine (bot_ora C w (.inr (.inl y)) z T).symm ▸ Cp.maps _ fun v hv => ?_
  exact ⟨rfl, ⟨rfl, rfl, tb.ora_put y v, g.trans (Grow.cell hv)⟩⟩
/-- Calls under handles are public calls under the keys. -/
theorem low_mask {a l : Party Γ.ρ} (ne : a ≠ l) (ct n) (k : t.2.1.K = K) :
    lawWith (low C) (keyed (.mask a l ct n)) t = lawWith (low C) (keyed (.ora (.mask (K (min a l) (max a l)) ct n))) t := by
  obtain ⟨c, b⟩ := t; subst k
  refine (low_keyed C _ c b).trans (Eq.trans ?_ (low_keyed C (.ora (.mask (b.1.K (min a l) (max a l)) ct n)) c b).symm)
  simp only [keyHost, if_neg ne]; rfl
theorem low_check {a l : Party Γ.ρ} (ne : a ≠ l) (id v) (k : t.2.1.K = K) : lawWith (low C) (keyed (.check id v a l)) t =
    lawWith (low C) (oracle (.checkPad (K (min a l) (max a l)) id v (min a l) (max a l))) t := by
  obtain ⟨c, b⟩ := t; subst k
  refine (low_keyed C _ c b).trans (Eq.trans ?_ (low_keyed C (.pub (.checkPad (b.1.pair a l) id v (min a l) (max a l))) c b).symm)
  simp [keyHost, if_neg ne]
theorem low_known {a l : Party Γ.ρ} (ne : a ≠ l) (bad : l ∈ C) (id n) (k : t.2.1.K = K) : lawWith (low C) (keyed (.known id a l n)) t =
    lawWith (low C) (oracle (.pads (K (min a l) (max a l)) id (min a l) (max a l) n)) t := by
  obtain ⟨c, b⟩ := t; subst k
  refine (low_keyed C _ c b).trans (Eq.trans ?_ (low_keyed C (.pub (.pads (b.1.pair a l) id (min a l) (max a l) n)) c b).symm)
  simp [keyHost, padHost, if_neg ne, bad]
theorem low_touch {a l : Party Γ.ρ} (ne : a ≠ l) (id n) (k : t.2.1.K = K) : lawWith (low C) (coin (.touch a id l n)) t =
    lawWith (low C) ((fun _ => ()) <$> oracle (.pads (K (min a l) (max a l)) id (min a l) (max a l) n)) t := by
  obtain ⟨c, b⟩ := t; subst k
  rw [lawWith_map]
  refine (low_coin C _ c b).trans (Eq.trans ?_ (congrArg _ (low_keyed C (.pub (.pads (b.1.pair a l) id (min a l) (max a l) n)) c b).symm))
  simp only [coinLayer, padCall, lawWith_map, PMF.map_comp]
  rw [lawWith_call]; simp [base, keyHost, padHost, if_neg ne, KeySt.pair, PMF.map_comp]; rfl
/-- A new secret and its commitment. -/
theorem sim_make (h : Name Γ) (x : Ext) {o : B32 → Calls₂ Γ Dig} (new : N h = none)
    (step : ∀ a t, Still K H (update N h (some a)) z c T₀ s t → Sim (bot C w) (low C) (o a) s (sec (.ask (h, x, a))) t fun v s' v' t' =>
      v = v' ∧ Still K H (update N h (some a)) z c T₀ s' t') (i : Still K H N z c T₀ s t) :
    Sim (bot C w) (low C) (sample (Common.unif B32) >>= fun a => (a, ·) <$> o a) s (sec (.make h x)) t fun v s' v' t' =>
      v.2 = v' ∧ Still K H (update N h (some v.1)) z c T₀ s' t' := by
  obtain ⟨c, b⟩ := t; obtain ⟨e, rfl, tb, g⟩ := i
  unfold Sim; rw [low_sec, lawWith_sample_seq]
  have n : b.2.1.names h = none := tb.names ▸ new
  simp only [secHost, ro_none (V := fun _ => B32) _ n, PMF.map_bind, PMF.bind_map]
  refine Cp.draw _ fun a _ => ?_
  have := step a (c, b.1, { b.2.1 with names := update N h (some a) }, b.2.2)
    ⟨e, rfl, ⟨tb.key, rfl, tb.tossed, tb.hash, tb.ora, fun y => (tb.pool y).trans (by cases y <;> rfl)⟩, g⟩
  unfold Sim at this; rw [low_sec] at this
  simp only [lawWith_map, secHost, PMF.map_comp, Function.comp_def] at this ⊢
  refine Cp.map (Cp.mono this.of_map_right fun r r' e => ⟨e.1, e.2.1, e.2.2, ?_, e.2.4⟩)
  have u := e.2.tabs
  exact ⟨u.key, by rw [← tb.names]; convert rfl, u.tossed, u.hash, u.ora, fun y => (u.pool y).trans (by cases y <;> rfl)⟩
theorem sim_made (h : Name Γ) (x : Ext) {o : B32 → Calls₂ Γ Dig} (new : N h = none) {α β : Type} {f : B32 → Dig → Calls₂ Γ α} {g : Dig → Low Γ β}
    {Post} (step : ∀ a t, Still K H (update N h (some a)) z c T₀ s t → Sim (bot C w) (low C) (o a) s (sec (.ask (h, x, a))) t
      fun v s' v' t' => v = v' ∧ Still K H (update N h (some a)) z c T₀ s' t') (i : Still K H N z c T₀ s t)
    (next : ∀ a v s t, Still K H (update N h (some a)) z c T₀ s t → Sim (bot C w) (low C) (f a v) s (g v) t Post) :
    Sim (bot C w) (low C) (sample (Common.unif B32) >>= fun a => o a >>= f a) s (sec (.make h x) >>= g) t Post := by
  have := Sim.seq (f := fun r => f r.1 r.2) (g := g) (Post := Post) (sim_make h x new step i) fun a s b t e => by
    rw [← e.1]; exact next a.1 a.2 s t e.2
  simpa only [bind_assoc, bind_map_left] using this
theorem low_show (h : Name Γ) {a} (i : Still K H N z c T₀ s t) (old : N h = some a) :
    ∃ t', lawWith (low C) (sec (.show h)) t = .pure (a, t') ∧ Still K H N z c T₀ s t' := by
  obtain ⟨c, b⟩ := t; obtain ⟨e, rfl, tb, g⟩ := i
  have n : b.2.1.names h = some a := tb.names ▸ old
  rw [low_sec]; simp only [secHost, ro_some _ n, PMF.pure_map]
  exact ⟨_, rfl, e, rfl, ⟨tb.key, tb.names, tb.tossed, tb.hash, tb.ora, fun y => (tb.pool y).trans (by cases y <;> rfl)⟩, g⟩

end Glaze.Game.Hybrid.Lay
