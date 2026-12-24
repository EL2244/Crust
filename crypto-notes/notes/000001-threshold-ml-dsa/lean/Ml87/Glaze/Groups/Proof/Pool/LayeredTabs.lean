import Ml87.Glaze.Groups.Proof.Pool.Flat
import Ml87.Glaze.Game.Proof.Pool.LayeredRules
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.LayeredTabs` for keys on small groups.
/-! # One table of oracles against the tables of the three parts -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
export Glaze.Game.Hybrid.Lay (Sim Runs)
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

abbrev Keys (Γ : Setting) := Party Γ.ρ → Party Γ.ρ → B32
abbrev Table (Γ : Setting) := Tab (Hashes₂ Γ)
abbrev Shared (Γ : Setting) := Ideal (late Γ)
/-- The secrets and the masks of honest parties. -/
abbrev Cells (Γ : Setting) := Name Γ → Option B32 × Option Four
def cells (b : BaseSt Γ) : Cells Γ := fun h => (b.2.1.names h, b.1.own h)
def laws : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → PMF (Hashes₂ Γ y) | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
/-- What answers the calls of a party in the game. -/
def bot (c : Option (Party Γ.ρ)) : Host _ (Two (Hashes₂ Γ) (Ask₂.Ans (Γ := Γ))) (Shared Γ × Table Γ)
  | .inl y, s => (ro laws y s.2).map fun r => (r.1, s.1, r.2)
  | .inr x, s => (ideal₂ (fun _ => ν) (late Γ) (· ∈ C) c (.inr x) s.1).map fun r => (r.1, r.2, s.2)
/-- The coins over the base, with all switches off. -/
abbrev low : Host _ (Two (CoinOp.Ans (Γ := Γ)) (Rest.Ans (Γ := Γ))) (CoinSt Γ × BaseSt Γ) := lower C false false false
theorem bot_ora (i : Option (Party Γ.ρ)) (y) (z : Shared Γ) (T : Table Γ) :
    lawWith (bot ν C i) (call (.inl y)) (z, T) = ((T y).elim (laws y) .pure).map fun v => (v, z, put T y v) := by
  rw [lawWith_call]; simp only [bot, ro_eq, PMF.map_comp]; rfl
theorem bot_run (i : Party Γ.ρ) (x) (s : Shared Γ × Table Γ) :
    lawWith (bot ν C (some i)) (run₂ x) s = ((late Γ).own (· ∈ C) i x s.1.1).map fun r => (r.1, (r.2, s.1.2), s.2) :=
  (lawWith_call ..).trans (PMF.map_comp ..)
theorem bot_post (c : Option (Party Γ.ρ)) (x) (s : Shared Γ × Table Γ) :
    lawWith (bot ν C c) (post₂ x) s = (board (fun _ => ν) (· ∈ C) c x s.1.2).map fun r => (r.1, (s.1.1, r.2), s.2) :=
  (lawWith_call ..).trans (PMF.map_comp ..)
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
  | .tossCommit id i s => b.2.1.table ((id, i), s)
  | .pads key id a l n => b.1.pub (.pads key id a l n)
  | z => b.2.2.table z
structure Tabs (K : Keys Γ) (H : Bytes → Option Out) (N : Cells Γ) (T : Table Γ) (b : BaseSt Γ) : Prop where
  key : b.1.K = K
  names : cells b = N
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
variable {ν C} {K : Keys Γ} {H : Bytes → Option Out} {N N' : Cells Γ} {T : Table Γ} {b b' : BaseSt Γ}
theorem Tabs.read (t : Tabs K H N T b) {z : Ora₂ Γ} {v : z.Ans} (e : view b' = put (view b) z v) (k : b'.1.K = b.1.K)
    (o : b'.1.ora = b.1.ora) (n : cells b' = cells b) (s : b'.2.2.tossed = b.2.2.tossed) :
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
/-- The tables of oracles stay. -/
theorem Tabs.stay (t : Tabs K H N T b) (n : cells b' = N') (k : b'.1.K = b.1.K := by rfl) (o : b'.1.ora = b.1.ora := by rfl) (p : b'.1.pub = b.1.pub := by rfl)
    (s : b'.2.1.table = b.2.1.table := by rfl) (u : b'.2.2 = b.2.2 := by rfl) : Tabs K H N' T b' :=
  ⟨k.trans t.key, n, u ▸ t.tossed, t.hash, o ▸ t.ora, fun y => (t.pool y).trans (by cases y <;> simp only [view, p, s, u])⟩
def asked (b : BaseSt Γ) (x : Point Γ) (v : Dig) (f : Prop) : BaseSt Γ :=
  (b.1, { b.2.1 with table := put (V := fun _ => Dig) b.2.1.table x v, seen := update b.2.1.seen x (some v), dup := f }, b.2.2)
def shown (b : BaseSt Γ) (z : Ora₂ Γ) (v : z.Ans) : BaseSt Γ := ({ b.1 with pub := put b.1.pub z v }, b.2)
def thrown (b : BaseSt Γ) (z : Ora₂ Γ) (v : z.Ans) (f : Prop) : BaseSt Γ :=
  (b.1, b.2.1, { b.2.2 with table := put b.2.2.table z v, tied := f })
theorem low_ask (x : Point Γ) (c : CoinSt Γ) (b : BaseSt Γ) : ∃ f : Dig → Prop, lawWith (low C) (sec (.ask x)) (c, b) =
    ((b.2.1.table x).elim (Common.unif Dig) .pure).map fun v => (v, c, asked b x v (f v)) := by
  rw [low_sec]; simp only [secHost, SecSt.read, ro_eq, PMF.map_comp]; exact ⟨_, rfl⟩
theorem low_pub (z : Ora₂ Γ) (c : CoinSt Γ) (b : BaseSt Γ) : lawWith (low C) (keyed (.pub z)) (c, b) =
    ((b.1.pub z).elim z.law .pure).map fun v => (v, c, shown b z v) := by
  rw [low_keyed]; simp only [keyHost, KeySt.readPub, ro_eq, PMF.map_comp]; rfl
theorem low_read (z : Ora₂ Γ) (c : CoinSt Γ) (b : BaseSt Γ) (s : b.2.2.tossed = fun _ => none) : ∃ f : z.Ans → Prop,
    lawWith (low C) (toss (.ask z)) (c, b) = ((b.2.2.table z).elim z.law .pure).map fun v => (v, c, thrown b z v (f v)) := by
  rw [low_toss]
  cases z <;> simp only [tossHost, s, TossSt.read, ro_eq, PMF.map_comp, thrown] <;> exact ⟨_, rfl⟩
/-- The state after a public call. -/
def after (b : BaseSt Γ) (f : Prop) : (z : Ora₂ Γ) → z.Ans → BaseSt Γ
  | .tossCommit id i s, v => asked b ((id, i), s) v f
  | .pads key id a l n, v => shown b (.pads key id a l n) v
  | z, v => thrown b z v f
theorem low_oracle (z : Ora₂ Γ) (c : CoinSt Γ) (b : BaseSt Γ) (s : b.2.2.tossed = fun _ => none) : ∃ f : z.Ans → Prop,
    lawWith (low C) (oracle z) (c, b) = ((view b z).elim z.law .pure).map fun v => (v, c, after b (f v) z v) := by
  have h := low_read (C := C) z c b s
  cases z
  case tossCommit => exact low_ask ..
  case pads => exact ⟨fun _ => True, low_pub ..⟩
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
structure Still (K : Keys Γ) (H : Bytes → Option Out) (N : Cells Γ) (z : Shared Γ) (c : CoinSt Γ) (T₀ : Table Γ) (s : Shared Γ × Table Γ)
    (t : CoinSt Γ × BaseSt Γ) : Prop where
  (ideal : s.1 = z) (coins : t.1 = c) (tabs : Tabs K H N s.2 t.2) (grow : Grow T₀ s.2)
variable {z : Shared Γ} {c : CoinSt Γ} {T₀ : Table Γ} {s : Shared Γ × Table Γ} {t : CoinSt Γ × BaseSt Γ} {w : Option (Party Γ.ρ)}
theorem sim_read (y : Ora₂ Γ) (h : Still K H N z c T₀ s t) : Sim (bot ν C w) (low C) (ora₂ y) s (oracle y) t fun a s' a' t' =>
    Still K H N z c T₀ s' t' ∧ Grow s.2 s'.2 ∧ a = a' ∧ s'.2 (.inr (.inr y)) = some a := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t; obtain ⟨rfl, rfl, tb, g⟩ := h
  obtain ⟨f, hf⟩ := low_oracle (C := C) y c b tb.tossed
  unfold Sim; rw [hf, ← tb.pool]
  refine (bot_ora ν C w (.inr (.inr y)) z T).symm ▸ Cp.maps _ fun v hv => ?_
  exact ⟨⟨rfl, rfl, tb.after .., g.trans (Grow.cell hv)⟩, Grow.cell hv, rfl, put_self ..⟩
theorem sim_oracle (y : Ora₂ Γ) (h : Still K H N z c T₀ s t) : Sim (bot ν C w) (low C) (ora₂ y) s (oracle y) t fun a s' a' t' =>
    a = a' ∧ Still K H N z c T₀ s' t' := (sim_read y h).mono fun _ _ _ _ e => ⟨e.2.2.1, e.1⟩
theorem sim_oracles (S : Finset (Party Γ.ρ)) {α : Type} (d : α) {f : Party Γ.ρ → Calls₂ Γ α} {g : Party Γ.ρ → Low Γ α}
    (step : ∀ l ∈ S, ∀ s t, Still K H N z c T₀ s t → Sim (bot ν C w) (low C) (f l) s (g l) t fun a s' a' t' => a = a' ∧ Still K H N z c T₀ s' t')
    (h : Still K H N z c T₀ s t) : Sim (bot ν C w) (low C) (forMembers S d f) s (forMembers S d g) t fun a s' a' t' =>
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
    Sim (bot ν C w) (low C) (call (.inl (.inr (.inl y)))) s (keyed (.ora y)) t fun a s' a' t' => a = a' ∧ Still K H N z c T₀ s' t' := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t; obtain ⟨rfl, rfl, tb, g⟩ := h
  unfold Sim; rw [low_ora, ← tb.ora]
  refine (bot_ora ν C w (.inr (.inl y)) z T).symm ▸ Cp.maps _ fun v hv => ?_
  exact ⟨rfl, ⟨rfl, rfl, tb.ora_put y v, g.trans (Grow.cell hv)⟩⟩
/-- Calls under handles are public calls under the keys. -/
theorem low_mask {a l : Party Γ.ρ} (ne : a ≠ l) (label) (k : t.2.1.K = K) :
    lawWith (low C) (keyed (.mask a l label)) t = lawWith (low C) (keyed (.ora (.mask (K (min a l) (max a l)) label))) t := by
  obtain ⟨c, b⟩ := t; subst k
  refine (low_keyed C _ c b).trans (Eq.trans ?_ (low_keyed C (.ora (.mask (b.1.K (min a l) (max a l)) label)) c b).symm)
  simp only [keyHost, if_neg ne]; rfl
theorem low_known {a l : Party Γ.ρ} (ne : a ≠ l) (bad : l ∈ C) (id n) (k : t.2.1.K = K) : lawWith (low C) (keyed (.known id a l n)) t =
    lawWith (low C) (oracle (.pads (K (min a l) (max a l)) id (min a l) (max a l) n)) t := by
  obtain ⟨c, b⟩ := t; subst k
  refine (low_keyed C _ c b).trans (Eq.trans ?_ (low_keyed C (.pub (.pads (b.1.pair a l) id (min a l) (max a l) n)) c b).symm)
  simp [keyHost, padHost, ne, bad]
theorem low_touch {a l : Party Γ.ρ} (ne : a ≠ l) (id n) (k : t.2.1.K = K) : lawWith (low C) (coin (.touch a id l n)) t =
    lawWith (low C) ((fun _ => ()) <$> oracle (.pads (K (min a l) (max a l)) id (min a l) (max a l) n)) t := by
  obtain ⟨c, b⟩ := t; subst k
  rw [lawWith_map]
  refine (low_coin C _ c b).trans (Eq.trans ?_ (congrArg _ (low_keyed C (.pub (.pads (b.1.pair a l) id (min a l) (max a l) n)) c b).symm))
  simp only [coinLayer, padCall, lawWith_map, PMF.map_comp]
  rw [lawWith_call]; simp [base, keyHost, padHost, if_neg ne, KeySt.pair, PMF.map_comp]; rfl
/-- A new mask. -/
theorem sim_mask (i id) {o} (new : N (id, i) = (o, none)) {α β : Type} {f : Four → Calls₂ Γ α} {g : Unit → Low Γ β} {Post} (h : Still K H N z c T₀ s t)
    (next : ∀ a t, Still K H (update N (id, i) (o, some a)) z c T₀ s t → Sim (bot ν C w) (low C) (f a) s (g ()) t Post) :
    Sim (bot ν C w) (low C) (sample (Common.unif Four) >>= f) s (coin (.touch i id i 0) >>= g) t Post := by
  obtain ⟨c, b⟩ := t; obtain ⟨e, rfl, tb, gr⟩ := h
  have n := (congrFun tb.names _).trans new
  unfold Sim; rw [lawWith_sample_seq, lawWith_seq, low_coin]
  simp only [coinLayer, padCall, lawWith_map, PMF.map_comp]
  rw [lawWith_call]
  simp only [base, padHost, if_true, ro_none (V := fun _ => Four) _ (show b.1.own (id, i) = none from congrArg Prod.snd n), PMF.map_comp, PMF.bind_map]
  refine Cp.draw _ fun a _ => next a _ ⟨e, rfl, tb.stay (funext fun x => ?_), gr⟩
  by_cases m : x = (id, i)
  · subst m; simpa [cells] using congrArg Prod.fst n
  · simp [cells, m, ← tb.names]
/-- A new secret and its commitment. -/
theorem sim_made (i id) {o} (new : N (id, i) = (none, o)) {α β : Type} {f : B32 → Dig → Calls₂ Γ α} {g : Dig → Low Γ β} {Post} (h : Still K H N z c T₀ s t)
    (next : ∀ a v s t, Still K H (update N (id, i) (some a, o)) z c T₀ s t → Sim (bot ν C w) (low C) (f a v) s (g v) t Post) :
    Sim (bot ν C w) (low C) (sample (Common.unif B32) >>= fun a => ora₂ (.tossCommit id i a) >>= f a) s (sec (.make (id, i)) >>= g) t Post := by
  obtain ⟨z, T⟩ := s; obtain ⟨c, b⟩ := t; obtain ⟨rfl, rfl, tb, gr⟩ := h
  have n := (congrFun tb.names _).trans new
  unfold Sim; rw [lawWith_sample_seq, lawWith_seq, low_sec]
  simp only [secHost, ro_none (V := fun _ => B32) _ (show b.2.1.names (id, i) = none from congrArg Prod.fst n), PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  refine Cp.draw _ fun a _ => ?_
  rw [lawWith_seq, ora₂, bot_ora, show T _ = _ from tb.pool _]
  simp only [SecSt.read, ro_eq, PMF.map_comp, PMF.bind_map, Function.comp_def]
  refine Cp.draw _ fun v hv => next a v _ _ ⟨rfl, rfl, (tb.after True (.tossCommit id i a) v).stay (funext fun x => ?_), gr.trans (Grow.cell (by rwa [tb.pool]))⟩
  by_cases m : x = (id, i)
  · subst m; simpa [cells] using congrArg Prod.snd n
  · simp [cells, m, ← tb.names]
theorem low_show (h : Name Γ) {a o} (i : Still K H N z c T₀ s t) (old : N h = (some a, o)) :
    ∃ t', lawWith (low C) (sec (.show h)) t = .pure (a, t') ∧ Still K H N z c T₀ s t' := by
  obtain ⟨c, b⟩ := t; obtain ⟨e, rfl, tb, g⟩ := i
  have n : b.2.1.names h = some a := congrArg Prod.fst ((congrFun tb.names _).trans old)
  rw [low_sec]; simp only [secHost, ro_some _ n, PMF.pure_map]
  exact ⟨_, rfl, e, rfl, tb.stay tb.names, g⟩
theorem low_accepts {n : ℕ} (p : Fin n → Prop) {_ : DecidablePred p} (x : Fin n → Name Γ × Dig) (i : Still K H N z c T₀ s t) :
    ∃ t', lawWith (low C) (each n fun l => if p l then sec (.accept (x l).1 (x l).2) else pure ()) t = .pure (fun _ => (), t') ∧ Still K H N z c T₀ s t' := by
  induction n generalizing t with
  | zero => exact ⟨t, rfl, i⟩
  | succ n ih =>
    have : ∃ t', lawWith (low C) (if p 0 then sec (.accept (x 0).1 (x 0).2) else pure ()) t = .pure ((), t') ∧ Still K H N z c T₀ s t' := by
      split_ifs
      · exact ⟨_, (low_sec C _ t.1 t.2).trans (PMF.pure_map ..), i.ideal, i.coins, i.tabs.stay i.tabs.names, i.grow⟩
      · exact ⟨t, rfl, i⟩
    obtain ⟨t₁, e₁, i₁⟩ := this
    obtain ⟨t₂, e₂, i₂⟩ := ih (fun l => p l.succ) (fun l => x l.succ) i₁
    exact ⟨t₂, by rw [each_succ, lawWith_seq, e₁, PMF.pure_bind, lawWith_seq, e₂, PMF.pure_bind]; rfl, i₂⟩
theorem low_accept (S : Finset (Party Γ.ρ)) (id) (L : Party Γ.ρ → Listed) (i : Still K H N z c T₀ s t) :
    ∃ t', lawWith (low C) (forMembers S () fun l => sec (.accept (id, l) (L l).commit)) t = .pure (fun _ => (), t') ∧ Still K H N z c T₀ s t' :=
  low_accepts _ (fun l => ((id, l), (L l).commit)) i

end Glaze.Game.Joined.Hybrid.Lay
