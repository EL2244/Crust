import Glaze.Game.Proof.Pool.UnreadyDefs
/-! # Shifts of the hidden values

A shift moves the private check pads and the keys of the coins. The shares of the check move with them, and nothing else does. -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β γ δ : Type} (C : Finset (Party Γ.ρ))

/-! ## Runs that are images of runs -/
section
variable {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
/-- The run of `p'` from `s'` is the image under `F` of the run of `p` from `s`. -/
def Maps (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (p' : Prog Q R β) (s' : σ) (F : α × σ → β × σ) : Prop :=
  lawWith h p' s' = (lawWith h p s).map F
/-- The map `m` of states changes no result of `p`. -/
def Still (h : (x : Q) → σ → PMF (R x × σ)) (m : σ → σ) (p : Prog Q R α) : Prop := ∀ s, Maps h p s p (m s) fun r => (r.1, m r.2)
namespace Maps
variable {s s' : σ}
theorem pure {a : α} {b : β} {F : α × σ → β × σ} (e : F (a, s) = (b, s')) : Maps h (pure a) s (pure b) s' F := by
  rw [Maps, lawWith_pure, lawWith_pure, PMF.pure_map, e]
theorem bind {p : Prog Q R α} {p' : Prog Q R β} {k : α → Prog Q R γ} {k' : β → Prog Q R δ} {G : α × σ → β × σ} {F : γ × σ → δ × σ}
    (a : Maps h p s p' s' G) (b : ∀ r ∈ (lawWith h p s).support, Maps h (k r.1) r.2 (k' (G r).1) (G r).2 F) :
    Maps h (p >>= k) s (p' >>= k') s' F := by
  rw [Maps, lawWith_seq, lawWith_seq, a, PMF.bind_map, PMF.map_bind]
  exact bind_congr_support _ b
theorem map {p : Prog Q R α} {p' : Prog Q R β} {k : α → γ} {k' : β → δ} {G : α × σ → β × σ} {F : γ × σ → δ × σ}
    (a : Maps h p s p' s' G) (b : ∀ r ∈ (lawWith h p s).support, F (k r.1, r.2) = (k' (G r).1, (G r).2)) :
    Maps h (k <$> p) s (k' <$> p') s' F := a.bind fun r hr => .pure (b r hr)
theorem drawn {l : PMF α} {l' : PMF β} {k : α → γ} {k' : β → δ} {F : γ × σ → δ × σ}
    (e : ∀ φ : δ × σ → ℝ≥0∞, mean l' (fun b => φ (k' b, s')) = mean l fun a => φ (F (k a, s))) :
    Maps h (k <$> sample l) s (k' <$> sample l') s' F := ext_mean fun φ => by
  simp only [mean_map, mean_lawWith_map, mean_lawWith_sample, e]
theorem call {x x' : Q} {F : R x × σ → R x' × σ} (e : h x' s' = (h x s).map F) : Maps h (call x) s (call x') s' F := by
  rwa [Maps, lawWith_call, lawWith_call]
theorem each {m : σ → σ} {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q R β} {g : Fin n → α → β}
    (e : ∀ i s, Maps h (f i) s (f' i) (m s) fun r => (g i r.1, m r.2)) (s : σ) :
    Maps h (each n f) s (each n f') (m s) fun r => (fun i => g i (r.1 i), m r.2) := by
  induction n generalizing s with
  | zero => exact .pure (Prod.ext (Subsingleton.elim ..) rfl)
  | succ n ih =>
    refine (e 0 s).bind fun r _ => (ih (fun i => e i.succ) r.2).bind fun v _ => .pure (Prod.ext (funext fun i => ?_) rfl)
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem members {m : σ → σ} {S : Finset (Party Γ.ρ)} {d : α} {f f' : Party Γ.ρ → Prog Q R α} {g : Party Γ.ρ → α → α}
    (e : ∀ l s, Maps h (f l) s (f' l) (m s) fun r => (g l r.1, m r.2)) (s : σ) :
    Maps h (forMembers S d f) s (forMembers S d f') (m s) fun r => (fun l => if l ∈ S then g l (r.1 l) else r.1 l, m r.2) :=
  each (g := fun l y => if l ∈ S then g l y else y) (fun l s => by split_ifs; exacts [e l s, pure rfl]) s
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {p q : Prog Q R α} {p' q' : Prog Q R β} {F : α × σ → β × σ} (e : c' ↔ c)
    (a : c → Maps h p s p' s' F) (b : ¬ c → Maps h q s q' s' F) : Maps h (if c then p else q) s (if c' then p' else q') s' F := by
  by_cases i : c
  · rw [if_pos i, if_pos (e.2 i)]; exact a i
  · rw [if_neg i, if_neg (mt e.1 i)]; exact b i
end Maps
namespace Still
variable {m : σ → σ}
theorem pure (a : α) : Still h m (pure a) := fun _ => .pure rfl
theorem sample (l : PMF α) : Still h m (sample l) := fun s => by rw [Maps, lawWith_sample, lawWith_sample, PMF.map_comp]; rfl
theorem map {p : Prog Q R α} (a : Still h m p) (k : α → β) : Still h m (k <$> p) := fun s => (a s).map fun _ _ => rfl
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (e : ∀ i, Still h m (f i)) : Still h m (each n f) := fun s => Maps.each (g := fun _ a => a) e s
theorem ite {c : Prop} [Decidable c] {p q : Prog Q R α} (a : Still h m p) (b : Still h m q) : Still h m (if c then p else q) := by
  split_ifs <;> assumption
theorem members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (e : ∀ l, Still h m (f l)) :
    Still h m (forMembers S d f) := each fun l => (e l).ite (pure d)
end Still
end
theorem ro_moved {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (f : (z : Z) → V z → V z) {z : Z} (e : (ν z).map (f z) = ν z)
    (T : Tab V) : ro ν z (fun y => (T y).map (f y)) = (ro ν z T).map fun r => (f z r.1, fun y => (r.2 y).map (f y)) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, ro_none ν (by simp [h]), PMF.map_comp]
    conv_lhs => rw [← e, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
    by_cases c : y = z
    · subst c; simp
    · simp [c]
  · rw [ro_some ν h, ro_some ν (v := f z v) (by simp [h]), PMF.pure_map]
theorem each_kept {n : ℕ} {p : Fin n → PMF α} {g : Fin n → α → α} (e : ∀ i, (p i).map (g i) = p i) :
    (each n p).map (fun v i => g i (v i)) = each n p := by
  induction n with
  | zero => exact (PMF.pure_map ..).trans (congrArg PMF.pure (Subsingleton.elim ..))
  | succ n ih =>
    refine ext_mean fun φ => ?_
    conv_rhs => rw [each_succ, ← e 0, ← ih (p := fun i => p i.succ) (g := fun i => g i.succ) fun i => e i.succ]
    simp only [each_succ, mean_map, mean_bind', mean_pure']
    refine mean_congr _ fun a _ => mean_congr _ fun v _ => congrArg φ (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-! ## The shifts -/
/-- Shifts of the private check pads, and shifts of the keys. -/
abbrev Moves (Γ : Setting) := (B32 × Dig × Party Γ.ρ × Party Γ.ρ → Ext) × (B32 × Fin (2 ^ 16) → Ext)
/-- What the values `x` gain when the key moves by `d`. -/
def bump (x : Coin) (d : Ext) : Coin := (0, 0, d, x.1 • d, fun j => x.2.1 j • d)
/-- The last member takes the whole gain. -/
def gain (a : Moves Γ) (id : B32) (P : Coins Γ) (n : ℕ) (i : Party Γ.ρ) : Coin :=
  if i = P.last ∧ n < P.blocks * Γ.ρ.K then bump (total P n) (a.2 (id, Fin.ofNat _ n)) else 0
def movedCoins (a : Moves Γ) (id : B32) (P : Coins Γ) : Coins Γ := { P with shares := P.shares.map (· + gain a id P) }
def movedPad (a : Moves Γ) : (z : Ora₂ Γ) → z.Ans → z.Ans
  | .checkPad _ id v i l, x => x + a.1 (id, v, i, l)
  | _, x => x
def movedKeys (a : Moves Γ) (k : KeySt Γ) : KeySt Γ := { k with hidden := fun z => (k.hidden z).map (movedPad a z) }
/-- The shift of the value under a name, where `m` shifts the check shares. -/
def onShare (m : Party Γ.ρ → B32 → Ext) (h : Name Γ) : Ext := if h.1 = 2 then m h.2.2 h.2.1 else 0
def movedSec (m : Party Γ.ρ → B32 → Ext) (s : SecSt Γ) : SecSt Γ :=
  { s with made := fun h => (s.made h).map fun x => (x.1 + onShare m h, x.2) }
def movedBase (a : Moves Γ) (m : Party Γ.ρ → B32 → Ext) (b : BaseSt Γ) : BaseSt Γ := (movedKeys a b.1, movedSec m b.2.1, b.2.2)
def movedAll (a : Moves Γ) (c : CoinSt Γ) : CoinSt Γ := { c with coins := fun id => (c.coins id).map (movedCoins a id) }
def movedLow (a : Moves Γ) (m : Party Γ.ρ → B32 → Ext) (t : LowSt Γ) : LowSt Γ := (movedAll a t.1, movedBase a m t.2)
def movedSeat (g : ℕ → Coin) (m : Ext) (p : Seat Γ) : Seat Γ :=
  { p with
    trip := fun n => ((p.trip n).1, (p.trip n).2 + if 3 ≤ p.step then (triple p.lam (g n)).2 else 0)
    share := p.share + if 5 ≤ p.step then m else 0 }
def movedUp (g : Party Γ.ρ → B32 → ℕ → Coin) (m : Party Γ.ρ → B32 → Ext) (u : Up Γ) : Up Γ :=
  { u with seats := fun i id => (u.seats i id).map (movedSeat (g i id) (m i id)) }
def gains (a : Moves Γ) (c : CoinSt Γ) (i : Party Γ.ρ) (id : B32) (n : ℕ) : Coin := (c.coins id).elim 0 (gain a id · n i)
/-- The shift of the check share in the seat `p` of `i`, for the gains `g`, the weights `r` and the view `v`. -/
def drift (a : Moves Γ) (g : ℕ → Coin) (r : ℕ → Fin 4 → Ext) (v : Dig) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) : Ext :=
  ∑ n : Fin p.size, (triple p.lam (g n)).check (p.links n) (r n) +
    signed p.set i fun l => if l ∈ C then 0 else a.1 (id, v, min i l, max i l)
def drifts (a : Moves Γ) (s : St Γ) (g : Ghost Γ) (i : Party Γ.ρ) (id : B32) : Ext :=
  (s.1.seats i id).elim 0 (drift C a (gains a s.2.1 i id) (g.weights i id) (g.view i id) i id)
def moved (a : Moves Γ) (s : St Γ × Ghost Γ) : St Γ × Ghost Γ :=
  ((movedUp (gains a s.1.2.1) (drifts C a s.1 s.2) s.1.1, movedLow a (drifts C a s.1 s.2) s.1.2), s.2)

/-! ## Gains -/
variable (a b : Moves Γ)
@[simp] theorem gain_coin (id : B32) (P : Coins Γ) (n : ℕ) (i : Party Γ.ρ) : (gain a id P n i).1 = 0 := by
  unfold gain; split_ifs <;> rfl
@[simp] theorem gain_masks (id : B32) (P : Coins Γ) (n : ℕ) (i : Party Γ.ρ) : (gain a id P n i).2.1 = 0 := by
  unfold gain; split_ifs <;> rfl
theorem link_add_gain (id : B32) (P : Coins Γ) (n : ℕ) (i : Party Γ.ρ) (x : Coin) (lam : Four) :
    (x + gain a id P n i).link lam = x.link lam := by funext j; simp [Coin.link]
theorem gain_congr {P P' : Coins Γ} (id : B32) (last : P'.last = P.last) (blocks : P'.blocks = P.blocks)
    (e : ∀ n, (total P' n).1 = (total P n).1 ∧ (total P' n).2.1 = (total P n).2.1) : gain a id P' = gain a id P := by
  funext n i; simp only [gain, bump, last, blocks, e n]
theorem total_moved (id : B32) (P : Coins Γ) (n : ℕ) :
    (total (movedCoins a id P) n).1 = (total P n).1 ∧ (total (movedCoins a id P) n).2.1 = (total P n).2.1 := by
  rcases e : P.shares with _ | v <;> simp [total, movedCoins, e, Prod.fst_sum, Prod.snd_sum]
theorem gain_moved (id id' : B32) (P : Coins Γ) : gain b id (movedCoins a id' P) = gain b id P :=
  gain_congr b id rfl rfl (total_moved a id' P)
theorem gain_add (id : B32) (P : Coins Γ) : gain (a + b) id P = gain a id P + gain b id P := by
  funext n i; simp only [gain, Pi.add_apply]; split_ifs
  · simp [bump, Prod.ext_iff, funext_iff]
  · simp
theorem gains_moved (c : CoinSt Γ) : gains b (movedAll a c) = gains b c := by
  funext i id n; rcases e : c.coins id with _ | P <;> simp [gains, movedAll, e, gain_moved]
theorem gains_add (c : CoinSt Γ) : gains (a + b) c = gains a c + gains b c := by
  funext i id n; rcases e : c.coins id with _ | P <;> simp [gains, e, gain_add]
theorem triple_add (lam : Four) (x y : Coin) : triple lam (x + y) = triple lam x + triple lam y := by
  simp only [triple, Prod.ext_iff, funext_iff, Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun _ => by ring, fun _ _ => by ring, trivial⟩
theorem check_add (t t' : Triple) (ℓ : Four) (r : Fin 4 → Ext) : (t + t').check ℓ r = t.check ℓ r + t'.check ℓ r := by
  simp only [Triple.check, ← sum_add_distrib, ← Ext.mul_add]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]; abel
theorem signed_add {M : Type} [AddCommGroup M] (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (r r' : Party Γ.ρ → M) :
    signed S i (r + r') = signed S i r + signed S i r' := by
  simp only [signed, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [add_comm]
theorem drifts_add (s : St Γ) (g : Ghost Γ) : drifts C (a + b) s g = drifts C a s g + drifts C b s g := by
  funext i id
  rcases e : s.1.seats i id with _ | p <;> simp only [drifts, e, Option.elim, Pi.add_apply, add_zero]
  simp only [drift, gains_add, Pi.add_apply, triple_add, check_add, sum_add_distrib]
  rw [add_add_add_comm, ← signed_add]
  congr 2; funext l; simp only [Pi.add_apply]; split_ifs <;> simp
theorem drifts_moved (s : St Γ × Ghost Γ) (g : Ghost Γ) : drifts C b (moved C a s).1 g = drifts C b s.1 g := by
  funext i id
  rcases e : s.1.1.seats i id with _ | p <;> simp only [drifts, moved, movedUp, movedLow, e, gains_moved] <;> rfl
theorem add_twice {M : Type} [AddCommGroup M] (x y z : M) : x + y + z = x + (z + y) := by abel
theorem moved_moved (s : St Γ × Ghost Γ) : moved C b (moved C a s) = moved C (b + a) s := by
  have d := drifts_moved C a b s s.2
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))) rfl
  · show movedUp (gains b (movedAll a _)) (drifts C b (moved C a s).1 s.2) (movedUp ..) = movedUp ..
    simp only [d, gains_moved, gains_add, drifts_add, movedUp, Up.mk.injEq, and_true]
    funext i id
    rcases s.1.1.seats i id with _ | p
    · rfl
    · simp only [Option.map_some, movedSeat, Pi.add_apply, triple_add]
      congr 3
      · split_ifs <;> simp [add_twice]
      · funext n; split_ifs <;> simp [add_twice]
  · show movedAll b (movedAll a _) = movedAll ..
    simp only [movedAll, CoinSt.mk.injEq, and_true]
    funext id
    rcases s.1.2.1.coins id with _ | P
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      rw [movedCoins, gain_moved]
      rcases e : P.shares with _ | v <;> simp [movedCoins, e, gain_add, add_twice]
  · show movedKeys b (movedKeys a _) = movedKeys ..
    simp only [movedKeys, KeySt.mk.injEq, true_and, Option.map_map]
    funext z; congr 1; funext x; cases z <;> first | rfl | exact add_twice ..
  · show movedSec (drifts C b (moved C a s).1 s.2) (movedSec ..) = movedSec ..
    simp only [d, drifts_add, movedSec, SecSt.mk.injEq, true_and, Option.map_map]
    funext h; congr 1; funext x
    simp only [comp, onShare, Pi.add_apply]; split_ifs <;> simp [add_twice]

end Glaze.Game.Hybrid.Links
