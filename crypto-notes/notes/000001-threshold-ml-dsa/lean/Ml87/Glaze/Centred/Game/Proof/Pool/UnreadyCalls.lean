import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyDefs
import Ml87.Glaze.Centred.Game.Proof.Pool.LateCount
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyCalls` at the constants of ML-DSA-87.
/-! # Single calls of the lower layers -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))

theorem mem_each {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Rel : σ → σ → Prop} (refl : ∀ s, Rel s s)
    (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c) {n : ℕ} {f : Fin n → Prog Q R α} {Post : Fin n → α → σ → Prop}
    (mono : ∀ i a s s', Post i a s → Rel s s' → Post i a s')
    (hf : ∀ i s, ∀ r ∈ (lawWith h (f i) s).support, Rel s r.2 ∧ Post i r.1 r.2) (s : σ) :
    ∀ r ∈ (lawWith h (each n f) s).support, Rel s r.2 ∧ ∀ i, Post i (r.1 i) r.2 := by
  induction n generalizing s with
  | zero => intro r hr; rw [each_zero, mem_lawWith_pure] at hr; subst hr; exact ⟨refl _, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [mem_lawWith_pure] at hr; subst hr
    obtain ⟨a, b⟩ := hf 0 s x hx
    obtain ⟨c, d⟩ := ih (f := fun i => f i.succ) (Post := fun i => Post i.succ) (fun i => mono i.succ) (fun i => hf i.succ) x.2 y hy
    exact ⟨trans a c, fun i => Fin.cases (mono 0 _ _ _ b c) d i⟩
theorem mem_members {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Rel : σ → σ → Prop} (refl : ∀ s, Rel s s)
    (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c) {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    {Post : Party Γ.ρ → α → σ → Prop} (mono : ∀ i a s s', Post i a s → Rel s s' → Post i a s')
    (hf : ∀ i ∈ S, ∀ s, ∀ r ∈ (lawWith h (f i) s).support, Rel s r.2 ∧ Post i r.1 r.2) (s : σ) :
    ∀ r ∈ (lawWith h (forMembers S d f) s).support, Rel s r.2 ∧ ∀ i ∈ S, Post i (r.1 i) r.2 :=
  mem_each refl trans (Post := fun i a s => i ∈ S → Post i a s) (fun i a s s' h r m => mono i a s s' (h m) r) (fun i s r hr => by
    split at hr
    · exact (hf i ‹_› s r hr).imp_right fun h _ => h
    · rw [mem_lawWith_pure] at hr; subst hr; exact ⟨refl _, fun m => absurd m ‹_›⟩) s
theorem ro_keeps {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r : V z × Tab V}
    (hr : r ∈ (ro ν z T).support) : r.2 z = some r.1 ∧ ∀ y v, T y = some v → r.2 y = some v := by
  obtain ⟨e, f⟩ := mem_ro ν hr
  refine ⟨by rw [e, update_self], fun y v h => ?_⟩
  rw [e]
  by_cases hy : y = z
  · subst hy; rw [update_self, f v h]
  · rwa [update_of_ne hy]

/-! ## The calls, written out -/
theorem low_key (x : KeyOp Γ) (t : LowSt Γ) :
    low C (.inr (.inl x)) t = (keyHost C true x t.keys).map fun r => (r.1, t.1, r.2, t.2.2) := by
  simp only [low, lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, base, PMF.map_comp]; rfl
theorem low_sec (x : SecOp Γ) (t : LowSt Γ) :
    low C (.inr (.inr (.inl x))) t = (lateHost x t.sec).map fun r => (r.1, t.1, t.keys, r.2, t.toss) := by
  simp only [low, lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, PMF.map_comp]; rfl
theorem low_toss (x : TossOp Γ) (t : LowSt Γ) :
    low C (.inr (.inr (.inr x))) t = (tossHost true x t.toss).map fun r => (r.1, t.1, t.keys, t.sec, r.2) := by
  simp only [low, lateLower, under, coinLayer, lawWith_map, lawWith_call, lateBase, base, PMF.map_comp]; rfl
theorem low_coin (x : CoinOp Γ) (t : LowSt Γ) : low C (.inl x) t =
    (lawWith (lateBase C true true) (coinLayer (R := Rest.Ans) C true (.inl x) t.1) t.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem base_pad (x : PadOp Γ) (b : BaseSt Γ) :
    lawWith (lateBase C true true) (padCall x) b = (padHost C true x b.1).map fun r => (r.1, r.2, b.2) := lawWith_call ..

/-! ## Calls that only read -/
theorem Reads.refl (t : LowSt Γ) : Reads t t :=
  ⟨rfl, rfl, fun _ _ => id, rfl, rfl, fun _ _ => id, id, fun _ _ => id, rfl, id⟩
theorem Reads.trans {a b c : LowSt Γ} (h : Reads a b) (h' : Reads b c) : Reads a c :=
  ⟨h'.coins.trans h.coins, h'.lam.trans h.lam, fun z v e => h'.hidden z v (h.hidden z v e), h'.names.trans h.names, h'.made.trans h.made,
    fun z v e => h'.table z v (h.table z v e), fun e => h'.seen (h.seen e), fun z v e => h'.toss z v (h.toss z v e),
    h'.tags.trans h.tags, fun e => h.unready (h'.unready e)⟩
/-- Only the tables of the keys grow. -/
def Keeps (b b' : BaseSt Γ) : Prop := b'.2 = b.2 ∧ ∀ z v, b.1.hidden z = some v → b'.1.hidden z = some v
theorem Keeps.refl (b : BaseSt Γ) : Keeps b b := ⟨rfl, fun _ _ => id⟩
theorem Keeps.trans {a b c : BaseSt Γ} (h : Keeps a b) (h' : Keeps b c) : Keeps a c :=
  ⟨h'.1.trans h.1, fun z v e => h'.2 z v (h.2 z v e)⟩
theorem Keeps.reads {c c' : CoinSt Γ} {b b' : BaseSt Γ} (h : Keeps b b') (e : c'.coins = c.coins) (e' : c'.lam = c.lam) :
    Reads (c, b) (c', b') := by
  obtain ⟨k, s⟩ := b; obtain ⟨k', s'⟩ := b'; obtain ⟨rfl, h⟩ := h
  exact ⟨e, e', h, rfl, rfl, fun _ _ => id, id, fun _ _ => id, rfl, id⟩
variable {C}
theorem mem_hidden {k : KeySt Γ} {z : Ora₂ Γ} {r : z.Ans × KeySt Γ} (hr : r ∈ (k.readHidden z).support) :
    r.2.hidden z = some r.1 ∧ ∀ y v, k.hidden y = some v → r.2.hidden y = some v := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ro_keeps hy
theorem mem_padHost {x : PadOp Γ} {k : KeySt Γ} {r : Coin × KeySt Γ} (hr : r ∈ (padHost C true x k).support) :
    (∀ y v, k.hidden y = some v → r.2.hidden y = some v) ∧
      (x.2.1 ≠ x.2.2.1 → x.2.1 ∉ C → x.2.2.1 ∉ C → padAt r.2 x.1 x.2.1 x.2.2.2 x.2.2.1 = some r.1) := by
  unfold padHost at hr
  dsimp only at hr
  split_ifs at hr with h₁ h₂
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨fun _ _ => id, fun h => absurd h₁ h⟩
  · exact ⟨(mem_hidden hr).2, fun _ _ _ => (mem_hidden hr).1⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun _ _ => id, fun _ a b => absurd ⟨rfl, a, b⟩ h₂⟩
theorem mem_keyHost {x : KeyOp Γ} {k : KeySt Γ} {r : x.Ans × KeySt Γ} (hr : r ∈ (keyHost C true x k).support) :
    ∀ y v, k.hidden y = some v → r.2.hidden y = some v := by
  cases x <;> simp only [keyHost] at hr <;> (try split_ifs at hr) <;> first
    | exact (mem_hidden hr).2 | exact (mem_padHost hr).1
    | (obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact fun _ _ => id)
    | (rw [PMF.mem_support_pure_iff] at hr; subst hr; exact fun _ _ => id)
theorem mem_pad {x : PadOp Γ} {b : BaseSt Γ} {r : Coin × BaseSt Γ} (hr : r ∈ (lawWith (lateBase C true true) (padCall x) b).support) :
    Keeps b r.2 ∧ (x.2.1 ≠ x.2.2.1 → x.2.1 ∉ C → x.2.2.1 ∉ C → padAt r.2.1 x.1 x.2.1 x.2.2.2 x.2.2.1 = some r.1) := by
  rw [base_pad] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨⟨rfl, (mem_padHost hy).1⟩, (mem_padHost hy).2⟩
theorem signed_congr {G : Type} [AddCommGroup G] {S : Finset (Party Γ.ρ)} {i : Party Γ.ρ} {f g : Party Γ.ρ → G}
    (h : ∀ l ∈ S.erase i, f l = g l) : signed S i f = signed S i g := sum_congr rfl fun l hl => by rw [h l hl]
theorem mem_part {P : Coins Γ} {id : B32} {i : Party Γ.ρ} (hi : i ∉ C) {n : ℕ} {b : BaseSt Γ} {r : Coin × BaseSt Γ}
    (hr : r ∈ (lawWith (lateBase C true true) (part C P id i n) b).support) : Keeps b r.2 ∧ ∃ w : Party Γ.ρ → Coin,
      (∀ l ∈ (P.set \ C).erase i, padAt r.2.1 id i n l = some (w l)) ∧ r.1 = P.shares.elim 0 (· n i) + signed (P.set \ C) i w := by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨a, e⟩ := mem_members Keeps.refl Keeps.trans (Post := fun l a b => padAt b.1 id i n l = some a)
    (fun l a s s' h k => k.2 _ _ h) (fun l hl s r hr => ⟨(mem_pad hr).1, (mem_pad hr).2 (ne_of_mem_erase hl).symm hi
      (mem_sdiff.1 (mem_of_mem_erase hl)).2⟩) b y hy
  exact ⟨a, y.1, e, rfl⟩
theorem mem_read {s : TossSt Γ} {z : Ora₂ Γ} {r : z.Ans × TossSt Γ} (hr : r ∈ (s.read z).support) :
    r.2.table z = some r.1 ∧ (∀ y v, s.table y = some v → r.2.table y = some v) ∧ r.2.tags = s.tags ∧ r.2.unready = s.unready := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨(ro_keeps hy).1, (ro_keeps hy).2, rfl, rfl⟩
theorem mem_tossAsk {s : TossSt Γ} {z : Ora₂ Γ} {r : z.Ans × TossSt Γ} (hr : r ∈ (tossHost true (.ask z) s).support) :
    ((∀ seed l n, z ≠ .tossOut seed l n) → r.2.table z = some r.1) ∧ (∀ y v, s.table y = some v → r.2.table y = some v) ∧
      r.2.tags = s.tags ∧ r.2.unready = s.unready := by
  cases z
  case tossOut seed l n =>
    refine ⟨fun h => absurd rfl (h seed l n), ?_⟩
    simp only [tossHost] at hr
    split at hr
    · split at hr
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨fun _ _ => id, rfl, rfl⟩
      · exact (mem_read hr).2
    · exact (mem_read hr).2
  case link seed => obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (mem_read hy).imp_left fun h _ => h
  all_goals exact (mem_read hr).imp_left fun h _ => h
theorem mem_toss {z : Ora₂ Γ} {t : LowSt Γ} {r : z.Ans × LowSt Γ} (hr : r ∈ (lawWith (low C) (toss (.ask z)) t).support) :
    Reads t r.2 ∧ ((∀ seed l n, z ≠ .tossOut seed l n) → r.2.toss.table z = some r.1) := by
  rw [toss, lawWith_call, low_toss] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, b, c, d⟩ := mem_tossAsk hy
  exact ⟨⟨rfl, rfl, fun _ _ => id, rfl, rfl, fun _ _ => id, id, b, c, d.mp⟩, a⟩
theorem mem_ask {z : Point Γ} {t : LowSt Γ} {r : Dig × LowSt Γ} (hr : r ∈ (lawWith (low C) (sec (.ask z)) t).support) :
    Reads t r.2 ∧ r.2.sec.table z = some r.1 := by
  rw [sec, lawWith_call, low_sec] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨⟨rfl, rfl, fun _ _ => id, rfl, rfl, (ro_keeps hw).2, fun e => ?_, fun _ _ => id, rfl, id⟩, (ro_keeps hw).1⟩
  show update t.sec.seen z (some w.1) = w.2
  rw [e, (mem_ro _ hw).1]; congr!
theorem mem_keyed {x : KeyOp Γ} {t : LowSt Γ} {r : x.Ans × LowSt Γ} (hr : r ∈ (lawWith (low C) (keyed x) t).support) : Reads t r.2 := by
  rw [keyed, lawWith_call, low_key] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact Keeps.reads (b := t.2) ⟨rfl, mem_keyHost hy⟩ rfl rfl
theorem mem_oracle {z : Ora₂ Γ} {t : LowSt Γ} {r : z.Ans × LowSt Γ} (hr : r ∈ (lawWith (low C) (oracle z) t).support) : Reads t r.2 := by
  cases z
  case tossCommit | checkCommit | shareCommit => exact (mem_ask hr).1
  case pads key id a b n => exact mem_keyed (x := .pub (.pads key id a b n)) hr
  case checkPad key id v a b => exact mem_keyed (x := .pub (.checkPad key id v a b)) hr
  all_goals exact (mem_toss hr).1
theorem mem_touch {i l : Party Γ.ρ} {id : B32} {n : ℕ} {t : LowSt Γ} {r : Unit × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (coin (.touch i id l n)) t).support) :
    Reads t r.2 ∧ (i ≠ l → i ∉ C → l ∉ C → padAt r.2.keys id i n l ≠ none) := by
  rw [coin, lawWith_call, low_coin] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  exact ⟨(mem_pad hw).1.reads rfl rfl, fun a b c => by simp [LowSt.keys, (mem_pad hw).2 a b c]⟩
theorem mem_share {i : Party Γ.ρ} {id : B32} {n : ℕ} {t : LowSt Γ} {r : Score × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (coin (.share i id n)) t).support) : Reads t r.2 := by
  rw [coin, lawWith_call, low_coin] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [coinLayer, cell, if_true] at hy
  rcases e : t.1.coins id with _ | P <;> simp only [e, Option.elim] at hy
  · rw [mem_lawWith_pure] at hy; subst hy; exact .refl _
  split at hy
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    split at hw
    · rw [mem_lawWith_pure] at hw; subst hw; exact (Keeps.refl _).reads rfl rfl
    · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
      rw [(mem_lawWith_sample.1 hv).2]; exact (Keeps.refl _).reads rfl rfl
  · rw [mem_lawWith_pure] at hy; subst hy; exact .refl _
theorem law_named (id : B32) (t : LowSt Γ) : lawWith (low C) (coin (.named id)) t = .pure (named C t.1 id, t) := by
  rw [coin, lawWith_call, low_coin]; exact PMF.pure_map ..
theorem law_seen (t : LowSt Γ) : lawWith (low C) (sec .seen) t = .pure (t.sec.seen, t) := by
  rw [sec, lawWith_call, low_sec]; exact PMF.pure_map ..
theorem law_make {h : Name Γ} {t : LowSt Γ} (x : Ext) (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = none) :
    lawWith (low C) (sec (.make h x)) t = (Common.unif Dig).map fun d => (d, t.withMade h x d) := by
  rw [sec, lawWith_call, low_sec, late_make x h₁ h₂, PMF.map_comp]; rfl
theorem law_show {h : Name Γ} {t : LowSt Γ} {x : Ext} {d : Dig} (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = some (x, d)) :
    lawWith (low C) (sec (.show h)) t = (Common.unif B32).map fun a => (a, t.withName h x d a) := by
  rw [sec, lawWith_call, low_sec, late_show h₁, PMF.map_comp]
  simp only [SecSt.named, h₂, Option.elim]; rfl
theorem mem_link {i : Party Γ.ρ} {id : B32} {lam : Four} {t : LowSt Γ} {P : Coins Γ} (hP : t.1.coins id = some P) (hi : i ∉ C)
    (taken : i ∈ P.taken) (new : t.1.lam (id, i) = none) {r : (ℕ → Triple) × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (coin (.link i id lam)) t).support) : Reads (t.withLam id i lam) r.2 ∧ ∀ n < P.order.size,
      r.1 n = triple lam (P.shares.elim 0 (· n i) + signed (P.set \ C) i fun l => (padAt r.2.keys id i n l).getD 0) := by
  rw [coin, lawWith_call, low_coin] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [coinLayer, hP, Option.elim, new, Option.getD_none, hi, taken, not_false_eq_true, and_self, if_true] at hy
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨a, e⟩ := mem_each Keeps.refl Keeps.trans (Post := fun (n : Fin (P.order.size)) c b => ∃ w : Party Γ.ρ → Coin,
      (∀ l ∈ (P.set \ C).erase i, padAt b.1 id i n l = some (w l)) ∧ c = P.shares.elim 0 (· n i) + signed (P.set \ C) i w)
    (fun n a s s' ⟨w, h, e⟩ k => ⟨w, fun l hl => k.2 _ _ (h l hl), e⟩) (fun n s r hr => mem_part hi hr) t.2 w hw
  refine ⟨a.reads rfl rfl, fun n hn => ?_⟩
  obtain ⟨v, hv, e⟩ := e ⟨n, hn⟩
  simp only [dif_pos hn, e]
  exact congrArg _ (congrArg _ (signed_congr fun l hl => by simp [LowSt.keys, hv l hl]))
theorem mem_make {id : B32} {S : Finset (Party Γ.ρ)} {B : Order Γ} {last : Party Γ.ρ} {v : ℕ → Party Γ.ρ → Coin} {t : LowSt Γ}
    {r : Unit × LowSt Γ} (hr : r ∈ (lawWith (low C) (coin (.make id S B last v)) t).support) :
    r.2 = t ∨ t.1.coins id = none ∧ ∃ P, Dealt C P ∧ r.2 = t.withCoins id P := by
  rw [coin, lawWith_call, low_coin] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨w, b⟩, hw, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨hw, rfl⟩ := mem_lawWith_sample.1 hw
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hw
  dsimp only
  split
  · rename_i h; exact .inr ⟨h.2.1, _, ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1, fun _ e => by cases e⟩, rfl⟩
  · exact .inl rfl
theorem mem_take {id : B32} {S : Finset (Party Γ.ρ)} {B : Order Γ} {i : Party Γ.ρ} {t : LowSt Γ} {r : Option (ℕ → Coin) × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (coin (.take i id S B)) t).support) : r.1 = none ∧ r.2 = t ∨ ∃ P ∈ t.1.coins id, P.set = S ∧ P.order = B ∧
      i ∈ S ∧ i ∉ P.taken ∧ r.1 ≠ none ∧ ∃ v ∈ (P.shares.elim P.deal pure).support, r.2 = t.withCoins id (took P i v) := by
  rw [coin, lawWith_call, low_coin] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨w, b⟩, hw, rfl⟩ := mem_lawWith_map.1 hy
  obtain ⟨hw, rfl⟩ := mem_lawWith_sample.1 hw
  rcases e : t.1.coins id with _ | P <;> simp only [ideal₂, e] at hw
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hw; exact .inl ⟨rfl, rfl⟩
  split at hw
  · rename_i h
    obtain ⟨v, hv, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hw
    exact .inr ⟨P, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, by simp, v, hv, rfl⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hw; exact .inl ⟨rfl, rfl⟩
theorem mem_fix {id : B32} {tr : Bytes} {sn : Option (ℕ × Dig)} {L : Party Γ.ρ → Option (Dig × Dig × B32)} {size : ℕ} {off : ℕ → Score × Four} {t : LowSt Γ}
    (new : t.toss.tags id = none) {r : Unit × LowSt Γ} (hr : r ∈ (lawWith (low C) (toss (.fix id tr sn L size off)) t).support) :
    ∃ tag T, r.2 = (t.1, t.keys, t.sec, T) ∧ T.table = update t.toss.table (Ora₂.toss tr sn id L) (some tag) ∧
      T.tags = update t.toss.tags id (some tag) ∧ T.unready = t.toss.unready := by
  rw [toss, lawWith_call, low_toss] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [tossHost, new, and_self, if_true] at hy
  obtain ⟨tag, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨tag, _, rfl, rfl, rfl, rfl⟩
theorem law_ready (id : B32) (seed : Dig) (ok : Prop) (t : LowSt Γ) : lawWith (low C) (toss (.ready id seed ok)) t =
    .pure ((), t.1, t.keys, t.sec, { t.toss with unready := t.toss.unready ∨ ¬ (ok ∧ t.toss.tags id = some seed) }) := by
  rw [toss, lawWith_call, low_toss]; exact PMF.pure_map ..
theorem mem_asks {S : Finset (Party Γ.ρ)} {z : Party Γ.ρ → Point Γ} {t : LowSt Γ} {r : (Party Γ.ρ → Dig) × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (forMembers S 0 fun l => sec (.ask (z l))) t).support) :
    Reads t r.2 ∧ ∀ l ∈ S, r.2.sec.table (z l) = some (r.1 l) :=
  mem_members Reads.refl Reads.trans (Post := fun l d t => t.sec.table (z l) = some d) (fun _ _ _ _ h k => k.table _ _ h)
    (fun _ _ _ _ hr => mem_ask hr) t r hr
theorem mem_made {h : Name Γ} {t : LowSt Γ} {x : Ext} (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = none) {r : Dig × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (sec (.make h x)) t).support) : r.2 = t.withMade h x r.1 := by
  rw [law_make x h₁ h₂] at hr; obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
theorem mem_shown {h : Name Γ} {t : LowSt Γ} {x : Ext} {d : Dig} (h₁ : t.sec.names h = none) (h₂ : t.sec.made h = some (x, d))
    {r : B32 × LowSt Γ} (hr : r ∈ (lawWith (low C) (sec (.show h)) t).support) : r.2 = t.withName h x d r.1 := by
  rw [law_show h₁ h₂] at hr; obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl

end Glaze.Game.Hybrid.Links
