import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameBase
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameOwn
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameLow` at the constants of ML-DSA-87.
/-! # Reads of the oracles of the pool keep the relation -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)

/-- The relation, with all above the coins and above the simulator's tables fixed. -/
def LowRel (g : Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)) (H : Bytes → Option Out) (u : Up Γ) (w : Log (scheme₂ Γ))
    (st : Party Γ.ρ → State₂ Γ) (a : LowSt Γ) (b : Stand Γ × Game₁ Γ) : Prop := Rel C k (g, H, u, a) ((w, st, b.1), b.2)
variable {C k}
theorem joined_update {b b' : BaseSt Γ} {z : Ora₂ Γ} {v : z.Ans} (h₁ : joined b' z = some v) (h₂ : ∀ y, y ≠ z → joined b' y = joined b y) :
    joined b' = update (joined b) z (some v) := funext fun y => by
  by_cases e : y = z
  · subst e; rw [update_self, h₁]
  · rw [update_of_ne e, h₂ y e]
theorem put_self (T : Tab (Ora₂.Ans (Γ := Γ))) (z v) : update T z (some v) z = some v := update_self ..
variable {s : Left Γ} {t : Right Γ}
theorem Rel.low_good (h : Rel C k s t) : ¬ s.toss.Bad := fun e => h.good (.inr e)
theorem Rel.put_table (h : Rel C k s t) {b : BaseSt Γ} {z : Ora₂ Γ} {v : z.Ans} (h₁ : joined b z = some v)
    (h₂ : ∀ y, y ≠ z → joined b y = joined s.2.2.2.2 y) (h₃ : b.1.hidden = s.key.hidden) {s' : Left Γ} {w st γ}
    (R : Rel C k s' ((w, st, { t.stand with table := joined b, hidden := b.1.hidden }), γ)) :
    Rel C k s' ((w, st, { t.stand with table := update t.stand.table z (some v) }), γ) := by
  rwa [joined_update h₁ h₂, h₃, ← h.tables.pool, ← h.tables.hidden] at R
/-- A public read of a commitment. -/
theorem Rel.ask (h : Rel C k s t) {z : Ora₂ Γ} {pt : Point Γ} {v : Dig} {v' : z.Ans} (e : s.sec.table pt = none ∨ s.sec.table pt = some v)
    (h₁ : joined (s.key, { s.sec with table := update s.sec.table pt (some v), seen := update s.sec.seen pt (some v) }, s.toss) z = some v')
    (h₂ : ∀ y, y ≠ z → joined (s.key, { s.sec with table := update s.sec.table pt (some v), seen := update s.sec.seen pt (some v) },
      s.toss) y = joined s.2.2.2.2 y) :
    Rel C k (s.1, s.hash, s.up, s.coin, s.key, { s.sec with table := update s.sec.table pt (some v), seen := update s.sec.seen pt (some v) },
      s.toss) ((t.log, t.st, { t.stand with table := update t.stand.table z (some v') }), t.2) := by
  refine h.put_table h₁ h₂ rfl (h.base _ _ _ rfl rfl (.refl _) rfl rfl (Grows.put (V := fun _ => Dig) e) (fun id i x ne => ?_) rfl rfl rfl rfl rfl
    (.refl _) (fun _ _ _ _ e => .inl e) h.low_good)
  by_cases c : ((0, id, i), 0, x) = pt
  · subst c; simp at ne
  · simpa only [update_of_ne c] using ne
/-- A public read of a pad. -/
theorem Rel.pub (h : Rel C k s t) {z : Ora₂ Γ} {v : z.Ans}
    (h₁ : joined ({ s.key with pub := update s.key.pub z (some v) }, s.sec, s.toss) z = some v)
    (h₂ : ∀ y, y ≠ z → joined ({ s.key with pub := update s.key.pub z (some v) }, s.sec, s.toss) y = joined s.2.2.2.2 y) :
    Rel C k (s.1, s.hash, s.up, s.coin, { s.key with pub := update s.key.pub z (some v) }, s.sec, s.toss)
      ((t.log, t.st, { t.stand with table := update t.stand.table z (some v) }), t.2) :=
  h.put_table h₁ h₂ rfl (h.base _ _ _ rfl rfl (.refl _) rfl rfl (.refl _) (fun _ _ _ e => e) rfl rfl rfl rfl rfl
    (.refl _) (fun _ _ _ _ e => .inl e) h.low_good)
/-- A read of a private pad. -/
theorem Rel.hide (h : Rel C k s t) {z : Ora₂ Γ} {v : z.Ans} (e : s.key.hidden z = none ∨ s.key.hidden z = some v) :
    Rel C k (s.1, s.hash, s.up, s.coin, { s.key with hidden := update s.key.hidden z (some v) }, s.sec, s.toss)
      ((t.log, t.st, { t.stand with hidden := update t.stand.hidden z (some v) }), t.2) := by
  have := h.base { s.key with hidden := update s.key.hidden z (some v) } s.sec s.toss rfl rfl (.put e) rfl rfl (.refl _) (fun _ _ _ e => e)
    rfl rfl rfl rfl rfl (.refl _) (fun _ _ _ _ e => .inl e) h.low_good
  have e' : joined ({ s.key with hidden := update s.key.hidden z (some v) }, s.sec, s.toss) = t.stand.table :=
    (funext fun y => by cases y <;> rfl : _ = joined s.2.2.2.2).trans h.tables.pool.symm
  rw [e'] at this
  rw [h.tables.hidden]; exact this
/-- A read in the table of the tosses. -/
theorem Rel.read (h : Rel C k s t) {z : Ora₂ Γ} {v : z.Ans} {total : Prop} (e : s.toss.table z = none ∨ s.toss.table z = some v)
    (h₁ : joined (s.key, s.sec, { s.toss with table := update s.toss.table z (some v), total }) z = some v)
    (h₂ : ∀ y, y ≠ z → joined (s.key, s.sec, { s.toss with table := update s.toss.table z (some v), total }) y = joined s.2.2.2.2 y)
    (link : ∀ tag id, s.toss.tossed tag = some id → ∀ lam ∈ update s.toss.table z (some v) (.link tag), s.toss.table (.link tag) = some lam ∨
      ∀ n < s.toss.size id, ¬ ((s.toss.off id n).1 ≠ 0 ∧ ∀ j, (s.toss.off id n).2 j + (lam : Four) j * (s.toss.off id n).1 = 0))
    (good : ¬ total) :
    Rel C k (s.1, s.hash, s.up, s.coin, s.key, s.sec, { s.toss with table := update s.toss.table z (some v), total })
      ((t.log, t.st, { t.stand with table := update t.stand.table z (some v) }), t.2) :=
  h.put_table h₁ h₂ rfl (h.base _ _ _ rfl rfl (.refl _) rfl rfl (.refl _) (fun _ _ _ e => e) rfl rfl rfl rfl rfl
    (.put e) link fun b => h.low_good (b.imp_right (·.imp_right (·.imp_left fun e => (good e).elim))))
/-- The check holds each pool whose list is complete. -/
theorem Rel.listed (h : Rel C k s t) {id} (e : s.up.lists id ≠ none) : ∃ q c, t.cfg.shared id = some q ∧ s.coin.coins id = some c ∧
    q.set = c.set ∧ q.order.size = s.toss.size id ∧ q.tag = s.toss.tags id ∧ ∀ n, q.twists n = s.toss.twists (id, n) := by
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨c, hc, all, size, -⟩ := (h.seats.lists id).2 L hL
  obtain ⟨p, hp, -⟩ := all _ (h.seats.taken id c hc).2.2.1
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [Option.mem_def.1 hp] using (h.pools.absent id).1 e c.last
  obtain ⟨c', hc', a₁, a₂, a₃, -, -, a₄, -⟩ := h.pools.present id q hq
  obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
  exact ⟨q, c, hq, hc, a₁, by rw [a₂, size], a₃, a₄⟩
/-- The network reads a twist from the check. -/
theorem net_twist {γ : Game₁ Γ} {id q} (hq : γ.1.shared id = some q) (n) : checkHost Qa Qs (.ideal none (.twist id n)) γ =
    if q.tag ≠ none ∧ n < q.order.size then (peek (q.twists n) (tossed Γ.ρ Γ.R)).map fun ω => (some (some ω),
      { γ.1 with shared := update γ.1.shared id (some { q with twists := update q.twists n (some ω) }) }, γ.2)
    else .pure (some none, γ) := by
  rw [check_ideal _ _ (by simp)]
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, lawWith_map]
  split_ifs
  · simp only [lawWith_map, lawWith_cell, PMF.map_comp]; rfl
  · simp only [lawWith_pure, PMF.pure_map]; rw [← hq, update_eq_self]

variable {g : Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)} {H : Bytes → Option Out} {u : Up Γ} {w : Log (scheme₂ Γ)}
  {st : Party Γ.ρ → State₂ Γ} {c : Option (Party Γ.ρ)} {Qa Qs}
theorem lowR_read {z : Ora₂ Γ} (e : ∀ g, below C c (.inl (.inr (.inr z))) g = g.read z) {b : Stand Γ × Game₁ Γ} {o} (eo : b.1.table z = o) :
    lawWith (lowR C Qa Qs c) (ora₂ z) b =
      (peek o z.law).map fun v => (v, { b.1 with table := update b.1.table z (some v) }, b.2) := by
  rw [lowR_ora₂, e, law_read, PMF.map_comp, ← eo]; rfl
theorem lowL_ask (pt : Point Γ) (a : LowSt Γ) : lawWith (lowL C) (sec (.ask pt)) a =
    (peek (a.2.2.1.table pt) (Common.unif Dig)).map fun v => (v, a.1, a.2.1,
      { a.2.2.1 with table := update a.2.2.1.table pt (some v), seen := update a.2.2.1.seen pt (some v) }, a.2.2.2) := by
  rw [lowL_sec, secHost, ro_peek, PMF.map_comp, PMF.map_comp]; rfl
theorem lowL_pub (z : Ora₂ Γ) (a : LowSt Γ) : lawWith (lowL C) (keyed (.pub z)) a =
    (peek (a.2.1.pub z) z.law).map fun v => (v, a.1, { a.2.1 with pub := update a.2.1.pub z (some v) }, a.2.2) := by
  rw [lowL_keyed, keyHost, KeySt.readPub, ro_peek, PMF.map_comp, PMF.map_comp]; rfl
theorem toss_read (z : Ora₂ Γ) (s : TossSt Γ) :
    s.read z = (peek (s.table z) z.law).map fun v => (v, { s with table := update s.table z (some v) }) := by
  rw [TossSt.read, ro_peek, PMF.map_comp]; rfl
/-- Reads of commitments. -/
theorem sim_commit {z : Ora₂ Γ} (hz : z matches .tossCommit .. | .checkCommit .. | .shareCommit ..) :
    Sim (lowL C) (lowR C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle z) (ora₂ z) := fun a b h => by
  cases z <;> cases hz
  all_goals
    refine Till.of_eq (lowL_ask _ a) (lowR_read (fun _ => rfl) (congrFun h.tables.pool _)) fun v hv => .inr ⟨rfl, ?_⟩
    refine Rel.ask h (mem_peek hv) ?_ fun y hy => ?_
    · exact update_self ..
    · cases y <;> first | rfl | exact update_of_ne (fun e => hy (by cases e; rfl)) ..
/-- Reads of pads by the network. -/
theorem sim_pub {z : Ora₂ Γ} (hz : z matches .pads .. | .checkPad ..) (e : ∀ g, below C c (.inl (.inr (.inr z))) g = g.read z) :
    Sim (lowL C) (lowR C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (keyed (.pub z)) (ora₂ z) := fun a b h => by
  cases z <;> cases hz
  all_goals
    refine Till.of_eq (lowL_pub _ a) (lowR_read e (congrFun h.tables.pool _)) fun v hv => .inr ⟨rfl, ?_⟩
    refine Rel.pub h ?_ fun y hy => ?_
    · exact put_self ..
    · cases y <;> first | rfl | exact update_of_ne hy ..
theorem till_read {z : Ora₂ Γ} (hz : z matches .toss .. | .checkSeed .. | .weights .. | .view .. | .tossOut ..) {a : LowSt Γ} {b}
    (h : LowRel C k g H u w st a b) (e : tossHost true (.ask z) a.2.2.2 = a.2.2.2.read z)
    (e' : lawWith (checkHost Qa Qs) (below C c (.inl (.inr (.inr z))) b.1) b.2 = lawWith (checkHost Qa Qs) (b.1.read z) b.2) :
    Till (lowL C) (lowR C Qa Qs c) LowSt.Bad (toss (.ask z)) a (ora₂ z) b fun r r' => r.1 = r'.1 ∧ LowRel C k g H u w st r.2 r'.2 := by
  refine Till.of_eq (μ := peek (a.2.2.2.table z) z.law) (f := fun v => (v, a.1, a.2.1, a.2.2.1,
    { a.2.2.2 with table := update a.2.2.2.table z (some v) })) (g := fun v => (v, { b.1 with table := update b.1.table z (some v) }, b.2))
    ?_ ?_ fun v hv => .inr ⟨rfl, ?_⟩
  · rw [lowL_toss, e, toss_read, PMF.map_comp]; rfl
  · rw [lowR_ora₂, e', law_read, PMF.map_comp, show b.1.table z = a.2.2.2.table z from (congrFun h.tables.pool z).trans ?_]; rfl
    cases z <;> first | rfl | cases hz
  · refine Rel.read h (mem_peek hv) ?_ (fun y hy => ?_) (fun tag id _ lam hl => .inl ?_) fun e => h.low_good (.inr (.inr (.inl e)))
    · cases z <;> cases hz
      all_goals exact put_self ..
    · cases y <;> first | rfl | exact update_of_ne hy ..
    · rwa [Option.mem_def, update_of_ne (by rintro rfl; cases hz)] at hl
/-- Reads of seeds, weights and views. -/
theorem sim_plain {z : Ora₂ Γ} (hz : z matches .toss .. | .checkSeed .. | .weights .. | .view ..) :
    Sim (lowL C) (lowR C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle z) (ora₂ z) := fun a b h => by
  cases z <;> cases hz
  all_goals exact till_read rfl h rfl rfl
/-- A read of the challenge of links. -/
theorem till_link (seed : Dig) {a : LowSt Γ} {b} (h : LowRel C k g H u w st a b) :
    Till (lowL C) (lowR C Qa Qs c) LowSt.Bad (oracle (.link seed)) a (ora₂ (.link seed)) b fun r r' =>
      r.1 = r'.1 ∧ LowRel C k g H u w st r.2 r'.2 ∧ r.2.2.2.2.table (.link seed) = some r.1 := by
  let total (v : Four) : Prop := a.2.2.2.total ∨ a.2.2.2.table (.link seed) = none ∧ ∃ id ∈ a.2.2.2.tossed seed, ∃ n < a.2.2.2.size id,
    (a.2.2.2.off id n).1 ≠ 0 ∧ ∀ j, (a.2.2.2.off id n).2 j + v j * (a.2.2.2.off id n).1 = 0
  refine Till.of_eq (μ := peek (a.2.2.2.table (.link seed)) (Ora₂.link seed).law) (f := fun v => (v, a.1, a.2.1, a.2.2.1,
    { a.2.2.2 with table := update a.2.2.2.table (.link seed) (some v), total := total v })) ?_
    (lowR_read (fun _ => rfl) (congrFun h.tables.pool _)) fun v hv => ?_
  · refine (lowL_toss C _ a).trans ?_
    simp only [tossHost, toss_read, PMF.map_comp]; rfl
  by_cases bad : total v
  · exact .inl (.inr (.inr (.inl bad)))
  refine .inr ⟨rfl, Rel.read h (mem_peek hv) (put_self ..) (fun y hy => ?_) (fun tag id ht lam hl => ?_) bad, put_self ..⟩
  · cases y <;> first | rfl | exact update_of_ne hy ..
  · by_cases e : tag = seed
    · subst e
      obtain rfl : v = lam := by simpa using hl
      exact (mem_peek hv).symm.imp_right fun e n hn b => bad (.inr ⟨e, id, ht, n, hn, b⟩)
    · rw [Option.mem_def, update_of_ne (by simpa using e)] at hl; exact .inl hl
/-- A read of a twist. -/
theorem sim_twist (seed l n) :
    Sim (lowL C) (lowR C Qa Qs c) LowSt.Bad (LowRel C k g H u w st) (oracle (.tossOut seed l n)) (ora₂ (.tossOut seed l n)) := fun a b h => by
  have e : b.1.tossed seed = a.2.2.2.tossed seed := congrFun h.tables.tossed seed
  rcases ht : a.2.2.2.tossed seed with _ | id
  · refine till_read rfl h (by simp only [tossHost, ht]) ?_
    simp only [below, e, ht, Option.elim_none, pure_bind]
  have tag : a.2.2.2.tags id = some seed := h.seats.tossed seed id ht
  have hl : u.lists id ≠ none := fun e => by cases tag.symm.trans (h.seats.no_tag e)
  obtain ⟨q, c', hq, -, -, size, tg, tw⟩ := h.listed hl
  have e' : lawWith (checkHost Qa Qs) (below C c (.inl (.inr (.inr (.tossOut seed l n)))) b.1) b.2 =
      (checkHost Qa Qs (.ideal none (.twist id n)) b.2).bind fun r => lawWith (checkHost Qa Qs)
        (r.1.join.elim (b.1.read (.tossOut seed l n)) fun ω => pure (ω l, b.1)) r.2 := by
    simp only [below, e, ht, Option.elim_some, bind_map_left, move, lawWith_call_seq]
  rw [net_twist _ _ hq] at e'
  by_cases hn : n < a.2.2.2.size id
  · refine Till.of_eq (μ := peek (a.2.2.2.twists (id, n)) (tossed Γ.ρ Γ.R)) (f := fun ω => (ω l, a.1, a.2.1, a.2.2.1,
      { a.2.2.2 with twists := update a.2.2.2.twists (id, n) (some ω) })) (g := fun ω => (ω l, b.1,
      { b.2.1 with shared := update b.2.1.shared id (some { q with twists := update q.twists n (some ω) }) }, b.2.2)) ?_ ?_
      fun ω _ => .inr ⟨rfl, h.twist hq hl hn ω⟩
    · refine (lowL_toss C _ a).trans ?_
      simp only [tossHost, ht, if_pos hn]
      rw [ro_peek, PMF.map_comp, PMF.map_comp]; rfl
    · rw [lowR_ora₂, e', if_pos ⟨by rw [tg.trans tag]; simp, size ▸ hn⟩, tw, PMF.bind_map, PMF.map_bind]
      simp only [Function.comp, Option.join_some, Option.elim_some, lawWith_pure, PMF.pure_map]; rfl
  · refine till_read rfl h (by simp only [tossHost, ht, if_neg hn]) ?_
    rw [e', if_neg fun e => hn (e.2.trans_eq size), PMF.pure_bind]; rfl
/-- Each read by the network. -/
theorem sim_oracle (z : Ora₂ Γ) : Sim (lowL C) (lowR C Qa Qs none) LowSt.Bad (LowRel C k g H u w st) (oracle z) (ora₂ z) := by
  cases z
  case link seed => exact fun a b h => (till_link seed h).mono fun _ _ e => ⟨e.1, e.2.1⟩
  case tossOut => exact sim_twist _ _ _
  case pads => exact sim_pub rfl fun _ => by simp [below]
  case checkPad => exact sim_pub rfl fun _ => by simp [below]
  all_goals first | exact sim_commit rfl | exact sim_plain rfl
/-- A pad of a check share. -/
theorem sim_checkPad {i l : Party Γ.ρ} (hi : i ∉ C) (ne : i ≠ l) (id v) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    Sim (lowL C) (lowR C Qa Qs (some i)) LowSt.Bad (fun a b => LowRel C k g H u w st a b ∧ a.2.1.K = K) (keyed (.check id v i l))
      (ora₂ (.checkPad (if l ∈ C then K (min i l) (max i l) else 0) id v (min i l) (max i l))) := fun a b ⟨h, hK⟩ => by
  have m : min i l ∉ C ∧ max i l ∉ C ↔ l ∉ C := by rcases le_total i l with e | e <;> simp [e, hi]
  by_cases hl : l ∈ C
  · have e : lawWith (lowL C) (keyed (.check id v i l)) a =
        lawWith (lowL C) (keyed (.pub (.checkPad (K (min i l) (max i l)) id v (min i l) (max i l)))) a := by
      refine (lowL_keyed C _ a).trans (.trans ?_ (lowL_keyed C (.pub (.checkPad (K (min i l) (max i l)) id v (min i l) (max i l))) a).symm)
      subst hK
      simp only [keyHost, if_neg ne, hl, KeySt.pair, not_true, and_false, if_false]
    rw [if_pos hl]
    unfold Till
    rw [e]
    refine Till.support (sim_pub (z := .checkPad (K (min i l) (max i l)) id v (min i l) (max i l)) (c := some i) rfl
      (fun _ => by simp only [below, m, hl, not_true, and_false, if_false]) a b h) fun r hr r' m => ⟨m.1, m.2, ?_⟩
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lowL_pub _ a ▸ hr)
    exact hK
  · have e : lawWith (lowL C) (keyed (.check id v i l)) a = (peek (a.2.1.hidden (.checkPad 0 id v (min i l) (max i l)))
        (Ora₂.checkPad 0 id v (min i l) (max i l)).law).map fun x =>
          (x, a.1, { a.2.1 with hidden := update a.2.1.hidden (.checkPad 0 id v (min i l) (max i l)) (some x) }, a.2.2) := by
      refine (lowL_keyed C _ a).trans ?_
      simp only [keyHost, if_neg ne, hi, hl, not_false_eq_true, and_self, if_true, KeySt.readHidden, ro_eq, PMF.map_comp]; rfl
    refine Till.of_eq e (g := fun x => (x, { b.1 with hidden := update b.1.hidden (.checkPad 0 id v (min i l) (max i l)) (some x) }, b.2)) ?_
      fun x hx => .inr ⟨rfl, h.hide (mem_peek hx), hK⟩
    refine (lowR_ora₂ C Qa Qs _ _ b).trans ?_
    simp only [below, m, hl, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true]
    refine (congrArg _ (law_readHidden ..)).trans ((PMF.map_comp ..).trans ?_)
    rw [show b.1.hidden = a.2.1.hidden from h.tables.hidden]; rfl

end Glaze.Game.Hybrid
