import Ml87.Glaze.Joined.Proof.Pool.SimListRel
import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyCalls
-- A copy of `Glaze.Joined.Proof.Pool.SimPoolSteps` at the constants of ML-DSA-87.
/-! # Link, Check and the pass, on both sides -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Hybrid.Links (mem_each)
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : Sid} {p : Seat Γ} {c : Late Γ}

/-! ## Values -/
theorem hat_nil : hat 0 = 0 := funext fun j => sum_eq_zero fun t _ => by unfold selfAdjoint; split_ifs <;> simp
theorem base_part (hi : i ∉ C) (S n) (b : BaseSt Γ) (pads : ∀ l ∈ (S \ C).erase i, b.1.hidden (.pads 0 id (min i l) (max i l) n) ≠ none) :
    lawWith (base C true true) (part C S id i n) b =
      .pure (signed (S \ C) i fun l => (b.1.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Quartet), b) := by
  rw [part, lawWith_map, forMembers, lawWith_each_pure (v := fun l => if l ∈ (S \ C).erase i then
    (b.1.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Quartet) else 0), PMF.pure_map]
  · exact congrArg (fun x => PMF.pure (x, b)) (sum_congr rfl fun l hl => by simp only [if_pos hl])
  · intro l
    split_ifs with hl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (pads l hl)
      refine (lawWith_call ..).trans ?_
      simp only [base, padHost, if_neg (mem_erase.1 hl).1.symm, hi, (mem_sdiff.1 (mem_erase.1 hl).2).2, not_false_eq_true, and_self, if_true,
        KeySt.readHidden]
      rw [ro_some _ hv, PMF.pure_map, PMF.pure_map, hv]; rfl
    · rfl
theorem lowL_link {s : Left Γ ν} (A : Sat C s i id p) (lam : Columns) {a : CoinSt Γ} (hc : a.coins id = some c) (set : c.set = p.set) (order : c.order = p.order.bare)
    (free : a.lam (id, i) = none) : ∃ x : ℕ → Four,
    lawWith (lowL C) (coin (.link i id lam)) (a, s.2.2.2.2) = .pure (x, { a with lam := update a.lam (id, i) (some lam) }, s.2.2.2.2) ∧
    ∀ g, x g + linkOf lam (p.known g).1 (p.known g).2 = linkOf lam (padsAt C s.key.hidden i id p g).1 (padsAt C s.key.hidden i id p g).2 := by
  let y (g) := signed (p.set \ C) i fun l => (s.key.hidden (.pads 0 id (min i l) (max i l) g)).getD (0 : Quartet)
  have size : c.order.quartets = p.order.quartets := by rw [order]; rfl
  refine ⟨padWith 0 fun g : Fin c.order.quartets => linkOf lam (y g).1 (y g).2, (lowL_coin C _ _).trans ?_, fun g => ?_⟩
  · simp only [coinLayer, hc, Option.elim_some, set]
    rw [if_pos ⟨mem_sdiff.2 ⟨A.honest.2.1, A.honest.1⟩, free⟩, lawWith_map,
      lawWith_each_pure fun n : Fin c.order.quartets => base_part A.honest.1 _ n _ (A.pads n (size ▸ n.2)), PMF.pure_map, PMF.pure_map]
  · simp only [padsAt, padWith, dite_eq_ite, size]
    split_ifs with hn
    · rw [linkOf_add, add_comm]
    · rw [A.blank.2.2.2.2.2.2 g (not_lt.1 hn), zero_add]
theorem lowL_tie (shift) {a : LowSt Γ} {v} (new : (id, i) ∉ a.1.tied) (hv : a.2.1.own (id, i) = some v) :
    lawWith (lowL C) (coin (.tie i id shift)) a = .pure (v, { a.1 with tied := insert (id, i) a.1.tied }, a.2) := by
  refine (lowL_coin C _ _).trans ?_
  simp only [coinLayer, if_pos new, lawWith_map, padCall]
  erw [lawWith_call]
  simp only [base, padHost, if_true]
  erw [ro_some _ hv]
  simp only [PMF.pure_map, add_zero]
/-- The session once `i` has opened, and once it has vouched. -/
def openedBy (c : Late Γ) (i : Party Γ.ρ) (x : (Party Γ.ρ → Option B32) × Columns) : Late Γ := { c with opened := update c.opened i ((c.opened i).or (some x)) }
def vouchedBy (c : Late Γ) (i : Party Γ.ρ) (v : Transcript Γ) : Late Γ := { c with vouched := update c.vouched i ((c.vouched i).or (some v)) }
theorem late_open {bad x lam} {z : Sid → Option (Late Γ)} (hc : z id = some c) (hi : i ∈ c.sealed) :
    (late Γ).own bad i (.open id x lam) z = .pure ((), update z id (some (openedBy c i (x, lam)))) := by
  simp only [hc, Option.map_some, if_pos hi]; rfl
theorem late_vouch {bad} {v : Transcript Γ} {z : Sid → Option (Late Γ)} (hc : z id = some c) (h : (c.opened i).map (·.2) = some v.lam ∧ v.links.length = c.order.quartets) :
    (late Γ).own bad i (.vouch id v) z = .pure ((), update z id (some (vouchedBy c i v))) := by
  simp only [hc, Option.map_some, if_pos h]; rfl
theorem lowR_proveKey (hi : i ∉ C) (r x) (b : Stand Γ × Game₁ Γ) : lawWith (lowR ν C Qa Qs (some i)) (post₂ (.proveKey r x)) b =
    if ∃ y, b.1.ideal.2.keyed r = some (some (some i, y)) then
      .pure (true, { b.1 with ideal := (b.1.ideal.1, { b.1.ideal.2 with tied := insert (r, x) b.1.ideal.2.tied }) }, b.2) else .pure (false, b) := by
  split_ifs with h
  · refine (lawWith_call ..).trans ?_
    simp only [lowR, under, below]
    rw [if_pos ⟨⟨i, rfl, hi⟩, h⟩, lawWith_pure, PMF.pure_map]
  · rw [lowR_post₂ C Qa Qs _ _ (by simp only [below]; exact if_neg fun e => h e.2)]
    have : ¬ ((∃ y, b.1.ideal.2.keyed r = some (some (some i, y)) ∧ x.Holds y) ∨ some i = none ∧ ¬ r.2.1 ∈ C ∧ ∀ j y, b.1.ideal.2.keyed r ≠ some (some (some j, y))) := by
      rintro (⟨y, e, -⟩ | ⟨⟨⟩, -⟩); exact h ⟨y, e⟩
    simp only [board, this, if_false, decide_false]; exact PMF.pure_map ..
/-- The tables of secrets and tosses grow. -/
def More (a a' : LowSt Γ) : Prop := Grows (V := fun _ => Dig) a.2.2.1.table a'.2.2.1.table ∧ Grows a.2.2.2.table a'.2.2.2.table
theorem More.refl (a : LowSt Γ) : More a a := ⟨.refl _, .refl _⟩
theorem More.trans {a b c : LowSt Γ} (h : More a b) (h' : More b c) : More a c := ⟨fun _ _ e => h'.1 _ _ (h.1 _ _ e), fun _ _ e => h'.2 _ _ (h.2 _ _ e)⟩
theorem more_commit (l x) (a : LowSt Γ) : ∀ r ∈ (lawWith (lowL C) (oracle (.tossCommit id l x)) a).support, More a r.2 ∧ r.2.2.2.1.table ((id, l), x) = some r.1 := by
  intro r hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lowL_ask (C := C) _ a ▸ hr)
  exact ⟨⟨Grows.put (V := fun _ => Dig) (mem_peek hv), .refl _⟩, update_self ((id, l), x) ..⟩
theorem more_toss {z : Ora₂ Γ} (hz : z matches .toss .. | .link _ | .tie ..) (a : LowSt Γ) :
    ∀ r ∈ (lawWith (lowL C) (oracle z) a).support, More a r.2 ∧ r.2.2.2.2.table z = some r.1 := by
  intro r hr
  have : ∃ v ∈ (peek (a.2.2.2.table z) z.law).support, r.1 = v ∧ r.2.2.2.1 = a.2.2.1 ∧ r.2.2.2.2.table = update a.2.2.2.table z (some v) := by
    cases z <;> cases hz
    all_goals
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 (lowL_toss C _ a ▸ hr)
      simp only [tossHost, toss_read, PMF.map_comp] at hw
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
      exact ⟨v, hv, rfl, rfl, rfl⟩
  obtain ⟨v, hv, e₁, e₂, e₃⟩ := this
  rw [More, e₁, e₂, e₃]
  exact ⟨⟨.refl _, .put (mem_peek hv)⟩, put_self ..⟩

/-! ## The relation -/
section
variable {s : Left Γ ν} {t : Right Γ ν}
/-- The state after party `i` took a step in the pool `id`. -/
abbrev Left.advanced (s : Left Γ ν) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) (tied : Set (KeyRoot Γ × KeyClaim)) (a : CoinSt Γ) : Left Γ ν :=
  (s.1, s.hash, { s.up.sit i id p with board.tied := tied }, a, s.2.2.2.2)
theorem Rel.stepped (R : Rel C k s t) (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c) {p' c' tied} {a : CoinSt Γ} (K : p.Keeps p') (two : 2 ≤ p.step)
    (X : Late.Ext i c c') (coins : a.coins = update s.coin.coins id (some c')) (real : a.real = s.coin.real)
    (cells : ∀ y ≠ (id, i), a.lam y = s.coin.lam y ∧ (y ∈ a.tied ↔ y ∈ s.coin.tied))
    (board : s.up.board.tied ⊆ tied ∧ ∀ x ∈ tied, x.1.2.1 ∈ C → x ∈ s.up.board.tied) (sat : Sat C (s.advanced i id p' tied a) i id p')
    (here : ((id, i) ∈ a.tied ↔ 3 ≤ p'.step) ∧ a.lam (id, i) = (if 3 ≤ p'.step then some p'.lam else none) ∧ (c'.opened i).map (·.2) = a.lam (id, i))
    {r ideal} (er : r = roundOf C (s.advanced i id p' tied a) i id p') (ei : ideal = (a.coins, { s.up.board with tied })) :
    Rel C k (s.advanced i id p' tied a) ((t.log, update t.st i ((t.st i).1, update (t.st i).2 id (some r)), { t.stand with ideal }), t.2) := by
  subst er ei
  have H := R.seats.here hp
  have hc' : a.coins id = some c' := coins ▸ update_self ..
  have one := K.one.trans K.le
  refine R.advance ⟨fun _ _ => sit_other, fun _ e => e, rfl, fun _ e => ⟨rfl, coins ▸ update_of_ne e .., rfl, rfl, rfl⟩, ⟨real, rfl, rfl, rfl, rfl⟩,
      fun l id' e => ?_, .refl _, fun _ e => e, fun _ _ => rfl, fun _ _ => rfl, board, ⟨.refl _, fun _ _ => rfl⟩, fun _ _ => ⟨fun e => e, fun _ e => e⟩,
      fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩⟩ hc hc' X hp (sit_self ..) K sat
    ⟨⟨iff_of_true (H.names.1.2 K.one) one, fun _ => K.own ▸ H.names.2 K.one⟩, fun x e => absurd (H.seen x e).2 (by omega), H.unique,
      fun _ => K.set ▸ K.lines two ▸ H.accepted two, ⟨iff_of_true (H.cells.1.2 K.one) one, here.1, here.2.1⟩, iff_of_true one (H.entered.1 K.one),
      fun _ e => Option.mem_unique hc' e ▸ here.2.2⟩ rfl rfl rfl rfl rfl (by omega) { R.tables with ideal := rfl } rfl rfl rfl R.good
  have := cells (id', l) fun a => by cases a; exact e rfl rfl
  exact ⟨this.1, this.2, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
end

/-! ## The steps -/
variable {g : Log (pooled Γ ν) × (Party Γ.ρ → Own Γ)} {H : Bytes → Option Out} {u : Up Γ} {w : Log (pooled Γ ν)}
  {st : Party Γ.ρ → State₂ Γ} {a : LowSt Γ} {b : Stand Γ × Game₁ Γ} {tr : Bytes}
theorem LowRel.round (h : LowRel C k g H u w st a b) (hp : u.seats i id = some p) :
    (st i).2 id = some (roundOf C (g, H, u, a) i id p) := by
  have := h.parties.stand i (h.seats.sat i id p hp).honest.1
  simp only [Right.st] at this
  simp only [this, Left.up, hp, Option.map_some]
theorem LowRel.same (h : LowRel C k g H u w st a b) (hp : u.seats i id = some p) {a' b'} (h' : LowRel C k g H u w st a' b') :
    roundOf C (g, H, u, a) i id p = roundOf C (g, H, u, a') i id p := Option.some.inj ((h.round hp).symm.trans (h'.round hp))
theorem sim_toss {z : Ora₂ Γ} (hz : z matches .toss .. | .link _ | .tie ..) :
    Sim (lowL C) (lowR ν C Qa Qs (some i)) LowSt.Bad (LowRel C k g H u w st) (oracle z) (ora₂ z) := fun _ _ h => by
  cases z <;> cases hz
  exacts [(till_plain rfl h).mono fun _ _ e => ⟨e.1, e.2.1⟩, (till_plain rfl h).mono fun _ _ e => ⟨e.1, e.2.1⟩, (till_tie _ _ h).mono fun _ _ e => ⟨e.1, e.2.1⟩]
variable (C k g H w st i id)
/-- The end of a step of a pool: both sides say the same, and the relation holds with the new seat and the new round. -/
def Stepped (r : (Option (Said₂ Γ) × Up Γ) × LowSt Γ) (r' : Option (Said₂ Γ × Round Γ) × Stand Γ × Game₁ Γ) : Prop :=
  r.1.1 = r'.1.map (·.1) ∧
    LowRel C k g H r.1.2 w (r'.1.elim st fun x => update st i ((st i).1, update (st i).2 id (some x.2))) r.2 r'.2
variable {C k g H w st i id}
section
variable (h : LowRel C k g H u w st a b) (hp : u.seats i id = some p)
include h hp
theorem till_link (htr : u.tr = some tr) (x) : Till (lowL C) (lowR ν C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.link id x)) a
    ((roundOf C (g, H, u, a) i id p).next tr i (.link id x)) b (Stepped C k i id g H w st) := by
  refine Sim.next (low_stays C) (Sim.members (low_stays C) fun l _ => sim_commit _ _ _) h fun cms a₁ b₁ m₁ h₁ => ?_
  by_cases ok : p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).commit
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h₁⟩
  erw [if_pos ok, if_pos ok]
  have opened := (mem_each More.refl More.trans (Post := fun l v a => l ∈ p.set → a.2.2.1.table ((id, l), x l) = some v)
    (fun _ _ _ _ e m hl => m.1 _ _ (e hl)) (fun l a r hr => by
      split at hr
      · exact (more_commit l _ a r hr).imp_right fun e _ => e
      · rw [mem_lawWith_pure] at hr; subst hr; exact ⟨.refl _, fun m => absurd m ‹_›⟩) a _ m₁).2
  refine Sim.next (low_stays C) (sim_toss rfl) h₁ fun seed a₂ b₂ m₂ h₂ => Sim.next (low_stays C) (sim_toss rfl) h₂ fun lam a₃ b₃ m₃ h₃ =>
    Sim.next (low_stays C) (sim_toss rfl) h₃ fun Υ a₄ b₄ m₄ h₄ => ?_
  replace m₂ := more_toss rfl _ _ m₂
  replace m₃ := more_toss rfl _ _ m₃
  replace m₄ := more_toss rfl _ _ m₄
  have A := h₄.seats.sat i id p hp
  have B := h₄.seats.here hp
  have ideal : b₄.1.ideal = (a₄.1.coins, u.board) := h₄.tables.ideal
  unfold Till
  rw [lawWith_seq (p := post₂ _), lowR_proveKey A.honest.1, ideal]
  by_cases key : ∃ y, u.board.keyed (id, i, p.own.key) = some (some (some i, y))
  swap
  · erw [if_neg key, if_neg key, PMF.pure_bind]; exact Till.pure ⟨rfl, h₄⟩
  obtain ⟨c, hc, set, order, taken, sealed, vouched, -⟩ := A.coins
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (B.cells.1.2 (by omega))
  have free : a₄.1.lam (id, i) = none := B.cells.2.2.trans (if_neg (by omega))
  obtain ⟨y, e, sent⟩ := lowL_link A lam (a := { a₄.1 with coins := update a₄.1.coins id (some (openedBy c i (onSet p.set x, lam))), tied := insert (id, i) a₄.1.tied })
    (update_self ..) set order free
  have same := h.same hp h₄
  have tie : (roundOf C (g, H, u, a) i id p).ν + Υ *ᵥ hat (roundOf C (g, H, u, a) i id p).κ = v := by
    rw [same, show (roundOf C (g, H, u, a₄) i id p).κ = 0 from A.blank.2.2.2.1, hat_nil, mulVec_zero, add_zero]
    exact congrArg (·.getD 0) hv
  erw [if_pos key, if_pos key, PMF.pure_bind, if_pos rfl, lawWith_seq (p := run₂ _), lowR_run₂, late_open hc (sealed.2 ok.1.ge), PMF.pure_map, PMF.pure_bind, tie]
  refine Till.left ((lowL_own ..).trans ((congrArg (fun q => PMF.map _ (PMF.map _ q)) (late_open hc (sealed.2 ok.1.ge))).trans
    ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)))) (Till.left (lowL_tie _ (by exact fun e => absurd (B.cells.2.1.1 e) (by omega)) hv) (Till.left e (Till.pure ⟨?_, ?_⟩)))
  · simp only [sent, same, Option.map_some]
    congr 3
    funext n
    simp [Round.link, roundOf, ok.1]
  · refine h₄.stepped (c' := openedBy c i (onSet p.set x, lam)) (tied := insert ((id, i, p.own.key), ⟨seed, Υ, v⟩) u.board.tied)
      (p' := { p with step := 3, secrets := x, seed, lam, tie := v, sent := fun g => y g + linkOf lam (p.known g).1 (p.known g).2 })
      (a := { a₄.1 with
        coins := update a₄.1.coins id (some (openedBy c i (onSet p.set x, lam))), tied := insert (id, i) a₄.1.tied, lam := update a₄.1.lam (id, i) (some lam) })
      hp hc ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by simp [ok.1], fun _ => rfl, by omega⟩ ok.1.ge
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨.rfl, .rfl, rfl⟩, fun _ => rfl, fun _ e => update_of_ne e ..⟩ rfl rfl
      (fun _ e => ⟨update_of_ne e .., by simp [e]⟩) ⟨Set.subset_insert .., fun _ e m => e.resolve_left (by rintro rfl; exact A.honest.1 m)⟩
      ⟨⟨A.honest.1, A.honest.2.1, by simp, A.honest.2.2.2⟩, ⟨_, update_self .., set, order, taken, by simpa [ok.1, openedBy] using sealed,
        by simpa [ok.1, openedBy] using vouched, by simp⟩, A.blank, A.pads, fun _ => A.own (by omega), fun _ => A.listed ok.1.ge,
        fun _ => ⟨m₄.1.2 _ _ m₃.2, fun l hl => ((m₂.1.trans m₃.1).trans m₄.1).1 _ _ (ok.2 l hl ▸ opened l hl), ⟨tr, htr, (m₃.1.trans m₄.1).2 _ _ m₂.2⟩, sent⟩,
        fun _ => m₄.2.trans_ne (by simp), by simp⟩ ⟨by simp, by simp, ?_⟩ ?_ rfl
    · have := (B.opened c hc).trans free
      simp [openedBy, Option.map_eq_none_iff.1 this]
    · rw [same]; simp only [roundOf, ok.1]; rfl
theorem till_check (x y z) : Till (lowL C) (lowR ν C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.check id x y z)) a
    ((roundOf C (g, H, u, a) i id p).next tr i (.check id x y z)) b (Stepped C k i id g H w st) := by
  simp only [pooling, Round.next]
  by_cases ok : p.step = 3 ∧ y i = p.tie ∧ x.length = p.order.quartets
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h⟩
  erw [if_pos ok, if_pos ok]
  refine Sim.next (low_stays C) (Sim.members (low_stays C) fun l _ => ?_) h fun v a₁ b₁ m₁ h₁ => ?_
  · split_ifs
    · exact Sim.pure _
    · rw [map_eq_pure_bind]
      refine Sim.seq (low_stays C) (sim_toss rfl) fun Υ a b h => ?_
      unfold Till
      rw [lowR_post₂ C Qa Qs _ _ rfl, show b.1.ideal.2 = u.board from congrArg (·.2) h.tables.ideal]
      erw [PMF.pure_map, ← show b.1.ideal.2 = u.board from congrArg (·.2) h.tables.ideal]
      exact Coupled.pure (.inr ⟨rfl, h⟩)
  by_cases all : ∀ l, v l
  swap
  · erw [if_neg all, if_neg all]; exact Till.pure ⟨rfl, h₁⟩
  have checked := (mem_each More.refl More.trans (Post := fun l (v : Bool) a => l ∈ before p.set i → v → ∃ Υ ∈ a.2.2.2.table (.tie p.seed l),
      ((id, l, (p.lines l).key), (⟨p.seed, Υ, y l⟩ : KeyClaim)) ∈ u.board.tied)
    (fun _ _ _ _ e m hl hv => (e hl hv).imp fun _ b => ⟨m.2 _ _ b.1, b.2⟩) (fun l a r hr => by
      beta_reduce at hr
      split_ifs at hr
      · rw [mem_lawWith_pure] at hr; subst hr; exact ⟨.refl _, by simp⟩
      · rw [lawWith_map] at hr
        obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        have := more_toss (z := .tie p.seed l) rfl a q hq
        exact ⟨this.1, fun _ m => ⟨_, this.2, of_decide_eq_true m⟩⟩
      · rw [mem_lawWith_pure] at hr; subst hr; exact ⟨.refl _, fun m => absurd m ‹_›⟩) a _ m₁).2
  have A := h₁.seats.sat i id p hp
  have B := h₁.seats.here hp
  obtain ⟨c, hc, set, order, taken, sealed, vouched, -⟩ := A.coins
  have lam : a₁.1.lam (id, i) = some p.lam := B.cells.2.2.trans (if_pos ok.1.ge)
  have go := late_vouch (bad := (· ∈ C)) (v := ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, x, onSet p.set y⟩) hc
    ⟨(B.opened c hc).trans lam, by rw [order]; exact ok.2.2⟩
  have same := h.same hp h₁
  unfold Till
  erw [if_pos all, if_pos all, lawWith_seq (p := run₂ _), lowR_run₂, show b₁.1.ideal = _ from h₁.tables.ideal, go, PMF.pure_map, PMF.pure_bind]
  refine Till.left ((lowL_own ..).trans ((congrArg _ ((if_pos (.inr ⟨lam, fun _ e => Option.mem_unique hc e ▸ sealed.2 (by omega)⟩)).trans
    ((congrArg _ go).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..))) (Till.pure ⟨rfl, ?_⟩)
  have none : c.vouched i = none := vouched.trans (if_neg (by omega))
  refine h₁.stepped (tied := u.board.tied) (p' := { p with step := 4, links := x, ties := y })
    (c' := vouchedBy c i ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, x, onSet p.set y⟩) (a := { a₁.1 with coins := update a₁.1.coins id (some _) }) hp hc ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by simp [ok.1], fun _ => rfl, by omega⟩ (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ e => ⟨.rfl, .rfl, update_of_ne e ..⟩, fun e => absurd (h₁.seats.no_shares hc (set ▸ A.honest.2.1) A.honest.1 fun _ e => by
      rw [Option.mem_unique e hp]; omega) e, fun _ _ => rfl⟩ rfl rfl (fun _ _ => ⟨rfl, .rfl⟩) ⟨fun _ e => e, fun _ e _ => e⟩
    ⟨⟨A.honest.1, A.honest.2.1, by simp, A.honest.2.2.2⟩, ⟨_, update_self .., set, order, taken, by simpa [ok.1, vouchedBy] using sealed,
      by simp [vouchedBy, none, Seat.view], by simp⟩, A.blank, A.pads, fun _ => A.own (by omega), fun _ => A.listed (by omega), fun _ => A.linked ok.1.ge,
      fun _ => A.tie ok.1.ge, fun _ => ⟨ok.2.2, fun l hl => checked l hl (all l)⟩⟩
    ⟨iff_of_true (B.cells.2.1.2 ok.1.ge) (by simp), by simpa using lam, B.opened c hc⟩ ?_ rfl
  rw [same]; simp only [roundOf, ok.1]; rfl
theorem till_pass : Till (lowL C) (lowR ν C Qa Qs (some i)) LowSt.Bad (pooling C i tr id p u (.ready id)) a
    ((roundOf C (g, H, u, a) i id p).next tr i (.ready id)) b (Stepped C k i id g H w st) := by
  simp only [pooling, Round.next]
  by_cases ok : p.step = 4
  swap
  · erw [if_neg ok, if_neg ok]; exact Till.pure ⟨rfl, h⟩
  have A := h.seats.sat i id p hp
  have B := h.seats.here hp
  obtain ⟨c, hc, set, order, taken, sealed, vouched, -⟩ := A.coins
  have hc : a.1.coins id = some c := hc
  have lam : a.1.lam (id, i) = some p.lam := B.cells.2.2.trans (if_pos (by omega))
  have ideal : b.1.ideal = (a.1.coins, u.board) := h.tables.ideal
  unfold Till
  erw [if_pos ok, if_pos ok, lawWith_map, lawWith_map, lowL_own, lowR_run₂]
  simp only [owning, ideal, hc, Option.bind_some, lam, if_neg A.honest.1, PMF.pure_map, vouched.trans (if_pos ok.ge)]
  erw [PMF.pure_map, PMF.pure_map]
  refine Coupled.pure (.inr ?_)
  rcases hu : c.shares with _ | v
  · exact ⟨rfl, ideal ▸ h⟩
  refine ⟨rfl, h.stepped (tied := u.board.tied) (c' := c) (a := a.1)
    (p' := { p with step := 5, mine := fun g => linkOf p.lam (v i g).1 (v i g).2 + p.sent g }) hp hc ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by simp [ok], fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩ (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨.rfl, .rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩ (by rw [← hc]; exact (update_eq_self ..).symm) rfl (fun _ _ => ⟨rfl, .rfl⟩)
    ⟨fun _ e => e, fun _ e _ => e⟩ ⟨⟨A.honest.1, A.honest.2.1, le_rfl, A.honest.2.2.2⟩, ⟨c, hc, set, order, taken, by simpa [ok] using sealed,
      by simpa [ok, Seat.view] using vouched, fun _ => ⟨v, hu, fun _ => rfl⟩⟩, A.blank, A.pads, fun _ => A.own (by omega), fun _ => A.listed (by omega),
      fun _ => A.linked (by omega), fun _ => A.tie (by omega), fun _ => A.checked ok.ge⟩
    ⟨iff_of_true (B.cells.2.1.2 (by omega)) (by simp), by simpa using lam, B.opened c hc⟩ ?_ rfl⟩
  simp only [roundOf, Left.coin, hc, hu, A.blank.2.2.1, Option.bind_some, Option.elim_some, if_true]; rfl
end

end Glaze.Game.Joined.Hybrid
