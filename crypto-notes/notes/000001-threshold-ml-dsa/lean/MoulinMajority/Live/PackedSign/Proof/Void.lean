import MoulinMajority.Live.PackedSign.Proof.Base
import MoulinMajority.Live.Hints.Proof.VoidFew
import MoulinMajority.Proof.Packed.ProgSemCoins
import MoulinMajority.Proof.Packed.FindRare
/-! # A packed batch of parties who follow the protocol has void attempts alone with chance at most 2^-31 -/
open Common.Hop Shared.Gauss MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Find
open scoped ENNReal
variable {G : Setup} {g : Oracles} {t : Task G}

/-- The place of bit l of mask candidate k, for the attempts below four. -/
def gate (t : Task G) (k l : ℕ) : ℕ := t.slots * (rest t false + (22 * polysPerVector t + 764 * (k / 2 / t.slots) + (676 + 44 * (k % 2) + l))) + k / 2 % t.slots
def VoidP (t : Task G) (d : Dealt) : Prop := ∀ k < 8, Over44 fun l => d false (gate t k l)
theorem group_lt (ok : Ok t) {k : ℕ} (hk : k < 8) : k / 2 / t.slots < attemptGroups t :=
  Nat.div_lt_of_lt_mul (by have := (sized ok).units.2.2.2.2.1; have := (Packed.Prog.tries_facts ok).1; omega)
theorem gate_lt (ok : Ok t) {k l : ℕ} (hk : k < 8) (hl : l < 44) : gate t k l / t.slots < (count t false).1 := by
  have k0 := Nat.pos_of_ne_zero ok.packed
  have := start_le t
  have := group_lt ok hk
  rw [gate, Nat.mul_add_div k0, Nat.div_eq_of_lt (Nat.mod_lt _ k0)]
  simp only [count, Bool.false_eq_true, if_false]
  unfold roots at *
  omega
theorem true_void (ok : Ok t) {γ o} (T : TrueUpTo t γ o 18) (go : Goes t γ 17) (sq : (past t γ o).SquaresOk t (said t γ o 3))
    (void : ∀ τ < 32, (ended t γ).revealed τ = none) : VoidP t (values t (pointsOf t o)) := by
  set V := values t (pointsOf t o) with hV
  have S := Packed.shapes G t ok γ (go 3 (by omega))
  have k0 := Nat.pos_of_ne_zero ok.packed
  have root (e) (he : e < roots t) (s) (hs : s < t.slots) : Packed.aAt t V e s ≠ 0 ∧ Packed.betaAt t V e s = sqrtLow (Packed.aAt t V e s * Packed.aAt t V e s) ∧
      Packed.deltaAt t V e s = (sqrtLow (Packed.aAt t V e s * Packed.aAt t V e s))⁻¹ := by
    have r := Tru.read_square ok T hV Packed.shapes (by omega) he hs
    have g2 : gives t false 3 = 2 * roots t := rfl
    refine ⟨fun z => (sq e he s hs).1 (r.trans (by rw [z, mul_zero])), ?_, ?_⟩
    · rw [Packed.betaAt, hV, Tru.given_plain ok T le_rfl (by omega) (by omega) hs, ← hV, ← r]; exact if_pos he
    · rw [Packed.deltaAt, hV, Tru.given_plain ok T le_rfl (by omega) (by omega) hs, ← hV, ← r]
      show (if roots t + e < roots t then _ else _) = _
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have R : Packed.Rooted t V := fun e he s hs => by
    obtain ⟨ne, β, δ⟩ := root e he s hs
    have sq := (Up.root_spec (Packed.aAt t V e s)).2
    rw [β, δ]
    exact ⟨by linear_combination -sq, inv_mul_cancel₀ fun z => mul_self_ne_zero.2 ne (by rw [← sq, z, mul_zero])⟩
  have M := Tru.masked_all ok T hV S (sized ok) (by omega)
  intro k hk
  have hs := Nat.mod_lt (k / 2) k0
  have hg := group_lt ok hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (go 11 (by omega) _ hs)
  obtain ⟨ys, -, -, h3, h4, -⟩ := Packed.Prog.coins_at S (kinds_of ok.facts coins_prof) M.1 hs (sized ok) R hc
  have none' : c (k / 2 / t.slots) = none := by
    have := void (k / 2) (by omega)
    have four := (Packed.Prog.tries_facts ok).1
    simpa only [ended, outs, Packed.coinOf, if_pos (show k / 2 < t.attempts by omega), hc, Option.bind_some, Option.map_eq_none_iff] using this
  have sel : selOf ys (k / 2 / t.slots) = none := by
    by_contra n
    have := (h3 _).2 ⟨hg, Option.isSome_iff_ne_none.2 n⟩
    rw [none'] at this; cases this
  have bit := List.find?_eq_none.1 sel (2 * (k / 2 / t.slots) + k % 2) (by rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h])
  rw [h4.1 (fun j hj => M.2 j hj _ hs) _ (by omega)] at bit
  have big : Moulin.P ≤ MoulinMajority.Prog.gateB (Packed.bitsAt t V (k / 2 % t.slots)) (2 * (k / 2 / t.slots) + k % 2) := by_contra fun n => by simp [not_le.1 n] at bit
  have lt (l) (hl : l < 44) : 22 * polysPerVector t + 764 * (k / 2 / t.slots) + (676 + 44 * (k % 2) + l) < roots t := by unfold roots; omega
  refine ⟨fun l hl => (root _ (lt l hl) _ hs).1, big.trans_eq ?_⟩
  rw [MoulinMajority.Prog.gateB, show (2 * (k / 2 / t.slots) + k % 2) / 2 = k / 2 / t.slots by omega, show (2 * (k / 2 / t.slots) + k % 2) % 2 = k % 2 by omega]
  refine sum_congr rfl fun l hl => congrArg (fun b : Bool => 2 ^ l * b.toNat) ?_
  rw [Packed.bitsAt, Packed.signAt, (root _ (lt l (mem_range.1 hl)) _ hs).2.2]
  change decide (V false (gate t k l) * (sqrtLow (V false (gate t k l) * V false (gate t k l)))⁻¹ = 1) = signBit (V false (gate t k l))
  rw [signBit, ← _root_.sq, decide_eq_decide]
  have two : (2⁻¹ : Moulin.Fp) * 2 = 1 := inv_mul_cancel₀ (by decide)
  generalize (sqrtLow (V false (gate t k l) ^ 2))⁻¹ = r
  exact ⟨fun e => by linear_combination 2⁻¹ * e + two, fun e => by linear_combination 2 * e - (1 + r * V false (gate t k l)) * two⟩
theorem voidP_congr (ok : Ok t) {o o' : Party G → PartyState G} (e : ∀ j ∈ t.parties \ G.corrupt, SameDeal t (o j) (o' j)) (h : VoidP t (values t (pointsOf t o))) :
    VoidP t (values t (pointsOf t o')) := fun k hk => by
  have same (l) (hl : l < 44) := values_congr ok.packed e false (n := gate t k l) (gate_lt ok hk hl)
  exact ⟨fun l hl => (same l hl).trans_ne ((h k hk).1 l hl), (h k hk).2.trans_eq (sum_congr rfl fun l hl => by dsimp only; rw [same l (mem_range.1 hl)])⟩

def shiftP (t : Task G) {N : ℕ} (x : Fin N → Fin 44 → Moulin.Fp) : Bool → Vals := fun b n =>
  if b then 0 else (∑ k : Fin N, ∑ l : Fin 44, if n = gate t k l then x k l else 0, 0)
theorem shiftP_at (hk : t.slots ≠ 0) {N : ℕ} (x) (k : Fin N) (l : Fin 44) : (shiftP t x false (gate t k l)).1 = x k l := by
  have k0 := Nat.pos_of_ne_zero hk
  have same (k' : Fin N) (l' : Fin 44) (e : gate t k l = gate t k' l') : k' = k ∧ l' = l := by
    have a := congrArg (· / t.slots) e
    have b := congrArg (· % t.slots) e
    simp only [gate, Nat.mul_add_div k0, Nat.div_eq_of_lt (Nat.mod_lt _ k0), Nat.mul_add_mod, Nat.mod_mod] at a b
    have c := Nat.div_add_mod (k / 2) t.slots
    have c' := Nat.div_add_mod (k' / 2) t.slots
    have := l.2; have := l'.2
    have q : k / 2 / t.slots = k' / 2 / t.slots := by omega
    rw [q, b, c'] at c
    rw [q] at a
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  simp only [shiftP, Bool.false_eq_true, if_false]
  rw [sum_eq_single k (fun k' _ n => sum_eq_zero fun l' _ => if_neg fun e => n (same k' l' e).1) (by simp),
    sum_eq_single l (fun l' _ n => if_neg fun e => n (same k l' e).2) (by simp), if_pos rfl]
set_option exponentiation.threshold 800 in
theorem eight {N : ℕ} (h : N = 8) : ((#overs ^ N : ℕ) : ℝ≥0∞) / Fintype.card (Fin N → Fin 44 → Moulin.Fp) ≤ tiny := void_number (by rw [h]; norm_num)
theorem void_fixed (B : MoulinMajority.Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (m : CoordRuns G)
    (b : B.σ) {z : St (later G g)} (hz : Find.Reaches g (Start G g) z) (ok : Ok (batchTask S key K)) :
    fixedMean g B S i key K m b z (VoidP (batchTask S key K)) ≤ tiny := by
  set t := batchTask S key K with htd
  obtain ⟨shift, spec⟩ := packed_shift (Packed.shifts sizes) ok
  obtain ⟨N, hN⟩ : ∃ N, N = 8 := ⟨_, rfl⟩
  have un (x : Fin N → Fin 44 → Moulin.Fp) : Untied t (shiftP t x) := ⟨fun n hn => Prod.ext (show ∑ k : Fin N, ∑ l : Fin 44, (if n = gate t k l then x k l else 0) = 0 from
    sum_eq_zero fun k _ => sum_eq_zero fun l _ => if_neg (by unfold gate; rw [Nat.mul_add]; omega)) rfl, fun _ _ => rfl⟩
  refine (shiftBound_of keeps planned G g B S i key K m b z (Fin N → Fin 44 → Moulin.Fp) (fun x => shift (shiftP t x)) _ (#overs ^ N) ok.setup hz ok.task
    (fun x => (spec _ (un x)).1) fun C hC T => ?_).trans (eight hN)
  refine (count_of_imp _ (fun (k : Fin N) (l : Fin 44) => totalsOf t (C.holds T) false (gate t k l))
    (Fintype.piFinset fun _ => overs) fun x hx => Fintype.mem_piFinset.2 fun k => mem_overs.2 ?_).trans_eq
    (by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin])
  have e (l : ℕ) (hl : l < 44) : totalsOf t (C.holds (T + shift (shiftP t x))) false (gate t k l) = totalsOf t (C.holds T) false (gate t k l) + x k ⟨l, hl⟩ := by
    rw [(spec _ (un x)).2 C hC T false _ (gate_lt ok (k.2.trans_eq hN) hl)]
    exact congrArg _ (shiftP_at ok.packed x k ⟨l, hl⟩)
  obtain ⟨h0, hP⟩ := hx k (k.2.trans_eq hN)
  refine ⟨fun l hl => ?_, hP.trans_eq (sum_congr rfl fun l hl => ?_)⟩
  · simpa only [dif_pos hl, Pi.add_apply, ← e l hl] using h0 l hl
  · simp only [dif_pos (mem_range.1 hl), Pi.add_apply, ← e l (mem_range.1 hl)]
    rfl
def Over (t : Task G) (y : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) (w : World G) : Prop :=
  ∃ κ h c y₁, y = .inr (κ, h, c) ∧ h.rounds[1]? = some y₁ ∧ VoidP t (fixedTotals w t c y₁.2)
theorem early_over (B : MoulinMajority.Cheaters G) {S : List (Party G)} {i key K m} {b : B.σ} {z : St (later G g)} (hz : Find.Reaches g (Start G g) z) (hm : MineOk m z.1)
    (ok : Ok (batchTask S key K)) : mean g B (batchEarly S i key K) m b z (fun y _ w => Over (batchTask S key K) y w) ≤ tiny := by
  have hG := ok.setup
  have hρ := planned G hG
  set t := batchTask S key K
  have hb : t.Batch := ⟨ok.task, _, _, _, rfl⟩
  have sz := reaches_sane' hG hρ g hz
  rw [show batchEarly S i key K = _ from early_split t key 2 _ {} {} 0]
  refine (mean_bind_le B (c := 0) (E' := fun y _ w => ∃ p h v c, y = .inr (p, h, v, c) ∧ VoidP t (fixedTotals w t c v))
    ((midTied G _ (realMode G g) t m z hG hρ hb sz hm key i).both (sane_steady hG hρ) sz fun _ _ _ h h' => And.intro h h')
    fun y m₁ b₁ z₁ _ ⟨s₁, _, h⟩ no => (mean_zero B ?_).le).trans ((add_zero _).trans_le (void_fixed B S i key K m b hz ok))
  rcases y with f | ⟨p, h₀, v, c⟩
  · exact Gives.pure (by simp [Over])
  obtain ⟨tied, two, rfl, -⟩ := h _ _ _ _ rfl
  refine (early_extends key _ tied.some).both (steady_grows hG hρ z₁) ⟨s₁, .refl _⟩ fun y m₂ z₂ ⟨s₂, gr⟩ ext ⟨κ, h', c', y₁, e, hy, v⟩ => no ⟨_, _, _, _, rfl, ?_⟩
  subst e
  obtain ⟨rfl, l', e'⟩ := ext _ _ _ rfl
  obtain ⟨l, y₀, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  have len : l.length = 1 := by simpa [e] using two
  rw [← e', e, List.append_assoc, List.getElem?_append_right len.le, len] at hy
  cases hy
  rw [(digest_gots (t := t) e).2.2.2]
  rw [fixedTotals, totalsOf, if_neg ok.packed] at v ⊢
  refine voidP_congr ok (fun j hj => ?_) v
  obtain ⟨-, a₀, ha₀, -, d₀, -⟩ := tied.runs j hj
  obtain ⟨a', ha', sa, ta, pa, -, na, -⟩ := gr.runs _ _ ha₀
  have ne : a₀.transcript.past ≠ [] := fun n => by have := (digest_gots (t := t) e).2.1; rw [← d₀, n, len] at this; cases this
  obtain ⟨I, hI, hIs⟩ := World.index_isSome_iff.1 ((s₁.runs _ _ ha₀).mate ne).2
  refine ⟨?_, by simp only [fixedOwn, ha₀, ha', Option.elim]⟩
  simp only [fixedOwn, ha₀, ha', Option.elim, World.own, na ne, sa, rid_grows ta pa (Transcript.rid_isSome.2 ne), hI, Option.bind_some,
    table_lookup_suffix gr.tables s₂.tables hIs]

def SqOk (t : Task G) (h : RoundLog G) : Prop := ∀ y ∈ h.rounds[2]?, RoundLog.SquaresOk t { h with rounds := h.rounds.take 2 } y.1
theorem early_squares (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ h v c m (z : St (later G g)), SqOk t h →
    Gives (strict G g) (coordBeforeCommit t key p h v c) m z fun y _ _ => ∀ q ∈ y.getRight?, SqOk t q.2.1 := by
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun h v c m z hw => Gives.pure fun q hq => by cases hq; exact hw
  | fail => exact fun h v c m z _ => Gives.map (anyGives.mono fun _ _ _ _ => nofun)
  | send f k ih =>
    intro h v c m z hw
    rw [early_fly_eq]
    refine Gives.bind (anyGives.mono fun y m₁ z₁ _ => ite_gives (fun _ => Gives.pure nofun) fun _ => Gives.bind (bound_rule fun h₁ e₁ => Gives.bind (anyGives.mono fun r _ _ _ =>
      ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.map (anyGives.mono fun _ _ _ _ => nofun)) fun no => ih _ _ _ _ _ _ _ fun u hu => ?_)))
    simp only [RoundLog.push, e₁] at hu ⊢
    have lt := (List.getElem?_eq_some_iff.1 hu).1
    simp only [List.length_append, List.length_singleton] at lt
    rw [List.take_append_of_le_length (by omega)]
    by_cases e : h.rounds.length = 2
    · rw [List.getElem?_append_right (by omega), e] at hu
      cases hu
      have := not_not.1 fun n => no (.inr ⟨e, n⟩)
      simpa only [RoundLog.SquaresOk, RoundLog.read, e₁, List.take_of_length_le e.le] using this
    · rw [List.getElem?_append_left (by omega)] at hu
      exact hw u hu
theorem fold_one (hk : t.slots ≠ 0) {α : Type} (f : α → Bool → Party G → Vals) {l : List α} {a : α} (e : l[1]? = some a) :
    t.receives 1 0 (f a) = t.receives 1 0 (l.zipIdx.foldl (fun x y => t.receives y.2 x (f y.1)) 0) := by
  funext b j x
  simp only [Task.receives, if_neg hk]
  split_ifs with c
  · have p := (place_two t b).1
    have := fold_at hk f b j (n := 1) (x := x) (show x < gives t b 2 by have : place t b 3 = _ := place_succ t b 2; have : x < place t b 3 := c.2; omega) l e
    rw [p] at this ⊢
    simpa only [zero_add, Nat.sub_zero, Task.receives, if_neg hk] using this.symm
  · rfl
theorem over_of (ok : Ok t) {h : RoundLog G} {c m κ i} {w : World G} {s₀ s : FaithfulState G} (sane : w.Sane Task.plan) (st : s₀.t = t) (tied : Tied t h c m w) (hi : i ∈ t.signers)
    (done : (t.plan.party t i).after h.gots = .done κ) (f : Follows t s₀ h s) (sq : SqOk t h) (void : ∀ τ < 32, κ.revealed τ = none) : Over t (.inr (κ, h, c)) w := by
  obtain ⟨n18, go, hκ⟩ := lock_facts ok.setup ok.task ok.packed sane tied hi done
  rw [show (dOn t h []).reply = replyAt h from funext fun n => by simp [Transcript.reply, dOn, replyAt]] at go hκ
  have cl := cleanRule G t h c m w s₀ s ok.setup (planned G ok.setup) ⟨ok.task, Task.new_packed ok.packed⟩ sane st tied f (by omega)
  have T := clean_true ok cl tied.formed (N := 18) (by omega) (by omega) fun _ => f.drawn
  obtain ⟨y₁, e₁⟩ : ∃ y, h.rounds[1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨y₂, e₂⟩ : ∃ y, h.rounds[2]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have rd := (clean_reads ok cl (by omega) e₂).1 le_rfl
  refine ⟨_, _, _, y₁, rfl, e₁, ?_⟩
  rw [fixedTotals, totalsOf, if_neg ok.packed]
  refine voidP_congr ok (fun j hj => ?_) (true_void ok T go (fun g hg s hs => by rw [← rd]; exact sq y₂ e₂ g hg s hs) (hκ ▸ void))
  obtain ⟨-, a, ha, -⟩ := tied.runs j hj
  simp only [SameDeal, fixedOwn, RoundLog.shownOwn, shows, if_neg (mem_sdiff.1 hj).2, ha, Option.elim, true_and]
  exact fold_one ok.packed (fun y : (Party G → Message G) × View G => (y.2.priv j).received) e₁
/-- The early part of a packed batch ends with void attempts alone with chance at most 2^-31. -/
theorem early_void {D : Driver G} (N : ℕ) {S : List (Party G)} {i key K m} {s₀ : FaithfulState G} {z : St (later G g)} (hz : MoulinMajority.Reached g z) (hm : MineOk m z.1)
    (ok : Ok (batchTask S key K)) (hi : i ∈ (batchTask S key K).signers) (ph : s₀.phase = .early i) (st : s₀.t = batchTask S key K) (vs : s₀.views = none) :
    Hop.val (step Task.plan (strict G g)) (fun y _ => mark1 (∃ q ∈ y.1.1.getRight?, ∀ τ < 32, q.1.revealed τ = none))
      (runsBeside (faithful D N) (batchEarly S i key K) m s₀) z ≤ tiny := by
  have hG := ok.setup
  have hρ := planned G hG
  obtain ⟨z', r', e⟩ := Hints.twin hz
  have e₁ : z'.1 = z.1 := congrArg (fun x : GameState G => x.1) e
  refine le_trans (avg_le_avg fun r hr => ?_) ((Hints.val_twin e (fun (y : (_ × CoordRuns G) × FaithfulState G) w => mark1 (Over (batchTask S key K) y.1.1 w)) _).trans_le
    (early_over (faithful D N) (i := i) (b := s₀) r' (e₁ ▸ hm) ok))
  obtain ⟨h₁, h, sq⟩ := Hints.sound_beside N (((earlyRule G g D _ key i m z s₀ hG hρ ⟨ok.task, Task.new_packed ok.packed⟩ hi hz ph st vs).and
    (GivesF.of (early_squares key _ {} {} 0 m z nofun))).both reached_steady hz fun _ _ _ _ h h' => And.intro h h') (by rw [ph]; nofun) r hr
  by_cases v : ∃ q ∈ r.1.1.1.getRight?, ∀ τ < 32, q.1.revealed τ = none
  swap; · exact (mark1_neg v).trans_le zero_le
  obtain ⟨⟨κ, h', c⟩, hq, v⟩ := v
  have e := Sum.getRight?_eq_some_iff.1 hq
  have sq := sq _ hq
  rw [e] at h
  exact (mark1_le _).trans (mark1_pos (e ▸ over_of ok (glob hG hρ h₁).sane st h.1 hi h.2.1 h.2.2 sq v)).ge
end MoulinMajority.Live.PackedSign
