import RimeCapped.Witness.Any.AddsSteady
import RimeCapped.Witness.Any.ZeroRun
import RimeCapped.Witness.Any.Small
import RimeCapped.Witness.Any.Toy
import RimeCapped.Witness.Ledger
/-! # The ledgers of the holders add up -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall
variable {G : Sharing} {D : Draws G} {O : Ora D} {x : Input G} {t : Vec 6 Fq} {gid : Dig} {j : Fin G.ρ.K} {I : Places G.ρ.m} {c : Challenge}

variable (I c) in
/-- The books after one more session, when a session has one slot and each response is on (I, c). -/
def next (b : Books G.ρ) : Books G.ρ := if Room b then (afterOpen b).answered b.next I c else b
/-- After k sessions no slot is open, the counts are at most those of k sessions, and the ledger holds. All k passed, or the ledger has no room. -/
theorem next_iterate (L : G.ρ.Ledgered) (ns : G.ρ.ns = 1) (p : Peak G.ρ.P c) (k : ℕ) (hk : k * G.ρ.K ≤ G.ρ.Qa) : let b := (next I c)^[k] .empty
    b.slots = ∅ ∧ b.att ≤ k * G.ρ.K ∧ b.res ≤ k ∧ b.Holds 0 ∧ (b.charged = List.replicate k (I, c) ∨ ¬ b.Holds 1) := by
  induction k with
  | zero => exact ⟨rfl, Nat.zero_le _, le_rfl, Books.empty_holds L, .inl rfl⟩
  | succ k ih =>
    rw [add_one_mul] at hk
    obtain ⟨s, a, r, h, e⟩ := ih (by omega)
    rw [iterate_succ_apply']
    generalize (next I c)^[k] Books.empty = b at *
    unfold next
    split_ifs with room
    · have m : b.next ∈ (afterOpen b).slots := mem_union_right _ (mem_Ico.2 ⟨le_rfl, by omega⟩)
      refine ⟨by simp [Books.answered, afterOpen, Books.drawn, Books.opened, s, ns], ?_, Nat.succ_le_succ r,
        ((Books.Holds.open L (k := G.ρ.ns) (n := 0) room.2).drawn _).answer L m I p, .inl ?_⟩
      · simp only [Books.answered, afterOpen, Books.drawn, Books.opened, add_one_mul]; omega
      · exact congrArg ((I, c) :: ·) (e.resolve_right fun n => n (ns ▸ room.2))
    · exact ⟨s, by rw [add_one_mul]; omega, by omega, h, .inr fun n => room ⟨by omega, ns ▸ n⟩⟩
/-- On the path of zeros, each session moves the books of its holder by next. -/
theorem turns_zero (L : G.ρ.Ledgered) (ns : G.ρ.ns = 1) (p : Peak G.ρ.P c) {n} (hK : n * G.ρ.K ≤ G.ρ.Qa) (hQ : n ≤ G.ρ.Q)
    (free : Room (Books.empty : Books G.ρ) ∧ 0 < G.ρ.Q) (ch : ∀ mu w, O.ch mu w = c) (commits : ∀ i gid tk, O.commit i x.1.2 gid tk ≠ none)
    (lives : ∀ P : Plan G, P.a.2 = x.1.2 → ∀ B : Begun O P, ∃ e, (∀ e' I' r, B.Lives j e' I' r → e' = e ∧ I' = I ∧ r = 0) ∧
      ∀ mu mute n, P.S.at n ∉ mute → B.ready mu mute n (Key.of 0 0) j = some (B.set mu j e I 0 n))
    (hx : x.2.1 = (Key.of 0 0 : Key G).shown) {l : List (Signers G × Bytes)} (one : ∀ y ∈ l, #y.1.honest = 1) {first s r} {k : Party G → ℕ}
    (key : s.key = some t) (g : s.gid = some gid) (len : s.sessions.length = first)
    (books : ∀ i ∉ G.C.1, s.books i = (next I c)^[k i] .empty ∧ k i + signsIn l i ≤ n)
    (d : Can O.rel ((turns D x t gid j l first).serve (answer D x.1 (Key.of 0 0)) s) r) :
    ∀ i ∉ G.C.1, r.2.books i = (next I c)^[k i + signsIn l i] .empty := by
  induction l generalizing first s r k with
  | nil => cases can_turns_nil d; exact fun i hi => (books i hi).1
  | cons y l ih =>
    obtain ⟨S, msg⟩ := y
    have h1 : #S.honest = 1 := one _ List.mem_cons_self
    obtain ⟨o, W', c₁, out, c₂, -⟩ := can_turns d
    have St : Start (Key.of 0 0) ⟨x.1, x.2.1, t, gid, S, first⟩ (s, keyed t gid) := ⟨hx, key, g, len, rfl⟩
    have step : W'.1.key = s.key ∧ W'.1.gid = s.gid ∧ W'.1.sessions.length = first + #S.honest ∧
        (∀ i ∉ S.honest, W'.1.books i = s.books i) ∧ ∀ m, S.at m ∉ G.C.1 → W'.1.books (S.at m) = next I c (s.books (S.at m)) := by
      rcases gather_ends St c₁ with ⟨-, st⟩ | ⟨B, fl, k'⟩
      · obtain ⟨⟨m', no⟩, len', bk⟩ := st.why.resolve_left fun ⟨_, _, h⟩ => commits _ _ _ h
        refine ⟨st.frame.key, st.frame.gid, len', st.frame.books, fun m hm => ?_⟩
        have hm' : S.at m' ∉ G.C.1 := fun h => no (by rw [St.books, if_pos h]; exact free.1)
        obtain rfl : m = m' := at_injective S (card_le_one.1 h1.le _ (mem_honest.2 hm) _ (mem_honest.2 hm'))
        have := bk m
        rw [if_neg no, St.books, if_neg hm, World.books, World.side, if_neg hm] at this
        rw [St.books, if_neg hm] at no
        rw [next, if_neg no]
        exact this.trans (congrArg (fun z => { s.books (S.at m) with slots := z }) (sdiff_empty ..))
      obtain ⟨e, uniq, rdy⟩ := lives _ rfl B
      have res m (h : S.at m ∉ G.C.1) : (s.books (S.at m)).res < G.ρ.Q := by
        obtain ⟨b, le⟩ := books (S.at m) h
        rw [signsIn_cons, if_pos (at_mem S m)] at le
        have := (next_iterate (I := I) L ns p (k (S.at m)) ((Nat.mul_le_mul_right _ (by omega)).trans hK)).2.2.1
        rw [b]; omega
      obtain ⟨_, ⟨⟩, rd, A, -⟩ := k'.resolve_left fun h => h.2 ⟨j, rfl, fun m => ⟨by rw [rdy _ _ _ (notMem_empty _)]; rfl, may_open ns.ge (by
        rw [St.books]
        split_ifs with h
        exacts [free.2, res m h]) _⟩⟩
      refine ⟨fl.frame.key, fl.frame.gid, fl.length, fl.frame.books, fun m hm => ?_⟩
      have b := books_holder (A.has m) hm
      have room := fl.room m
      rw [St.books, if_neg hm] at b room
      rw [next, if_pos room, show W'.1.books (S.at m) = _ from b, Option.some.inj ((A.ready m).symm.trans (rdy _ _ _ (notMem_empty _)))]
      simp only [Begun.set, ch, ns, Nat.mod_one, add_zero]
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := step
    intro i hi
    rw [ih (fun y m => one y (List.mem_cons_of_mem _ m)) (k := fun i => k i + if i ∈ S.1 then 1 else 0) (e₁.trans key) (e₂.trans g) e₃
      (fun i hi => ?_) c₂ i hi, signsIn_cons, add_assoc, add_comm (signsIn l i)]
    obtain ⟨b, le⟩ := books i hi
    rw [signsIn_cons] at le
    refine ⟨?_, by dsimp only at le ⊢; omega⟩
    by_cases m : i ∈ S.1
    · obtain ⟨m', rfl⟩ := exists_at m
      rw [e₅ m' hi, b, if_pos m, iterate_succ_apply']
    · rw [e₄ i fun h => m (mem_sdiff.1 h).1, b, if_neg m, add_zero]
set_option maxRecDepth 8000 in
/-- n charges of weight 49 pass the first budget. -/
theorem not_holds {ρ : Row} {I : Places ρ.m} {b : Books ρ} {n : ℕ} (hc : c ∈ Ball) (L : ρ.Ledgered) (big : ρ.pool1 * ρ.V1 < n * ρ.υ1 ^ 2 * 49)
    (e : b.charged = List.replicate n (I, c)) : ¬ b.Holds 0 := fun H => by
  have := H.1 unit
  rw [e, List.map_replicate, List.sum_replicate, energy_unit, nsmul_eq_mul] at this
  have z : 0 ≤ ((#b.slots : ℝ) + (0 : ℕ)) * Books.reserve1 ρ * 1 :=
    mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) L.reserve1_nonneg) zero_le_one
  have g := energy_scale_unit hc
  generalize energy (scale c unit) = E at this g
  have w : (n : ℝ) * (ρ.υ1 ^ 2 * 49 / ρ.V1) ≤ n * (ρ.υ1 ^ 2 * E / ρ.V1) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g (sq_nonneg _)) L.1.le) (Nat.cast_nonneg _)
  rw [← lt_div_iff₀ L.1, mul_assoc, mul_div_assoc] at big
  exact (big.trans_le (w.trans ((le_add_of_nonneg_right z).trans this))).ne (mul_one _).symm
/-- Books with no open slot and no room for one have spent their budget, less one reserve, in some direction. -/
theorem spent {ρ : Row} {b : Books ρ} (s : b.slots = ∅) (h : ¬ b.Holds 1) : (∃ u, (ρ.pool1 - Books.reserve1 ρ) * energy u < charge1 b.charged u) ∨
    ∃ u, (ρ.pool2 - Books.reserve2 ρ) * energy u < charge2 b.charged u := by
  rw [Books.holds_iff_charge, s, not_and_or, not_forall, not_forall] at h
  refine h.imp (·.imp fun u k => ?_) (·.imp fun u k => ?_) <;> simp only [card_empty, Nat.cast_zero, Nat.cast_one, zero_add, one_mul] at k <;> linarith
theorem doubled {a p e y : ℝ} (h : a ≤ 2 * p) (he : 0 ≤ e) (k : p * e < y) : a * e < 2 * y := by nlinarith

theorem adds : Adds := by
  refine ⟨inTurn_exists, fun G D gid j l n St T => odds_one fun O F v e b c => can_pure.1 c ▸ counts_ends St T F e, fun m h1 h2 C => ?_⟩
  refine ⟨long_fits h1 h2 C, (zero_long h2 C).imp fun D h => ⟨h.1, fun gid j l T => ?_⟩⟩
  obtain ⟨A, good⟩ := exists_good (long_fits h1 h2 C) (show (1 / 2 ^ 200 : ℝ) < 1 by norm_num)
  have Z := h.2 A
  obtain ⟨O, I, c, F, dom, ball, ch, -, commits, lives⟩ := zero_run Z le_rfl
  refine odds_pos F dom (0, A) Z.key fun v ea ek e b d => can_pure.1 d ▸ ⟨ea ▸ good, ek ▸ passes_zero Z _, ?_⟩
  obtain ⟨one, cnt⟩ := T.signsIn
  have L : (long m C).ρ.Ledgered := long_ledgered
  have p := (Z.admits I c ball).2
  have hK : 2 ^ 19 * (long m C).ρ.K ≤ (long m C).ρ.Qa := show 2 ^ 19 * 2 ≤ 2 ^ 20 by norm_num
  have run := e.sessions
  have eA : v.a.2 = A := congrArg (·.2) ea
  rw [ek] at run
  generalize image v.a.2 (total _) = t at run
  have bk := turns_zero (x := (v.a, (Key.of 0 0).shown, v.checks)) (t := t) (gid := gid) (s := keyed t gid) (first := 0) (I := I) (k := 0) L rfl p hK (show 2 ^ 19 ≤ 2 ^ 20 by norm_num)
    ⟨⟨show 0 + 2 ≤ 2 ^ 20 by norm_num, long_holds.fewer L one_le_two⟩, show 0 < 2 ^ 20 by norm_num⟩ ch (eA ▸ commits)
    (fun P hP B => let ⟨e, k⟩ := (lives P (hP.trans eA) B).2 j; ⟨e, k.2.2⟩) rfl one rfl rfl rfl
    (fun i hi => ⟨rfl, ((zero_add _).trans (cnt i hi)).le⟩) run
  obtain ⟨s, -, -, H, k⟩ := next_iterate (I := I) L rfl p _ hK
  obtain ⟨r₁, r₂, big⟩ := long_reserves (m := m) (C := C)
  have two : #(long m C).C.1ᶜ = 2 := by rw [card_compl, (long m C).C.2]; rfl
  have sum (f : List (Places (long m C).ρ.m × Challenge) → ℝ) : ∑ i ∈ (long m C).C.1ᶜ, f (v.state.books i).charged =
      2 * f ((next I c)^[2 ^ 19] (Books.empty : Books (long m C).ρ)).charged := by
    rw [sum_congr rfl fun i hi => by rw [show v.state.books i = _ from bk i (mem_compl.1 hi), Pi.zero_apply, zero_add, cnt i (mem_compl.1 hi)],
      sum_const, two, nsmul_eq_mul, Nat.cast_ofNat]
  refine (spent s (k.resolve_left fun e => not_holds ball L big e H)).imp (·.imp fun u k => ?_) (·.imp fun u k => ?_)
  · exact lt_of_lt_of_eq (doubled r₁ (energy_nonneg u) k) (sum (charge1 · u)).symm
  · exact lt_of_lt_of_eq (doubled r₂ (energy_nonneg u) k) (sum (charge2 · u)).symm
end RimeCapped.Any.Wit
