import LargeTables.Witness.Honest.RealWalk

/-! # An honest batch at one point of the hash and of the streams -/
noncomputable section
namespace LargeTables.Setting
open Finset Function Classical Common SeedEngine Program Witness.Honest
variable {G : Setting} {C' : Finset G.H} {X : G.Profile}

/-- A hash whose chain keeps the digest up to Blind, with one value for all coins. -/
def hashOf (rid : G.Name → G.Dg) (fin : G.Dg → G.Dg) (c : G.Coins) : (z : G.Hash) → Hash.Ans G z
  | .name x => rid x | .chain _ g e => (if ∃ y, e = .blind y then fin g else g, c) | .form _ => 0
abbrev pointed (f : (z : G.Hash) → Hash.Ans G z) : (z : G.Hash) → Unit → PMF (Hash.Ans G z × Unit) := fun z _ => .pure (f z, ())
/-- The rounds, with the digest that the coordinator forms. -/
def callRounds (P : G.Program) (B : Finset G.H) (c : G.H → G.Drafts) (n : ℕ) (pub : (G.H → G.Reply) → Option G.Pub) :
    ℕ → (G.H → G.Sent) → G.Dg × ℕ → Prog G.Call (Call.Ans G) G.Dg
  | 0, _, g => pure g.1
  | i + 1, m, g => do
    let g' ← (pub (P.answer B c m)).elim (pure g) fun x => (fun a : G.Dg × G.Coins => (a.1, g.2 + 1)) <$> call (Call.hash (.chain g.2 g.1 x))
    callRounds P B c n pub i (← all fun j => call (Call.reply j n (P.answer B c m j))) g'
namespace Fixed
variable {F : G.Fixed} {M : G.Moving} {n : ℕ} {rid fin} {c : G.Coins}
theorem Ended.back {g s s₁ s'} (h : Ended C' n F g s₁ s') (a : Same s s₁) (b : s₁.memory = s.memory) : Ended C' n F g s s' :=
  ⟨⟨h.1.1.trans a.1, h.1.2.1.trans a.2.1, h.1.2.2.1.trans a.2.2.1, h.1.2.2.2.trans a.2.2.2⟩, b ▸ h.2⟩
theorem rounds_point (ok : F.Ok) (clear : ∀ ρ, ¬ Meets (G.kind ρ).node (c ρ).2) {pub : (G.H → G.Reply) → Option G.Pub}
    (hp : ∀ e, ∃ j, (∃ y, pub e = some (.blind y)) ↔ ∃ y, e j = .blind y) (i : ℕ) : ∀ (M : G.Moving) (s : G.Real × Unit) (g : G.Dg × ℕ),
    M.taken + (i + 1) = F.levels + 4 → F.Holds M → On C' n F M s.1 → g.1 = M.now → M.now = (if M.taken ≤ F.levels + 2 then F.rid else fin F.rid) →
    ∀ r ∈ (lawWith (hostOn (pointed (hashOf rid fin c)) C' X) (callRounds F.P F.B F.c n pub (i + 1) (F.msgs M) g) s).support,
      r.1 = fin F.rid ∧ Ended C' n F (fin F.rid) s.1 r.2.1 := by
  have ask (M : G.Moving) (s : G.Real × Unit) (g : G.Dg × ℕ) : ∀ r ∈ (lawWith (hostOn (pointed (hashOf rid fin c)) C' X)
      ((pub (F.P.answer F.B F.c (F.msgs M))).elim (pure g) fun x => (fun a : G.Dg × G.Coins => (a.1, g.2 + 1)) <$>
        call (R := Call.Ans G) (Call.hash (.chain g.2 g.1 x))) s).support, r.2 = s ∧ r.1.1 = if M.taken = F.levels + 2 then fin g.1 else g.1 := by
    intro r hr
    obtain ⟨j, hj⟩ := hp (F.P.answer F.B F.c (F.msgs M))
    replace hj := hj.trans (reply_blind (M := M) ok j)
    cases e : pub (F.P.answer F.B F.c (F.msgs M)) with
    | none =>
      rw [e] at hr hj; obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨rfl, (if_neg fun k => by simpa using hj.2 k).symm⟩
    | some x =>
      rw [e] at hr hj
      simp only [Option.elim_some, lawWith_map, lawWith_call, hostOn, under, engine, PMF.pure_map, PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨rfl, if_congr (by simpa using hj) rfl rfl⟩
  induction i with
  | zero =>
    intro M s g hM h hs hg now r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e₁, e₂⟩ := ask M s g a ha
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [if_neg (by omega)] at e₂ now
    rw [e₁] at hb
    exact ⟨e₂.trans (hg.trans now), now ▸ (last_on ok h (by omega) hs b hb).2⟩
  | succ i ih =>
    intro M s g hM h hs hg now r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨e₁, e₂⟩ := ask M s g a ha
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [e₁] at hb
    suffices ∃ M', F.Holds M' ∧ M'.taken = M.taken + 1 ∧ M'.now = a.1.1 ∧ Same s.1 b.2.1 ∧ b.2.1.memory = s.1.memory ∧ On C' n F M' b.2.1 ∧ b.1 = F.msgs M' by
      obtain ⟨M', h', t, w, x, y, hon, e⟩ := this
      rw [e] at hr
      obtain ⟨u, v⟩ := ih M' b.2 a.1 (by omega) h' hon w.symm (by rw [w, e₂, hg, now, t]; split_ifs <;> first | rfl | omega) r hr
      exact ⟨u, v.back x y⟩
    have e : F.levels = F.P.depth + 1 + F.P.height := rfl
    rcases lt_or_ge M.taken F.P.depth with k | k
    · obtain ⟨-, x, y, M', ⟨h', t, w, -⟩, hon, e⟩ := slices_on ok h k hs b hb
      exact ⟨M', h', t, by rw [w, e₂, if_neg (by omega), hg], x, y, hon, e⟩
    rcases stage ok h k (by omega) with ⟨l, hT, hI⟩ | ⟨z, bad, hT, hI, bl, -, hb'⟩
    · obtain ⟨-, x, y, M', rfl, hon, e⟩ := moved_on hs (N := fun j L => L = F.live { M with taken := M.taken + 1, formCoins := 0 } j)
        (I := (· = { M with taken := M.taken + 1, formCoins := 0 })) (fun j p hp => by
          rw [hT, lawWith_map, lawWith_call, PMF.pure_map, PMF.mem_support_pure_iff] at hp; subst hp; exact ⟨rfl, _, rfl, rfl⟩)
        (fun L hL => ⟨_, rfl, by simp only; omega, hL⟩) (by rintro j L rfl; rfl) b hb
      exact ⟨_, hI _, rfl, by rw [e₂, if_neg (by omega), hg], x, y, hon, e⟩
    · let v : G.Dg × G.Coins := hashOf rid fin c (.chain M.seen.length M.now z)
      obtain ⟨-, x, y, M', rfl, hon, e⟩ := moved_on hs (N := fun j L => L = F.live (chained M z v) j) (I := (· = chained M z v)) (fun j p hp => by
          rw [hT, lawWith_map, lawWith_call, PMF.pure_map, PMF.mem_support_pure_iff] at hp; subst hp
          exact ⟨rfl, _, if_neg fun w => let ⟨_, _, ρ, _, m⟩ := hb' _ w; clear ρ m, rfl⟩)
        (fun L hL => ⟨_, rfl, by simp only [chained]; omega, hL⟩) (by rintro j L rfl; rfl) b hb
      exact ⟨_, hI _, rfl, by rw [e₂, hg]; exact if_congr bl rfl rfl, x, y, hon, e⟩
end Fixed

/-- With 16 residues or more, some coin meets no node. -/
theorem exists_clear (h : ∀ ρ, 16 ≤ residues (G.Λ ρ)) : ∃ c : G.Coins, ∀ ρ, ¬ Meets (G.kind ρ).node (c ρ).2 := by
  have one (ρ) : ∃ z : G.Λ ρ, ¬ Meets (G.kind ρ).node z := by
    by_contra! all
    have : Fintype (IsLocalRing.ResidueField (G.Λ ρ)) := Fintype.ofSurjective _ IsLocalRing.residue_surjective
    have onto : (univ : Finset (IsLocalRing.ResidueField (G.Λ ρ))) ⊆ (range 15).image fun m => IsLocalRing.residue _ ((G.kind ρ).node m) := fun y _ => by
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨m, hm, k⟩ := all z
      rw [Proof.Check.isUnit_sub_iff, not_not] at k
      exact mem_image.2 ⟨m, mem_range.2 hm, k.symm⟩
    have := (card_le_card onto).trans card_image_le
    have := h ρ
    simp only [residues, Nat.card_eq_fintype_card, card_univ, card_range] at *
    omega
  choose z hz using one
  exact ⟨fun ρ => (0, z ρ), hz⟩

/-- Words that vanish on C' and give the start w. -/
theorem exists_words (ok : G.Ok) {P : G.Program} (g : P.Good) (hC : #C' = G.f) {t mem w} (hw : Starts P t mem 0 w) : ∃ d : G.H → G.Drafts,
    (∀ j ∈ C', d j = 0) ∧ P.Words d 0 ∧
    (∀ ρ x, P.slice (.prog x) ≠ 0 → ∃ b, (P.shape ρ x).values univ (fun j => (d j).1 ρ (.prog x)) = w.1 ρ x + Fixed.units P x b) ∧
    ∀ ρ l, ¬ P.Formed l → ∀ s, w.2 ρ l s = (G.kind G.bit).out ((G.down ρ l).red (slotsOf ρ (fun j => (d j).1 ρ (.seed l)) s)) := by
  have deg {ρ} (h : (G.kind ρ).Shape) : h.deg G.f < Fintype.card G.H := (h.deg_le G.f).trans_lt (by have := ok.holders; unfold f' at this; omega)
  let b (ρ) (x : G.Wire ρ) (v : G.Value ρ) : G.V ρ := ((P.value ρ v).map fun u => -(G.kind ρ).out (w.1 ρ x u.pos.1) u.pos.2).getD 0
  let m (ρ) : (x : G.Held ρ) → G.σ → G.P ρ
    | .prog x => if P.slice (.prog x) = 0 then 0 else w.1 ρ x + Fixed.units P x (b ρ x)
    | .seed l => if P.Formed l then 0 else fun s => (G.kind ρ).inn fun a => (w.2 ρ l s ((G.down ρ l).lane a)).val
    | _ => 0
  have mem' (ρ) (x : G.Held ρ) : m ρ x ∈ (P.held x).domain := by
    cases x with
    | prog x =>
      simp only [m]; split_ifs with c
      · exact zero_mem _
      refine add_mem ?_ (Fixed.units_mem g x _)
      have := hw ρ x
      cases e : P.role ρ x <;> simp only [e, Program.slice, not_true] at this c
      exacts [this, by rw [this]; simp [zero_mem], this]
    | seed l =>
      simp only [m]; split_ifs
      exacts [zero_mem _, ((ok.shapes ρ).1.2 _).2 fun s => ⟨_, rfl⟩]
    | _ => exact zero_mem _
  have sh (ρ) (x : G.Held ρ) := Ring.fill_shape (P.held x) hC (deg _) 0 (mem' ρ x).1
  have slot (ρ) (x : G.Held ρ) {s} (hs : s ∈ (P.held x).used) : slotsOf ρ ((G.kind ρ).fill (P.held x).used C' (m ρ x) 0) s = m ρ x s :=
    (Ring.Shape.values_on _ _ _ hs).symm.trans (congrFun (sh ρ x).2 s)
  have zero (ρ s) : slotsOf ρ (fun _ => (0 : G.P ρ)) s = 0 := Ring.extend_zero ..
  have all (ρ s) : s ∈ (G.laned ρ).used := (ok.shapes ρ).1.1 ▸ mem_univ s
  refine ⟨fun j => (fun ρ x => (G.kind ρ).fill (P.held x).used C' (m ρ x) 0 j, 0), fun j hj => ?_,
    fun ρ => ⟨fun x _ => ⟨(sh ρ x).1, (sh ρ x).2.symm ▸ mem' ρ x⟩, fun x feed e => ?_, fun v u l e el => ?_, fun l hl s => ?_, fun l _ s => ?_, fun _ t s => zero ..⟩,
    fun ρ x hx => ⟨b ρ x, (sh ρ (.prog x)).2.trans (if_neg hx)⟩, fun ρ l hl s => ?_⟩
  · exact Prod.ext (funext₂ fun ρ x => Ring.fill_mem _ _ _ hj) rfl
  · have := hw ρ x
    simp only [e] at this
    refine (sh ρ (.prog x)).2.trans ?_
    simp [m, this, Fixed.units_zero g (x := x) (by simp [e])]
  · obtain ⟨role, pos, -⟩ := g.values ρ v u e
    have two := (g.wires ρ u.wire).2.2
    rw [role] at two
    refine (congrArg (fun y => (G.kind ρ).out y u.pos.2) (slot ρ (.prog u.wire) pos)).trans ?_
    have ne : ¬ P.slice (.prog u.wire) = 0 := by rw [Program.slice, role]; have := two.1; simp only; omega
    simp only [m, if_neg ne, Pi.add_apply, map_add, Fixed.out_units g e]
    simp [zero, b, e]
  · refine Eq.trans ?_ (congrArg (fun y => (G.kind G.bit).out ((G.down ρ l).red y)) (slot ρ (.seed l) (all ρ s))).symm
    simp [m, hl, zero]
  · simp [zero]
  · refine Eq.trans ?_ (congrArg (fun y => (G.kind G.bit).out ((G.down ρ l).red y)) (slot ρ (.seed l) (all ρ s))).symm
    simp only [m, hl, if_false, (G.down ρ l).inn, Ring.out_inn, Equiv.apply_symm_apply]
    funext a
    have k : ∀ (N N' : ℕ) (n : ℕ), N = 2 ^ n → 1 ≤ n → N' = 2 → ∀ y : ZMod N', y = (((y.val : ZMod N).val : ℕ) : ZMod N') := by
      rintro _ _ n rfl hn rfl y
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt y).trans_le (by simpa using Nat.pow_le_pow_right two_pos hn)), ZMod.natCast_zmod_val]
    exact k _ _ _ (G.down ρ l).size.1 (G.down ρ l).size.2.1 (G.down ρ l).size.2.2 _
end LargeTables.Setting
