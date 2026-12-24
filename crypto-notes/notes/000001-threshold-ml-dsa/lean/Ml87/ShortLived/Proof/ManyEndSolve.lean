import Ml87.ShortLived.Proof.ManyEndNotes
import Ml87.ShortLived.Proof.ManyEndKeys
import Ml87.Common.Ladder.Proof.PlantGame
-- A copy of `ShortLived.Proof.ManyEndSolve` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers, part 4: a forgery under a planted key solves SelfTargetMSIS

Under each fixed function in place of `H`. If no other signer has a session on the forged message's digest, then more
distinct points than the named signer's sessions on that digest leave a signature whose point was not set, and there the
verifier's hash is the function itself. With the key planted from the target by the shift `γ`, `z - c γ` solves the target.
And another signer has a session on that digest only if two keys have one high part or the notes are not clean. -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.KeyOnly ShortLived ShortLived.Many ShortLived.Many.Plan Classical Finset Function
open scoped ENNReal
variable {S : Signer} (a : Rho × Mat) (g : Bytes → Out)

/-- No signer but the named one has a session on the digest `mu`. -/
def Alone (d : Desk S) (j : ℕ) (mu : Bytes) : Prop :=
  ∀ i p t ss k e, d.slots i = some (.sim p t ss) → ss k = some e → e.mu = mu → i = j
/-- The key of the named signer, as the reduction reads it. -/
def named (r : (ℕ × Bytes × List Sig) × Desk S) : PK := PK.of a (((r.2.slots r.1.1).bind Slot.key).getD 0)
/-- A win in which no other signer has a session on the message's digest. -/
def winsAlone (r : (ℕ × Bytes × List Sig) × Desk S) : Prg Prop := do
  let w ← winsOn S a r
  let mu ← digest (look r.2.table) (named a r) r.1.2.1
  pure (w ∧ Alone r.2 r.1.1 mu)
/-- More distinct points than the named signer's sessions on `mu` leave a point that was not set. -/
theorem exists_unset {pt : ℕ → ℕ → Vec 8 (ZMod 16)} {d : Desk S} (hset : TableOK d pt) {j : ℕ} {p : Fixed} {t}
    {ss : ℕ → Option Session} (hj : d.slots j = some (.sim p t ss)) (mu : Bytes) (alone : Alone d j mu)
    {ws : List (Vec 8 (ZMod 16))} (nd : ws.Nodup)
    (more : ((range S.cap).filter fun k => ∃ e ∈ ss k, e.mu = mu).card < ws.length) :
    ∃ w ∈ ws, d.table (mu ++ w1Encode w) = none := by
  by_contra c
  push Not at c
  have sub : ws.toFinset ⊆ ((range S.cap).filter fun k => ∃ e ∈ ss k, e.mu = mu).image (pt j) := fun w hw => by
    obtain ⟨i, q, u, vs, k, e, hi, hk, he, -, x⟩ := hset _ (c w (List.mem_toFinset.1 hw))
    obtain ⟨x1, x2⟩ := commitment_inj x
    obtain rfl := alone i q u vs k e hi he x1.symm
    cases hj.symm.trans hi
    exact mem_image.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk, e, he, x1.symm⟩, x2.symm⟩
  have := (card_le_card sub).trans card_image_le
  rw [List.toFinset_card_of_nodup nd] at this
  omega
/-- The verdict of a win under `g`. -/
def won (r : (ℕ × Bytes × List Sig) × Desk S) : Prop := ∃ sl T, r.2.slots r.1.1 = some sl ∧ sl.key = some T ∧
  let f := laid g r.2.table; let pk := PK.of a T
  (∀ s ∈ r.1.2.2, acc f pk r.1.2.1 s) ∧ (r.1.2.2.map fun s => Ladder.w1At pk s (f s.ct)).Nodup ∧
    ((range S.cap).filter fun k => ∃ e ∈ sl.sessions k, e.mu = muOf f pk r.1.2.1).card < r.1.2.2.length
theorem fixed_recompute (T : Bytes → Option Out) (pk : PK) (m : Bytes) (s : Sig) :
    fixed (V := fun _ => Out) g (recompute (look T) pk m s) =
      .pure (muOf (laid g T) pk m, Ladder.w1At pk s (laid g T s.ct), sampleInBall (laid g T s.ct)) := by
  rw [Ladder.recompute_eq, fixed_bind, fixed_digest (Plan.fixed_look g T), PMF.pure_bind, fixed_bind, Plan.fixed_look,
    PMF.pure_bind]; rfl
theorem fixed_winsOn (r : (ℕ × Bytes × List Sig) × Desk S) :
    fixed (V := fun _ => Out) g (winsOn S a r) = .pure (won a g r) := by
  rcases hs : r.2.slots r.1.1 with _ | sl
  · simp [winsOn, wins, winsWith, won, hs, fixed_pure]
  rcases hk : sl.key with _ | T
  · simp [winsOn, wins, winsWith, won, hs, hk, fixed_pure]
  have look := Plan.fixed_look g r.2.table
  have p1 := Plan.fixed_mapM g (fixed_accepts look (PK.of a T) r.1.2.1) r.1.2.2
  have p2 := Plan.fixed_mapM g (F := fun s => (·.2.1) <$> recompute (ShortLived.look r.2.table) (PK.of a T) r.1.2.1 s)
    (φ := fun s => Ladder.w1At (PK.of a T) s (laid g r.2.table s.ct))
    (fun s => by rw [fixed_map, fixed_recompute, PMF.pure_map]) r.1.2.2
  simp only [winsOn, wins, hs, Option.bind_some, hk, winsWith]
  rw [fixed_bind, p1, PMF.pure_bind, fixed_bind, points, p2, PMF.pure_bind, fixed_bind, fixed_digest look, PMF.pure_bind,
    fixed_pure]
  congr 1
  simp [won, hs, hk]
  exact fun _ _ => ⟨fun h s hs => h _ s hs Iff.rfl, fun h b x hx e => e.1 (h x hx)⟩
theorem fixed_winsAlone (r : (ℕ × Bytes × List Sig) × Desk S) : fixed (V := fun _ => Out) g (winsAlone a r) =
    .pure (won a g r ∧ Alone r.2 r.1.1 (muOf (laid g r.2.table) (named a r) r.1.2.1)) := by
  rw [winsAlone, fixed_bind, fixed_winsOn, PMF.pure_bind, fixed_bind, fixed_digest (Plan.fixed_look g _), PMF.pure_bind]; rfl

/-! ## The solution -/
/-- What follows the run of `toSisMany`: the choice of a signature and the challenger's test. -/
def solved (t : Vec 8 Fq) (r : (ℕ × Bytes × List Sig) × Desk S) : Prg Prop := do
  let found ← r.1.2.2.mapM fun sg => do
    let x ← recompute (look r.2.table) (named a r) r.1.2.1 sg
    pure (x.1, x.2.1, sg.z - scale x.2.2 (modq (r.2.shifts r.1.1)))
  Plan.good a t (Plan.pick r.2.table found)
variable {a g} {U : ℕ} {κ : ℕ → Vec 8 Fq} {sh : ℕ → Vec 7 ℤ}
theorem alone_le_solved {t : Vec 8 Fq} (plant : ∀ i < U, high (κ i) = high (t + a.2.app (modq (sh i))) ∧ size (sh i) ≤ 4089)
    {pt} {out : ℕ × Bytes × List Sig} {dn : Desk S × List Note} (h : InvAt a U g κ sh pt dn) :
    fixed (V := fun _ => Out) g (winsAlone a (out, dn.1)) True ≤ fixed (V := fun _ => Out) g (solved a t (out, dn.1)) True := by
  rw [fixed_winsAlone, PMF.pure_apply]
  split_ifs with win
  swap
  · exact zero_le
  obtain ⟨⟨sl, T, hs, hk, ok, nd, more⟩, alone⟩ := of_eq_true win.symm
  obtain ⟨-, hU, hsh, p, u, ss, rfl, -, hT⟩ := h.sim _ _ hs
  obtain ⟨T', rfl, rfl⟩ := Option.map_eq_some_iff.1 hk
  have nm : named a (out, dn.1) = PK.of a T'.1 := by simp only [named] at hs ⊢; rw [hs]; rfl
  obtain ⟨hi, small⟩ := plant _ hU
  rw [← hT T' rfl, ← hsh] at hi
  rw [← hsh] at small
  rw [nm] at alone
  dsimp only at ok nd more alone hs
  obtain ⟨γ, hγ⟩ : ∃ γ, dn.1.shifts out.1 = γ := ⟨_, rfl⟩
  obtain ⟨pk, hpk⟩ : ∃ pk, PK.of a T'.1 = pk := ⟨_, rfl⟩
  rw [hγ] at hi small
  rw [hpk] at ok nd more alone nm
  obtain ⟨f, hf⟩ : ∃ f, laid g dn.1.table = f := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu, muOf f pk out.2.1 = mu := ⟨_, rfl⟩
  rw [hf] at ok nd more alone
  rw [hmu] at more alone
  have lf : ∀ x, dn.1.table x = none → f x = g x := fun x e => by rw [← hf, laid, e]; rfl
  have p3 := Plan.fixed_mapM g (F := fun sg : Sig => do
      let x ← recompute (look dn.1.table) pk out.2.1 sg; pure (x.1, x.2.1, sg.z - scale x.2.2 (modq γ)))
    (φ := fun s => (mu, Ladder.w1At pk s (f s.ct), s.z - scale (sampleInBall (f s.ct)) (modq γ)))
    (fun s => by rw [fixed_bind, fixed_recompute, PMF.pure_bind, hf, hmu]; dsimp only; exact fixed_pure _ _) out.2.2
  rw [solved, nm]
  dsimp only
  rw [hγ, fixed_bind, p3, PMF.pure_bind, Plan.good, Ladder.challengeOf_eq]
  simp only [fixed_bind, fixed_call, PMF.pure_bind, fixed_pure, PMF.pure_apply]
  rw [if_pos (eq_true ?_).symm]
  obtain ⟨w, hw, un⟩ := exists_unset h.table hs mu alone nd (by rwa [List.length_map])
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hw
  cases hx : (out.2.2.map fun s => (mu, Ladder.w1At pk s (f s.ct), s.z - scale (sampleInBall (f s.ct)) (modq γ))).find?
      fun x => dn.1.table (x.1 ++ w1Encode x.2.1) = none with
  | none => exact absurd (decide_eq_true un) (List.find?_eq_none.1 hx _ (List.mem_map_of_mem hs₀))
  | some x =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
    have un : dn.1.table (mu ++ w1Encode (Ladder.w1At pk s (f s.ct))) = none := by
      have := List.find?_some hx; simpa only [decide_eq_true_eq] using this
    obtain ⟨⟨hz, hc⟩, -⟩ : acc f pk out.2.1 s := ok _ hs
    have hc : s.ct = take 64 (g (mu ++ w1Encode (Ladder.w1At pk s (f s.ct)))) := by
      rw [← lf _ un, ← hmu]; exact hc
    have free : f s.ct = g s.ct := lf _ <| by
      by_contra c
      obtain ⟨_, _, _, _, k, e, -, -, -, l, x⟩ := h.table _ c
      have := congrArg List.length (hc.symm.trans x)
      rw [length_takeHash, List.length_append, l, length_w1Encode] at this
      omega
    rw [Plan.pick, hx, Option.getD_some, ← hc, ← free]
    refine ⟨hmu ▸ length_take64 _, (Ladder.size_sub _ _).trans ((Nat.add_le_add (Nat.le_of_lt_succ hz)
      (Ladder.size_scale_modq _ _)).trans (by omega)), ?_⟩
    have e := Ladder.solves a (t + a.2.app (modq γ)) s (f s.ct)
    dsimp only
    rw [Ladder.app_sub, app_scale, sub_sub, add_comm, ← Ladder.scale_add]
    simpa only [← hpk, PK.of, hi] using e

/-! ## A session of another signer on the digest -/
/-- The notes, with a note for the output. -/
def lastNotes (a : Rho × Mat) (out : ℕ × Bytes × List Sig) (dn : Desk S × List Note) : List Note :=
  ⟨out.1, named a (out, dn.1), out.2.1⟩ :: dn.2
theorem alone_of_clean {pt} {out : ℕ × Bytes × List Sig} {dn : Desk S × List Note} (h : InvAt a U g κ sh pt dn)
    (win : won a g (out, dn.1)) (apart : ∀ i < U, ∀ j < U, high (κ i) = high (κ j) → i = j)
    (c : Clean a U g κ (lastNotes a out dn)) : Alone dn.1 out.1 (muOf (laid g dn.1.table) (named a (out, dn.1)) out.2.1) := by
  obtain ⟨sl, T, hs, hk, -⟩ := win
  obtain ⟨-, hU, -, p, u, ss, rfl, -, hT⟩ := h.sim _ _ hs
  obtain ⟨T', rfl, rfl⟩ := Option.map_eq_some_iff.1 hk
  have nm : named a (out, dn.1) = PK.of a (κ out.1) := by simp only [named] at hs ⊢; rw [hs, ← hT T' rfl]; rfl
  intro i q t vs k e hi he mu
  obtain ⟨n, hn, rfl, mu'⟩ := h.clean c.tail i q t vs k e hi he
  have m := mem_pts g (List.mem_cons_of_mem ⟨out.1, named a (out, dn.1), out.2.1⟩ hn)
  have m' := mem_pts g (List.mem_cons_self (a := (⟨out.1, named a (out, dn.1), out.2.1⟩ : Note)) (l := dn.2))
  rw [h.digest (n := ⟨out.1, named a (out, dn.1), out.2.1⟩) hU nm c, mu'] at mu
  have e1 := (List.append_inj (c.1 _ m.2 _ m'.2 mu) ((length_take64 _).trans (length_take64 _).symm)).1
  have e2 := (PK.encode_inj (c.1 _ m.1 _ m'.1 e1)).2
  rw [(h.notes n hn).2, nm] at e2
  exact apart _ (h.notes n hn).1 _ hU e2
theorem no_clash {pt} {dn : Desk S × List Note} (h : InvAt a U g κ sh pt dn)
    (apart : ∀ i < U, ∀ j < U, high (κ i) = high (κ j) → i = j) (c : Clean a U g κ dn.2) : ¬ Clash dn.1 := by
  rintro ⟨i, j, k, l, e, f, ne, he, hf, mu⟩
  obtain ⟨sl, hi, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨sl', hj, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨-, -, -, p, t, ss, rfl, -⟩ := h.sim _ _ hi
  obtain ⟨-, -, -, p', t', ss', rfl, -⟩ := h.sim _ _ hj
  obtain ⟨n, hn, rfl, e1⟩ := h.clean c i p t ss k e hi he
  obtain ⟨n', hn', rfl, e2⟩ := h.clean c j p' t' ss' l f hj hf
  rw [e1, e2] at mu
  have e3 := (List.append_inj (c.1 _ (mem_pts g hn).2 _ (mem_pts g hn').2 mu) ((length_take64 _).trans (length_take64 _).symm)).1
  have e4 := (PK.encode_inj (c.1 _ (mem_pts g hn).1 _ (mem_pts g hn').1 e3)).2
  rw [(h.notes n hn).2, (h.notes n' hn').2] at e4
  exact ne (apart _ (h.notes n hn).1 _ (h.notes n' hn').1 e4)
end ShortLived.Many.EndProof
