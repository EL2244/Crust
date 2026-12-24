import NunatakCores.Witness.Play
/-! # The honest run signs, the games can be won, and controls on the rules -/
noncomputable section
namespace NunatakCores.Witness
open Classical Finset Function Common Common.KeyOnly Local
open scoped ENNReal

/-! ## The honest run -/
/-- The honest values for step 4 among three signers, from the cells of all. -/
def honestRound (o : Others 2) (cells : Fin 2 → Vec 6 ℕ) (own : Vec 6 ℕ) : Round row :=
  ⟨fun i => 4 * ((own i + ∑ j, cells j i + 67) / 4) % 2048, ∑ j, o.dithers j, ()⟩
theorem honestRound_grid (o cells own) : row.OnGrid (honestRound o cells own).J := fun i => by
  simp only [honestRound]; omega
theorem honest_of {key : Key} {o : Others 2} {cells rest γ own s V} (ho : ∀ j, Short (o.masks j)) (hc : ∀ j, row.cells (o.terms j) = some (cells j))
    (hr : rest = ∑ j, o.bits j) (e : Entered key ⟨⟨(), rest, γ⟩, fun _ => (), o.R key.1.2 γ⟩ (some own) s V) :
    o.Honest key.1.2 (s.tries first).setting (honestRound o cells own) (V.draw s first) := by
  rw [e.setting]
  refine ⟨⟨e.masks, ho⟩, ⟨hr, e.arc⟩, rfl, rfl, honestRound_grid _ _ _, own, cells, 3,
    fun i => (4 * ((own i + ∑ j, cells j i + 67) / 4) : ℕ), e.cells, hc, le_rfl, fun i => ⟨?_, ?_⟩⟩
  · simp only [honestRound]; omega
  · obtain ⟨b, hb, eq⟩ : ∃ b : ℕ, b ≤ 3 ∧ 4 * ((own i + ∑ j, cells j i + 67) / 4) + b = own i + ∑ j, cells j i + 67 :=
      ⟨_, by omega, Nat.div_add_mod _ 4⟩
    have eq' := congrArg (Nat.cast (R := ℚ)) eq
    have b0 : (0 : ℚ) ≤ b := Nat.cast_nonneg _
    have b3 : (b : ℚ) ≤ 3 := by exact_mod_cast hb
    dsimp only
    generalize 4 * ((own i + ∑ j, cells j i + 67) / 4) = N at *
    rw [row_cell]; push_cast at eq' ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **An honest run signs.** Three of five sign, beside the functionality with no rule, and the network names the true values `o` of the two
signers that are not hidden. After the batch each attempt that is not void holds honest values. If it passes Test, each run of steps 1 to 4
shows the release and signs the message, and the triple formed from `w₁`, `ψ`, `g` and the release is valid unless it has over 55 hints. -/
theorem honest_run (Q : ℕ) (hQ : 0 < Q) (g : Bytes → Out) (key : Key) (hs : Short key.2) (msg : Bytes) (o : Others 2)
    (cells : Fin 2 → Vec 6 ℕ) (ho : ∀ j, Short (o.masks j)) (hc : ∀ j, row.cells (o.terms j) = some (cells j)) :
    Net Q g key (fun r s V => ∀ own, r.1.2 = some own →
      let x := V.draw s first; let σ := (s.tries first).setting; let ρ := honestRound o cells own; let pk := key.pub.pk
      o.Honest key.1.2 σ ρ x ∧ (row.Test (x.view key.2 σ ρ (chalOf g pk msg (x.top σ ρ))) →
        Net Q g key (fun m _ _ => m.2.signed = [msg] ∧ ∃ rel, m.1.2.2 = some rel ∧
          let sig := formed pk (take 48 (g (muOf g pk msg ++ w1Encode m.1.1))) (chalOf g pk msg m.1.1) m.1.1 m.1.2.1 r.1.1
            (rel + fun i => 8 * o.m i + o.U i)
          weight sig.h ≤ 55 → accepted g pk (msg, sig) = 1) (message msg) r.2 s V))
      (batch (∑ j, o.bits j) (o.R key.1.2) (honestRound o cells)) {} {} {} := by
  refine (batch_ends hQ _ _ _ (honestRound_grid o cells)).mono fun r s V ⟨e, ready⟩ own h => ?_
  intro x σ ρ pk
  have honest := honest_of ho hc rfl (h ▸ e)
  refine ⟨honest, fun t => (message_ends (ready own h) rfl rfl rfl t).mono fun m _ _ ⟨a, b⟩ => ⟨b, x.release, by rw [a], ?_⟩⟩
  have done := honestSigns row 2 o g key.1 key.2 σ ρ x msg row_ok ⟨le_rfl, .inl ⟨rfl, by norm_num⟩⟩ hs honest t
  have γ : r.1.1 = σ.birth.g := by simp only [σ, e.setting]
  rw [a, γ]
  intro sig hw
  exact (congrArg (· True) (done hw)).trans (PMF.pure_apply_self _)

/-- Control: at 31 signers and `r = 11` honest values can miss the bound on `ε`. -/
theorem too_many : ¬ ∀ (o : Others 30) (A : Mat) (σ : Setting row) (ρ : Round row) (x : Draw row), o.Honest A σ ρ x → SmallError A σ ρ x o.U o.m := by
  intro h
  have app (v : Vec 5 Fq) : Mat.app 0 v = 0 := by funext c; simp [Mat.app, ringMul]
  have zero : row.cells 0 = some 0 := cells_some.2 fun i => ⟨by simp only [Pi.zero_apply]; decide, by simp⟩
  have short : Short 0 := ⟨by simp [size_zero], by simp [size_zero]⟩
  obtain ⟨η, h1, -, h2⟩ := h ⟨0, 0, 0, 0⟩ 0 ⟨⟨(), 0, 0⟩, fun _ => (), 0⟩ ⟨fun _ => 80, 0, ()⟩ ⟨(⟨0, false, 0⟩, fun _ => ⟨0, false⟩), 0, 0⟩
    ⟨⟨short, fun _ => short⟩, ⟨by simp, funext fun i => by simp [Nonce.arc, pick]⟩, by simp [Others.R, app, up_zero, modq_zero], by simp,
      fun _ => by norm_num, 0, 0, 31, fun _ => 80, by
        refine Eq.trans (congrArg row.cells (funext fun i => ?_)) zero
        simp [Draw.term, Draw.xi', app, up_zero, modq_zero],
      fun _ => zero, le_rfl, fun i => ⟨by simp, by rw [row_cell]; norm_num [abs_le]⟩⟩
  have e := congrFun h2 0
  have b := (size_lt_iff (by norm_num)).1 h1 0
  simp only [Draw.point, Draw.xi', Profile.moved, row_cell, app, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, modq] at e
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (η 0) 1047552 q).1 (by push_cast at e ⊢; linear_combination -e)
  simp only [q] at hk; omega

/-! ## The games can be won -/
/-- Under a short key the triple with `w₁ = 0`, `z = c s₁` and no hint is valid. -/
theorem plain_valid (g : Bytes → Out) (a : Rho × Mat) {s : Pair} (hs : Short s) (msg : Bytes) : let pk := PK.of a (image a.2 s)
    let ct := take 48 (g (muOf g pk msg ++ w1Encode 0))
    accepted g pk (msg, ⟨ct, scale (sampleInBall (g ct)) (modq s.1), fun _ => false⟩) = 1 := by
  intro pk ct
  have b1 := size_challenge_low (g ct) (image a.2 s)
  have b2 := size_scale_challenge (g ct) ((size_centred_modq _).trans hs.2)
  have b0 := size_scale_challenge (g ct) ((size_centred_modq _).trans hs.1)
  have w : w1At pk ⟨ct, scale (sampleInBall (g ct)) (modq s.1), fun _ => false⟩ (g ct) = 0 := by
    rw [w1At_eq]
    generalize sampleInBall (g ct) = c at *
    have : a.2.app (scale c (modq s.1)) - scale c (scaleUp (high (image a.2 s))) =
        0 + (scale c (modq (low (image a.2 s))) - scale c (modq s.2)) := by
      rw [verifier_point, app_scale, Common.image, scale_add]; abel
    have b3 := size_sub (scale c (modq (low (image a.2 s)))) (scale c (modq s.2))
    have b4 : size (lowBits 0) = 0 := size_eq_zero.2 (funext fun _ => by simp only [lowBits_form, Pi.zero_apply]; decide)
    have b5 := highBits_stable (w := 0) (s := scale c (modq (low (image a.2 s))) - scale c (modq s.2)) (by omega)
    rw [← this] at b5
    exact (congrFun highBits_fun _).symm.trans <| b5.trans (funext fun _ => by simp only [highBits_form, Pi.zero_apply]; decide)
  have one {P : Prop} (h : P) : (pure P : PMF Prop) True = 1 := by rw [eq_true h]; exact PMF.pure_apply_self _
  rw [accepted, fixed_accepts, w]
  refine one ⟨⟨by dsimp only; omega, ?_⟩, by simp [weight]⟩
  simp only [ct, muOf]
/-- A short preimage of `t`, found with no bound on work. -/
def found (k : Public) : Pair := epsilon fun s => Short s ∧ image k.1.2 s = k.2
/-- A signature on the empty message under this preimage. -/
def forge {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : Option Public) : M (Bytes × Sig) := do
  let k := k.getD 0; let (ct, c) ← challengeOf hash (← digest hash k.pk []) 0
  pure ([], ⟨ct, scale c (modq (found k).1), fun _ => false⟩)
theorem forged_valid (g : Bytes → Out) {key : Key} (h : key ∈ (ideal Stock.key).support) : let ct := take 48 (g (muOf g key.pub.pk [] ++ w1Encode 0))
    accepted g key.pub.pk ([], ⟨ct, scale (sampleInBall (g ct)) (modq (found key.pub).1), fun _ => false⟩) = 1 := by
  simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, -, s, hs, rfl⟩ := h
  obtain ⟨u, v⟩ := epsilon_spec (p := fun s' => Short s' ∧ image a.2 s' = image a.2 s) ⟨s, Stock.key_short hs, rfl⟩
  have := plain_valid g a u []
  rwa [v] at this
theorem sure {G : P Prop} (h : ∀ g : Bytes → Out, fixed (V := fun _ => Out) g G True = 1) : Pr G = 1 := by
  refine le_antisymm (World.rom_pr G ▸ Env.pr_le_one _ _) ?_
  have := pr_le (pure True) G fun g => (h g).symm ▸ PMF.coe_le_one _ _
  rwa [show Pr (pure True) = 1 from congrArg ENNReal.toReal (PMF.pure_apply_self True)] at this
/-- **The game over the functionality is won for sure** by an adversary with four calls of the hash and no bound on its work. -/
theorem winnable (p : Profile) (Q : ℕ) : Pr (game (p := p) Q (vault .key >>= forge hash)) = 1 := sure fun g => by
  rw [game, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun key hk => ?_).trans (mean_const _ 1)
  rw [mean_ind_true, play_eq, value]
  have : shut g (vault (p := p) .key >>= forge hash) = call .key >>= fun k => pure ([], ⟨take 48 (g (muOf g (k.getD 0).pk [] ++ w1Encode 0)),
      scale (chalOf g (k.getD 0).pk [] 0) (modq (found (k.getD 0)).1), fun _ => false⟩) := by
    simp only [shut, forge, digest, challengeOf, vault, NunatakCores.hash, via_bind, via_call, via_pure, bind_assoc, pure_bind, chalOf, muOf]
  rw [this, mean_lawWith_call_seq, ruled, if_pos (show Seen.Allows _ Q Ask.key from trivial), direct_key, PMF.pure_map, mean_pure, mean_lawWith_pure]
  simp only [wins, Option.getD_some, chalOf, forged_valid g hk, Seen.note, List.not_mem_nil, not_false_eq_true, ind_pos, mul_one]
/-- **So is the game of the honest signers.** -/
theorem signing_winnable (p : Profile) (Γ : Parties) (Q : ℕ) :
    Pr (signing (p := p) (Γ := Γ) Q (ask .key >>= forge fun x => call (R := Two (fun _ => Out) Call.Reply) (.inl x))) = 1 := sure fun g => by
  rw [signing, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun key hk => ?_).trans (mean_const _ 1)
  have ends : Net Q g key (fun r _ _ => accepted g key.pub.pk r.1 = 1 ∧ r.2.signed = [])
      (ask (p := p) (Γ := Γ) .key >>= forge fun x => call (R := Two (fun _ => Out) Call.Reply) (.inl x)) {} {} {} := by
    refine Net.step (Ends.seq (Ends.vault (x := .key) (by simp) fun r hr => Ends.pure ?_))
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    simp only [Net, forge, digest, challengeOf, bind_assoc, pure_bind, serve_seq, serve_call, signers, bind_map_left, Option.getD_some]
    exact Ends.seq (Ends.hash (Ends.seq (Ends.hash (Ends.seq (Ends.hash (Ends.seq (Ends.hash (Ends.pure ⟨forged_valid g hk, rfl⟩))))))))
  rw [fixed_seq, mean_bind, around_eq]
  refine (mean_congr _ fun r hr => ?_).trans (mean_const _ 1)
  obtain ⟨a, b⟩ := ends r hr
  obtain ⟨⟨⟨msg, σ⟩, B⟩, u⟩ := r
  simp only [fixed_seq, fixed_ret, mean_bind, mean_pure, show B.signed = [] from b, List.not_mem_nil, not_false_eq_true, and_true]
  exact (mean_ind_true _).trans a

/-! ## The rules: paths and controls -/
variable {p : Profile}
/-- Under the rules a nonce or a block opens once. -/
theorem second_refused (Q : ℕ) (s : Seen p) (a : Name) (b : p.Slot) (c c' : Chal) (ψ ψ') :
    ¬ (s.note (.resp a c) ψ).Allows Q (.resp a c') ∧ ¬ (s.note (.low a b c) ψ').Allows Q (.low a b c') :=
  ⟨fun h => by simpa [Seen.note, Seen.mark] using h.2, fun h => by simpa [Seen.note, Seen.mark] using h.2⟩
/-- Control: with no rule, two openings of one nonce show `8 (c - c') s₁`, and two of one block show `16 (c' - c) s₂` on its places. -/
theorem twice (g : Bytes → Out) (key : Key) (s : Seen p) (V : Vault p) (a : Name) (h : V.copies a = none) (b : p.Slot) (c c' : Chal) :
    Ends g key (fun r _ _ => ∃ ψ ψ', r = (some ψ, some ψ') ∧ ψ - ψ' = (8 : Fq) • scale (c - c') (modq key.2.1))
      (do let x ← vault (.resp a c); let y ← vault (.resp a c'); pure (x, y)) s V ∧
    Ends g key (fun r _ _ => ∃ ψ ψ', r = (some ψ, some ψ') ∧ ψ - ψ' = onSlot b ((16 : Fq) • scale (c' - c) (modq key.2.2)))
      (do let x ← vault (.low a b c); let y ← vault (.low a b c'); pure (x, y)) s V := by
  have plain {β : Type} [Fintype β] [Nonempty β] (s : Seen p) (c) (v : β) : V.opened s a c v = .pure v := if_neg fun e => e.1 h
  constructor <;> refine Ends.seq (Ends.vault (by simp) fun r hr => ?_)
  · rw [truly, direct_resp, plain, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    refine Ends.seq (Ends.vault (by simp) fun r hr => Ends.pure ?_)
    rw [truly, direct_resp, plain, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨_, _, rfl, ?_⟩
    simp only [Draw.resp, Vault.draw, Seen.note, Seen.mark, sub_scale, smul_sub]; abel
  · rw [truly, direct_low, plain, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    refine Ends.seq (Ends.vault (by simp) fun r hr => Ends.pure ?_)
    rw [truly, direct_low, plain, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨_, _, rfl, funext fun i => ?_⟩
    simp only [Draw.low, Vault.draw, Seen.note, Seen.mark, sub_scale, smul_sub, onSlot, Pi.sub_apply]
    split_ifs <;> ring
/-- Control: after an opening of the nonce under a false challenge the rules refuse the release. -/
theorem false_refused (Q : ℕ) (s : Seen p) (a : Name) {c c' : Chal} (h : (s.tries a).chal = some c) (ne : c' ≠ c) (ψ) :
    ¬ (s.note (.resp a c') ψ).Allows Q (.release a) := by
  rintro ⟨c₁, e, all⟩
  obtain rfl : c = c₁ := Option.some.inj (h.symm.trans e)
  exact ne (by simpa [Seen.note, Seen.mark] using all _ (.inl rfl))
/-- The record after a nonce, three blocks and the entry of the first attempt. -/
def begun (γ : Vec 5 (ZMod 8)) (own : Option (Vec 6 ℕ)) : Seen row :=
  ((((({} : Seen row).note (.nonce first () 0) γ).note (.block (first, 0) ()) ()).note (.block (first, 1) ()) ()).note
    (.block (first, 2) ()) ()).note (.enter first items 0) own
/-- **`E_k` can occur.** After the entry of attempt 0 the rules let a spoil show its nonce, void or not, and then `Lost 0` holds. Before that it does not. -/
theorem lost_path (γ own x) : ¬ (begun γ own).Lost 0 ∧ (begun γ own).Allows 1 (.showNonce first) ∧
    ((begun γ own).note (.showNonce first) x).Lost 0 := by
  have tries (a) : (begun γ own).tries a = if a = first then { number := some 0, plan := items, setting := ((begun γ own).tries first).setting, own } else {} := by
    by_cases e : a = first <;> simp [begun, Seen.note, Seen.mark, e]
  have hold {y} (h : items.Names y) : (begun γ own).hold y = .held first := if_pos h
  refine ⟨?_, .inr ⟨first, hold (.inl rfl), .inr ⟨_, rfl⟩⟩, first, .nonce first, ?_, ?_, ?_⟩
  · rintro ⟨a, y, h1, h2, h3, -⟩
    rw [tries] at h1 h2
    split_ifs at h1 h2 with e
    exact h3 (e ▸ hold h2)
  · exact (congrArg Try.number (tries first)).trans (by simp)
  · exact (congrArg Try.plan (tries first)).trans (show _ = items by simp) ▸ .inl rfl
  · simp [Seen.note, Seen.mark]
end NunatakCores.Witness
