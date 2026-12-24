import NunatakCores.Plain.Witness.Play
import NunatakCores.Plain.Proof.Reader.Top
import NunatakCores.Plain.Proof.Local.Order
import NunatakCores.Witness.Run
import Gyre.Online.Proof.LawView
/-! # The honest run reaches a valid signature, the games can be won, and controls on the rules -/
noncomputable section
namespace NunatakCores.Plain.Witness
open Classical Finset Function Common Common.KeyOnly
open LowerBounds.Exact (law)
open scoped ENNReal
variable {Q : ℕ} {g : Bytes → Out} {key : Key}

/-- The named values of the run. -/
def middle : Scene line := scene 448 (fun _ => 431) (fun _ => 44) 0
/-- **The run reaches a signature.** Nine of 25 sign, beside the functionality with no rule, and `D°` shows before `g`. Under each hash, short key
and message, some run of the batch and of steps 1 to 4 shows the release, signs the message, and gives a triple that the stock verifier accepts. -/
theorem plays (hQ : 0 < Q) (hs : Short key.2) (msg : Bytes) :
    Can Q g key (fun r _ _ => r.2.signed = [msg] ∧ ∃ rel, r.1.2.2 = some rel ∧ accepted g key.pub.pk (msg, middle.signature nine key.1.2 key.pub.2
      (take 48 (g (muOf g key.pub.pk msg ++ w1Encode r.1.1))) (chalOf g key.pub.pk msg r.1.1) (r.1.1, 0, r.1.2.1) rel) = 1)
      (do batch 0 middle.known; message msg) {} {} {} := by
  let x := draw 448 (fun _ => 4190208) false
  have mem : x ∈ (middle.start.behind nine key.1.2 (middle.own nine key.1.2)).support := draw_mem key.1.2 (funext fun i => by
    rw [show (modq fun _ => (431 : ℤ) - 431 : Vec 5 Fq) = 0 from funext fun _ => by simp [modq], app_zero]
    simp only [modq, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; norm_num)
  have ok : middle.Valid nine := valid (by norm_num) (by norm_num) (by simp)
  have t := mid_passes (k := 448) (m := fun _ => 431) (m' := fun _ => 44) (by norm_num) hs
    (g (take 48 (g (muOf g key.pub.pk msg ++ w1Encode (middle.top x))))) key.pub.2
  have pass := (stockPass line nine middle key.1.2 g key.2 (muOf g key.pub.pk msg) _ (row_ok _) hs x mem (by
    unfold Scene.settled; dsimp only; rw [if_pos ⟨ok, t⟩])).1
  have e : fixed (V := fun _ => Out) g (Nunatak.stockOn call key.1.2 key.2 (muOf g key.pub.pk msg) (middle.nonce nine x)) =
      pure (Gyre.Online.passOut g key.1.2 key.2 (muOf g key.pub.pk msg) (middle.nonce nine x)) := by
    simp only [Nunatak.stockOn, challengeOf, bind_assoc, pure_bind]; rfl
  have good := Gyre.Online.passOut_valid (a := key.1) (m := msg) hs
    ((PMF.mem_support_pure_iff _ _).1 ((congrArg (_ ∈ PMF.support ·) (e.symm.trans pass)).mp ((PMF.mem_support_pure_iff _ _).2 rfl)))
  have fresh : (middle.own nine key.1.2, x) ∈ ((middle.start.fresh >>= onItems nine).map fun x => (x.term key.1.2 0, x)).support := by
    rw [behind]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).2 ⟨x, mem, rfl⟩⟩
  obtain ⟨x', hx', e⟩ := (PMF.mem_support_map_iff _ _ _).1 fresh
  obtain ⟨term, e⟩ := Prod.mk.inj e
  rw [show x' = x from e] at term hx'
  simp only [onItems, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
  obtain ⟨X, -, m, hm, u', -, hx'⟩ := hx'
  have arc : arcOf x.items.1 () 0 = 0 := funext fun i => by
    simp only [arcOf, Nonce.arc, x, draw, NunatakCores.Witness.pick, Pi.zero_apply]; decide
  have := batch_reaches (g := g) (key := key) hQ (U := 0) (fun _ => by simp) ok.2 x (by rw [hx']; exact hm)
  simp only [arc, term] at this
  rw [show middle.own nine key.1.2 + shift nine key.1.2 ⟨(), 0, 0⟩ middle.known = 0 from sub_add_cancel ..] at this
  obtain ⟨r, hr, ready⟩ := this
  refine Can.seq ⟨r, hr, Can.of_net ((message_ends (κ := middle) ready rfl rfl t).mono fun m _ _ ⟨a, b⟩ => ⟨b, x.release, by rw [a], ?_⟩)⟩
  have sig (ψ' ψ'' : Vec 6 Fq) (t ct c w ψ rel) : middle.signature nine key.1.2 t ct c (w, ψ', ψ) rel =
      middle.signature nine key.1.2 t ct c (w, ψ'', ψ) rel := by simp only [Scene.signature]
  rw [a, accepted, sig 0 (middle.low x key.2 (chalOf g key.pub.pk msg (middle.top x)))]
  exact (congrArg (law · True) good).trans (by rw [Gyre.Online.law_pure]; exact PMF.pure_apply_self _)

/-! ## The games can be won -/
open NunatakCores.Witness (found plain_valid)
/-- A signature on the empty message under a short preimage of `t`, found with no bound on work. -/
def forge (g : Bytes → Out) (k : Public) : Bytes × Sig :=
  ([], ⟨take 48 (g (muOf g k.pk [] ++ w1Encode 0)), scale (chalOf g k.pk [] 0) (modq (found k).1), fun _ => false⟩)
theorem forged_valid (a : Rho × Mat) {s : Pair} (hs : s ∈ Stock.key.support) :
    accepted g (Key.pub (a, s)).pk (forge g (Key.pub (a, s))) = 1 := by
  obtain ⟨u, v⟩ := epsilon_spec (p := fun s' => Short s' ∧ image a.2 s' = image a.2 s) ⟨s, Stock.key_short hs, rfl⟩
  have := plain_valid g a u []
  dsimp only at this
  rw [v] at this
  rw [accepted, Gyre.Online.accepts_fixed, Gyre.Online.law_pure]
  exact this
/-- **The game of the honest signers is won for sure** by an adversary with no bound on its work. -/
theorem signing_winnable (p : Profile) (Γ : Parties) (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) :
    (World.plain H expandA).Pr (signing (p := p) (Γ := Γ) ω H expandA Q fun k => pure (forge H k)) = 1 := by
  refine (congrArg ENNReal.toReal ((law_signing expandA _).trans ((mean_congr _ fun key hk => ?_).trans (mean_const _ 1)))).trans rfl
  simp only [newKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨rho, -, s, hs, rfl⟩ := hk
  rw [mean_lawWith_pure, won, forged_valid _ hs, ind_pos List.not_mem_nil, mul_one]
/-- **So is the game under the rules.** -/
theorem winnable (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) :
    (World.plain H expandA).Pr (game (p := line) ω H expandA Q fun k => pure (forge H k)) = 1 :=
  (oneReader line crew ω H expandA Q (fun k => pure (forge H k)) crew_ok).symm.trans (signing_winnable ..)

/-! ## The rules: paths and controls -/
variable {p : Profile} (ω : Widths)
/-- Under the rules a nonce or a block opens once. -/
theorem second_refused (Q : ℕ) (s : Seen p) (a : Name) (b : p.Slot) (c c' : Chal) (ψ ψ') :
    ¬ (s.note (.resp a c) ψ).Allows ω Q (.resp a c') ∧ ¬ (s.note (.low a b c) ψ').Allows ω Q (.low a b c') :=
  ⟨fun h => by simpa [Seen.note, Seen.mark] using h.2, fun h => by simpa [Seen.note, Seen.mark] using h.2⟩
/-- Control: with no rule, two openings of one nonce show `8 (c - c') s₁`. -/
theorem twice (g : Bytes → Out) (key : Key) (s : Seen p) (V : Vault p) (a : Name) (h : V.copies a = none) (c c' : Chal) :
    Ends ω g key (fun r _ _ => ∃ ψ ψ', r = (some ψ, some ψ') ∧ ψ - ψ' = (8 : Fq) • scale (c - c') (modq key.2.1))
      (do let x ← vault (.resp a c); let y ← vault (.resp a c'); pure (x, y)) s V := by
  have plain {β : Type} [Fintype β] [Nonempty β] (s : Seen p) (c) (v : β) : s.opened V a c v = .pure v := if_neg fun e => e.1 h
  refine Ends.seq (Ends.vault (by simp) fun r hr => ?_)
  rw [truly, direct_resp, plain, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  refine Ends.seq (Ends.vault (by simp) fun r hr => Ends.pure ?_)
  rw [truly, direct_resp, plain, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  refine ⟨_, _, rfl, ?_⟩
  simp only [Draw.resp, Seen.draw, Seen.note, Seen.mark, sub_scale, smul_sub]; abel
/-- Control: after an opening of the nonce under a false challenge the rules refuse the release. -/
theorem false_refused (Q : ℕ) (s : Seen p) (a : Name) {c c' : Chal} (h : (s.tries a).chal = some c) (ne : c' ≠ c) (ψ) :
    ¬ (s.note (.resp a c') ψ).Allows ω Q (.release a) := by
  rintro ⟨c₁, e, all⟩
  obtain rfl : c = c₁ := Option.some.inj (h.symm.trans e)
  exact ne (by simpa [Seen.note, Seen.mark] using all _ (.inl rfl))
/-- The record after an early nonce, three blocks and `D°` of the first attempt. -/
def begun (own : Vec 6 Fq) : Seen line :=
  ((((({} : Seen line).note (.early first ()) ()).note (.block (first, 0) ()) ()).note (.block (first, 1) ()) ()).note
    (.block (first, 2) ()) ()).note (.enter first items) own
/-- **`E_k` can occur.** After `D°` of attempt 0 the rules let a spoil show its nonce, and then `Lost 0` holds. Before that it does not. -/
theorem lost_path (own x) : ¬ (begun own).Lost 0 ∧ (begun own).Allows ω 1 (.showNonce first) ∧
    ((begun own).note (.showNonce first) x).Lost 0 := by
  have tries (a) : (begun own).tries a = if a = first then { number := some 0, plan := items, own } else {} := by
    by_cases e : a = first <;> simp [begun, Seen.note, Seen.mark, e]
  have hold {y} (h : items.Names y) : (begun own).hold y = .held first := if_pos h
  refine ⟨?_, .inr ⟨first, hold (.inl rfl)⟩, first, .nonce first, ?_, ?_, ?_⟩
  · rintro ⟨a, y, h1, h2, h3, -⟩
    rw [tries] at h1 h2
    split_ifs at h1 h2 with e
    exact h3 (e ▸ hold h2)
  · exact (congrArg Try.number (tries first)).trans (by simp)
  · exact (congrArg Try.plan (tries first)).trans (show _ = items by simp) ▸ .inl rfl
  · simp [Seen.note, Seen.mark]
end NunatakCores.Plain.Witness
