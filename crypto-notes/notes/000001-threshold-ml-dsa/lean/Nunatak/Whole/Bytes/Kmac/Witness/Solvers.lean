import Nunatak.Whole.Bytes.Kmac.Main
import Nunatak.Whole.Kmac.Witness.Solvers
import Nunatak.Engine.Keygen.Proof.Wire.Accept
/-! # Controls at the two solvers of key generation's byte game

An adversary of the byte game starts one run and makes five deliveries. It takes the pad off the bytes that the honest dealer sends
to the corrupt second signer, decodes them, and tests the first dealt value. For a function in place of KMAC that is weak on the
stream of the dealt values, the term under the pair keys is close to 1. For a function that is weak on the stream of the pair key,
the term under the shared secret is close to 1. The two premises are those of `Whole.Kmac.Witness`, where written-out functions meet
them (`weak_met`). The controls hold for every code, MAC and naming of pads, and for party 2 as the corrupt party. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Whole.Kmac (Under atRuns tells oneKey Broadcasts stepped begun hello₂ cts₂ runStep_first four dealer_step)
open Nunatak.Whole.Kmac.Witness (WeakDealt WeakPair firstDealt dealt_rare pair_rare small_of)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {L' : ℕ} {Yb X : Type} {RX : X → Type}
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (F : Str32 → Name → (Yb × Keygen.Wire.Link L') × KRec G) (c : Party) (expandA : Rho → Mat)

/-! ## The adversary -/
/-- The body that the bytes `x` of round 2 from party `i` to the corrupt party carry, read with the name and the key `l` of their link. -/
def opened (ρ : Roles) (i : Party) (l : Str64 × Str32) (x : Bytes) : Option (Keygen.Body G) :=
  let n := D.len ρ 2 i c
  D.dec ρ 2 i c (Keygen.Wire.addPad (x.take n) ((F l.2 (.inr (nm l.1 (x.drop n)))).1.2.2 (Keygen.Wire.place 2 i)))
/-- The answer `y` shows bytes for party 2 that carry dealt values under the name and key `l`, and the first of them is 0 or 1. -/
def Small (y : Option (Party → Option (Msg G κ ⊕ Bytes))) (l : Option (Str64 × Str32)) : Prop :=
  ∃ v x k o lv, y = some v ∧ v 2 = some (.inr x) ∧ l = some k ∧ opened D nm F 2 (.refl _) 0 k x = some (.dealt o lv) ∧
    (o 0 = 0 ∨ o 0 = 1)
/-- One ask of the byte game. -/
def askWire (x : Keygen.Wire.Ask G κ Yb) :
    Prog (Keygen.Call G κ ⊕ Keygen.Wire.Ask G κ Yb) (Two Keygen.Call.Reply Keygen.Wire.Ask.Reply) x.Reply :=
  call (R := Two Keygen.Call.Reply Keygen.Wire.Ask.Reply) (.inr x)
/-- **The adversary**, for party 2 corrupt. It starts a run in which party 0 deals and party 2 is the second signer, takes both honest
parties through rounds 0 and 1 and the dealer through round 2, reads the name and key of its link with the dealer, and tests the
first value in the dealer's bytes. -/
def probe : Prog (Keygen.Call G κ ⊕ Keygen.Wire.Ask G κ Yb) (Two Keygen.Call.Reply Keygen.Wire.Ask.Reply) Prop := do
  let give (i : Party) (bad : Msg G κ) := askWire (Yb := Yb) (.deliver 0 i (some bad) true fun _ => none)
  askWire (.start (.refl _))
  let _ ← give 0 hello₂
  let _ ← give 1 hello₂
  let _ ← give 0 hello₂
  let _ ← give 1 hello₂
  let y ← give 0 cts₂
  let l ← askWire (.link 0 0)
  pure (Small D nm F y l)
/-- It starts one run. -/
theorem probe_starts : (probe (κ := κ) D nm F).Calls (fun x => x matches .inr (.start _)) 1 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ =>
    ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩

/-! ## The game -/
theorem travel_plain {o : Option (Msg G κ)} (h : Keygen.Wire.bodyOf o = none) (sid : Str64) :
    Keygen.Wire.travel D nm sid o = pure (o.map .inl) := by
  rcases o with _ | _ | _ | _ <;> first | rfl | cases h
section Game
variable [Fintype Yb] [Nonempty Yb] (m : Mode G κ (Yb × Keygen.Wire.Link L') X RX)
/-- A step that sends broadcasts alone. -/
theorem deliver_plain {r : Keygen.Run G κ (Yb × Keygen.Wire.Link L')} {i bad honest} (xs) {x : Outbox G κ × PState G κ}
    (hs : (r.party i).stage ≤ 2)
    (e : runStep F c expandA m r i (fun _ => none) (inboxOf c r i bad honest) = pure (some x, r))
    (hb : ∀ j, Keygen.Wire.bodyOf (x.1 j) = none) :
    Keygen.Wire.deliver D nm Mac F c expandA m .byRecord r i bad honest xs =
      pure (some (Keygen.Wire.pairUp c i ((x.1 c).map .inl) ((x.1 (third i c)).map .inl)),
        r.after i (r.party i).stage (some x)) := by
  simp only [Keygen.Wire.deliver, Keygen.Wire.receive, if_pos hs, pure_bind, Option.elim, e, Keygen.Wire.send,
    travel_plain D nm (hb _), serve_pure, map_pure]
/-- A due body of round 2 for the corrupt party travels as bytes that the name and key of the link open. -/
theorem deliver_body {good} {r : Keygen.Run G κ (Yb × Keygen.Wire.Link L')} {i bad honest} (xs) (hi : i ≠ c) (ρ : Roles)
    (hs : (r.party i).stage = 2) {P : Keygen.Body G → Prop}
    (e : Under good (fun o => ∃ out st hd b, o.1 = some (out, st) ∧ out c = some (.body hd b) ∧ Keygen.Wire.Due ρ 2 i c b ∧
      st.stage = 3 ∧ P b) (runStep F c expandA m r i (fun _ => none) (inboxOf c r i bad honest))) :
    Under good (fun y => ∃ v x l b, y.1 = some v ∧ v c = some (.inr x) ∧ linkOf c y.2 i = some l ∧
      opened D nm F c ρ i l x = some b ∧ P b) (Keygen.Wire.deliver D nm Mac F c expandA m .byRecord r i bad honest xs) := by
  have t : third i c ≠ c := (by decide : ∀ i c : Party, i ≠ c → third i c ≠ c) i c hi
  simp only [Keygen.Wire.deliver, Keygen.Wire.receive, if_pos hs.le, pure_bind, Option.elim]
  refine e.bind ?_
  rintro ⟨_, r'⟩ ⟨out, st, hd, b, rfl, e₁, due, e₂, hP⟩
  obtain ⟨l, dec⟩ := D.reads _ _ _ _ _ due
  have nL : (D.enc b).length ≤ L' := l ▸ D.len_le ..
  refine Under.map _ ?_
  have me : (r'.after i 2 (some (out, st))).party i = st := update_self ..
  simp only [Keygen.Wire.send, e₁, Keygen.Wire.travel, Keygen.Wire.wrap, serve_map, serve_seq, serve_call, Keygen.Wire.linkHost,
    ite_self, Keygen.Wire.linkAt, if_neg t, map_pure, pure_bind, serve_pure, me, hs]
  refine (Under.all (P := fun _ => True) (fun _ => trivial) _).bind fun _ _ =>
    ⟨_, _, (st.sid, st.keys (third i c)), b, rfl, if_pos rfl, ?_, ?_, hP⟩
  · exact (if_pos ⟨hi, by rw [show _ = st from me, e₂]⟩).trans (by rw [show Keygen.Run.party _ i = st from me])
  · have n (p : Keygen.Wire.Pad L') := (Keygen.Wire.length_addPad nL p).trans l
    simp only [opened, List.take_left' (n _), List.drop_left' (n _), Keygen.Wire.addPad_addPad nL, dec]
variable {mode : ℕ → Mode G κ (Yb × Keygen.Wire.Link L') X RX}
theorem host_first {r : Keygen.Run G κ (Yb × Keygen.Wire.Link L')} {i n bad} (xs) (h : Broadcasts 2 (mode 0) r i n bad) (hn : n ≤ 1)
    (hi : i ≠ 2) : ∃ y, Keygen.Wire.host D nm Mac F 2 expandA mode (fun _ => .byRecord) (.inr (.deliver 0 i (some bad) true xs)) [r] =
      pure (y, [stepped 2 (mode 0) r i bad]) := by
  obtain ⟨e₁, e₂, out, st, e₃, e₄⟩ := h
  have live : ¬ (i = 2 ∨ (r.party i).done) := by
    rintro (a | a | a)
    exacts [hi a, by simp [e₂] at a, by omega]
  have := deliver_plain D nm Mac F 2 expandA (mode 0) (r := r) (i := i) (bad := some bad) (honest := true) (x := (out, st)) xs
    (by omega) (by rw [runStep_first _ _ _ _ _ _ _ _ (by omega), e₃]) fun j => by
      show Keygen.Wire.bodyOf (out j) = none
      rcases e : out j with _ | _ | _ | _
      exacts [rfl, rfl, rfl, absurd e (e₄ _ _ _)]
  exact ⟨_, by simp only [Keygen.Wire.host, List.getElem?_cons_zero, if_neg live, this, map_pure, stepped, e₃]; rfl⟩
/-- The adversary answers by the first value that completes that of a record under the honest pair's key. -/
theorem probe_under (hm : (mode 0).kem = .uniform) {good : (x : Keygen.Call G κ ⊕ X) → Two Keygen.Call.Reply RX x → Prop}
    {Ψ : Str32 → Prop} {Φ : KRec G → Prop}
    (hD : ∀ r ss s T, Under good (fun b => Ψ b.1) (Keygen.answer F 2 (mode 0) r 0 (.derive 2 ss s) T))
    (hS : ∀ r k s T, Ψ k → Under good (fun b => Φ b.1) (Keygen.answer F 2 (mode 0) r 0 (.seed 2 k s) T)) :
    Under good (fun b => ∃ v, Φ v ∧ ∃ e : Fq, (e = 0 ∨ e = 1) ∧ (b ↔ e - v.dealt 0 = 0 ∨ e - v.dealt 0 = 1))
      (Keygen.Wire.play D nm Mac F 2 expandA mode (fun _ => .byRecord) (probe D nm F)) := by
  refine .map _ ?_
  simp only [probe, askWire, serve_seq, serve_call, serve_pure]
  intro fresh coins key
  obtain ⟨b₀, b₁, b₂, b₃, e₁, e₂, e₃, e₄, ok⟩ := four (mode 0) fresh coins key
  obtain ⟨_, h₀⟩ := host_first D nm Mac F expandA (fun _ => none) b₀ (by omega) (by decide)
  obtain ⟨_, h₁⟩ := host_first D nm Mac F expandA (fun _ => none) b₁ (by omega) (by decide)
  obtain ⟨_, h₂⟩ := host_first D nm Mac F expandA (fun _ => none) b₂ le_rfl (by decide)
  obtain ⟨_, h₃⟩ := host_first D nm Mac F expandA (fun _ => none) b₃ le_rfl (by decide)
  show Under good _ (Keygen.Wire.host D nm Mac F 2 expandA mode _ _ [begun fresh coins key] >>= _)
  simp only [h₀, h₁, h₂, h₃, pure_bind]
  clear b₀ b₁ b₂ b₃ h₀ h₁ h₂ h₃
  generalize stepped 2 (mode 0) (stepped 2 (mode 0) (stepped 2 (mode 0) _ 1 hello₂) 0 hello₂) 1 hello₂ = r at *
  have live : ¬ ((0 : Party) = 2 ∨ (r.party 0).done) := by
    rintro (a | a | a)
    exacts [by simp at a, by simp [e₂] at a, by omega]
  simp only [Keygen.Wire.host, List.getElem?_cons_zero, if_neg live]
  rw [bind_map_left]
  refine (deliver_body D nm Mac F 2 expandA (mode 0) _ (by decide) (.refl _) e₁
    (P := fun b => ∃ xA xB v lv, Φ v ∧ b = .dealt (dealtTwo xA xB v.dealt) lv) ?_).bind ?_
  · refine (dealer_step F 2 expandA (mode 0) r 0 _ _ hm (by decide) e₁ e₃ (by rw [PState.role, e₃, e₄]; rfl) (by rw [e₄]; rfl) ok
      (hD r) (hS r)).mono ?_
    rintro o ⟨-, out, sid, k, so, -, ⟨xA, xB, v, lv, g, hv, fit, -, e⟩, e'⟩
    rw [e₄] at e
    exact ⟨out, _, _, _, e', e, ⟨rfl, by rintro _ ⟨⟩; exact fit⟩, rfl, xA, xB, v, lv, hv, rfl⟩
  rintro ⟨_, r'⟩ ⟨y, x, l, _, rfl, a₁, a₂, a₃, xA, xB, v, lv, hv, rfl⟩
  refine ⟨v, hv, if digitAt xA 0 + digitAt xB 0 = ((1 : ℕ) : ZMod 3) then 1 else 0, by split <;> simp,
    ⟨?_, fun t => ⟨y, x, l, _, lv, rfl, a₁, a₂, a₃, t⟩⟩⟩
  rintro ⟨_, _, _, o, lv', ⟨⟩, c₁, c₂, c₃, t⟩
  obtain rfl := Sum.inr.inj (Option.some.inj (a₁.symm.trans c₁))
  obtain rfl := Option.some.inj (a₂.symm.trans c₂)
  obtain ⟨⟩ := a₃.symm.trans c₃
  exact t
end Game

/-! ## The controls -/
theorem near_one {a x : ℝ} (h : 1 - (1000 * (20 * 1) : ℕ) * a ≤ x + 20 * (1 : ℕ) / 2 ^ 307) (ha : a ≤ 3 / 8380417) :
    99 / 100 ≤ x := by
  have : (20 : ℝ) * (1 : ℕ) / 2 ^ 307 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc (20 : ℝ) * (1 : ℕ) * 1000 ≤ 2 ^ 15 := by norm_num
      _ ≤ 1 * 2 ^ 307 := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  push_cast at h this ⊢
  linarith
variable {L : ℕ} (ι : (Fin 11 → Fq) ≃ G.E) (K : PairKey → Bytes × ℕ → Fin 256)
/-- **The term under the pair keys sees a weak function on the byte game.** For a function that is weak on the stream of the dealt
values, the one-key term of the solver under the pair keys is at least 99/100 for the adversary `probe`, which starts one run. -/
theorem pair_caught (hK : WeakDealt K) : let prf := joint L K (design L' ι K)
    99 / 100 ≤ oneKey K 2 (toKmac ι · (Keygen.Wire.toPrfPair (κ := κ) D nm Mac prf 2 expandA (probe D nm prf))) := by
  intro prf
  have game (Φ : KRec G → Prop) : Under (atRuns fun v : Both L L' × KRec G => Φ v.2) _
      (Keygen.Wire.toPrfPair (κ := κ) D nm Mac prf 2 expandA (probe D nm prf)) :=
    Under.solver (probe_under D nm Mac prf expandA (Ψ := fun _ => True) (Φ := Φ) rfl (fun _ _ _ _ => .all (fun _ => trivial) _)
      fun _ _ _ _ _ => by exact fun v g => g rfl) fun _ => rfl
  have t := tells prf (Φ := fun v => v.2.dealt 0 = 0) (fun k s => hK k s) (by norm_num) dealt_rare
    ((game fun v => v.dealt 0 = 0).mono fun b ⟨v, hv, e, he, h⟩ => h.2 (by rwa [hv, sub_zero]))
    ((game fun v => v.dealt 0 ∉ ({-1, 0, 1} : Finset Fq)).mono fun b ⟨v, hv, e, he, h⟩ hb => hv (small_of he (h.1 hb)))
    (pair_runs D nm Mac prf 2 expandA (probe_starts D nm prf))
  exact near_one ((t.trans (le_abs_self _)).trans
    (perRun' G κ L L' ι D nm Mac K 2 expandA (probe D nm prf) 1 (probe_starts D nm prf)).2) le_rfl
/-- **The term under the shared secret sees a weak function on the byte game.** For a function that is weak on the stream of the pair
key, the one-key term of the solver under the shared secret is at least 99/100 for the same adversary. -/
theorem shared_caught (hK : WeakPair K) : let prf := joint L K (design L' ι K)
    99 / 100 ≤ oneKey K 1 (toKmac ι · (Keygen.Wire.toPrfShared (κ := κ) D nm Mac prf 2 expandA (probe D nm prf))) := by
  intro prf
  have game (Ψ : Str32 → Prop) : Under (atRuns fun v : Both L L' × KRec G => Ψ v.2.pair) _
      (Keygen.Wire.toPrfShared (κ := κ) D nm Mac prf 2 expandA (probe D nm prf)) :=
    Under.solver (probe_under D nm Mac prf expandA (Ψ := Ψ) (Φ := fun v => ∃ k s, Ψ k ∧ v.dealt 0 = firstDealt K k s) rfl
      (fun _ _ _ _ => by exact fun v g => g rfl) fun _ k s _ h => by exact ⟨k, s, h, rfl⟩) fun _ => rfl
  have t := tells prf (Φ := fun v => v.2.pair = 0) (fun k s => hK.zero ι k s) (by positivity) pair_rare
    ((game (· = 0)).mono fun b ⟨v, ⟨k, s, hk, hv⟩, e, he, h⟩ => h.2 (by rwa [hv, hk, hK.2.1, sub_zero]))
    ((game (· ≠ 0)).mono fun b ⟨v, ⟨k, s, hk, hv⟩, e, he, h⟩ hb => hK.2.2 k hk s (hv ▸ small_of he (h.1 hb)))
    (shared_runs D nm Mac prf 2 expandA (probe_starts D nm prf))
  refine near_one ((t.trans (le_abs_self _)).trans
    (perRun' G κ L L' ι D nm Mac K 2 expandA (probe D nm prf) 1 (probe_starts D nm prf)).1) ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc (1 : ℝ) * 8380417 ≤ 3 * 2 ^ 23 := by norm_num
    _ ≤ 3 * 2 ^ 256 := by gcongr <;> norm_num
end Nunatak.Whole.Bytes.Kmac.Witness
