import Cost.Proof.StepPick
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.VaultFall
/-! # The certificate of the vault -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
variable {G : Setup} (k : Kit G) (ideal : Bool) {E : Library} {β π : ℕ} {δ : ℝ≥0∞} {φ : Fees} {B : ℕ} {w : Val}

theorem evPart (c : Code) (u : Val) (n : ℕ) (h : run E c w = pure (u, n) := by rfl) : Ev E w () (fun _ x => x = u) c n := ⟨_, _, h, rfl, le_rfl⟩
def vaultCodes : List Code := [.num 0, sendCode 0 (.pair (.num 4) (.num 0)), sendCode 0 (.pair (.num 5) (.num 0)), sendCode 0 .snd,
  sendCode 0 .snd, (step_made k ideal).code, (stop_made k ideal).code, (audit_made k ideal).code, sendCode 1 (.comp .snd .snd), (fall_made k ideal).code]
abbrev vaultAns : Code := Cost.pick (.comp .fst .snd) [sendCode 0 (.comp .snd .snd), sendCode 1 (.comp .snd .snd)] 0
variable [L : Lends E G k β π]
include L in
theorem vault_ans {x : Vault G} (o : Linking.Vault.isOra x) (h : vaultCall β x w) : Cost.Ex E δ (lowPort G β φ B ideal) w (x.answer ideal)
    (vaultReply B x) vaultAns ((vaultPort β (vaultPrices.at π φ) B).fee x - 2) := by
  have := L.large
  cases x <;> try cases o
  case ora z =>
    refine exLe (Ex.pick (k := 0) (m := 3) (congrArg (fun u => Prog.ret (u, 3)) h.2.1) rfl (exBare (x := .move (.online (.ora z))) 0
      (big β + 2) (evPart _ w.snd.snd 3) ?_)) (by
        norm_num [vaultPort, beneathPort, port, moveFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices, big]; omega)
    rintro _ rfl
    have := h.2.2.2.2
    exact ⟨⟨h.2.2, nofun⟩, h.2.2.1, by
      rw [size_split (.inr (by rw [h.2.2.2.1]; cases z <;> exact Val.noConfusion)), h.2.2.1]; simp only [Val.size, Nat.size_zero]; omega⟩
  case sec y _ =>
    cases y <;> try cases o
    rename_i f _
    refine exLe (Ex.pick (k := 1) (m := 3) (congrArg (fun u => Prog.ret (u, 3)) h.2.1) rfl (exSec (2 ^ 14 + 2) (evPart _ w.snd.snd 3) ?_))
      (by norm_num [vaultPort, port, secFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega)
    rintro _ rfl
    have := h.2.2.2.2
    exact ⟨h.2.2, by
      rw [size_split (.inr (by rw [h.2.2.2.1]; cases f <;> exact Val.noConfusion)), h.2.2.1]; simp only [Val.size, Nat.size_zero]; omega⟩
theorem vault_picked {α : Type} {p : Low G α} {r c n} (i : ℕ) (h : Cost.Ex E δ (lowPort G β φ B ideal) w p r c n)
    (e : (vaultCodes k ideal)[i]? = some c) (ht : w.fst = num i) (hi : i < 16 := by decide) :
    Cost.Ex E δ (lowPort G β φ B ideal) w p r (Cost.pick .fst (vaultCodes k ideal) 0) (n + 400) :=
  exLe (Ex.pick (m := 1) (congrArg (fun u => Prog.ret (u, 1)) ht) e h) (by
    have := Nat.size_le.2 (show i < 2 ^ 4 from hi)
    have := Nat.mul_le_mul (show i + 1 ≤ 16 from hi) (show 1 + 3 * i.size + 6 ≤ 19 by omega); omega)
theorem vault_host {x : Vault G} (o : ¬ Linking.Vault.isOra x) (h : vaultCall β x w) : Cost.Ex E δ (lowPort G β φ B ideal) w (x.answer ideal)
    (vaultReply B x) (Cost.pick .fst (vaultCodes k ideal) 0) ((vaultPort β (vaultPrices.at π φ) B).fee x - 16) := by
  have := L.large
  have M : moved π φ + 400 ≤ (vaultPrices.at π φ).move - 16 := by norm_num [moved, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega
  cases x with
  | ora => exact absurd rfl o
  | count =>
    exact exLe (vault_picked k ideal 1 ⟨(exBare (x := .move .look) 4 8 ((evTag 4).two evEnd) (by
      rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨⟨rfl, nofun⟩, rfl, by decide⟩)).out.left _ fun _ _ _ => id⟩ rfl (h ▸ rfl)) (by
      norm_num [vaultPort, beneathPort, port, moveFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices, size_lit]; omega)
  | look =>
    exact exLe (vault_picked k ideal 2 ⟨(exBare (x := .move (.online .look)) 5 8 ((evTag 5).two evEnd) (by
      rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨⟨rfl, nofun⟩, rfl, by decide⟩)).out.left _ fun _ _ _ => id⟩ rfl (h ▸ rfl)) (by
      norm_num [vaultPort, beneathPort, port, moveFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices, size_lit]; omega)
  | start j t =>
    refine exLe (vault_picked k ideal 3 (exBare (x := .move (.start j t)) 1 (β + 2 ^ 18) (evPart _ w.snd 1) ?_) rfl h.1) (by
      norm_num [vaultPort, beneathPort, port, moveFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega)
    rintro _ rfl
    obtain ⟨a, e, p⟩ := h.2
    have := p.1.2; have := seat_size j
    exact ⟨⟨h.2, nofun⟩, e ▸ rfl, by rw [e]; norm_num [tuple, Val.size]; omega⟩
  | sign c ts m =>
    refine exLe (vault_picked k ideal 4 (exBare (x := .move (.online (.sign c ts m))) 7 (17 * β + 400) (evPart _ w.snd 1) ?_) rfl h.1) (by
      norm_num [vaultPort, beneathPort, port, moveFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega)
    rintro _ rfl
    obtain ⟨a, b, d, e, p, q, r⟩ := h.2
    have := p.2; have := q.2; have := r.2
    exact ⟨⟨h.2, nofun⟩, e ▸ rfl, by rw [e]; norm_num [tuple, Val.size, size_lit]; omega⟩
  | step l r p => exact exLe (vault_picked k ideal 5 ((step_made k ideal).spec E β π δ φ B l r p w h) rfl (let ⟨_, _, _, e, _⟩ := h; e ▸ rfl)) M
  | abort l => exact exLe (vault_picked k ideal 6 ((stop_made k ideal).spec E β π δ φ B l w h) rfl h.1) M
  | audit l b =>
    exact exLe (vault_picked k ideal 7 ((audit_made k ideal).spec E β π δ φ B l b w h) rfl h.1)
      (by norm_num [vaultPort, port, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega)
  | fall j S F L =>
    exact exLe (vault_picked k ideal 9 ((fall_made k ideal).spec E β π δ φ B j S F L w h) rfl (let ⟨_, _, e, _⟩ := h; e ▸ rfl)) (by
      norm_num [fallen, vaultPort, port, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; ring_nf; omega)
  | sec y free =>
    have o' : ¬ Linking.Sec.isOra y := by cases y <;> exact o
    have K (s : ℕ) (l : w.snd.snd.size ≤ s) := vault_picked k ideal (E := E) (δ := δ) (φ := φ) (B := B) 8
      (exSec (x := y) s (evPart (.comp .snd .snd) w.snd.snd 3) fun _ e => by rw [e]; exact ⟨h.2.2, l⟩) rfl (h.1.trans (by rw [if_neg o']))
    cases y <;> first | exact absurd rfl o | cases free
    case sec.refused.refl =>
      obtain ⟨_, _, e, p, q⟩ := h.2.2
      exact exLe (K 5000 (by have := p.2; have := q.2; rw [e]; norm_num [tuple, Val.size, size_lit]; omega))
        (by norm_num [vaultPort, port, secFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega)
    all_goals
      refine exLe (K _ (sec_size h.2.2 rfl)) ?_
      norm_num [vaultPort, port, secFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices, big]; omega
theorem fee_ge (π : ℕ) (φ : Fees) (β B : ℕ) (x : Vault G) : 16 ≤ (vaultPort β (vaultPrices.at π φ) B).fee x := by
  cases x with
  | sec y free =>
    cases y <;> cases free
    all_goals norm_num [vaultPort, port, secFee, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega
  | fall => norm_num [vaultPort, port, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; ring_nf; omega
  | _ => norm_num [vaultPort, port, Counted.Programs.Prices4.at, Counted.Programs.Price.at, vaultPrices]; omega
omit L in
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.vaultCert : VaultCert k ideal := by
  refine ⟨⟨.pair .id (.num 0), .comp vaultAns .fst, .comp (.pair .snd (.num 0)) (.pair .id (.comp (Cost.pick .fst (vaultCodes k ideal) 0) .fst)),
    .fst⟩, ?_, fun E β π L δ _ φ _ u _ α r B => ⟨fun _ => any, fun i w h => .ret ⟨h, 0, trivial, by norm_num⟩, ?_, ?_, ?_⟩⟩
  · simp only [Reduction.size, vaultCodes]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · rintro x v s t _ o ⟨_, ⟨⟩, h, -⟩ -
    have K : Cost.Ex E 0 (atop E (beneathPort β φ B ideal)) v _ _ _ _ := ⟨Sim.atop (vault_ans k ideal o h).out⟩
    refine (K.after (v := pair v t) (c' := .fst) rfl).out.left _ fun _ _ _ p => ⟨p.1, rfl, p.2.trans ?_⟩
    have := fee_ge π φ β B x
    omega
  · rintro x v s t _ o ⟨_, ⟨⟩, h, -⟩ -
    have K : Cost.Ex E δ (atop E (beneathPort β φ B ideal)) v _ _ _ _ := ⟨Sim.atop (vault_host k ideal o h).out⟩
    refine (exMap (g := (·, s)) (r' := Cost.both (vaultReply B x) any) (K.after (v := pair v t) (c' := .fst) rfl) fun z =>
      evBoth (ev_snd z.ok) ⟨_, _, rfl, trivial, le_rfl⟩).out.mono fun _ _ _ p => ⟨p.1.1, 0, trivial, ?_⟩
    have := fee_ge π φ β B x
    have := p.2; simp only [Nat.size_zero] at this; omega
  · exact fun a w s t _ h _ => .ret ⟨h, by simp only; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Safe
