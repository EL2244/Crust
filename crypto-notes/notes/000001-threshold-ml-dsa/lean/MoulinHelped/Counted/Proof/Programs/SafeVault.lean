import Cost.Proof.StepPick
import MoulinHelped.Counted.Proof.Programs.SafePrices
import MoulinHelped.Counted.Proof.Programs.SafeStop
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs.Safe
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (ideal : Bool) {E : Library} {β π : ℕ} {δ : ℝ≥0∞} {φ : Fees} {w : Val}

theorem evPart (c : Code) (u : Val) (n : ℕ) (h : run E c w = pure (u, n) := by rfl) : Ev E w () (fun _ x => x = u) c n := ⟨_, _, h, rfl, le_rfl⟩
def vaultCodes : List Code := [.num 0, sendCode 0 (.pair (.num 4) (.num 0)), sendCode 0 (.pair (.num 5) (.num 0)), sendCode 0 .snd,
  sendCode 0 .snd, (step_made k ideal).code, (stop_made k ideal).code, (audit_made k ideal).code, sendCode 1 (.comp .snd .snd),
  (opens_made k ideal).code, sendCode 0 .snd, .comp (repad_made k ideal).code (.pair (placeCode 1) (placeCode 2))]
abbrev vaultAns : Code := Cost.pick (.comp .fst .snd) [sendCode 0 (.comp .snd .snd), sendCode 1 (.comp .snd .snd)] 0
theorem charges (π : ℕ) (φ : Fees) : let ψ := vaultPrices.vault π φ
    178800001000000 + 368700 * π + φ.move + 319 * φ.show + 38760 * φ.sec ≤ ψ.move ∧ 2 ^ 44 + 2 ^ 12 * π + 2 * φ.move + 512 * φ.sec ≤ ψ.move ∧
    ψ.show = 69100001000 + 192 * π + 64 * φ.show ∧ ψ.sec = 5240000000 + 7 * π + φ.sec ∧ ψ.ora = 2 ^ 29 + 2 ^ 17 + 16 * π + φ.ora :=
  ⟨le_trans (by simp [Price.at, vaultPrices]) (le_max_left (vaultPrices.move.at π φ) _),
    le_trans (by simp [Price.at, twoShort]) (le_max_right _ (twoShort.at π φ)), by simp [Prices4.vault, Prices4.at, Price.at, vaultPrices],
    by simp [Prices4.vault, Prices4.at, Price.at, vaultPrices], by simp [Prices4.vault, Prices4.at, Price.at, vaultPrices]⟩
variable [L : Lends E G k β π]
include L in
theorem vault_ans {x : Vault G} (o : Linking.Vault.isOra x) (h : vaultCall β x w) : Cost.Ex E δ (lowPort G β φ ideal) w (x.answer ideal)
    (vaultReply x) vaultAns ((vaultPort β (vaultPrices.vault π φ)).fee x - 2) := by
  have := L.large
  cases x <;> try cases o
  case ora z =>
    refine exLe (Ex.pick (k := 0) (m := 3) (congrArg (fun u => Prog.ret (u, 3)) h.2.1) rfl (exBare (x := .move (.online (.ora z))) 0
      (big β + 2) (evPart _ w.snd.snd 3) ?_)) (by
        norm_num [vaultPort, beneathPort, port, moveFee, Prices4.vault, Prices4.at, Price.at, vaultPrices, twoShort, big]; omega)
    rintro _ rfl
    have := h.2.2.2.2
    exact ⟨⟨h.2.2, nofun⟩, h.2.2.1, by
      rw [size_split (.inr (by rw [h.2.2.2.1]; cases z <;> exact Val.noConfusion)), h.2.2.1]; simp only [Val.size, Nat.size_zero]; omega⟩
  case sec y _ =>
    cases y <;> try cases o
    rename_i f _
    refine exLe (Ex.pick (k := 1) (m := 3) (congrArg (fun u => Prog.ret (u, 3)) h.2.1) rfl (exSec (2 ^ 14 + 2) (evPart _ w.snd.snd 3) ?_))
      (by norm_num [vaultPort, port, secFee, Prices4.vault, Prices4.at, Price.at, vaultPrices, twoShort]; omega)
    rintro _ rfl
    have := h.2.2.2.2
    exact ⟨h.2.2, by
      rw [size_split (.inr (by rw [h.2.2.2.1]; cases f <;> exact Val.noConfusion)), h.2.2.1]; simp only [Val.size, Nat.size_zero]; omega⟩
theorem vault_picked {α : Type} {p : Low G α} {r c n} (i : ℕ) (h : Cost.Ex E δ (lowPort G β φ ideal) w p r c n)
    (e : (vaultCodes k ideal)[i]? = some c) (ht : w.fst = num i) (hi : i < 16 := by decide) :
    Cost.Ex E δ (lowPort G β φ ideal) w p r (Cost.pick .fst (vaultCodes k ideal) 0) (n + 400) :=
  exLe (Ex.pick (m := 1) (congrArg (fun u => Prog.ret (u, 1)) ht) e h) (by
    have := Nat.size_le.2 (show i < 2 ^ 4 from hi)
    have := Nat.mul_le_mul (show i + 1 ≤ 16 from hi) (show 1 + 3 * i.size + 6 ≤ 19 by omega); omega)
theorem vault_host {x : Vault G} (o : ¬ Linking.Vault.isOra x) (h : vaultCall β x w) : Cost.Ex E δ (lowPort G β φ ideal) w (x.answer ideal)
    (vaultReply x) (Cost.pick .fst (vaultCodes k ideal) 0) ((vaultPort β (vaultPrices.vault π φ)).fee x - 16) := by
  have lg := L.large
  obtain ⟨A, B, C, D, F⟩ := charges π φ
  generalize vaultPrices.vault π φ = ψ at *
  have M : moved π φ + 2 ^ 11 ≤ ψ.move - 16 := by simp only [moved]; omega
  cases x with
  | ora => exact absurd rfl o
  | count =>
    exact exLe (vault_picked k ideal 1 ⟨(exBare (x := .move .look) 4 8 ((evTag 4).two evEnd) (by
      rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨⟨rfl, nofun⟩, rfl, by decide⟩)).out.left _ fun _ _ _ => id⟩ rfl (h ▸ rfl)) (by
      norm_num [vaultPort, beneathPort, port, moveFee, size_lit]; omega)
  | look =>
    exact exLe (vault_picked k ideal 2 ⟨(exBare (x := .move (.online .look)) 5 8 ((evTag 5).two evEnd) (by
      rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact ⟨⟨rfl, nofun⟩, rfl, by decide⟩)).out.left _ fun _ _ _ => id⟩ rfl (h ▸ rfl)) (by
      norm_num [vaultPort, beneathPort, port, moveFee, size_lit]; omega)
  | start j t =>
    refine exLe (vault_picked k ideal 3 (exBare (x := .move (.start j t)) 1 (β + 2 ^ 18) (evPart _ w.snd 1) ?_) rfl h.1) (by
      simp only [vaultPort, beneathPort, port, moveFee]; clear * - A lg; omega)
    rintro _ rfl
    obtain ⟨a, e, p⟩ := h.2
    have := p.1.2; have := seat_size j
    exact ⟨⟨h.2, nofun⟩, e ▸ rfl, by rw [e]; norm_num [tuple, Val.size]; omega⟩
  | sign c ts m =>
    refine exLe (vault_picked k ideal 4 (exBare (x := .move (.online (.sign c ts m))) 7 (17 * β + 400) (evPart _ w.snd 1) ?_) rfl h.1) (by
      simp only [vaultPort, beneathPort, port, moveFee]; clear * - A lg; omega)
    rintro _ rfl
    obtain ⟨a, b, d, e, p, q, r⟩ := h.2
    have := p.2; have := q.2; have := r.2
    exact ⟨⟨h.2, nofun⟩, e ▸ rfl, by rw [e]; norm_num [tuple, Val.size, size_lit]; omega⟩
  | step l r p => exact exLe (vault_picked k ideal 5 ((step_made k ideal).spec E β π δ φ l r p w h) rfl (let ⟨_, _, _, _, e, _⟩ := h; e ▸ rfl)) (by
      simp only [vaultPort, port, stepped] at M ⊢; split_ifs <;> omega)
  | abort l => exact exLe (vault_picked k ideal 6 ((stop_made k ideal).spec E β π δ φ l w h) rfl h.1) (le_trans (by omega) M)
  | peek c r =>
    refine exLe (vault_picked k ideal 10 (exBare (x := .move (.online (.peek c r))) 30 (2 ^ 42 + 2 * β) (evPart _ w.snd 1) ?_) rfl h.1) (by
      simp only [vaultPort, beneathPort, port, moveFee]; omega)
    rintro _ rfl
    obtain ⟨a, b, e, p, q⟩ := h.2
    have := p.2; have := common_size q
    exact ⟨⟨h.2, nofun⟩, e ▸ rfl, by rw [e]; norm_num [tuple, Val.size, size_lit]; omega⟩
  | owed l =>
    obtain ⟨a, b, rfl, p, q⟩ := h
    exact exLe (vault_picked k ideal 11 (((repad_made k ideal).spec E β π δ φ l a b p q).after (c' := .pair (placeCode 1) (placeCode 2)) rfl) rfl rfl)
      (by norm_num [vaultPort, port]; omega)
  | audit l b =>
    exact exLe (vault_picked k ideal 7 ((audit_made k ideal).spec E β π δ φ l b w h) rfl h.1)
      (by norm_num [vaultPort, port]; omega)
  | fastSign l c ts m =>
    exact exLe (vault_picked k ideal 9 ((opens_made k ideal).spec E β π δ φ l c ts m w h) rfl (let ⟨_, _, e, _⟩ := h; e ▸ rfl))
      (by norm_num [vaultPort, port]; omega)
  | sec y free =>
    have o' : ¬ Linking.Sec.isOra y := by cases y <;> exact o
    have K (s : ℕ) (l : w.snd.snd.size ≤ s) := vault_picked k ideal (E := E) (δ := δ) (φ := φ) 8
      (exSec (x := y) s (evPart (.comp .snd .snd) w.snd.snd 3) fun _ e => by rw [e]; exact ⟨h.2.2, l⟩) rfl (h.1.trans (by rw [if_neg o']))
    cases y <;> first | exact absurd rfl o | cases free
    case sec.refused.refl =>
      obtain ⟨_, _, e, p, q⟩ := h.2.2
      exact exLe (K 5000 (by have := p.2; have := q.2; rw [e]; norm_num [tuple, Val.size, size_lit]; omega))
        (by norm_num [vaultPort, port, secFee]; omega)
    all_goals
      refine exLe (K _ (sec_size h.2.2 rfl)) ?_
      simp only [vaultPort, port, secFee, big, F]; clear * - lg; omega
theorem fee_ge (π : ℕ) (φ : Fees) (β : ℕ) (x : Vault G) : 16 ≤ (vaultPort β (vaultPrices.vault π φ)).fee x := by
  obtain ⟨A, B, C, D, F⟩ := charges π φ
  generalize vaultPrices.vault π φ = ψ at *
  cases x with
  | sec y free =>
    cases y <;> cases free
    all_goals norm_num [vaultPort, port, secFee]; omega
  | step l => simp only [vaultPort, port]; split_ifs <;> omega
  | peek => simp only [vaultPort, port]; omega
  | _ => norm_num [vaultPort, port]; omega
omit L in
theorem vault_cert : VaultCert k ideal (2 ^ 20) vaultPrices := by
  refine ⟨⟨.pair .id (.num 0), .comp vaultAns .fst, .comp (.pair .snd (.num 0)) (.pair .id (.comp (Cost.pick .fst (vaultCodes k ideal) 0) .fst)),
    .fst⟩, ?_, fun E β π L δ _ φ _ u _ α r => ⟨fun _ => any, fun i w h => .ret ⟨h, 0, trivial, by norm_num⟩, ?_, ?_, ?_⟩⟩
  · simp only [Reduction.size, vaultCodes]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · rintro x v s t _ o ⟨_, ⟨⟩, h, -⟩ -
    have K : Cost.Ex E 0 (atop E (beneathPort β φ ideal)) v _ _ _ _ := ⟨Sim.atop (vault_ans k ideal o h).out⟩
    refine (K.after (v := pair v t) (c' := .fst) rfl).out.left _ fun _ _ _ p => ⟨p.1, rfl, p.2.trans ?_⟩
    have := fee_ge π φ β x
    omega
  · rintro x v s t _ o ⟨_, ⟨⟩, h, -⟩ -
    have K : Cost.Ex E δ (atop E (beneathPort β φ ideal)) v _ _ _ _ := ⟨Sim.atop (vault_host k ideal o h).out⟩
    refine (exMap (g := (·, s)) (r' := Cost.both (vaultReply x) any) (K.after (v := pair v t) (c' := .fst) rfl) fun z =>
      evBoth (ev_snd z.ok) ⟨_, _, rfl, trivial, le_rfl⟩).out.mono fun _ _ _ p => ⟨p.1.1, 0, trivial, ?_⟩
    have := fee_ge π φ β x
    have := p.2; simp only [Nat.size_zero] at this; omega
  · exact fun a w s t _ h _ => .ret ⟨h, by simp only; omega⟩
end MoulinHelped.Counted.Programs.Safe
