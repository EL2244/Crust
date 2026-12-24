import MoulinTables.Witness.Engine.Honest.Point
import MoulinTables.Witness.Engine.Honest.Mirror
import MoulinTables.Witness.Engine.Honest.Closing
import MoulinTables.Witness.Shares
import MoulinTables.Witness.Key
import MoulinCores.Witness.Engine.Honest.Claims

/-! # An honest run on the functionality can sign -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores (Valid commitment)
open MoulinCores.Run.Honest (Meet host answered mem_aside hash_full mem_unif)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {N : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}

theorem law_full (z : Wire.Table F.R) : g z ∈ z.law.support := by
  rcases z with (_ | _) | (_ | _ | _) | _ | _ <;> (rw [Table.law]; exact mem_unif _)
/-- A signature under fixed functions beside the engine is a possible result beside random oracles. -/
theorem mem_signingOn {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)}
    {P : F.Player ∅ C' Z β B (Option Sig)} {key υ msg u} (hk : key ∈ (ideal Stock.key).support) {r σ}
    (hr : r ∈ (lawWith (stepOn N H g E h key υ) P ({}, u)).support) (e : r.1 = some σ) (hv : Valid H key.pub.pk msg σ)
    (hs : msg ∈ r.2.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith h (signingOn N E P msg) u).support := by
  have eq {α : Type} (m : F.Code Q A α) : (m.via (answered g)).via (answered (V' := fun _ => Out) H) = plainOn H g m := by
    rw [via_via, plainOn]; congr 1; funext x
    rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (g := g) law_full _ ?_
  rw [← lawWith_via, eq, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨υ, mem_unif _, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, via_accepts', Frame.hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)
/-- From a fixed function for the engine's hash to the random oracle. -/
theorem pos_of_host {G : Setting} [G.Chosen] {X : G.Profile} {M} {hash} {m : Prog G.Both (Both.Ans G) Prop} {t f}
    (h : (True, f) ∈ (lawWith (host X M hash) m ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩).support) : 0 < (func X M).Pr m := by
  set f₀ : G.Func := ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩
  let k : (c : G.Both) → _ → Prog _ (Hash.Ans _) (Both.Ans _ c × _) := fun | .inl c => user X c | .inr c => adversary M c
  have two : (True, f) ∈ (lazy (Setting.Hash.law _) (m.serve k f₀) fun _ => none).support := by
    refine MoulinCores.Witness.lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [MoulinCores.Wire.Witness.Run.fixed_serve]
    convert h using 3
    funext x s
    cases x <;> rfl
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨u, hu, eu⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_bind_iff ..).2 ⟨(f₀, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨u, ?_, congrArg Prod.fst eu⟩⟩
  have : (func X M).answer = under G.oracle.answer k := by
    funext x s; cases x <;> rfl
  rw [this]; exact hu
theorem exists_key : ∃ key ∈ (ideal Stock.key).support, size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2 := by
  obtain ⟨s, hs, ht⟩ : ∃ s ∈ Stock.key.support, KeyTest s := by
    by_contra! z
    have := MoulinTables.Witness.keysPass
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 z, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  refine ⟨(0, s), ?_, (Stock.key_short hs).1, (Stock.key_short hs).2, ht⟩
  simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_unif _, s, hs, rfl⟩

theorem signsOnRuns (good : ProgramGood) (out : ValuesOut) (law : LawTouch) (cl : Closes) : SignsOnRuns := by
  intro p F C' X k N r ε S d msg J most s₁ s₂ hS cS hN rk hr hT
  obtain ⟨key, hkey, h1, h2, ht⟩ := exists_key
  let H : Bytes → Out := fun _ => MoulinTables.Witness.answer
  obtain ⟨only, g, n, w, hn, hw, e, he, σ, eσ, hv, hs⟩ := cl p F.R C'.1 S N r ε H key msg J.profile J.rings C'.2 J.frame.panels hS cS hN rk hr hT h1 h2 ht
    MoulinTables.Witness.answer_admitted.2
  let a : F.Index := ⟨0, most⟩
  obtain ⟨t, υ, vn, vk, vc, keys, sh⟩ := exists_streams (C' := C') law J.frame key a (g (.coinKeys 0)) (g (.kitKeys 0)) hn hw
  let rid : F.Dg := (Fintype.equivFin F.Dg).symm ⟨0, Fintype.card_pos⟩
  have nm : F.name rid a = 0 := by simp [Frame.name, rid, a]
  let hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z := fun | .name _ => rid | z => (Setting.Hash.law _ z).support_nonempty.some
  suffices m : Meet false (lawWith (step X N H g key (fun _ => υ) hash) (coordinator X N r S d msg) ({}, start fun _ => t))
      fun x => x.1 = some σ ∧ msg ∈ x.2.1.desk.book.signed by
    obtain ⟨x, hx, e₁, e₂⟩ := m
    exact pos_of_host (mem_signingOn hkey hx e₁ hv e₂)
  refine (meet_prepare good J.frame J.rules ht d _ (a := a) rfl).seq fun ⟨k', s, f⟩ ⟨nn, ek, salt, h, named, en, fair, str, sf, desk, mine⟩ => ?_
  dsimp only at ek en str sf desk mine ⊢
  obtain rfl : nn = 0 := en.trans nm
  subst ek
  have desk' : s.desk = { book := filled 0 p key.pub } := desk.trans (by rw [show F.name _ a = 0 from nm]; rfl)
  obtain ⟨e', he', a₁, a₂⟩ := mirrors p F C' N ε H g _ _ _ _ _ _ _ (F.runPorts ∅ C') (host X.profile matching hash) key (fun _ => υ) s f w.2 _ J.profile J.rings
    desk' (sf.trans sh.symm) (fun j hj => by
      rw [mine j hj]
      exact holds out J.frame fair rfl nm ⟨s₁, s₂⟩ (fun U u => by
        rw [str, show Setting.pick (G := F.setting ∅ C') t (withRounds _ υ) U = _ from if_neg u]; exact ⟨rfl, rfl, rfl⟩) (str ▸ vn) (str ▸ vk) (str ▸ vc)
        (str ▸ keys)) only e (desk' ▸ he)
  exact ⟨e', he', a₁.trans eσ, a₂ ▸ hs⟩

end MoulinTables.Run.Honest
