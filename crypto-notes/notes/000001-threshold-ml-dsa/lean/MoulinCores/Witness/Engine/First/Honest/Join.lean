import MoulinCores.Witness.Engine.TagsBeside
import MoulinCores.Witness.Engine.First.Honest.Plan
import MoulinCores.Witness.Engine.First.Row
import MoulinCores.Witness.Signs

/-! # From the two parts of the honest run to a signature beside random oracles -/
noncomputable section
namespace MoulinCores.Run.First.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First MoulinCores.Witness
open Run.Honest (host start answered mem_aside mem_unif hash_full)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts}
  {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key}

theorem law_full {R : Wire.Rings p} (T : (z : Wire.First.Table R) → z.Val) (z) : T z ∈ (Wire.First.Table.law z).support := by
  rcases z with (_ | _) | (_ | _ | _ | _) | (_ | _ | _) | _ | _ | _ | _ <;> (rw [Wire.First.Table.law]; exact mem_unif _)
theorem plain_eq {α : Type} (m : Code F (F.setting ∅ C').Both (Both.Ans _) α) :
    (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plain H T m := by
  rw [via_via, plain]; congr 1; funext x
  rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
theorem plain_bind' {α β : Type} (m : Code F (F.setting ∅ C').Both (Both.Ans _) α) (k : α → Code F (F.setting ∅ C').Both (Both.Ans _) β) :
    plain H T (m >>= k) = plain H T m >>= fun a => plain H T (k a) := via_bind ..
theorem pos_of_fixed {χ a₀ g msg t} (hk : key ∈ (ideal Stock.key).support) {r σ}
    (hr : r ∈ (lawWith (step panel X N H T hash key) (coordinator panel X c χ a₀ g msg) ({}, start t)).support) (e : r.1 = some σ)
    (hv : Valid H key.pub.pk msg σ) (hs : msg ∈ r.2.1.base.desk.book.signed) :
    0 < (func X.profile X.matching).Pr (signing panel X c N χ a₀ g msg) := by
  have one : ∃ f, (True, f) ∈ (lawWith (host X.profile X.matching hash) (signing panel X c N χ a₀ g msg) (start t)).support := by
    refine ⟨r.2.2, mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_⟩
    rw [lawWith_via]
    refine mem_aside (law_full T) _ ?_
    rw [← lawWith_via, plain_eq, plain_bind', show plain H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.mem_support_bind_iff]
    refine ⟨key, hk, ?_⟩
    rw [plain_bind', mem_lawWith_seq]
    refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
    · rw [plain, via_serve, lawWith_serve, PMF.mem_support_map_iff]
      refine ⟨r, ?_, rfl⟩
      convert hr using 3
      funext x s
      cases x <;> rfl
    · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
      simp only [e, plain, via_bind, via_accepts', outer, via_call, accepts, verify_fixed, pure_bind, via_pure]
      exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)
  obtain ⟨f, hf⟩ := one
  let k : (c : (F.setting ∅ C').Both) → _ → Prog _ (Hash.Ans _) (Both.Ans _ c × _) :=
    fun | .inl c => user X.profile c | .inr c => adversary X.matching c
  have two : (True, f) ∈ (lazy (Setting.Hash.law _) ((signing panel X c N χ a₀ g msg).serve k (start t)) fun _ => none).support := by
    refine lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [Wire.Witness.Run.fixed_serve]
    convert hf using 3
    funext x s
    cases x <;> rfl
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨u, hu, eu⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_bind_iff ..).2 ⟨(start t, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨u, ?_, congrArg Prod.fst eu⟩⟩
  have : (func X.profile X.matching).answer = under (F.setting ∅ C').oracle.answer k := by
    funext x s; cases x <;> rfl
  rw [this]; exact hu

theorem signsOnRuns_of (before : GetsReady) (later : SignsAfter) : SignsOnRuns := by
  intro p F panel C' X c k ε N χ a₀ g msg J bs hR hχ ha hN hN' hw
  obtain ⟨key, hkey, gk⟩ : ∃ key ∈ (ideal Stock.key).support, GoodKey key := by
    by_contra z
    have := goodKeys
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 fun o ho h => z ⟨o, ho, h⟩, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  obtain ⟨o, -, ho⟩ := admitted
  let T : (z : Wire.First.Table F.rings) → z.Val := update (fun z => z.law.support_nonempty.some) .tagKeys fun _ => χ
  have hT : T .tagKeys = fun _ => χ := update_self ..
  obtain ⟨hash, t, r, hr, V, hk, pass, ready⟩ := before p F panel C' X c k N (fun _ => o) T key χ a₀ g msg J bs hχ hT ha hN gk.2.1 gk.2.2.1 gk.2.2.2 hw ho
  obtain ⟨u, hu⟩ := PMF.support_nonempty (lawWith (step panel X N (fun _ => o) T hash key)
    (after panel c key.pub msg fun i => (Frame.Order.sumOfCells a₀ r.1.2 i / 2 ^ (p.r - 4) : ℕ)) r.2)
  obtain ⟨sg, out⟩ := later p F panel C' X c N _ T hash key χ msg ε r.2.1 r.2.2 V _ J.1.profile J.1.frame J.2.1 hR hχ hT hN hN' gk.2.1 gk.2.2.1
    gk.2.2.2 ready u hu
  refine pos_of_fixed (hash := hash) (t := t) (T := T) (r := u) hkey ?_ (out pass) pass.2.2.2 sg
  obtain ⟨a, ha, hb⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb', rfl⟩ := mem_lawWith_map.1 hb
  refine mem_lawWith_seq.2 ⟨a, ha, ?_⟩
  rw [show a.1 = some key.pub from hk]
  exact mem_lawWith_seq.2 ⟨b, hb', hu⟩

theorem inside_dev {p : Profile} {v i x} (h : p.Inside i x) : ({ p with dev := v } : Profile).Inside i x := h
open Run.Witness in
theorem row_signs_of (h : SignsOnRuns) : ∃ F : Frame (Tagged.row alone.dev), F.most = 128 ∧ ∀ C', ∃ (X : F.Rules ∅ C') (χ : F.Weights) (a₀ : F.Index)
    (g : Fin 3 ↪ F.Dg), Tagged (fun _ => univ) X (Common.q ^ 11) ∧
      ∀ c msg, 0 < (func X.profile X.matching).Pr (signing (fun _ => univ) X c ⟨1, 1⟩ χ a₀ g msg) := by
  obtain ⟨F, -, -, -, ⟨most, -⟩, ⟨-, -, -, keys⟩, hR, -, -, all⟩ := first_row.1
  refine ⟨F, most, fun C' => ?_⟩
  obtain ⟨sz, -, lay⟩ := all ∅ C' (empty_subset _)
  obtain ⟨layout, J, -⟩ := lay fun _ _ _ => none
  obtain ⟨χ, hχ⟩ := keys.2 (0, 0)
  obtain ⟨g⟩ : Nonempty (Fin 3 ↪ F.Dg) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, show Fintype.card F.Dg = _ from sz.digest]; exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 2 ≤ 512 by norm_num)))
  have inside (i) : ∃ x, (Tagged.row alone.dev).Inside i x :=
    ((engine_rows (twelve, alone) (by simp)).2.2.2 i).imp fun _ y => inside_dev (ontoLate_inside.2 y)
  have J' : Tagged _ (Beside.placed _ false) _ := ⟨Beside.joined J.1 false, J.2⟩
  exact ⟨_, χ, ⟨0, by omega⟩, g, J', fun c msg => h _ F _ C' _ c _ _ _ χ _ g msg J' (fun _ => rfl) hR (Prod.mk.inj hχ) rfl le_rfl le_rfl inside⟩

end MoulinCores.Run.First.Honest
