-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapCalmSettle`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmBase
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Box)
variable {G : Setup} {g : Oracles} {w : World G} {s s₀ : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Box G}
  {C : Crowd G} {a : OnlineRun G} {c : ℕ}

def termed (γ : Shift G) (no : ℕ) (j : Party G) (x : MoulinMajority.Vals) : Shift G := update γ no (update (γ no) j (γ no j + Pi.single .part x))
theorem termed_self (no j x) : termed γ no j x no j = γ no j + Pi.single .part x := by rw [termed, update_self, update_self]
theorem termed_ne {no no' j j'} (x) (h : no' = no → j' ≠ j) : termed γ no j x no' j' = γ no' j' := by
  by_cases e : no' = no
  · rw [e, termed, update_self, update_of_ne (h e)]
  · rw [termed, update_of_ne e]
theorem spends_keeper {t : Task G} {j : Party G} (h : t.IsSpender j) : j ∈ t.signers \ G.corrupt := Finset.mem_of_min h
theorem modify_set {α : Type} {l : List α} {x : α} (h : l[c]? = some x) (f : α → α) : l.modify c f = l.set c (f x) := by
  rw [List.modify_eq_set_getElem?, h]; rfl
theorem term_batch {S key K} (ht : C.t = .batch S key K) (j : Party G) : C.term g j = depositShare C.t j (C.pool g key) (C.E j) := by
  unfold Crowd.term; generalize C.t = t at ht; subst ht; rfl
theorem deposit_tied (T : Tied g w s₀ ds p γ b b') (hC : (w.crowds ds)[C.no]? = some C) {S key K} (ht : C.t = .batch S key K)
    (ha : s₀.runs[c]? = some a) (hn : a.own.1 = C.no) (td : a.transcript.task = C.t) (seat : a.party ∈ C.t.parties \ G.corrupt)
    (own : ∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u) (hk : ∀ q, a.result ≠ some (some q))
    (one : ∀ n x, s₀.runs[n]? = some x → x.party = a.party → x.own.1 = C.no → n = c) :
    let q := some (C.pool g key); let s' := { s₀ with runs := s₀.runs.set c (a.ready q) }
    ∃ γ', (lower γ a).deposit q = a.deposit q ∧ (less s₀ γ).runs.set c ((lower γ a).ready q) = (less s' γ').runs ∧
      Tied g w s' ds p γ' b b' := by
  intro q s'
  have hm := List.mem_of_getElem? hC
  obtain ⟨L, N⟩ := T.batch C hm S key K ht
  obtain ⟨u, hu⟩ := own
  set x := if C.t.IsSpender a.party then products g C key else 0 with hx
  have na : ¬ Armed s₀ C.no a.party := fun ⟨y, hy, h1, h2, r, h3⟩ => by
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hy
    obtain rfl := one n y hn' h1 h2
    exact hk r (Option.some.inj (ha.symm.trans hn') ▸ h3)
  have p0 : γ C.no a.party .part = 0 := (L.part _).trans (if_neg fun e => na e.1)
  have t1 : depositShare C.t a.party (C.pool g key) a.own.2 = C.term g a.party := by
    rw [term_batch ht, hu]
    exact term_alike _ _ _ fun y _ h => by rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have t0 : depositShare C.t a.party (C.pool g key) (a.own.2 - γ C.no a.party) = C.term g a.party - x := by
    rw [← L.term _ seat, hu]
    exact term_alike _ _ _ fun y _ h => by simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have arm (no j) : Armed s' no j ↔ Armed s₀ no j ∨ no = C.no ∧ j = a.party := by
    constructor
    · rintro ⟨y, hy, h1, h2, h3⟩
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      exacts [.inl ⟨y, hy, h1, h2, h3⟩, .inr ⟨h2.symm.trans hn, h1.symm⟩]
    · rintro (⟨y, hy, h1, h2, r, h3⟩ | ⟨rfl, rfl⟩)
      · rcases mem_set_of (a' := a.ready q) ha hy with rfl | hy
        exacts [absurd h3 (hk r), ⟨y, hy, h1, h2, r, h3⟩]
      · exact ⟨_, set_mem ha, rfl, hn, _, rfl⟩
  refine ⟨termed γ C.no a.party x, ?_, ?_, T.rids, fun no D C' y hD hC' hy j hj hr => ?_, fun C' hC' hb => ?_,
    fun C' hC' S' key' K' ht' => ?_, T.tables, T.keys, T.extra⟩
  · unfold OnlineRun.deposit
    refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    have e (z : OnlineRun G) : (z.ready q).own.2 .part = depositShare z.transcript.task z.party (C.pool g key) z.own.2 := update_self Output.part _ z.own.2
    rw [e, e]
    refine congrArg (fun v => Response.sent { sum := v }) ?_
    show depositShare a.transcript.task a.party _ (a.own.2 - γ a.own.1 a.party) = depositShare a.transcript.task a.party _ a.own.2
    rw [td, hn, t0, t1, hx, if_neg fun e => h.2 (td ▸ (mem_sdiff.1 (spends_keeper e)).1), sub_zero]
  · refine List.ext_getElem? fun n => ?_
    show ((s₀.runs.map _).set _ _)[n]? = ((s₀.runs.set _ _).map _)[n]?
    rw [List.getElem?_map]
    by_cases e : c = n
    · subst e
      have lt := (List.getElem?_eq_some_iff.1 ha).1
      rw [List.getElem?_set_self (by simpa using lt), List.getElem?_set_self lt, Option.map_some]
      refine congrArg (fun o => some (Run.mk a.party a.transcript (a.own.1, o) a.log a.wait _)) (funext fun y => ?_)
      show update (a.own.2 - γ a.own.1 a.party) .part (depositShare a.transcript.task a.party _ (a.own.2 - γ a.own.1 a.party)) y =
        (update a.own.2 .part (depositShare a.transcript.task a.party _ a.own.2) - termed γ C.no a.party x a.own.1 a.party) y
      rw [hn, termed_self, td, t0, t1, Pi.sub_apply, Pi.add_apply]
      by_cases hy : y = .part
      · rw [hy, update_self, update_self, p0, Pi.single_eq_same, zero_add]
      · rw [update_of_ne hy, update_of_ne hy, Pi.single_eq_of_ne hy, add_zero, Pi.sub_apply]
    · rw [List.getElem?_set_ne e, List.getElem?_set_ne e, List.getElem?_map]
      refine Option.map_congr fun y hy => ?_
      rw [lower, lower, termed_ne x fun e1 e2 => e (one n y hy e2 e1).symm]
  · rw [termed_ne (j := a.party) x fun e1 e2 => hr (a.ready q) (set_mem ha) e2.symm (hn.trans e1.symm)]
    refine T.due no D C' y hD hC' hy j hj fun z hz e => ?_
    rcases mem_set_of (a' := a.ready q) ha hz with rfl | hz
    exacts [hr (z.ready q) (set_mem ha) e, hr z hz e]
  · have ne : C'.no ≠ C.no := fun e => hb (by rw [crowd_same hC hC' e, ht])
    rw [termed, update_of_ne ne]; exact T.plain C' hC' hb
  · by_cases e : C'.no = C.no
    swap
    · rw [termed, update_of_ne e]
      exact ⟨(T.batch C' hC' S' key' K' ht').1.grow fun j => (arm _ j).trans (or_iff_left fun h => e h.1), (T.batch C' hC' S' key' K' ht').2⟩
    obtain rfl := crowd_same hC hC' e
    obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
    have off (j y) (hy : y ≠ Output.part) : termed γ C'.no a.party x C'.no j y = γ C'.no j y := by
      by_cases c : j = a.party
      · rw [c, termed_self, Pi.add_apply, Pi.single_eq_of_ne hy, add_zero]
      · rw [termed_ne x fun _ => c]
    refine ⟨⟨L.total, fun j y h1 h2 => (off j y h2).trans (L.guard j y h1 h2), fun j => ?_, fun j hj => ?_⟩, N⟩
    · by_cases c : j = a.party
      · rw [c, termed_self, Pi.add_apply, p0, Pi.single_eq_same, zero_add, hx]
        exact if_congr (and_iff_right ((arm _ _).2 (.inr ⟨rfl, rfl⟩))).symm rfl rfl
      · rw [termed_ne x fun _ => c, L.part]
        exact if_congr (and_congr_left' ((arm _ j).trans (or_iff_left fun h => c h.2)).symm) rfl rfl
    · rw [← L.term j hj]
      exact term_alike _ _ _ fun y h _ => by rw [Pi.sub_apply, Pi.sub_apply, off j y h]
theorem settle_tied (T : Tied g w s₀ ds p γ b b') (hC : (w.crowds ds)[C.no]? = some C) (ha : s₀.runs[c]? = some a)
    (hn : a.own.1 = C.no) (un : C.Under a.transcript) (seat : a.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) (hk : ∀ q, a.result ≠ some (some q))
    (last : C.t matches .batch .. → C.at a.transcript = 2 → (∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u) ∧
      ∀ n x, s₀.runs[n]? = some x → x.party = a.party → x.own.1 = C.no → n = c) :
    let P := C.flow g a.party a.transcript; let y := s₀.ends g c a P
    ∃ γ', (less s₀ γ).ends g c (lower γ a) P = (y.1, less y.2 γ') ∧ Tied g w y.2 ds p γ' b b' := by
  intro P y
  have hm := List.mem_of_getElem? hC
  have D := C.does g a.party a.transcript
  have zero (hb : ¬ C.t matches .batch ..) : (lower γ a).own.2 = a.own.2 := by
    show a.own.2 - γ a.own.1 a.party = _
    rw [hn, T.plain C hm hb]; exact sub_zero _
  have called : (less s₀ γ).called g (lower γ a) P = less (s₀.called g a P) γ := less_calls _ _ fun key share m => by
    by_cases hb : C.t matches .batch ..
    exacts [absurd m (batch_stores D hb key share), by rw [zero hb]]
  have r1 : (s₀.called g a P).runs = s₀.runs := called_runs ..
  have s1 : (s₀.called g a P).fast = s₀.fast := calls_side _ _
  have T1 : Tied g w (s₀.called g a P) ds p γ b b' := T.grow (grows_same r1 (by rw [s1]; exact ⟨rfl, rfl⟩))
  rw [← r1] at ha last
  simp only [y, State.ends, called]
  change C.Does g a.party a.transcript (P.head g) _ at D
  generalize s₀.called g a P = s₁ at *
  generalize P.head g = h at *
  cases h with
  | send f k =>
    have body : f.body (lower γ a).own.2 = f.body a.own.2 := by
      by_cases hb : C.t matches .batch ..
      exacts [batch_blind D hb (hn ▸ T1.off hm a.party) _, by rw [zero hb]]
    refine ⟨γ, ?_, T1.grow (grows_set (l := []) (a' := (a.send f (f.body a.own.2) k s₁.tags).1) ha rfl rfl .rfl nofun
      (List.append_nil _).symm ⟨rfl, rfl⟩)⟩
    simp only [State.sends, Run.send, body, less, List.map_set]; rfl
  | done r =>
    generalize (C.flow g a.party a.transcript).asks g = l at D
    cases D with
    | report =>
      refine ⟨γ, ?_, T1.grow (grows_set (l := []) (a' := a.ready none) ha rfl rfl ⟨nofun, fun ⟨q, h⟩ => absurd h (hk q)⟩ nofun
        ((modify_set ha _).trans (List.append_nil _).symm) ⟨rfl, rfl⟩)⟩
      dsimp only
      rw [modify_set (less_at ha), modify_set ha]
      simp only [less, List.map_set]; rfl
    | load2 ht h2 =>
      obtain ⟨own, one⟩ := last (by rw [ht]) h2
      obtain ⟨γ', e1, e2, T'⟩ := deposit_tied T1 hC ht ha hn un.t (by rwa [ht, show ∀ S k K, (Task.batch S k K : Task G).receivers = ∅ from
        fun _ _ _ => rfl, union_empty, ← ht] at seat) own hk one
      refine ⟨γ', ?_, by rwa [← modify_set ha (·.ready _)] at T'⟩
      dsimp only
      rw [modify_set (less_at ha), modify_set ha, e1, e2]; rfl
  | _ => exact ⟨γ, rfl, T1⟩
end MoulinHelped.Adaptive.Gap
