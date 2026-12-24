import Rime.Proof.Shake.MarkMove
import Rime.Proof.Shake.Plan
open Common.Hop Rime.Shake Rime.Shake.Mk
noncomputable section
namespace Rime
namespace Model
namespace Shake
namespace Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (x : Tests) {C : Whole.Coding (signer ρ (marked W₀ lab σ))}
  {G : (z : Hash) → Ans C.L z} {S : Shake.Coded C.L VK σ}
def _root_.Rime.Shake.Mk.Keeps (x : Tests) (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (G : (z : Hash) → Ans C.L z) (S : Shake.Coded C.L VK σ)
    (y : Shake.Move ρ (marked W₀ lab σ) σ) : Prop :=
  ∀ s n t, Mk.Rel C G s n t → Couples C G (fixed G (Shake.answer (W := marked W₀ lab σ) x C S y s)) (lw x C G S (Shake.relay C S y n) t)
theorem _root_.Rime.Shake.Mk.keeps_name (p) : Keeps x C G S (.name p) := fun ⟨b, lv⟩ ⟨vk, pa, ru⟩ t h => by
  obtain rfl : b = strip t := h.base
  obtain rfl : vk = t.vk := h.vk
  obtain rfl : pa = t.description := h.params
  simp only [Shake.answer, Shake.relay, lw_map, lw_moved, fixed_map, fixed_text, answer, fixed_pure, PMF.pure_map]
  refine Couples.pure ?_
  by_cases c : t.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W₀.C, t.vk j = some (p.keys j)
  · have e := h.empty c.1
    have e' : ru = [] := List.map_eq_nil_iff.1 (h.seats.trans (by rw [e]; rfl))
    rw [if_pos c, if_pos c]
    refine ⟨congrArg State.base (?_ : _ = (⟨strip { t with description := p }, lv⟩ : Shake.State ..)), rfl, rfl, h.seats, h.honest, nofun,
      fun _ _ m j st a => ?_⟩
    · congr 1; exact if_pos c
    · rw [e'] at a; cases a
  · rw [if_neg c, if_neg c]
    exact ⟨if_neg c, rfl, rfl, h.seats, h.honest, h.empty, h.runs⟩
theorem _root_.Rime.Shake.Mk.keeps_request (m y) : Keeps x C G S (.request m y) := fun ⟨b, lv⟩ n t h => by
  obtain rfl : b = strip t := h.base
  simp only [Shake.answer, Shake.relay, lw_map, lw_moved, fixed_map, fixed_text, request_strip, PMF.map_comp]
  refine Couples.bind fun u hu => Couples.pure ?_
  obtain ⟨a, b, c⟩ := request_keeps x m y t u hu
  exact ⟨rfl, a ▸ h.vk, b ▸ h.params, c ▸ h.seats, c ▸ h.honest, b ▸ c ▸ h.empty, b ▸ c ▸ h.runs⟩
theorem _root_.Rime.Shake.Mk.keeps_start (j) : Keeps x C G S (.start j) := fun ⟨b, lv⟩ n t h => by
  obtain rfl : b = strip t := h.base
  simp only [Shake.answer, Shake.relay, lw_map, lw_moved, answer]
  rw [show (strip t).description = t.description from rfl]
  cases e : t.description with
  | none => exact (PMF.pure_map ..).symm ▸ Couples.pure h
  | some p =>
    by_cases hj : j ∈ W₀.C
    · simp only [hj, not_true, if_false]; exact (PMF.pure_map ..).symm ▸ Couples.pure h
    simp only [hj, not_false_eq_true, if_true, Hop.fixed_bind, fixed_round1, fixed_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map]
    refine Couples.bind fun o ho => ?_
    obtain ⟨_, rfl, run, rs, m, rfl⟩ := gives_round1 p _ j o ho
    have len : n.runs.length = t.runs.length := by simpa using congrArg List.length h.seats
    refine Couples.pure ⟨by simp [strip], h.vk, h.params.trans e, by simpa using h.seats, fun y hy => ?_, nofun, fun q hq k i st a => ?_⟩
    · rcases List.mem_append.1 hy with c | c
      · exact h.honest y c
      · cases List.mem_singleton.1 c; exact hj
    · cases hq
      simp only [strip, List.length_map, Option.map_some, Option.isSome_some, if_true] at a ⊢
      rcases lt_trichotomy k t.runs.length with c | c | c
      · rw [List.getElem?_append_left (len ▸ c)] at a
        rw [update_of_ne c.ne, List.getElem?_append_left c]; exact h.runs p e k i st a
      · subst c
        rw [← len, List.getElem?_concat_length] at a; cases a
        rw [update_self, List.getElem?_concat_length]; exact ⟨_, rfl, rfl, nofun⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at a; cases a
variable (hS : S.Each Drawless)
include hS
theorem _root_.Rime.Shake.Mk.keeps_ack (j gid) : Keeps x C G S (.ack j gid) := fun ⟨b, lv⟩ n t h => by
  obtain rfl : b = strip t := h.base
  simp only [Shake.answer, Shake.relay, lw_bind, lw_moved, answer]
  by_cases hj : j ∈ W₀.C
  · simp only [hj, not_true, if_false, fixed_pure, PMF.pure_bind]; exact Couples.pure h
  simp only [hj, not_false_eq_true, if_true, Hop.fixed_bind, PMF.bind_bind]
  refine Couples.bind fun rnd _ => ?_
  rw [fixed_map, fixed_map, fixed_of_noDraw G (still_sign C hS _ _ _ _), fixed_of_noDraw _ (sure_sign _ _ _ _), PMF.pure_map,
    PMF.pure_map, PMF.pure_bind]
  have a := val_mark C G (t.seed j) "ack" gid rnd
  have b := sval_sign (W := marked W₀ lab σ) C G S (t.seed j) "ack" gid rnd
  rw [Live.val] at a; rw [sval] at b
  erw [a, b]
  rw [Option.elim_some, lw_map, lw_wanted x C G hS hj, PMF.pure_map]
  exact Couples.pure h
theorem _root_.Rime.Shake.Mk.keeps_recover (j r) : Keeps x C G S (.recover j r) := fun ⟨b, lv⟩ ⟨vk, pa, ru⟩ t h => by
  obtain rfl : b = strip t := h.base
  obtain rfl : pa = t.description := h.params
  simp only [Shake.answer, Shake.relay]
  rw [show (strip t).description = t.description from rfl]
  cases e : t.description with
  | none => exact Couples.pure (e ▸ h)
  | some p =>
    simp only [lw_bind, lw_map, lw_hashed x C G S (noDraw_markRec C p hS r), PMF.pure_bind, lw_moved, answer, e, ev_markRec]
    by_cases hj : j ∈ W₀.C
    · simp only [hj, not_true, if_false, fixed_pure, PMF.pure_map]; exact Couples.pure (e ▸ h)
    simp only [hj, not_false_eq_true, if_true, Hop.fixed_bind, fixed_pure]
    rw [fixed_of_noDraw G (still_recover C p _ j hS r), fixed_of_noDraw _ (sure_recover ..), PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
    have a := recover_eq C G S p (t.seed j) j r
    rw [Live.val, sval] at a
    erw [a]
    exact Couples.pure ⟨by simp [strip, e], h.vk, rfl, h.seats, h.honest, nofun, fun q hq => h.runs q (e ▸ hq)⟩
theorem _root_.Rime.Shake.Mk.keeps_deliver (m r) : Keeps x C G S (.deliver m r) := fun ⟨b, lv⟩ ⟨vk, pa, ru⟩ t h => by
  obtain rfl : b = strip t := h.base
  obtain rfl : pa = t.description := h.params
  have seat : (ru[m]?).map (·.1) = (t.runs[m]?).map (·.1) := by
    rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (·[m]?) h.seats
  simp only [Shake.answer, Shake.relay]
  rw [show (strip t).description = t.description from rfl, show (strip t).runs[m]? = t.runs[m]?.map fun y => (y.1, none) from List.getElem?_map]
  cases e : t.description with
  | none => exact Couples.pure (e ▸ h)
  | some p =>
    rcases e₁ : ru[m]? with _ | ⟨j, st⟩ <;> rcases e₂ : t.runs[m]? with _ | ⟨j', a'⟩ <;> rw [e₁, e₂] at seat <;> cases seat
    · exact Couples.pure (e ▸ h)
    have rn := h.runs p e m j st e₁
    rw [e₂] at rn
    by_cases c : st = .off
    · subst c
      rw [show lv m = none from rn]
      simp only [if_true]; exact Couples.pure (e ▸ h)
    obtain ⟨b, b', hb, rfl, ag⟩ := agrees C G S x p (t.seed j) j rn c r
    have hj := h.honest _ (List.mem_of_getElem? e₂)
    rw [show lv m = some b from hb]
    simp only [Option.map_some, if_neg c, lw_bind, lw_hashed x C G S (noDraw_markReply C p j hS st r), PMF.pure_bind, lw_moved,
      answer, e, e₂, Hop.fixed_bind, fixed_pure, PMF.bind_bind, lw_settle x C G hS hj, lw_pure]
    rw [fixed_of_noDraw G (still_round C x p _ j hS b r), fixed_of_noDraw _ (Key.sure_round ..), PMF.pure_bind, PMF.pure_bind]
    rw [Mk.Agrees, Live.val, sval] at ag
    erw [ag.1]
    have lt : m < ru.length := (List.getElem?_eq_some_iff.1 e₁).1
    have lt' : m < t.runs.length := (List.getElem?_eq_some_iff.1 e₂).1
    have keep {γ : Type} {l : List (Fin ρ.n × γ)} {u v} (a : l[m]? = some (j, u)) : (l.set m (j, v)).map (·.1) = l.map (·.1) := by
      rw [List.map_set]
      obtain ⟨lt, a⟩ := List.getElem?_eq_some_iff.1 a
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_set]
      split
      · subst_vars; simp [lt, a]
      · rfl
    refine Couples.pure ⟨?_, h.vk, rfl, (keep e₁).trans (h.seats.trans (keep e₂).symm), fun y hy => ?_, nofun, fun q hq k i st' a => ?_⟩
    · have := congrArg (List.map fun i : Fin ρ.n => (i, (none : Option (Run (setting ρ (marked W₀ lab σ)))))) (keep (v := (ev (tab C G)
        (round x p (t.seed j) j b' (ev G (markReply C S p j st r))).run).bind (·.2)) e₂)
      simp only [List.map_map, comp_def] at this
      simp only [strip, e, this]
    · rcases List.mem_or_eq_of_mem_set hy with c | rfl
      · exact h.honest y c
      · exact hj
    · cases hq
      by_cases hk : k = m
      · subst hk
        rw [List.getElem?_set_self lt] at a; cases a
        simp only [update_self, List.getElem?_set_self lt']; exact ag.2
      · rw [List.getElem?_set_ne (Ne.symm hk)] at a
        simp only [update_of_ne hk, List.getElem?_set_ne (Ne.symm hk)]; exact h.runs p e k i st' a
theorem _root_.Rime.Shake.Mk.keeps (y) : Keeps x C G S y := by
  cases y
  exacts [keeps_name x _, keeps_start x _, keeps_deliver x hS _ _, keeps_recover x hS _ _, keeps_ack x hS _ _, keeps_request x _ _]
theorem _root_.Rime.Shake.Mk.last_le (k least weak f s n t) (h : Mk.Rel C G s n t) : fixed G (Shake.final C S k least weak f s) true ≤
    Hop.val (Sim.bare fun c t => fixed G (mid x C S c t)) (fun f t => fixed G ((final k least weak (f, 0) t).via (text C)) true)
      ((marker C S).last f n) t := by
  obtain ⟨b, lv⟩ := s; obtain ⟨vk, pa, ru⟩ := n
  obtain rfl : b = strip t := h.base
  obtain rfl : pa = t.description := h.params
  simp only [Shake.final, marker, Sim.val_map]
  rw [show (strip t).description = t.description from rfl]
  cases e : t.description with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ nofun) zero_le
  | some p =>
    refine le_of_eq (Eq.trans ?_ (congrArg (avg · _) (lw_hashed x C G S (noDraw_markRec C p hS f.record) t)).symm)
    rw [avg_pure]
    dsimp only
    rw [fixed_text, ev_markRec]
    simp only [final, e, Option.elim_some, Hop.fixed_bind]
    rw [fixed_of_noDraw G (still_check C p hS _), fixed_of_noDraw _ (sure_check ..), PMF.pure_bind, PMF.pure_bind]
    have a := check_eq C G S p f.record
    rw [Live.val, sval] at a
    erw [a]
    cases ev G (Shake.check C S p f.record).run with
    | none => rfl
    | some g =>
      simp only [Option.elim_some, Hop.fixed_bind, fixed_pure, within_strip, Nat.zero_le, and_true]
      rw [fixed_pointOf]; rfl
end Mk
open Rime.Shake.Mk Rime.Live Shared.Games Shared.GamesRime Common in
theorem _root_.Rime.Shake.marks_le : Plan.Marks := fun ρ _ W₀ VK σ lab w S c _ ok x k least weak A => by
  change (Game.on _ _ _ _).chance A ≤ (Game.on _ _ (mid x (code w) S) _).chance _
  rw [chance_on, chance_on]
  have : ∀ z, Countable (Ans (code w).L z) := fun | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr _ => inferInstanceAs (Countable (B _))
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Sim.lazy_mono _ fun G => ?_)
  rw [Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl, Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl, fixed_map, avg_map]
  refine avg_le_avg fun y hy => ?_
  refine le_of_le_of_eq ?_ ((Sim.val_aside (fun c t => fixed G (mid x (code w) S c t)) (marker (code w) S).ν
    (fun f t => fixed G ((final k least weak (f, 0) t).via (text (code w))) true) _ _).trans (Sim.val_serve _ (marker (code w) S).host (marker (code w) S).last _ (A y.1)
    ⟨y.1, none, []⟩ y.2.base)).symm
  refine (simulates _ _ _ _ _ _ _ _ _ (A y.1)).1 (fun s (u : Notes .. × State ..) => Mk.Rel (code w) G s u.1 u.2)
    (fun f s u r => last_le x ok.plain k least weak f s u.1 u.2 r) (fun z s u F F' r le => ?_) _ _ ?_
  · refine le_of_le_of_eq ?_ (avg_map ..).symm
    rcases z with z | z
    · have e : lawWith (Sim.bare fun c t => fixed G (mid x (code w) S c t)) ((marker (code w) S).host (.inl z) u.1) u.2 =
        .pure ((G z, u.1), u.2) := PMF.pure_bind (G z, u.2) _
      exact (Couples.pure (r := G z) r F _ fun a s n t h => le a s (n, t) h).trans_eq (congrArg (avg · _) e).symm
    · exact Shake.Mk.keeps x ok.plain z s u.1 u.2 r F _ fun a s n t h => le a s (n, t) h
  · simp only [opening, Hop.fixed_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨_, -, _, -, hy⟩ := hy
    cases (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, rfl, rfl, rfl, nofun, fun _ => rfl, nofun⟩
end Shake
end Model
end Rime
