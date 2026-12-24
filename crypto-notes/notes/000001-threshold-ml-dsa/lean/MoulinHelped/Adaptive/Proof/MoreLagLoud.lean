import MoulinHelped.Adaptive.Proof.MoreLagTame
/-! # The calls that draw leave old attempts alone -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {key b m : ℕ} {i : Fin 4} {y : Try} {c : IdealSigner.Call}

theorem step_unquiet {x : IdealSigner.Step} {k : KeyState} {r} (loud : ¬ Quiet (.under key x)) (good : Good k)
    (h : some r ∈ (fixed g (IdealSigner.step G.caps x k)).support) : r.2.cls = k.cls ∧ r.2.s = k.s ∧ (r.2.live = k.live ∨ k.tries.blocks = []) ∧
    (r.2.tries = k.tries ∨ ∃ b a f, x = .use (.block b a) ∧ k.tries.blocks.lookup b = none ∧ (∀ i, (f i).stage = .made) ∧
      r.2.live = k.live ∧ r.2.tries = ⟨k.tries.blocks ++ [(b, f)], k.tries.mus⟩) := by
  cases x
  case use u =>
    cases u
    case block b a =>
      rcases step_use h with ⟨-, e⟩ | ⟨pk, T, o, -, e, q⟩
      · cases e
      obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 e.symm
      simp only [IdealSigner.use] at q
      split_ifs at q with w
      · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at q
        obtain ⟨u, -, d, -, rfl⟩ := q
        exact ⟨rfl, rfl, .inl rfl, .inr ⟨b, a, _, rfl, w.1, fun _ => rfl, rfl, rfl⟩⟩
      · simp [fixed_pure] at q
    all_goals exact absurd trivial loud
  case publish =>
    simp only [IdealSigner.step] at h
    split at h
    · rename_i sh
      simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
      obtain ⟨A, -, qm, -, rfl⟩ := h
      refine ⟨rfl, rfl, .inr (good.2 ?_), .inl rfl⟩
      rcases e : k.live with _ | v
      · rfl
      · have := good.1 (by simp [e]); simp [sh] at this
    · simp [fixed_pure] at h
  case mask =>
    simp only [IdealSigner.step] at h
    split_ifs at h
    · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
      obtain ⟨A, -, rfl⟩ := h
      exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
    · simp [fixed_pure] at h
  case seed =>
    simp only [IdealSigner.step] at h
    split at h
    · simp only [fixed_map, PMF.mem_support_map_iff, Option.some.injEq] at h
      obtain ⟨A, -, rfl⟩ := h
      exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
    · simp [fixed_pure] at h
  case sums =>
    simp only [IdealSigner.step] at h
    split at h
    · simp only [fixed_bind, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at h
      obtain ⟨A, -, B, -, rfl⟩ := h
      exact ⟨rfl, rfl, .inl rfl, .inl rfl⟩
    · simp [fixed_pure] at h
/-- What such a call does to an attempt: nothing, or it makes it. -/
def Fresh (c : IdealSigner.Call) (l l₁ : List KeyState) : Prop := ∀ key b i, tryAt l₁ key b i = tryAt l key b i ∨
  tryAt l key b i = none ∧ (∀ m, New m c → m ≤ b) ∧ ∃ y, tryAt l₁ key b i = some y ∧ y.2.2.2.stage = .made
theorem Fresh.spent (h : Fresh c l l₁) (tame : Tame Sp l) : ∀ key b i, ∀ y ∈ tryAt l₁ key b i, y.2.2.2.stage ≠ .made → Sp b i := fun key b i y hy ne => by
  rcases h key b i with e | ⟨-, -, y', e, made⟩
  · exact tame.spent key b i y (e ▸ hy) ne
  · cases e.symm.trans hy; exact absurd made ne
theorem loud_facts {a} (loud : ¬ Quiet c) (tame : Tame Sp l) (h : (a, l₁) ∈ (box G g c l).support) :
    Tame Sp l₁ ∧ (∀ key, musAt l₁ key = musAt l key) ∧ Fresh c l l₁ := by
  have same : Tame Sp l ∧ (∀ key, musAt l key = musAt l key) ∧ Fresh c l l := ⟨tame, fun _ => rfl, fun _ _ _ => .inl rfl⟩
  rcases c with z | cls | ⟨key, x⟩
  · exact absurd trivial loud
  · have sg := (goes_key (m := 0) tame.signer (goes_call.2 ⟨rfl, h⟩)).1
    simp only [box, IdealSigner.answer] at h
    split_ifs at h
    swap
    · simp only [fixed_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact same
    simp only [fixed_map, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    obtain ⟨s, -, -, rfl⟩ := h
    have get (key : ℕ) : (l ++ [(⟨cls, s, [], none, none, ⟨[], []⟩⟩ : KeyState)])[key]? = l[key]? ∨
        l[key]? = none ∧ (l ++ [(⟨cls, s, [], none, none, ⟨[], []⟩⟩ : KeyState)])[key]? = some ⟨cls, s, [], none, none, ⟨[], []⟩⟩ := by
      rcases lt_trichotomy key l.length with q | rfl | q
      · exact .inl (List.getElem?_append_left q)
      · exact .inr ⟨by simp, by simp⟩
      · exact .inl (by rw [List.getElem?_eq_none q.le, List.getElem?_eq_none (by simp; omega)])
    have fresh : Fresh (.key cls) l (l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩]) := fun key b i => .inl (by
      rcases get key with e | ⟨e, e'⟩
      · rw [tryAt, e, tryAt]
      · rw [tryAt, e', tryAt, e]; rfl)
    refine ⟨⟨sg, fun k hk => (List.mem_append.1 hk).elim (tame.keys k) fun q => ?_, fresh.spent tame⟩, fun key => ?_, fresh⟩
    · rw [List.mem_singleton.1 q]; exact ⟨List.nodup_nil, rfl⟩
    · rcases get key with e | ⟨e, e'⟩
      · rw [musAt, e, musAt]
      · rw [musAt, e', musAt, e]; rfl
  have go : Goes (box G g) (under key x) l _ a l₁ := goes_call.2 ⟨rfl, h⟩
  have sg := signer_under tame.signer go
  rcases goes_under go with ⟨-, -, rfl⟩ | ⟨k, _ | r, hk, q, -, rfl⟩
  · exact same
  · exact same
  have mem := List.mem_of_getElem? hk
  obtain ⟨cls, sec, live, tries⟩ := step_unquiet loud (tame.signer k mem) q
  have get (key' : ℕ) : (l.set key r.2)[key']? = if key' = key then some r.2 else l[key']? := by
    split_ifs with e
    · rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1]
    · exact List.getElem?_set_ne (Ne.symm e)
  have fresh : Fresh (.under key x) l (l.set key r.2) := fun key' b i => by
    simp only [tryAt, get]
    split_ifs with e
    swap
    · exact .inl rfl
    subst e
    simp only [hk, Option.bind_some, cls, sec]
    rcases tries with e | ⟨b', a', f, rfl, none, made, lv, e⟩
    · refine .inl ?_
      rw [e]
      rcases live with lv | nil
      · rw [lv]
      · simp [Attempts.get, nil]
    · simp only [e, lv, Attempts.get, List.lookup_append]
      by_cases q : b = b'
      · subst q
        rcases k.live with _ | pk
        · exact .inl rfl
        · exact .inr ⟨by simp [none], fun _ => id, _, by simp only [none, List.lookup_cons_self, Option.none_or]; rfl, made i⟩
      · exact .inl (by simp only [List.lookup_cons, beq_false_of_ne q, List.lookup_nil, Option.or_none])
  refine ⟨⟨sg, fun k' hk' => (List.mem_or_eq_of_mem_set hk').elim (tame.keys k') ?_, fresh.spent tame⟩, fun key' => ?_, fresh⟩
  · rintro rfl
    obtain ⟨nd, len⟩ := tame.keys k mem
    rcases tries with e | ⟨b', a', f, -, none, made, -, e⟩ <;> rw [e]
    · exact ⟨nd, len⟩
    · refine ⟨?_, by simp [len, made]⟩
      rw [List.map_append, List.nodup_append]
      refine ⟨nd, List.nodup_singleton _, fun n hn n' hn' e => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
      have : (k.tries.blocks.lookup b').isSome := List.lookup_isSome_iff.2 ⟨c, hc, beq_iff_eq.2 (e.trans (List.mem_singleton.1 hn')).symm⟩
      rw [none] at this; cases this
  · simp only [musAt, Option.elim_some, get]
    split_ifs with e
    · subst e
      rcases tries with e | ⟨_, _, _, -, -, -, -, e⟩ <;> simp only [hk, Option.elim_some, e]
    · rfl
end MoulinHelped.Adaptive.More
