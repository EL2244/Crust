-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefCalls`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefFacts
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefFlow
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefRetry
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkWave
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Stage)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G}
  {l l₁ : List Box.KeyState} {C : Crowd G} {key : KeyInfo} {σ V : OutputShares} {π : Party G → MoulinMajority.Vals} {τ : ℕ} {a : OnlineRun G} {S : Finset (Party G)} {K : Size}

def Before (g : Oracles) (C : Crowd G) (d : Transcript G) (key : KeyInfo) (τ n : ℕ) : Prop :=
  (C.at d = 3 → τ ∈ C.ts d → n = 0) ∧ (C.at d = 4 → τ ∈ C.live' g d key → n = 1) ∧ (C.at d = 5 → τ ∈ C.live' g d key → n = 2)
def After (g : Oracles) (C : Crowd G) (d : Transcript G) (key : KeyInfo) (τ n : ℕ) : Prop :=
  (C.at d = 3 → τ ∈ C.ts d → n = 1) ∧ (C.at d = 4 → τ ∈ C.live' g d key → n = 2) ∧
    (C.at d = 5 → τ ∈ C.live' g d key → C.c' g d key τ = C.c g d key τ → n = 3)
theorem mem_live' {d : Transcript G} {c : Chal} (h : C.c' g d key τ = some c) : τ ∈ C.live' g d key := by
  refine List.mem_filter.2 ⟨?_, by simp [h]⟩
  by_contra hn
  simp [Crowd.c', Crowd.pick', Ask.ans, tildes, List.idxOf?_eq_none_iff.2 hn] at h

variable (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (ha : a ∈ s.runs)
  (na : a.own.1 = C.no) (sh : C.Short a.transcript) (dn : s.Done a.transcript) (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j))
  (M : Mid g w s ds p γ l C key σ π V l₁) (pre : TryMeets C key (Before g C a.transcript key) τ l₁)
include hG W hC ht ha na sh dn eγ M pre
omit dn eγ pre in
theorem Mid.try (h : τ ∈ C.ts a.transcript) : C.told τ ≠ none ∧ ∃ k T, l₁[key.keyNo]? = some k ∧ k.cls.row = C.t.row ∧
    k.live = some (key.pk (g (.a key.rho)), key.t) ∧ k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = some T ∧
    HidesTry g s C key (σ - (γ.extra C.no + V)) τ k.s T := by
  have hτ := (tries_le W hC ha na sh).1 τ h
  obtain ⟨k, hk, T, hT, H⟩ := M.2.1.tries τ hτ
  obtain ⟨k', hk', h1, h2, -⟩ := M.1.has_key hG W hC (.inl ⟨K, ht⟩)
  obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk')
  exact ⟨hτ, k, T, hk, by rw [h1, ht]; rfl, h2, hT, H⟩
omit hG ht eγ M pre in
theorem shut_at {n : ℕ} {P : Transcript G → Prop} (h3 : 3 ≤ n) (hn : n ≤ C.at a.transcript) (h5 : n ≤ 5) (h : τ ∈ C.ts a.transcript)
    (hP : P (a.transcript.upto (C.len + n))) : s.Shut C τ n P := by
  have u := (W.tidy.fine hC ha na).under.1
  have e : C.at (a.transcript.upto (C.len + n)) = n := Crowd.at_upto hn
  refine ⟨_, u.upto n, ?_, e, by rwa [Crowd.ts_pre (a.transcript.pre_upto _) (by omega)], hP⟩
  rcases hn.eq_or_lt with rfl | lt
  exacts [by rwa [Crowd.upto_at u], done_upto W hC dn u (mem_Icc.2 ⟨h3, h5⟩) lt]

theorem turns_w (h3 : C.at a.transcript = 3) (h32 : τ < 32) (z : V (.nonce τ) = 0) {tot : OutputShares}
    (htot : tot (.nonce τ) = C.tot (.nonce τ) - (σ - γ.extra C.no) (.nonce τ)) :
    Turns g w s ds p γ l C key σ π (After g C a.transcript key) τ V l₁ (Sim.one C.t.row key C.no (C.ts a.transcript) (C.msg a.transcript) tot
      (.w (g (.a key.rho)) ((C.pool g key).on (C.ts a.transcript))) τ) := by
  have need {n} (h : τ ∈ C.ts a.transcript → n = 1) : After g C a.transcript key τ n := ⟨fun _ => h, by omega, by omega⟩
  have u := (W.tidy.fine hC ha na).under.1
  have self : a.transcript.upto (C.len + 3) = a.transcript := h3 ▸ Crowd.upto_at u
  unfold Sim.one; dsimp only
  split_ifs with h
  swap
  · exact turns_none M rfl fun _ _ _ _ => need fun h' => absurd h' h
  obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht ha na sh h
  have md : T.stage = .made := by
    have := (pre k hk T hT).1 h3 h
    rcases e : T.stage <;> rw [e] at this <;> first | rfl | cases this
  have cm {P : Transcript G → Prop} (hP : P a.transcript) : s.Shut C τ 3 P := shut_at W hC ha na sh dn le_rfl h3.ge (by decide) h (self.symm ▸ hP)
  have im := H.image (by rw [md]; decide)
  rw [md, if_pos (show level .made = 0 from rfl)] at im
  have sp := (W.tidy.fine hC ha na).spent _ _ _ ht sh.1
  rw [self] at sp
  refine turns_stage W M hC ht eγ (cm trivial) hτ hk hT (onTry_addW _) le_rfl (by rw [md]; exact Nat.zero_le _)
    (H.toOpened md (mu := C.mu g a.transcript key) (.inr (cm rfl))) (.inr ⟨C.mu g a.transcript key, rfl, ⟨_, sp, rfl, fun j hj => .inr (dn j hj), rfl⟩, md⟩)
    ?_ (need fun _ => rfl)
  rw [onBox_map, box_next1 hk live hT _ _ md (M.1.room hG W hC sh.1.1 hk hT md (.inr (cm trivial))), PMF.pure_map, row,
    wave_pick_eq h32 h, htot]
  have e : (σ - (γ.extra C.no + V)) (.nonce τ) = (σ - γ.extra C.no) (.nonce τ) := by simp only [Pi.sub_apply, Pi.add_apply, z, add_zero]
  have : imageOf (g (.a key.rho)) (fun k => ((C.tot (.nonce τ) - (σ - γ.extra C.no) (.nonce τ)) k).2) = _ := imageOf_sub _ C.tot (σ - γ.extra C.no)
  rw [e] at im
  rw [this, im, show (key.pk (g (.a key.rho))).A = g (.a key.rho) from rfl, ← add_assoc, add_sub_cancel]; rfl
theorem turns_gv (h4 : C.at a.transcript = 4) (ts msg tot) : Turns g w s ds p γ l C key σ π (After g C a.transcript key) τ V l₁
    (Sim.one C.t.row key C.no ts msg tot (.testValue (C.c' g a.transcript key)) τ) := by
  have need {n} (h : τ ∈ C.live' g a.transcript key → n = 2) : After g C a.transcript key τ n := ⟨by omega, fun _ => h, by omega⟩
  have self : a.transcript.upto (C.len + 4) = a.transcript := h4 ▸ Crowd.upto_at (W.tidy.fine hC ha na).under.1
  unfold Sim.one; dsimp only
  cases hc : C.c' g a.transcript key τ with
  | none => exact turns_none M rfl fun _ _ _ _ => need fun h' => absurd hc (live'_ts h').2
  | some c =>
    have h := (live'_ts (mem_live' hc)).1
    obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht ha na sh h
    have lv := (pre k hk T hT).2.1 h4 (mem_live' hc)
    rcases op : T.stage with _ | ⟨mu, v, q⟩ | _ | _ <;> rw [op] at lv <;> try cases lv
    have hq := ((H.opened _ _ _ op).resolve_left (not_came W hC ha na sh le_rfl h))
    have hq := (shut_pre W hC ha na sh hq h).2.trans
      (congrFun (Crowd.pick_congr g key (Crowd.rep_pre (a.transcript.pre_upto _) (Crowd.at_upto (by omega)).ge (by decide))) τ)
    refine turns_stage W M hC ht eγ (shut_at W hC ha na sh dn le_rfl (by omega) (by decide) h trivial) hτ hk hT (onTry_addGv _)
      (by show 1 ≤ 2; decide) (by rw [op]; show 1 ≤ 2; decide)
      (H.toGated op (.inr (shut_at W hC ha na sh dn (by decide) h4.ge (by decide) h (by rw [self]; exact ⟨hq, hc⟩)))) (.inl rfl) ?_ (need fun _ => rfl)
    rw [Option.elim, onBox_map, box_next2 hk live hT c op, PMF.pure_map, row]; rfl
theorem turns_acc (h5 : C.at a.transcript = 5) (ts msg tot) : Turns g w s ds p γ l C key σ π (After g C a.transcript key) τ V l₁
    (Sim.one C.t.row key C.no ts msg tot (.accept (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum)) τ) := by
  have need {n} (h : τ ∈ C.live' g a.transcript key → C.c' g a.transcript key τ = C.c g a.transcript key τ → n = 3) : After g C a.transcript key τ n :=
    ⟨by omega, by omega, fun _ => h⟩
  have self : a.transcript.upto (C.len + 5) = a.transcript := h5 ▸ Crowd.upto_at (W.tidy.fine hC ha na).under.1
  unfold Sim.one; dsimp only
  by_cases lv : τ ∈ C.live' g a.transcript key
  swap
  · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]
    exact turns_none M rfl fun _ _ _ _ => need fun h' => absurd h' lv
  have h := (live'_ts lv).1
  obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht ha na sh h
  have l2 := (pre k hk T hT).2.2 h5 lv
  obtain ⟨gv, hgv⟩ : ∃ gv, gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ = some gv := ⟨_, by rw [gvOf, (idxOf?_get lv).1]; rfl⟩
  rw [hgv, Option.elim]
  rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at l2 <;> try cases l2
  obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ e
  obtain ⟨hq, hc⟩ := (shut_pre W hC ha na sh (cm.resolve_left (not_came W hC ha na sh (by decide) h)) h).2
  have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
  rw [Crowd.pick_congr g key (Crowd.rep_pre (a.transcript.pre_upto _) (by omega) (by decide))] at hq
  rw [c'_pre (a.transcript.pre_upto _) a4.ge] at hc
  by_cases same : q.map (·.c) = some c
  · obtain ⟨q₀, rfl, rfl⟩ := Option.map_eq_some_iff.1 same
    have bk : (σ - (γ.extra C.no + V)) .key = keyAndGram k.cls.row k.s := by
      have z : (γ.extra C.no + V) .key = 0 := by_contra fun n => by obtain ⟨_, e | e, -⟩ := M.2.1.calm _ n <;> cases e
      rw [Pi.sub_apply, z, sub_zero, M.2.1.whole, boxKey, hk]; rfl
    refine turns_stage W M hC ht eγ (shut_at W hC ha na sh dn le_rfl (by omega) (by decide) h trivial) hτ hk hT ?_ (by decide)
      (by rw [e]; show 2 ≤ 3; decide) (to_done H e bk (shut_at W hC ha na sh dn (by decide) h5.ge le_rfl h (by rw [self]; exact ⟨hc, hgv⟩)))
      (.inl rfl) ?_ (need fun _ _ => rfl)
    · split_ifs
      exacts [onTry_addZ _ _ _, onTry_zero]
    · rw [onBox_map, box_next3 hk live hT e, PMF.pure_map, row]
      split_ifs <;> rfl
  · refine turns_none M (by rw [onBox_map, next3_other hk live hT e same, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ t => ?_))
    exact absurd (by rw [hq]; exact t.symm.trans hc) same
end MoulinHelped.Adaptive.UpBrief
