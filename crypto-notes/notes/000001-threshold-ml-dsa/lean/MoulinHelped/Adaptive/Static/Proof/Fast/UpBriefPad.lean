-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefPad`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefCalls
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefOpen
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (rows back Flat)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {γ : Gap G} {l l' : List Box.KeyState} {C : Crowd G}
  {key : KeyInfo} {σ V : OutputShares} {π : Party G → Vals} {a b : OnlineRun G} {S : Finset (Party G)} {K : Size} {p : Passed' G}

theorem onBox_pad (h : a.transcript.task = .batch S key K) (f x) (s : State G) : onBox G g (Sim.pad a f x s) l =
    (onBox G g (if f.holds (s.last a) ∧ s.Last a then Sim.calls a.transcript.task.row key a.own.1 (a.transcript.past.headD {}).request.1
      (a.transcript.past.headD {}).request.2 (s.secrets a) f.step else pure 0) l).bind fun r => (fixed g (State.ideal a f x
        { s with fast.extra := update s.fast.extra a.own.1 (s.fast.extra a.own.1 + r.1) })).map (·, r.2) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := h
  simp only [Sim.pad]
  split_ifs <;> simp only [onBox_bind, onBox_boxed]
variable (hG : G.Ok) (A : At g w s s₂ ds C key a b S K) (J : Joined g w s₂ ds p γ l) (Y : Sided g s₂ (w.crowds ds) γ l)
  (mk : s.fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1)) (up : s₂.Later s) (tags : s.tags = s₂.tags)
  (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) (H : HidesBatch g s C key σ π (γ.extra C.no) l)
include mk in
theorem done_of (h : s₂.Last a) : s.Done a.transcript := fun j hj => by
  rw [State.Marked, mk]
  by_cases e : j = a.party
  exacts [e ▸ List.mem_cons_self, List.mem_cons_of_mem _ (h j (mem_erase.2 ⟨e, hj⟩))]
include A J Y mk up in
theorem At.before (dn : s.Done a.transcript) (τ : ℕ) : TryMeets C key (Before g C a.transcript key) τ l := fun k hk T hT => by
  have W := A.well
  obtain ⟨σ, π, -, H⟩ := J.batch A.crowd A.task
  have most (h : τ ∈ C.ts a.transcript) : level T.stage ≤ C.at a.transcript - 3 := by
    have hb : τ ∈ C.ts b.transcript := A.same.2.1 ▸ h
    obtain ⟨k', hk', T', hT', X⟩ := H.tries τ ((tries_le W A.crowd A.run.1 A.run.2.1 A.run.2.2).1 τ hb)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk'); obtain rfl := Option.some.inj (Eq.trans (Eq.symm hT) hT')
    have no {n P Q} (h4 : 4 ≤ n) {m} (c : s₂.Came C τ n P ∨ s₂.Shut C τ m Q) : m < C.at a.transcript := by
      obtain ⟨d, u, dd, rfl, hτ, -⟩ := c.resolve_left fun c => not_came W A.crowd A.run.1 A.run.2.1 A.run.2.2 h4 hb (c.more up.tags)
      have hk := keeper W A.crowd A.run.1 A.run.2.1 A.run.2.2
      have m := dd b.party (u.t ▸ hk)
      have pre := pre_of_marked W A.crowd A.run.1 A.run.2.1 A.run.2.2 (up.marks _ _ m) u hτ hb
      rw [← A.same.2.1] at pre
      refine (Crowd.at_mono pre).lt_of_ne fun e => ?_
      obtain rfl : d = a.transcript := pre.eq (.refl _) (by rw [u.length, A.under.length, e])
      have := W.shorts.once
      rw [mk, List.nodup_cons] at this
      exact this.1 (A.same.1 ▸ m)
    rcases e : T.stage with _ | _ | _ | _
    · exact Nat.zero_le _
    · have := no le_rfl (X.opened _ _ _ e); show 1 ≤ _; omega
    · have := no (by decide) (X.gated _ _ _ _ _ e).2.2; show 2 ≤ _; omega
    · have := no (by decide) (X.done e); show 3 ≤ _; omega
  have least {n} (h : AtLevel C key τ l n) : n ≤ level T.stage := by
    obtain ⟨k', hk', T', hT', h⟩ := h
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk'); obtain rfl := Option.some.inj (Eq.trans (Eq.symm hT) hT'); exact h
  refine ⟨fun h3 h => by have := most h; omega, fun h4 h => ?_, fun h5 h => ?_⟩
  · have a3 : C.at (a.transcript.upto (C.len + 3)) = 3 := Crowd.at_upto (by omega)
    have := least (((A.noted Y _ (A.under.upto 3)).done (A.done mk dn (by decide) (by omega))).2.1 a3 τ
      (by rw [Crowd.ts_pre (a.transcript.pre_upto _) a3.ge]; exact (live'_ts h).1))
    have := most (live'_ts h).1; omega
  · have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
    have := least (((A.noted Y _ (A.under.upto 4)).done (A.done mk dn (by decide) (by omega))).2.2.1 a4 τ
      (by rwa [live'_pre (a.transcript.pre_upto _) a4.ge]))
    have := most (live'_ts h).1; omega
include hG A J Y mk up tags eγ H in
theorem At.calls (h3 : 3 ≤ C.at a.transcript) (last : s₂.Last a) : ∃ V l', onBox G g (Sim.calls a.transcript.task.row key C.no (a.transcript.past.headD {}).request.1
    (a.transcript.past.headD {}).request.2 ((s₂.less γ l).secrets (a.less γ)) (C.briefSent g a.party a.transcript key).step) l = PMF.pure (V, l') ∧
    Mid g w s ds p γ l C key σ π V l' ∧ ∀ τ < 32, TryMeets C key (After g C a.transcript key) τ l' := by
  have dn := done_of mk last
  have J' := J.grow up fun _ _ j d hj _ => .inl (State.Tagged.more hj (tags ▸ fun _ m => m))
  have M : Mid g w s ds p γ l C key σ π 0 l := ⟨(more_zero _).symm ▸ J', (add_zero (γ.extra C.no)).symm ▸ H, .refl⟩
  obtain ⟨e1, e2, -⟩ := A.same
  rw [calls_eq, A.t]
  refine loop M _ (fun τ _ => A.before J Y mk up dn τ) fun τ h32 V l₁ M z pre => ?_
  rw [e2] at dn pre ⊢
  unfold Crowd.briefSent
  rcases hn : C.at b.transcript with _ | _ | _ | _ | _ | _ | n
  iterate 3 rw [e2] at h3; omega
  · have o : b.transcript.past.headD {} = C.rep b.transcript 3 := by
      have := past_rep (e2 ▸ A.under) (show 0 < C.at b.transcript by omega)
      rw [hn] at this; rw [← this]; cases b.transcript.past <;> rfl
    rw [o]
    refine turns_w hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn h32 z ?_
    rw [A.totals' (y := .nonce τ) hG eγ rfl nofun, A.totals (y := .nonce τ) nofun nofun]
  · exact turns_gv hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn ..
  · exact turns_acc hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn ..
  · exact turns_none M rfl fun _ _ _ _ => ⟨by omega, by omega, by omega⟩
include hG A Y mk eγ in
theorem At.shift (hn : C.at a.transcript = 6) (last : s₂.Last a) (M : Mid g w s ds p γ l C key σ π V l')
    (bare : (σ - (γ.extra C.no + V)) .macKeys = 0 ∧ (σ - (γ.extra C.no + V)) .part = 0) :
    let gv := gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum
    let f := sentShut C.t a.party (C.c' g a.transcript key) (C.live' g a.transcript key) (C.rep a.transcript 5).sum (C.rep a.transcript 6).sum
    let s₃ := s₂.less (more γ C.no V) l'; let a' := a.less (more γ C.no V)
    ∃ δ : Flat, ∀ u : Flat, all s₃ a' f + s₃.macMask a' (nth (u + δ)) (.release gv) = all s₂ a f + s₂.macMask a (nth u) (.release gv) := by
  intro gv f s₃ a'
  have dn := done_of mk last
  have ex : (more γ C.no V).extra C.no = γ.extra C.no + V := update_self ..
  have eγ' : more γ C.no V C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j) := eγ
  obtain ⟨fits, zero⟩ := A.shut (l := l') (c := C.c' g a.transcript key) (live := C.live' g a.transcript key) (y := (C.rep a.transcript 5).sum)
    (z := (C.rep a.transcript 6).sum) eγ' ex bare
  have se : shutting a.transcript gv = C.live' g a.transcript key := shutting_eq A.under hn _
  have facts {n τ} (h : (C.live' g a.transcript key)[n]? = some τ) (cl : Clear s₂ a.transcript gv n) : accOn C.t.row gv τ (σ - (γ.extra C.no + V)) = 0 ∧
      (accOn C.t.row gv τ C.tot = 1 → signZ (fun _ => some ((C.c' g a.transcript key τ).getD 0)) (σ - (γ.extra C.no + V)) τ = 0) := by
    have lv := List.mem_of_getElem? h
    have c := A.clear Y hn (A.done mk dn (by decide) (by omega)) (A.done mk dn (by decide) (by omega)) h cl
    have a5 : C.at (a.transcript.upto (C.len + 5)) = 5 := Crowd.at_upto (by omega)
    have pre := a.transcript.pre_upto (C.len + 5)
    have e3 := Crowd.rep_pre (C := C) pre (k := 3) (by omega) (by decide)
    obtain ⟨k', hk', T', hT', lvl⟩ := M.2.2.2.2 C key τ 3 (((A.noted Y _ (A.under.upto 5)).done (A.done mk dn (by decide) (by omega))).2.2.2 a5 τ
      (by rwa [live'_pre pre (by omega)]) (by rw [c'_pre (C := C) pre (by omega), Crowd.c_congr g key e3]; exact c.1))
    obtain ⟨-, k, T, hk, -, -, hT, X⟩ := M.try hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 (τ := τ)
      (by rw [← A.same.2.1]; exact (live'_ts lv).1)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hk) hk'); obtain rfl := Option.some.inj (Eq.trans (Eq.symm hT) hT')
    exact A.opened hn lv X lvl c.2
  have acc (τ) : accOn C.t.row gv τ (s₂.secrets a) = accOn C.t.row gv τ C.tot ∧
      accOn C.t.row gv τ (s₃.secrets a') = accOn C.t.row gv τ C.tot - accOn C.t.row gv τ (σ - (γ.extra C.no + V)) := by
    have e1 := A.totals (y := .noise τ) nofun nofun
    have e2 : s₃.secrets a' (.noise τ) = _ := A.totals' (y := .noise τ) (l := l') hG eγ' ex nofun
    rw [accOn, accOn, accOn, accOn, e2, e1, ← sum_sub_distrib]
    exact ⟨rfl, rfl⟩
  have get {n} (h : n < (C.live' g a.transcript key).length) : (C.live' g a.transcript key)[n]? = some ((C.live' g a.transcript key).getD n 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  refine ⟨_, shut_shift (s := s₂) (s' := s₃) (a := a) (a' := a') rfl (by rw [se]; exact A.live_len.2) (fun n h => ?_)
    (by rw [se]; exact fits) fun k h o => ?_⟩
  · rw [se] at h
    have cc : Clear s₃ a.transcript gv n ↔ Clear s₂ a.transcript gv n := clear_congr fun k hk =>
      A.notes Y (k := k) (by simp at hk; omega) (by simp at hk; omega) hn.le
    refine (and_congr cc Iff.rfl).trans (and_congr_right fun cl => ?_)
    rw [show a'.transcript = a.transcript from rfl, se, A.t, (acc _).1, (acc _).2, (facts (get h) cl).1, sub_zero]
  · rw [se] at h
    have lt : k / 1280 < (C.live' g a.transcript key).length := by omega
    have o2 := o.2
    rw [se, A.t, (acc _).1] at o2
    have := zero _ _ (get lt) ((facts (get lt) o.1).2 o2) (k % 1280) (Nat.mod_lt _ (by decide))
    rwa [Nat.div_add_mod] at this
include hG A Y mk eγ in
theorem At.agree (h3 : 3 ≤ C.at a.transcript) (h6 : C.at a.transcript ≤ 6) (last : s₂.Last a) (M : Mid g w s ds p γ l C key σ π V l')
    (m : ∀ τ < 32, TryMeets C key (After g C a.transcript key) τ l') : let f := C.briefSent g a.party a.transcript key
    let s₃ := s₂.less (more γ C.no V) l'; let a' := a.less (more γ C.no V)
    ∃ δ : Flat, ∀ u : Flat, let v := s₂.macMask a (nth u) f.step; let v' := s₃.macMask a' (nth (u + δ)) f.step
      all s₃ a' f + v' = all s₂ a f + v ∧ (C.at a.transcript < 6 → plainNote s₃ a' f + v' = plainNote s₂ a f + v) ∧
      (C.at a.transcript = 3 → plainNote s₂ a f + v = C.w g a.transcript key) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key,
        gvOf (C.live' g a.transcript key) (plainNote s₂ a f + v) τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot)) := by
  intro f s₃ a'
  have dn := done_of mk last
  set x := γ.extra C.no + V with hx
  have ex : (more γ C.no V).extra C.no = x := update_self ..
  have eγ' : more γ C.no V C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j) := eγ
  have off {y : Output} (h : ∀ τ, y ≠ .nonce τ ∧ y ≠ .noise τ) : x y = 0 := by_contra fun n => by
    obtain ⟨τ, e | e, -⟩ := M.2.1.calm _ n
    exacts [(h τ).1 e, (h τ).2 e]
  have bare : (σ - x) .macKeys = 0 ∧ (σ - x) .part = 0 := by
    simp only [Pi.sub_apply, M.2.1.bare.1, M.2.1.bare.2, off (y := .macKeys) fun _ => ⟨nofun, nofun⟩,
      off (y := .part) fun _ => ⟨nofun, nofun⟩, sub_zero, and_self]
  have got {τ} (h : τ ∈ C.ts a.transcript) : ∃ k T, HidesTry g s C key (σ - x) τ k T ∧ After g C a.transcript key τ (level T.stage) := by
    obtain ⟨hτ, k, T, hk, -, -, hT, X⟩ := M.try hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 (A.same.2.1 ▸ h)
    exact ⟨_, T, X, m τ (told_lt A.well.tidy A.crowd hτ) k hk T hT⟩
  have tot : Alike (update (s₂.secrets a) .part 0) (update C.tot .part 0) := fun y _ h => by
    by_cases e : y = .part
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, A.totals e h]
  have lin {f : Outgoing G OutputShares} (lin al z) := A.linear (f := f) (l := l') hG eγ' ex lin al bare.2 z
  have notes {k} (h1 hk) : s₃.fast.notes.lookup (back a.transcript k) = _ := A.notes Y (k := k) h1 hk h6
  rcases hn : C.at a.transcript with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [f, Crowd.briefSent, hn]
  iterate 3 omega
  · obtain ⟨e1, e2⟩ := lin (lin_sentW (g (.a key.rho)) (C.ts a.transcript) ((C.pool g key).on (C.ts a.transcript))) (fun _ _ h => sentW_alike h _ _ _) (sentW_zero _ fun τ h => by
      obtain ⟨k, T, X, lv⟩ := got h
      have := lv.1 hn h
      exact (X.image (by omega)).trans (if_neg (by omega)))
    refine ⟨0, fun u => ⟨congrArg (· + _) e1, fun _ => congrArg (· + _) e2, fun _ => (add_zero _).trans ?_, nofun⟩⟩
    rw [plainNote, sentW_alike tot]
    funext k; simp [sentW, briefSent, Crowd.w, signW, cut, fieldW, imaged, ofQ]
  · obtain ⟨e1, e2⟩ := lin (lin_sentGv C.t (C.pool g key).maskedKey (C.c' g a.transcript key) (C.ts a.transcript) (C.live' g a.transcript key) (C.rep a.transcript 4).sum) (fun _ _ h => sentGv_alike h _ _ _ _ _) (sentGv_zero bare fun τ h => by
      obtain ⟨k, T, X, lv⟩ := got (live'_ts h).1
      have := lv.2.1 hn h
      rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at this <;> try cases this
      obtain ⟨-, z, cm⟩ := X.gated _ _ _ _ _ e
      have hb : τ ∈ C.ts b.transcript := A.same.2.1 ▸ (live'_ts h).1
      have hc := (shut_pre A.well A.crowd A.run.1 A.run.2.1 A.run.2.2
        (cm.resolve_left (not_came A.well A.crowd A.run.1 A.run.2.1 A.run.2.2 (by decide) hb)) hb).2.2
      rw [← A.same.2.1, show a.transcript.upto (C.len + 4) = a.transcript from (show C.at a.transcript = 4 from hn) ▸ Crowd.upto_at A.under] at hc
      rw [hc]; exact z)
    refine ⟨0, fun u => ⟨by rw [e1, add_zero u]; rfl, fun _ => by rw [e2, add_zero u]; rfl, nofun, fun _ τ h => ?_⟩⟩
    have := rows_one (1, 8) (fieldGv C.t (C.pool g key).maskedKey (C.c' g a.transcript key) (C.ts a.transcript) (C.rep a.transcript 4).sum (update C.tot .part 0))
      (idxOf?_get h).2 one_pos
    rw [one_mul, add_zero] at this
    rw [gvOf_mem _ h, plainNote, sentGv_alike tot, Pi.add_apply, Prod.fst_add, show (sentGv _ _ _ _ _ _).step = .testValue _ from rfl,
      veil_gv_fst, add_zero, sentGv, briefSent_sum, this]
    exact congrArg some ((add_zero _).trans (gvPoint_same (by simp) (by simp) (by simp) (by simp)))
  · obtain ⟨e1, e2⟩ := lin (lin_sentAcc C.t a.party (C.c' g a.transcript key) (C.live' g a.transcript key) (C.rep a.transcript 5).sum) (fun _ _ h => sentAcc_alike h _ _ _) (sentAcc_zero bare)
    have v (u) := veil_acc (s := s₂) (s' := s₃) (a := a) (a' := a') (u := u) rfl (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum)
      (notes le_rfl (by omega)) (notes (by decide) (by omega))
    exact ⟨0, fun u => ⟨by rw [e1, add_zero u]; exact congrArg _ (v _), fun _ => by rw [e2, add_zero u]; exact congrArg _ (v _), nofun, nofun⟩⟩
  · obtain ⟨δ, h⟩ := A.shift hG Y mk eγ hn last M bare
    exact ⟨δ, fun u => ⟨h u, by omega, nofun, nofun⟩⟩
  · omega
end MoulinHelped.Adaptive.UpBrief
