-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpBriefAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpBriefPad
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkLate
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Flat)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {γ : Gap G} {l l' : List Box.KeyState} {C : Crowd G}
  {key : KeyInfo} {a : OnlineRun G} {S : Finset (Party G)} {K : Size} {p q : Passed' G} {c : ℕ}

theorem sided_waits {cs} (Y : Sided g s cs γ l) {s' : State G} (e : s'.fast = { s.fast with waits := s'.fast.waits }) : Sided g s' cs γ l := by
  have Y' : Sided g { s with fast.waits := s'.fast.waits } cs γ l :=
    ⟨Y.extra, fun C hC S key K ht d u => let N := Y.noted C hC S key K ht d u; ⟨N.same, N.true, N.done⟩, Y.known, Y.drawn, Y.base⟩
  exact Y'.rise e .refl ⟨rfl, rfl, rfl⟩
theorem less_rise (r : Rises (G := G) l l') : s.less γ l = s.less γ l' := by simp only [State.less, r.2.1]
theorem flew_less {f k v} {γ' : Gap G} (e : γ'.pts = γ.pts) : (s.less γ' l).flew c (a.less γ) f k v =
    ((s.flew c a f k v).1, (s.flew c a f k v).2.less γ' l) := by
  simp only [State.flew, State.less, List.map_set, OnlineRun.less, e]
theorem flew_later (ha : s.runs[c]? = some a) {s' : State G} (e : s'.runs = s.runs ∧ s'.tags = s.tags ∧ s'.sessions = s.sessions ∧
    s'.fast.drawn = s.fast.drawn) (m : ∀ j d, s.Marked j d → s'.Marked j d) (f k v) : s.Later (s'.flew c a f k v).2 :=
  ⟨by show ∀ b ∈ s.runs, ∃ b' ∈ s'.runs.set c _, _; rw [e.1]; exact keeps_set ha rfl rfl id, e.2.1 ▸ fun _ => id, e.2.2.1 ▸ fun _ => id, m, e.2.2.2⟩
theorem joined_same {s' : State G} (J : Joined g w s ds p γ l) (m : s.Later s') (e : s'.tags = s.tags) : Joined g w s' ds p γ l :=
  J.grow m fun _ _ _ _ hj _ => .inl (State.Tagged.more hj (e ▸ fun _ m => m))

theorem pad_link (hG : G.Ok) (J : Joined g w s₂ ds p γ l) (Y : Sided g s₂ (w.crowds ds) γ l) (hC : (w.crowds ds)[C.no]? = some C)
    (ht : C.t = .batch S key K) (ha : s₂.runs[c]? = some a) (na : a.own.1 = C.no) (u : C.Under a.transcript) (sh : C.Short a.transcript)
    (h6 : C.at a.transcript ≤ 6) (x : Vals) (k) : let f := C.briefSent g a.party a.transcript key
    (∀ r ∈ (fixed g (State.ideal a f x s₂)).support, Well w g (r.2.flew c a f k r.1).2 ds) →
    Covers g w ds p ((fixed g (State.ideal a f x s₂)).map fun r => r.2.flew c a f k r.1)
      ((onBox G g (Sim.pad (a.less γ) f x (s₂.less γ l)) l).map fun r => (r.1.2.flew c (a.less γ) f k r.1.1, r.2)) := by
  intro f W
  rw [onBox_pad (a := a.less γ) (u.t.trans ht), fixed_ideal]
  rw [fixed_ideal] at W
  by_cases hf : f.holds (s₂.last a)
  swap
  · have later := flew_later ha (s' := s₂) ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => id) f k 0
    rw [if_neg hf, if_neg fun h => hf h.1, onBox_pure, PMF.pure_bind, fixed_ideal, if_neg (by exact hf), PMF.pure_map, PMF.pure_map, PMF.pure_map]
    simp only [add_zero, update_eq_self]
    show Covers g w ds p _ (PMF.pure ((s₂.less γ l).flew c (a.less γ) f k 0, l))
    rw [flew_less rfl]
    exact covers_pure (joined_same J later rfl) (sided_waits Y rfl)
  rw [if_pos hf] at W ⊢
  let post (u : Flat) := told s₂ a f x (message s₂ a f (nth u)) (noted s₂ a f (nth u))
  let fin (u : Flat) := ((post u).2.flew c a f k (post u).1).2
  have well (u) : Well w g (fin u) ds := W _ ((PMF.mem_support_map_iff ..).2 ⟨u, PMF.mem_support_uniformOfFintype u, rfl⟩)
  have mk (u) : (fin u).fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1) := rfl
  have later (u) : s₂.Later (fin u) := flew_later ha (s' := (post u).2) ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ m => List.mem_cons_of_mem _ m) ..
  have A (u) : At g w (fin u) s₂ ds C key a { a with log := (f, { sum := (post u).1 }) :: a.log } S K :=
    ⟨well u, hC, ht, ⟨List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1), na, sh⟩, ⟨rfl, rfl, rfl⟩,
      (map_set_same (a' := { a with log := (f, { sum := (post u).1 }) :: a.log }) _ ha rfl).symm, Y.extra.1⟩
  obtain ⟨σ, π, eγ, H⟩ := (joined_same J (later 0) rfl).batch hC ht
  obtain ⟨V, l', e, M, m, z⟩ : ∃ V l', onBox G g (if f.holds (s₂.last a) ∧ s₂.Last a then Sim.calls a.transcript.task.row key a.own.1
      (a.transcript.past.headD {}).request.1 (a.transcript.past.headD {}).request.2 ((s₂.less γ l).secrets (a.less γ)) f.step else pure 0) l = PMF.pure (V, l') ∧
      Mid g w (fin 0) ds p γ l C key σ π V l' ∧ (s₂.Last a → ∀ τ < 32, TryMeets C key (After g C a.transcript key) τ l') ∧ True := by
    by_cases last : s₂.Last a
    · obtain ⟨V, l', e, M, m⟩ := (A 0).calls hG J Y (mk 0) (later 0) rfl eγ H sh.1.2 last
      exact ⟨V, l', by rw [if_pos ⟨hf, last⟩, na]; exact e, M, fun _ => m, trivial⟩
    · exact ⟨0, l, by rw [if_neg fun h => last h.2]; rfl, ⟨(more_zero _).symm ▸ joined_same J (later 0) rfl, (add_zero (γ.extra C.no)).symm ▸ H, .refl⟩,
        fun h => absurd h last, trivial⟩
  set γ₁ := more γ C.no V
  have e3 : ({ s₂.less γ l with fast.extra := update (s₂.less γ l).fast.extra a.own.1 ((s₂.less γ l).fast.extra a.own.1 + V) } : State G) =
      s₂.less γ₁ l' := by rw [na, less_rise M.2.2]; rfl
  erw [e]
  rw [PMF.pure_bind]
  dsimp only
  rw [show (a.less γ).own.1 = a.own.1 from rfl, e3, fixed_ideal, if_pos (by exact hf)]
  obtain ⟨δ, hδ⟩ : ∃ δ : Flat, ∀ u : Flat, let v := s₂.macMask a (nth u) f.step
      let v' := (s₂.less γ₁ l').macMask (a.less γ₁) (nth (u + δ)) f.step
      message (s₂.less γ₁ l') (a.less γ) f (nth (u + δ)) = message s₂ a f (nth u) ∧ (s₂.Last a →
      (C.at a.transcript < 6 → plainNote (s₂.less γ₁ l') (a.less γ₁) f + v' = plainNote s₂ a f + v) ∧
      (C.at a.transcript = 3 → plainNote s₂ a f + v = C.w g a.transcript key) ∧ (C.at a.transcript = 4 → ∀ τ ∈ C.live' g a.transcript key,
        gvOf (C.live' g a.transcript key) (plainNote s₂ a f + v) τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g a.transcript key τ).getD 0) τ C.tot))) := by
    by_cases last : s₂.Last a
    · obtain ⟨δ, h⟩ := (A 0).agree hG Y (mk 0) eγ sh.1.2 h6 last M (m last)
      refine ⟨δ, fun u => ⟨?_, fun _ => (h u).2⟩⟩
      rw [message, message, if_pos last, if_pos (by exact last)]
      exact congrArg (· - _) (h u).1
    · exact ⟨0, fun u => ⟨by rw [message, message, if_neg last, if_neg (by exact last), add_zero], fun h => absurd h last⟩⟩
  intro F F' h
  simp only [Up.mean_map]
  refine mean_shift δ fun u => ?_
  let γ₂ : Gap G := { γ₁ with notes := noted (s₂.less γ₁ l') (a.less γ) f (nth (u + δ)) }
  have J₂ : Joined g w (fin u) ds p γ₂ l' :=
    let J := joined_same M.1 (s' := fin u) ⟨fun b hb => by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
      exact keeps_set (s := fin 0) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (a' := { a with log := (f, { sum := (post u).1 }) :: a.log })
        rfl rfl id b hb |>.imp fun b' h => ⟨by have := h.1; rwa [show (fin 0).runs = s₂.runs.set c _ from rfl, List.set_set] at this, h.2⟩,
      fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl
    ⟨J.rids, J.due, J.hides, J.keys, J.counted⟩
  have Y₂ : Sided g (fin u) (w.crowds ds) γ₂ l' := sided_step Y (well u).tidy hC ht (A 0).under M.2.2 ⟨rfl, rfl⟩ (mk u) rfl rfl ⟨rfl, rfl⟩ fun last => by
    obtain ⟨h1, h2, h3⟩ := (hδ u).2 last
    have lv {τ n} (hτ : τ ∈ C.ts a.transcript) (h : ∀ y, After g C a.transcript key τ y → y = n) : AtLevel C key τ l' n := by
      obtain ⟨hτ, k, T, hk, -, -, hT, -⟩ := M.try hG (well 0) hC ht (A 0).run.1 na sh hτ
      exact ⟨k, hk, T, hT, (h _ (m last τ (told_lt (well 0).tidy hC hτ) k hk T hT)).ge⟩
    exact ⟨h1, h2, h3, fun e τ hτ => lv hτ fun _ y => y.1 e hτ, fun e τ hτ => lv (live'_ts hτ).1 fun _ y => y.2.1 e hτ,
      fun e τ hτ t => lv (live'_ts hτ).1 fun _ y => y.2.2 e hτ t⟩
  refine (h _ _ γ₂ l' ((PMF.mem_support_map_iff ..).2 ⟨post u, (PMF.mem_support_map_iff ..).2
    ⟨u, PMF.mem_support_uniformOfFintype u, rfl⟩, rfl⟩) J₂ Y₂).trans_eq (congrArg F' (Prod.ext ?_ rfl))
  rw [(hδ u).1]
  exact (flew_less (s := (post u).2) (γ' := γ₂) rfl).symm
theorem brief_link (hG : G.Ok) {s₁ : State G} (J : Joined g w s₁ ds p γ l) (Y : Sided g s₁ (w.crowds ds) γ l)
    (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (ha : s₁.runs[c]? = some a) (na : a.own.1 = C.no)
    (u : C.Under a.transcript) (sh : C.Short a.transcript) (x : Vals)
    (W : ∀ r ∈ (fixed g (State.fastSettle midHooks c x (C.brief g a.party a.transcript key) s₁)).support, Well w g r.2 ds) :
    Covers g w ds p (fixed g (State.fastSettle midHooks c x (C.brief g a.party a.transcript key) s₁))
      (onBox G g (State.fastSettle Sim.hooks c x (C.brief g a.party a.transcript key) (s₁.less γ l)) l) := by
  obtain ⟨st, hd⟩ := brief_cases (g := g) (C := C) (i := a.party) (d := a.transcript) (key := key)
  set P := C.brief g a.party a.transcript key
  have called : (s₁.less γ l).called g (a.less γ) P = (s₁.called g a P).less γ l := less_foldl _ _ fun k share m => absurd m (st k share)
  have J' : Joined g w (s₁.called g a P) ds p γ l := joined_same J (grows_called P) (foldl_did_tags _ _).1
  have Y' : Sided g (s₁.called g a P) (w.crowds ds) γ l := Y.rise (foldl_did_side _ _) .refl ⟨rfl, rfl, rfl⟩
  rw [fixed_brief g (fun _ => rfl) x P s₁ ha] at W ⊢
  rw [onBox_brief g l x P _ (less_get ha), called]
  rcases hd with hd | ⟨-, h6, k, hd⟩ <;> rw [hd] at W ⊢
  · exact covers_pure J' Y'
  · exact pad_link hG J' Y' hC ht ((called_runs ..).symm ▸ ha) na u sh h6 x k fun r hr => W _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
theorem brief_hooks (c x) (P : PostCommit G Unit) : State.fastSettle midHooks c x P = State.fastSettle (plainHooks midWide State.ideal) c x P := by
  induction P with
  | ask z k ih => funext s; simp only [State.fastSettle, ih]; rfl
  | _ => rfl

theorem shortLinks_of (kept : Kept') : ShortLinks := by
  intro G g w s ds q p γ l x hG ⟨W, J, Y, _⟩ hx
  have keep := ((kept G g hG).2 w s ds W).2.2.2 x midWide State.ideal (fits_ideal g)
  cases x with
  | fastSign c ts msg x =>
    rw [answer_brief] at keep
    rw [answer_brief, answer_brief]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      rw [ha] at keep
      show Covers _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g (match a.result with | some (some pool) => _ | _ => _) l)
      dsimp only at keep
      rcases hk : a.result with _ | _ | pool
      · exact covers_pure J Y
      · exact covers_pure J Y
      rw [hk] at keep
      show Covers _ _ _ _ (fixed g (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _))
        (onBox G g (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _) l)
      dsimp only at keep
      split_ifs at keep ⊢ with ho
      swap
      · exact covers_pure J Y
      have hm := List.mem_of_getElem? ha
      obtain ⟨C, hC, F⟩ := W.tidy.runs a hm
      obtain ⟨-, h2, -, S, key, K, ht, k1, k2, k3, k4, -⟩ := F.kept pool hk
      obtain ⟨e, a3, sh⟩ := brief_open (i := a.party) (msg := msg) F.under.1 h2 k1 k2 k3 k4 ho.1.2.2.1
      have wv : (s.less γ l).briefed c (a.less γ) pool ts msg = (s.briefed c a pool ts msg).less γ l := by
        simp only [State.briefed, State.less, List.map_append, List.map_set]; rfl
      show Covers _ _ _ _ (fixed g (State.fastSettle _ _ _ (fastSigning a.transcript.task a.party pool ts msg) _))
        (onBox G g (State.fastSettle _ _ _ (fastSigning a.transcript.task a.party pool ts msg) _) l)
      rw [← brief_hooks, e] at keep
      rw [e, wv, less_runs, List.length_map]
      exact brief_link (a := a.short ts msg) (s₁ := s.briefed c a pool ts msg) (c := s.runs.length) hG (joined_same J ⟨fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl (fun _ => ⟨_, rfl⟩) b hb
        ⟨b', List.mem_append_left _ h1, h2⟩, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl) (Y.rise rfl .refl ⟨rfl, rfl, rfl⟩)
        (W.tidy.at_no hC) ht (briefed_get ..) (W.tidy.no_eq hC).symm (F.under.1.cons _) ⟨⟨by rw [ht], a3.ge⟩, sh⟩ x keep
  | fastNext c r x =>
    rw [answer_onward] at keep
    rw [answer_onward, answer_onward, show (s.less γ l).fast.waits = s.fast.waits from rfl]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      cases hw : s.fast.waits.lookup c with
      | none => exact covers_pure J Y
      | some k =>
        rw [ha, hw] at keep
        obtain ⟨a', ha', C, hC, ⟨sh, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (by
          obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hw; simp [e])
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        have u := (W.tidy.fine (W.tidy.at_no hC) (List.mem_of_getElem? ha) (W.tidy.no_eq hC).symm).under.1
        have hon : (s.less γ l).onward c (a.less γ) r = (s.onward c a r).less γ l := by
          simp only [State.onward, State.less, List.map_set]; rfl
        dsimp only at keep ⊢
        rw [← brief_hooks, brief_next u hd] at keep
        rw [brief_next u hd, hon]
        exact brief_link (a := a.on r) (s₁ := s.onward c a r) (c := c) hG (joined_same J ⟨keeps_set ha rfl rfl id, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl) (sided_waits Y rfl)
          (W.tidy.at_no hC) ht (onward_get ha r) (W.tidy.no_eq hC).symm (u.cons r)
          ⟨sh.1.of_pre (a.transcript.pre_cons r), (congrArg (·.fast) (Crowd.rep_pre (a.transcript.pre_cons r) sh.1.2 (by decide))).symm.trans sh.2⟩ x keep
  | _ => exact hx.elim nofun nofun
end MoulinHelped.Adaptive.UpBrief
