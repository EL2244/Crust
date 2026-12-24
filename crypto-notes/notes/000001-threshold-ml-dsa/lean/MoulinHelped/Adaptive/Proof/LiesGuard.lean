import MoulinHelped.Adaptive.Proof.LiesGuardFace
import MoulinHelped.Adaptive.Proof.LiesGuardLogs
/-! # Logs, true sums and the flag through all moves, and what they give at the end -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind)
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Gap
open MoulinHelped.Adaptive.Queue (Lie Fooled Logged Watch Onward lasts logged_heard)
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Brief.Box G}
  {C : Crowd G} {key : KeyInfo} {F : Flying G} {t : Truth G} {cs : List (Crowd G)} {fl : Bool} {y : OnlineMove G}

theorem Guard.watch (h : Guard g s cs t fl) : Watch g s cs fl := ⟨h.logged, h.flag⟩
/-- A move that forms no message. -/
theorem Guard.still (h : Guard g s cs t fl) (o : Onward s s') (m : ∀ j d, s'.Marked j d → s.Marked j d) (L : Logs g s' cs) : Guard g s' cs t fl :=
  have k : Watch g s' cs fl := List.append_nil cs ▸ h.watch.onward o fun j d e => .inl (m j d e)
  ⟨k.1, L, fun j d e => h.truth j d (m j d e), k.2⟩
theorem heard_of (hF : flightOf g s y = some F) (r : Option Vals) {P : State G → Prop}
    (h : ∀ z ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad r)) y s)).support, P z.2) : P (F.heard r).2 := by
  have one {o : Flying G ⊕ State G} (e : o.getLeft? = some F) : F.heard r ∈ (landing g (fixedPad r) o).support := by
    rw [Sum.getLeft?_eq_some_iff.1 e, landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl
  cases y with
  | fastSign c ts msg x => exact h _ (brief_lands g _ _ s c ts msg x ▸ one hF)
  | fastNext c v x => exact h _ (onward_lands g _ _ s c v x ▸ one hF)
  | _ => cases hF
theorem logs_enter (S : s.Shorts g cs) (L : Logs g s cs) (e : Entry G) :
    ∀ r ∈ (fixed g (State.enter mute e s)).support, r.2.Shorts g cs → Logs g r.2 cs := by
  intro r hr S'
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  subst hr
  have rr : ((s.add (e.run s u)).called g (e.run s u) e.flow).runs = s.runs ++ [e.run s u] := called_runs ..
  have side : ((s.add (e.run s u)).called g (e.run s u) e.flow).fast = s.fast := dids_side ..
  revert S'
  unfold State.ends; dsimp only; split
  · rename_i f k _
    intro S'
    have runs : ((((s.add (e.run s u)).called g (e.run s u) e.flow).sends s.runs.length (e.run s u) f k).2).runs =
        s.runs ++ [{ e.run s u with wait := some k, log := (f, f.body (e.run s u).own.2) :: (e.run s u).log }] := by
      show List.set _ _ _ = _
      rw [rr]; simp [Run.send]
    exact logs_add S L (fun C hC sh => absurd (S'.runs _ (runs ▸ List.mem_append_right _ List.mem_cons_self) C hC sh).1
      (Option.some_ne_none _)) runs side
  · rename_i q _
    refine fun _ => logs_add S L (a := (e.run s u).ready q) (inOrder_nil rfl) ?_ side
    show List.modify _ _ _ = _
    rw [rr, List.modify_eq_set_getElem?]; simp
  · exact fun _ => logs_add S L (inOrder_nil rfl) rr side

section
variable (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (L : Flies g s C key F) (J : Tied g w s ds p γ b b')
include W hC L
/-- The log of the run holds the challenges of its transcript. -/
theorem logged_test (lg : Logged g s (w.crowds ds)) (h5 : 5 ≤ C.at F.a.transcript) :
    ∃ y' ∈ F.a.log, y'.1.step = .testValue (C.c' g F.a.transcript key) := by
  have u := L.under.1
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨C', hC₁, u', S', key', K', ht', a, ha, pa, na, pre, y', hy', e⟩ := lg _ _ (marked_before W hC L (n := 4) (by omega) (by omega))
  obtain ⟨-, rfl⟩ := W.tidy.crowd_eq hC₁ hC u' (u.upto 4)
  obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
  rcases L.before with ⟨h3, -⟩ | ⟨x, r, hx, ea, sh, -⟩
  · omega
  have nx : x.own.1 = C'.no := (congrArg (·.own.1) ea).symm.trans L.no
  have px : x.transcript.Pre F.a.transcript := ea ▸ x.transcript.pre_cons r
  have a4 : C'.at (F.a.transcript.upto (C'.len + 4)) = 4 := Crowd.at_upto (by omega)
  obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ (L.under.2.1 L.forms.1.1).1
  obtain rfl := W.tidy.run_eq hC ha (List.mem_of_getElem? hx) (pa.trans (congrArg (·.party) ea)) na nx
    (.inr ⟨Crowd.Wave.of_pre ⟨sh.1.1, by omega⟩ pre, sh.1, τ, by
      rw [← Crowd.ts_pre pre (by omega), Crowd.ts_pre (F.a.transcript.pre_upto _) (by omega)]; exact hτ, by
      rw [Crowd.ts_pre px sh.1.2]; exact hτ⟩)
  refine ⟨y', ea ▸ hy', ?_⟩
  rw [e, ← (Crowd.c'_pre (F.a.transcript.pre_upto (C'.len + 4)) a4.ge).1]
  rcases sent_cases g C' F.a.party _ key (a4.ge.trans' (by decide)) (a4.le.trans (by decide)) with ⟨n, -⟩ | ⟨-, e⟩ | ⟨n, -⟩ | ⟨n, -⟩
  exacts [by omega, e ▸ rfl, by omega, by omega]
include J
theorem truth_heard (tr : Truthful g s (w.crowds ds) t) (r : Option Vals) :
    Truthful g (F.heard r).2 (w.crowds ds) (learn t (.inr ((F.less γ).call true))) := by
  intro j d m
  show ∃ C : Crowd G, _ ∧ _ ∧ ∃ S key K, _ ∧ (_ → ∀ τ ∈ _, ∀ n < 1536, (update t F.a.transcript _ d _).2 = _) ∧
    (_ → ∀ τ ∈ _, (update t F.a.transcript _ d _).1 = _)
  by_cases e : d = F.a.transcript
  swap
  · simp only [update_of_ne e]
    refine tr j d ?_
    change (marked F.a F.f r F.s).Marked j d at m
    unfold marked State.Marked at m; unfold State.Marked; rw [← L.side.1]
    split_ifs at m
    exacts [(List.mem_cons.1 m).resolve_left fun z => e (Prod.mk.inj z).2, m]
  subst e
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨n3, n4⟩ := L.note W J hC 0
  have st : ((F.less γ).call true).step = (C.briefSent g F.a.party F.a.transcript key).step := congrArg (·.step) L.sent
  simp only [update_self]
  refine ⟨C, hC, L.under.1, S, key, K, ht, fun n τ m k hk => Eq.trans ?_ (n3 n τ m k hk), fun n τ m => Eq.trans ?_ (n4 n τ m)⟩ <;>
    simp only [Crowd.briefSent, n] at st
  · rw [show Brief.real ((F.less γ).call true) b' 0 = 0 by rw [Brief.real, st]; rfl, add_zero]
  · have : (Brief.real ((F.less γ).call true) b' 0 ((C.live' g F.a.transcript key).idxOf τ)).1 = 0 := by
      rw [Brief.real, st]; exact if_neg (by simp)
    rw [Pi.add_apply, Prod.fst_add, this, add_zero]
theorem fooled_heard (h : Guard g s (w.crowds ds) t fl) (v : Vals)
    (k : Slips b' t ((F.less γ).call true) ∨ Tried t ((F.less γ).call true)) : Fooled g (F.heard (some v)).2 (w.crowds ds) := by
  have can : Canon g false C key (F.call false) := L.canon W.tidy hC J.extra
  have sg : stage F.f.step = C.at F.a.transcript - 3 := can.stage_eq
  have st : stage F.f.step = 2 ∨ stage F.f.step = 3 := k.elim (fun ⟨_, _, e⟩ => e.imp And.left And.left) fun e => .inr e.1
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨y', hy', ey⟩ := logged_test W hC L h.logged (by omega)
  have mk : marked F.a F.f (some v) F.s = { F.s with fast.marks := ((F.a.party, F.a.transcript), 0) :: F.s.fast.marks } :=
    if_pos (.inl rfl)
  refine ⟨C, hC, S, key, K, ht, { F.a with log := (F.f, { sum := v }) :: F.a.log }, ?_, L.no, stage F.f.step, mem_Icc.2 (by omega),
    F.a.transcript, L.under.1, by omega, .refl _, ?_, _, List.mem_cons_self, y', List.mem_cons_of_mem _ hy', _, ey,
    (lie_iff W hC L J h.truth).2 k⟩
  · rw [Flying.heard, mk]; exact set_has L.run _
  · rw [Flying.heard, mk]; exact List.mem_cons_self
end

theorem guards : Guards := by
  intro G g w s ds p γ b b' t fl hG W J h
  refine ⟨fun y hF r hr => ?_, fun y F r hF hx => ?_, fun e r hr W' => ?_, fun C => ?_⟩
  · obtain ⟨-, v, s', γ', e1, -, J'⟩ := calm_of truth G g w s ds p γ b b' y hG W J hF
    have o := (lasts G g s _ _ (fits_fixedPad g none)).1 y r hr
    have l := logs_answer W.shorts h.logs W.tidy hG _ (fits_fixedPad g none) y r hr
    rw [e1, PMF.mem_support_pure_iff] at hr
    subst hr
    exact h.still o (fun j d m => (J.keys j d).1 ((J'.keys j d).2 m)) l
  · obtain ⟨C, hC', key, L⟩ := flights G g w s ds y F hG W hF
    have hC : (w.crowds ds)[C.no]? = some C := L.no ▸ hC'
    have k : Watch g (F.heard r).2 (w.crowds ds) fl := List.append_nil (w.crowds ds) ▸
      h.watch.onward (heard_of hF r ((lasts G g s _ _ (fits_fixedPad g r)).1 y)) fun j d m =>
        (List.append_nil (w.crowds ds)).symm ▸ logged_heard hG W hF r j d m
    refine ⟨k.1, heard_of hF r (P := (Logs g · _)) (logs_answer W.shorts h.logs W.tidy hG _ (fits_fixedPad g r) y), truth_heard W hC L J h.truth r,
      fun e => (Bool.or_eq_true_iff.1 e).elim k.2 fun e => ?_⟩
    have e := of_decide_eq_true e
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (hx e)
    exact fooled_heard W hC L J h v (e.2.imp_left And.right)
  · refine h.still ((lasts G g s _ _ (fits_fixedPad g none)).2 e r hr) (fun j d m => ?_) (logs_enter W.shorts h.logs e r hr W'.shorts)
    unfold State.Marked at m ⊢
    rwa [(later_enter e r hr).2.1] at m
  · have k := h.watch.onward (cs' := [C]) (.refl _) fun _ _ => .inl
    have down {a : OnlineRun G} (ha : a ∈ s.runs) {C'} (e : C' ∈ (w.crowds ds ++ [C])[a.own.1]?) : C' ∈ (w.crowds ds)[a.own.1]? := by
      obtain ⟨C₁, h₁, -⟩ := W.tidy.runs a ha
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1] at e
    refine ⟨k.1, ⟨fun a ha C' e => h.logs.steps a ha C' (down ha e), fun c k hk a ha C' e =>
      h.logs.waits c k hk a ha C' (down (List.mem_of_getElem? ha) e)⟩, fun j d m => ?_, k.2⟩
    obtain ⟨C', hC', r⟩ := h.truth j d m
    exact ⟨C', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC').1).trans hC', r⟩
end MoulinHelped.Adaptive.Liar
