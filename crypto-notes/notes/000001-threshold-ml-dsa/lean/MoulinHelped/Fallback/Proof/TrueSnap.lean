import MoulinHelped.Fallback.Proof.TruePath
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open Correct
variable {G : Setup} {g : Oracles} {t : Task G} {w : World G} {s : State G} {ds : List (Due G)} {h : RoundLog G} {κ : PrepResult G} {I : SessionId G} {no : ℕ} {j : Party G}

/-- The crowd of commit number no stays C. -/
def Fixed (no : ℕ) (C : Crowd G) (z : St (later G g)) : Prop := z.2.2 = false → ∃ ds, Well z.1 g z.2.1 ds ∧ (z.1.crowds ds)[no]? = some C
theorem fixed_steady (hG : G.Ok) (no : ℕ) (C₀ : Crowd G) : Steady (strict G g) (Fixed no C₀) := by
  rintro x ⟨w, s, l⟩ h r hr kept
  obtain rfl : l = false := (Glob.step_above hr).2 kept
  obtain ⟨ds, W, L⟩ := h rfl
  obtain ⟨k1, k2, k3, k4⟩ := (kept_holds G g hG).2 w s ds W
  replace hr := ((parts G).1 (later G g) _ x w (s, false) strict_plain) ▸ hr
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨ds, k1 w' F.1 F.2.1, by rw [Up.crowds_congr F.2.1.passed]; exact L⟩
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    have W' := k4 y _ _ (fits_padded g) v hv
    exact ⟨ds, W', L⟩
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have R := k2 w' a κ I P
    have sane := P.sane
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, pw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, u, hu, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    split_ifs at hz R sane with lk
    · cases (PMF.mem_support_pure_iff ..).1 hz
      have W' := ((kept_holds G g hG).2 w' s ds R.well).2.2.1 a κ I _ _ R v hv
      exact ⟨ds, W', by rw [Up.crowds_congr pw]; exact L⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      by_cases sound : w'.Sound Task.plan a.transcript
      · simp only [strict, mode', sound, not_true, and_false, if_false, Nat.not_lt_zero, exists_false] at hq
        cases name_laws_pure.1 hq
        have R' := R sound (w'.secrets a κ) 0 0
        rw [show (w'.added a κ (w'.secrets a κ) 0 + fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from added_zero w' a κ] at R'
        have W' := ((kept_holds G g hG).2 _ s _ R'.well).2.2.1 a κ I _ _ R' v hv
        have len : ds.length = w'.committed.length := by rw [pw]; exact W.owes.length_eq
        refine ⟨_, W', ?_⟩
        rw [Up.crowds_with len, Up.crowds_congr pw, List.getElem?_append_left (List.getElem?_eq_some_iff.1 L).1]
        exact L
      · simp only [strict, mode', sound, not_false_eq_true, and_self, if_true] at hq
        cases (PMF.mem_support_pure_iff ..).1 hq
        cases kept
def dOn (t : Task G) (h : RoundLog G) (l : List (Broadcast G)) : Transcript G := ⟨(whole t h).afterCommit.task, l ++ (whole t h).afterCommit.past⟩
theorem numbered_eq (hw : w.Sane Task.plan) {no'} (h₁ : Numbered I no w) (h₂ : Numbered I no' w) : no = no' :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 h₁).1 hw.passed.1).1 (h₁.trans h₂.symm)
theorem crowd_of (hG : G.Ok) (W : Well w g s ds) (th : Through t h κ j w) (hI : (whole t h).sid = some I) (hn : Numbered I no w) :
    ∃ C, (w.crowds ds)[no]? = some C ∧ C.t = t.afterCommit ∧ C.told = κ.revealed ∧ C.len = (whole t h).afterCommit.past.length ∧
      ∀ l, C.Under (dOn t h l) ∧ C.at (dOn t h l) = l.length := by
  obtain ⟨c, a, ha, -, da, -, ka, -⟩ := th
  obtain ⟨no', D, x, hD, hp, en, len, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes (List.mem_of_getElem? ha) ka (da ▸ hI)
  obtain rfl : no = no' := numbered_eq W.sane hn (by rw [Numbered, List.getElem?_map, hp]; rfl)
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := (Up.owes_get W.owes hD).packed h; omega
  rw [da] at len' up'
  have ln : (Up.crowdOf w no D).len = (whole t h).afterCommit.past.length := len'.symm
  refine ⟨Up.crowdOf w no D, by rw [Up.crowds_get, hD]; rfl, ?_, (congrArg Entry.revealed en).symm, ln, fun l =>
    ⟨⟨by simp [ln, dOn], ?_⟩, by simp [Crowd.at, ln, dOn]⟩⟩
  · show D.base.afterCommit.task = _
    rw [← up']; exact Transcript.after_t _
  show _ = D.base.afterCommit
  rw [← up', ln, show D.base.afterCommit.past.length = (whole t h).afterCommit.past.length - 1 by omega]
  simp only [Transcript.upto, dOn, List.length_append]
  rw [show ∀ a b : ℕ, a + b - (b - 1) = a + (b - (b - 1)) by omega, List.drop_append]
  simp
variable (g) in
/-- The honest messages of rounds 2 and 5 are the true points. -/
def TrueIn (C : Crowd G) (key : KeyInfo) (d : Transcript G) (l : List (RoundSeen G)) : Prop := ∃ E : Party G → OutputShares,
  (∀ x, x ≠ .wideMask → x ≠ .part → secretOf C.t.parties C.t.f E x = C.tot x) ∧ ∀ j ∈ C.t.parties \ G.corrupt,
    (∀ sn ∈ l[1]?, (sn.messages j).toCoordinator = cut (0, 1536 * (C.ts d).length) (signW (g (.a key.rho)) (C.ts d) (E j))) ∧
    ∀ sn ∈ l[4]?, (sn.messages j).entry j = accPoints C.t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key)) (E j)
variable (t) in
def Snap (I : SessionId G) (key : KeyInfo) (told : ℕ → Option (ℕ → Moulin.Fp)) (d : Transcript G) (l : List (RoundSeen G)) (z : St (later G g)) : Prop := z.2.2 = false →
  ∃ no C, Numbered I no z.1 ∧ C.t = t.afterCommit ∧ C.told = told ∧ C.Under d ∧ C.at d = 3 ∧ TrueIn g C key d l ∧
    (2 ≤ l.length → ∀ j ∈ C.t.parties \ G.corrupt, z.2.1.Tagged j d) ∧ Fixed no C z
theorem tags_step {x : Move G} {z : St (later G g)} {r} (hr : r ∈ (step Task.plan (strict G g) x z).support) : z.2.1.tags ⊆ r.2.2.1.tags := by
  by_cases e : ∃ y, x = .online y
  · obtain ⟨y, rfl⟩ := e
    obtain ⟨u, hu, rfl⟩ := late_mem hr
    exact (spares_answer_mem y _ u hu).1.1
  · exact (spares_early (fun y e' => e ⟨y, e'⟩) hr fun _ => True).1.1
theorem snap_stays (hG : G.Ok) (key told d l) : Stays g (Snap t I key told d l) := fun x z hz r hr => ⟨reached_steady x z hz.1 r hr, fun un => by
  obtain ⟨no, C, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hz.2 ((Glob.step_above hr).2 un)
  exact ⟨no, C, h1.grows (grows_step hG (planned G hG) (glob hG (planned G hG) hz.1).sane hr).passed, h2, h3, h4, h5, h6,
    fun two j hj => let ⟨τ, hτ, e⟩ := h7 two j hj; ⟨τ, tags_step hr hτ, e⟩, fixed_steady hG no C x z h8 r hr⟩⟩
theorem own_eq {C : Crowd G} {a : OnlineRun G} (F : s.Fine g C a) {x} (hx : x ≠ .wideMask) (hx' : x ≠ .part) : a.own.2 x = C.E a.party x := by
  obtain ⟨u, hu⟩ := F.own
  rw [hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, Crowd.owns]
  split_ifs
  exacts [Function.update_of_ne hx' .., rfl]
theorem snap_of (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (hI : (whole t h).sid = some I)
    {l₀ : List (Broadcast G)} (three : l₀.length = 3) {l : List (RoundSeen G)} {m} {z : St (later G g)} {c : Party G → ℕ} (hz : Reached g z)
    (th : ∀ j ∈ t.afterCommit.parties \ G.corrupt, Through t h κ j z.1)
    (at' : ∀ j ∈ t.afterCommit.parties \ G.corrupt, At I (dAt (dOn t h l₀) l.dropLast) (some (⊤, logs l j)) j (c j) m z) :
    Snap t I key κ.revealed (dOn t h l₀) l z := fun un => by
  obtain ⟨ds, W, L, -⟩ := inv hG logged_carried hz un
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG (ok.after hG)
  obtain ⟨no, hn, -⟩ := at' j₀ hj₀
  obtain ⟨C, hC, ct, told, ln, un'⟩ := crowd_of hG W (th j₀ hj₀) hI hn
  obtain ⟨K', hK', -⟩ := Task.after_batch ht
  have cb := ct.trans hK'
  have cn : C.no = no := (W.tidy.crowds.2 no C hC).1
  have one (j) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : ∃ o : OutputShares, (∀ x, x ≠ .wideMask → x ≠ .part → o x = C.E j x) ∧ (∀ e sn, l[e]? = some sn → ∃ d f k,
      C.at d = 3 + e ∧ C.rep d 3 = C.rep (dOn t h l₀) 3 ∧ (C.flow g j d).head g = .send f k ∧ sn.messages j = f.body o) ∧
      (2 ≤ l.length → z.2.1.Tagged j (dOn t h l₀)) := by
    obtain ⟨no', hn', -, a, ha, rfl, own, da, hl⟩ := at' j hj
    obtain ⟨wt, lg, -⟩ := hl _ rfl
    have hC' : (z.1.crowds ds)[a.own.1]? = some C := by rw [own, numbered_eq W.sane hn' hn]; exact hC
    have F := fine_of W.tidy (List.mem_of_getElem? ha) hC'
    have dd : a.transcript = dOn t h ((l.dropLast.map (·.view.broadcast)).reverse ++ l₀) := by simp [da, dAt, dOn]
    have at₀ : C.at a.transcript = l.length - 1 + 3 := by rw [dd, (un' _).2]; simp [three]
    have up : a.transcript.upto (C.len + 3) = dOn t h l₀ := by
      rw [dd, ln]
      simp only [Transcript.upto, dOn, List.append_assoc]
      rw [List.drop_left' (by simp [three]; omega)]
    refine ⟨a.own.2, fun x hx hx' => own_eq F hx hx', fun e sn he => ?_, fun two => ?_⟩
    swap
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 wt
      exact up ▸ (W.tidy.wave_run (cn ▸ hC) (by rw [cb]) (F.wait k hk).1 (by omega) (ct ▸ hj)).1
    have lt := (List.getElem?_eq_some_iff.1 he).1
    have len : a.log.length = l.length := by simpa [logs] using congrArg List.length lg
    obtain ⟨y, hy⟩ : ∃ y, a.log[l.length - 1 - e]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨-, k, h2, h3⟩ := L a (List.mem_of_getElem? ha) C hC' wt _ y hy
    have dl := F.under.1.length
    rw [show a.transcript.past.length - (l.length - 1 - e + 0) = C.len + (3 + e) by omega] at h2
    refine ⟨_, y.1, k, Crowd.at_upto (by omega), ?_, h2, ?_⟩
    · rw [Crowd.rep, Crowd.rep, Transcript.reply_upto _ (by unfold Crowd.len; omega), ← Transcript.reply_upto a.transcript (n := C.len + 3) (by unfold Crowd.len; omega), up]
    · have : (a.log.map (·.2))[l.length - 1 - e]? = some (sn.messages a.party) := by
        rw [lg, logs, List.getElem?_reverse (by simp; omega), List.getElem?_map]
        simp only [List.length_map]
        rw [show l.length - 1 - (l.length - 1 - e) = e by omega, he]; rfl
      rw [List.getElem?_map, hy] at this
      exact (Option.some.inj this).symm.trans h3
  choose! E hE hF hT using one
  rw [← ct] at hE hF hT
  refine ⟨no, C, hn, ct, told, (un' _).1, by rw [(un' _).2, three], ⟨E, fun x hx hx' => total_congr fun j hj => hE j hj x hx hx', fun j hj => ⟨fun sn hs => ?_, fun sn hs => ?_⟩⟩,
    fun two j hj => hT j hj two, fun _ => ⟨ds, W, hC⟩⟩
  · obtain ⟨d, f, k, h1, h2, h3, h4⟩ := hF j hj 1 sn hs
    obtain ⟨st, e⟩ := (batch_head cb h3).2.2.1 h1
    rw [h4, e, Crowd.ts_congr h2]; rfl
  · obtain ⟨d, f, k, h1, h2, h3, h4⟩ := hF j hj 4 sn hs
    obtain ⟨st, e⟩ := (batch_head cb h3).2.2.2.1 h1
    rw [h4, e, Crowd.live_congr g key h2, Crowd.gv_congr g key h2]
    exact if_pos (mem_sdiff.1 hj).1
end MoulinHelped.Fallback.Link
