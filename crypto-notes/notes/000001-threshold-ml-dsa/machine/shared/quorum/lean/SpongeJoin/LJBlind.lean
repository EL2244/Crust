import Adaptive.JBlind
import SpongeJoin.LJRel
import SpongeJoin.LJBlindB
/-! What depends on ML-KEM or on the pad in Adaptive/JBlind, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable [Kit]
section
variable {W : Num → Com} {β : Num → List Nat} {h : ∀ d, (W d).Fit} {h' : ∀ d, (rebad W β d).Fit} {o : Ops}
theorem b_call : Ora.call o (setup _ h') = Ora.call o (setup W h) := by rw [setup_rebad (h := h)]; exact bl_call
theorem b_after : after (setup _ h') o = after (setup W h) o := by funext P l; unfold after; rw [b_call (h := h)]
theorem b_logged (l) : ∀ P, logged (setup _ h') o P l = logged (setup W h) o P l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons c l ih => intro P; rw [logged, logged, ih, b_call (h := h)]
theorem b_loud (l) : ∀ P, Loud (setup _ h') o P l = Loud (setup W h) o P l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons c l ih => intro P; rw [Loud, Loud, ih, b_call (h := h)]
theorem b_linked {E Ω R w keys t b Q P x} (a : Linked (setup W h) E W Ω R w keys t b Q P x) (c : ((setup _ h').par P.hd).C P.i = false) :
    Linked (setup _ h') E (rebad W β) Ω R w keys t b Q P x := by
  have k := st_after_keeps (o := opsOf Ω E) Q.calls P a.started.inv
  refine ⟨⟨a.started.task, a.started.who, a.started.bytes, a.started.fresh, b_sinv a.started.inv c, a.started.nonce⟩, ?_, ?_, ?_, trivial, ?_, ?_, ?_, ?_,
    a.born, ?_, ?_, ?_⟩ <;> simp only [b_after (h := h), b_logged (h := h), b_loud (h := h)]
  · exact a.rep
  · exact b_sinv a.inv (by rw [k.2.1, k.2.2.2.1]; exact c)
  · obtain ⟨rp, a1, a2⟩ := a.box
    exact ⟨rp, a1, a2.same, a2.cts, a2.sv, a2.sk, a2.rk, a2.seeds, a2.pk, a2.dk, a2.psk⟩
  · exact a.face
  · exact a.rid
  · exact a.first
  · exact a.wrote
  · exact a.begun
  · exact a.said
  · exact a.loud
theorem refines_clean {code Rep} (hR : Refines code fits Rep) : Refines code fits (Clean' Rep) where
  make := hR.make
  hear := hR.hear
  checked := hR.checked
  cost := hR.cost
  call W h O o T N e he inp msg s b1 b2 := by
    have k := hR.call _ (fit_clean h) O o T N e he inp msg s b1 b2
    simp only [clean_eq h, b_call (h := h)] at k ⊢
    exact ⟨k.1, fun P r => b_acts (k.2 P r)⟩
  start W h O o T N d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 := by
    have k := hR.start _ (fit_clean h) O o T N d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6
      (fun y z => let v := h7 y z; ⟨⟨v.1.key, v.1.share, v.1.pk⟩, v.2⟩) h8 h9 h10
    have e1 : taskOf e i d d' (rebad W (fun _ => []) d) (rebad W (fun _ => []) d') file inp = taskOf e i d d' (W d) (W d') file inp := rfl
    have e2 : comDescrOf (rebad W fun _ => []) = comDescrOf W := rfl
    have e3 : fits (setup _ (fit_clean h)) = fits (setup W h) := rfl
    have e4 : Ora.hello o (setup _ (fit_clean h)) = Ora.hello o (setup W h) := rfl
    have e5 : ∀ hd, keyPlaces ((setup _ (fit_clean h)).par hd) = keyPlaces ((setup W h).par hd) := fun _ => rfl
    simp only [clean_eq h, e1, e2, e3, e4, e5] at k ⊢
    split
    · next z => rw [z] at k; exact k
    · next z =>
      rw [z] at k
      dsimp only at k
      generalize (if e = Entry.join then newId i else oldId i) = me at k ⊢
      split
      · next c => rw [if_pos c] at k; exact b_acts k
      · next c => rw [if_neg c] at k; exact k
end
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {Ω : Pt → Big}
  {w w' : World Lang.Store} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim}

theorem refines_blind0 (hR : Refines code fits Rep) : ∃ Rep', Refines code fits Rep' ∧ Blind Rep' :=
  ⟨Clean' Rep, refines_clean hR, fun _ _ _ _ _ => rfl⟩
/-- A party without a key is corrupted. -/
theorem Rel.claim {W : Num → Com} {hW : ∀ d, (W d).Fit} {s t} {p : Id} (hB : Blind Rep) (h' : ∀ d, (corruption W p d).Fit)
    (r : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (hp : Honest W p) (e : w.ek p = none)
    (f : ∀ y ∈ w.files, y.1 ≠ p) (g : ∀ P ∈ w.procs, P.who ≠ p) :
    Rel (setup _ h') E (corruption W p) Ω (Rep (corruption W p) (setup _ h') (opsOf Ω E)) w s { t with eks := E2E.upd t.eks (party p) none } b gs fs u := by
  have eR : Rep (corruption W p) (setup _ h') (opsOf Ω E) = Rep W (setup W hW) (opsOf Ω E) := hB W _ _ _ _
  rw [eR]
  have pn : ∀ q : Id, q.2 < (W q.1).N → q ≠ p → party q ≠ party p := fun q a n z => n (st_party_inj hW a hp.1 z)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := r.counts
  refine ⟨r.shadow, r.flag, r.good, fun q e a y => r.made q e (honest_corruption.1 a).1 y, fun q a => ?_, ⟨r.files.1, fun y m => ?_⟩,
    fun q a => ?_, r.size, fun n Q a => ?_, r.inj, r.keys, fun y m h1 h2 => ?_, c1, c2, c3, c4, c5, ?_, c7⟩
  · by_cases y : q = p
    · subst y
      refine ⟨fun _ k => (by rw [e] at k; cases k), fun _ => (st_upd_eq ..).trans ?_⟩
      rw [e]; rfl
    · have k := r.claimed q fun n => a (honest_corruption.2 ⟨n, y⟩)
      exact ⟨k.1, fun n => (st_upd_ne _ _ (pn q n y)).trans (k.2 n)⟩
  · have k := r.files.2 y m
    refine ⟨honest_corruption.2 ⟨k.1, f (y.1, _, _) (r.files.1 ▸ List.mem_map_of_mem m)⟩, k.2.key, k.2.share, k.2.pk⟩
  · have k := r.disk q (honest_corruption.1 a).1
    exact ⟨k.1, fun y m => let j := k.2 y m; ⟨j.same, j.pk⟩⟩
  · obtain ⟨hq, k⟩ := r.procs n Q a
    have hq' : Honest (corruption W p) Q.who := honest_corruption.2 ⟨hq, g Q (List.mem_of_getElem? a)⟩
    refine ⟨hq', ?_⟩
    split at k
    · exact k
    · next P _ =>
      obtain ⟨y, g1, g2⟩ := k
      have f0 := facts hW hq g2.started
      have f1 : Facts (corruption W p) Q P := ⟨f0.run, f0.set, f0.all, f0.sign, f0.who⟩
      have l := b_linked (h' := h') g2 (f1.honest (hW := h') (j := P.i) (f0.who ▸ hq'))
      exact ⟨y, g1, l.stay (.refl b) rfl (fun _ m => m) (fun _ _ _ m => m) (fun _ m => m) fun _ m => m⟩
  · obtain ⟨n, Q, P, a1, a2, a3⟩ := r.log y m h1 h2
    exact ⟨n, Q, P, a1, a2, (b_logged (h := hW) (h' := h') Q.calls P).symm ▸ a3⟩
  · unfold past at c6 ⊢
    rw [show after (setup (corruption W p) h') (opsOf Ω E) = _ from b_after (h := hW) (h' := h')]
    exact c6
end Threshold.Moulin.Ora
