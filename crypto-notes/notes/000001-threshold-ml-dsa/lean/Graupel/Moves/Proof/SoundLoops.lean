import Graupel.Moves.Proof.SoundCore
import Graupel.Moves.Proof.SoundCalls
import Graupel.Moves.Proof.SoundLink
/-! # The loops of the seven rounds -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

theorem Must.cond {Q α σ : Type} {R : Q → Type} {H : Host R σ} {p p' : Prog Q R α} {P : α → σ → Prop} {t : σ} {c : Prop}
    {_ : Decidable c} (h : c → Must H p P t) (h' : ¬ c → Must H p' P t) : Must H (if c then p else p') P t := Must.ite h h'
theorem Still.label (h : Still w w') (me k : Number) : w'.v.label s (slot r me k) = w.v.label s (slot r me k) := by
  unfold slot; split <;> simp only [Vault.label, h.link, h.origin]
theorem join_again {v v' : Vault L kem} {rid : Digest} {b : Bool} (h : v'.inner = (v.join rid b).inner) :
    (v'.join rid b).inner = (v.join rid b).inner := by
  simp only [Vault.join] at h ⊢; rw [h]; simp
variable {q : Request L} {ek : Seat L → kem.EK} {b : Bool} (i : Inv C w) (hs : s ∉ w.v.fallen)
include i hs
variable {o : Role L} {rid view tid : Digest} {name : TagName} {P : Number → Prop}
omit hs in
theorem tags_must (hP : ∀ k, P k → o.q.Old k ∨ o.q.New k)
    (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o ∧ (name = .weights → z.view = some view)) :
    Must (serves C s r q ek b) (o.tags r P rid name view) (fun _ w' => Inv C w' ∧ Still w w' ∧ Even C s r w w' ∧
      ∃ e : Bool, (w'.g s r = (w.g s r).map fun z => { z with dealt := z.dealt || e }) ∧ (name ≠ .dealt → e = false)) w := by
  refine Must.each' ⟨i, .refl w, .refl w, false, by simp, fun _ => rfl⟩ fun k u ⟨i', st, ev, e, g, n⟩ => ?_
  refine Must.cond (fun p => (Must.map_iff ..).2 fun y u' h => ?_) fun _ => ⟨i', st, ev, e, g, n⟩
  obtain ⟨a, a', a'', g'⟩ := call_tag i' h ⟨hP k p.1, p.2⟩ fun f => by
    obtain ⟨z, ⟨z₁, z₂, z₃⟩, z₄, z₅⟩ := pre (f.anti st.toGrows)
    exact ⟨{ z with dealt := z.dealt || e }, ⟨by rw [g, z₁]; rfl, z₂, z₃⟩, z₄, z₅⟩
  refine ⟨a, st.trans a', ev.trans a'', e || decide (name = .dealt), ?_, fun m => by simp [n m, m]⟩
  rw [g', g, Option.map_map]; congr; funext z; simp [Bool.or_assoc]
theorem heard_must (hP : ∀ k, P k → o.q.Old k ∨ o.q.New k) (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o ∧ Tied w s r o) (t) :
    Must (serves C s r q ek b) (o.heard r P rid name view t) (fun ok w' => Inv C w' ∧ Quiet w w' ∧ (Fine C w' → ok → ∀ k, P k → k ≠ o.me →
      o.q.seat k ∉ w'.v.fallen → ∃ h, w'.v.label s (slot r o.me k) = some h ∧ Heard w' h rid name view o.me k)) w := by
  refine (Must.each (fun _ u => Inv C u ∧ Quiet w u) (fun k (y : Option Bool) u => (P k ∧ k ≠ o.me → y ≠ none) ∧ (Fine C u → y = some true →
    o.q.seat k ∉ u.v.fallen → ∃ h, u.v.label s (slot r o.me k) = some h ∧ Heard u h rid name view o.me k)) ⟨i, .refl w⟩
    fun k u ⟨i', st⟩ => ?_).map fun v u h => ⟨h.1.1, h.1.2, fun f ok k p n => (h.2 k).2 f ?_⟩
  · refine Must.cond (fun p => (Must.map_iff ..).2 fun y u' h => ?_) fun p => ⟨⟨i', st⟩, ⟨fun p' => (p p').elim, fun _ e => by cases e⟩,
      fun _ _ _ => id⟩
    obtain ⟨a, a', a''⟩ := call_test i' (st.still ▸ hs) h ⟨hP k p.1, p.2⟩ fun f => by
      obtain ⟨z, ⟨z₁, z₂⟩, z₄, z₅⟩ := pre (f.anti st.toGrows)
      exact ⟨z, ⟨st.g ▸ z₁, z₂⟩, z₄, z₅.mono st.le⟩
    refine ⟨⟨a, st.trans a'⟩, ⟨fun _ => by simp, fun f e => a'' f (Option.some.inj e)⟩, fun j y' _ m => ⟨m.1, fun f e n => ?_⟩⟩
    obtain ⟨h, l, m⟩ := m.2 (f.anti a'.toGrows) e (a'.still ▸ n)
    exact ⟨h, (a'.toStill.label ..).trans l, m.mono a'.le⟩
  · have := (h.2 k).1 ⟨p, n⟩; have := ok.2 k
    rcases e : v k with _ | _ | _ <;> simp_all
omit hs in
/-- The streams toward the parties that p marks, of which there is one. -/
theorem points_must {p : Party → Prop} {k : Party → Number} {pad : Party → Bool} {j₀ : Party} (h₀ : p j₀)
    (pre : Fine C w → ∃ z, At w rid o.me s r z ∧ z.o = o ∧ ∀ j, p j →
      ((o.me.val < 128 ∧ o.q.New (k j) ∧ pad j = decide ((k j).party ∉ low (L.t o.q.new)) ∧
        (o.q.seat (k j) ∉ w.v.fallen → ∃ h, w.v.link s r (k j) = some h ∧ Toward w h rid (k j) o.me)) ∨
      128 ≤ o.me.val ∧ o.q.Old (k j) ∧ pad j = decide (o.me.party ∉ low (L.t o.q.new)))) :
    Must (serves C s r q ek b) (whenever p fun j => keys (.point r o.me (k j) rid (pad j))) (fun _ w' => Inv C w' ∧ Soft C s r w w' ∧
      w'.g = w.g ∧ w'.v.link = w.v.link ∧ (Fine C w' → .joined rid ∈ w'.l ∧ w'.v.inner = (w.v.join rid (b ∧ o.me.val < 128)).inner)) w := by
  refine (Must.each (fun _ u => Inv C u ∧ Soft C s r w u ∧ u.g = w.g ∧ u.v.link = w.v.link ∧
      (Fine C u → u.v.inner = w.v.inner ∨ u.v.inner = (w.v.join rid (b ∧ o.me.val < 128)).inner))
    (fun j _ u => p j → Fine C u → .joined rid ∈ u.l ∧ u.v.inner = (w.v.join rid (b ∧ o.me.val < 128)).inner)
    ⟨i, .refl w, rfl, rfl, fun _ => .inl rfl⟩ fun j u ⟨i', st, g, l, n⟩ => ?_).mono
    fun v u h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.2 j₀ h₀⟩
  refine Must.cond (fun m => (Must.map_iff ..).2 fun y u' h => ?_) fun m => ⟨⟨i', st, g, l, n⟩, fun m' => (m m').elim, fun _ _ _ => id⟩
  obtain ⟨a, st', g', l', n'⟩ := call_point i' h fun f => by
    obtain ⟨z, ⟨z₁, z₂⟩, z₄, z₅⟩ := pre (f.anti st.toGrows)
    refine ⟨z, ⟨g ▸ z₁, z₂⟩, z₄, (z₅ j m).imp_left fun c => ⟨c.1, c.2.1, c.2.2.1, fun d => ?_⟩⟩
    obtain ⟨h, e, t⟩ := c.2.2.2 (st.still ▸ d)
    exact ⟨h, l ▸ e, t.mono (st.le f)⟩
  have key (f : Fine C u') : .joined rid ∈ u'.l ∧ u'.v.inner = (w.v.join rid (b ∧ o.me.val < 128)).inner := by
    refine ⟨(n' f).1, (n' f).2.trans ((n (f.anti st'.toGrows)).elim (fun e => ?_) join_again)⟩
    simp only [Vault.join, e]
  exact ⟨⟨a, st.trans st', g'.trans g, l'.trans l, fun f => .inr (key f).2⟩, fun _ => key, fun _ _ _ _ _ => key⟩
/-- The capsules of round 1. -/
theorem sends_must (pre : Fine C w → (∃ z ∈ w.g s r, z.o = o ∧ z.tid = tid) ∧ ∀ k, Unsent w s r o.fresh k ∧ w.v.link s r k = none) :
    Must (serves C s r q ek b) (whenever (o.q.Keyed o.me) fun k => keys (.send r o.me o.fresh k tid (o.q.seat k))) (fun _ w' => Inv C w' ∧
      Even C s r w w' ∧ w'.v.link = w.v.link ∧
      (∃ f : Entry L kem.CT → Number → Option (kem.CT × Key), w'.g s r = (w.g s r).map fun z => { z with cap := f z }) ∧
      (Fine C w' → ∀ k, o.q.Keyed o.me k →
        ((w'.v.ring s).sent r k).isSome ∧ (o.q.seat k ∉ w'.v.fallen → (w'.v.dest s r k).isSome))) w := by
  refine (Must.each (fun n u => Inv C u ∧ Even C s r w u ∧ u.v.link = w.v.link ∧
      (∃ f : Entry L kem.CT → Number → Option (kem.CT × Key), u.g s r = (w.g s r).map fun z => { z with cap := f z }) ∧
      (Fine C u → ∀ k : Number, n ≤ k.val → Unsent u s r o.fresh k))
    (fun k _ u => Fine C u → o.q.Keyed o.me k → ((u.v.ring s).sent r k).isSome ∧ (o.q.seat k ∉ u.v.fallen → (u.v.dest s r k).isSome))
    ⟨i, .refl w, rfl, ⟨(·.cap), by simp⟩, fun f k _ => ((pre f).2 k).1⟩ fun k u ⟨i', st, l, ⟨c, g⟩, n⟩ => ?_).mono
    fun v u h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, fun f k => h.2 k f⟩
  refine Must.cond (fun m => (Must.map_iff ..).2 fun y u' h => ?_) fun m =>
    ⟨⟨i', st, l, ⟨c, g⟩, fun f j e => n f j (by omega)⟩, fun _ m' => (m m').elim, fun _ _ _ => id⟩
  obtain ⟨a, st', only, l', ⟨c', g'⟩, un, n'⟩ := call_send i' (st.still ▸ hs) h m fun f => by
    obtain ⟨⟨z, z₁, z₂, z₃⟩, t⟩ := pre (f.anti st.toGrows)
    exact ⟨⟨{ z with cap := c z }, by rw [Option.mem_def, g, z₁]; rfl, z₂, z₃⟩, n f k le_rfl, l ▸ (t k).2⟩
  refine ⟨⟨a, st.trans st', l'.trans l, ⟨fun z => c' { z with cap := c z }, by rw [g', g, Option.map_map]; rfl⟩, fun f j e =>
    un j (fun d => by subst d; omega) (n (f.anti st'.toGrows) j (by omega))⟩, fun f _ => n' f, fun j _ lt m f d => ?_⟩
  rw [(only j lt.ne).1, (only j lt.ne).2.1, st'.still]; exact m (f.anti st'.toGrows) d
/-- The pair keys of round 2. -/
theorem links_must {caps : Number → Option kem.CT} (all : On (o.q.Keyed o.me) caps)
    (pre : Fine C w → (∃ z ∈ w.g s r, z.o = o ∧ z.tid = tid) ∧ ∀ k, w.v.link s r k = none ∧ (o.q.Keyed o.me k →
      ((w.v.ring s).sent r k).isSome ∧ (o.q.seat k ∉ w.v.fallen → (w.v.dest s r k).isSome))) :
    Must (serves C s r q ek b) (each 256 fun k => (caps k).elim (pure ()) fun got => keys (.link r o.me k tid got))
      (fun _ w' => Inv C w' ∧ Even C s r w w' ∧ w'.g = w.g ∧ (Fine C w' → Tied w' s r o)) w := by
  refine (Must.each (fun n u => Inv C u ∧ Even C s r w u ∧ u.g = w.g ∧ (Fine C u → ∀ k : Number, n ≤ k.val → u.v.link s r k = none ∧
      (o.q.Keyed o.me k → ((u.v.ring s).sent r k).isSome ∧ (o.q.seat k ∉ u.v.fallen → (u.v.dest s r k).isSome))))
    (fun k _ u => Fine C u → o.q.Keyed o.me k → o.q.seat k ∉ u.v.fallen → (u.v.link s r k).isSome)
    ⟨i, .refl w, rfl, fun f k _ => (pre f).2 k⟩ fun k u ⟨i', st, g, n⟩ => ?_).mono
    fun v u h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, fun f k => h.2 k f⟩
  rcases e : caps k with _ | got
  · exact ⟨⟨i', st, g, fun f j e => n f j (by omega)⟩, fun _ m => by simpa [e] using (all k).2 m, fun _ _ _ => id⟩
  intro y u' h
  have m := (all k).1 (by simp [e])
  obtain ⟨a, st', only, g', n'⟩ := call_link i' (st.still ▸ hs) h m fun f =>
    ⟨g ▸ (pre (f.anti st.toGrows)).1, (n f k le_rfl).1, (n f k le_rfl).2 m⟩
  refine ⟨⟨a, st.trans st', g'.trans g, fun f j e => ?_⟩, fun f _ => n' f, fun j _ lt m f d => ?_⟩
  · have d : j ≠ k := fun d => by subst d; omega
    rw [(only j d).1, (only j d).2.1, (only j d).2.2, st'.still]; exact n (f.anti st'.toGrows) j (by omega)
  · rw [(only j lt.ne).2.2, st'.still]; exact m (f.anti st'.toGrows) d
end Graupel.Reshare.Moves.Sound
