import Flurry.Proof.ClockHook
import Common.Basic
import Common.MLDSA
import Common.Oracle
import Common.Dist
import Common.Tools.Mean
import Common.Prog
import Common.Laws
/-! # One step of the adversary, with the simulator's own piece on one side and the leak machine on the other -/
noncomputable section
open Common
namespace Flurry.Clock
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ α β : Type} {R : Q → Type}

theorem Planted.front {K K1 K2 : Kept G} {kid s} (f : Fix K K1) (p : Planted K1 K2 kid s) : Planted K K2 kid s :=
  ⟨f.1 ▸ p.1, f.1 ▸ f.2 ▸ p.2, f.1 ▸ f.3 ▸ p.3, f.4 ▸ p.4, f.5 ▸ p.5, p.6 ∘ f.6⟩
theorem Moved.front {K K1 K2 : Kept G} {i n c} (f : Fix K K1) (p : Moved K1 K2 i n c) : Moved K K2 i n c :=
  ⟨f.1 ▸ p.1, f.2 ▸ p.2, f.3 ▸ p.3, f.4 ▸ p.4, f.5 ▸ p.5, p.6 ∘ f.6⟩
/-- The lists that the tally reads are unchanged. -/
def Still (m m1 : Mem G) : Prop := m1.revealed = m.revealed ∧ m1.opened = m.opened ∧ m1.charged = m.charged
/-- The same, but for the charge of an Answer at the request's challenge. -/
def Calm (K : Kept G) (m m1 : Mem G) : Prop := m1.revealed = m.revealed ∧ m1.opened = m.opened ∧
  ∀ x ∈ m1.charged, x ∈ m.charged ∨ ∀ c ∈ K.chal x.2.1, c = G.clip x.2.2
theorem Still.calm {m m1 : Mem G} (h : Still m m1) (K : Kept G) : Calm K m m1 := ⟨h.1, h.2.1, fun _ x => .inl (h.2.2 ▸ x)⟩
theorem still_refused (m : Mem G) (x : Call G) : Still m (m.refused x) := by
  cases x <;> first | exact ⟨rfl, rfl, rfl⟩ | (rw [Mem.refused]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩)
theorem tail {P : β → Prop} (p : Act σ R α) {f : α → Act σ R β} (h : ∀ a, ALeaves (fun _ => True) (f a) fun a _ => ∀ v ∈ a, P v) :
    ALeaves (fun _ => True) (p >>= f) fun a _ => ∀ v ∈ a, P v := (ALeaves.any p).bind h fun _ _ _ h => by cases h
theorem last {P : β → Prop} {a : β} (h : P a) : ALeaves (σ := σ) (R := R) (fun _ => True) (pure a) fun a _ => ∀ v ∈ a, P v :=
  .pure a fun _ _ _ e => by cases e; exact h
theorem still_inner (c : Code G σ R) (rho A m) (x : Call G) (hx : ¬ x matches .open .. | .reveal .. | .answer ..) :
    ALeaves (fun _ => True) (inner c rho A m x) fun a _ => ∀ v ∈ a, Still m v.2 := by
  cases x with
  | g x => rw [inner_h]; exact tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | h y => rw [inner_f]; exact tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | name i p => exact last ⟨rfl, rfl, rfl⟩
  | peek => exact last ⟨rfl, rfl, rfl⟩
  | offer grp i => exact tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | «open» o e sum => simp at hx
  | agree κ j => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | finish κ sp sum =>
    refine tail _ fun k => ?_
    cases k.done with
    | none => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
    | some d => exact last ⟨rfl, rfl, rfl⟩
  | vouch κ => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | check κ tag => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | commit κ => exact tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | reveal => simp at hx
  | answer => simp at hx
  | enter grp i r ds sum v => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | give κ j nu γ => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
  | take κ J γ tag => exact tail _ fun _ => tail _ fun _ => tail _ fun _ => last ⟨rfl, rfl, rfl⟩
theorem not_either {x : Call G} : (¬ x matches .open .. | .reveal .. | .answer ..) → ¬ x matches .open .. | .reveal .. := by
  cases x <;> first | exact fun _ => Bool.false_ne_true | exact fun hx => (hx rfl).elim
/-- The tests that a Reveal passed before its hook, the guard among them. -/
structure Asked (m : Mem G) (κ τ : ℕ) (k : Key G) (d : Bytes × Tag) (a : Token G) (ct : Request G) : Prop where
  (key : m.keys κ = some k) (done : k.done = some d) (token : m.tokens τ = some a) (ok : RevealOk κ k a ct.S ct.L)
  (kid : ct.kid = k.kid) (mu : ∃ o, ct.mu = take 64 o) (new : ¬ m.Bound ct k.i)
theorem need_some {g : (z : Bytes ⊕ Own G) → Plain G z} {o : Option α} {x : α} {K K1 : Kept G}
    (h : (some x, K1) ∈ (Common.fixed g ((need o : Act (Kept G) (Plain G) α).run K)).support) : o = some x := by
  rw [need_run, fx_pure, PMF.mem_support_pure_iff] at h; exact (congrArg Prod.fst h).symm
theorem test_some {g : (z : Bytes ⊕ Own G) → Plain G z} {c : Prop} {x : Unit} {K K1 : Kept G}
    (h : (some x, K1) ∈ (Common.fixed g ((test c : Act (Kept G) (Plain G) Unit).run K)).support) : c := by
  by_contra n; simpa [n] using need_some h

variable {g : (z : Bytes ⊕ Own G) → Plain G z} {A : Mat} {τ₀ : ℕ} {s : Pair} {t : Vec 6 Fq} {M : Machine}
  {le : ℝ≥0∞ → ℝ≥0∞ → Prop} {rf : Precision → Precision}
theorem step_le (hle : Mix le) (hM : M.row = G.row) (rho : Rho) (x : Call G) (m : Mem G) (K : Kept G) (w : Precision)
    (Φ : x.Reply × Mem G × Kept G → ℝ≥0∞) (Φ' : x.Reply × (Mem G × Kept G) × Precision → ℝ≥0∞)
    (hq : ∀ r m1 K1, Calm K m m1 → Fix K K1 → le (Φ (r, m1, K1)) (Φ' (r, (m1, wipe τ₀ K1), w)))
    (ho : ∀ r o k, (∀ K1, Fix K K1 → le (Φ (r, m.afterOpen o k, K1)) (Φ' (r, (m.afterOpen o k, wipe τ₀ K1), w))) ∧
      ∀ s' K2, (K.count = τ₀ → s' = s) → Planted K K2 k.kid s' →
        le (Φ (r, m.afterOpen o k, K2)) (Φ' (r, (m.afterOpen o k, wipe τ₀ K2), w)))
    (hr : ∀ κ τ k d a msg ct, Asked m κ τ k d a ct → let m1 := m.afterReveal κ τ k d.1 a msg ct
      let j := K.off (ct, #k.D) + 1
      (¬ Final ct.S k.i (m.Bound ct) → ∀ r K2, Moved K K2 (ct, #k.D) j (K.chal ct) →
        le (Φ (r, m1, K2)) (Φ' (r, (m1, wipe τ₀ K2), w))) ∧
      (Final ct.S k.i (m.Bound ct) → (∀ j, (j, ct) ∉ m.answered) → ∀ p, K.plant k.kid = some p → ∀ o,
        let y : Ask := ⟨#k.D, j, G.clip (sampleInBall o)⟩
        ((p.1 = τ₀ → M.Takes y w) → (p.1 = τ₀ → K.secret p.1 = s) ∧ ∀ r K2, Moved K K2 (ct, #k.D) 0 (some y.c) →
          le (Φ (r, m1, K2)) (Φ' (r, (m1, wipe τ₀ K2), if p.1 = τ₀ then M.less y w else w))) ∧
        (p.1 = τ₀ → ¬ M.Takes y w → ∀ u r K2, K2.dead → le u (Φ' (r, (m, wipe τ₀ K2), rf w))))) :
    le (mean (atFixed g (own' A τ₀ s t) rho A x (m, K)) Φ)
      (mean (atUnder g (hintOr M rf s) (held A τ₀ t) rho A x ((m, wipe τ₀ K), w)) Φ') := by
  have e : ∀ y, _ := same_f (g := g) (A := A) (τ₀ := τ₀) (s := s) (t := t) (hintOr M rf s)
  rw [atFixed, atUnder, served, step_run, step_run, fx_map, run_map, mean_map, mean_map, mean_map]
  show le (valL g _ K _) (valR g _ _ (wipe τ₀ K) w _)
  by_cases hx : (fun y : Call G => y matches .open .. | .reveal .. | .answer ..) x
  swap
  · refine whole hle ((quiet_inner e rho m x (not_either hx)).all K) ?_
    rintro ⟨_ | v, K1⟩ h1 f
    · exact hq _ _ _ ((still_refused m x).calm K) f
    · exact hq _ _ _ ((fx_leaves g (still_inner _ rho A m x hx K trivial) _ h1 v rfl).calm K) f
  have hn {K1} (f : Fix K K1) (r K2) (f2 : Fix K1 K2) := hq r _ K2 ((still_refused m x).calm K) (f.trans f2)
  cases x with
  | «open» o e' sum =>
    refine front hle ((Quiet.need _).all K) (fun a K1 _ f1 => ?_) (hn (.refl K) _)
    refine front hle ((Quiet.test _).all K1) (fun _ K2 h2 f2 => ?_) (hn f1 _)
    have f2 := f1.trans f2
    refine front hle ((quiet_H _).all K2) (fun kid K3 _ f3 => ?_) (hn f2 _)
    have f3 := f2.trans f3
    rw [valL_back, valR_back]
    refine open_le hle m o _ ?_ fun sp s' K4 c p => (ho _ o _).2 s' K4 (f3.1 ▸ c) (p.front f3)
    rintro (_ | sp) K4 f4
    · exact hn f3 _ K4 f4
    · exact (ho _ o _).1 K4 (f3.trans f4)
  | reveal κ τ salt S L sum msg =>
    refine front hle ((Quiet.need _).all K) (fun k K1 h1 f1 => ?_) (hn (.refl K) _)
    refine front hle ((Quiet.need _).all K1) (fun d K2 h2 f2 => ?_) (hn f1 _)
    have f2 := f1.trans f2
    refine front hle ((Quiet.need _).all K2) (fun a K3 h3 f3 => ?_) (hn f2 _)
    have f3 := f2.trans f3
    refine front hle ((Quiet.test _).all K3) (fun _ K4 h4 f4 => ?_) (hn f3 _)
    have f4 := f3.trans f4
    refine front hle ((quiet_mu e _ _).all K4) (fun mu K5 h5 f5 => ?_) (hn f4 _)
    have f5 := f4.trans f5
    have hmu : ∃ o, mu = take 64 o := by
      rw [lift_muOf] at h5
      exact fx_leaves g (tail (P := fun v => ∃ o, v = take 64 o) _ (fun _ => tail _ fun o => last ⟨o, rfl⟩) K4 trivial) _ h5 mu rfl
    have ask (nb) : Asked m κ τ k d a ⟨k.kid, mu, salt, S, L, sum⟩ :=
      ⟨need_some h1, need_some h2, need_some h3, test_some h4, rfl, hmu, nb⟩
    rw [valL_back, valR_back]
    have eo : K5.off = K.off := f5.off
    refine reveal_le hle hM m τ k a _ (hn f5 _) (fun nb fin sd K6 mv => ?_) fun nb fin na p hp o => ?_
    · exact (hr κ τ k d a msg _ (ask nb)).1 fin _ K6 (eo ▸ f5.chal ▸ mv.front f5)
    · obtain ⟨yes, no⟩ := (hr κ τ k d a msg _ (ask nb)).2 fin na p (f5.plant ▸ hp) o
      rw [eo, f5.secret]
      exact ⟨fun ok => ⟨(yes ok).1, fun sd K6 mv => (yes ok).2 _ K6 (mv.front f5)⟩, fun c ok u K6 dd => no c ok u _ K6 dd⟩
  | answer τ sd =>
    refine front hle ((Quiet.need _).all K) (fun a K1 h1 f1 => ?_) (hn (.refl K) _)
    refine front hle ((Quiet.need _).all K1) (fun ct K2 h2 f2 => ?_) (hn f1 _)
    have f2 := f1.trans f2
    refine front hle ((Quiet.need _).all K2) (fun k K3 h3 f3 => ?_) (hn f2 _)
    have f3 := f2.trans f3
    refine front hle ((quiet_pads ..).all K3) (fun pad K4 _ f4 => ?_) (hn f3 _)
    have f4 := f3.trans f4
    refine front hle (((quiet_H _).map _).all K4) (fun r K5 _ f5 => ?_) (hn f4 _)
    have f5 := f4.trans f5
    refine front hle ((quiet_fips e _).all K5) (fun out K6 _ f6 => ?_) (hn f5 _)
    have f6 := f5.trans f6
    refine front hle ((quiet_fips e _).all K6) (fun o K7 _ f7 => ?_) (hn f6 _)
    have f7 := f6.trans f7
    refine front hle ((quiet_H _).all K7) (fun β K8 _ f8 => ?_) (hn f7 _)
    have f8 := f7.trans f8
    refine front hle ((quiet_answer (A := A) (c := given A τ₀ s t) (c' := leaking A τ₀ t) m τ k a ct r _ β).all K8)
      (fun z K9 h9 f9 => ret_le rfl rfl (hq _ _ _ ⟨rfl, rfl, fun y hy => ?_⟩ (f8.trans f9))) (hn f8 _)
    rcases List.mem_cons.1 hy with rfl | hy
    · have := answer_chal (A := A) (c := given A τ₀ s t) m τ k a ct r _ β K8 _ h9 (Option.some_ne_none z)
      rw [f8.chal] at this; right; dsimp only; exact this
    · exact .inl hy
  | _ => simp at hx

/-- A code with no state, whose hash `H` always answers `o`. -/
def ghost (o : Out) : Code G Unit fun _ : Unit => Unit :=
  ⟨fun x _ => sample x.law, fun _ _ => pure o, fun _ _ s => s, fun _ _ _ => need none, fun _ _ _ => need none,
    fun _ _ _ _ _ _ => need none, fun _ _ _ _ _ _ _ => need none, fun _ _ => need none, fun _ _ _ _ _ => pure 0,
    fun _ _ _ _ _ _ _ _ => need none, fun _ _ _ _ => need none, fun _ _ _ _ _ => need none⟩
/-- The lasting property holds after a Reveal whose tests pass. -/
theorem Asked.after {I : Mem G → Prop} (hI : Lasting I) {m κ τ k d a ct} (h : Asked m κ τ k d a ct) (msg) (i : I m) :
    I (m.afterReveal κ τ k d.1 a msg ct) := by
  obtain ⟨kid, mu, salt, S, L, sum⟩ := ct
  obtain ⟨o, rfl⟩ : ∃ o, mu = take 64 o := h.mu
  obtain rfl : kid = k.kid := h.kid
  have := hI.step _ _ _ (ghost o) 0 0 (.reveal κ τ salt S L sum msg) (m, ()) i
  have ok : RevealOk κ k a S L := h.ok
  rw [step_run, inner, h.key] at this
  simp only [act_run_bind, need_run, pure_bind, h.done, h.token, test_run, if_pos ok, lift_muOf, lift_run, Code.callH, guard,
    ghost, map_pure, act_run_pure, if_pos h.new] at this
  exact this
end Flurry.Clock
