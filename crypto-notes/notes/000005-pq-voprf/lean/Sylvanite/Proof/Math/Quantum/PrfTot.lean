import Sylvanite.Proof.Math.Quantum.PrfVeilDefs
import Sylvanite.Proof.Math.Quantum.VeilStop
/-! The sums of the veiling lemma, call by call. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {B X X' σ α : Type} [Fintype B] {RX : X → Type} {RX' : X' → Type}

theorem tot_subst (h : ∀ x, σ → KProg B (RX' x × σ)) (e : X' → σ → Vec B → ℝ≥0∞)
    (τ : ∀ x, Comp X' RX' (RX x)) (c : Comp X RX α) (s ψ) :
    tot h e (c.subst τ) s ψ =
      tot (fun x s => (τ x).sim h s) (fun x s ψ => tot h e (τ x) s ψ) c s ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b s ψ)
  | query x k ih =>
    refine (tot_bind e (τ x) (fun r => (k r).subst τ) s ψ).trans ?_
    simp only [tot, ih]

theorem tot_map {β : Type} (h : ∀ x, σ → KProg B (RX x × σ)) (e : X → σ → Vec B → ℝ≥0∞)
    (f : α → β) (c : Comp X RX α) (s ψ) : tot h e (f <$> c) s ψ = tot h e c s ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b s ψ)
  | query x k ih => exact congrArg (e x s ψ + wp _ · ψ) (funext₂ fun o φ => ih _ _ _)

theorem tot_ask (h : ∀ x, σ → KProg B (RX x × σ)) (e : X → σ → Vec B → ℝ≥0∞) (x : X) (s ψ) :
    tot h e (Comp.ask x) s ψ = e x s ψ := by
  have := wp_const_mul (h x s) 0 (fun _ _ => 0) ψ
  simp only [zero_mul] at this
  simp [Comp.ask, tot, this]

theorem tot_sum {ι : Type} [Fintype ι] (h : ∀ x, σ → KProg B (RX x × σ))
    (e : ι → X → σ → Vec B → ℝ≥0∞) (c : Comp X RX α) (s ψ) :
    tot h (fun x s ψ => ∑ i, e i x s ψ) c s ψ = ∑ i, tot h (e i) c s ψ := by
  induction c generalizing s ψ with
  | pure a => simp [tot]
  | sample p k ih =>
    simp only [tot, ih, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  | query x k ih => simp only [tot, ih, wp_sum, Finset.sum_add_distrib]

theorem nsq_proj_le_sum {ι : Type} [Fintype ι] {p : B → Prop} {q : ι → B → Prop}
    (h : ∀ b, p b → ∃ i, q i b) (ψ : Vec B) : nsq (proj p ψ) ≤ ∑ i, nsq (proj (q i) ψ) := by
  classical
  simp only [nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hp : p b
  · obtain ⟨i, hi⟩ := h b hp
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    simp [proj, hp, hi]
  · simp [proj, hp]
end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  (K : Keys S u) (G : Syms S u) (Z : Outs S u) (η : Eta S u) [DecidableEq QR]
  [∀ q, Nonempty (RR q)] (H : ∀ q, R S RR q)

abbrev CLog (S : Suite) (u : ℕ) := Log (HC S u) (RC S u)
abbrev CBas (M : Reg (Q S QR)) := Bas (RC S u) (reg K M).left

/-- R2 on the compressed check hash, call by call. -/
noncomputable def hK (x : WX S u RR M) (s : Veiled S u × CLog S u) :
    KProg (CBas K M) (WXR x × (Veiled S u × CLog S u)) :=
  (toVeil K G Z η H x).sim Veil.idealK s

theorem idealK_base (x : Op (RC S u) (reg K M).left ⊕ HC S u) (s ψ) :
    Always (Veil.idealK (Lab := Sess S u) (A := S.H.Dig) (K := VK RR M u) (J := VJ S u)
      (B := S.H.Out) (.inl x) s) (fun o _ => o.2.1 = s.1) ψ := by
  rcases x with o | q <;>
    simp only [Veil.idealK, Veil.ideal, sim_map, always_map] <;> exact .of_forall _ (by simp) _

theorem hK_next (x : WX S u RR M) (T L ψ) :
    Always (hK K G Z η H x (T, L)) (fun o _ => Fits G η x o.1 ∧ o.2.1 = next x o.1 T) ψ := by
  have a : ∀ y : VX K RR M, (vcall K y).sim Veil.idealK (T, L) = Veil.idealK y (T, L) :=
    fun y => sim_ask ..
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | ⟨s, y⟩ | ⟨y, c⟩)
  · rw [hK, toVeil, a]; exact (idealK_base K _ _ _).mono fun _ _ h => ⟨trivial, h⟩
  · rw [hK, toVeil, a]
    simp only [Veil.idealK, Veil.ideal, sim_map, always_map]
    exact .of_forall _ (fun _ _ => ⟨trivial, rfl⟩) _
  · rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | _) | _ <;> try exact ⟨trivial, rfl⟩
    · simp only [hK, toVeil, vask]
      cases K.idx kid
      · exact ⟨trivial, rfl⟩
      · simp only [Option.elim]
        rw [a]; exact (idealK_base K _ _ _).mono fun _ _ h => ⟨trivial, h⟩
    · simp only [hK, toVeil, vask]
      rw [a]
      simp only [Veil.idealK, Veil.ideal, sim_map, always_map]
      exact .of_forall _ (fun _ _ => ⟨trivial, rfl⟩) _
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩
  · rw [hK, toVeil, a]; exact (idealK_base K _ _ _).mono fun _ _ h => ⟨trivial, h⟩
  · rw [hK, toVeil, a]
    simp only [Veil.idealK, Veil.ideal, sim_map, always_map]
    exact .of_forall _ (fun _ _ => ⟨trivial, rfl⟩) _
  · rw [hK, toVeil, a]
    simp only [Veil.idealK, Veil.ideal, next]
    cases T.lookup y
    · exact ⟨trivial, rfl⟩
    · simp only [sim_map, always_map]
      exact .of_forall _ (fun _ _ => ⟨trivial, rfl⟩) _

variable {K G Z η H}
theorem tot_safe {ok : WX S u RR M → Veiled S u → Prop}
    {e e' : WX S u RR M → Veiled S u × CLog S u → Vec (CBas K M) → ℝ≥0∞}
    (he : ∀ x T L ψ, ok x T → e x (T, L) ψ ≤ e' x (T, L) ψ) {c : Comp (WX S u RR M) WXR α}
    {T P} (h : Safe G η ok c T P) (L ψ) :
    tot (hK K G Z η H) e c (T, L) ψ ≤ tot (hK K G Z η H) e' c (T, L) ψ := by
  induction c generalizing T L ψ with
  | pure a => exact le_rfl
  | sample p k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b (h b) L ψ
  | query x k ih =>
    refine add_le_add (he _ _ _ _ h.1) (wp_mono_always ((hK_next K G Z η H x T L ψ).mono ?_))
    rintro ⟨r, T', L'⟩ φ ⟨h1, h2⟩
    dsimp only at h1 h2; subst h2
    exact ih r (h.2 r h1) L' φ

theorem wp_safe {ok : WX S u RR M → Veiled S u → Prop}
    {h' : ∀ x : WX S u RR M, Veiled S u × CLog S u →
      KProg (CBas K M) (WXR x × (Veiled S u × CLog S u))}
    (he : ∀ x T L f ψ, ok x T → wp (hK K G Z η H x (T, L)) f ψ = wp (h' x (T, L)) f ψ)
    {c : Comp (WX S u RR M) WXR α} {T P} (h : Safe G η ok c T P) (L f ψ) :
    wp (c.sim (hK K G Z η H) (T, L)) f ψ = wp (c.sim h' (T, L)) f ψ := by
  induction c generalizing T L ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b (h b) L ψ)
  | query x k ih =>
    rw [wp_sim_query, wp_sim_query, ← he _ _ _ _ _ h.1]
    refine wp_congr_always ((hK_next K G Z η H x T L ψ).mono ?_)
    rintro ⟨r, T', L'⟩ φ ⟨h1, h2⟩
    dsimp only at h1 h2; subst h2
    exact ih r (h.2 r h1) L' φ

theorem Safe.stopAt {ok : WX S u RR M → Veiled S u → Prop} (w : WX S u RR M → ℕ)
    {c : Comp (WX S u RR M) WXR α} {T P} (h : Safe G η ok c T P) (n : ℕ) :
    Safe G η ok (stopAt w c n) T fun _ _ => True := by
  induction c generalizing T n with
  | pure a => trivial
  | sample p k ih => exact fun b => ih b (h b) n
  | query x k ih =>
    by_cases hw : w x = 0
    · have : Quantum.stopAt w (.query x k) n = .query x fun r => Quantum.stopAt w (k r) n := by
        cases n <;> simp [Quantum.stopAt, hw]
      rw [this]; exact ⟨h.1, fun r hr => ih r (h.2 r hr) n⟩
    · cases n with
      | zero => simp [Quantum.stopAt, hw, Safe]
      | succ n => simp only [Quantum.stopAt, hw, if_false]; exact ⟨h.1, fun r hr => ih r (h.2 r hr) n⟩

variable (K G η)
/-- The weight of the call on hidden inputs of key `i`. -/
noncomputable def e1 (i : Fin u) (x : WX S u RR M) (_ : Veiled S u × CLog S u)
    (ψ : Vec (CBas K M)) : ℝ≥0∞ := nsq (proj (fun b => Win1 K η i (G i) (some x) b.1) ψ)

/-- The weight on databases that hold the input that the call hides. -/
noncomputable def e2 (i : Fin u) (x : WX S u RR M) (s : Veiled S u × CLog S u)
    (ψ : Vec (CBas K M)) : ℝ≥0∞ :=
  nsq (proj (fun b => Win2 i (G i) (some x) (knownChunks (some x) (Quantum.view s.2 b.2))) ψ)

variable {K G η}
theorem hit_h2 {s : St S u} {T} (h : Inv G η s T) {c : Q S QR}
    (hc : fixd (RR := RR) K Z η (Shown G s) c ≠ fixd K Z η (fun g => Correct G g.1) c) :
    ∃ i, Hit K η i (G i) s c := by
  rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try exact absurd rfl hc
  simp only [fixd] at hc
  cases e : K.idx kid with
  | none => simp [e] at hc
  | some i =>
    simp only [e, Option.bind_some] at hc
    have hi : i ∉ s.cor := fun hi => hc (by
      rw [show Shown G s (i, t) = Correct G i from by funext _ _ _; simp only [Shown, hi, if_true]])
    have hs : Shown G s (i, t) (η.1 (i, t)) (η.2 (i, t, x)) v →
        Correct G i (η.1 (i, t)) (η.2 (i, t, x)) v := fun a => by
      simp only [Shown, hi, if_false] at a
      exact ⟨a.1, a.2.1, h.rev _ _ _ a.2.2⟩
    by_cases hco : Correct G i (η.1 (i, t)) (η.2 (i, t, x)) v
    · refine ⟨i, (K.kid_idx e).symm, hi, hco, fun a => hc ?_⟩
      have : Shown G s (i, t) (η.1 (i, t)) (η.2 (i, t, x)) v := by
        simp only [Shown, hi, if_false]; exact ⟨hco.1, hco.2.1, a⟩
      simp [this, hco]
    · exact absurd (by simp [hco, mt hs hco]) hc

theorem hit_hc {s : St S u} {T} (h : Inv G η s T) {p : HC S u}
    (hp : (meaning (M := M) K G Z η H).Veiled T p) :
    ∃ x ∈ s.hid, p = x.pt (trueChunks (G x.i) x) := by
  obtain ⟨e, he, rfl⟩ := hp
  exact ⟨e.1, h.veiled e he, rfl⟩

theorem hit_split {s : St S u} {T} (h : Inv G η s T) {c : Q S QR} {p : HC S u}
    (e : split K c = .inl p) (hp : (meaning (M := M) K G Z η H).Veiled T p) :
    ∃ i, Hit K η i (G i) s c := by
  obtain ⟨x, hx, rfl⟩ := hit_hc h hp
  rcases c with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | _) | _ <;> try cases e
  simp only [split] at e
  cases hi : K.idx kid with
  | none => rw [hi] at e; cases e
  | some i =>
    rw [hi] at e
    simp only [Option.elim, Sess.pt, Sum.inl.injEq, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := e
    exact ⟨_, (K.kid_idx hi).symm, x, h.uniq x hx, h.pending x hx, rfl, rfl⟩

theorem stepA (hK' : K.kid.Injective) (x : WX S u RR M) (T L ψ) (h : Ok G η x T) :
    tot Veil.idealK (fun x s ψ => nsq (proj (fun b => (meaning K G Z η H).Meets s.1 x b.1) ψ))
      (toVeil K G Z η H x) (T, L) ψ ≤ ∑ i, e1 K G η i x (T, L) ψ := by
  have z : ∀ y : VX K RR M, Veil.wA y = 0 → tot Veil.idealK
      (fun x s ψ => nsq (proj (fun b => (meaning K G Z η H).Meets s.1 x b.1) ψ)) (vcall K y) (T, L) ψ
      ≤ ∑ i, e1 K G η i x (T, L) ψ := fun y hy => by
    rw [vcall, tot_ask, Veil.nsq_proj_false fun b => Veil.meets_zero _ _ _ _ hy]; exact zero_le
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | ⟨s, y, c⟩ | ⟨s, y⟩ | ⟨y, c⟩)
  · exact z _ rfl
  · rw [toVeil, vcall, tot_ask]
    refine nsq_proj_le_sum (fun b hb => ?_) ψ
    rcases hb with ⟨c, hc, hd⟩ | ⟨p, hp, hv⟩
    · obtain ⟨i, hi⟩ := hit_h2 h hd
      exact ⟨i, (s, c), congrArg (Option.map (s, ·)) hc, hi⟩
    · simp only [Query.left, laid, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.filter_eq_some_iff, Sum.getLeft?_eq_some_iff] at hp
      obtain ⟨_, ⟨c, ⟨hc, -⟩, rfl⟩, e⟩ := hp
      obtain ⟨i, hi⟩ := hit_split h e hv
      exact ⟨i, (s, c), by simp [WX.point, hc], hi⟩
  · rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _ <;> try exact zero_le
    · simp only [toVeil, vask]
      cases e : K.idx kid with
      | none => exact zero_le
      | some i =>
        simp only [Option.elim]
        rw [vcall, tot_ask]
        refine nsq_proj_le_sum (fun b hb => ?_) ψ
        obtain ⟨i, hi⟩ := hit_split (c := .inl (.hc kid t ct y c)) h (by simp [split, e]) hb
        exact ⟨i, _, rfl, hi⟩
    · simp only [toVeil, vask]
      rw [vcall, tot_ask]
      refine nsq_proj_le_sum (fun b hb => ?_) ψ
      rcases hb with hb | hb
      · obtain ⟨i, hi⟩ := hit_h2 (c := .inl (.h2 kid t x v)) (K := K) (Z := Z) (RR := RR) h
          fun e => hb (by simp only [meaning, e])
        exact ⟨i, _, rfl, hi⟩
      · obtain ⟨x, -, e⟩ := hit_hc h hb; cases e
  · exact zero_le
  · exact zero_le
  · exact zero_le
  · exact zero_le
  · rw [toVeil, vcall, tot_ask]
    refine nsq_proj_le_sum (fun b hb => ?_) ψ
    obtain ⟨i, hi⟩ := hit_split (c := hcIn K y c) h (by simp [split, hcIn, K.idx_kid hK', Sess.pt]) hb
    exact ⟨i, _, rfl, hi⟩
  · exact z _ rfl
  · exact z _ rfl

theorem stepC (x : WX S u RR M) (T L ψ) (h : Ok G η x T) :
    tot Veil.idealK
      (fun x s ψ => nsq (proj (fun b => (meaning K G Z η H).Knows s.1 x (Quantum.view s.2 b.2)) ψ))
      (toVeil K G Z η H x) (T, L) ψ ≤ ∑ i, e2 K G i x (T, L) ψ := by
  have z : ∀ y : VX K RR M, Veil.wC y = 0 → tot Veil.idealK
      (fun x s ψ => nsq (proj (fun b => (meaning K G Z η H).Knows s.1 x (Quantum.view s.2 b.2)) ψ))
      (vcall K y) (T, L) ψ ≤ ∑ i, e2 K G i x (T, L) ψ := fun y hy => by
    rw [vcall, tot_ask, Veil.nsq_proj_false fun b => Veil.knows_zero _ _ _ _ hy]; exact zero_le
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | ⟨s, y, c⟩ | ⟨s, y⟩ | ⟨y, c⟩)
  · exact z _ rfl
  · exact z _ rfl
  · rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _ <;> try exact zero_le
    · simp only [toVeil, vask]
      cases K.idx kid
      · exact zero_le
      · exact z _ rfl
    · exact z _ rfl
  · exact zero_le
  · exact zero_le
  · exact zero_le
  · exact zero_le
  · exact z _ rfl
  · rw [toVeil, vcall, tot_ask]
    refine nsq_proj_le_sum (fun b hb => ?_) ψ
    rcases hb with hb | hb
    · obtain ⟨x, hx, e⟩ := hit_hc h.1 hb
      simp only [meaning, Sess.pt, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, -⟩ := e
      have := h.1.uniq x hx
      rw [← e1, ← e2, ← e3, h.2.2] at this; cases this
    · exact ⟨y.i, s, y, rfl, rfl, h.2.1, by simpa [knownChunks, meaning] using hb⟩
  · exact z _ rfl

end Sylvanite.Suite.QPrf
