import MoulinHelped.Adaptive.Proof.MoreBoxedFrameBase
/-! # What other calls keep of the closed rounds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

theorem boxed_start : Boxed g Sx Sp (Shut D (.init : Stand G)) (Stand.init (G := G)).w { coins := [], moved := [] } [] :=
  ⟨tame_nil, fun _ => rfl, fun _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), ⟨fun _ _ => rfl, fun _ h => (nomatch h)⟩, fun _ h => (nomatch h)⟩
theorem Boxed.notes (h : Boxed g Sx Sp Cl w n l) (hw : crowds w₁ = crowds w) (e : n₁.moved = n.moved ∧ n₁.extra = n.extra ∧ n₁.sums = n.sums)
    (masks : ∀ d, Cl d → n₁.masks d = n.masks d) (same : ∀ d, Cl' d ↔ Cl d) : Boxed g Sx Sp Cl' w₁ n₁ l := by
  obtain rfl : Cl' = Cl := funext fun d => propext (same d)
  refine ⟨h.tame, fun no => by rw [hw, e.1, e.2.1]; exact h.extra no, by rw [hw, e.1]; exact h.stage, by rw [hw]; exact h.fresh,
    ⟨by rw [e.2.2]; exact h.sums.1, fun C hC y hy d cl under => ?_⟩, by rw [hw]; exact h.mus⟩
  intro σ
  rw [mask_same (masks d cl) e.2.2, e.2.2]
  exact h.sums.2 C (hw ▸ hC) y (e.1 ▸ hy) d cl under
/-- Calls that name attempts of six rounds alone. -/
theorem Boxed.frame {α : Type} {p : OverIdeal α} {a : α} (h : Boxed g Sx Sp Cl w n l) (ro : Roster w) (ro₁ : Roster w₁) (ch : Chain Sx Sp w Cl)
    (len : n.moved.length = w.committed.length) (sub : ∀ no k, Sx no k → Sp no k) (pre : crowds w <+: crowds w₁) (drift : Drift g Sx w n n₁)
    (e : n₁.masks = n.masks ∧ n₁.sums = n.sums ∧ n₁.extra = n.extra) (go : Goes (box G g) p l τ a l₁)
    (calls : ∀ c ∈ τ, Touch (onBlocks Sx) c.1 ∧ New (8 * w.committed.length) c.1) :
    Boxed g Sx Sp Cl w₁ n₁ l₁ ∧ ∀ C ∈ crowds w, ∀ k < 32, base C l₁ k = base C l k := by
  obtain ⟨tame, mus, fix, bares, fresh⟩ := go.frame h.tame (fun b i => sub _ _) calls
  have bs (C) (hC : C ∈ crowds w) (k) (lt : k < 32) : base C l₁ k = base C l k := bares _ _ _ (by have := ro.below hC; omega)
  have old {C d} (hC : C ∈ crowds w₁) (cl : Cl d) (under : C.Under d) : C ∈ crowds w := by
    obtain ⟨C₀, h₀, r⟩ := ch.round d cl
    rwa [ro₁.apart C hC C₀ (pre.subset h₀) d under r.under] at h₀
  have back {C y₁} (hC : C ∈ crowds w) (hy : n₁.moved[C.no]? = some y₁) : ∃ y, n.moved[C.no]? = some y ∧
      Hidden (mat g C.t) (fun k => if Sx C.no k then 0 else 3) (y₁.secret - y.secret) := by
    obtain ⟨-, -, -, ⟨I, hI, et⟩, -⟩ := ro.one _ C (ro.home hC)
    have lt : C.no < n.moved.length := len ▸ ro.below hC
    obtain ⟨y₂, h₂, -, sec, hid⟩ := drift C.no I hI _ (List.getElem?_eq_getElem lt)
    cases hy.symm.trans h₂
    exact ⟨_, List.getElem?_eq_getElem lt, by rw [et, mat_after, sec]; exact hid⟩
  have still {C : Crowd G} {σ σ' : OutputShares} (hid : Hidden (mat g C.t) (fun k => if Sx C.no k then 0 else 3) (σ' - σ)) (k) (off : ¬ Sx C.no k) :
      σ' (.nonce k) = σ (.nonce k) := sub_eq_zero.1 ((hid.nonce k).2.2 (by simp only [if_neg off, le_refl]))
  refine ⟨⟨tame, fun no => ?_, fun C hC y₁ hy d top under k hk => ?_, fun key b i x hx => ?_, ⟨by rw [e.2.1]; exact h.sums.1, ?_⟩,
    fun C hC d cl under k hk b hb => ?_⟩, bs⟩
  · rw [e.2.2, h.extra]
    by_cases lt : no < (crowds w).length
    · have hC : (crowds w)[no]? = some (crowds w)[no] := List.getElem?_eq_getElem lt
      have hC₁ : (crowds w₁)[no]? = some (crowds w)[no] := by
        obtain ⟨m, em⟩ := pre
        rw [← em, List.getElem?_append_left lt, hC]
      generalize (crowds w)[no] = C at hC hC₁
      obtain rfl := (ro.one no C hC).1
      obtain ⟨-, -, -, ⟨I, hI, -⟩, -⟩ := ro.one _ C hC
      have lt' : C.no < n.moved.length := by rwa [len, ← crowds_size]
      obtain ⟨y₁, hy₁, -⟩ := drift C.no I hI _ (List.getElem?_eq_getElem lt')
      have mem := List.mem_of_getElem? hC
      obtain ⟨y, hy, hid⟩ := back mem hy₁
      rw [hC, hC₁, hy, show n₁.moved[C.no]? = some y₁ from hy₁]
      simp only [Option.bind_some, Option.map_some, Option.getD_some]
      exact (owed_congr ro ch mem (bs C mem) (still hid)).symm
    · rw [List.getElem?_eq_none (not_lt.1 lt)]
      rcases hC : (crowds w₁)[no]? with _ | C
      · simp only [Option.bind_none]
      rcases n₁.moved[no]? with _ | y₁
      · simp only [Option.bind_none, Option.bind_some, Option.map_none]
      simp only [Option.bind_none, Option.bind_some, Option.map_some, Option.getD_none, Option.getD_some]
      refine (owed_none ?_).symm
      rintro d top under
      have := ro.below (old (List.mem_of_getElem? hC) top.1 under)
      rw [(ro₁.one no C hC).1, ← crowds_size] at this
      exact lt this
  · have mem := old hC top.1 under
    obtain ⟨y, hy', hid⟩ := back mem hy
    have lt := (ch.at ro mem top.1 under).small ro mem hk
    have off := (ch.off d top.1 C mem under k hk).1
    rw [fix _ _ _ (mt (onBlocks_at lt).1 off) (by have := ro.below mem; omega), h.stage C mem y hy' d top under k hk, bs C mem k lt]
    simp only [after_reads (still hid k off)]
  · by_cases sx : onBlocks Sx b i
    · exact .inr (.inl sx)
    refine (fresh key b i sx x hx).elim .inl fun q => (h.fresh key b i x q).imp_right (Or.imp_right ?_)
    exact fun ⟨C, hC, rest⟩ => ⟨C, pre.subset hC, rest⟩
  · intro C hC y₁ hy d cl under σ
    have mem := old hC cl under
    obtain ⟨y, hy', hid⟩ := back mem hy
    have r := ch.at ro mem cl under
    have off (k) (hk : k ∈ C.ts d) := (ch.off d cl C mem under k hk).1
    have eσ : σ = y.secret + gains g C d l y.secret + (y₁.secret - y.secret) := by
      simp only [σ, gains_congr r (bs C mem) fun k hk => still hid k (off k hk)]; abel
    have low : Hidden (mat g C.t) (rank C d) (y₁.secret - y.secret) := hid.mono fun k => by
      have := r.most
      simp only [rank]
      by_cases hk : k ∈ C.ts d
      · rw [if_pos hk, if_neg (off k hk)]; omega
      · rw [if_neg hk]; exact Nat.zero_le _
    obtain ⟨i, -⟩ := (ro.one _ C (ro.home mem)).2.1.2.1
    obtain ⟨-, b₁, b₂⟩ := sum_blind r low i (y.secret + gains g C d l y.secret) n
    rw [eσ, mask_same (congrFun e.1 d) e.2.1, e.2.1, b₁, b₂]
    exact h.sums.2 C mem y hy' d cl under
  · have mem := old hC cl under
    rw [bs C mem k ((ch.at ro mem cl under).small ro mem hk)] at hb
    exact mus _ (h.mus C mem d cl under k hk b hb)
end MoulinHelped.Adaptive.More
