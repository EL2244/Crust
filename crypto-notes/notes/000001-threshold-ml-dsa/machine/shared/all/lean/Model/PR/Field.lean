import Model.PR.Facts
namespace E2E.PR
open Lean.Grind MM Fields Classical
open MM.Reshare (cmb negc ofCoords_negc cmb_congr)
set_option linter.unusedSectionVars false

section
variable {F E : Type} [Field F] [Field E] (R : Par) (pt : Id → F) (X : Ext F E) (n d : Nat) (κ : Nat → F) (γ : E)
def muK : Bool → Nat → F → F
  | false, m, x => if d ≤ m ∧ m < d + d then negc X n γ (fun t => - κ t * ell pt R.cOld x) (m - d) else 0
  | true, m, x => if m < n then - κ m * ell pt R.cNew x else
      if m < n + d then negc X n γ (fun t => - κ t * ell pt R.cNew x) (m - n) else 0
def gK (m : Nat) (x : F) : F := if m < n then - κ m * ell pt R.cOld x else muK R pt X n d κ γ false (d + (m - n)) x
noncomputable def slack (m : Nat) (i : Id) : F := dpart R pt (muK R pt X n d κ γ) i m - R.wt pt i * gK R pt X n d κ γ m (pt i)
open Classical in
noncomputable def pdK : Nat → Id → Id → F :=
  if h : ∃ pd : Nat → Id → Id → F, (∀ m a b, ¬ (a ∈ R.hon R.S ∧ b ∈ R.hon R.S) → pd m a b = 0) ∧
      ∀ m, ∀ i ∈ R.hon R.S, pad Fin.val R.S (pd m) i = slack R pt X n d κ γ m i then choose h else fun _ _ _ => 0
noncomputable def muC (ε : E) : Bool → Nat → F → F
  | false, m, x => if m < d then X.coord ε m * ell pt R.cOld x else 0
  | true, _, _ => 0

theorem negc_ell (a : Nat → F) (y : F) (c : Nat) : negc X n γ (fun t => a t * y) c = negc X n γ a c * y := by
  unfold negc
  rw [show - lsum (List.range n) (fun t => a t * X.coord (γ ^ (t + 1)) c) * y
    = - (lsum (List.range n) (fun t => a t * X.coord (γ ^ (t + 1)) c) * y) by grind, ← lsum_mul_right]
  congr 1; exact lsum_congr fun _ _ => by grind

variable {R pt X n d} (hR : R.Ok) (hk : R.kind = .reshare) (hp : Pts R pt)
include hR hk
theorem recv_eq (b : Bool) : R.recv b = if b then R.N else R.S := by simp [Par.recv, hk]
theorem deg_eq (b : Bool) : R.deg b = if b then R.f' else R.f := by cases b <;> simp [Par.deg, hk]
theorem adm_of {μ : Bool → Nat → F → F} (h0 : ∀ m, ∃ a, ∀ x, μ false m x = a * ell pt R.cOld x)
    (h1 : ∀ m, ∃ a, ∀ x, μ true m x = a * ell pt R.cNew x) : Adm R pt μ := by
  have hl := hon_len hR hk
  intro b m
  rw [recv_eq hR hk, deg_eq hR hk]
  cases b
  · obtain ⟨a, e⟩ := h0 m
    exact ⟨(((ell_isPoly pt R.cOld).smul a).mono (by have := hR.S_cor; simp; omega)).congr e,
      fun c hc hC => by rw [e, ell_pt pt (hl.2.2.1 c hc hC)]; grind⟩
  · obtain ⟨a, e⟩ := h1 m
    exact ⟨(((ell_isPoly pt R.cNew).smul a).mono (by have := (hR.N_ok hk).2.2.2.2; simp; omega)).congr e,
      fun c hc hC => by rw [e, ell_pt pt (hl.2.2.2.1 c hc hC)]; grind⟩
omit hR hk in
theorem muK_old (m : Nat) : ∃ a, ∀ x, muK R pt X n d κ γ false m x = a * ell pt R.cOld x := by
  by_cases c : d ≤ m ∧ m < d + d
  · exact ⟨_, fun x => by simp only [muK, if_pos c]; exact negc_ell X n γ _ _ _⟩
  · exact ⟨0, fun x => by simp only [muK, if_neg c]; grind⟩
theorem adm_K : Adm R pt (muK R pt X n d κ γ) := adm_of hR hk (muK_old κ γ) fun m => by
  by_cases c : m < n
  · exact ⟨_, fun x => by simp only [muK, if_pos c]; rfl⟩
  by_cases c' : m < n + d
  · exact ⟨_, fun x => by simp only [muK, if_neg c, if_pos c']; exact negc_ell X n γ _ _ _⟩
  · exact ⟨0, fun x => by simp only [muK, if_neg c, if_neg c']; grind⟩
theorem adm_C (ε : E) : Adm R pt (muC R pt X d ε) := adm_of hR hk (fun m => by
  by_cases c : m < d
  · exact ⟨_, fun x => by simp only [muC, if_pos c]; rfl⟩
  · exact ⟨0, fun x => by simp only [muC, if_neg c]; grind⟩) fun _ => ⟨0, fun x => by simp only [muC]; grind⟩

include hp
theorem pdK_spec : (∀ m a b, ¬ (a ∈ R.hon R.S ∧ b ∈ R.hon R.S) → pdK R pt X n d κ γ m a b = 0) ∧
    ∀ m, ∀ i ∈ R.hon R.S, pad Fin.val R.S (pdK R pt X n d κ γ m) i = slack R pt X n d κ γ m i := by
  have h := exists_pd hR (slack R pt X n d κ γ) fun m => by
    have hg : ∃ a, ∀ x, gK R pt X n d κ γ m x = a * ell pt R.cOld x := by
      by_cases c : m < n
      · exact ⟨_, fun x => by simp only [gK, if_pos c]; rfl⟩
      · simp only [gK, if_neg c]; exact muK_old κ γ _
    obtain ⟨a, e⟩ := hg
    unfold slack
    rw [lsum_sub, dpart_sum hR hk hp, wt_sum_hon hR hk hp (g := gK R pt X n d κ γ m)
      ((((ell_isPoly pt R.cOld).smul a).mono (by have := hR.S_cor; omega)).congr e)
      fun c hc => by rw [e, ell_pt pt hc]; grind]
    have z1 : ell pt R.cOld 0 = 1 := ell_zero fun c _ => hp.ne c
    have z2 : ell pt R.cNew 0 = 1 := ell_zero fun c _ => hp.ne c
    simp only [gK, muK, z1, z2]
    by_cases c : m < n
    · simp only [if_pos c]; grind
    by_cases c' : m < n + d
    · rw [if_neg c, if_neg c, if_pos c', if_pos (by omega), show d + (m - n) - d = m - n by omega]; grind
    · rw [if_neg c, if_neg c, if_neg c', if_neg (by omega)]; grind
  unfold pdK; rw [dif_pos h]; exact choose_spec h

variable (t : Ix → F) (kn : Lab → Id → Id → Nat → F) {link : Id → Bool} {alt : Id → Alt} {i : Id} (del : Bool → Id → List F)
local notation "st" => mix R.C link alt i t kn
section Gen
variable {μ : Bool → Nat → F → F} (hμ : Adm R pt μ) (pd : Nat → Id → Id → F)
local notation "st'" => mix R.C link alt i (fun x => t x + dlt R pt μ pd x) kn
include hμ
theorem sh_old (hi : i ∈ R.hon R.S) {m : Nat} (hm : m < 2 ^ 22) :
    sh R pt st' del i (.inl m) = sh R pt st del i (.inl m) + μ false m (pt i) :=
  share_move hR hk hp hμ pd t kn (by rw [recv_eq hR hk]; exact hi) _ hm
theorem sh_new (hi : i ∈ R.hon R.N) {m : Nat} (hm : m < 2 ^ 22) :
    sh R pt st' del i (.inr m) = sh R pt st del i (.inr m) + μ true m (pt i) :=
  share_move hR hk hp hμ pd t kn (by rw [recv_eq hR hk]; exact hi) _ hm
end Gen

variable (hd : X.dim = d) (hn : n + d + d < 2 ^ 22)
include hd hn
section Key
local notation "st'" => mix R.C link alt i (fun x => t x + dlt R pt (muK R pt X n d κ γ) (pdK R pt X n d κ γ) x) kn
theorem term_K (hi : i ∈ R.hon R.S) {key key' : Nat → F} (hkey : ∀ m, m < n → key' m = key m - κ m * ell pt R.cOld (pt i))
    {m : Nat} (hm : m < n + d) : term R pt st' del key' n d i m = term R pt st del key n d i m := by
  have hs := pdK_spec (X := X) (n := n) (d := d) κ γ hR hk hp
  unfold term
  rw [part_move hR hk hp (adm_K κ γ hR hk) _ t kn hi (by omega), pad_move' hR hk _ t kn hi hs.1 (by omega), hs.2 m i hi,
    sh_old hR hk hp t kn del (adm_K κ γ hR hk) _ hi (by omega)]
  unfold slack gK
  by_cases c : m < n
  · simp only [if_pos c, hkey m c]; grind
  · simp only [if_neg c]; grind
theorem coin_K (hi : i ∈ R.hon R.S) {m : Nat} (hm : m < d) : sh R pt st' del i (.inl m) = sh R pt st del i (.inl m) := by
  rw [sh_old hR hk hp t kn del (adm_K κ γ hR hk) _ hi (by omega)]
  simp only [muK]; rw [if_neg (by omega)]; grind
theorem mask_K (hi : i ∈ R.hon R.N) {m : Nat} (hm : m < n) :
    sh R pt st' del i (.inr m) = sh R pt st del i (.inr m) - κ m * ell pt R.cNew (pt i) := by
  rw [sh_new hR hk hp t kn del (adm_K κ γ hR hk) _ hi (by omega)]
  simp only [muK, if_pos hm]; grind
omit hR hk hp hn in
theorem cmb_cancel (b b' v v' δ : Nat → F) (hb : ∀ c, c < d → b' c = b c + negc X n γ δ c) (hv : ∀ m, m < n → v' m = v m + δ m) :
    cmb X n γ (X.ofCoords b') v' = cmb X n γ (X.ofCoords b) v := by
  rw [X.ofCoords_congr (c' := fun c => b c + negc X n γ δ c) fun c hc => hb c (hd ▸ hc), X.ofCoords_add, ofCoords_negc,
    cmb_congr X n γ _ hv]
  unfold cmb
  have : lsum (List.range n) (fun t => γ ^ (t + 1) * X.emb (v t + δ t)) = lsum (List.range n) (fun t => γ ^ (t + 1) * X.emb (v t))
      + lsum (List.range n) fun t => γ ^ (t + 1) * X.emb (δ t) := by
    rw [← lsum_add]; exact lsum_congr fun t _ => by rw [X.hom.add]; grind
  rw [this]; grind
theorem row_K (hi : i ∈ R.hon R.places) {key key' : Nat → F}
    (hkey : i ∈ R.S → ∀ m, m < n → key' m = key m - κ m * ell pt R.cOld (pt i)) :
    row R pt X st' del key' n d γ i = row R pt X st del key n d γ i := by
  obtain ⟨h1, h2⟩ := mem_hon.1 hi
  unfold row eltAt
  by_cases c : i ∈ R.S
  · rw [if_pos c, if_pos c]
    refine cmb_cancel γ hd _ _ _ _ (fun t => - κ t * ell pt R.cOld (pt i)) (fun e he => ?_) fun m hm => by rw [hkey c m hm]; grind
    dsimp only
    rw [sh_old hR hk hp t kn del (adm_K κ γ hR hk) _ (mem_hon.2 ⟨c, h2⟩) (by omega)]
    simp only [muK]; rw [if_pos (by omega), show d + e - d = e by omega]
  · have hN : i ∈ R.hon R.N := mem_hon.2 ⟨(List.mem_append.1 h1).resolve_left c, h2⟩
    rw [if_neg c, if_neg c]
    refine cmb_cancel γ hd _ _ _ _ (fun t => - κ t * ell pt R.cNew (pt i)) (fun e he => ?_) fun m hm => by
      rw [mask_K κ γ hR hk hp t kn del hd hn hN hm]; grind
    dsimp only
    rw [sh_new hR hk hp t kn del (adm_K κ γ hR hk) _ hN (by omega)]
    simp only [muK]; rw [if_neg (by omega), if_pos (by omega), show n + e - n = e by omega]
end Key

section Coin
variable (ε : E)
local notation "st'" => mix R.C link alt i (fun x => t x + dlt R pt (muC R pt X d ε) (fun _ _ _ => 0) x) kn
theorem old_C (hi : i ∈ R.hon R.S) {m : Nat} (hm : m < 2 ^ 22) : sh R pt st' del i (.inl m) = sh R pt st del i (.inl m) +
    if m < d then X.coord ε m * ell pt R.cOld (pt i) else 0 :=
  sh_old hR hk hp t kn del (adm_C hR hk ε) _ hi hm
theorem new_C (hi : i ∈ R.hon R.N) {m : Nat} (hm : m < n + d) : sh R pt st' del i (.inr m) = sh R pt st del i (.inr m) := by
  rw [sh_new hR hk hp t kn del (adm_C hR hk ε) _ hi (by omega)]; simp only [muC]; grind
theorem term_C (hi : i ∈ R.hon R.S) (key : Nat → F) {m : Nat} (hm : m < n + d) :
    term R pt st' del key n d i m = term R pt st del key n d i m := by
  unfold term
  have e : dpart R pt (muC R pt X d ε) i m = 0 := by
    unfold dpart mvU; split
    · rw [lsum_eq_zero fun _ _ => by simp only [muC]; grind]; grind
    · grind
  rw [part_move hR hk hp (adm_C hR hk ε) _ t kn hi (by omega), e,
    pad_move' hR hk _ t kn hi (fun _ _ _ _ => rfl) (by omega), old_C hR hk hp t kn del hd hn ε hi (by omega),
    if_neg (show ¬ d + (m - n) < d by omega)]
  have : pad Fin.val R.S (fun _ _ => (0 : F)) i = 0 := lsum_eq_zero fun j _ => by split; rfl; split <;> grind
  rw [this]; grind
theorem row_C (hi : i ∈ R.hon R.places) (key : Nat → F) (g : E) :
    row R pt X st' del key n d g i = row R pt X st del key n d g i := by
  obtain ⟨h1, h2⟩ := mem_hon.1 hi
  unfold row eltAt
  by_cases c : i ∈ R.S
  · rw [if_pos c, if_pos c]
    congr 1; refine X.ofCoords_congr fun e he => ?_
    dsimp only
    rw [old_C hR hk hp t kn del hd hn ε (mem_hon.2 ⟨c, h2⟩) (by omega), if_neg (by omega)]; grind
  · have hN : i ∈ R.hon R.N := mem_hon.2 ⟨(List.mem_append.1 h1).resolve_left c, h2⟩
    rw [if_neg c, if_neg c, cmb_congr X n g _ fun m hm => new_C hR hk hp t kn del hd hn ε hN (by omega)]
    congr 1; exact X.ofCoords_congr fun e he => new_C hR hk hp t kn del hd hn ε hN (by omega)
end Coin
end

end E2E.PR
