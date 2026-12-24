import Model.AM.RStar
namespace E2E.AD.MR
open Lean.Grind MM Fields Classical E2E.PR
open MM.Reshare (cmb negc ofCoords_negc cmb_congr)
set_option linter.unusedSectionVars false

section
variable {F E : Type} [Field F] [Field E] (R : Par) (pt : Id → F) (X : Ext F E) (n d : Nat) (κ : Nat → F) (γ : E) (mO mN : F → F)
def muM : Bool → Nat → F → F
  | false, m, x => if d ≤ m ∧ m < d + d then negc X n γ (fun t => κ t * mO x) (m - d) else 0
  | true, m, x => if m < n then κ m * mN x else if m < n + d then negc X n γ (fun t => κ t * mN x) (m - n) else 0
/-- The change of what a party weighs by L_i at place m of round 4. -/
def gM (m : Nat) (x : F) : F := if m < n then κ m * mO x else muM X n d κ γ mO mN false (d + (m - n)) x
noncomputable def slackM (m : Nat) (i : Id) : F :=
  dpart R pt (muM X n d κ γ mO mN) i m - R.wt pt i * gM X n d κ γ mO mN m (pt i)
noncomputable def pdM (m : Nat) : Id → Id → F := star (R.hon R.S) (slackM R pt X n d κ γ mO mN m)
/-- The translation of the streams. -/
noncomputable def amtM : Ix → F := dlt R pt (muM X n d κ γ mO mN) (pdM R pt X n d κ γ mO mN)
structure Dir : Prop where
  po : IsPoly (R.f + 1) mO
  zo : mO 0 = mN 0
  co : ∀ c ∈ R.cOld, mO (pt c) = 0
  pn : IsPoly (R.f' + 1) mN
  cn : ∀ c ∈ R.cNew, mN (pt c) = 0

variable {R pt X n d mO mN}
theorem muM_old (m : Nat) : ∃ a, ∀ x, muM X n d κ γ mO mN false m x = a * mO x := by
  by_cases c : d ≤ m ∧ m < d + d
  · exact ⟨_, fun x => by simp only [muM, if_pos c]; exact negc_ell X n γ _ _ _⟩
  · exact ⟨0, fun x => by simp only [muM, if_neg c]; grind⟩
theorem muM_new (m : Nat) : ∃ a, ∀ x, muM X n d κ γ mO mN true m x = a * mN x := by
  by_cases c : m < n
  · exact ⟨_, fun x => by simp only [muM, if_pos c]; rfl⟩
  by_cases c' : m < n + d
  · exact ⟨_, fun x => by simp only [muM, if_neg c, if_pos c']; exact negc_ell X n γ _ _ _⟩
  · exact ⟨0, fun x => by simp only [muM, if_neg c, if_neg c']; grind⟩
theorem gM_old (m : Nat) : ∃ a, ∀ x, gM X n d κ γ mO mN m x = a * mO x := by
  by_cases c : m < n
  · exact ⟨_, fun x => by simp only [gM, if_pos c]; rfl⟩
  · simp only [gM, if_neg c]; exact muM_old κ γ _

variable (hR : R.Ok) (hk : R.kind = .reshare) (hp : Pts R pt) (hD : Dir R pt mO mN)
include hR hk hD
theorem adm_M : Adm R pt (muM X n d κ γ mO mN) := by
  have hl := hon_len hR hk
  intro b m
  rw [recv_eq hR hk, deg_eq hR hk]
  cases b
  · obtain ⟨a, e⟩ := muM_old (X := X) (n := n) (d := d) (mO := mO) (mN := mN) κ γ m
    exact ⟨(hD.po.smul a).congr e, fun c hc hC => by rw [e, hD.co c (hl.2.2.1 c hc hC)]; grind⟩
  · obtain ⟨a, e⟩ := muM_new (X := X) (n := n) (d := d) (mO := mO) (mN := mN) κ γ m
    exact ⟨(hD.pn.smul a).congr e, fun c hc hC => by rw [e, hD.cn c (hl.2.2.2.1 c hc hC)]; grind⟩
include hp
theorem pdM_spec : (∀ m a b, ¬ (a ∈ R.hon R.S ∧ b ∈ R.hon R.S) → pdM R pt X n d κ γ mO mN m a b = 0) ∧
    ∀ m, ∀ i ∈ R.hon R.S, pad Fin.val R.S (pdM R pt X n d κ γ mO mN m) i = slackM R pt X n d κ γ mO mN m i := by
  refine ⟨fun m a b h => star_zero _ _ h, fun m => star_hon_spec R hp.S.nodup ?_⟩
  obtain ⟨a, e⟩ := gM_old (X := X) (n := n) (d := d) (mO := mO) (mN := mN) κ γ m
  have e' : muM X n d κ γ mO mN true m 0 = gM X n d κ γ mO mN m 0 := by
    simp only [muM, gM, hD.zo]
    split
    · rfl
    · split
      · rw [if_pos (by omega), Nat.add_sub_cancel_left]
      · rw [if_neg (by omega)]
  unfold slackM
  rw [lsum_sub, dpart_sum hR hk hp, wt_sum_hon hR hk hp (g := gM X n d κ γ mO mN m) ((hD.po.smul a).congr e)
    fun c hc => by rw [e, hD.co c hc]; grind, e']
  grind
theorem amtM_quiet (x : Ix) (h : R.C x.2.2.1 = true ∨ R.C x.2.2.2.1 = true) : amtM R pt X n d κ γ mO mN x = 0 := by
  have hμ := adm_M (X := X) (n := n) (d := d) κ γ hR hk hD
  have key : ∀ kept ι (a b : Id), (a ∈ R.S → b ∈ R.recv kept) → R.C a = true ∨ R.C b = true →
      mvU R pt (muM X n d κ γ mO mN) kept ι a (pt b) = 0 := fun kept ι a b hb hc => by
    rcases hc with hc | hc
    · exact mvU_cor R pt _ kept ι hc _
    · by_cases ha : a ∈ R.S
      · exact mvU_bad R pt hμ ι a (hb ha) hc
      · unfold mvU; rw [if_neg (show a ∉ dealers R from fun z => ha (mem_hon.1 (List.mem_of_mem_take z)).1)]
  obtain ⟨k, ⟨⟨_ | _, kept⟩ | r, a, b, m⟩⟩ := x <;> simp only [amtM, dlt] <;> split
  · rename_i s; exact key kept _ a b (fun ha => (seeded_facts hR hk hp kept ha).1 s) h
  · rfl
  · rename_i s; rw [key kept _ a b (fun _ => s.2.1) h]; grind
  · rfl
  · exact star_hon R _ _ h
  · rfl

variable (t : Ix → F) (kn : Lab → Id → Id → Nat → F) {link : Id → Bool} {alt : Id → Alt} {i : Id} (del : Bool → Id → List F)
  (hd : X.dim = d) (hn : n + d + d < 2 ^ 22)
include hd hn
theorem term_M (hi : i ∈ R.hon R.S) {key key' : Nat → F} (hkey : ∀ m, m < n → key' m = key m + κ m * mO (pt i))
    {m : Nat} (hm : m < n + d) : term R pt (mix R.C link alt i (fun x => t x + dlt R pt (muM X n d κ γ mO mN) (pdM R pt X n d κ γ mO mN) x) kn)
      del key' n d i m = term R pt (mix R.C link alt i t kn) del key n d i m := by
  have hs := pdM_spec (X := X) (n := n) (d := d) κ γ hR hk hp hD
  unfold term
  rw [part_move hR hk hp (adm_M κ γ hR hk hD) _ t kn hi (by omega), pad_move' hR hk _ t kn hi hs.1 (by omega), hs.2 m i hi,
    sh_old hR hk hp t kn del (adm_M κ γ hR hk hD) _ hi (by omega)]
  unfold slackM gM
  by_cases c : m < n
  · simp only [if_pos c, hkey m c]; grind
  · simp only [if_neg c]; grind
theorem coin_M (hi : i ∈ R.hon R.S) {m : Nat} (hm : m < d) : sh R pt (mix R.C link alt i (fun x => t x + dlt R pt (muM X n d κ γ mO mN) (pdM R pt X n d κ γ mO mN) x) kn)
      del i (.inl m) = sh R pt (mix R.C link alt i t kn) del i (.inl m) := by
  rw [sh_old hR hk hp t kn del (adm_M κ γ hR hk hD) _ hi (by omega)]
  simp only [muM]; rw [if_neg (by omega)]; grind
theorem mask_M (hi : i ∈ R.hon R.N) {m : Nat} (hm : m < n) :
    sh R pt (mix R.C link alt i (fun x => t x + dlt R pt (muM X n d κ γ mO mN) (pdM R pt X n d κ γ mO mN) x) kn)
      del i (.inr m) = sh R pt (mix R.C link alt i t kn) del i (.inr m) + κ m * mN (pt i) := by
  rw [sh_new hR hk hp t kn del (adm_M κ γ hR hk hD) _ hi (by omega)]
  simp only [muM, if_pos hm]
theorem row_M (hi : i ∈ R.hon R.places) {key key' : Nat → F}
    (hkey : i ∈ R.S → ∀ m, m < n → key' m = key m + κ m * mO (pt i)) :
    row R pt X (mix R.C link alt i (fun x => t x + dlt R pt (muM X n d κ γ mO mN) (pdM R pt X n d κ γ mO mN) x) kn)
      del key' n d γ i = row R pt X (mix R.C link alt i t kn) del key n d γ i := by
  obtain ⟨h1, h2⟩ := mem_hon.1 hi
  unfold row eltAt
  by_cases c : i ∈ R.S
  · rw [if_pos c, if_pos c]
    refine cmb_cancel γ hd _ _ _ _ (fun t => κ t * mO (pt i)) (fun e he => ?_) fun m hm => hkey c m hm
    dsimp only
    rw [sh_old hR hk hp t kn del (adm_M κ γ hR hk hD) _ (mem_hon.2 ⟨c, h2⟩) (by omega)]
    simp only [muM]; rw [if_pos (by omega), show d + e - d = e by omega]
  · have hN : i ∈ R.hon R.N := mem_hon.2 ⟨(List.mem_append.1 h1).resolve_left c, h2⟩
    rw [if_neg c, if_neg c]
    refine cmb_cancel γ hd _ _ _ _ (fun t => κ t * mN (pt i)) (fun e he => ?_) fun m hm =>
      mask_M κ γ hR hk hp hD t kn del hd hn hN hm
    dsimp only
    rw [sh_new hR hk hp t kn del (adm_M κ γ hR hk hD) _ hN (by omega)]
    simp only [muM]; rw [if_neg (by omega), if_pos (by omega), show n + e - n = e by omega]
end

end E2E.AD.MR
