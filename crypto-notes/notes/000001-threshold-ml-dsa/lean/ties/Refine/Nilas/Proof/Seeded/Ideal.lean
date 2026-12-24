import Refine.Nilas.Proof.Seeded.Book
import Refine.Nilas.Proof.Seeded.IdealTwin
/-! # What ties the ideal box to the book of the reduction -/
noncomputable section
namespace Refine.Nilas.Seeded.Ideal
open Aeneas Aeneas.Std Common Common.Hop Rust nilas Classical Function
open Refine.Nilas.Code
variable (weak : Bool)

/-- The party of run `ℓ` is corrupted, and the same for the owner of a hidden input. -/
def Gone (lines : List Line) (cs : List ℕ) (ℓ : ℕ) : Prop := ∃ L ∈ lines[ℓ]?, L.p ∈ cs
def GoneH (lines : List Line) (cs : List ℕ) (h : ℕ) : Prop := if weak then h ∈ cs else Gone lines cs h
def Held (d : Desk) (N : Names) : Bool × ℕ × Bytes → Fresh → Prop
  | (false, h, r), y => ∃ ℓ D, d.shares[ℓ]? = some (h, r, D) ∧ Has (N true) ℓ ∧ y = patch D (nameOf (N true) ℓ)
  | (true, ℓ, r), y => (ℓ, r, y) ∈ d.nonces
def Done (d : Desk) (set : List ((Bool × ℕ × Bytes) × Fresh)) (ℓ : ℕ) : Prop :=
  (∀ h r D, d.shares[ℓ]? = some (h, r, D) → ∃ x ∈ set, x.1 = (false, h, r)) ∧
    ∀ r y, (ℓ, r, y) ∈ d.nonces → ∃ x ∈ set, x.1 = (true, ℓ, r)
def key (e : ℕ × Bytes × Fresh) : ℕ × Bytes := (e.1, e.2.1)
structure Desked (d : Desk) (lines : List Line) (s : Code.State) : Prop where
  length : d.shares.length = lines.length
  shares : ∀ ℓ, ∀ L ∈ lines[ℓ]?, ∃ v ∈ ghost s ℓ, d.shares[ℓ]? = some (handle weak L.p ℓ, L.rest, v.2.1.2)
  nonces : ∀ ℓ r y, (ℓ, r, y) ∈ d.nonces ↔ ∃ L ∈ lines[ℓ]?, ∃ v ∈ ghost s ℓ, ∃ j < L.seeds.length, ∃ x ∈ v.2.2 j,
    r = rest (L.seeds.getD j 0) L.kid (Nilas.le 4 j) ∧ y = x.2
  places : (d.shares.map key).Nodup
  spots : (d.nonces.map key).Nodup
  shown : ∀ h ∈ d.shown, GoneH weak lines s.corrupt h
structure Noted (d : Desk) (B : Book) (cs : List ℕ) : Prop where
  right : ∀ x ∈ B.set, Held d B.shown x.1 x.2
  hid : ∀ h, Has (B.shown false) h → GoneH weak B.lines cs h ∧ ∀ ℓ, d.Under h ℓ → Done d B.set ℓ
  hedges : ∀ ℓ, Has (B.shown true) ℓ → Gone B.lines cs ℓ ∧ Done d B.set ℓ

variable {weak} {d : Desk} {lines lines' : List Line} {s s' : Code.State} {B : Book} {cs cs' : List ℕ} {N : Names}
theorem key_unique {l : List (ℕ × Bytes × Fresh)} (h : (l.map key).Nodup) {i j : ℕ} {e e'} (hi : l[i]? = some e)
    (hj : l[j]? = some e') (k : key e = key e') : i = j := by
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff h (hi := by simpa using li) (hj := by simpa using lj)).1 (by simpa using k)
theorem Held.eq (hp : (d.shares.map key).Nodup) (hn : (d.nonces.map key).Nodup) {c y} (h : Held d N c y) : d.held N c = some y := by
  obtain ⟨_ | _, k, r⟩ := c
  · obtain ⟨ℓ, D, e, -, rfl⟩ := h
    have m : ((k, r, D), ℓ) ∈ d.shares.zipIdx := List.mem_zipIdx_iff_getElem?.2 e
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, m, by simp⟩ :
      (d.shares.zipIdx.find? fun e => e.1.1 = k ∧ e.1.2.1 = r).isSome)
    have q := List.find?_some hx
    replace q := of_decide_eq_true q
    have e' := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hx)
    have := key_unique hp e' e (Prod.ext q.1 q.2)
    rw [this, e] at e'
    simp only [Desk.held, hx, Option.map_some, this, ← Option.some.inj e']
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, h, by simp⟩ :
      (d.nonces.find? fun e => e.1 = k ∧ e.2.1 = r).isSome)
    have q := List.find?_some hx
    replace q := of_decide_eq_true q
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hx)
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (show (k, r, y) ∈ d.nonces from h)
    obtain rfl := key_unique hn hi hj (Prod.ext q.1 q.2)
    simp only [Desk.held, hx, Option.map_some, Option.some.inj (hi.symm.trans hj)]
/-- At a name that was shown, the book and the desk hold the same values. -/
theorem lookup (hd : Desked weak d lines s) (hn : Noted weak d B cs) {b h r} (hh : Has (B.shown b) h) :
    (B.set.find? (·.1 = (b, h, r))).map (·.2) = d.held B.shown (b, h, r) := by
  rcases e : B.set.find? (·.1 = (b, h, r)) with _ | x
  · have no : ∀ x ∈ B.set, x.1 ≠ (b, h, r) := fun x hx q => List.find?_eq_none.1 e x hx (decide_eq_true q)
    rw [e]
    symm
    cases b
    · refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun x hx q => ?_)
      have q := of_decide_eq_true q
      have e' := List.mem_zipIdx_iff_getElem?.1 hx
      obtain ⟨y, hy, k⟩ := ((hn.hid h hh).2 x.2 ⟨_, e', q.1⟩).1 h r x.1.2.2 (by rw [e', ← q.1, ← q.2])
      exact no y hy k
    · refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun x hx q => ?_)
      have q := of_decide_eq_true q
      obtain ⟨y, hy, k⟩ := (hn.hedges h hh).2.2 r x.2.2 (by rw [← q.1, ← q.2]; exact hx)
      exact no y hy k
  · have := (hn.right x (List.mem_of_find?_eq_some e)).eq hd.places hd.spots
    have q := List.find?_some e
    rw [of_decide_eq_true q] at this
    rw [e]; exact this.symm

/-- The lines keep their parties. -/
def Along (lines lines' : List Line) : Prop := ∀ ℓ : ℕ, ∀ L ∈ lines[ℓ]?, ∃ L' ∈ lines'[ℓ]?, L'.p = L.p
theorem Gone.mono {ℓ} (h : Gone lines cs ℓ) (hl : Along lines lines') (hc : cs ⊆ cs') : Gone lines' cs' ℓ := by
  obtain ⟨L, e, m⟩ := h
  obtain ⟨L', e', q⟩ := hl ℓ L e
  exact ⟨L', e', q ▸ hc m⟩
theorem GoneH.mono {k} (h : GoneH weak lines cs k) (hl : Along lines lines') (hc : cs ⊆ cs') : GoneH weak lines' cs' k := by
  unfold GoneH at h ⊢
  split at h <;> rename_i c
  · rw [if_pos c]; exact hc h
  · rw [if_neg c]; exact h.mono hl hc
theorem Along.refl (lines : List Line) : Along lines lines := fun _ L e => ⟨L, e, rfl⟩
theorem Along.modify (lines : List Line) (ℓ : ℕ) {f : Line → Line} (hf : ∀ L, (f L).p = L.p) : Along lines (lines.modify ℓ f) :=
  fun j L e => by
    by_cases c : ℓ = j
    · subst c; exact ⟨f L, by rw [List.getElem?_modify_eq, show lines[ℓ]? = some L from e]; rfl, hf L⟩
    · exact ⟨L, by rw [List.getElem?_modify_ne _ _ c]; exact e, rfl⟩
theorem Along.append (lines : List Line) (L : Line) : Along lines (lines ++ [L]) := fun j L' e =>
  ⟨L', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, rfl⟩
theorem Noted.along (h : Noted weak d B cs) (hl : Along B.lines lines') (hc : cs ⊆ cs') :
    Noted weak d { B with lines := lines' } cs' :=
  ⟨h.right, fun k hk => ⟨(h.hid k hk).1.mono hl hc, (h.hid k hk).2⟩, fun k hk => ⟨(h.hedges k hk).1.mono hl hc, (h.hedges k hk).2⟩⟩
theorem Desked.same (h : Desked weak d lines s) (hg : ghost s' = ghost s) (hc : s.corrupt ⊆ s'.corrupt) : Desked weak d lines s' :=
  ⟨h.length, hg ▸ h.shares, hg ▸ h.nonces, h.places, h.spots, fun k hk => (h.shown k hk).mono (.refl _) hc⟩
theorem Desked.kid (h : Desked weak d lines s) {ℓ : ℕ} (k : Dig) (he : ∀ L ∈ lines[ℓ]?, L.seeds = []) :
    Desked weak d (lines.modify ℓ fun L => { L with kid := k }) s := by
  refine ⟨h.length.trans (List.length_modify ..).symm, fun j L e => ?_, fun j r y => (h.nonces j r y).trans ?_, h.places, h.spots,
    fun k hk => (h.shown k hk).mono (.modify _ _ fun _ => rfl) (List.Subset.refl _)⟩
  · by_cases c : ℓ = j
    · subst c
      rw [List.getElem?_modify_eq] at e
      obtain ⟨L', e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact h.shares ℓ L' e'
    · rw [List.getElem?_modify_ne _ _ c] at e; exact h.shares j L e
  · by_cases c : ℓ = j
    · subst c
      rw [List.getElem?_modify_eq]
      refine iff_of_false ?_ ?_
      · rintro ⟨L, e, v, -, i, hi, -⟩; rw [he L e] at hi; cases hi
      · rintro ⟨L, e, v, -, i, hi, -⟩
        obtain ⟨L', e', rfl⟩ := Option.map_eq_some_iff.1 e
        rw [show L'.seeds = [] from he L' e'] at hi; cases hi
    · rw [List.getElem?_modify_ne _ _ c]

/-! ## A new share -/
theorem line_of (hd : Desked weak d lines s) {ℓ e} (he : d.shares[ℓ]? = some e) :
    ∃ L ∈ lines[ℓ]?, e.1 = handle weak L.p ℓ ∧ e.2.1 = L.rest := by
  have lt : ℓ < lines.length := hd.length ▸ (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨v, -, q⟩ := hd.shares ℓ _ (List.getElem?_eq_getElem lt)
  obtain rfl := Option.some.inj (he.symm.trans q)
  exact ⟨_, List.getElem?_eq_getElem lt, rfl, rfl⟩
theorem not_goneH {p : ℕ} (hc : p ∉ cs) : ¬ GoneH weak lines cs (handle weak p lines.length) := by
  unfold GoneH handle
  cases weak
  · rintro ⟨L, e, -⟩; simp at e
  · exact hc
theorem share_valid (hd : Desked weak d lines s) {K p : ℕ} {r : Bytes} (hK : lines.length < K) (hp : p < K) (hc : p ∉ s.corrupt)
    (hr : r.length = 129) (new : ¬ (weak ∧ (p, r) ∈ lines.map fun L => (L.p, L.rest))) :
    d.Share weak K (handle weak p lines.length) r := by
  refine ⟨hd.length ▸ hK, by unfold handle; split <;> assumption, by unfold place; split <;> omega,
    fun c => not_goneH hc (hd.shown _ c), fun e he q => ?_⟩
  obtain ⟨ℓ, he⟩ := List.getElem?_of_mem he
  obtain ⟨L, hL, q1, q2⟩ := line_of hd he
  obtain ⟨k1, k2⟩ := Prod.mk.inj q
  cases weak
  · have := (List.getElem?_eq_some_iff.1 hL).1
    simp only [handle, Bool.false_eq_true, if_false] at q1 k1; omega
  · exact new ⟨rfl, List.mem_map.2 ⟨L, List.mem_of_getElem? hL, Prod.ext (q1.symm.trans k1) (q2.symm.trans k2)⟩⟩
theorem Desked.offer (hd : Desked weak d lines s) (hn : lines.length = s.next) {K p : ℕ} {r : Bytes} {v : Run} {D : Fresh}
    (ok : d.Share weak K (handle weak p lines.length) r) (h1 : v.share.2 = D) :
    Desked weak { d with shares := d.shares ++ [(handle weak p lines.length, r, D)] } (lines ++ [⟨p, r, 0, []⟩])
      { s with runs := update s.runs s.next (some v), next := s.next + 1 } := by
  have old : ∀ j, j ≠ lines.length → ghost { s with runs := update s.runs s.next (some v), next := s.next + 1 } j = ghost s j ∧
      (lines ++ [(⟨p, r, 0, []⟩ : Line)])[j]? = lines[j]? := fun j c => ⟨by simp only [ghost, update_of_ne (hn ▸ c)], by
    rcases lt_or_gt_of_ne c with c | c
    · exact List.getElem?_append_left c
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]⟩
  refine ⟨by simp [hd.length], fun j L e => ?_, fun j r' y => (hd.nonces j r' y).trans ?_, ?_, hd.spots,
    fun k hk => (hd.shown k hk).mono (.append _ _) (List.Subset.refl _)⟩
  · by_cases c : j = lines.length
    · subst c
      rw [List.getElem?_concat_length] at e
      obtain rfl := Option.some.inj e
      refine ⟨(v.p, v.share, v.nonces), by simp [ghost, hn], ?_⟩
      rw [← hd.length, List.getElem?_concat_length, h1]
    · rw [(old j c).2] at e
      obtain ⟨u, hu, q⟩ := hd.shares j L e
      exact ⟨u, (old j c).1 ▸ hu, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1).trans q⟩
  · by_cases c : j = lines.length
    · subst c
      refine iff_of_false ?_ ?_
      · rintro ⟨L, e, -⟩; simp at e
      · rintro ⟨L, e, u, -, i, hi, -⟩
        rw [List.getElem?_concat_length] at e
        obtain rfl := Option.some.inj e
        cases hi
    · rw [(old j c).1, (old j c).2]
  · rw [List.map_append, List.map_singleton]
    exact List.Nodup.append hd.places (List.nodup_singleton _) fun x hx q => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact ok.2.2.2.2 e he (List.mem_singleton.1 q)
theorem Noted.offer (h : Noted weak d B cs) (hl : d.shares.length = B.lines.length) {p : ℕ} (hc : p ∉ cs) (r : Bytes) (D : Fresh) :
    Noted weak { d with shares := d.shares ++ [(handle weak p B.lines.length, r, D)] } B cs := by
  have done : ∀ ℓ, ℓ ≠ d.shares.length → Done d B.set ℓ →
      Done { d with shares := d.shares ++ [(handle weak p B.lines.length, r, D)] } B.set ℓ := fun ℓ c k =>
    ⟨fun h' r' D' e => k.1 h' r' D' (by
      rcases lt_or_gt_of_ne c with c | c
      · exact (List.getElem?_append_left c).symm.trans e
      · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e), k.2⟩
  refine ⟨fun x hx => ?_, fun k hk => ⟨(h.hid k hk).1, fun ℓ ⟨e, he, q⟩ => ?_⟩, fun k hk => ⟨(h.hedges k hk).1, done k (fun c => ?_) (h.hedges k hk).2⟩⟩
  · have := h.right x hx
    obtain ⟨⟨_ | _, k, r'⟩, y⟩ := x
    · obtain ⟨ℓ, D', e, q⟩ := this
      exact ⟨ℓ, D', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, q⟩
    · exact this
  · by_cases c : ℓ = d.shares.length
    · subst c
      have he : (d.shares ++ [(handle weak p B.lines.length, r, D)])[d.shares.length]? = some e := he
      rw [List.getElem?_concat_length] at he
      obtain rfl := Option.some.inj he
      exact absurd (h.hid k hk).1 (q ▸ not_goneH hc)
    · refine done ℓ c ((h.hid k hk).2 ℓ ⟨e, ?_, q⟩)
      have he : (d.shares ++ [(handle weak p B.lines.length, r, D)])[ℓ]? = some e := he
      have := (List.getElem?_eq_some_iff.1 he).1
      simp only [List.length_append, List.length_singleton] at this
      exact (List.getElem?_append_left (by omega)).symm.trans he
  · obtain ⟨L, e, -⟩ := (h.hedges k hk).1
    have := (List.getElem?_eq_some_iff.1 e).1
    omega

/-! ## A new nonce -/
theorem le_four {i j : ℕ} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (h : Nilas.le 4 i = Nilas.le 4 j) : i = j := by
  have k := fun n : Fin 4 => congrArg Fin.val (congrFun (List.ofFn_injective h) n)
  have h0 := k 0; have h1 := k 1; have h2 := k 2; have h3 := k 3
  simp only [Fin.val_ofNat, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reducePow] at h0 h1 h2 h3
  omega
theorem nonce_valid (hd : Desked weak d lines s) {ℓ : ℕ} {L : Line} (hL : lines[ℓ]? = some L) (hc : L.p ∉ s.corrupt)
    (small : L.seeds.length < 2 ^ 32) (named : Dig) : d.Nonce ℓ (rest named L.kid (Nilas.le 4 L.seeds.length)) := by
  obtain ⟨v, -, e⟩ := hd.shares ℓ L hL
  refine ⟨⟨_, e, fun c => ?_⟩, by simp [rest], fun x hx q => ?_⟩
  · have := hd.shown _ c
    unfold GoneH handle at this
    cases weak
    · obtain ⟨L', e', m⟩ := this
      cases hL.symm.trans e'; exact hc m
    · exact hc this
  · obtain ⟨k1, k2⟩ := Prod.mk.inj q
    obtain ⟨L', e', u, -, j, hj, y, -, q1, -⟩ := (hd.nonces ℓ x.2.1 x.2.2).1 (by rw [← k1]; exact hx)
    cases hL.symm.trans e'
    have := (List.append_inj (k2.symm.trans q1) (by simp only [List.length_append, List.length_ofFn])).2
    have := le_four small (by omega) this
    omega
theorem Desked.commit (hd : Desked weak d lines s) {ℓ : ℕ} {L : Line} (hL : lines[ℓ]? = some L) {named seed : Dig} {D : Fresh}
    (ok : d.Nonce ℓ (rest named L.kid (Nilas.le 4 L.seeds.length))) {r r' : Run} (hr : s.runs ℓ = some r) (h2 : r'.share = r.share)
    (h3 : r'.nonces = update r.nonces L.seeds.length (some (seed, D))) :
    Desked weak { d with nonces := (ℓ, rest named L.kid (Nilas.le 4 L.seeds.length), D) :: d.nonces }
      (lines.modify ℓ fun L => { L with seeds := L.seeds ++ [named] }) { s with runs := update s.runs ℓ (some r') } := by
  have old : ∀ j, ℓ ≠ j → ghost { s with runs := update s.runs ℓ (some r') } j = ghost s j := fun j c => by
    simp only [ghost, update_of_ne (Ne.symm c)]
  have g0 : ghost s ℓ = some (r.p, r.share, r.nonces) := by simp only [ghost, hr, Option.map_some]
  have g1 : ghost { s with runs := update s.runs ℓ (some r') } ℓ = some (r'.p, r'.share, r'.nonces) := by
    simp only [ghost, update_self, Option.map_some]
  have l1 : (lines.modify ℓ fun L => { L with seeds := L.seeds ++ [named] })[ℓ]? = some { L with seeds := L.seeds ++ [named] } := by
    rw [List.getElem?_modify_eq, hL]; rfl
  refine ⟨hd.length.trans (List.length_modify ..).symm, fun j L' e => ?_, fun j u y => ?_, hd.places, ?_,
    fun k hk => (hd.shown k hk).mono (.modify _ _ fun _ => rfl) (List.Subset.refl _)⟩
  · by_cases c : ℓ = j
    · subst c
      obtain rfl := Option.some.inj (l1.symm.trans e)
      obtain ⟨v, hv, q⟩ := hd.shares ℓ L hL
      obtain rfl := Option.some.inj (g0.symm.trans hv)
      exact ⟨_, g1, h2 ▸ q⟩
    · rw [List.getElem?_modify_ne _ _ c] at e; rw [old j c]; exact hd.shares j L' e
  · by_cases c : ℓ = j
    · subst c
      simp only [List.mem_cons, hd.nonces ℓ u y, hL, l1, g0, g1, Option.mem_def, Option.some.injEq, exists_eq_left', h3,
        List.length_append, List.length_singleton, Prod.mk.injEq, true_and]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨j, hj, x, hx, q⟩)
        · exact ⟨L.seeds.length, by omega, (seed, y), update_self .., by simp, rfl⟩
        · exact ⟨j, by omega, x, by rwa [update_of_ne hj.ne], by rwa [List.getD_append _ _ _ _ hj]⟩
      · rintro ⟨j, hj, x, hx, q⟩
        by_cases e : j = L.seeds.length
        · subst e
          rw [update_self] at hx
          obtain rfl := Option.some.inj hx
          exact .inl (by simpa using q)
        · have hj : j < L.seeds.length := by omega
          exact .inr ⟨j, hj, x, by rwa [update_of_ne e] at hx, by rwa [List.getD_append _ _ _ _ hj] at q⟩
    · rw [List.getElem?_modify_ne _ _ c, old j c, ← hd.nonces j u y, List.mem_cons]
      exact or_iff_right fun q => c (congrArg Prod.fst q).symm
  · rw [List.map_cons]
    refine List.nodup_cons.2 ⟨fun hx => ?_, hd.spots⟩
    obtain ⟨e, he, q⟩ := List.mem_map.1 hx
    exact ok.2.2 e he q
theorem Noted.commit (h : Noted weak d B cs) (hd : Desked weak d B.lines s) {ℓ : ℕ} {L : Line} (hL : B.lines[ℓ]? = some L)
    (hc : L.p ∉ cs) (r : Bytes) (D : Fresh) : Noted weak { d with nonces := (ℓ, r, D) :: d.nonces } B cs := by
  have done : ∀ j, j ≠ ℓ → Done d B.set j → Done { d with nonces := (ℓ, r, D) :: d.nonces } B.set j := fun j c k =>
    ⟨k.1, fun r' y e => k.2 r' y ((List.mem_cons.1 e).resolve_left fun q => c (congrArg Prod.fst q))⟩
  refine ⟨fun x hx => ?_, fun k hk => ⟨(h.hid k hk).1, fun j hj => done j (fun c => ?_) ((h.hid k hk).2 j hj)⟩,
    fun k hk => ⟨(h.hedges k hk).1, done k (fun c => ?_) (h.hedges k hk).2⟩⟩
  · have := h.right x hx
    obtain ⟨⟨_ | _, k, r'⟩, y⟩ := x
    · exact this
    · exact List.mem_cons_of_mem _ this
  · subst c
    obtain ⟨e, he, rfl⟩ := hj
    obtain ⟨L', e', q, -⟩ := line_of hd he
    cases hL.symm.trans e'
    have := (h.hid _ hk).1
    rw [q] at this
    unfold GoneH handle at this
    cases weak
    · obtain ⟨L', e', m⟩ := this
      cases hL.symm.trans e'; exact hc m
    · exact hc this
  · subst c
    obtain ⟨L', e', m⟩ := (h.hedges k hk).1
    cases hL.symm.trans e'; exact hc m
end Refine.Nilas.Seeded.Ideal
