import ExactSeeds.SlotRuns.Proof.BoxDefs
import SeedEngine.Proof.Pads
import SeedEngine.Proof.CoversWords
/-! Translations of the hidden table that keep all logged messages and MACs. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Box
open Classical Finset Function Common Engine
open SeedEngine (signed Sets)
open SeedEngine.Proof.Pad (signed_add signed_zero signed_signed sum_signed)
open SeedEngine.Proof.Cover (cover_add cover_zero covers_span decode_word word_zero word_unit)
variable {Γ : Profile} {G : Engine Γ}

/-- Pads on the pairs with one member b give all other members any values. The member b gets minus their sum. -/
theorem star {A : Type} [AddCommGroup A] {T : Finset G.H} {b : G.H} (hb : b ∈ T) (z : G.H → A) : ∃ P : Sym2 G.H → A,
    (∀ l ∈ T.erase b, ∑ l' ∈ T.erase l, signed l l' (P s(l, l')) = z l) ∧
      ∑ l' ∈ T.erase b, signed b l' (P s(b, l')) = -∑ l ∈ T.erase b, z l := by
  let P (a : Sym2 G.H) : A := ∑ l ∈ T.erase b, if a = s(l, b) then signed l b (z l) else 0
  have one : ∀ l ∈ T.erase b, ∑ l' ∈ T.erase l, signed l l' (P s(l, l')) = z l := fun l hl => by
    have ne := (mem_erase.1 hl).1
    rw [sum_eq_single_of_mem b (mem_erase.2 ⟨ne.symm, hb⟩) fun l' _ e => ?_]
    · rw [show P s(l, b) = signed l b (z l) from ?_, signed_signed]
      refine (sum_eq_single_of_mem l hl fun l' _ e => if_neg ?_).trans (if_pos rfl)
      simp [e.symm, ne]
    · rw [show P s(l, l') = 0 from sum_eq_zero fun l'' _ => if_neg (by simp [e, ne]), signed_zero]
  refine ⟨P, one, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← sum_congr rfl one, add_sum_erase T (fun j => ∑ l ∈ T.erase j, signed j l (P s(j, l))) hb]
  exact sum_signed T P

/-- The streams as a product. -/
def parts (G : Engine Γ) : G.Streams ≃ (G.Tag → Sets G.H Γ.f → G.One) × (G.Tag → Sets G.H Γ.f → Fin 3 → G.H → G.Blinds) ×
    (ZMod (2 ^ 16) → G.Dg → Sym2 G.H → G.Msg) × (G.Dg → G.H → Sym2 G.H → G.Ver) × (G.Dg → G.H → G.H → G.Mac) ×
    (ZMod (2 ^ 16) → G.Dg → Finset G.H → G.Packet) where
  toFun w := (w.mask, w.blind, w.pad, w.verdict, w.mac, w.cover)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option synthInstance.maxSize 4096 in
instance : AddCommGroup G.Streams := (parts G).addCommGroup
theorem add_blind (w e : G.Streams) (x U n v c i) : (w + e).blind x U n v c i = w.blind x U n v c i + e.blind x U n v c i := rfl
theorem add_pad (w e : G.Streams) (r g p a x) : (w + e).pad r g p a x = w.pad r g p a x + e.pad r g p a x := rfl
theorem add_verdict (w e : G.Streams) (g v p c) : (w + e).verdict g v p c = w.verdict g v p c + e.verdict g v p c := rfl
theorem add_mac (w e : G.Streams) (g j v) : (w + e).mac g j v = w.mac g j v + e.mac g j v := rfl
theorem add_cover (w e : G.Streams) (r g K c n) : (w + e).cover r g K c n = w.cover r g K c n + e.cover r g K c n := rfl

variable (C : Finset G.H)
/-- The signed pads of j with the other honest members of S. -/
def padSum {A : Type} [AddCommGroup A] (S : Finset G.H) (j : G.H) (P : Sym2 G.H → A) : A :=
  ∑ l ∈ (S \ C).erase j, signed j l (P s(j, l))
theorem padSum_add {A : Type} [AddCommGroup A] (S : Finset G.H) (j : G.H) (P P' : Sym2 G.H → A) :
    padSum C S j (fun p => P p + P' p) = padSum C S j P + padSum C S j P' := by
  simp only [padSum, signed_add, sum_add_distrib]
theorem padSum_zero {A : Type} [AddCommGroup A] (S : Finset G.H) (j : G.H) : padSum C S j (fun _ => (0 : A)) = 0 := by
  simp only [padSum, signed_zero, sum_const_zero]
/-- The hidden part of a value of Verdict. -/
def hiddenTo (w : G.Streams) (g : G.Dg) (j : G.H) (f : Frame G) (d : Own G) (v : G.H) (c : Rg) : G.Vd c :=
  G.cut c (∑ i, w.blind f.lab.1 G.plus f.lab.2 v c i * d.κ c i) + padSum C f.O j fun p => w.verdict g v p c
theorem hiddenTo_add (w e : G.Streams) (g j f d v c) :
    hiddenTo C (w + e) g j f d v c = hiddenTo C w g j f d v c + hiddenTo C e g j f d v c := by
  simp only [hiddenTo, add_blind, add_verdict, add_mul, sum_add_distrib, padSum_add, map_add]
  abel
theorem hiddenCover_add (c O) (z z' : Finset G.H → G.P c) (j) :
    hiddenCover C c O (fun K => z K + z' K) j = hiddenCover C c O z j + hiddenCover C c O z' j := cover_add _ z z' j
theorem hiddenCover_zero (c O) (j : G.H) : hiddenCover C c O (fun _ => 0) j = 0 := cover_zero ..
theorem realTo_eq (w : G.Streams) (g j f d v c) :
    realTo C w g j f d v c = if f.rings c then d.b v c + hiddenTo C w g j f d v c else 0 := by
  simp only [realTo, hiddenTo, padSum, add_assoc]
theorem send_eq (w : G.Streams) (g j f d) : boxReal C w (.send g j f d) =
    (fun a x => if j ∈ f.S a x then d.t a x + padSum C (f.S a x) j fun p => w.pad f.r g p a x else 0,
      fun v c => if v ∈ f.O.erase j ∧ f.rings c then d.b v c + hiddenTo C w g j f d v c else 0,
      fun c n => if j ∈ f.O ∧ f.B c n then d.p c n + hiddenCover C c f.O (w.cover f.r g · c n) j else 0) := by
  refine Prod.ext rfl (Prod.ext (funext fun v => funext fun c => ?_) rfl)
  show (if v ∈ f.O.erase j then realTo C w g j f d v else 0) c = _
  by_cases h : v ∈ f.O.erase j <;> simp only [h, if_true, if_false, realTo_eq, true_and, false_and, Pi.zero_apply]

variable (L : BoxLog G)
/-- The table gives each logged message and MAC. -/
def Gives (w : G.Streams) : Prop :=
  (∀ g j f d m, L.sent g j = some (f, d, m) → boxReal C w (.send g j f d) = m) ∧
    ∀ g j ends m, L.macs g j = some (ends, m) → boxReal C w (.mac g j ends) = m
/-- Senders are honest and online, and all senders under one digest share the frame. -/
def Neat : Prop := ∀ g j f d m, L.sent g j = some (f, d, m) → j ∈ f.O \ C ∧ ∀ l y, L.sent g l = some y → y.1 = f
/-- The translation adds nothing to a logged value. -/
structure Null (e : G.Streams) : Prop where
  pad : ∀ g j f d m, L.sent g j = some (f, d, m) → ∀ a x, j ∈ f.S a x → padSum C (f.S a x) j (fun p => e.pad f.r g p a x) = 0
  verdict : ∀ g j f d m, L.sent g j = some (f, d, m) → ∀ v c, v ∈ f.O.erase j → f.rings c → hiddenTo C e g j f d v c = 0
  mac : ∀ g j ends m, L.macs g j = some (ends, m) → ∀ v ∈ ends, e.mac g j v = 0
  cover : ∀ g j f d m, L.sent g j = some (f, d, m) → ∀ c n, hiddenCover C c f.O (e.cover f.r g · c n) j = 0
variable {C L}
theorem Null.keeps {e : G.Streams} (h : Null C L e) (w : G.Streams) : Gives C L (w + e) ↔ Gives C L w := by
  refine and_congr (forall₅_congr fun g j f d m => imp_congr_right fun s => Eq.congr_left ?_)
    (forall₄_congr fun g j ends m => imp_congr_right fun s => Eq.congr_left (funext fun v => ?_))
  · rw [send_eq, send_eq]
    refine Prod.ext (funext₂ fun a x => ?_) (Prod.ext (funext₂ fun v c => ?_) (funext₂ fun c n => ?_))
    · refine if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
      simp only [add_pad, padSum_add, h.pad g j f d m s a x k, add_zero]
    · refine if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
      rw [hiddenTo_add, h.verdict g j f d m s v c k.1 k.2, add_zero]
    · simp only [add_cover, hiddenCover_add, h.cover g j f d m s c n, add_zero]
  · refine if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
    simp only [add_mac, h.mac g j ends m s v k, add_zero]

variable (C L)
/-- A shift β of the blinds toward v in the ring c under the label lab, with pads P toward v, adds nothing to a logged value under g. -/
def Evens (lab : G.Tag × Fin 3) (v : G.H) (c : Rg) (β : Option G.Sl → G.K c) (g : G.Dg) (P : Sym2 G.H → G.Vd c) : Prop :=
  ∀ l f d m, L.sent g l = some (f, d, m) → v ∈ f.O.erase l → f.rings c →
    (if f.lab = lab then G.cut c (∑ i, β i * d.κ c i) else 0) + padSum C f.O l P = 0
/-- The value from j toward v in the ring c moves freely. -/
def FreeTo (g : G.Dg) (j : G.H) (f : Frame G) (d : Own G) (v : G.H) (c : Rg) : Prop :=
  ∀ δ, ∃ (β : Option G.Sl → G.K c) (P : G.Dg → Sym2 G.H → G.Vd c),
    (∀ g', Evens C L f.lab v c β g' (P g')) ∧ G.cut c (∑ i, β i * d.κ c i) + padSum C f.O j (P g) = δ
/-- The message of j among the senders S moves freely. -/
def FreeAt (A : Type) [AddCommGroup A] (g : G.Dg) (j : G.H) (S : Finset G.H) : Prop :=
  ∀ δ : A, ∃ P, (∀ l, L.sent g l ≠ none → l ∈ S \ C → padSum C S l P = 0) ∧ padSum C S j P = δ
/-- The point of j for a bundle in the ring c moves freely. -/
def FreePoint (g : G.Dg) (j : G.H) (O : Finset G.H) (c : Rg) : Prop :=
  ∀ δ, ∃ z, (∀ l ∈ L.earlier C g O, hiddenCover C c O z l = 0) ∧ hiddenCover C c O z j = δ
variable {C L}

theorem evens_zero (lab v c g) : Evens C L lab v c 0 g fun _ => 0 := fun l f d m _ _ _ => by simp [padSum_zero]

/-- Free places move together. -/
theorem joint (neat : Neat C L) {g : G.Dg} {j : G.H} {f : Frame G} {d : Own G} (same : ∀ l y, L.sent g l = some y → y.1 = f)
    (δ : G.Sent) : ∃ e, Null C L e ∧
      (∀ a x, FreeAt C L x.V g j (f.S a x) → padSum C (f.S a x) j (fun p => e.pad f.r g p a x) = δ.1 a x) ∧
      (∀ v c, FreeTo C L g j f d v c → hiddenTo C e g j f d v c = δ.2.1 v c) ∧
      ∀ c n, FreePoint C L g j f.O c → hiddenCover C c f.O (e.cover f.r g · c n) j = δ.2.2 c n := by
  have h₁ (a x) : ∃ P : Sym2 G.H → x.V, (∀ l, L.sent g l ≠ none → l ∈ f.S a x \ C → padSum C (f.S a x) l P = 0) ∧
      (FreeAt C L x.V g j (f.S a x) → padSum C (f.S a x) j P = δ.1 a x) := by
    by_cases h : FreeAt C L x.V g j (f.S a x)
    · exact (h (δ.1 a x)).imp fun P k => ⟨k.1, fun _ => k.2⟩
    · exact ⟨fun _ => 0, fun _ _ _ => padSum_zero .., fun k => (h k).elim⟩
  have h₂ (v c) : ∃ (β : Option G.Sl → G.K c) (P : G.Dg → Sym2 G.H → G.Vd c), (∀ g', Evens C L f.lab v c β g' (P g')) ∧
      (FreeTo C L g j f d v c → G.cut c (∑ i, β i * d.κ c i) + padSum C f.O j (P g) = δ.2.1 v c) := by
    by_cases h : FreeTo C L g j f d v c
    · obtain ⟨β, P, k⟩ := h (δ.2.1 v c)
      exact ⟨β, P, k.1, fun _ => k.2⟩
    · exact ⟨0, fun _ _ => 0, fun _ => evens_zero _ _ _ _, fun k => (h k).elim⟩
  have h₃ (c n) : ∃ z, (∀ l ∈ L.earlier C g f.O, hiddenCover C c f.O z l = 0) ∧
      (FreePoint C L g j f.O c → hiddenCover C c f.O z j = δ.2.2 c n) := by
    by_cases h : FreePoint C L g j f.O c
    · exact (h (δ.2.2 c n)).imp fun z k => ⟨k.1, fun _ => k.2⟩
    · exact ⟨fun _ => 0, fun _ _ => hiddenCover_zero .., fun k => (h k).elim⟩
  choose P₁ p₁ q₁ using h₁
  choose β P₂ p₂ q₂ using h₂
  choose z p₃ q₃ using h₃
  refine ⟨⟨0, fun x _ n v c i => if (x, n) = f.lab then β v c i else 0, fun _ g' p a x => if g' = g then P₁ a x p else 0,
    fun g' v p c => P₂ v c g' p, 0, fun _ g' K c n => if g' = g then z c n K else 0⟩,
    ⟨fun g' l f' d' m s a x k => ?_, fun g' l f' d' m s v c k r => ?_, fun _ _ _ _ _ _ _ => rfl, fun g' l f' d' m s c n => ?_⟩,
    fun a x k => ?_, fun v c k => ?_, fun c n k => ?_⟩
  · by_cases e : g' = g
    · subst e
      obtain rfl : f' = f := same l _ s
      simpa only [if_true] using p₁ a x l (by simp [s]) (mem_sdiff.2 ⟨k, (mem_sdiff.1 (neat _ _ _ _ _ s).1).2⟩)
    · simp only [e, if_false, padSum_zero]
  · rw [← p₂ v c g' l f' d' m s k r, hiddenTo]
    by_cases e : f'.lab = f.lab <;> simp [e]
  · by_cases e : g' = g
    · subst e
      obtain rfl : f' = f := same l _ s
      simpa only [if_true] using p₃ c n l (mem_filter.2 ⟨(neat _ _ _ _ _ s).1, by simp [s]⟩)
    · simp only [e, if_false, hiddenCover_zero]
  · simpa only [if_true] using q₁ a x k
  · simpa [hiddenTo] using q₂ v c k
  · simpa only [if_true] using q₃ c n k

/-- A pad with an honest sender that has not sent frees the message. -/
theorem freeAt {A : Type} [AddCommGroup A] {g j} {S : Finset G.H} (n : L.sent g j = none) (hj : j ∈ S \ C)
    (h : ¬ Others C S j (L.sent g)) : FreeAt C L A g j S := fun δ => by
  obtain ⟨b, hb, nb⟩ : ∃ b ∈ (S \ C).erase j, L.sent g b = none := by simpa only [Others, not_forall, not_not, exists_prop] using h
  obtain ⟨P, p, -⟩ := star (mem_of_mem_erase hb) (Pi.single j δ)
  refine ⟨P, fun l s hl => (p l (mem_erase.2 ⟨?_, hl⟩)).trans (Pi.single_eq_of_ne ?_ _),
    (p j (mem_erase.2 ⟨(mem_erase.1 hb).1.symm, hj⟩)).trans (Pi.single_eq_same ..)⟩ <;> rintro rfl <;> contradiction

/-- A pad toward v with an honest party that has not sent, or with v itself, frees the value. -/
theorem freeTo_pad (neat : Neat C L) {g j f d v c} (same : ∀ l y, L.sent g l = some y → y.1 = f) (n : L.sent g j = none ∨ j = v)
    (hj : j ∈ f.O \ C) {b} (hb : b ∈ (f.O \ C).erase j) (nb : L.sent g b = none ∨ b = v) : FreeTo C L g j f d v c := fun δ => by
  obtain ⟨P, p, -⟩ := star (mem_of_mem_erase hb) (Pi.single j δ)
  refine ⟨0, fun g' => if g' = g then P else fun _ => 0, fun g' => ?_, ?_⟩
  · beta_reduce
    split_ifs with e
    · subst e
      intro l f' d' m s k _
      obtain rfl : f' = f := same l _ s
      have ne : ∀ x, L.sent g' x = none ∨ x = v → l ≠ x := by
        rintro x (a | rfl) rfl
        exacts [by simp [s] at a, (mem_erase.1 k).1 rfl]
      rw [show padSum C f'.O l P = 0 from (p l (mem_erase.2 ⟨ne b nb, (neat _ _ _ _ _ s).1⟩)).trans (Pi.single_eq_of_ne (ne j n) _)]
      simp
    · exact evens_zero _ _ _ _
  · simpa [padSum] using p j (mem_erase.2 ⟨(mem_erase.1 hb).1.symm, hj⟩)

/-- What Verdict keeps of the sum of a shift of blinds times the logged factors. -/
def blindOf (L : BoxLog G) (g : G.Dg) (c : Rg) (β : Option G.Sl → G.K c) (l : G.H) : G.Vd c :=
  ((L.sent g l).map fun y => G.cut c (∑ i, β i * y.2.1.κ c i)).getD 0
theorem evens_star (neat : Neat C L) {g f v c β b P} (same : ∀ l y, L.sent g l = some y → y.1 = f) (nb : L.sent g b = none ∨ b = v)
    (p : ∀ l ∈ (f.O \ C).erase b, padSum C f.O l P = -blindOf L g c β l) : Evens C L f.lab v c β g P := fun l f' d' m s k _ => by
  obtain rfl : f' = f := same l _ s
  rw [if_pos rfl, p l (mem_erase.2 ⟨?_, (neat _ _ _ _ _ s).1⟩), blindOf, s]
  · simp
  · rintro rfl
    rcases nb with a | rfl
    exacts [by simp [s] at a, (mem_erase.1 k).1 rfl]

/-- Factors that do not cancel free the value, if each other digest under the label has an honest party whose value toward v is
not logged. -/
theorem freeTo_blind (neat : Neat C L) {g j f d v c} (onto : Surjective (G.cut c)) (same : ∀ l y, L.sent g l = some y → y.1 = f)
    (n : L.sent g j = none ∨ j = v) (hj : j ∈ f.O \ C) (h : ¬ L.Cancels C g j f d c)
    (spare : ∀ g' l y, g' ≠ g → L.sent g' l = some y → y.1.lab = f.lab → y.1.rings c →
      v ∈ y.1.O → ∃ b ∈ y.1.O \ C, L.sent g' b = none ∨ b = v) : FreeTo C L g j f d v c := fun δ => by
  obtain ⟨i, hi⟩ := not_forall.1 h
  obtain ⟨δ, rfl⟩ := onto δ
  let β : Option G.Sl → G.K c := Pi.single i (δ / (d.κ c i + L.total C g f.O j (·.1.κ c i)))
  have one (κ : Option G.Sl → G.K c) : ∑ n, β n * κ n = β i * κ i :=
    sum_eq_single i (fun n _ e => by simp [β, e]) (by simp)
  obtain ⟨P, p, q⟩ := star hj fun l => -blindOf L g c β l
  have other (g') (e : g' ≠ g) : ∃ P, Evens C L f.lab v c β g' P := by
    by_cases k : ∃ l y, L.sent g' l = some y ∧ y.1.lab = f.lab ∧ y.1.rings c ∧ v ∈ y.1.O
    · obtain ⟨l, y, s, lab, r, k⟩ := k
      obtain ⟨b, hb, nb⟩ := spare g' l y e s lab r k
      obtain ⟨P, p, -⟩ := star hb fun l => -blindOf L g' c β l
      exact ⟨P, lab ▸ evens_star neat (neat _ _ _ _ _ s).2 nb p⟩
    · refine ⟨fun _ => 0, fun l f' d' m s a r => ?_⟩
      rw [if_neg fun lab => k ⟨l, _, s, lab, r, mem_of_mem_erase a⟩, padSum_zero, add_zero]
  choose P' p' using other
  refine ⟨β, fun g' => if e : g' = g then P else P' g' e, fun g' => ?_, ?_⟩
  · beta_reduce
    split_ifs with e
    exacts [e ▸ evens_star neat same n p, p' g' e]
  · have : ∑ l ∈ (f.O \ C).erase j, blindOf L g c β l = G.cut c (β i * L.total C g f.O j (·.1.κ c i)) := by
      rw [BoxLog.total, mul_sum, map_sum]
      refine sum_congr rfl fun l _ => ?_
      unfold blindOf
      cases L.sent g l <;> simp [one]
    beta_reduce
    rw [dif_pos rfl, padSum, q, sum_neg_distrib, neg_neg, this, one, ← map_add, ← mul_add]
    simp only [β, Pi.single_eq_same]
    exact congrArg _ (div_mul_cancel₀ _ hi)

/-- Each hidden key among O has one holder more than there are slots. -/
theorem hidden_card (sp : G.Spare) (O : Finset G.H) :
    ∀ K ∈ ({K ∈ G.family | K ⊆ O ∧ Disjoint K C} : Finset (Finset G.H)), K ⊆ O ∧ #K = Fintype.card G.Sl + 1 :=
  fun K h => ⟨(mem_filter.1 h).2.1, sp.keys K (mem_filter.1 h).1⟩

/-- Hidden covers free the point of j while fewer than n_h - κ honest parties have sent. -/
theorem freePoint (few : #C ≤ Γ.f) (sp : G.Spare) {g j c} {O : Finset G.H} (all : #O = Γ.M) (n : L.sent g j = none) (hj : j ∈ O \ C)
    (lt : #(L.earlier C g O) + G.kappa < #(O \ C)) : FreePoint C L g j O c := fun δ => by
  obtain ⟨A, hA, cA, key⟩ := sp.anchors (O \ C) (by have := le_card_sdiff C O; omega)
  obtain ⟨B, hjB, hB, hc⟩ := exists_subsuperset_card_eq (s := {j}) (t := (O \ C) \ L.earlier C g O) (n := G.kappa + 1)
    (singleton_subset_iff.2 (mem_sdiff.2 ⟨hj, fun e => (mem_filter.1 e).2 n⟩)) (by simp)
    (by have := le_card_sdiff (L.earlier C g O) (O \ C); omega)
  have BO : B ⊆ O := hB.trans (sdiff_subset.trans sdiff_subset)
  obtain ⟨z, hz⟩ := covers_span (G.slots c) (hidden_card (C := C) sp O) cA (T := (O \ C) \ A) (fun l hl => by
      obtain ⟨a, b⟩ := mem_sdiff.1 hl
      have sub : insert l A ⊆ O \ C := insert_subset a hA
      have : insert l A ∈ ({K ∈ G.family | K ⊆ O ∧ Disjoint K C} : Finset (Finset G.H)) :=
        mem_filter.2 ⟨key l b, sub.trans sdiff_subset, disjoint_of_subset_left sub sdiff_disjoint⟩
      exact ⟨b, by convert this⟩)
    (decode_word (G.slots c) BO hc) fun l hl a b => word_zero _ hl fun k => b (mem_sdiff.2 ⟨(mem_sdiff.1 (hB k)).1, a⟩)
  have eq (a) : ∀ l ∈ O, hiddenCover C c O (fun K => a * z K) l = a * (G.slots c).word O B l := fun l hl => by
    rw [← hz l hl]
    simp only [hiddenCover, SeedEngine.Slots.cover, mul_sum, mul_assoc]
  refine ⟨fun K => δ * Ring.inverse ((G.slots c).word O B j) * z K, fun l hl => ?_, ?_⟩
  · have m := (mem_sdiff.1 (mem_filter.1 hl).1).1
    rw [eq _ l m, word_zero _ m fun k => (mem_sdiff.1 (hB k)).2 hl, mul_zero]
  · rw [eq _ j (mem_sdiff.1 hj).1, mul_assoc, Ring.inverse_mul_cancel _ (word_unit _ (hjB (mem_singleton_self j))), mul_one]
end ExactSeeds.SlotRuns.Proof.Box
