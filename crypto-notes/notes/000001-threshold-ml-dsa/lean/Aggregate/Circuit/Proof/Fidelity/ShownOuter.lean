import Aggregate.Circuit.Proof.Fidelity.OuterPart

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K} {α β : Type}

def TurnAt (X : Model K R) (σ : ℕ → K) (D : Dims)
    (Φ : ℕ → (digest com bits : List (Lc R)) → Left R β → Prop) (j : ℕ) (l : InnerRows R β) : Prop :=
  l.digits.length = D.height ∧ l.bits.length = D.words ∧ l.digest.length = 7 ∧
  (l.hashed.drop D.pre.length).length = D.coms ∧
  Hold σ (l.hashed.drop D.pre.length) ((l.hashed.drop D.pre.length).map (vk σ)) ∧
  l.hashed.map (vk σ) = D.pre.map X.wd ++ (l.hashed.drop D.pre.length).map (vk σ) ∧
  Φ j l.digest (l.hashed.drop D.pre.length) l.bits l.left ∧
  ∀ top : ℕ → K, (∀ d ∈ l.digits, ev σ d * ev σ d = ev σ d) →
    (∀ i < 7, ev σ (l.root i) = algebraMap K R (top i)) →
    Climbs X (fun i => σ (stmt (16 + i))) top
      (hashK X (fun i => σ (stmt (16 + i))) 0x1d (l.hashed.map (vk σ)))
      (l.digits.map (vk σ)) (l.kids.map (·.map (vk σ)))

def LeafAt (X : Model K R) (σ : ℕ → K) (D : Dims)
    (Φ : ℕ → (digest com bits : List (Lc R)) → Left R β → Prop) (c : ℕ) (l : InnerRows R β) : Prop :=
  (l.hashed.drop D.pre.length).length = D.coms ∧
  Hold σ (l.hashed.drop D.pre.length) ((l.hashed.drop D.pre.length).map (vk σ)) ∧
  l.hashed.map (vk σ) = D.pre.map X.wd ++ (l.hashed.drop D.pre.length).map (vk σ) ∧
  Hold σ l.bits (bitsOf σ D c) ∧ Hold σ l.digest (digestOf σ D c) ∧
  Φ c l.digest (l.hashed.drop D.pre.length) l.bits l.left ∧
  ((∀ d ∈ digitsOf σ D c, d = 0 ∨ d = 1) →
    Climbs X (fun i => σ (stmt (16 + i))) (fun i => σ (stmt (9 + i)))
      (hashK X (fun i => σ (stmt (16 + i))) 0x1d (l.hashed.map (vk σ)))
      (digitsOf σ D c) (l.kids.map (·.map (vk σ))))

def OuterAt (X : Model K R) (σ : ℕ → K) (D : Dims) (S : Stack)
    (Φ : ℕ → (digest com bits : List (Lc R)) → Left R β → Prop)
    (Ψ : Lc R → List (Lc R) → List (Claim R) → α → Prop) (r : List (InnerRows R β) × α) : Prop :=
  r.1.length = D.k ∧ (∀ c l, r.1[c]? = some l →
    LeafAt X σ D Φ c l ∧ pointFits S l.left.slot l.left.row c = true) ∧
  ∃ level key, Hold σ [level] [X.wd 65535] ∧
    Hold σ key (said σ 2 7 ++ (List.range D.k).flatMap (digestOf σ D)) ∧
    Ψ level key (foldClaims X.O S r.1) r.2

theorem seq_length_outer {ι : Type} (f : ι → M R α) (l : List ι) (s : Sh R) :
    (seq f l s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact congrArg (· + 1) (ih (f i s).2)

theorem Spec.bindIf {p : M R α} {f : α → M R β} {I Φ : α → Prop} {Ψ : β → Prop}
    (hI : ∀ s, I (p s).1) (hp : Spec X σ p Φ) (hf : ∀ a, I a → Spec X σ (f a) fun b => Φ a → Ψ b) :
    Spec X σ (p >>= f) Ψ := by
  intro s g
  have h1 := hf (p s).1 (hI s) (p s).2 g
  have h2 := hp s h1.1
  exact ⟨h2.1, h1.2 h2.2⟩

theorem spec_leafAt (D : Dims) (verify : ℕ → (digest com bits : List (Lc R)) → M R (Left R β))
    (Φ : ℕ → (digest com bits : List (Lc R)) → Left R β → Prop) (j : ℕ)
    (hv : ∀ dg cm bm, dg.length = 7 → Spec X σ (verify j dg cm bm) (Φ j dg cm bm)) :
    Spec X σ (innerRows X.O D verify j) (TurnAt X σ D Φ j) := by
  refine ((spec_hashIn _ _).both (spec_hashIn_free _ _)).bind fun h =>
    (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun ds => (spec_climb ds h.2).bind fun c =>
    (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun bits =>
    Spec.bindIf (I := fun dg => dg.length = 7) (fun s => by simpa using seq_length_outer _ (List.range 7) s)
    (spec_seq _ _ _ fun _ _ => spec_hintK) fun dg h7 => (hv dg _ bits h7).bind fun o =>
    .pure fun h1 ho hdg hbits hc hds ⟨hh, hf⟩ => ?_
  have hlen : h.1.length = D.pre.length + D.coms := by simpa using hh.1.length_eq.symm
  have hpre : (h.1.take D.pre.length).map (vk σ) = D.pre.map X.wd := by
    have t := List.forall₂_take D.pre.length hh.1
    rw [List.take_left' (by simp), List.forall₂_map_left_iff] at t
    generalize List.take D.pre.length h.1 = w at t ⊢
    generalize D.pre = q at t ⊢
    induction t with
    | nil => rfl
    | cons a _ ih => rw [List.map_cons, List.map_cons, ih, a _ rfl, vk_eq (ev_const h1 _)]
  have hcom : ∀ a ∈ h.1.drop D.pre.length, ∃ v, a = var X.O v := by
    have t := List.forall₂_drop D.pre.length hf
    rw [List.drop_left' (by simp)] at t
    generalize List.drop D.pre.length h.1 = w at t ⊢
    generalize D.coms = n at t
    induction n generalizing w with
    | zero => cases t; simp
    | succ n ih =>
      rw [List.replicate_succ] at t
      cases t with
      | cons a t => simpa using ⟨a rfl, ih _ t⟩
  refine ⟨by simpa using hds.length_eq.symm, by simpa using hbits.length_eq.symm,
    by simpa using hdg.length_eq.symm, by simp [hlen], hold_vars hcom, ?_, ho,
    fun top hb ht => hc _ _ hb hh.2.2 ht⟩
  rw [← hpre, ← List.map_append, List.take_append_drop]

theorem outer_at (D : Dims) (S : Stack)
    (verify : ℕ → (digest com bits : List (Lc R)) → M R (Left R β))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α)
    (Φ : ℕ → (digest com bits : List (Lc R)) → Left R β → Prop)
    (Ψ : Lc R → List (Lc R) → List (Claim R) → α → Prop)
    (hv : ∀ j dg cm bm, dg.length = 7 → Spec X σ (verify j dg cm bm) (Φ j dg cm bm))
    (hf : ∀ level key claims, Spec X σ (fold level key claims) (Ψ level key claims))
    (g : Good X σ (outerRows X.O D S verify fold {}).2) :
    OuterAt X σ D S Φ Ψ (outerRows X.O D S verify fold {}).1 := by
  refine (Spec.bind (spec_eqK _ _) (fun _ =>
    (spec_each _ _ _ fun j _ => spec_leafAt D verify Φ j (hv j)).bind fun outs =>
    (spec_each _ _ _ fun l _ => spec_seq _ _ _ fun i _ => spec_eqK _ _).bind fun _ =>
    (spec_each _ _ _ fun x _ => spec_eqK _ _).bind fun _ => (spec_demand _).bind fun _ =>
    (hf _ _ _).bind fun a => spec_flush.bind fun _ => .pure
      (Φ := fun r : List (InnerRows R β) × α => _ → _ → _ → _ → _ → _ → _ →
        OuterAt X σ D S Φ Ψ r)
      fun h1 _ ha hp hs hr ho _ => ?_) {} g).2
  have hk : outs.length = D.k := by simpa using ho.length_eq.symm
  have turn : ∀ c l, outs[c]? = some l → c < D.k ∧ TurnAt X σ D Φ c l := fun c l hl => by
    obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    exact ⟨hk ▸ hc, by simpa using (List.forall₂_iff_get.1 ho).2 c (by simpa [← hk] using hc) hc⟩
  have tie : ∀ c l, outs[c]? = some l → ∀ i < D.shown,
      ev σ (l.shown.getD i []) = algebraMap K R (σ (stmt (D.payload + c * D.shown + i))) := by
    intro c l hl i hi
    have hc := (turn c l hl).1
    have t := forall_of hs (c * D.shown + i) (by
      simp only [List.mem_range]; nlinarith)
    have e1 : (c * D.shown + i) / D.shown = c := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
    have e2 : (c * D.shown + i) % D.shown = i := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rw [e1, e2, ev_var, ← add_assoc] at t
    rw [t, List.getD_eq_getElem?_getD (l := outs.map _), List.getElem?_map, hl]; rfl
  have parts : ∀ c l, outs[c]? = some l → Hold σ l.digits (digitsOf σ D c) ∧
      Hold σ l.bits (bitsOf σ D c) ∧ Hold σ l.digest (digestOf σ D c) := by
    intro c l hl
    obtain ⟨-, l1, l2, l3, -⟩ := turn c l hl
    have t := tie c l hl
    simp only [Dims.shown, InnerRows.shown] at t
    refine ⟨hold_said l1 fun i hi => ?_, hold_said l2 fun i hi => ?_, hold_said l3 fun i hi => ?_⟩
    · have := t i (by omega)
      rwa [List.append_assoc, List.getD_append _ _ _ _ (by omega)] at this
    · have := t (D.height + i) (by omega)
      rwa [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega),
        l1, Nat.add_sub_cancel_left, ← add_assoc] at this
    · have := t (D.height + D.words + i) (by omega)
      rwa [List.getD_append_right _ _ _ _ (by simp; omega), List.length_append, l1, l2,
        Nat.add_sub_cancel_left, ← add_assoc, ← add_assoc] at this
  refine ⟨hk, fun c l hl => ⟨?_, ?_⟩, _, _, by simp [Hold, ev_const h1], ?_, ha⟩
  · obtain ⟨-, -, -, -, c1, c2, c0, c3, c4⟩ := turn c l hl
    obtain ⟨p1, p2, p3⟩ := parts c l hl
    refine ⟨c1, c2, c0, p2, p3, c3, fun hb => p1.vk ▸ c4 _ (fun d hd => ?_) fun i hi => ?_⟩
    · have : ev σ d ∈ (digitsOf σ D c).map (algebraMap K R) := p1 ▸ List.mem_map_of_mem hd
      obtain ⟨k, hk, e⟩ := List.mem_map.1 this
      rcases hb k hk with rfl | rfl <;> simp [← e]
    · obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hl
      have := forall_of ((List.forall₂_iff_get.1 hr).2 c hc (by rw [← hr.length_eq]; exact hc)) i
        (by simpa using hi)
      rw [ev_var] at this; exact this.symm
  · exact List.all_eq_true.1 hp (l, c) (List.mem_zipIdx_iff_getElem?.2 hl)
  · unfold Hold foldKey
    rw [List.map_append, List.map_append]
    congr 1
    · simp [said, Function.comp_def]
    · rw [← hk, List.map_flatMap, List.map_flatMap, List.flatMap, List.flatMap]
      congr 1
      refine List.ext_getElem (by simp) fun c h1 _ => ?_
      have hc : c < outs.length := by simpa using h1
      simpa [Hold] using (parts c outs[c] (by simp)).2.2

end Aggregate.Iop.Fidelity
