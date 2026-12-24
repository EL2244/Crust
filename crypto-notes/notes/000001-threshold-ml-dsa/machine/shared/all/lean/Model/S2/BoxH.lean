import Model.S2.BoxU1
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {zs : List (Call K)} {cd : Codec}
variable {s : ISt K} {g : Gh K} {k : SB.KS K} {h : BH K} {c o : Nat} {q : BQ K}

theorem valPt_len (n : KN K) (c : KCall K) : (valPt n c).length ≤ 1 := by cases n <;> simp [valPt]
theorem rds_len (s : ISt K) (q : BQ K) : (rds s q).length ≤ if S2.isPair q = 1 then 2 else q.isCall := by
  cases q with
  | derive a c => exact valPt_len _ _
  | eval a c => exact valPt_len _ _
  | vkey th i w l => show (l.map _).length ≤ l.length + 1; rw [List.length_map]; omega
  | «seal» sk th i w m hs => show 1 ≤ hs.length + 2; omega
  | _ => first | exact Nat.le_refl _ | exact Nat.zero_le _
theorem valPt_mem {n : KN K} {c : KCall K} {x : Call K} (h : x ∈ valPt n c) : ∃ v, n = .val v ∧ x = .key v c := by
  cases n <;> first | exact ⟨_, rfl, List.mem_singleton.1 h⟩ | cases h
theorem valPt_self {n : KN K} {v : Bytes} (e : n = .val v) (c : KCall K) : Call.key v c ∈ valPt n c := by
  subst e; exact List.mem_cons_self
theorem need_eval {a : Nat} {cc : KCall K} {x : Call K} (hx : x ∈ need s (.eval a cc)) : ∃ v, s.bytes (s.name a) = some v ∧ x = .key v cc := by
  simp only [need] at hx
  split at hx
  · next v e => exact ⟨v, by rw [e]; rfl, List.mem_singleton.1 hx⟩
  · split at hx
    · next v e =>
      split at hx
      · exact ⟨v, e, List.mem_singleton.1 hx⟩
      · cases hx
    · cases hx
theorem need_sub (H : SB.Full cd h s g k c o) (hf : Fair cd h q) {G : Gv K} {r : RS K} (hr : Rel s g k G r) : ∀ x ∈ need s q, x ∈ rds r.1 q := by
  have _ := hf
  intro x hx
  have vv : ∀ {a v}, s.bytes (s.name a) = some v → r.1.name a = .val v := fun {a v} e => by
    rw [hr.name_val (H.inv.not_tree e), H.inv.val_bytes e]
  have v2 : ∀ {a v}, s.name a = .val v → s.bytes (s.name a) = some v := fun e => by rw [e]; rfl
  cases q with
  | ro c => exact hx
  | derive a cc => obtain ⟨v, e, rfl⟩ := valPt_mem hx; exact valPt_self (vv (v2 e)) _
  | eval a cc => obtain ⟨v, e, rfl⟩ := need_eval hx; exact valPt_self (vv e) _
  | check a cc n tag => obtain ⟨v, e, rfl⟩ := valPt_mem hx; rw [← val_at_val hr H.inv e]; exact List.mem_cons_self
  | pair a b i j cx lo hi =>
    rcases List.mem_append.1 hx with m | m <;> obtain ⟨v, e, rfl⟩ := valPt_mem m <;> rw [← val_at_val hr H.inv e]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  | vkey th i w l =>
    obtain ⟨y, hy, m⟩ := List.mem_flatMap.1 hx
    obtain ⟨v, e, rfl⟩ := valPt_mem m
    exact List.mem_map.2 ⟨y, hy, by rw [val_at_val hr H.inv e]⟩
  | «seal» sk th i w m hs =>
    simp only [need] at hx
    split at hx
    · next v e => rw [List.mem_singleton.1 hx, ← hr.val_bytes H.inv e]; exact List.mem_cons_self
    · cases hx
  | _ => cases hx

theorem done_held (H : Inv s g) {G : Gv K} {r : RS K} (hg : Good s g G) (hr : Rel s g k G r) {x : Call K} (hd : Done s x) :
    look r.1.ro x ≠ none := by
  cases e : own s x with
  | some y => rw [own_look H hr e]; exact fun z => hd.2 ⟨y, e, z⟩
  | none =>
    have h0 := hd.1 e
    rw [hr.free H (fun v c₀ z => by subst z; exact Option.map_eq_none_iff.1 e) fun ⟨v, c₀, z, n, hn, a, ow, ev⟩ => by
      subst z; exact hg.miss hn a ow h0 ev]
    exact h0
def Kind (s : ISt K) (g : Gh K) (k : SB.KS K) (w : Rat) (y : Nat × KCall K) : Prop :=
  (∀ G r, Good s g G → Rel s g k G r → look r.1.ro (.key (jval r.1 y.1) y.2) ≠ none) ∨
  (y.1 < s.names.length ∧ Hid s (s.name y.1) ∧ Owns s (s.name y.1) y.2 ∧ (if isBase (s.name y.1) then w256 else w384) ≤ w)
theorem term_le {ι : Type} {u : List ι} {f : ι → Rat} (hf : ∀ x, 0 ≤ f x) {y : ι} (hy : y ∈ u) : f y ≤ Skel.lsum u f := by
  induction u with
  | nil => cases hy
  | cons z u ih =>
    rw [Skel.lsum_cons]
    have a := hf z
    have b : 0 ≤ Skel.lsum u f := Skel.lsum_nonneg fun x _ => hf x
    rcases List.mem_cons.1 hy with rfl | hy
    · grind
    · have := ih hy; grind
theorem ite_nnH {p : Prop} [Decidable p] {a : Rat} (h : 0 ≤ a) : 0 ≤ (if p then a else 0) := by
  split
  · exact h
  · exact Rat.le_refl
theorem U_one (H : SB.Full cd h s g k c o) {w : Rat} (hw : 0 ≤ w) {y : Nat × KCall K} (hy : Kind s g k w y) {φ : Call K → Rat}
    (hφ : ∀ x, 0 ≤ φ x) : U s g k (fun r => if look r.1.ro (.key (jval r.1 y.1) y.2) = none ∧ Call.key (jval r.1 y.1) y.2 ∈ zs then
      φ (.key (jval r.1 y.1) y.2) else 0) ≤ w * Skel.lsum zs fun x => if look s.ro x = none then φ x else 0 := by
  have f0 : ∀ x, 0 ≤ (if look s.ro x = none then φ x else 0) := fun x => ite_nnH (hφ x)
  rcases hy with hy | ⟨ha, hs, ow, hw'⟩
  · refine Rat.le_trans (U_le (X := fun _ => 0) (fun _ => Rat.le_refl) fun G hg r hr => le_of_eq' (if_neg fun z => hy G r hg hr z.1)) ?_
    rw [E_zero]; exact Rat.mul_nonneg hw (Skel.lsum_nonneg fun x _ => f0 x)
  · generalize hf : (fun x => if look s.ro x = none then φ x else 0) = f at f0 ⊢
    have f0 : ∀ x, 0 ≤ f x := fun x => hf ▸ ite_nnH (hφ x)
    have nn : ∀ G x, 0 ≤ f x * I (Call.key (val s g G (s.name y.1)) y.2 = x) := fun G x => Rat.mul_nonneg (f0 x) (I_nonneg _)
    refine Rat.le_trans (U_le (X := fun G => Skel.lsum zs fun x => f x * I (Call.key (val s g G (s.name y.1)) y.2 = x))
      (fun G => Skel.lsum_nonneg fun x _ => nn G x) fun G hg r hr => ?_) ?_
    · show (if _ then _ else _) ≤ Skel.lsum zs _
      rw [hr.val_at hs.1.2.1]
      split
      · rename_i m
        have := term_le (nn G) m.2
        rw [I_pos rfl, Rat.mul_one, ← hf] at this
        simp only [hg.ks _ (name_mem ha) hs _ ow, if_true] at this
        rw [← hf]; exact this
      · exact Skel.lsum_nonneg fun x _ => nn G x
    · rw [E_lsum, ← Skel.lsum_mul_left]
      refine Skel.lsum_le fun x _ => ?_
      rw [E_mul_left, Rat.mul_comm w]
      refine Rat.mul_le_mul_of_nonneg_left ?_ (f0 x)
      cases x with
      | pub c => exact Rat.le_trans (le_of_eq' (P_false _ fun _ e => by cases e)) hw
      | key v c => exact Rat.le_trans (P_mono _ fun _ e => (Call.key.inj e).1) (Rat.le_trans
          (val_point H.inv (H.inv.wf _ (name_mem ha)) (Hid.live H.inv H.calm (name_mem ha) hs) v) hw')
theorem U_list (H : SB.Full cd h s g k c o) {w : Rat} (hw : 0 ≤ w) (l : List (Nat × KCall K)) (hl : ∀ y ∈ l, Kind s g k w y)
    (e : ∀ G r, Good s g G → Rel s g k G r → rds r.1 q = l.map fun y => .key (jval r.1 y.1) y.2) {j : Nat} (hj : l.length ≤ j)
    {φ : Call K → Rat} (hφ : ∀ x, 0 ≤ φ x) :
    U s g k (fun r => Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then φ x else 0) ≤
      (j : Rat) * w * Skel.lsum zs fun x => if look s.ro x = none then φ x else 0 := by
  have a : U s g k (fun r => Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then φ x else 0) ≤
      U s g k fun r => Skel.lsum l fun y => if look r.1.ro (.key (jval r.1 y.1) y.2) = none ∧ Call.key (jval r.1 y.1) y.2 ∈ zs then
        φ (.key (jval r.1 y.1) y.2) else 0 := U_mono fun G hg r hr => le_of_eq' (by rw [e G r hg hr, Skel.lsum_map])
  rw [U_lsum] at a
  have b := Rat.le_trans a (Skel.lsum_le fun y hy => U_one (zs := zs) H hw (hl y hy) hφ)
  rw [Skel.lsum_const] at b
  rw [Rat.mul_assoc]
  exact Rat.le_trans b (cast_le hj (Rat.mul_nonneg hw (Skel.lsum_nonneg fun x _ => ite_nnH (hφ x))))

theorem kind_done (H : Inv s g) {w : Rat} {a : Nat} {cc : KCall K} {v : Bytes} (e : s.bytes (s.name a) = some v)
    (hd : ∀ G, Good s g G → Done s (.key v cc)) : Kind s g k w (a, cc) :=
  .inl fun G _ hg hr => by show look _ (Call.key (jval _ a) cc) ≠ none; rw [hr.val_bytes H e]; exact done_held H hg hr (hd G hg)
theorem kind_val (H : Inv s g) {w : Rat} {a : Nat} {cc : KCall K} (hv : isVal (s.name a))
    (hd : ∀ x ∈ valPt (s.name a) cc, Done s x) : Kind s g k w (a, cc) :=
  let ⟨v, e⟩ := val_cases hv
  kind_done H (v := v) (by rw [e]; rfl) fun _ _ => hd _ (valPt_self e cc)
theorem kind_pair (H : Inv s g) {a : Nat} (ha : a < s.names.length) {cc : KCall K} (hs : isVal (s.name a) ∨ SB.isPair (s.name a))
    (hk : ckls cc = some .pair) (hd : ∀ x ∈ valPt (s.name a) cc, Done s x) : Kind s g k w384 (a, cc) :=
  hs.elim (fun v => kind_val H v hd) fun p => .inr ⟨ha, ⟨sec_pair p, H.closed (.inr (.inl p))⟩, (owns_pair p).2 hk,
    le_of_eq' (if_neg (pair_not_base p))⟩
theorem kind_half (H : Inv s g) {a : Nat} (ha : a < s.names.length) {cc : KCall K} (hs : isVal (s.name a) ∨ isBase (s.name a))
    (ow : isBase (s.name a) → Owns s (s.name a) cc) (hd : ∀ x ∈ valPt (s.name a) cc, Done s x) : Kind s g k w256 (a, cc) :=
  hs.elim (fun v => kind_val H v hd) fun p => .inr ⟨ha, ⟨sec_base p, H.closed (.inl p)⟩, ow p, le_of_eq' (if_pos p)⟩
theorem kind_key (H : Inv s g) {a : Nat} (ha : a < s.names.length) {cc : KCall K} {m : KN K} {c₀ : KCall K} (e : s.name a = .der m c₀)
    (hs : SB.Sec s (.der m c₀)) (h0 : cc.kind ≠ none) (hk : (KN.der m c₀).opens = cc.kind) (hd : ∀ x ∈ need s (.eval a cc), Done s x) :
    Kind s g k w384 (a, cc) := by
  have o0 : (KN.der m c₀).opens ≠ none := hk ▸ h0
  have hn : KN.der m c₀ ∈ s.names := e ▸ name_mem ha
  cases q : look s.opened (.der m c₀) with
  | none =>
    refine .inr ⟨ha, ?_⟩
    show Hid s (s.name a) ∧ Owns s (s.name a) cc ∧ (if isBase (s.name a) then w256 else w384) ≤ w384
    rw [e]
    exact ⟨⟨hs, q⟩, ⟨o0, hk.trans (ckls_kind (.inl h0)).symm⟩, le_of_eq' (if_neg id)⟩
  | some v =>
    refine kind_done H (v := v) (by rw [e]; exact q) fun G hg => hd _ ?_
    have ow : own s (.key v cc) = some (.der m c₀, cc) := by
      show (s.owner v cc).map _ = _
      cases z : s.owner v cc with
      | none => exact absurd hk (owner_none z q o0)
      | some n' =>
        obtain ⟨a1, a2, a3, a4⟩ := owner_some H z
        obtain ⟨m', c', rfl, b1, _⟩ := opens_cases a3
        have hs' : SB.Sec s (.der m' c') := b1.elim sec_key sec_tag
        have := hg.inj _ hn _ a1 hs.2.1 hs'.2.1 o0 (hk.trans a4.symm)
          ((H.val_bytes (n := .der m c₀) q).trans (H.val_bytes (n := .der m' c') a2).symm)
        rw [this]; rfl
    have b : s.bytes (.der m c₀) = some v := q
    simp only [need, e, b, ow, if_true]
    exact List.mem_cons_self
theorem need_eval_val {a : Nat} {cc : KCall K} (hd : ∀ x ∈ need s (.eval a cc), Done s x) : ∀ x ∈ valPt (s.name a) cc, Done s x :=
  fun x hx => by
    obtain ⟨v, e, rfl⟩ := valPt_mem hx
    exact hd _ (by simp only [need, e]; exact List.mem_cons_self)
theorem eval_cases (H : SB.Full cd h s g k c o) {a : Nat} {cc : KCall K} (hf : Fair cd h (.eval a cc))
    (hd : ∀ x ∈ need s (.eval a cc), Done s x) : isTree (s.name a) ∨ (¬ isTree (s.name a) ∧ Kind s g k w384 (a, cc)) := by
  obtain ⟨f1, f2⟩ := hf
  obtain ⟨kd, e⟩ := Option.ne_none_iff_exists'.1 f2
  rw [e] at f1
  have ha := H.lt f1; have sh := H.shape a kd f1
  have vl : isVal (s.name a) → isTree (s.name a) ∨ (¬ isTree (s.name a) ∧ Kind s g k w384 (a, cc)) := fun v =>
    .inr ⟨fun t => tree_not_val t v, kind_val H.inv v (need_eval_val hd)⟩
  have ky : ∀ m c₀, s.name a = .der m c₀ → (isKey (.der m c₀) ∨ vtagCall c₀) → (KN.der m c₀).opens = some kd →
      isTree (s.name a) ∨ (¬ isTree (s.name a) ∧ Kind s g k w384 (a, cc)) := fun m c₀ z b w =>
    have hs : SB.Sec s (.der m c₀) := b.elim sec_key sec_tag
    .inr ⟨z ▸ hs.2.1, kind_key H.inv ha z hs f2 (w.trans e.symm) hd⟩
  cases kd with
  | pair => exact .inr ⟨sh.elim (fun v t => tree_not_val t v) pair_not_tree,
      kind_pair H.inv ha sh ((ckls_kind (.inl f2)).trans e) (need_eval_val hd)⟩
  | run =>
    rcases sh with ⟨v, z, _⟩ | z
    · exact vl (z ▸ trivial)
    · cases y : s.name a <;> rw [y] at z <;> first | exact z.elim | skip
      rename_i m c₀
      rw [← y]
      exact ky m c₀ y (.inl (.inl z.2)) (by have := z.2; cases c₀ <;> first | exact this.elim | rfl)
  | seed =>
    have z : isSeed (s.name a) := sh
    cases y : s.name a <;> rw [y] at z <;> first | exact z.elim | skip
    rename_i m c₀
    rw [← y]
    exact ky m c₀ y (.inl (.inr z.2)) (by have := z.2; cases c₀ <;> first | exact this.elim | rfl)
  | tag =>
    rcases sh with z | z
    · exact vl z
    · cases y : s.name a <;> rw [y] at z <;> first | exact z.elim | skip
      rename_i m c₀
      rw [← y]
      exact ky m c₀ y (.inr z.2) (by have := z.2; cases c₀ <;> first | exact this.elim | rfl)
  | hedge => exact .inl sh
  | dr => exact .inl sh
  | sv => exact .inl sh
  | _ => cases cc <;> cases e
theorem valPt_tree {G : Gv K} {r : RS K} (hr : Rel s g k G r) {a : Nat} (t : isTree (s.name a)) (cc : KCall K) : valPt (r.1.name a) cc = [] := by
  rw [hr.name_tree t]; cases e : s.name a <;> rw [e] at t <;> first | rfl | exact t.elim
theorem valPt_other {G : Gv K} {r : RS K} (hr : Rel s g k G r) {a : Nat} (t : ¬ isTree (s.name a)) (cc : KCall K) :
    valPt (r.1.name a) cc = [.key (jval r.1 a) cc] := by rw [hr.val_at t, hr.name_val t]; rfl

theorem U_hid (H : SB.Full cd h s g k c o) (hf : Fair cd h q) (hd : ∀ x ∈ need s q, Done s x) {φ : Call K → Rat} (hφ : ∀ x, 0 ≤ φ x) :
    U s g k (fun r => Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then φ x else 0) ≤
      (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384) * Skel.lsum zs fun x => if look s.ro x = none then φ x else 0 := by
  have nil : ∀ j : Nat, (∀ G r, Good s g G → Rel s g k G r → rds r.1 q = []) →
      U s g k (fun r => Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then φ x else 0) ≤
        (j : Rat) * w384 * Skel.lsum zs fun x => if look s.ro x = none then φ x else 0 := fun j e =>
    U_list H w384_nn [] (fun _ m => nomatch m) e (Nat.zero_le j) hφ
  have one : ∀ {a cc} {j : Nat}, 1 ≤ j → Kind s g k w384 (a, cc) → (∀ G r, Good s g G → Rel s g k G r → rds r.1 q = [.key (jval r.1 a) cc]) →
      U s g k (fun r => Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then φ x else 0) ≤
        (j : Rat) * w384 * Skel.lsum zs fun x => if look s.ro x = none then φ x else 0 := fun {a cc j} hj kd e =>
    U_list H w384_nn [(a, cc)] (fun _ m => List.mem_singleton.1 m ▸ kd) e hj hφ
  cases q with
  | ro x =>
    refine Rat.le_trans (U_le (X := fun _ => 0) (fun _ => Rat.le_refl) fun G hg r hr => le_of_eq' ?_) ?_
    · show Skel.lsum [x] _ = 0
      rw [Skel.lsum_cons, Skel.lsum_nil, if_neg fun z => done_held H.inv hg hr (hd x List.mem_cons_self) z.1, Rat.add_zero]
    · rw [E_zero]
      exact Rat.mul_nonneg (cast_nn _ w384_nn) (Skel.lsum_nonneg fun x _ => ite_nnH (hφ x))
  | pair a b i j cx lo hi =>
    obtain ⟨hij, fa, fb, ca, cb⟩ := hf
    have oa : isBase (s.name a) → Owns s (s.name a) (.pair i j cx lo hi) := owns_ct (H.card a _ (.inl ca)).2 rfl
    have ob : isBase (s.name b) → Owns s (s.name b) (.pair j i cx lo hi) := owns_ct (H.card b _ (.inr cb)).2 (congrArg some (by
      have : i.val ≠ j.val := fun x => hij (Fin.ext x)
      by_cases l : i < j
      · rw [if_pos l, if_neg (Fin.lt_asymm l)]
      · rw [if_neg l, if_pos (by simp only [Fin.lt_def] at l ⊢; omega)]))
    refine U_list (j := 2) H w256_nn [(a, .pair i j cx lo hi), (b, .pair j i cx lo hi)] (fun y m => ?_) (fun _ _ _ _ => rfl) (Nat.le_refl _) hφ
    rcases List.mem_cons.1 m with rfl | m
    · exact kind_half H.inv (H.lt fa) (H.shape a _ fa) oa fun x hx => hd x (List.mem_append_left _ hx)
    · cases List.mem_singleton.1 m
      exact kind_half H.inv (H.lt fb) (H.shape b _ fb) ob fun x hx => hd x (List.mem_append_right _ hx)
  | derive a cc =>
    obtain ⟨x, o', f1, f2⟩ := hf
    rcases shape_derive f1 (H.shape a _ f2) with ⟨t, _⟩ | ⟨t, _⟩ | ⟨hs, kc⟩
    · exact nil _ fun _ _ _ hr => valPt_tree hr t cc
    · exact nil _ fun _ _ _ hr => valPt_tree hr t cc
    · exact one (Nat.le_refl 1) (kind_pair H.inv (H.lt f2) hs (by
        rcases kc with ⟨z, _⟩ | ⟨z, _⟩ <;> cases cc <;> first | exact z.elim | rfl) hd)
        fun _ _ _ hr => valPt_other hr (hs.elim (fun v t => tree_not_val t v) pair_not_tree) cc
  | eval a cc =>
    rcases eval_cases H hf hd with t | ⟨t, kd⟩
    · exact nil _ fun _ _ _ hr => valPt_tree hr t cc
    · exact one (Nat.le_refl 1) kd fun _ _ _ hr => valPt_other hr t cc
  | check a cc n tag =>
    have f : kindAt h a = some .pair ∧ ckls cc = some .pair := by
      cases cc <;> simp only [Fair] at hf <;> first | exact hf.elim | exact ⟨hf.1, rfl⟩
    exact one (Nat.le_refl 1) (kind_pair H.inv (H.lt f.1) (H.shape a _ f.1) f.2 hd) fun _ _ _ _ => rfl
  | vkey th i w l =>
    refine U_list (j := l.length + 1) H w384_nn (l.map fun x => (x.2, .vtag x.1 i th w)) (fun y m => ?_)
      (fun _ _ _ _ => by rw [List.map_map]; rfl) (by rw [List.length_map]; omega) hφ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    have f := hf.2 x hx
    exact kind_pair H.inv (H.lt f) (H.shape _ _ f) rfl fun z hz => hd z (List.mem_flatMap.2 ⟨x, hx, hz⟩)
  | «seal» sk th i w m hs =>
    obtain ⟨⟨l, f⟩, _⟩ := hf
    obtain ⟨ids, l', e⟩ := H.vkat sk th i w l f
    have ha : sk < s.names.length := H.lt (kd := .sk) (by unfold kindAt; rw [f]; rfl)
    refine one (a := sk) (cc := .stream th i w) (by show 1 ≤ hs.length + 2; omega) ?_ fun _ _ _ _ => rfl
    cases b : s.bytes (s.name sk) with
    | some v => exact kind_done H.inv b fun _ _ => hd _ (by simp only [need, b]; exact List.mem_cons_self)
    | none =>
      have hv : isVk (s.name sk) := e ▸ trivial
      refine .inr ⟨ha, Wait.hid ⟨name_mem ha, hv, b⟩, ?_, le_of_eq' (if_neg (vk_not_base hv))⟩
      show Owns s (s.name sk) (.stream th i w)
      rw [e]; rfl
  | _ => exact nil _ fun _ _ _ _ => rfl

end E2E.S2.Bx
