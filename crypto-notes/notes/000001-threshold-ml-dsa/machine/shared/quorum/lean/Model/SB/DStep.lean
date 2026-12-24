import Model.SB.DFull
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT V U
variable {K : Kem1}

abbrev RΦ (K : Kem1) := (BA K × BSt K) × KS K → Rat
abbrev IΨ (K : Kem1) := (BA K × ISt K) × KS K → Rat
def pot (cγ : Rat) (ne m : Nat) : Rat := ((ne - m : Nat) : Rat) * cγ
structure Val (Φ : RΦ K) : Prop where
  resp : ∀ a r r' k, Same r r' → Φ ((a, r), k) = Φ ((a, r'), k)
  nn : ∀ y, 0 ≤ Φ y
  le : ∀ y, Φ y ≤ 1
section fn
variable {Φ : RΦ K} {st : Step (KS K) (KemQ K.toKem) (KemA K.toKem)}
theorem Same.push {r r' : BSt K} (h : Same r r') (v : Bytes) : Same (pushV r v) (pushV r' v) :=
  ⟨h.τ, h.ro, congrArg (· ++ [v]) h.vals, h.hedges, h.cnt⟩
theorem Val.ret (W : Val Φ) (a : BA K) : Fn (RV st (fun b => .ret (a, b)) Φ) :=
  Fn.mk' W.nn W.le fun r r' k h => by rw [V_ret, V_ret]; exact W.resp a r r' k h
theorem Val.give (W : Val Φ) (v : Bytes) : Fn (RV st (fun b => b.give v) Φ) :=
  Fn.mk' W.nn W.le fun r r' k h => by
    unfold BSt.give; rw [V_ret, V_ret, show r'.vals.length = r.vals.length by rw [h.vals]]; exact W.resp _ _ _ k (h.push v)
theorem Val.ct (W : Val Φ) (ct : K.CT) (v : Bytes) : Fn (RV st (fun b => .ret (.ct ct b.vals.length, pushV b v)) Φ) :=
  Fn.mk' W.nn W.le fun r r' k h => by rw [V_ret, V_ret, h.vals]; exact W.resp _ _ _ k (h.push v)
theorem Val.sealed (W : Val Φ) (cd : Codec) (m : Inner) (hs : List Nat) (z : Big) : Fn (RV st (fun b =>
    .ret (.bytes (xorB (cd.plain m (hs.map b.val)) (z.take (cd.plain m (hs.map b.val)).length)), b)) Φ) :=
  Fn.mk' W.nn W.le fun r r' k h => by
    rw [V_ret, V_ret, show r.val = r'.val from funext h.val]; exact W.resp _ _ _ k h
theorem Val.encOn (W : Val Φ) (cv tk i j e) : Fn (RV st (fun b => encOn b cv tk i j e) Φ) :=
  Fn.roAt (fun _ _ h => by rw [h.val]) (fun _ => W.ct _ _) W.nn W.le
theorem Val.tags (W : Val Φ) (th i w) (l : List (Id × Nat)) : ∀ (f : BSt K → List Bytes → KP K (BA K × BSt K)),
    (∀ tg, Fn (RV st (fun b => f b tg) Φ)) → Fn (RV st (fun b => tagsAt th i w l b f) Φ) := by
  induction l with
  | nil => exact fun f hf => hf []
  | cons x l ih => exact fun f hf => Fn.roAt (fun _ _ h => by rw [h.val]) (fun a => ih _ fun tg => hf _) W.nn W.le
noncomputable def encIn (cm : Nat) (cv : Nat) (tk : Tk) (i j : Id) (p : Party) (e : K.EK) (s : BSt K) : KP K (BA K × BSt K) :=
  if (look s.ro (.key (s.val cv) (.coins tk i j e))).isSome then encOn s cv tk i j e
  else if cm ≤ s.cnt p then Prog.fail else encOn { s with cnt := upd s.cnt p (s.cnt p + 1) } cv tk i j e
theorem Val.encIn (W : Val Φ) (cm cv tk i j p e) : Fn (RV st (encIn cm cv tk i j p e) Φ) :=
  Fn.mk' W.nn W.le fun r r' k h => by
    unfold D.encIn; rw [h.val, h.ro, h.cnt]
    split
    · exact (W.encOn cv tk i j e).resp r r' k h
    · split
      · rfl
      · exact (W.encOn cv tk i j e).resp _ _ k ⟨h.τ, h.ro, h.vals, h.hedges, rfl⟩
theorem Val.box (W : Val Φ) (cd : Codec) (cm : Nat) (q : BQ K) : Fn (RV st (fun b => box cd cm b q) Φ) := by
  have kv : ∀ (a : Nat) (c : KCall K) (r r' : BSt K), Same r r' → Call.key (r.val a) c = .key (r'.val a) c := fun a c _ _ h => by rw [h.val]
  cases q with
  | hash x =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_coin, V_ret, h.τ]; exact E_congr _ fun y => W.resp _ _ _ k ⟨rfl, h.ro, h.vals, h.hedges, h.cnt⟩
  | ro c => exact Fn.roAt (fun _ _ _ => rfl) (fun _ => W.ret _) W.nn W.le
  | ek p =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_ask]; exact E_congr _ fun y => by
      cases y.1 <;> simp only [V_fail]; exact (W.ret _).resp r r' _ h
  | hedge p =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_coin]
    cases e : look r.hedges p with
    | some y => rw [E_lazy_some e, E_lazy_some (h.hedges p ▸ e)]; exact (W.give _).resp r r' k h
    | none =>
      rw [E_lazy_none e, E_lazy_none (h.hedges p ▸ e)]
      exact E_congr _ fun y => (W.give _).resp _ _ k ⟨h.τ, h.ro, h.vals, fun p' => by
        show look (_ :: r.hedges) p' = look (_ :: r'.hedges) p'
        rw [look_cons, look_cons, h.hedges], h.cnt⟩
  | derive a c => simp only [RO.box]; refine Fn.roAt (kv a c) (fun _ => ?_) W.nn W.le; exact W.give _
  | enc cv tk i j p =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_ask]; exact E_congr _ fun y => by
      cases y.1 <;> simp only [V_fail]; exact (W.encIn cm cv tk i j p _).resp r r' _ h
  | encTo cv tk i j e => exact W.encOn cv tk i j e
  | dec p ct =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_ask]; exact E_congr _ fun y => by
      cases y.1 <;> simp only [V_fail]; exact (W.give _).resp r r' _ h
  | pair a b i j cx lo hi =>
    simp only [RO.box]; refine Fn.roAt (kv a _) (fun _ => ?_) W.nn W.le; refine Fn.roAt (kv b _) (fun _ => ?_) W.nn W.le; exact W.give _
  | eval a c => exact Fn.roAt (kv a c) (fun _ => W.ret _) W.nn W.le
  | check a c n tag => simp only [RO.box]; refine Fn.roAt (kv a c) (fun _ => ?_) W.nn W.le; exact W.ret _
  | vkey th i w l => exact W.tags th i w l _ fun _ => W.give _
  | «seal» a th i w m hs => simp only [RO.box]; exact Fn.roAt (kv a _) (fun _ => W.sealed cd m hs _) W.nn W.le
  | sum a b =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_ret, h.val]; exact W.resp _ _ _ k h
  | tell a =>
    refine Fn.mk' W.nn W.le fun r r' k h => ?_
    simp only [RO.box, V_ret, h.val]; exact W.resp _ _ _ k h
  | mention y => exact W.ret _
end fn

theorem Val.two {Φ : RΦ K} {st : Step (KS K) (KemQ K.toKem) (KemA K.toKem)} (W : Val Φ) (a : Nat) (c : KCall K)
    {f : BSt K → Big → KP K (BA K × BSt K)} (hf : ∀ x, Fn (RV st (fun b => f b x) Φ)) :
    Fn (RV st (fun b => roAt b (.key (b.val a) c) f) Φ) := Fn.roAt (fun _ _ z => by rw [z.val]) hf W.nn W.le
structure Ctx (cd : Codec) (nk cm n nd : Nat) (cγ : Rat) (h : BH K) (s : ISt K) (c e : Nat) (q : BQ K) (Φ : RΦ K) (Ψ : IΨ K) (B : Rat) :
    Prop where
  w : Val Φ
  hB : 0 ≤ B
  hγ : 0 ≤ cγ
  hc : c + q.isCall ≤ n
  he : e + q.isDec ≤ nd
  fair : Fair cd h q
  ih : ∀ a s' g' k', Full nk cm ((q, a) :: h) s' g' k' (c + q.isCall) (e + q.isDec) →
    U s' g' k' (fun r => Φ ((a, r.1), r.2)) ≤ Ψ ((a, s'), k') + (B + pot cγ (nk * cm) s'.made.length)
variable {cd : Codec} {nk cm n nd : Nat} {cγ : Rat} {h : BH K} {s s' : ISt K} {g g' : Gh K} {k k' : KS K} {c e c' e' : Nat} {q : BQ K}
  {Φ : RΦ K} {Ψ : IΨ K} {B : Rat} {st sj : Step (KS K) (KemQ K.toKem) (KemA K.toKem)}
theorem Ctx.pos (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (m : Nat) : 0 ≤ B + pot cγ (nk * cm) m :=
  Rat.add_nonneg C.hB (cast_nn _ C.hγ)
theorem Ctx.fn (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (a : BA K) : Fn fun r : RS K => Φ ((a, r.1), r.2) :=
  ⟨fun r r' k h => C.w.resp a r r' k h, fun _ => C.w.nn _, fun _ => C.w.le _⟩
theorem Full.up (H : Full nk cm h s g k c e) (hc : c ≤ c') (he : e ≤ e') : Full nk cm h s g k c' e' :=
  H.mid H.inv rfl rfl rfl rfl hc (Nat.le_trans H.ck hc) (Nat.le_trans H.cd he)
theorem Ctx.ret (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (H : Full nk cm h s' g' k' c' e') (hc : c' ≤ c + q.isCall) (he : e' ≤ e + q.isDec)
    (a : BA K) (ha : isH a = false) :
    U s' g' k' (RV st (fun b => .ret (a, b)) Φ) ≤ V sj (.ret (a, s')) k' Ψ + (B + pot cγ (nk * cm) s'.made.length) := by
  rw [V_ret]
  exact Rat.le_trans (U_mono' fun _ _ r _ => le_of_eq' (V_ret ..)) (C.ih a s' g' k' ((H.up hc he).same ha))
theorem Ctx.old (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (H : Full nk cm h s' g' k' c' e') (hc : c' ≤ c + q.isCall) (he : e' ≤ e + q.isDec)
    (hn : s'.names.length + 1 ≤ c + q.isCall) (an : Nat → BA K) (ha : ∀ x, isH (an x) = true) {m : KN K}
    (hm : (∃ v, m = .val v) ∨ m ∈ s'.names) (hs : ∀ kd, q.hk = some kd → ShJ kd m)
    (hp : isTree m → (∃ p, q = .hedge p ∧ m = .hedge p) ∨ ∃ b c, q = .derive b c ∧ b < s'.names.length ∧ m = .der (s'.name b) c)
    {F₀ : RS K → Rat} (h0 : ∀ G, Good s' g' G → ∀ r, Rel s' g' k' G r → F₀ r ≤ Φ ((an r.1.vals.length, pushV r.1 (val G m)), r.2)) :
    U s' g' k' F₀ ≤ Ψ ((an s'.names.length, push s' m), k') + (B + pot cγ (nk * cm) s'.made.length) :=
  Rat.le_trans (U_old hm (C.fn (an s'.names.length)) fun G hg r hr => by have := h0 G hg r hr; rwa [hr.len] at this)
    (C.ih _ _ _ _ (H.one (H.inv.old hm) rfl rfl hn hc he (ha _) hs hp))
theorem Ctx.give (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (H : Full nk cm h s' g' k' c' e') (hc : c' ≤ c + q.isCall) (he : e' ≤ e + q.isDec)
    (hn : s'.names.length + 1 ≤ c + q.isCall) (v : Bytes) (hs : ∀ kd, q.hk = some kd → treeK kd = false) :
    U s' g' k' (RV st (fun b => b.give v) Φ) ≤ V sj (s'.give (.val v)) k' Ψ + (B + pot cγ (nk * cm) s'.made.length) := by
  unfold ISt.give; rw [V_ret]
  exact C.old H hc he hn .h (fun _ => rfl) (.inl ⟨v, rfl⟩) (fun kd z => by simp only [ShJ, hs kd z]; exact ⟨v, rfl⟩) (fun z => z.elim)
    fun G _ r _ => le_of_eq' (V_ret ..)
theorem Full.call {α β : Type} {Φ : α × KS K → Rat} {Ψ : β × KS K → Rat} (H : Full nk cm h s g k c e) (hn : c ≤ n) (x : Call K)
    {c' : BSt K → Call K} (hr : ∀ r r', Same r r' → c' r = c' r') (hc : ∀ G r, Rel s g k G r → c' r.1 = x)
    {f : BSt K → Big → KP K α} (hf : ∀ x, Fn (RV st (fun b => f b x) Φ)) (h0 : ∀ y, 0 ≤ Φ y) (h1 : ∀ y, Φ y ≤ 1)
    (fJ : ISt K → Big → KP K β) (hB : 0 ≤ B) (IH : ∀ t y g', Full nk cm h { s with ro := t } g' k (c + 1) e →
      U { s with ro := t } g' k (RV st (fun b => f b y) Φ) ≤ V sj (fJ { s with ro := t } y) k Ψ + B) :
    U s g k (RV st (fun b => roAt b (c' b) f) Φ) ≤ V sj (callJ s x fJ) k Ψ + (B + n * ww) :=
  U_call H.inv x hr hc hf h0 h1 fJ hB (Nat.le_trans H.cn hn) fun t y hi => IH t y _
    (H.mid hi rfl rfl rfl (addK_rev x) (Nat.le_succ _) (Nat.le_trans (addK_len x) (Nat.succ_le_succ H.ck)) H.cd)
theorem Full.v (H : Full nk cm h s g k c e) {a : Nat} {kd : HK} (hk : kindAt h a = some kd) (ht : treeK kd = false) :
    s.name a = .val (jval s a) := by
  have := H.hf.shape a kd hk
  simp only [ShJ, ht, Bool.false_eq_true, if_false] at this
  obtain ⟨v, hv⟩ := this
  have hv' : s.name a = .val v := hv
  unfold jval; rw [hv']
theorem Full.keyed {α β : Type} {Φ : α × KS K → Rat} {Ψ : β × KS K → Rat} (H : Full nk cm h s g k c e) (hn : c ≤ n) {a : Nat} {kd : HK}
    (hk : kindAt h a = some kd) (ht : treeK kd = false) (x : KCall K)
    {f : BSt K → Big → KP K α} (hf : ∀ x, Fn (RV st (fun b => f b x) Φ)) (h0 : ∀ y, 0 ≤ Φ y) (h1 : ∀ y, Φ y ≤ 1)
    (fJ : ISt K → Big → KP K β) (hB : 0 ≤ B) (IH : ∀ t y g', Full nk cm h { s with ro := t } g' k (c + 1) e →
      U { s with ro := t } g' k (RV st (fun b => f b y) Φ) ≤ V sj (fJ { s with ro := t } y) k Ψ + B) :
    U s g k (RV st (fun b => roAt b (.key (b.val a) x) f) Φ) ≤ V sj (callJ s (.key (jval s a) x) fJ) k Ψ + (B + n * ww) :=
  H.call hn _ (fun _ _ z => by rw [z.val]) (fun G r hr => by rw [hr.val_at, H.v hk ht]; rfl) hf h0 h1 fJ hB IH
theorem tags_le (W : Val Φ) (th i w) (hB : 0 ≤ B) (l : List (Id × Nat)) : ∀ {s : ISt K} {g : Gh K} {c : Nat}, Full nk cm h s g k c e →
    c + l.length ≤ n → (∀ x ∈ l, kindAt h x.2 = some .pair) → ∀ (f : BSt K → List Bytes → KP K (BA K × BSt K))
    (fJ : ISt K → List Bytes → KP K (BA K × ISt K)), (∀ tg, Fn (RV st (fun b => f b tg) Φ)) →
    (∀ t g' tg, Full nk cm h { s with ro := t } g' k (c + l.length) e →
      U { s with ro := t } g' k (RV st (fun b => f b tg) Φ) ≤ V sj (fJ { s with ro := t } tg) k Ψ + B) →
    U s g k (RV st (fun b => tagsAt th i w l b f) Φ) ≤ V sj (tagsJ th i w l s fJ) k Ψ + (B + l.length * (n * ww)) := by
  have z := cast_nn n ww_nn
  induction l with
  | nil => intro s g c H _ _ f fJ _ IH; have := IH s.ro g [] H; rw [List.length_nil, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact this
  | cons x l ih =>
    intro s g c H hc hk f fJ hf IH
    simp only [List.length_cons] at hc IH ⊢
    have z2 := cast_nn l.length z
    simp only [tagsAt, tagsJ]
    rw [show B + ((l.length + 1 : Nat) : Rat) * (n * ww) = B + l.length * (n * ww) + n * ww by
      rw [Rat.natCast_add, Rat.add_mul, Rat.add_assoc]; simp]
    refine H.keyed (by omega) (hk x List.mem_cons_self) rfl _
      (fun a => W.tags th i w l _ fun tg => hf _) W.nn W.le _ (Rat.add_nonneg hB z2) fun t y g' H' => ?_
    refine ih H' (by omega) (fun y hy => hk y (List.mem_cons_of_mem _ hy)) _ _ (fun tg => hf _) fun t' g'' tg H'' => ?_
    exact IH t' g'' (y.take 64 :: tg) (H''.up (by omega) (Nat.le_refl _))
theorem lem3 {a b c d x y u : Rat} (h1 : a ≤ b + (x + y)) (h2 : b ≤ c + d) (h3 : x ≤ u) (h4 : y ≤ u) : a ≤ c + (d + (u + u)) := by grind
theorem Ctx.new (C : Ctx cd nk cm n nd cγ h s c e q Φ Ψ B) (H : Full nk cm h s g k c e) (h1 : q.isCall = 1) {m : KN K} (ht : isTree m)
    (hn : m ∉ s.names) (hs : ∀ kd, q.hk = some kd → treeK kd = true)
    (hp : (∃ p, q = .hedge p ∧ m = .hedge p) ∨ ∃ b c, q = .derive b c ∧ b < s.names.length ∧ m = .der (s.name b) c)
    (hd : ∀ m' c, m = .der m' c → m' ∈ s.names ∧ treeCall c) {F₀ : RS K → Rat} (ρ : BSt K → Big → BSt K)
    (h0 : ∀ G, Good s g G → ∀ r, Rel s g k G r →
      F₀ r ≤ (unifT Big).E fun x => Φ ((.h s.names.length, pushV (ρ r.1 x) (x.take 64)), r.2))
    (e1 : ∀ b x, (ρ b x).τ = b.τ ∧ (ρ b x).vals = b.vals ∧ (ρ b x).cnt = b.cnt)
    (e2 : ∀ G r x, Rel s g k G r → (∀ m' c, m = .der m' c → look (ρ r.1 x).ro (.key (val G m') c) = some x) ∧
      (∀ y, (∀ m' c, m = .der m' c → y ≠ .key (val G m') c) → look (ρ r.1 x).ro y = look r.1.ro y) ∧
      ∀ p, look (ρ r.1 x).hedges p = if m = .hedge p then some x.y else look r.1.hedges p) :
    U s g k F₀ ≤ V sj (s.give m) k Ψ + (B + pot cγ (nk * cm) s.made.length + (n * ww + n * ww)) := by
  have a1 := U_new H.inv ht hn (C.fn (.h s.names.length)) ρ h0 e1 e2 hd
  have a0 := H.cn; have a3 := C.hc; have a4 := H.ck
  have a2 := C.ih (.h s.names.length) _ _ k (H.one (H.inv.new hd) rfl rfl (by omega) (by omega) (Nat.le_add_right _ _) rfl
    (fun kd z => by simp only [ShJ, hs kd z, if_true]; exact ht) fun _ => hp)
  have a5 := cast_le (show s.names.length ≤ n by omega) ww_nn
  have a6 := cast_le (show g.ks.length ≤ n by omega) ww_nn
  unfold ISt.give; rw [V_ret]
  have e : (push s m).made = s.made := rfl
  rw [e] at a2; rw [Rat.add_mul] at a1
  show _ ≤ Ψ ((.h s.names.length, push s m), k) + _
  exact lem3 a1 a2 a5 a6

end E2E.SB.D
