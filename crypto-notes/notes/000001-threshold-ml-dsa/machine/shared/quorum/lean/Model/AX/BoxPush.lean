import Model.AX.BoxDef
/-! The calls pad, give, dup, plant and open, on both stores. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.AK
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec} {h : SB.BH K} {s : ISt K} {g : Gh K} {k : KS K} {c o N : Nat} {F : BA K → RS K → Rat} {Z B : Rat}

theorem bd_one (b : Bd s c o) : Bd s (c + 1) (o + 1) := b.mono (by omega) (by omega) (by have := b.oc; omega)
theorem le_cB {a b x y : Rat} (h1 : a ≤ b + x) (h2 : b ≤ Z) (h3 : x ≤ y) : a ≤ Z + y := by grind
/-- One more handle, after a change of encs at most. -/
theorem U_one (H : Full cd h s g k c o) (hc : c + 1 ≤ N) {q : BQ K} {an : BA K} (hF : Fn (F an))
    (hq : makers ((q, an) :: h) = makers h ++ [q]) {en} (hi : Inv { s with encs := en } g) {nm : KN K} (hn : isVal nm ∨ nm ∈ s.names)
    (hsh : ∀ kd, q.hk = some kd → SB.Shape kd nm) (hvk : ∀ th i w l, q ≠ .vkey th i w l)
    (hcar : ∀ x ct, Car [(q, an)] x ct → x = s.names.length ∧ OwnsCt s nm ct) (x : RS K → KN K)
    (hx : ∀ G, Good { s with encs := en } g G → ∀ r, Rel { s with encs := en } g k G r → x r = rn { s with encs := en } g G nm)
    (ih : Full cd ((q, an) :: h) (ISt.push { s with encs := en } nm) g k (c + 1) (o + 1) →
      U (ISt.push { s with encs := en } nm) g k (F an) ≤ Z) :
    U { s with encs := en } g k (fun r => F an (pushN r (x r))) ≤ Z + cB N := by
  have hw : WF { s with encs := en } g nm := hn.elim (fun v => by obtain ⟨_, rfl⟩ := val_cases v; trivial) (hi.wf nm)
  have hf : SB.Fresh { s with encs := en } nm := hn.elim (fun v => .inr (.inl v)) .inl
  have cl : Calm { s with encs := en } := H.calm.still rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  have b := bd_one H.bd; have b0 := H.bd.names
  have b' : Bd { s with encs := en } (c + 1) (o + 1) := ⟨b.names, b.ro, b.seen, b.oc⟩
  exact le_cB (U_push (k := k) hi hw hf hF x hx) (ih (H.one hq (hi.push hw hf) (cl.push hf) rfl
    ⟨by show (s.names ++ [nm]).length ≤ _; rw [List.length_append]; simp; omega, b.ro, b.seen, b.oc⟩ rfl hsh
    (fun th i w l z => (hvk th i w l z).elim) H.kmade H.keys (fun _ he => he) hcar)) (b'.push hi hc)
/-- The history names q as the maker of the new handle. -/
theorem U_give (H : Full cd h s g k c o) (hc : c + 1 ≤ N) (hF : ∀ a, Fn (F a)) {q : BQ K} {nm : KN K} (hn : isVal nm ∨ nm ∈ s.names)
    (hsh : ∀ kd, q.hk = some kd → SB.Shape kd nm) (hvk : ∀ th i w l, q ≠ .vkey th i w l) (hd : ∀ p ct, q ≠ .dec p ct) (x : RS K → KN K)
    (hx : ∀ G r, Rel s g k G r → x r = rn s g G nm)
    (ih : Full cd ((q, .h s.names.length) :: h) (s.push nm) g k (c + 1) (o + 1) → U (s.push nm) g k (F (.h s.names.length)) ≤ Z) :
    U s g k (fun r => F (.h r.1.names.length) (pushN r (x r))) ≤ Z + cB N :=
  Rat.le_trans (U_mono (F' := fun r => F (.h s.names.length) (pushN r (x r))) fun G _ r hr => by rw [hr.len]; exact Rat.le_refl)
    (U_one (en := s.encs) H hc (hF _) rfl H.inv hn hsh hvk (fun _ _ z => by
      rcases car_one z with e | ⟨⟨_, e⟩, _⟩
      · cases e
      · exact (hd _ _ e).elim) x (fun G _ r hr => hx G r hr) ih)
/-- The makers that baseX writes for pad, give and dup. -/
def Stand (q : BQ K) : Prop := q = .mention (fun _ => 0) ∨ ∃ ct, q = .pair 0 0 0 0 (.inl 0) ct ct
theorem Stand.spec {q : BQ K} (a : Stand q) :
    (∀ kd, q.hk = some kd → kd = .pair) ∧ (∀ th i w l, q ≠ .vkey th i w l) ∧ ∀ p ct, q ≠ .dec p ct := by
  rcases a with rfl | ⟨_, rfl⟩
  · exact ⟨nofun, nofun, nofun⟩
  · exact ⟨fun _ e => (Option.some.inj e).symm, nofun, nofun⟩
theorem U_val (H : Full cd h s g k c o) (hc : c + 1 ≤ N) (hF : ∀ a, Fn (F a)) {q : BQ K} (a : Stand q) (v : Bytes)
    (ih : Full cd ((q, .h s.names.length) :: h) (s.push (.val v)) g k (c + 1) (o + 1) → U (s.push (.val v)) g k (F (.h s.names.length)) ≤ Z) :
    U s g k (fun r => F (.h r.1.names.length) (pushN r (.val v))) ≤ Z + cB N :=
  U_give (nm := .val v) H hc hF (.inl trivial) (fun kd e => by rw [a.spec.1 kd e]; exact .inl trivial) a.spec.2.1 a.spec.2.2 (fun _ => .val v)
    (fun _ _ _ => (rn_val v).symm) ih
theorem U_dup (H : Full cd h s g k c o) (hc : c + 1 ≤ N) (hF : ∀ a, Fn (F a)) {q : BQ K} (a : Stand q) {n : Nat} (hk : kindAt h n = some .pair)
    (ih : Full cd ((q, .h s.names.length) :: h) (s.push (s.name n)) g k (c + 1) (o + 1) →
      U (s.push (s.name n)) g k (F (.h s.names.length)) ≤ Z) :
    U s g k (fun r => F (.h r.1.names.length) (pushN r (r.1.name n))) ≤ Z + cB N :=
  U_give H hc hF (.inr (name_mem (H.lt hk))) (fun kd e => by rw [a.spec.1 kd e]; exact H.shape n _ hk) a.spec.2.1 a.spec.2.2
    (fun r => r.1.name n) (fun _ _ hr => hr.name_at n) ih
/-- The store after plant. -/
def planted (s : ISt K) (sv : Nat) (tk : Tk) (i j : Id) (e : K.EK) (ct : K.CT) (v : Bytes) : ISt K :=
  ISt.push { s with encs := (((s.name sv, tk), i, j, .inr e), (ct, .val v)) :: s.encs } (.val v)
theorem U_plant (H : Full cd h s g k c o) (hc : c + 1 ≤ N) (hF : ∀ a, Fn (F a)) {sv tk i j e} (hk : kindAt h sv = some .sv) (ct v)
    (ih : Full cd ((.encTo sv tk i j e, .ct ct s.names.length) :: h) (planted s sv tk i j e ct v) g k (c + 1) (o + 1) →
      U (planted s sv tk i j e ct v) g k (F (.ct ct s.names.length)) ≤ Z) :
    U s g k (fun r => F (.ct ct r.1.names.length) (planted r.1 sv tk i j e ct v, r.2)) ≤ Z + cB N := by
  have t : isTree (s.name sv) := H.shape sv _ hk
  let A : RS K → Rat := fun r => F (.ct ct s.names.length) (pushN r (.val v))
  have hA : Fn A := ⟨fun _ _ h => (hF _).resp _ _ (h.pushN _), fun _ => (hF _).nn _, fun _ => (hF _).le _⟩
  refine Rat.le_trans (U_mono (F' := fun r => A ({ r.1 with encs := (((s.name sv, tk), i, j, .inr e), (ct, .val v)) :: r.1.encs }, r.2))
    fun G _ r hr => le_of_eq' (by unfold planted; rw [hr.name_tree t, hr.len]; rfl)) (Rat.le_trans (U_encTo hA _ ct v) ?_)
  exact U_one (q := .encTo sv tk i j e) (nm := .val v) H hc (hF _) rfl (H.inv.encTo _ _ _) (.inl trivial) (fun kd z => by cases z; exact .inl trivial) (fun _ _ _ _ z => nomatch z) (fun _ _ z => by
    rcases car_one z with z | ⟨⟨_, z⟩, _⟩ <;> cases z
    exact ⟨rfl, fun _ z => nomatch z⟩) (fun _ => .val v) (fun _ _ _ _ => (rn_val _).symm) ih
theorem Same.planted {r r' : RS K} (a : Same r r') (sv tk i j e ct v) :
    Same (planted r.1 sv tk i j e ct v, r.2) (planted r'.1 sv tk i j e ct v, r'.2) := by
  unfold AX.planted; rw [← a.name]; exact (a.encs' _ _).pushN _

theorem full_ext (H : Full cd h s g k c o) {s' : ISt K} (e : Ext s g s' g 0) (hc : Calm s') : Full cd h s' g k (c + 1) (o + 1) :=
  ⟨e.inv, hc, H.cd, bd_one (H.bd.ext e), by rw [e.names]; exact H.len, fun a kd z => by rw [e.name]; exact H.shape a kd z,
    by rw [e.made]; exact H.kmade, H.keys, fun x ct z => by unfold OwnsCt; rw [e.name, e.names, e.made]; exact H.card x ct z,
    fun a th i w l z => by rw [e.name]; exact H.vkat a th i w l z⟩
theorem carried (H : Full cd h s g k c o) {a : Nat} (hk : kindAt h a = some .seed ∨ kindAt h a = some .run) : Carried s (s.name a) := by
  have key : ∀ {n : KN K}, isRun n ∨ isSeed n → isKey n := fun {n} z => by
    cases n <;> first | exact z.imp (·.2) (·.2) | exact z.elim id id
  rcases hk with q | q
  · exact .inr ⟨name_mem (H.lt q), key (.inr (H.shape a _ q))⟩
  · exact (H.shape a _ q).imp id fun z => ⟨name_mem (H.lt q), key (.inl z)⟩
theorem Fn.opened (hF : ∀ a, Fn (F a)) (a : Nat) : Fn fun r => F (.bytes (jval r.1 a)) r :=
  ⟨fun r r' e => by show F _ _ = F _ _; rw [e.jval]; exact (hF _).resp _ _ e, fun _ => (hF _).nn _, fun _ => (hF _).le _⟩
theorem U_open (H : Full cd h s g k c o) (hF : ∀ a, Fn (F a)) {a : Nat} (hk : kindAt h a = some .seed ∨ kindAt h a = some .run)
    (Ψ : (BA K × ISt K) × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) (hB : 0 ≤ B)
    (ih : ∀ s' v, Full cd h s' g k (c + 1) (o + 1) → U s' g k (F (.bytes v)) ≤ Ψ ((.bytes v, s'), k) + B) :
    U s g k (fun r => F (.bytes (jval r.1 a)) r) ≤
      IV nk cm (s.expose (s.name a) fun t => .ret (.bytes ((t.bytes (t.name a)).getD []), t)) k Ψ + B :=
  U_expose (Fn.opened hF a) Ψ hΨ hB H.inv (carried H hk) _ fun s' e m p => by
    obtain ⟨v, z⟩ := Option.isSome_iff_exists.1 p
    rw [← e.name] at z
    rw [IV_ret, z]
    exact Rat.le_trans (U_mono fun G _ r hr => by rw [hr.val_bytes e.inv z]; exact Rat.le_refl)
      (ih s' v (full_ext H e (H.calm.still e.names m.1)))

/-- Without enc the log stays. -/
def isEnc : KemQ K.toKem → Nat | .enc _ => 1 | _ => 0
theorem run_log {α : Type} {T : KP K α} (b : Prog.Budget isEnc T 0) (k : KS K) (lg : List (Made K)) (Ψ : α × KX K → Rat) :
    (T.run (kemX K nk cm) (k, lg)).E Ψ = IV nk cm T k fun y => Ψ (y.1, y.2, lg) := by
  unfold IV
  induction T generalizing k with
  | ret x => simp only [Prog.run, E_pure]
  | coin d f ih => simp only [Prog.run, E_bind]; exact E_congr_supp fun x hx => ih x (b x hx) k
  | ask q f ih =>
    simp only [Prog.run, E_bind]
    cases q with
    | enc p => exact absurd (show 1 ≤ 0 from b.1) (by decide)
    | ek p => exact (E_map _ _ _).trans (E_congr _ fun r => ih r.1 (b.2 _) r.2)
    | dec p ct => exact (E_map _ _ _).trans (E_congr _ fun r => ih r.1 (b.2 _) r.2)
theorem reveal_log {α : Type} (l : List (KN K × Bytes)) (s : ISt K) {f : ISt K → KP K α} (h : ∀ s, Prog.Budget isEnc (f s) 0) :
    Prog.Budget isEnc (ISt.reveal l s f) 0 := by
  induction l generalizing s with
  | nil => exact h _
  | cons x l ih =>
    unfold ISt.reveal
    split
    · exact fun b _ => b.elim
    · exact ih _
section
variable (bx : ISt K → BQ K → KP K (BA K × ISt K)) (s k) (lg : List (Made K)) (Ψ : BAX K × (ISt K × KX K) → Rat)
theorem X_pad : (xstep bx nk cm (s, k, lg) .pad).E Ψ = Ψ (.a (.h s.names.length), s.push (.val []), k, lg) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem X_give (v) : (xstep bx nk cm (s, k, lg) (.give v)).E Ψ = Ψ (.a (.h s.names.length), s.push (.val v), k, lg) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem X_dup (n) : (xstep bx nk cm (s, k, lg) (.dup n)).E Ψ = Ψ (.a (.h s.names.length), s.push (s.name n), k, lg) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem X_plant (sv tk i j e m) : (xstep bx nk cm (s, k, lg) (.plant sv tk i j e m)).E Ψ =
    if ∃ p, look s.encs ((s.name sv, tk), i, j, .inl p) ≠ none then 0 else match look s.encs ((s.name sv, tk), i, j, .inr e) with
    | some c => Ψ (.a (.ct c.1 s.names.length), s.push c.2, k, lg)
    | none => Ψ (.a (.ct (K.encI e m).1 s.names.length), planted s sv tk i j e (K.encI e m).1 (bytesOf (K.encI e m).2), k, lg) := by
  simp only [xstep, boxX]
  split
  · exact E_zero_dist _
  · cases look s.encs ((s.name sv, tk), i, j, .inr e) <;> exact (E_map _ _ _).trans (E_pure _ _)
theorem X_open (a) : (xstep bx nk cm (s, k, lg) (.open a)).E Ψ =
    IV nk cm (s.expose (s.name a) fun t => .ret (BA.bytes ((t.bytes (t.name a)).getD []), t)) k fun y => Ψ (.a y.1.1, y.1.2, y.2, lg) := by
  refine (E_map _ ((s.expose (s.name a) fun t => .ret (BA.bytes ((t.bytes (t.name a)).getD []), t)).run (kemX K nk cm) (k, lg)) _).trans
    (run_log ?_ k lg _)
  unfold ISt.expose
  split
  · trivial
  · exact fun _ _ => reveal_log _ _ fun _ => trivial
theorem X_open_val {a v} (e : s.name a = .val v) : (xstep bx nk cm (s, k, lg) (.open a)).E Ψ = Ψ (.a (.bytes v), s, k, lg) := by
  rw [X_open, ISt.expose, if_pos (by rw [e]; rfl), IV_ret, e]; rfl
end

theorem base_give (h : XH K) (v a) : ∃ q, Stand q ∧ baseX ((.give v, .a a) :: h) = (q, a) :: baseX h := by
  simp only [baseX]; split
  · exact ⟨_, .inr ⟨_, rfl⟩, rfl⟩
  · exact ⟨_, .inl rfl, rfl⟩
theorem base_dup (h : XH K) (n a) : ∃ q, Stand q ∧ baseX ((.dup n, .a a) :: h) = (q, a) :: baseX h := base_give h [] a
theorem rel_guard {G : Gv K} {r : RS K} (hr : SB.Rel s g k G r) {β : Type} (y : β → (KN K × Tk) × Id × Id × (Party ⊕ K.EK)) :
    (∃ b, look r.1.encs (y b) ≠ none) ↔ ∃ b, look s.encs (y b) ≠ none := by
  simp only [hr.encs, ne_eq, Option.map_eq_none_iff]
variable {F : BAX K → Lg K → RS K → Rat} in
theorem L_plant (l sv tk i j e m) (r : RS K) : stepL cd nk cm (.plant sv tk i j e m) F l r =
    (xstep (boxJ cd) nk cm (r.1, r.2, l) (.plant sv tk i j e m)).E fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1) := rfl
variable {F : BAX K → Lg K → RS K → Rat} in
theorem fn_plant (hF : ∀ a l, Fn (F a l)) (l sv tk i j e m) : Fn (stepL cd nk cm (.plant sv tk i j e m) F l) := by
  refine ⟨fun r r' a => ?_, fun _ => E_nonneg _ fun _ => (hF _ _).nn _, fun _ => E_le_const _ (by decide) fun _ _ => (hF _ _).le _⟩
  rw [L_plant, L_plant, X_plant, X_plant, ← a.name, ← a.names]
  simp only [← a.encs]
  split
  · rfl
  · cases look r.1.encs ((r.1.name sv, tk), i, j, .inr e) with
    | some c => exact (hF _ _).resp _ _ (a.pushN _)
    | none => exact (hF _ _).resp _ _ (Same.planted a ..)
theorem stPush : StPush K := by
  refine ⟨fun cd nk cm h s g k l c o N M F X B C => ?_, fun v cd nk cm h s g k l c o N M F X B C => ?_,
    fun n cd nk cm h s g k l c o N M F X B C => ?_, fun n cd nk cm h s g k l c o N M F X B C => ?_,
    fun sv tk i j e m cd nk cm h s g k l c o N M F X B C => ?_⟩ <;> unfold GoalX
  · rw [X_pad, show stepL cd nk cm .pad F l = fun r => F (.a (.h r.1.names.length)) l (pushN r (.val [])) from
      funext fun r => X_pad r.1 r.2 (boxJ cd) l fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1)]
    exact U_val (F := fun a => F (.a a) l) C.full C.hc (fun _ => C.fn _ _) (.inl rfl) [] fun H => C.ih _ l _ _ _ H
  · obtain ⟨q, a, b⟩ := base_give h v (.h s.names.length)
    rw [X_give, show stepL cd nk cm (.give v) F l = fun r => F (.a (.h r.1.names.length)) l (pushN r (.val v)) from
      funext fun r => X_give r.1 r.2 (boxJ cd) l (fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1)) v]
    exact U_val (F := fun a => F (.a a) l) C.full C.hc (fun _ => C.fn _ _) a v fun H => C.ih _ l _ _ _ (by rw [b]; exact H)
  · obtain ⟨q, a, b⟩ := base_dup h n (.h s.names.length)
    rw [X_dup, show stepL cd nk cm (.dup n) F l = fun r => F (.a (.h r.1.names.length)) l (pushN r (r.1.name n)) from
      funext fun r => X_dup r.1 r.2 (boxJ cd) l (fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1)) n]
    exact U_dup (F := fun a => F (.a a) l) C.full C.hc (fun _ => C.fn _ _) a C.fair fun H => C.ih _ l _ _ _ (by rw [b]; exact H)
  · have t : ¬ isTree (s.name n) := (carried C.full C.fair).k64.elim (fun v t => tree_not_val t v) key_not_tree
    rw [X_open]
    refine lem0 (U_mono (F' := fun r => F (.a (.bytes (jval r.1 n))) l r) fun G _ r hr => le_of_eq' ?_)
      (U_open (F := fun a => F (.a a) l) C.full (fun _ => C.fn _ _) C.fair _ (fun _ => C.hX _) C.hB fun s' v H => C.ih _ l _ _ _ H) cB_nn
    simp only [stepL, jval, hr.name_val t]
  · have t : isTree (s.name sv) := C.full.shape sv _ C.fair.1
    have D : Ctx cd (baseX h) s g k c o N M (.encTo sv tk i j e) (fun a => F (.a a) l) (fun y => X (.a y.1, y.2.1, y.2.2, l)) B :=
      ⟨C.full, fun _ => C.fn _ _, fun _ => C.hX _, C.hB, C.hc, C.ho, C.fair, fun a s' g' k' H => C.ih (.a a) l s' g' k' H⟩
    rw [X_plant]
    split
    · next z =>
      refine Rat.le_trans (U_mono (F' := fun _ => 0) fun G _ r hr => le_of_eq' ?_)
        (U_le_const (by rw [Rat.zero_add]; exact B3 C.hB N) fun _ => by rw [Rat.zero_add]; exact B3 C.hB N)
      rw [L_plant, X_plant, hr.name_tree t, if_pos ((rel_guard hr _).2 z)]
    · next z =>
      cases u : look s.encs ((s.name sv, tk), i, j, .inr e) with
      | some x =>
        exact lemE (D.again (Nat.le_refl _) rfl (fun _ _ z => nomatch z) u fun G r hr => by
          rw [L_plant, X_plant, hr.name_tree t, if_neg fun y => z ((rel_guard hr _).1 y), hr.encs, u]; rfl) Rat.le_refl
      | none =>
        refine Rat.le_trans (U_mono fun G _ r hr => le_of_eq' ?_)
          (U_plant (F := fun a => F (.a a) l) C.full C.hc (fun _ => C.fn _ _) C.fair.1 _ _ fun H => C.ih _ l _ _ _ H)
        rw [L_plant, X_plant, hr.name_tree t, if_neg fun y => z ((rel_guard hr _).1 y), hr.encs, u]; rfl

end E2E.AX
