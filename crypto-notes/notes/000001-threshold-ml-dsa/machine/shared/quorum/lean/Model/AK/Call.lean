import Model.AK.Rel
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {ro : RT K} {o : OSt K} {α : Type} {nk cm : Nat}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}

structure Ext (X : KN K → KCall K → Prop) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (ro : RT K) (o : OSt K)
    (s' : NSt K) (t' : Tab (Slot K)) (u' : List (Slot K)) (ro' : RT K) (o' : OSt K) : Prop where
  st : s' = { s with ks := s'.ks, apart := s'.apart }
  ks : ∀ e ∈ s.ks, e ∈ s'.ks
  tab : ∀ j, t j ≠ none → t' j = t j
  new : ∀ j, t' j = t j ∨ (∃ c, j = .plain c) ∨
    ∃ n d, Nm s n ∧ (look s.lab n ≠ none ∨ X n d) ∧ (j = .row n d ∨ (j = .junk n d ∧ (runCall d ∨ seedCall d)))
  sec : ∀ j ∈ u, Secret s j → j ∈ u'
  ro : ∀ c x, look ro c = some x → look ro' c = some x
  kem : o' = { o with tests := o'.tests }
/-- After the call c with the answer x, Φ is below the value of f. -/
def Next (X : KN K → KCall K → Prop) (nk cm : Nat) (F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat) (κ : Nat → Made K) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K))
    (ro : RT K) (o : OSt K) (c : Call K)
    (Φ : Big → RT K → Rat) (f : NSt K → Big → NP K α) : Prop :=
  ∀ s' t' u' ro' o' x, Core s' t' u' κ ro' o' → Ext X s t u ro o s' t' u' ro' o' → look ro' c = some x → Φ x ro' ≤ V nk cm F (f s' x) t' u' o'
noncomputable def L (ro : RT K) (c : Call K) (Φ : Big → RT K → Rat) : Rat := (lazy (univ Big) ro c).E fun y => Φ y.1 y.2
variable {Φ : Big → RT K → Rat} {f : NSt K → Big → NP K α} {c : Call K} {X : KN K → KCall K → Prop}
theorem L_some {x} (h : look ro c = some x) : L ro c Φ = Φ x ro := E_lazy_some h _
theorem L_none (h : look ro c = none) : L ro c Φ = (unifT Big).E fun x => Φ x ((c, x) :: ro) := by rw [D.unifT_big]; exact E_lazy_none h _
theorem L_le (h : ∀ x r, Φ x r ≤ 1) : L ro c Φ ≤ 1 := E_le_const _ (by decide) fun _ _ => h ..
theorem keep {j i} {x : Option Big} (h : t j = none) (hi : t i ≠ none) : setAt t j x i = t i := setAt_ne _ _ fun z => hi (z ▸ h)
theorem set_or {i} {x : Option Big} (j) : setAt t i x j = t j ∨ j = i := (Classical.em (j = i)).symm.imp (setAt_ne _ _) id
theorem set_or2 {i i'} {x y : Option Big} (j) : setAt (setAt t i x) i' y j = t j ∨ j = i ∨ j = i' :=
  (set_or j).elim (fun a => (set_or j).imp (a.trans ·) .inl) fun a => .inr (.inr a)
theorem filt {j i : Slot K} (h : ¬ Secret s j) (a : i ∈ u) (b : Secret s i) : i ∈ u.filter (· ≠ j) :=
  List.mem_filter.2 ⟨a, decide_eq_true fun z : i = j => h (z ▸ b)⟩
theorem Core.more (H : Core s t u κ ro o) {u'} (h : ∀ j ∈ u, Secret s j → j ∈ u') : Core s t u' κ ro o :=
  { H with hid := fun n a b => let ⟨i, c, d, e⟩ := H.hid n a b; ⟨i, c, h i d e, e⟩ }
theorem show_old (H : Core s t u κ ro o) {j x} (hj : t j = some x) (hs : ¬ Secret s j) (hr : look ro c = some x)
    (N : Next X nk cm F κ s t u ro o c Φ f) : L ro c Φ ≤ V nk cm F (sask (.show j) (f s)) t u o := by
  rw [L_some hr, V_show_some hj]
  exact N _ _ _ _ _ _ (H.shown hs) ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ => .inl rfl, fun _ => filt hs, fun _ _ h => h, rfl⟩ hr
theorem plain_sim (H : Core s t u κ ro o) (h1 : ∀ x r, Φ x r ≤ 1) (ho : ¬ Owned s t κ c)
    (hk : ∀ v d, c = .key v d → (∀ k, cls d = some k → (k, v) ∈ s.ks) ∧ ∀ ct, ctOf d = some ct → (ct, v) ∈ o.tests)
    (N : Next X nk cm F κ s t u ro o c Φ f) : L ro c Φ ≤ V nk cm F (plainN s c f) t u o := by
  have e := H.out c ho
  have ns : ¬ Secret s (.plain c) := fun h => h
  have ex : ∀ (h : t (.plain c) = none) x ap u', (∀ j ∈ u, Secret s j → j ∈ u') →
      Ext X s t u ro o { s with apart := ap } (setAt t (.plain c) (some x)) u' ((c, x) :: ro) o := fun h x ap u' hu =>
    ⟨rfl, fun _ h => h, fun _ => keep h, fun j => (set_or j).imp id fun z => .inl ⟨c, z⟩, hu, fun _ _ z => D.look_keep (e.trans h) z, rfl⟩
  have lk : ∀ x, look ((c, x) :: ro) c = some x := fun x => by rw [D.look_cons, if_pos rfl]
  unfold plainN; split
  · rename_i a
    cases g : t (.plain c) with
    | some x =>
      rw [V_draw_some (by rw [g]; nofun)]
      refine V_probe _ _ (L_le h1) fun _ => ?_
      rw [L_some (e.trans g), V_show_some g]
      exact N _ _ _ _ _ _ (Core.shown (s := { s with apart := c :: s.apart }) { H with apart := ⟨fun d y z => List.mem_cons_of_mem _ (H.apart.1 d y z), H.apart.2⟩ } ns)
        ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ => .inl rfl, fun _ => filt ns, fun _ _ h => h, rfl⟩ (e.trans g)
    | none =>
      rw [V_draw_none g, L_none (e.trans g)]
      refine E_mono _ fun x => V_probe _ _ (h1 ..) fun nh => ?_
      rw [V_show_some (setAt_self ..)]
      have hu : ∀ j ∈ u, Secret s j → j ∈ (Slot.plain c :: u).filter (· ≠ .plain c) := fun j y z => filt ns (List.mem_cons_of_mem _ y) z
      refine N _ _ _ _ _ _ ((H.newPlain g ho x _ hk ⟨fun _ => List.mem_cons_of_mem _, fun _ => ⟨List.mem_cons_self, fun d y z w => ?_⟩⟩).more hu)
        (ex g x _ _ hu) (lk x)
      have p : ∀ (t : Tab (Slot K)) x, setAt t (.plain c) x (.plain d) = t (.plain d) := fun _ _ => setAt_ne _ _ fun y => z (Slot.plain.inj y)
      exact nh _ (List.mem_map_of_mem y) ⟨List.mem_cons_self, fun t' y => congrArg (tk 64) (p t' y), x, setAt_self .., w.trans (congrArg (tk 64) (p t _).symm)⟩
  · rename_i a
    cases g : t (.plain c) with
    | some x => exact show_old H g ns (e.trans g) N
    | none =>
      rw [V_show_none g, L_none (e.trans g)]
      exact E_mono _ fun x => N _ _ _ _ _ _ (H.newPlain g ho x _ hk ⟨fun _ h => h, fun z => absurd z a⟩) (ex g x _ _ fun _ h _ => h) (lk x)
theorem look_mem {X A : Type} [DecidableEq X] {l : Table X A} {x : X} (h : look l x ≠ none) : ∃ v, (x, v) ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    rw [D.look_cons] at h; split at h
    · rename_i z; exact ⟨b, z ▸ List.mem_cons_self⟩
    · exact let ⟨v, y⟩ := ih h; ⟨v, List.mem_cons_of_mem _ y⟩
theorem mark_sim (H : Core s t u κ ro o) {k v} {x : Rat} (h1 : x ≤ 1) (hl : (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some k) = none)
    {g : NSt K → NP K α} (N : Core { s with ks := (k, v) :: s.ks } t u κ ro o → x ≤ V nk cm F (g { s with ks := (k, v) :: s.ks }) t u o) :
    x ≤ V nk cm F (mark s k v g) t u o := by
  refine V_probe _ _ h1 fun nh => ?_
  rw [V_off]
  refine N { H with ks := fun e he n a b z => ?_, plain := fun v d k a b => List.mem_cons_of_mem _ (H.plain v d k a b) }
  rcases List.mem_cons.1 he with rfl | he
  · by_cases q : look s.lab n = none
    · obtain ⟨j, j1, j2, _⟩ := H.hid n a q
      obtain ⟨e, e1, e2⟩ := tries_hit (H.drawn n a).1 (H.drawn n a).2 j1 j2
      rw [← tv_named (κ := κ) a.2, show tv s t κ n = v from z] at e1
      exact nh e (List.mem_flatMap.2 ⟨n, List.mem_filter.2 ⟨a.1.resolve_right fun y => y q, decide_eq_true ⟨b, q⟩⟩, e1⟩) e2
    · obtain ⟨w, y⟩ := look_mem q
      exact List.find?_eq_none.1 hl _ y (decide_eq_true ⟨(H.lab _ y).1.trans z, b⟩)
  · exact H.ks e he n a b z
theorem cls_ct {d : KCall K} {ct} (h : ctOf d = some ct) : cls d = none := by cases d <;> first | rfl | cases h
theorem ncls_base {n : KN K} (h : ncls n ≠ none) (m) : n ≠ .base m := fun e => h (e ▸ rfl)
/-- A new row under a name. -/
theorem Core.newRow (H : Core s t u κ ro o) {n d z} (hn : Nm s n) (hc : ncls n = cls d) {t' : Tab (Slot K)}
    (h1 : ∀ j, t j ≠ none → t' j = t j) (h2 : ∀ j, j ≠ .row n d → j ≠ .junk n d → t' j = t j) (h3 : whole s t' κ n d = some z)
    (h4 : runCall d ∨ seedCall d → t' (.row n d) ≠ none ∧ t' (.junk n d) ≠ none) : Core s t' u κ ((.key (tv s t κ n) d, z) :: ro) o := by
  have sm : ∀ l : List (Slot K), (∀ j ∈ l, t j ≠ none) → sumT t' l zeros64 = sumT t l zeros64 := fun l h => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [sumT, List.foldr_cons] at ih ⊢; rw [ih fun j z => h j (List.mem_cons_of_mem _ z), h1 a (h a List.mem_cons_self)]
  have e : ∀ {m}, Nm s m → tv s t' κ m = tv s t κ m := fun hm => by rw [tv_named hm.2, tv_named hm.2, sm _ (H.drawn _ hm).2]
  have p : ∀ c, t' (.plain c) = t (.plain c) := fun _ => h2 _ nofun nofun
  have w : ∀ m c, ¬ (m = n ∧ c = d) → t' (.row m c) = t (.row m c) ∧ t' (.junk m c) = t (.junk m c) := fun m c h =>
    ⟨h2 _ (fun y => h (Slot.row.inj y)) nofun, h2 _ nofun fun y => h (Slot.junk.inj y)⟩
  have nn : ∀ j, t j ≠ none → t' j ≠ none := fun j h => by rwa [h1 j h]
  refine ⟨⟨fun m c hm y => ?_, fun m c hm => ?_, fun c y => ?_, fun m m' a b y z => H.inj m m' a b y (by rwa [e a, e b] at z),
    fun y hy => ?_, fun y hy n a b => by rw [e a]; exact H.ks y hy n a b, fun v d k a => H.plain v d k (by rwa [p] at a),
    fun n a => ⟨(H.drawn n a).1, fun j z => nn _ ((H.drawn n a).2 j z)⟩, fun m c => ⟨fun y => nn _ ((H.both m c).1 y), fun a b => ?_⟩,
    fun y hy => let ⟨m, a, b, c, g⟩ := H.rows y hy; ⟨m, a, b, nn _ c, g⟩, H.opn, fun v d ct a => H.tests v d ct (by rwa [p] at a), H.shut,
    by simp only [p]; exact H.apart⟩, H.hid⟩
  · rw [e hm, D.look_cons]; split
    · rename_i q; injection q with q1 q2; subst q2
      rw [← H.inj n m hn hm (hc.trans y.symm) q1, h3]
    · rename_i q
      have := w m c fun a => q (by rw [a.1, a.2])
      rw [H.sec m c hm y]; simp only [whole, this.1, this.2]
  · obtain ⟨_, _, b, _⟩ := H.rows _ hm
    rw [D.look_cons, if_neg fun q => hn.2 (by injection q with _ q2; rw [hc, q2]; exact cls_ct b), (w _ _ fun a => ncls_base hn.2 m a.1.symm).1]
    exact H.half m c hm
  · have ow : ∀ c, Owned s t κ c → Owned s t' κ c := fun c h => by
      cases c with
      | pub => exact h
      | key v c => exact h.imp (fun ⟨m, a, b, g⟩ => ⟨m, a, b, (e a).trans g⟩) id
    rw [D.look_cons, if_neg fun q => y (ow c (by rw [← q]; exact .inl ⟨n, hn, hc, rfl⟩)), p]; exact H.out c fun a => y (ow c a)
  · have := H.lab y hy; exact ⟨by rw [e ⟨.inr (J.look_of_mem hy), this.2.1⟩]; exact this.1, this.2⟩
  · by_cases q : m = n ∧ c = d
    · obtain ⟨rfl, rfl⟩ := q; exact ⟨fun y => absurd y (h4 b).1, fun y => absurd y (h4 b).2⟩
    · rw [(w m c q).1, (w m c q).2]; exact (H.both m c).2 a b
theorem twist (G : Big → Rat) : (unifT Big).E G = (unifT Big).E fun x => (unifT Big).E fun z => G (set64 z (x.take 64)) := by
  rw [big_twist bytesOf (fun d => ⟨bytesOf_length d, fun b hb => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb; exact (d i).isLt⟩)
    (fun _ _ => bytesOf_inj) G, ← E_y]
  simp only [bytesOf_y]
theorem whole_sim (H : Core s t u κ ro o) {e d} (he : e ∈ s.lab) (hc : ncls e.1 = cls d)
    (N : Next X nk cm F κ s t u ro o (.key e.2 d) Φ f) : L ro (.key e.2 d) Φ ≤ V nk cm F (wholeN s e.1 d (f s)) t u o := by
  obtain ⟨l1, l2, l3⟩ := H.lab e he
  have hn : Nm s e.1 := ⟨.inr (J.look_of_mem he), l2⟩
  have a := H.sec _ d hn hc
  have nr : ¬ Secret s (.row e.1 d) := fun h => h.elim (fun y => J.look_of_mem he y.2) fun ⟨m, y, _⟩ => ncls_base l2 m y
  have nj : ¬ Secret s (.junk e.1 d) := fun h => h
  have lk : ∀ x, look ((Call.key e.2 d, x) :: ro) (.key e.2 d) = some x := fun x => by rw [D.look_cons, if_pos rfl]
  rw [← l1] at a
  unfold wholeN; unfold whole at a
  cases g : look s.cn (e.1, d) with
  | some m =>
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 ((H.both e.1 d).1 (by rw [g]; nofun))
    simp only [g, hz, Option.map_some] at a ⊢
    rw [l3 d m g, L_some a, V_show_some hz]
    exact N _ _ _ _ _ _ (H.shown nj) ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ => .inl rfl, fun _ => filt nj, fun _ _ h => h, rfl⟩ a
  | none =>
    simp only [g] at a ⊢
    by_cases q : runCall d ∨ seedCall d
    · simp only [if_pos q] at a ⊢
      have b := (H.both e.1 d).2 hn q
      cases r : t (.row e.1 d) with
      | some x =>
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (show t (.junk e.1 d) ≠ none from fun y => by rw [b.2 y] at r; cases r)
        rw [r, hz] at a
        rw [L_some a, V_show_some r, V_show_some hz]
        exact N _ _ _ _ _ _ ((H.shown nr).shown nj) ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ => .inl rfl,
          fun _ y w => filt nj (filt nr y w) w, fun _ _ h => h, rfl⟩ a
      | none =>
        rw [r] at a
        rw [L_none a, V_show_none r, twist]
        refine E_mono _ fun x => ?_
        have j0 : setAt t (.row e.1 d) (some x) (.junk e.1 d) = none := by simp [setAt, b.1 r]
        rw [V_show_none j0]
        refine E_mono _ fun z => ?_
        have k1 : ∀ j, t j ≠ none → setAt (setAt t (.row e.1 d) (some x)) (.junk e.1 d) (some z) j = t j := fun j y => by
          rw [keep j0 (set_ne y), keep r y]
        have k2 : setAt (setAt t (.row e.1 d) (some x)) (.junk e.1 d) (some z) (.row e.1 d) = some x :=
          by simp [setAt]
        refine N _ _ _ _ _ _ (l1 ▸ H.newRow hn hc k1 (fun j y w => by rw [setAt_ne _ _ w, setAt_ne _ _ y])
          (by simp only [whole, g, if_pos q, k2, setAt_self]; rfl) fun _ => ⟨by rw [k2]; nofun, by rw [setAt_self]; nofun⟩)
          ⟨rfl, fun _ h => h, k1, fun j => (set_or2 j).imp id fun z => .inr ⟨_, d, hn, .inl (J.look_of_mem he), z.imp id (⟨·, q⟩)⟩, fun _ h _ => h, fun _ _ => D.look_keep a, rfl⟩ (lk _)
    · simp only [if_neg q] at a ⊢
      cases r : t (.row e.1 d) with
      | some x => exact show_old H r nr (a.trans r) N
      | none =>
        rw [L_none (a.trans r), V_show_none r]
        exact E_mono _ fun x => N _ _ _ _ _ _ (l1 ▸ H.newRow hn hc (fun _ => keep r) (fun j y _ => setAt_ne _ _ y)
          (by simp only [whole, g, if_neg q, setAt_self]) fun y => absurd y q)
          ⟨rfl, fun _ h => h, fun _ => keep r, fun j => (set_or j).imp id fun z => .inr ⟨_, d, hn, .inl (J.look_of_mem he), .inl z⟩, fun _ h _ => h, fun _ _ => D.look_keep (a.trans r), rfl⟩ (lk _)
theorem V_kask (q) (g : OA K → NP K α) : V nk cm F (kask q g) t u o = (ko K nk cm o q).E fun r => V nk cm F (g r.1) t u r.2 := by
  simp only [V, kask, von]
/-- **The step ro.** -/
theorem call_sim (H : Core s t u κ ro o) (h1 : ∀ x r, Φ x r ≤ 1) {halt : NP K α} (hs : ∀ t u o, 1 ≤ V nk cm F halt t u o)
    (N : Next X nk cm F κ s t u ro o c Φ f) : L ro c Φ ≤ V nk cm F (callN halt s c f) t u o := by
  cases c with
  | pub c => exact plain_sim H h1 (fun h => h) (fun _ _ h => nomatch h) N
  | key v d =>
    unfold callN; dsimp only
    have nb : ctOf d = none → ¬ ∃ m, (KN.base m, d) ∈ s.rows ∧ bytesOf (κ m).k = v := fun z ⟨m, y, _⟩ => by
      obtain ⟨_, _, b, _⟩ := H.rows _ y; rw [z] at b; cases b
    have nc : cls d = none → ¬ ∃ n, Nm s n ∧ ncls n = cls d ∧ tv s t κ n = v := fun z ⟨n, a, b, _⟩ => a.2 (b.trans z)
    split
    · rename_i k hk
      have c0 : ctOf d = none := by cases g : ctOf d; rfl; rw [cls_ct g] at hk; cases hk
      split
      · rename_i e he
        have := List.find?_some he; have := of_decide_eq_true this
        obtain rfl := this.1
        exact whole_sim H (List.mem_of_find?_eq_some he) (this.2.trans hk.symm) N
      · rename_i hl
        refine mark_sim H (L_le h1) hl fun H' => plain_sim H' h1 (fun h => h.elim
          (fun ⟨n, a, b, g⟩ => H'.ks _ List.mem_cons_self n a (b.trans hk) g) (nb c0)) (fun v' d' z => ?_) fun s' t' u' ro' o' x C e =>
          N _ _ _ _ _ _ C ⟨e.st, fun y w => e.ks y (List.mem_cons_of_mem _ w), e.tab, e.new, e.sec, e.ro, e.kem⟩
        cases z
        exact ⟨fun k' y => by rw [hk] at y; cases y; exact List.mem_cons_self, fun ct y => by rw [c0] at y; cases y⟩
    · rename_i ct hk hct
      unfold NSt.pslot
      cases g : s.opn.find? fun e => bytesOf e.2.k = v ∧ (KN.base e.1, d) ∈ s.rows with
      | some e =>
        have a := List.find?_some g; have a := of_decide_eq_true a; have b := List.mem_of_find?_eq_some g
        obtain ⟨_, _, _, r, _⟩ := H.rows _ a.2
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 r
        refine show_old H hx (fun h => h.elim (fun y => ?_) fun ⟨m, y, w⟩ => ?_) (by rw [← a.1, H.opn e b, H.half _ _ a.2, hx]) N
        · cases d <;> first | exact y.1 | cases hct
        · cases y; exact J.look_of_mem b w
      | none =>
        dsimp only; rw [V_kask]; simp only [ko, kemO, E_pure]
        by_cases w : ∃ e ∈ o.shut, e.ct = ct ∧ bytesOf e.k = v
        · rw [if_pos w]; exact Rat.le_trans (L_le h1) (hs ..)
        · rw [if_neg w]; dsimp only
          refine plain_sim (o := { o with tests := (ct, v) :: o.tests }) { H with
            tests := fun v d ct a b => List.mem_cons_of_mem _ (H.tests v d ct a b)
            shut := fun e he z => (List.mem_cons.1 z).elim (fun y => w ⟨e, he, (Prod.mk.inj y).1, (Prod.mk.inj y).2⟩) (H.shut e he) } h1
            (fun h => h.elim (nc hk) fun ⟨m, y, z⟩ => ?_) (fun v' d' z => ?_) fun s' t' u' ro' o' x C e =>
            N _ _ _ _ _ _ C ⟨e.st, e.ks, e.tab, e.new, e.sec, e.ro, by rw [e.kem]⟩
          · obtain ⟨m', r1, r2, _, r4⟩ := H.rows _ y
            cases r1
            by_cases q : look s.opn m = none
            · exact w ⟨_, r4 q, Option.some.inj (r2.symm.trans hct), z⟩
            · obtain ⟨e, he⟩ := look_mem q
              exact List.find?_eq_none.1 g _ he (decide_eq_true ⟨by rw [show e = κ m from H.opn _ he]; exact z, y⟩)
          · cases z
            exact ⟨fun k' y => (by rw [hk] at y; cases y), fun c y => by rw [hct] at y; cases y; exact List.mem_cons_self⟩
    · rename_i hk hct
      exact plain_sim H h1 (fun h => h.elim (nc hk) (nb hct))
        (fun v' d' z => by cases z; exact ⟨fun k y => (by rw [hk] at y; cases y), fun c y => by rw [hct] at y; cases y⟩) N

end E2E.AK
