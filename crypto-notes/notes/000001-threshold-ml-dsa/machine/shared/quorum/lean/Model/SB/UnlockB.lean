import Model.SB.UnlockA
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat} {G G' : Gv K}

noncomputable def tagL (s : ISt K) (n : KN K) (c : KCall K) (b : Big) : List (KN K × Bytes) :=
  if .der n c ∈ s.names then [(.der n c, b.take 64)] else []
noncomputable def sent (s : ISt K) (n : KN K) (c : KCall K) (b : Big) : ISt K :=
  { s with priv := ((n, c), b) :: s.priv, opened := tagL s n c b ++ s.opened }
def SendOk (s : ISt K) (n : KN K) (c : KCall K) (b : Big) : Prop :=
  (∀ x ∈ tagL s n c b, ∀ c' b', c'.kind = x.1.opens → (Call.key x.2 c', b') ∉ s.ro) ∧
    ∀ x ∈ tagL s n c b, ∀ e ∈ s.opened, ¬ (e.2 = x.2 ∧ e.1.opens = x.1.opens)
theorem vtag_facts {c : KCall K} (h : vtagCall c) : ckls c = some .pair ∧ c.kind ≠ none ∧ ¬ pairCall c ∧ ¬ runCall c ∧ ¬ seedCall c ∧
    ¬ treeCall c ∧ ∀ n : KN K, kls (.der n c) = some .tag ∧ (KN.der n c).opens = some .tag := by
  cases c <;> first | exact h.elim | exact ⟨rfl, nofun, id, id, id, id, fun _ => ⟨rfl, rfl⟩⟩
theorem opens_tag {a : KN K} (h : a.opens = some .tag) : ∃ n c, a = .der n c ∧ vtagCall c := by
  cases a <;> first | cases h | skip
  rename_i n c; cases c <;> first | cases h | skip
  exact ⟨_, _, rfl, trivial⟩
theorem kind_tag {c : KCall K} (h : c.kind = some .tag) : ckls c = some .tag := by cases c <;> first | exact h | cases h
section
variable {n : KN K} {c : KCall K} {b : Big}
theorem sent_reveal {α : Type} (ok : SendOk s n c b) (f : ISt K → KP K α) :
    ISt.reveal (if .der n c ∈ s.names then [(.der n c, b.take 64)] else []) { s with priv := ((n, c), b) :: s.priv } f =
      f (sent s n c b) := by
  have := reveal_ok (tagL s n c b) { s with priv := ((n, c), b) :: s.priv } f ok.1 ok.2 (by unfold tagL; split <;> simp)
  refine this.trans ?_
  have e : (tagL s n c b).reverse = tagL s n c b := by unfold tagL; split <;> rfl
  rw [e]; rfl
theorem sent_opened {a : KN K} (h : a ≠ .der n c) : look (sent s n c b).opened a = look s.opened a := by
  show look (tagL s n c b ++ s.opened) a = _
  unfold tagL; split
  · exact look_ne (Ne.symm h) _ _
  · rfl
theorem k64_ne_tag (hv : vtagCall c) {a : KN K} (ha : K64 a) : a ≠ .der n c := fun e => by
  subst e; exact ha.elim id fun z => key_not_vtag z hv
theorem tag_closed (H : Inv s g) (hv : vtagCall c) (h0 : look s.priv (n, c) = none) : look s.opened (.der n c) = none := by
  cases e : look s.opened (.der n c) with
  | none => rfl
  | some v =>
    have o := (H.opened _ v e).2
    simp only [Opened, if_pos hv] at o
    obtain ⟨_, q, _⟩ := o; rw [h0] at q; cases q
theorem sent_ext (H : Inv s g) (hn : n ∈ s.names) (hp : isPair n) (hv : vtagCall c) (h0 : look s.priv (n, c) = none) (b : Big) :
    Ext s g (sent s n c b) g 0 := by
  have pm : ∀ x y, look s.priv x = some y → look (sent s n c b).priv x = some y := look_grow h0 b
  have cl := tag_closed H hv h0
  have om : ∀ a x, look s.opened a = some x → look (sent s n c b).opened a = some x := fun a x e => by
    rw [sent_opened fun q => by rw [q, cl] at e; cases e]; exact e
  have vk : ∀ a, isVk a → look (sent s n c b).opened a = look s.opened a := fun a h => sent_opened fun q => by subst q; exact h
  have here : .der n c ∈ s.names → look (sent s n c b).opened (.der n c) = some (b.take 64) := fun h => by
    show look (tagL s n c b ++ s.opened) _ = _
    unfold tagL; rw [if_pos h]; exact look_self ..
  refine ⟨⟨fun a ha => (H.wf a ha).mono (fun _ h => h) (fun _ h => h) pm, H.base, H.made, H.uniq, H.encs, H.hid, fun x hx => ?_,
    fun a x e => ?_, ?_, fun a c' p q r => ?_, fun e he => ?_, H.lnodup, H.pend,
    fun _ _ _ _ _ _ _ p q => H.one _ _ _ _ _ _ _ ((wait_congr (s := s) (s' := sent s n c b) rfl vk).1 p) ((wait_congr (s := s) (s' := sent s n c b) rfl vk).1 q)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, pm, fun _ _ h => h, om,
    fun G => ⟨G, fun a ha => un_sval (sent_opened (k64_ne_tag hv ha)) rfl⟩, ?_, Nat.le_refl _⟩
  · by_cases e : (n, c) = x
    · subst e; exact ⟨hn, (vtag_facts hv).2.1, pair_not_vk hp⟩
    · exact H.priv x (by rwa [show look (sent s n c b).priv x = look s.priv x from look_ne e _ _] at hx)
  · by_cases q : a = .der n c
    · subst q
      by_cases m : .der n c ∈ s.names
      · rw [here m] at e; cases e
        exact ⟨m, by simp only [Opened, if_pos hv]; exact ⟨b, look_self .., rfl⟩⟩
      · have : look (sent s n c b).opened (.der n c) = look s.opened (.der n c) := by
          show look (tagL s n c b ++ s.opened) _ = _
          unfold tagL; rw [if_neg m]; rfl
        rw [this, cl] at e; cases e
    · rw [sent_opened q] at e; exact ⟨(H.opened a x e).1, (H.opened a x e).2.mono pm⟩
  · show ((tagL s n c b ++ s.opened).map (·.1)).Nodup
    unfold tagL; split
    · exact List.nodup_cons.2 ⟨not_mem_keys cl, H.onodup⟩
    · exact H.onodup
  · by_cases e : (n, c) = (a, c')
    · cases e; rw [here p]; exact Option.some_ne_none _
    · obtain ⟨x, z⟩ := Option.ne_none_iff_exists'.1
        (H.sent a c' p q (by rwa [show look (sent s n c b).priv (a, c') = look s.priv (a, c') from look_ne e _ _] at r))
      rw [om _ x z]; exact Option.some_ne_none _
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H.link e he
    exact ⟨a1, a2, a3, a4, a5, a6, by rw [sent_opened (k64_ne_tag hv (.inr a3)), sent_opened (k64_ne_tag hv (.inr a4))]; exact a7⟩
  · show s.ro.length + s.opened.length ≤ s.ro.length + (tagL s n c b ++ s.opened).length + 0
    rw [List.length_append]; omega
theorem send_ok (H : Inv s g) (hv : vtagCall c) (h0 : look s.priv (n, c) = none) (hg : Good s g G) (he : ent s g G (n, c) = some b) :
    SendOk s n c b := by
  have f := (vtag_facts hv).2.2.2.2.2.2 n
  have cl := tag_closed H hv h0
  have vt : val s g G (.der n c) = b.take 64 := by rw [val_tag hv, he]; rfl
  have mem : ∀ x ∈ tagL s n c b, .der n c ∈ s.names ∧ x = (.der n c, b.take 64) := fun x hx => by
    unfold tagL at hx; split at hx
    · exact ⟨by assumption, List.mem_singleton.1 hx⟩
    · cases hx
  refine ⟨fun x hx c' b' hk m => ?_, fun x hx e he' ⟨z1, z2⟩ => ?_⟩
  · obtain ⟨p, rfl⟩ := mem x hx
    have := hg.ks _ p ⟨sec_tag hv, cl⟩ c' ((owns_kls (n := .der n c) id id).2 ⟨by rw [f.1]; nofun, by rw [f.1, kind_tag (hk.trans f.2)]⟩)
    rw [vt] at this; exact look_of_mem m this
  · obtain ⟨p, rfl⟩ := mem x hx
    have l := look_nodup H.onodup he'
    obtain ⟨a, c', ea, va⟩ := opens_tag (z2.trans f.2)
    have q : e.1 = .der n c := hg.inj _ (H.opened _ _ l).1 _ p (ea ▸ vtag_not_tree va) (vtag_not_tree hv)
      (by rw [ea, ((vtag_facts va).2.2.2.2.2.2 a).1]; nofun) (by rw [ea, ((vtag_facts va).2.2.2.2.2.2 a).1, f.1])
      (by rw [H.val_bytes (v := e.2) (by rw [bytes_of_not_val (by rw [ea]; exact id)]; exact l), vt]; exact z1)
    rw [q, cl] at l; cases l
theorem sent_sval (H : Inv s g) (hv : vtagCall c) (e : ∀ τ, τ ≠ (n, some c) → G' τ = G τ) (a : KN K) (ha : K64 a) :
    sval (sent s n c b) G a = sval s G' a :=
  (un_sval (sent_opened (k64_ne_tag hv ha)) rfl).trans (sval_slot (fun a' c' q => (e _ fun z => by
    cases (Prod.mk.inj z).2; exact q.elim (vtag_facts hv).2.2.2.1 (vtag_facts hv).2.2.2.2.1).symm) H ha)
theorem sent_other (H : Inv s g) (hv : vtagCall c) (e : ∀ τ, τ ≠ (n, some c) → G' τ = G τ) {x : Ent K} (h : x ≠ (n, c)) :
    ent (sent s n c b) g G x = ent s g G' x :=
  un_ent (s' := sent s n c b) H rfl (sent_sval H hv e) (look_ne (Ne.symm h) _ _) (e _ (slot_ne (y := (n, c)) h)).symm
theorem sent_none (hv : vtagCall c) (H : Inv s g) (h0 : look s.priv (n, c) = none) (a : KN K) (h : look (sent s n c b).opened a = none) :
    look s.opened a = none := by
  by_cases q : a = .der n c
  · rw [q]; exact tag_closed H hv h0
  · rwa [sent_opened q] at h
theorem sent_slot (H : Inv s g) (hp : isPair n) (hv : vtagCall c) (h0 : look s.priv (n, c) = none) (hx : (n, c) ∈ g.hid)
    (e1 : G' (n, some c) = b) (e2 : ∀ τ, τ ≠ (n, some c) → G' τ = G τ) (hg : Good s g G') {r : RS K} (hr : Rel s g k G' r) :
    ent s g G' (n, c) = some b ∧ Good (sent s n c b) g G ∧ Rel (sent s n c b) g k G r := by
  have a0 : ent s g G' (n, c) = some b := by rw [ent_live h0 (pair_not_vk hp) hx, hidB_vtag (x := (n, c)) hv, e1]
  have he : ∀ x, ent (sent s n c b) g G x = ent s g G' x := fun x => by
    by_cases h : x = (n, c)
    · rw [h, a0]; exact ent_priv (look_self ..)
    · exact sent_other H hv e2 h
  have A : Agree s g G' (sent s n c b) g G := ⟨rfl, fun a _ _ => (e2 _ (none_ne a (n, c))).symm,
    fun a _ h => sent_sval H hv e2 a (.inr h), fun x _ _ => he x, fun x _ _ _ => he x⟩
  exact ⟨a0, A.quiet H rfl rfl rfl rfl rfl rfl rfl (sent_none hv H h0) (fun a h => sent_opened fun q => by subst q; exact h) he hg hr⟩
theorem sent_new (H : Inv s g) (hn : n ∈ s.names) (hp : isPair n) (hv : vtagCall c) (h0 : look s.priv (n, c) = none)
    (hx : (n, c) ∉ g.hid) (hg : Good s g G) {r : RS K} (hr : Rel s g k G r) :
    Good (sent s n c b) g G ∧ Rel (sent s n c b) g k G (setRo r ((.key (val s g G n) c, b) :: r.1.ro)) := by
  have he : ∀ x, x ≠ (n, c) → ent (sent s n c b) g G x = ent s g G x := fun x h => sent_other H hv (fun _ _ => rfl) h
  have A : Agree s g G (sent s n c b) g G := ⟨rfl, fun _ _ _ => rfl, fun a _ h => sent_sval H hv (fun _ _ => rfl) a (.inr h),
    fun x h _ => he x fun q => hx (q ▸ h), fun x _ _ h => he x fun q => by subst q; exact h.elim hx fun z => z h0⟩
  have ow : Owns s n c := (owns_pair hp).2 (vtag_facts hv).1
  have sec : ∀ a, Sec (sent s n c b) a ↔ Sec s a := fun a => by
    unfold Sec
    by_cases v : isVk a
    · rw [sent_opened fun q => by subst q; exact v]
    · simp only [v, false_and]
  refine ⟨A.good0 H rfl rfl hg rfl rfl (sent_none hv H h0), A.rel H rfl rfl rfl hr hr.τ (fun c0 => ?_) (fun a h sa c0 o => ?_)
    (fun v c0 h => ?_) rfl (fun x => ?_) rfl rfl hr.decd rfl⟩
  · show look (_ :: r.1.ro) _ = _
    rw [look_ne (fun z => by cases z)]; exact hr.pub c0
  · show look (_ :: r.1.ro) _ = _
    by_cases z : (a, c0) = (n, c)
    · cases z; rw [look_self]; exact (ent_priv (s := sent s n c b) (look_self ..)).symm
    · rw [he _ z, look_ne fun y => ?_, hr.sec a h ((sec a).1 sa) c0 o]
      obtain ⟨a1, a2⟩ := Call.key.inj y
      exact z (Prod.ext (hg.inj' H h hn ((sec a).1 sa) (sec_pair hp) o (a2 ▸ ow) a1.symm) a2.symm)
  · show look (_ :: r.1.ro) _ = _
    rw [look_ne fun y => ?_]
    · exact hr.out v c0 fun a ha sa o => h a ha ((sec a).2 sa) o
    · obtain ⟨a1, a2⟩ := Call.key.inj y
      exact h n hn (sec_pair hp) (a2 ▸ ow) a1
  · show look r.1.priv x = _
    rw [hr.priv]
    by_cases t : isTree x.1
    · rw [if_pos t, if_pos t, he x fun q => pair_not_tree hp (by rw [q] at t; exact t)]
    · rw [if_neg t, if_neg t]
theorem tag_not_named (H : Inv s g) (hp : isPair n) (h0 : look s.priv (n, c) = none) (hx : (n, c) ∉ g.hid) :
    .der n c ∉ s.names := fun m => by
  rcases H.wf _ m with w | w | w | w
  · exact pair_not_tree hp w.1
  · exact pair_not_tree hp w.1
  · exact hx w.2.2
  · exact w.2.2.elim hx fun z => z h0
end

section
variable {α : Type} (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
include hΨ hB
theorem un_send (H : Inv s g) (hc : Calm s) {n : KN K} (hn : n ∈ s.names) (hp : isPair n) {c : KCall K} (hv : vtagCall c)
    {c' : RS K → Call K} (hc' : ∀ G, Good s g G → ∀ r, Rel s g k G r → c' r = .key (val s g G n) c)
    {F : Big → RS K → Rat} (hF : ∀ b, Fn (F b)) (f : ISt K → Big → KP K α)
    (IH : ∀ s' b, Ext s g s' g 0 → Calm s' → look s'.priv (n, c) = some b → U s' g k (F b) ≤ IV nk cm (f s' b) k Ψ + B) :
    U s g k (acc c' F) ≤ IV nk cm (s.send g.cd n c f) k Ψ + B := by
  have ow : Owns s n c := (owns_pair hp).2 (vtag_facts hv).1
  have at' : ∀ G, Good s g G → ∀ r, Rel s g k G r → look r.1.ro (c' r) = ent s g G (n, c) := fun G hg r hr => by
    rw [hc' G hg r hr]; exact hr.sec n hn (sec_pair hp) c ow
  unfold ISt.send
  cases h0 : look s.priv (n, c) with
  | some b =>
    exact Rat.le_trans (U_mono fun G hg r hr => le_of_eq' (acc_some ((at' G hg r hr).trans (ent_priv h0)))) (IH s b (Ext.rfl' H 0) hc h0)
  | none =>
    have f0 : Fn (K := K) fun _ => 0 := ⟨fun _ _ _ => rfl, fun _ => Rat.le_refl, fun _ => by decide⟩
    let F' : Big → RS K → Rat := fun b => if SendOk s n c b then F b else fun _ => 0
    have hF' : ∀ b, Fn (F' b) := fun b => by
      simp only [F']; split
      · exact hF b
      · exact f0
    have h1 : U s g k (acc c' F) ≤ (unifT Big).E fun b => U (sent s n c b) g k (F' b) := by
      by_cases hx : (n, c) ∈ g.hid
      · refine U_resample (σ := (n, some c)) (H.hid _ hx).2.1 (fun b => sent s n c b) (fun _ => g) (fun _ => rfl) hF'
          fun b G G' e1 e2 hg r hr => ?_
        obtain ⟨a0, a1, a2⟩ := sent_slot H hp hv h0 hx e1 e2 hg hr
        refine ⟨a1, r, a2, le_of_eq' ?_⟩
        simp only [F', if_pos (send_ok H hv h0 hg a0)]
        exact acc_some ((at' G' hg r hr).trans a0)
      · have ok : ∀ b, SendOk s n c b := fun b => by
          have e : tagL s n c b = [] := if_neg (tag_not_named H hp h0 hx)
          unfold SendOk; rw [e]; exact ⟨nofun, nofun⟩
        refine U_bind (unifT Big) (fun b => sent s n c b) (fun _ => g) (fun _ => rfl) (fun _ => k) F' hF' fun G hg r hr =>
          ⟨fun b => setRo r ((.key (val s g G n) c, b) :: r.1.ro), le_of_eq' ?_, fun b _ => sent_new H hn hp hv h0 hx hg hr⟩
        rw [acc_none ((at' G hg r hr).trans (ent_none h0 (pair_not_vk hp) hx)), hc' G hg r hr]
        exact E_congr _ fun b => by simp only [F', if_pos (ok b)]
    rw [IV_coin]
    refine Rat.le_trans h1 (E_le_add _ hB fun b _ => ?_)
    by_cases ok : SendOk s n c b
    · rw [sent_reveal ok]; simp only [F', if_pos ok]
      have X := sent_ext H hn hp hv h0 b
      exact un_all (hF b) Ψ hΨ hB X.inv _ fun s' X' c' p => IH s' b (X.trans X') c' (by rw [p]; exact look_self ..)
    · simp only [F', if_neg ok]
      exact Rat.le_trans (U_le_const Rat.le_refl fun _ => Rat.le_refl) (Rat.add_nonneg (IV_nn _ _ hΨ) hB)
theorem un_sendAll {F : RS K → Rat} (hF : Fn F) (f : ISt K → KP K α) (l : List (Ent K)) : ∀ (s : ISt K), Inv s g → Calm s →
    (∀ x ∈ l, isPair x.1 ∧ vtagCall x.2 ∧ Read s g x) →
    (∀ s', Ext s g s' g 0 → Calm s' → (∀ x ∈ l, look s'.priv x ≠ none) → U s' g k F ≤ IV nk cm (f s') k Ψ + B) →
    U s g k F ≤ IV nk cm (ISt.sendAll g.cd l s f) k Ψ + B := by
  induction l with
  | nil => intro s H hc _ IH; exact IH s (Ext.rfl' H 0) hc nofun
  | cons x l ih =>
    intro s H hc hl IH
    obtain ⟨p, v, rd⟩ := hl x List.mem_cons_self
    have hn : x.1 ∈ s.names := rd.elim (fun z => (H.hid x z).1) fun z => (H.priv x z).1
    obtain ⟨a, ha, ea⟩ := List.getElem_of_mem hn
    have en : s.name a = x.1 := by unfold ISt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, ea]; rfl
    have vj : ∀ G r, Rel s g k G r → jval r.1 a = val s g G x.1 := fun G r hr => by
      rw [hr.val_at (by rw [en]; exact pair_not_tree p), en]
    have h1 : U s g k F ≤ U s g k (acc (fun r => .key (jval r.1 a) x.2) fun _ => F) := U_mono fun G _ r hr => by
      obtain ⟨b, e⟩ := rd.has (G := G)
      rw [acc_some (b := b) (by rw [vj G r hr, hr.sec _ hn (sec_pair p) _ ((owns_pair p).2 (vtag_facts v).1)]; exact e)]
      exact Rat.le_refl
    refine Rat.le_trans h1 (un_send Ψ hΨ hB H hc hn p v (fun G _ r hr => by rw [vj G r hr]) (fun _ => hF) _ fun s1 b X c1 e => ?_)
    refine ih s1 X.inv c1 (fun y hy => ?_) fun s' X' c' h => IH s' (X.trans X') c' fun y hy => ?_
    · obtain ⟨a1, a2, a3⟩ := hl y (List.mem_cons_of_mem _ hy); exact ⟨a1, a2, a3.mono X.hid X.priv⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [X'.priv _ b e]; exact Option.some_ne_none _
      · exact h y hy
end

end E2E.SB
