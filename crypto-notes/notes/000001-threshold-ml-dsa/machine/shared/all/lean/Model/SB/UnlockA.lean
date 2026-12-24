import Model.SB.Open
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat} {G G' : Gv K}

theorem un_sval {n : KN K} (ho : look s'.opened n = look s.opened n) (hl : s'.link = s.link) : sval s' G n = sval s G n := by
  cases n <;> simp only [sval, ho, hl]
theorem un_strm (H : Inv s g) (hp : s'.pend = s.pend) (hk : ∀ a, K64 a → sval s' G' a = sval s G a) (n : KN K) (c : KCall K) :
    strm s' g G' n c = strm s g G n c := by
  cases n <;> try rfl
  simp only [strm, oldest_congr hp]
  split
  · cases e : s.oldest _ with
    | none => rfl
    | some x =>
      have : x.hs.map (sval s' G') = x.hs.map (sval s G) :=
        List.map_congr_left fun a ha => hk a ((H.pend x (oldest_mem e).1).2.2.1 a ha).k64
      simp only [Option.map_some, this]
  · rfl
theorem un_ent (H : Inv s g) (hp : s'.pend = s.pend) (hk : ∀ a, K64 a → sval s' G' a = sval s G a) {x : Ent K}
    (h1 : look s'.priv x = look s.priv x) (h2 : G' (x.1, some x.2) = G (x.1, some x.2)) : ent s' g G' x = ent s g G x := by
  have e : hidB s' G' x = hidB s G x := by
    unfold hidB; rw [h2]; split
    · rename_i q; rw [hk (.der x.1 x.2) (.inr q)]
    · rfl
  unfold ent; rw [h1, un_strm H hp hk, e]
theorem un_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun m => ?_, un_nodup n _ ?_⟩
    · have := (List.mem_filter.1 (List.mem_eraseDups.1 m)).2; simp at this
    · have := List.length_filter_le (fun b => !b == a) l; simp at h; omega
theorem un_zero {F : RS K → Rat} (h : ∀ G, ¬ Good s g G) : U s g k F ≤ 0 :=
  Rat.le_trans (U_le (X := fun _ => 0) (fun _ => Rat.le_refl) fun G hg => absurd hg (h G)) (le_of_eq' (E_zero _))
theorem k64_ne_vk {a n : KN K} (ha : K64 a) (hn : isVk n) : n ≠ a := fun e => by
  subst e; exact ha.elim (vk_not_val hn) fun z => key_not_vk z hn

def opn (s : ISt K) (n : KN K) (v : Bytes) (t : Table (Call K) Big) : ISt K := { s with opened := (n, v) :: s.opened, ro := t ++ s.ro }
theorem opn_opened {n a : KN K} {v t} (h : n ≠ a) : look (opn s n v t).opened a = look s.opened a := look_ne h _ _
theorem opn_wait {n a : KN K} {v t} : Wait (opn s n v t) a ↔ Wait s a ∧ a ≠ n := by
  constructor
  · intro h
    have q : a ≠ n := fun q => by
      have := h.2.2; rw [bytes_of_not_val (vk_not_val h.2.1), q] at this
      exact nomatch (look_self n v s.opened).symm.trans this
    exact ⟨⟨h.1, h.2.1, (bytes_of (opn_opened (Ne.symm q))).symm.trans h.2.2⟩, q⟩
  · exact fun h => ⟨h.1.1, h.1.2.1, (bytes_of (opn_opened (Ne.symm h.2))).trans h.1.2.2⟩
section one
variable (H : Inv s g) {th : Y} {i : Id} {w : Wt} {ids : List Id} {l : List (KN K)} (hw : Wait s (.vk th i w ids l)) {v : Bytes}
  (ho : Opened s v (.vk th i w ids l))
include H hw ho
theorem opn_val (G : Gv K) : val s g G (.vk th i w ids l) = v := by
  rw [ho.2]; exact congrArg sumOf (List.map_congr_left fun x hx => ctag_known ((H.wf _ hw.1).2.1 x hx) (ho.1 x hx))
theorem opn_ext (o : Option Big) (h0 : look s.ro (.key v (.stream th i w)) = none) :
    Ext s g (opn s (.vk th i w ids l) v (o.map fun z => (.key v (.stream th i w), z)).toList) g 0 := by
  have hno := hw.hid.2
  generalize en : KN.vk th i w ids l = n at *
  have hn : isVk n := hw.2.1
  have op : ∀ a x, look s.opened a = some x → look ((n, v) :: s.opened) a = some x := look_grow hno v
  have key : ∀ a, isKey a → look ((n, v) :: s.opened) a = look s.opened a := fun a h => look_ne (k64_ne_vk (.inr h) hn) _ _
  refine ⟨⟨fun a ha => (H.wf a ha).mono (fun _ h => h) (fun _ h => h) fun _ _ h => h, H.base, H.made, H.uniq, H.encs, H.hid, H.priv,
    fun a x e => ?_, List.nodup_cons.2 ⟨not_mem_keys hno, H.onodup⟩, fun a c p q r => ?_, fun e he => ?_, H.lnodup, H.pend,
    fun _ _ _ _ _ _ _ p q => H.one _ _ _ _ _ _ _ (opn_wait.1 p).1 (opn_wait.1 q).1⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun c b e => ?_, op,
    fun G => ⟨G, fun a ha => un_sval (opn_opened (k64_ne_vk ha hn)) rfl⟩, ?_, Nat.le_refl _⟩
  · by_cases q : n = a
    · subst q; cases (look_self n v s.opened).symm.trans e; exact ⟨hw.1, ho.mono fun _ _ h => h⟩
    · rw [opn_opened q] at e; exact ⟨(H.opened a x e).1, (H.opened a x e).2.mono fun _ _ h => h⟩
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (H.sent a c p q r)
    show look (_ :: s.opened) _ ≠ none
    rw [op _ x e]; exact Option.some_ne_none _
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H.link e he
    exact ⟨a1, a2, a3, a4, a5, a6, by show look (_ :: _) _ = none ↔ look (_ :: _) _ = none; rw [key _ a3, key _ a4]; exact a7⟩
  · cases o with
    | none => exact e
    | some z => exact look_grow h0 z c b e
  · cases o <;> simp [opn] <;> omega
theorem opn_step (hb : ∀ e, s.oldest (.vk th i w ids l) = some e → ∀ a ∈ e.hs, (s.bytes a).isSome)
    (h0 : look s.ro (.key v (.stream th i w)) = none) (hg : Good s g G) {r : RS K} (hr : Rel s g k G r) :
    let t : Table (Call K) Big := ((s.oldest (.vk th i w ids l)).map fun e =>
      (.key v (.stream th i w), ISt.streamOf (g.cd.plain e.m (s.vals e.hs)) e.z)).toList
    Good (opn s (.vk th i w ids l) v t) g G ∧ Rel (opn s (.vk th i w ids l) v t) g k G r := by
  intro t
  have vn := opn_val H hw ho G
  have on : Owns s (.vk th i w ids l) (.stream th i w) := rfl
  have o1 : ∀ c, Owns s (.vk th i w ids l) c → c = .stream th i w := fun _ h => h
  have st : ent s g G (.vk th i w ids l, .stream th i w) = look (t ++ s.ro) (.key v (.stream th i w)) := by
    rw [ent_vk H hw.2.1]; simp only [strm, if_true, t]
    cases e : s.oldest (.vk th i w ids l) with
    | none => exact h0.symm
    | some x => simp only [Option.map_some, Option.toList_some, List.cons_append, look_self, vals_eq (hb x e) G]
  have ot : ∀ c, c ≠ .key v (.stream th i w) → look (t ++ s.ro) c = look s.ro c := fun c h => by
    simp only [t]
    cases s.oldest (.vk th i w ids l) with
    | none => rfl
    | some x => exact look_ne (Ne.symm h) _ _
  clear_value t
  clear ho hb
  generalize KN.vk th i w ids l = n at *
  have hn : isVk n := hw.2.1
  have hk : ∀ a, K64 a → sval (opn s n v t) G a = sval s G a := fun a ha => un_sval (opn_opened (k64_ne_vk ha hn)) rfl
  have he : ∀ x, ent (opn s n v t) g G x = ent s g G x := fun x => un_ent (s' := opn s n v t) H rfl hk rfl rfl
  have A : Agree s g G (opn s n v t) g G := ⟨rfl, fun _ _ _ => rfl, fun a _ h => hk a (.inr h), fun x _ _ => he x, fun x _ _ _ => he x⟩
  have sec : ∀ a, Sec (opn s n v t) a → Sec s a := fun a h => ⟨h.1, h.2.1, fun z => h.2.2 ⟨z.1, by
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 z.2
    show look (_ :: s.opened) _ ≠ none
    rw [look_grow hw.hid.2 v _ x e]; exact Option.some_ne_none _⟩⟩
  refine ⟨A.good H rfl rfl hg (fun a ha h c o => ?_) (A.pend_same H hg rfl), A.rel H rfl rfl rfl hr hr.τ (fun c => ?_)
    (fun a ha h c o => by rw [he]; exact hr.sec a ha (sec a h) c o) (fun u c h => ?_) rfl (fun x => by rw [he]; exact hr.priv x)
    rfl rfl hr.decd rfl⟩
  · have q : n ≠ a := fun q => by subst q; exact nomatch (look_self n v s.opened).symm.trans h.2
    show look (t ++ s.ro) _ = none
    rw [ot _ fun z => ?_]
    · exact hg.ks a ha ⟨sec a h.1, (opn_opened q).symm.trans h.2⟩ c o
    · obtain ⟨z1, z2⟩ := Call.key.inj z
      exact q (hg.inj' H hw.1 ha hw.sec (sec a h.1) on (z2 ▸ o) (vn.trans z1.symm))
  · show _ = look (t ++ s.ro) _
    rw [ot (.pub c) (fun z => by cases z), hr.pub]
  · show _ = look (t ++ s.ro) _
    by_cases q : Call.key u c = .key v (.stream th i w)
    · rw [q, ← st, ← vn]; exact hr.sec n hw.1 hw.sec _ on
    · rw [ot _ q]
      refine hr.out u c fun a ha sa o => ?_
      by_cases z : n = a
      · subst z; rw [vn]; exact fun y => q (by rw [o1 c o, y])
      · exact h a ha ⟨sa.1, sa.2.1, by rw [opn_opened z]; exact sa.2.2⟩ o
end one

section
variable {α : Type} {F : RS K → Rat} (hF : Fn F) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
include hF hΨ hB
theorem U_unlock (H : Inv s g) {th i w ids l} (hw : Wait s (.vk th i w ids l)) (hk : ∀ x ∈ ids.zip l, s.Known th i w x)
    (f : ISt K → KP K α) (IH : ∀ s', Ext s g s' g 0 → s'.priv = s.priv → (∀ a, Wait s' a ↔ Wait s a ∧ a ≠ .vk th i w ids l) →
      U s' g k F ≤ IV nk cm (f s') k Ψ + B) : U s g k F ≤ IV nk cm (s.unlock g.cd (.vk th i w ids l) f) k Ψ + B := by
  simp only [ISt.unlock]
  refine U_exposeAll hF Ψ hΨ hB _ H (fun a ha => ?_) _ fun s1 e m hb => ?_
  · obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    exact (H.pend x (List.mem_filter.1 hx).1).2.2.1 a ha
  have w1 : ∀ {a}, Wait s1 a ↔ Wait s a := wait_congr e.names m.still.sums
  have ho : Opened s1 (sumOf ((ids.zip l).map (s.tagOf th i w))) (.vk th i w ids l) :=
    Opened.mono (s := s) ⟨hk, rfl⟩ e.priv
  generalize sumOf ((ids.zip l).map (s.tagOf th i w)) = v at ho ⊢
  cases h0 : look s1.ro (.key v (.stream th i w)) with
  | some b =>
    refine Rat.le_trans (un_zero fun G hg => ?_) (Rat.add_nonneg (IV_nn _ _ hΨ) hB)
    have := hg.ks _ (w1.2 hw).1 (w1.2 hw).hid (.stream th i w) rfl
    rw [opn_val e.inv (w1.2 hw) ho, h0] at this; cases this
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    have hb' : ∀ x, s1.oldest (.vk th i w ids l) = some x → ∀ a ∈ x.hs, (s1.bytes a).isSome := fun x hx a ha =>
      hb a (List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨m.still.pend ▸ (oldest_mem hx).1, decide_eq_true (oldest_mem hx).2⟩, ha⟩)
    have X := opn_ext e.inv (w1.2 hw) ho ((s1.oldest (.vk th i w ids l)).map fun x => ISt.streamOf (g.cd.plain x.m (s1.vals x.hs)) x.z) h0
    rw [Option.map_map] at X
    refine Rat.le_trans (U_le (fun _ => Vg_nonneg hF.nn) fun G hg r hr => ?_)
      (IH _ (e.trans X) m.priv fun a => opn_wait.trans (and_congr_left' w1))
    have := opn_step e.inv (w1.2 hw) ho hb' h0 hg hr
    exact Vg_ge hF this.1 this.2
theorem unlock_list (f : ISt K → KP K α) (L : List (KN K)) : ∀ (s : ISt K), Inv s g → L.Nodup →
      (∀ n ∈ L, ∃ th i w ids l, n = .vk th i w ids l ∧ Wait s n ∧ ∀ x ∈ ids.zip l, s.Known th i w x) →
      (∀ th i w ids l, Wait s (.vk th i w ids l) → .vk th i w ids l ∉ L → ∃ x ∈ ids.zip l, ¬ s.Known th i w x) →
      (∀ s', Ext s g s' g 0 → Calm s' → s'.priv = s.priv → U s' g k F ≤ IV nk cm (f s') k Ψ + B) →
      U s g k F ≤ IV nk cm (ISt.unlockAll g.cd L s f) k Ψ + B := by
  induction L with
  | nil => intro s H _ _ h IH; exact IH s (Ext.rfl' H 0) (fun th i w ids l hw => h th i w ids l hw (by simp)) rfl
  | cons n L ih =>
    intro s H hn hL h IH
    obtain ⟨th, i, w, ids, l, rfl, hw, hk⟩ := hL n List.mem_cons_self
    rw [List.nodup_cons] at hn
    refine U_unlock hF Ψ hΨ hB H hw hk _ fun s1 X p wt => ?_
    have kn : ∀ t j u x, s1.Known t j u x ↔ s.Known t j u x := fun _ _ _ _ => by unfold ISt.Known; rw [p]
    refine ih s1 X.inv hn.2 (fun a ha => ?_) (fun t j u d m hm q => ?_) fun s' X' c' p' => IH s' (X.trans X') c' (p'.trans p)
    · obtain ⟨t, j, u, d, m, rfl, a1, a2⟩ := hL a (List.mem_cons_of_mem _ ha)
      exact ⟨t, j, u, d, m, rfl, (wt _).2 ⟨a1, fun e => hn.1 (e ▸ ha)⟩, fun x hx => (kn ..).2 (a2 x hx)⟩
    · have := (wt _).1 hm
      obtain ⟨x, hx, z⟩ := h t j u d m this.1 fun z => (List.mem_cons.1 z).elim this.2 q
      exact ⟨x, hx, fun y => z ((kn ..).1 y)⟩
theorem un_all (H : Inv s g) (f : ISt K → KP K α)
    (IH : ∀ s', Ext s g s' g 0 → Calm s' → s'.priv = s.priv → U s' g k F ≤ IV nk cm (f s') k Ψ + B) :
    U s g k F ≤ IV nk cm (ISt.unlockAll g.cd s.due s f) k Ψ + B := by
  refine unlock_list hF Ψ hΨ hB f _ s H (un_nodup _ _ (Nat.le_refl _)) (fun n hn => ?_) (fun th i w ids l hw q => ?_) IH
  · obtain ⟨a, b⟩ := List.mem_filter.1 (List.mem_eraseDups.1 hn)
    cases n <;> have b := of_decide_eq_true b <;> first | exact b.elim | exact ⟨_, _, _, _, _, rfl, ⟨a, trivial, b.1⟩, b.2⟩
  · apply Classical.byContradiction; intro z
    exact q (List.mem_eraseDups.2 (List.mem_filter.2 ⟨hw.1, decide_eq_true
      ⟨hw.2.2, fun x hx => Classical.byContradiction fun y => z ⟨x, hx, y⟩⟩⟩))
end

end E2E.SB
