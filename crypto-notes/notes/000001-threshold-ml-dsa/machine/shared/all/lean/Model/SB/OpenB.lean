import Model.SB.OpenA
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

theorem nodup_rev_o {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := h.perm (List.reverse_perm l).symm
noncomputable def clsO (s : ISt K) (r : KN K) (y : Bytes) : List (KN K × Bytes) :=
  (r, y) :: (s.link.filter (·.2.1 = r)).map fun e => (e.1, xorB y e.2.2)
noncomputable def opnO (s : ISt K) (r : KN K) (y : Bytes) : ISt K := { s with opened := (clsO s r y).reverse ++ s.opened }

section
variable (H : Inv s g) {a : KN K} {c : KCall K} (hn : .der a c ∈ s.names) (hk : isKey (.der a c)) (hl : look s.link (.der a c) = none)
  (ho : look s.opened (.der a c) = none) {y : Bytes} (hy : IsB 64 y)
include H hl
theorem clsO_nodup (y : Bytes) : ((clsO s (.der a c) y).map (·.1)).Nodup := by
  have e : (clsO s (.der a c) y).map (·.1) = .der a c :: (s.link.filter (·.2.1 = .der a c)).map (·.1) := by
    simp only [clsO, List.map_cons, List.map_map]; rfl
  have sub : ((s.link.filter (·.2.1 = .der a c)).map (·.1)).Sublist (s.link.map (·.1)) := List.filter_sublist.map _
  rw [e]; exact List.nodup_cons.2 ⟨fun m => not_mem_keys hl (sub.subset m), H.lnodup.sublist sub⟩
theorem opnO_in {x : KN K × Bytes} (hx : x ∈ clsO s (.der a c) y) : look (opnO s (.der a c) y).opened x.1 = some x.2 := by
  show look (_ ++ _) _ = _
  rw [look_append, look_nodup (by rw [List.map_reverse]; exact nodup_rev_o (clsO_nodup H hl y)) (List.mem_reverse.2 hx)]; rfl
omit H hl in
theorem opnO_out {m : KN K} (hm : ∀ v, (m, v) ∉ clsO s (.der a c) y) : look (opnO s (.der a c) y).opened m = look s.opened m := by
  show look (_ ++ _) _ = _
  rw [look_append, look_none fun v h => hm v (List.mem_reverse.1 h)]; rfl
omit H hl in
theorem clsO_link {e : KN K × KN K × Bytes} (he : e ∈ s.link) (q : e.2.1 = .der a c) : (e.1, xorB y e.2.2) ∈ clsO s (.der a c) y :=
  List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true q⟩, rfl⟩)
omit H hl in
theorem clsO_cases {x : KN K × Bytes} (hx : x ∈ clsO s (.der a c) y) :
    x = (.der a c, y) ∨ ∃ e ∈ s.link, e.2.1 = .der a c ∧ x = (e.1, xorB y e.2.2) :=
  (List.mem_cons.1 hx).imp id fun h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact ⟨e, (List.mem_filter.1 he).1, of_decide_eq_true (List.mem_filter.1 he).2, rfl⟩
include hn hk ho hy
theorem clsO_mem {x : KN K × Bytes} (hx : x ∈ clsO s (.der a c) y) : x.1 ∈ s.names ∧ isKey x.1 ∧ look s.opened x.1 = none ∧ IsB 64 x.2 ∧
    ∀ G, sval s (tw G (a, some c) y) x.1 = x.2 := by
  rcases clsO_cases hx with rfl | ⟨e, he, q, rfl⟩
  · refine ⟨hn, hk, ho, hy, fun G => ?_⟩
    rw [sval_key (key_not_val hk), ho, hl]; exact raw_tw_self G hy
  · have l := H.link e he
    have o : look s.opened e.1 = none := l.2.2.2.2.2.2.2 (q ▸ ho)
    refine ⟨l.1, l.2.2.1, o, hy.xor l.2.2.2.2.1, fun G => ?_⟩
    rw [sval_key (key_not_val l.2.2.1), o, look_nodup H.lnodup he]
    show xorB (raw _ e.2.1) _ = _
    rw [q, raw_tw_self G hy]
theorem opnO_sval (G : Gv K) (m : KN K) (hm : K64 m) : sval (opnO s (.der a c) y) G m = sval s (tw G (a, some c) y) m := by
  rcases hm with v | v
  · obtain ⟨_, rfl⟩ := val_cases v; rfl
  by_cases q : ∃ u, (m, u) ∈ clsO s (.der a c) y
  · obtain ⟨u, q⟩ := q
    rw [(clsO_mem H hn hk hl ho hy q).2.2.2.2 G, sval_key (key_not_val v), opnO_in H hl q]; rfl
  · rw [sval_key (key_not_val v), sval_key (key_not_val v), opnO_out fun u z => q ⟨u, z⟩]
    show (look s.opened m).getD (match look s.link m with | some x => _ | none => _) = _
    cases e : look s.link m with
    | none => rw [raw_tw G y fun z => q ⟨y, z ▸ List.mem_cons_self⟩]
    | some x => dsimp only; rw [raw_tw G y fun z => q ⟨_, clsO_link (look_mem e) z⟩]
theorem opnO_old {m : KN K} {v : Bytes} (h : look s.opened m = some v) : look (opnO s (.der a c) y).opened m = some v := by
  rw [opnO_out fun u z => (by have q := (clsO_mem H hn hk hl ho hy z).2.2.1; rw [h] at q; cases q), h]
theorem opnO_sums (m : KN K) (h : isVk m) : look (opnO s (.der a c) y).opened m = look s.opened m :=
  opnO_out fun _ z => key_not_vk (clsO_mem H hn hk hl ho hy z).2.1 h
theorem opnO_inv : Inv (opnO s (.der a c) y) g := by
  refine ⟨fun n h => (H.wf n h).mono (fun _ z => z) (fun _ z => z) fun _ _ z => z, H.base, H.made, H.uniq, H.encs, H.hid, H.priv,
    fun n v h => ?_, ?_, fun n c' p q r z => ?_, fun e he => ?_, H.lnodup, H.pend, fun th i w _ _ _ _ p q => ?_⟩
  · by_cases q : ∃ u, (n, u) ∈ clsO s (.der a c) y
    · obtain ⟨u, q⟩ := q
      have m := clsO_mem H hn hk hl ho hy q
      have e := opnO_in H hl q
      rw [h] at e; cases e
      obtain ⟨a', c', rfl⟩ := key_cases_o m.2.1
      refine ⟨m.1, ?_⟩
      simp only [Opened, if_neg (key_not_vtag m.2.1)]; exact ⟨m.2.1, m.2.2.2.1⟩
    · rw [opnO_out fun u z => q ⟨u, z⟩] at h
      exact ⟨(H.opened n v h).1, (H.opened n v h).2.mono fun _ _ z => z⟩
  · show (List.map _ (_ ++ _)).Nodup
    rw [List.map_append, List.map_reverse]
    refine List.nodup_append.2 ⟨nodup_rev_o (clsO_nodup H hl y), H.onodup, fun u hu v hv e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hu)
    exact not_mem_keys (clsO_mem H hn hk hl ho hy hx).2.2.1 (e ▸ hv)
  · obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (H.sent n c' p q r)
    rw [opnO_old H hn hk hl ho hy e] at z; cases z
  · have l := H.link e he
    refine ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2.1, l.2.2.2.2.2.1, ?_⟩
    by_cases q : e.2.1 = .der a c
    · have a1 := opnO_in H hl (clsO_link (y := y) he q)
      have a2 := opnO_in (y := y) H hl (x := (.der a c, y)) List.mem_cons_self
      rw [q]; dsimp only at a1 a2; rw [a1, a2]; simp
    · rw [opnO_out fun u z => ?_, opnO_out fun u z => ?_]
      · exact l.2.2.2.2.2.2
      all_goals rcases clsO_cases z with z | ⟨e', he', q', z⟩ <;> have z1 := (Prod.mk.inj z).1
      all_goals first
        | exact q z1
        | exact look_of_mem he' (by rw [← z1]; exact l.2.2.2.2.2.1)
        | exact look_of_mem he (by rw [z1]; exact hl)
        | (have a1 := look_nodup H.lnodup he; rw [z1, look_nodup H.lnodup he'] at a1
           exact q ((congrArg Prod.fst (Option.some.inj a1)).symm.trans q'))
  · exact H.one _ _ _ _ _ _ _ ((wait_congr (s := s) (s' := opnO s (.der a c) y) rfl (opnO_sums H hn hk hl ho hy)).1 p) ((wait_congr (s := s) (s' := opnO s (.der a c) y) rfl (opnO_sums H hn hk hl ho hy)).1 q)
theorem opnO_ext : Ext s g (opnO s (.der a c) y) g 0 :=
  ⟨opnO_inv H hn hk hl ho hy, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => opnO_old H hn hk hl ho hy h, fun G => ⟨_, opnO_sval H hn hk hl ho hy G⟩,
    by show s.ro.length + _ ≤ s.ro.length + (_ ++ s.opened).length + 0; rw [List.length_append]; omega, Nat.le_refl _⟩
theorem opnO_mild : Mild s (opnO s (.der a c) y) := ⟨⟨fun _ _ _ => rfl, opnO_sums H hn hk hl ho hy, rfl⟩, rfl, rfl⟩
theorem opnO_move {G : Gv K} (hg : Good s g (tw G (a, some c) y)) {r : RS K} (hr : Rel s g k (tw G (a, some c) y) r) :
    Good (opnO s (.der a c) y) g G ∧ Rel (opnO s (.der a c) y) g k G r := by
  have A := twist_agree (s' := opnO s (.der a c) y) H hk G y rfl rfl (opnO_sval H hn hk hl ho hy G)
  refine A.1.quiet H rfl rfl rfl rfl rfl rfl rfl (fun n z => ?_) (opnO_sums H hn hk hl ho hy) A.2 hg hr
  cases e : look s.opened n with
  | none => rfl
  | some v => rw [opnO_old H hn hk hl ho hy e] at z; cases z
theorem opnO_reveal {G : Gv K} (hg : Good s g (tw G (a, some c) y)) {α : Type} (f : ISt K → KP K α) :
    ISt.reveal (clsO s (.der a c) y) s f = f (opnO s (.der a c) y) := by
  have m := fun x hx => clsO_mem (x := x) H hn hk hl ho hy hx
  have v : ∀ x ∈ clsO s (.der a c) y, val s g (tw G (a, some c) y) x.1 = x.2 := fun x hx => by
    rw [val_key (.inr (m x hx).2.1), (m x hx).2.2.2.2 G]
  have ne : ∀ x ∈ clsO s (.der a c) y, x.1.opens ≠ none := fun x hx => by
    rcases key_opens_o (m x hx).2.1 with o | o <;> rw [o] <;> nofun
  refine reveal_ok' _ s f (fun x hx c' b e z => ?_) (fun x hx e he z => ?_) ?_
  · have := hg.ks x.1 (m x hx).1 ⟨sec_key (m x hx).2.1, (m x hx).2.2.1⟩ c' (key_owns_o (m x hx).2.1 e)
    rw [v x hx] at this; exact look_of_mem z this
  · have lk := look_nodup H.onodup he
    have o : e.1.opens ≠ none := z.2 ▸ ne x hx
    have e1 := hg.inj e.1 (H.opened _ _ lk).1 x.1 (m x hx).1 (kls_opens_o o).2.2 (key_not_tree (m x hx).2.1) ((kls_opens_o o).1 ▸ o)
      (by rw [(kls_opens_o o).1, (kls_opens_o (ne x hx)).1, z.2])
      (by rw [H.val_bytes ((bytes_of_not_val (kls_opens_o o).2.1).trans lk), v x hx, z.1])
    rw [e1, (m x hx).2.2.1] at lk; cases lk
  · refine List.Pairwise.imp_of_mem (fun {x x'} hx hx' q z => q ?_) (List.pairwise_map.1 (clsO_nodup H hl y))
    exact hg.inj x.1 (m x hx).1 x'.1 (m x' hx').1 (key_not_tree (m x hx).2.1) (key_not_tree (m x' hx').2.1)
      ((kls_opens_o (ne x hx)).1 ▸ ne x hx) (by rw [(kls_opens_o (ne x hx)).1, (kls_opens_o (ne x' hx')).1, z.2])
      (by rw [v x hx, v x' hx', z.1])
end

theorem U_expose' {α : Type} {F : RS K → Rat} (hF : Fn F) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
    (H : Inv s g) {n : KN K} (hn : Carried s n) (f : ISt K → KP K α)
    (IH : ∀ s', Ext s g s' g 0 → Mild s s' → (s'.bytes n).isSome → U s' g k F ≤ IV nk cm (f s') k Ψ + B) :
    U s g k F ≤ IV nk cm (s.expose n f) k Ψ + B := by
  unfold ISt.expose
  by_cases b : (s.bytes n).isSome
  · rw [if_pos b]; exact IH s (Ext.rfl' H 0) (Mild.rfl' s) b
  rw [if_neg b, IV_coin]
  obtain ⟨n1, n2, n3⟩ := hn.hidden_o (Option.not_isSome_iff_eq_none.1 b)
  obtain ⟨r1, r2, r3, r4, _, _, r7⟩ := H.root_o n1 n2 n3
  obtain ⟨a, c, e⟩ := key_cases_o r2
  rw [e] at r1 r2 r3 r4 ⊢
  rw [U_twist (key_slot_o H r1 r2) (fun _ d => bytesOf d) (fun _ d => bytesOf_isB d) (fun _ _ _ => bytesOf_inj) (fun _ _ => rfl)]
  refine E_le_add _ hB fun y _ => ?_
  have hy := bytesOf_isB y
  by_cases q : ∃ G, Good s g (tw G (a, some c) (bytesOf y))
  · obtain ⟨G₀, q⟩ := q
    have := opnO_reveal H r1 r2 r3 r4 hy q f
    unfold clsO at this; rw [this]
    refine Rat.le_trans (E_mono _ fun G => Vg_le (Vg_nonneg hF.nn) fun hg r hr =>
      Vg_ge hF (opnO_move H r1 r2 r3 r4 hy hg hr).1 (opnO_move H r1 r2 r3 r4 hy hg hr).2)
      (IH _ (opnO_ext H r1 r2 r3 r4 hy) (opnO_mild H r1 r2 r3 r4 hy) ?_)
    rw [bytes_of_not_val (key_not_val n2)]
    rcases r7 with z | z
    · rw [z, e, opnO_in H r3 (x := (.der a c, bytesOf y)) List.mem_cons_self]; rfl
    · rw [opnO_in H r3 (clsO_link (y := bytesOf y) z e)]; rfl
  · exact Rat.le_trans (Rat.le_trans (E_mono _ (g := fun _ => 0) fun G => Vg_le Rat.le_refl fun hg => absurd ⟨G, hg⟩ q)
      (le_of_eq' (E_zero _))) (Rat.add_nonneg (IV_nn _ _ hΨ) hB)

end E2E.SB
