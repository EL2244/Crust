import Model.SB.OpenB
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s s' : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

noncomputable def lnk (s : ISt K) (a b : KN K) (d : Bytes) : ISt K :=
  { s with link := (b, (s.root a).1, xorB (s.root a).2 d) :: s.link }

section
variable (H : Inv s g) {a : KN K} (ha : a ∈ s.names) (ka : isKey a) (oa : look s.opened a = none) {n : KN K} {c : KCall K}
  (hb : .der n c ∈ s.names) (kb : isKey (.der n c)) (ob : look s.opened (.der n c) = none) (ne : a ≠ .der n c)
  (lb : look s.link (.der n c) = none) (rb : ∀ e ∈ s.link, e.2.1 ≠ .der n c) {d : Bytes} (hd : IsB 64 d)
omit ha oa hb kb ob lb hd in
include H rb in
theorem sval_free_o (G : Gv K) (z : Big) {m : KN K} (hm : K64 m) (q : m ≠ .der n c) : sval s (sA G (n, some c) z) m = sval s G m := by
  have _ := H
  rcases hm with v | v
  · obtain ⟨_, rfl⟩ := val_cases v; rfl
  rw [sval_key (key_not_val v), sval_key (key_not_val v), raw_sA_o G z q]
  cases e : look s.link m with
  | none => rfl
  | some x => dsimp only; rw [raw_sA_o G z (rb _ (look_mem e))]
include H ha ka oa ne rb
theorem root_ne_o : (s.root a).1 ≠ .der n c := fun z => by
  rcases (H.root_o ha ka oa).2.2.2.2.2.2 with q | q
  · exact ne (q.trans z)
  · exact rb _ q z
include hb kb ob lb hd
theorem lnk_sval (G : Gv K) (m : KN K) (hm : K64 m) :
    sval (lnk s a (.der n c) d) G m = sval s (tw G (n, some c) (xorB (sval s G a) d)) m := by
  by_cases q : m = .der n c
  · subst q
    have e : look (lnk s a (.der n c) d).link (.der n c) = some ((s.root a).1, xorB (s.root a).2 d) := look_self ..
    rw [sval_key (key_not_val kb), sval_key (key_not_val kb), e, show (lnk s a (.der n c) d).opened = s.opened from rfl, ob, lb]
    simp only [Option.getD_none]
    rw [raw_tw_self G ((H.sval_isB ka).xor hd), (H.root_o ha ka oa).2.2.2.2.2.1 G, xorB_assoc_o]
  · unfold tw; rw [sval_free_o H rb G _ hm q]
    rcases hm with v | v
    · obtain ⟨_, rfl⟩ := val_cases v; rfl
    · rw [sval_key (key_not_val v), sval_key (key_not_val v),
        show look (lnk s a (.der n c) d).link m = look s.link m from look_ne (Ne.symm q) _ _]; rfl
theorem lnk_inv : Inv (lnk s a (.der n c) d) g := by
  have r := H.root_o ha ka oa
  refine ⟨fun n h => (H.wf n h).mono (fun _ z => z) (fun _ z => z) fun _ _ z => z, H.base, H.made, H.uniq, H.encs, H.hid, H.priv,
    fun n v h => ⟨(H.opened n v h).1, (H.opened n v h).2.mono fun _ _ z => z⟩, H.onodup, H.sent, fun e he => ?_,
    List.nodup_cons.2 ⟨not_mem_keys lb, H.lnodup⟩, H.pend, H.one⟩
  rcases List.mem_cons.1 he with rfl | he
  · exact ⟨hb, r.1, kb, r.2.1, r.2.2.2.2.1.xor hd, (look_ne (root_ne_o H ha ka oa ne rb).symm _ _).trans r.2.2.1,
      iff_of_true ob r.2.2.2.1⟩
  · have l := H.link e he
    exact ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2.1, (look_ne (rb e he).symm _ _).trans l.2.2.2.2.2.1, l.2.2.2.2.2.2⟩
theorem lnk_ext : Ext s g (lnk s a (.der n c) d) g 0 :=
  ⟨lnk_inv H ha ka oa hb kb ob ne lb rb hd, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun G => ⟨_, lnk_sval H ha ka oa hb kb ob ne lb rb hd G⟩, Nat.le_refl _, Nat.le_refl _⟩
theorem lnk_tied : Tied (lnk s a (.der n c) d) a (.der n c) d := ⟨hd, fun G => by
  rw [lnk_sval H ha ka oa hb kb ob ne lb rb hd G _ (.inr kb), lnk_sval H ha ka oa hb kb ob ne lb rb hd G _ (.inr ka),
    sval_key (key_not_val kb), ob, lb]
  simp only [Option.getD_none]
  rw [raw_tw_self G ((H.sval_isB ka).xor hd)]
  unfold tw; rw [sval_free_o H rb G _ (.inr ka) ne]⟩
theorem lnk_move {G : Gv K} (hg : Good s g (tw G (n, some c) (xorB (sval s G a) d))) {r : RS K}
    (hr : Rel s g k (tw G (n, some c) (xorB (sval s G a) d)) r) : Good (lnk s a (.der n c) d) g G ∧ Rel (lnk s a (.der n c) d) g k G r := by
  have A := twist_agree (s' := lnk s a (.der n c) d) H kb G _ rfl rfl (lnk_sval H ha ka oa hb kb ob ne lb rb hd G)
  exact A.1.quiet H rfl rfl rfl rfl rfl rfl rfl (fun _ z => z) (fun _ _ => rfl) A.2 hg hr
end

theorem U_tie' {α : Type} {F : RS K → Rat} (hF : Fn F) (Ψ : α × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
    (H : Inv s g) {a b : KN K} (ha : Carried s a) (hb : Carried s b) (f : ISt K → Bytes → KP K α)
    (IH : ∀ s' d, Ext s g s' g 0 → Mild s s' → Tied s' a b d → U s' g k F ≤ IV nk cm (f s' d) k Ψ + B) :
    U s g k F ≤ IV nk cm (s.tie a b f) k Ψ + B := by
  unfold ISt.tie
  by_cases e : a = b
  · rw [if_pos e]; subst e
    exact IH s _ (Ext.rfl' H 0) (Mild.rfl' s) ⟨zeros_isB, fun G => (xorB_zeros_o (H.carried_isB ha).1).symm⟩
  rw [if_neg e]
  split
  · rename_i q
    obtain ⟨a1, a2, a3⟩ := ha.hidden_o q.1
    obtain ⟨b1, b2, b3⟩ := hb.hidden_o q.2.1
    obtain ⟨n, c, rfl⟩ := key_cases_o b2
    rw [IV_coin, U_twist (key_slot_o H b1 b2) (fun G d => xorB (sval s G a) (bytesOf d)) (fun _ d => (H.sval_isB a2).xor (bytesOf_isB d))
      (fun G d d' z => bytesOf_inj (xorB_cancel (b := sval s G a) (by rw [bytesOf_length, (H.sval_isB a2).1])
        (by rw [bytesOf_length, (H.sval_isB a2).1]) (by rw [xorB_comm, z, xorB_comm])))
      fun G z => by rw [sval_free_o H q.2.2.2 G z (.inr a2) e]]
    refine E_le_add _ hB fun d _ => ?_
    have hd := bytesOf_isB d
    exact Rat.le_trans (E_mono _ fun G => Vg_le (Vg_nonneg hF.nn) fun hg r hr =>
      Vg_ge hF (lnk_move H a1 a2 a3 b1 b2 b3 e q.2.2.1 q.2.2.2 hd hg hr).1 (lnk_move H a1 a2 a3 b1 b2 b3 e q.2.2.1 q.2.2.2 hd hg hr).2)
      (IH (lnk s a (.der n c) (bytesOf d)) _ (lnk_ext H a1 a2 a3 b1 b2 b3 e q.2.2.1 q.2.2.2 hd) ⟨⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩, rfl, rfl⟩
        (lnk_tied H a1 a2 a3 b1 b2 b3 e q.2.2.1 q.2.2.2 hd))
  · refine U_expose' hF Ψ hΨ hB H ha _ fun s1 e1 m1 p1 => U_expose' hF Ψ hΨ hB e1.inv (hb.more_o e1) _ fun s2 e2 m2 p2 => ?_
    obtain ⟨u, p1⟩ := Option.isSome_iff_exists.1 p1
    obtain ⟨v, p2⟩ := Option.isSome_iff_exists.1 p2
    have p3 := e2.bytes p1
    have e3 := e1.trans e2
    have G₀ : Gv K := fun _ => Classical.ofNonempty
    have hu : IsB 64 u := sval_opened (G := G₀) p3 ▸ e2.inv.carried_isB (ha.more_o e3)
    have hv : IsB 64 v := sval_opened (G := G₀) p2 ▸ e2.inv.carried_isB (hb.more_o e3)
    rw [p2, p3]
    exact IH s2 _ e3 (m1.trans m2) ⟨hu.xor hv, fun G => by
      rw [sval_opened p2, sval_opened p3]; exact (xorB_back_o (hu.1.trans hv.1.symm)).symm⟩

end E2E.SB
