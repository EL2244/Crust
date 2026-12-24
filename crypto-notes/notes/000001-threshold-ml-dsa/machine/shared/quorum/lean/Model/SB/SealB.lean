import Model.SB.SealA
import Model.SB.Unlock
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

noncomputable def accSeal (cd : Codec) (a : Nat) (th : Y) (i : Id) (w : Wt) (m : Inner) (hs : List Nat) (F : Bytes → RS K → Rat) :
    RS K → Rat :=
  acc (fun r => .key (jval r.1 a) (.stream th i w)) fun z r =>
    F (xorB (cd.plain m (hs.map (jval r.1))) (z.take (cd.plain m (hs.map (jval r.1))).length)) r
theorem fn_seal {cd : Codec} {m : Inner} {hs : List Nat} {F : Bytes → RS K → Rat} (hF : ∀ c, Fn (F c)) (z : Big) :
    Fn fun r : RS K => F (xorB (cd.plain m (hs.map (jval r.1))) (z.take (cd.plain m (hs.map (jval r.1))).length)) r := by
  refine ⟨fun r r' h => ?_, fun r => (hF _).nn _, fun r => (hF _).le _⟩
  have e : hs.map (jval r.1) = hs.map (jval r'.1) := List.map_congr_left fun x _ => h.jval x
  show F _ r = F _ r'
  rw [e]; exact (hF _).resp _ _ h
theorem fn_accSeal {cd : Codec} {a th i w m hs} {F : Bytes → RS K → Rat} (hF : ∀ c, Fn (F c)) : Fn (accSeal cd a th i w m hs F) :=
  Fn.acc (fn_seal hF) fun _ _ h => h.key a _
theorem Carried.ext {s' : ISt K} {g' : Gh K} {d : Nat} {n : KN K} (h : Carried s n) (e : Ext s g s' g' d) : Carried s' n :=
  h.imp id fun z => ⟨e.names ▸ z.1, z.2⟩
theorem seal_read (H : Inv s g) {G : Gv K} {r : RS K} (hr : Rel s g k G r) {a : Nat} {th i w ids l} (hn : s.name a = .vk th i w ids l)
    (hw : Wait s (s.name a)) {e₀ : Pend K} (h0 : s.oldest (s.name a) = some e₀) (m : Inner) {hs : List Nat}
    (hl : ∀ x ∈ hs, Carried s (s.name x)) (F : Bytes → RS K → Rat) :
    accSeal g.cd a th i w m hs F r = F (cipher s g G e₀ m (hs.map s.name)) r := by
  unfold accSeal
  rw [acc_some ((hr.stream H hn hw).trans (by rw [h0]; rfl)), hr.jvals hl]; rfl
theorem seal_more (H : Inv s g) {a : Nat} {th i w ids l} (hn : s.name a = .vk th i w ids l) (hw : Wait s (s.name a)) {e₀ : Pend K}
    (h0 : s.oldest (s.name a) = some e₀) (m : Inner) {hs : List Nat} (hl : ∀ x ∈ hs, Carried s (s.name x)) {F : Bytes → RS K → Rat}
    (hF : ∀ c, Fn (F c)) (z : Big) (c : Bytes) (hc : ∀ G, Good s g G → c = cipher s g G e₀ m (hs.map s.name)) :
    U s g k (accSeal g.cd a th i w m hs F) ≤ U (addP s ⟨s.name a, m, hs.map s.name, z, c⟩) g k (F c) :=
  U_le (fun _ => Vg_nonneg (hF c).nn) fun G hg r hr => by
    have := step_old (e := ⟨s.name a, m, hs.map s.name, z, c⟩) H hg hr h0 (hc G hg)
    rw [seal_read H hr hn hw h0 m hl, ← hc G hg]; exact Vg_ge (hF c) this.1 this.2
theorem seal_first (H : Inv s g) {a : Nat} {th i w ids l} (hn : s.name a = .vk th i w ids l) (hw : Wait s (s.name a))
    (h0 : s.oldest (s.name a) = none) (m : Inner) {hs : List Nat} (hl : ∀ x ∈ hs, Carried s (s.name x))
    (hlen : 64 + 64 * hs.length + (g.cd.enc m).length ≤ 2 ^ 25) {F : Bytes → RS K → Rat} (hF : ∀ c, Fn (F c)) :
    U s g k (accSeal g.cd a th i w m hs F) ≤ (unifT Big).E fun z =>
      U (addP s ⟨s.name a, m, hs.map s.name, z, z.take (64 + 64 * (hs.map s.name).length + (g.cd.enc m).length)⟩) g k
        (F (z.take (64 + 64 * (hs.map s.name).length + (g.cd.enc m).length))) := by
  refine U_bind (unifT Big) _ (fun _ => g) (fun _ => rfl) (fun _ => k) _ (fun _ => hF _) fun G hg r hr => ?_
  have pb := plain_isB g.cd m (l := (hs.map s.name).map (sval s G)) fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact H.carried_isB (hl y hy)
  rw [List.length_map] at pb
  have xs := xor_stream pb (by rw [List.length_map]; exact hlen)
  refine ⟨fun z => setRo r ((.key (val s g G (s.name a)) (.stream th i w),
    ISt.streamOf (g.cd.plain m ((hs.map s.name).map (sval s G))) z) :: r.1.ro), le_of_eq' ?_, fun z _ =>
      step_new (e := ⟨s.name a, m, hs.map s.name, z, _⟩) H hg hr hn hw h0 (xs z).symm⟩
  unfold accSeal
  rw [acc_none ((hr.stream H hn hw).trans (by rw [h0]; rfl)), hr.val_at (vk_not_tree hw.2.1),
    ← PF.unifT_inj (ISt.streamOf (g.cd.plain m ((hs.map s.name).map (sval s G)))) (stream_inj pb.2)]
  refine E_congr _ fun z => ?_
  show F (xorB (g.cd.plain m (hs.map (jval r.1))) (Big.take _ (g.cd.plain m (hs.map (jval r.1))).length)) _ = _
  rw [hr.jvals hl, xs]
theorem cCall_nn (s : ISt K) : 0 ≤ cCall s :=
  Rat.add_nonneg (Rat.add_nonneg w256_nn (cast_nn _ w384_nn)) (cast_nn _ w512_nn)
theorem cCall_ext {s' : ISt K} {g' : Gh K} (e : Ext s g s' g' 0) : cCall s' ≤ cCall s := by
  unfold cCall; rw [e.names]; exact Rat.add_le_add_left.2 (cast_le e.seen w512_nn)
theorem ar_seal {a b c x y : Rat} (h : a ≤ b + c + x) (h' : x ≤ y) : a ≤ b + (c + y) := by grind
theorem ar_seal0 {a b c y : Rat} (h : a ≤ b + c) (h' : 0 ≤ y) : a ≤ b + c + y := by grind

theorem seal_all (H : Inv s g) (hc : Calm s) {a : Nat} (ha : a < s.names.length) {th i w ids l} (hn : s.name a = .vk th i w ids l)
    (m : Inner) {hs : List Nat} (hl : ∀ x ∈ hs, Carried s (s.name x)) (hlen : 64 + 64 * hs.length + (g.cd.enc m).length ≤ 2 ^ 25)
    {F : Bytes → RS K → Rat} (hF : ∀ c, Fn (F c)) (Ψ : (BA K × ISt K) × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
    (IH : ∀ s' c, Ext s g s' g 1 → Calm s' → U s' g k (F c) ≤ Ψ ((.bytes c, s'), k) + B) :
    U s g k (accSeal g.cd a th i w m hs F) ≤ IV nk cm (boxI g.cd true s (.seal a th i w m hs)) k Ψ + B + cCall s := by
  have hv : isVk (s.name a) := by rw [hn]; trivial
  have z0 := cCall_nn s
  have hA : Fn (accSeal g.cd a th i w m hs F) := fn_accSeal hF
  have hl' : ∀ x ∈ hs.map s.name, Carried s x := fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hl y hy
  have nm : ∀ {s' : ISt K}, Ext s g s' g 0 → hs.map s'.name = hs.map s.name ∧ ∀ x ∈ hs, Carried s' (s'.name x) := fun e =>
    ⟨List.map_congr_left fun x _ => e.name x, fun x hx => by rw [e.name]; exact (hl x hx).ext e⟩
  simp only [boxI]
  cases eb : s.bytes (s.name a) with
  | some v =>
    dsimp only
    rw [Rat.add_assoc]
    refine U_exposeAll hA Ψ hΨ (Rat.add_nonneg hB z0) _ H hl' _ fun s1 e1 m1 b1 => ?_
    have eb1 : s1.bytes (s1.name a) = some v := by rw [e1.name]; exact e1.bytes eb
    have c1 := hc.still e1.names m1.still
    refine ar_seal (U_call e1.inv c1 (.key v (.stream th i w)) (fun _ _ h => h.key a _)
      (fun G _ r hr => by rw [hr.val_at (by rw [e1.name]; exact vk_not_tree hv), e1.inv.val_bytes eb1]) (fn_seal hF) _ Ψ hΨ hB
      fun s2 z e2 st _ => ?_) (cCall_ext e1)
    have e3 := e1.trans e2
    rw [IV_ret]
    refine Rat.le_trans (U_mono fun G _ r hr => le_of_eq' ?_) (IH s2 _ e3 (c1.still e2.names st))
    rw [hr.jvals fun x hx => by rw [e3.name]; exact (hl x hx).ext e3, vals_eq (s := s2) (fun x hx => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (b1 x hx); rw [e2.bytes hu]; rfl) G,
      show hs.map s2.name = hs.map s.name from List.map_congr_left fun x _ => e3.name x]
  | none =>
    have hw : Wait s (s.name a) := ⟨name_mem ha, hv, eb⟩
    have wt : ∀ {s' : ISt K}, Ext s g s' g 0 → Mild s s' → Wait s' (s'.name a) := fun e m1 => by
      rw [e.name]; exact (wait_congr e.names m1.still.sums).2 hw
    have fin : ∀ {s' : ISt K} (e : Ext s g s' g 0) (m1 : Mild s s') {e₀ : Pend K} (h0 : s.oldest (s.name a) = some e₀) (c : Bytes),
        (∀ G, Good s' g G → c = cipher s' g G e₀ m (hs.map s.name)) → U s' g k (accSeal g.cd a th i w m hs F) ≤
          Ψ ((.bytes c, addP s' ⟨s.name a, m, hs.map s.name, e₀.z, c⟩), k) + B := fun {s'} e m1 e₀ h0 c q => by
      have h1 := seal_more (k := k) e.inv ((e.name a).trans hn) (wt e m1) (by rw [oldest_congr m1.still.pend, e.name]; exact h0) m
        (nm e).2 hF e₀.z c (by rw [(nm e).1]; exact q)
      rw [(nm e).1, e.name] at h1
      exact Rat.le_trans h1 (IH _ c ((e.trans (ext_addP e.inv (e.names ▸ hw.1) hv (fun x hx => (hl' x hx).ext e)
        (by rw [List.length_map]; exact hlen))).weak (by omega)) (calm_addP (hc.still e.names m1.still) _))
    cases ef : s.pend.find? fun e => e.sk = s.name a ∧ e.m = m ∧ e.hs = hs.map s.name with
    | some e =>
      have p := List.find?_some ef; simp only [decide_eq_true_eq] at p
      have he := List.mem_of_find?_eq_some ef
      obtain ⟨e₀, h0⟩ := Option.ne_none_iff_exists'.1 (oldest_of_mem he)
      have h1 : U s g k (accSeal g.cd a th i w m hs F) ≤ U s g k (F e.c) := U_mono fun G hg r hr => le_of_eq' (by
        rw [seal_read H hr hn hw (p.1 ▸ h0) m hl, hg.pend e he e₀ h0, p.2.1, p.2.2])
      have h2 := IH s e.c (Ext.rfl' H 1) hc
      cases s.oldest (s.name a) <;> (dsimp only; rw [IV_ret]; exact ar_seal0 (Rat.le_trans h1 h2) z0)
    | none =>
      cases h0 : s.oldest (s.name a) with
      | none =>
        dsimp only
        rw [IV_coin]; simp only [IV_ret]
        refine ar_seal0 (Rat.le_trans (seal_first H hn hw h0 m hl hlen hF) (E_le_add _ hB fun z _ => ?_)) z0
        exact IH _ _ ((ext_addP H hw.1 hv hl' (by rw [List.length_map]; exact hlen)).weak (by omega)) (calm_addP hc _)
      | some e =>
        dsimp only
        have pe := oldest_mem h0; have ce := (H.pend e pe.1).2.2.1
        refine ar_seal0 ?_ z0
        split
        · rename_i q
          refine U_tieAll hA Ψ hΨ hB _ H (fun x hx => ⟨ce _ (List.of_mem_zip hx).1, hl' _ (List.of_mem_zip hx).2⟩) _
            fun s1 ds e1 m1 t => ?_
          rw [IV_ret]
          refine fin e1 m1 h0 _ fun G hg => ?_
          have := hg.pend e (m1.still.pend ▸ pe.1) e (by rw [oldest_congr m1.still.pend, pe.2]; exact h0)
          rw [this, ← q.1]
          exact cipher_tied e1.inv (fun x hx => (ce x hx).ext e1) (fun x hx => (hl' x hx).ext e1) q.2 t G
        · refine U_exposeAll hA Ψ hΨ hB _ H (fun x hx => (List.mem_append.1 hx).elim (ce x) (hl' x)) _ fun s1 e1 m1 b1 => ?_
          rw [IV_ret]
          refine fin e1 m1 h0 _ fun G _ => ?_
          rw [vals_eq (fun x hx => b1 x (List.mem_append_left _ hx)) G, vals_eq (fun x hx => b1 x (List.mem_append_right _ hx)) G]
          rfl

end E2E.SB
