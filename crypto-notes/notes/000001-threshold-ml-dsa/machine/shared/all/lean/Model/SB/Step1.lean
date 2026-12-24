import Model.SB.Full
set_option autoImplicit true
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

def cO (γ : Rat) (N : Nat) : Rat := cB N + 2 * (N * γ * w256)
def cost (γ : Rat) (N M : Nat) (q : BQ K) : Rat := q.isCall * cA N M + q.isOwn * cO γ N + q.isCheck * w256
structure Ctx (cd : Codec) (h : BH K) (s : ISt K) (g : Gh K) (k : KS K) (c o N M : Nat) (q : BQ K) (F : BA K → RS K → Rat)
    (X : BA K × (ISt K × KS K) → Rat) (B : Rat) : Prop where
  full : Full cd h s g k c o
  fn : ∀ a, Fn (F a)
  hX : ∀ x, 0 ≤ X x
  hB : 0 ≤ B
  hc : c + q.isCall ≤ N
  ho : o + q.isOwn ≤ M
  fair : Fair cd h q
  ih : ∀ a s' g' k', Full cd ((q, a) :: h) s' g' k' (c + q.isCall) (o + q.isOwn) → U s' g' k' (F a) ≤ X (a, (s', k')) + B
def Goal (cd : Codec) (nk cm : Nat) (s : ISt K) (g : Gh K) (k : KS K) (q : BQ K) (F : BA K → RS K → Rat)
    (X : BA K × (ISt K × KS K) → Rat) (B x : Rat) : Prop :=
  U s g k (fun r => (rstep cd nk cm r q).E fun y => F y.1 y.2) ≤ (istep cd nk cm (s, k) q).E X + B + x

variable {h : BH K} {s : ISt K} {g : Gh K} {k : KS K} {c o N M : Nat} {F : BA K → RS K → Rat}
  {X : BA K × (ISt K × KS K) → Rat} {B : Rat}
theorem Goal.weak {q : BQ K} {x y : Rat} (G : Goal cd nk cm s g k q F X B x) (h : x ≤ y) : Goal cd nk cm s g k q F X B y := by
  unfold Goal at *; grind
theorem own_le (q : BQ K) : q.isOwn ≤ q.isCall := by cases q <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
theorem inv_upd (H : Inv s g) (t dc) : Inv { s with τ := t, decd := dc } g :=
  H.grow rfl rfl rfl rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ h => .inl h) fun _ h => .inl h
theorem keep_upd (s : ISt K) (g : Gh K) (t dc) : Keep s g { s with τ := t, decd := dc } g := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem good_upd {G : Gv K} (H : Inv s g) (hg : Good s g G) (t dc) : Good { s with τ := t, decd := dc } g G :=
  ((keep_upd s g t dc).agree G).good0 H rfl rfl hg rfl rfl fun _ h => h
theorem rel_upd {G : Gv K} {r : RS K} (H : Inv s g) (hr : Rel s g k G r) (t dc) (k' : KS K) :
    Rel { s with τ := t, decd := dc } g k' G ({ r.1 with τ := t, decd := dc }, kemOf s k' G) := by
  have kp := keep_upd s g t dc
  have a := (kp.agree G).rel (r' := ({ r.1 with τ := t, decd := dc }, r.2)) H rfl rfl rfl hr rfl hr.pub
    (fun n h a c o => by rw [kp.ent]; exact hr.sec n h a c o) hr.out rfl (fun x => by rw [kp.ent]; exact hr.priv x) rfl rfl rfl rfl
  exact ⟨a.τ, a.pub, a.sec, a.out, a.names, a.priv, a.encs, a.made, a.decd, rfl⟩
theorem calm_upd (hc : Calm s) (t dc) : Calm { s with τ := t, decd := dc } := hc.still rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
theorem rel_kem {G : Gv K} {r : RS K} (h : Rel s g k G r) (k' : KS K) : Rel s g k' G (r.1, kemOf s k' G) :=
  ⟨h.τ, h.pub, h.sec, h.out, h.names, h.priv, h.encs, h.made, h.decd, rfl⟩
theorem U_made (hF : Fn (K := K) (F := F')) (mm) : U s g k F' ≤ U s g { k with made := mm } F' :=
  U_le (fun _ => Vg_nonneg hF.nn) fun _ hg _ h =>
    Vg_ge hF hg ⟨h.τ, h.pub, h.sec, h.out, h.names, h.priv, h.encs, h.made, h.decd, h.kem⟩
theorem Ctx.bd {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) : Bd s (c + q.isCall) (o + q.isOwn) :=
  C.full.bd.mono (by omega) (by omega) (by have := C.full.bd.oc; have := own_le q; omega)
theorem Ctx.cN {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) : c ≤ N ∧ o ≤ M := ⟨by have := C.hc; omega, by have := C.ho; omega⟩
theorem Ctx.bdx {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) {s' g' d} (e : Ext s g s' g' d) (hd : d ≤ q.isCall) :
    Bd s' (c + q.isCall) (o + q.isOwn) :=
  (C.full.bd.ext e).mono (by omega) (by omega) (by have := C.full.bd.oc; have := own_le q; omega)
theorem Ctx.ext {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) (a : BA K) (hq : makers ((q, a) :: h) = makers h) {s' : ISt K}
    {g' : Gh K} {d : Nat} (e : Ext s g s' g' d) (hd : d ≤ q.isCall) (hc : Calm s') : U s' g' k (F a) ≤ X (a, (s', k)) + B :=
  C.ih a s' g' k (C.full.same hq e.inv hc e.cd (C.bdx e hd) e.names e.made rfl C.full.keys)

theorem step_hash {x} (C : Ctx cd h s g k c o N M (.hash x) F X B) : Goal cd nk cm s g k (.hash x) F X B 0 := by
  unfold Goal; rw [I_def]; simp only [R_hash, boxI, IV_coin, IV_ret]
  have H := C.full.inv
  have h1 := U_bind (s := s) (g := g) (k := k) (F := fun r => (lazy (univ Y) r.1.τ x).E fun y => F (.y y.1) ({ r.1 with τ := y.2 }, r.2))
    (lazy (univ Y) s.τ x) (fun y => { s with τ := y.2 }) (fun _ => g) (fun _ => rfl) (fun _ => k) (fun y => F (.y y.1)) (fun _ => C.fn _)
    fun G hg r hr => ⟨fun y => ({ r.1 with τ := y.2 }, r.2), by rw [hr.τ]; exact Rat.le_refl, fun y _ => ⟨good_upd H hg _ _, by
      have a := rel_upd H hr y.2 s.decd k
      exact ⟨rfl, a.pub, a.sec, a.out, a.names, a.priv, a.encs, a.made, hr.decd, hr.kem⟩⟩⟩
  have b := C.full.bd
  have h2 := E_le_add (lazy (univ Y) s.τ x) (Z := fun y => X (.y y.1, ({ s with τ := y.2 }, k))) C.hB fun y _ =>
    C.ih (.y y.1) { s with τ := y.2 } g k (C.full.same (List.append_nil _) (inv_upd H y.2 s.decd) (calm_upd C.full.calm y.2 s.decd) rfl
      ⟨b.names, b.ro, b.seen, b.oc⟩ rfl rfl rfl C.full.keys)
  rw [Rat.add_zero]; exact Rat.le_trans h1 h2

theorem ext_seen (H : Inv s g) (y : Y) : Ext s g { s with seen := y :: s.seen } g 1 :=
  ⟨H.seen _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun G => ⟨G, fun n _ => congrFun (Keep.sval (g := g) (g' := g) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ G) n⟩, by simp, by simp⟩
theorem calm_seen (hc : Calm s) (l : List Y) : Calm { s with seen := l } := hc.still rfl ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
theorem step_mention {y} (C : Ctx cd h s g k c o N M (.mention y) F X B) : Goal cd nk cm s g k (.mention y) F X B 0 := by
  unfold Goal; rw [I_def]; simp only [R_mention, boxI, IV_ret]
  have h1 := U_seen (s := s) (g := g) (k := k) (C.fn (.bit true)) (y :: s.seen)
  have h2 := C.ext (.bit true) (List.append_nil _) (ext_seen C.full.inv y) (Nat.le_refl _) (calm_seen C.full.calm _)
  rw [Rat.add_zero]; exact Rat.le_trans h1 h2

theorem Ctx.call {q : BQ K} (C : Ctx cd h s g k c o N M q F X B) (h1 : q.isCall = 1) (an : Big → BA K)
    (hq : ∀ b, makers ((q, an b) :: h) = makers h) (cc : Call K) {c' : RS K → Call K}
    (hr : ∀ r r', Same r r' → c' r = c' r') (hc' : ∀ G, Good s g G → ∀ r, Rel s g k G r → c' r = cc) :
    U s g k (acc c' fun b => F (an b)) ≤ IV nk cm (s.call cc fun s b => .ret (an b, s)) k (fun y => X (y.1.1, (y.1.2, y.2))) + B +
      cA N M := by
  have h2 := U_call (nk := nk) (cm := cm) C.full.inv C.full.calm cc hr hc' (F := fun b => F (an b)) (fun _ => C.fn _)
    (fun s b => .ret (an b, s)) (fun y => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) C.hB fun s' b e st _ => by
      rw [IV_ret]; exact C.ext _ (hq b) e (Nat.le_of_eq h1.symm) (C.full.calm.still e.names st)
  exact lemB Rat.le_refl h2 (C.full.bd.call C.cN.1 C.cN.2)
theorem step_ro {cc} (C : Ctx cd h s g k c o N M (.ro cc) F X B) : Goal cd nk cm s g k (.ro cc) F X B (cA N M) := by
  unfold Goal; rw [I_def]; simp only [R_ro, boxI]
  exact C.call rfl .big (fun _ => List.append_nil _) cc (fun _ _ _ => rfl) fun _ _ _ _ => rfl

theorem step_ek {p} (C : Ctx cd h s g k c o N M (.ek p) F X B) : Goal cd nk cm s g k (.ek p) F X B 0 := by
  unfold Goal; rw [I_def]; simp only [R_ek, boxI, IV, Prog.run, E_bind]
  rw [K_ek]; simp only [Prog.run, E_pure]
  have h1 := U_bind (s := s) (g := g) (k := k) (F := fun r => (wk nk r.2 p).E fun y => F (.ek y.2.1) (r.1, y.1))
    (wk nk k p) (fun _ => s) (fun _ => g) (fun _ => rfl) (fun y => y.1) (fun y => F (.ek y.2.1)) (fun _ => C.fn _)
    fun G hg r hr => ⟨fun y => (r.1, kemOf s y.1 G), by rw [hr.kem, wk_kemOf]; exact Rat.le_refl, fun y _ => ⟨hg, rel_kem hr _⟩⟩
  have h2 := E_le_add (wk nk k p) (Z := fun y => X (.ek y.2.1, (s, y.1))) (A := fun y => U s g y.1 (F (.ek y.2.1))) C.hB fun y hy =>
    C.ih _ s g y.1 (C.full.same (List.append_nil _) C.full.inv C.full.calm rfl C.bd rfl rfl (wk_supp C.full.keys hy).1
      (wk_supp C.full.keys hy).2.2)
  rw [Rat.add_zero]; exact Rat.le_trans h1 h2

theorem I_check {a} (cc : KCall K) (n tag) (hv : ¬ isVal (s.name a)) : boxI cd true s (.check a cc n tag) =
    .ret (.bit (match look s.priv (s.name a, cc) with | some x => decide (tag = x.take n) | none => false), s) := by
  simp only [boxI]; cases e : s.name a <;> first | rfl | (rw [e] at hv; exact (hv trivial).elim)
theorem step_check {a cc n tag} (C : Ctx cd h s g k c o N M (.check a cc n tag) F X B) :
    Goal cd nk cm s g k (.check a cc n tag) F X B (cA N M + w256) := by
  unfold Goal; rw [I_def]; simp only [R_check]
  have z1 := cA_nn (N := N) (M := M); have z2 := w256_nn
  have f : kindAt h a = some .pair ∧ 32 ≤ n ∧ n ≤ 64 ∧ cc.kind = some .pair := by
    have := C.fair
    cases cc <;> first | exact this.elim | exact ⟨this.1, by have := this.2; omega, by have := this.2; omega, rfl⟩
  obtain ⟨hk, n1, n2, hs⟩ := f
  have ha := C.full.lt hk
  rcases C.full.shape a _ hk with p | p
  · obtain ⟨v, hv⟩ := val_cases p
    have := C.call (nk := nk) (cm := cm) rfl (fun b => .bit (decide (tag = b.take n))) (fun _ => List.append_nil _) (.key v cc)
      (fun _ _ h => h.key a cc) fun G _ r hr => by rw [val_at_val hr C.full.inv hv]
    simp only [boxI, hv]; exact lemB Rat.le_refl this (by clear this C; ar)
  · rw [I_check cc n tag (pair_not_val p), IV_ret]
    have ow : Owns s (s.name a) cc := (owns_pair p).2 (by cases cc <;> first | rfl | cases hs)
    cases ep : look s.priv (s.name a, cc) with
    | some b =>
      have h1 := U_known (g := g) (k := k) ha (sec_pair p) ow ep (F := fun b => F (.bit (decide (tag = b.take n))))
      have h2 := C.ext (.bit (decide (tag = b.take n))) (List.append_nil _) (Ext.rfl' C.full.inv 0) (Nat.zero_le _) C.full.calm
      exact lem0 h1 h2 (Rat.add_nonneg z1 z2)
    | none =>
      obtain ⟨g', e, h1⟩ := U_miss (k := k) C.full.inv ha p n1 n2 hs ep tag (F := fun b => F (.bit b)) fun _ => C.fn _
      have h2 := C.ext (.bit false) (List.append_nil _) e (Nat.zero_le _) C.full.calm
      exact lemA h1 h2 (by clear h1 h2 C; ar)

theorem step_sum {a b} (C : Ctx cd h s g k c o N M (.sum a b) F X B) : Goal cd nk cm s g k (.sum a b) F X B (cA N M) := by
  unfold Goal; rw [I_def]; simp only [R_sum, boxI, IV_ret]
  have hk : kindAt h a = some .sk := C.fair
  have ha := C.full.lt hk; have hv : isVk (s.name a) := C.full.shape a _ hk
  have keep := fun x => C.ext (.bit x) (List.append_nil _) (Ext.rfl' C.full.inv 0) (Nat.zero_le _) C.full.calm
  cases eb : s.bytes (s.name a) with
  | some v =>
    have h1 : U s g k (fun r => F (.bit (decide (b = jval r.1 a))) r) ≤ U s g k (F (.bit (decide (b = v)))) :=
      U_mono fun G _ r hr => by rw [hr.val_bytes C.full.inv eb]; exact Rat.le_refl
    exact lem0 h1 (keep _) cA_nn
  | none =>
    have h1 := U_sum (k := k) C.full.inv C.full.calm ⟨name_mem ha, hv, eb⟩ b (F := fun x => F (.bit x)) fun _ => C.fn _
    exact lemA h1 (keep false) (Rat.le_trans w384_le w256_cA)

theorem step_seal {a th i w m hs} (C : Ctx cd h s g k c o N M (.seal a th i w m hs) F X B) :
    Goal cd nk cm s g k (.seal a th i w m hs) F X B (cA N M) := by
  unfold Goal; rw [I_def]; simp only [R_seal]
  obtain ⟨⟨l, f1⟩, f2, f3⟩ := C.fair
  have hk : kindAt h a = some .sk := by unfold kindAt; rw [f1]; rfl
  obtain ⟨ids, l', hn⟩ := C.full.vkat a th i w l f1
  have hcd := C.full.cd
  have hl : ∀ x ∈ hs, Carried s (s.name x) := fun x hx => by
    have key : ∀ {n : KN K}, isRun n ∨ isSeed n → isKey n := fun {n} z => by
      cases n <;> first | exact z.imp (·.2) (·.2) | exact z.elim id id
    rcases f2 x hx with q | q
    · exact .inr ⟨name_mem (C.full.lt q), key (.inr (C.full.shape x _ q))⟩
    · exact (C.full.shape x _ q).imp id fun z => ⟨name_mem (C.full.lt q), key (.inl z)⟩
  have h1 := U_seal (k := k) (nk := nk) (cm := cm) C.full.inv C.full.calm (C.full.lt hk) hn m hl (hcd ▸ f3)
    (F := fun x => F (.bytes x)) (fun _ => C.fn _) (fun y => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) C.hB fun s' x e hc =>
      C.ext (.bytes x) (List.append_nil _) e (show 1 ≤ hs.length + 2 by omega) hc
  rw [hcd] at h1
  exact lemB Rat.le_refl h1 (C.full.bd.call C.cN.1 C.cN.2)

theorem shape_eval {cc : KCall K} {kd : HK} {n : KN K} (e : cc.kind = some kd) (hs : Shape kd n) :
    isVal n ∨ (isTree n ∧ ∃ x y, cc = .nonce x y) ∨ (isPair n ∧ vtagCall cc) ∨
      (Sec s n ∧ ¬ isVk n ∧ Owns s n cc ∧ ¬ vtagCall cc ∧ ∀ x y, cc ≠ .nonce x y) := by
  have pr : ∀ {cc : KCall K}, isPair n → ckls cc = some .pair → Sec s n ∧ ¬ isVk n ∧ Owns s n cc := fun p q =>
    ⟨sec_pair p, pair_not_vk p, (owns_pair p).2 q⟩
  have run : ∀ {cc : KCall K}, isRun n → ckls cc = some .run → Sec s n ∧ ¬ isVk n ∧ Owns s n cc := fun p q => by
    cases n <;> first | exact p.elim | skip
    rename_i a c; have := p.2; cases c <;> first | exact this.elim | exact ⟨sec_key (.inl trivial), id, nofun, q.symm⟩
  have seed : ∀ {cc : KCall K}, isSeed n → ckls cc = some .seed → Sec s n ∧ ¬ isVk n ∧ Owns s n cc := fun p q => by
    cases n <;> first | exact p.elim | skip
    rename_i a c; have := p.2; cases c <;> first | exact this.elim | exact ⟨sec_key (.inr trivial), id, nofun, q.symm⟩
  have tag : ∀ {cc : KCall K}, isTag n → ckls cc = some .tag → Sec s n ∧ ¬ isVk n ∧ Owns s n cc := fun p q => by
    cases n <;> first | exact p.elim | skip
    rename_i a c; have := p.2; cases c <;> first | exact this.elim | exact ⟨sec_tag trivial, id, nofun, q.symm⟩
  have fin : ∀ {cc : KCall K}, Sec s n ∧ ¬ isVk n ∧ Owns s n cc → ¬ vtagCall cc → (∀ x y, cc ≠ .nonce x y) →
      isVal n ∨ (isTree n ∧ ∃ x y, cc = .nonce x y) ∨ (isPair n ∧ vtagCall cc) ∨
      (Sec s n ∧ ¬ isVk n ∧ Owns s n cc ∧ ¬ vtagCall cc ∧ ∀ x y, cc ≠ .nonce x y) := fun a b d =>
    .inr (.inr (.inr ⟨a.1, a.2.1, a.2.2, b, d⟩))
  cases cc <;> cases e
  · exact hs.elim .inl fun p => fin (pr p rfl) id nofun
  · exact hs.elim .inl fun p => fin (pr p rfl) id nofun
  · exact hs.elim (fun ⟨_, e, _⟩ => .inl (e ▸ trivial)) fun p => fin (run p rfl) id nofun
  · exact hs.elim (fun ⟨_, e, _⟩ => .inl (e ▸ trivial)) fun p => fin (run p rfl) id nofun
  · exact fin (seed hs rfl) id nofun
  · exact fin (seed hs rfl) id nofun
  · exact fin (seed hs rfl) id nofun
  · exact hs.elim .inl fun p => .inr (.inr (.inl ⟨p, trivial⟩))
  · exact hs.elim .inl fun p => fin (tag p rfl) id nofun
  · exact .inr (.inl ⟨hs, _, _, rfl⟩)
theorem ext_priv {x : Ent K} {b : Big} (H : Inv { s with priv := (x, b) :: s.priv } g) (hp : look s.priv x = none) :
    Ext s g { s with priv := (x, b) :: s.priv } g 0 :=
  ⟨H, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, look_grow hp b, fun _ _ h => h, fun _ _ h => h,
    fun G => ⟨G, fun n _ => by cases n <;> rfl⟩, by simp, by simp⟩
theorem calm_priv (hc : Calm s) {x : Ent K} (hx : ¬ vtagCall x.2) (b : Big) : Calm { s with priv := (x, b) :: s.priv } :=
  hc.still rfl ⟨fun _ _ v => look_ne (fun e => hx (by rw [e]; exact v)) _ _, fun _ _ => rfl, rfl⟩
theorem I_eval {a} {cc : KCall K} (hv : ¬ isVal (s.name a)) : boxI cd true s (.eval a cc) = match cc with
    | .vtag .. => s.send cd (s.name a) cc fun s x => .ret (.big x, s)
    | .nonce .. => (match look s.priv (s.name a, cc) with
      | some x => .ret (.big x, s)
      | none => .coin (unifT Big) fun x => if x.y ∈ s.seen then Prog.fail else
          .ret (.big x, { s with priv := ((s.name a, cc), x) :: s.priv, seen := x.y :: s.seen }))
    | _ => s.under (s.name a) cc fun s x => .ret (.big x, s) := by
  simp only [boxI]
  cases e : s.name a <;> first | (rw [e] at hv; exact (hv trivial).elim) | (cases cc <;> rfl)
theorem ar_s {a b c : Rat} (h1 : 0 ≤ a) (h2 : 0 ≤ b) : c ≤ a + b + c := by grind
theorem seen_le (s : ISt K) : (s.seen.length : Rat) * w512 ≤ cCall s := ar_s w256_nn (cast_nn _ w384_nn)
theorem step_eval {a cc} (C : Ctx cd h s g k c o N M (.eval a cc) F X B) : Goal cd nk cm s g k (.eval a cc) F X B (cA N M) := by
  unfold Goal; rw [I_def]
  obtain ⟨f1, f2⟩ := C.fair
  obtain ⟨kd, hkd⟩ := Option.ne_none_iff_exists'.1 f2
  have ha := C.full.lt (f1.trans hkd)
  have H := C.full.inv; have hB := C.hB; have z1 := cA_nn (N := N) (M := M)
  have racc : ¬ isTree (s.name a) → U s g k (fun r => (rstep cd nk cm r (.eval a cc)).E fun y => F y.1 y.2) ≤
      U s g k (acc (fun r => .key (jval r.1 a) cc) fun x => F (.big x)) := fun t =>
    U_mono fun G _ r hr => le_of_eq' (R_eval_val r _ cc (hr.name_val t))
  rcases shape_eval (s := s) hkd (C.full.shape a _ (f1.trans hkd)) with p | ⟨t, x, y, rfl⟩ | ⟨p, vc⟩ | ⟨p1, p2, p3, p4, p5⟩
  · obtain ⟨v, hv⟩ := val_cases p
    have := C.call (nk := nk) (cm := cm) rfl .big (fun _ => List.append_nil _) (.key v cc) (fun _ _ h => h.key a cc)
      fun G _ r hr => by rw [val_at_val hr H hv]
    simp only [boxI, hv]; exact lemB (racc fun t => tree_not_val t p) this Rat.le_refl
  · rw [I_eval (tree_not_val t)]; dsimp only
    have h0 : U s g k (fun r => (rstep cd nk cm r (.eval a (.nonce x y))).E fun y => F y.1 y.2) ≤ U s g k fun r =>
        (lazy (univ Big) r.1.priv (s.name a, .nonce x y)).E fun x => F (.big x.1) ({ r.1 with priv := x.2 }, r.2) :=
      U_mono fun G _ r hr => le_of_eq' (by rw [R_eval_tree r _ _ (by rw [hr.name_tree t]; exact tree_not_val t), hr.name_tree t])
    have h1 := Rat.le_trans h0 (U_tree (k := k) H t f2 id (F := fun b => F (.big b)) fun _ => C.fn _)
    cases ep : look s.priv (s.name a, .nonce x y) with
    | some b =>
      rw [E_lazy_some ep] at h1; simp only [IV_ret]
      exact lem0 h1 (C.ext (.big b) (List.append_nil _) (Ext.rfl' H 0) (Nat.zero_le _) C.full.calm) z1
    | none =>
      rw [E_lazy_none ep, ← unifT_eq] at h1
      have hI := fun b => H.tree (name_mem ha) t f2 id ep b
      have h2 := abort_le (unifT Big) (fun b => b.y ∈ s.seen)
        (A := fun b => U { s with priv := ((s.name a, .nonce x y), b) :: s.priv } g k (F (.big b)))
        (Z := fun b => X (.big b, ({ s with priv := ((s.name a, .nonce x y), b) :: s.priv, seen := b.y :: s.seen }, k)))
        (B := B) hB (fun _ => U_le_one (C.fn _)) fun b _ => Rat.le_trans (U_seen (C.fn (.big b)) (b.y :: s.seen))
          (C.ext (.big b) (List.append_nil _) ((ext_priv (hI b) ep).trans (ext_seen (hI b) b.y)) (Nat.le_refl _)
            (calm_seen (calm_priv C.full.calm (x := (s.name a, .nonce x y)) id b) _))
      have h3 : P (unifT Big) (fun b => b.y ∈ s.seen) ≤ cA N M := by
        exact Rat.le_trans (P_seen s.seen) (Rat.le_trans (seen_le s) (C.full.bd.call C.cN.1 C.cN.2))
      simp only [IV_coin]
      rw [E_congr (unifT Big) (g := fun b => if b.y ∈ s.seen then 0 else
        X (.big b, ({ s with priv := ((s.name a, .nonce x y), b) :: s.priv, seen := b.y :: s.seen }, k))) fun b => by
          split <;> simp only [IV_fail, IV_ret]]
      exact lemB h1 h2 h3
  · have h1 := U_send (k := k) (nk := nk) (cm := cm) (fun y : (BA K × ISt K) × KS K => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) hB H
      C.full.calm (name_mem ha) p vc (c' := fun r => .key (jval r.1 a) cc) (fun G _ r hr => by rw [hr.val_at (pair_not_tree p)])
      (F := fun b => F (.big b)) (fun _ => C.fn _) (fun s x => .ret (.big x, s)) fun s' b e hc _ => by
        rw [IV_ret]; exact C.ext _ (List.append_nil _) e (Nat.zero_le _) hc
    rw [C.full.cd] at h1; rw [I_eval (pair_not_val p)]
    cases cc <;> first | exact vc.elim | exact lem0 (racc (pair_not_tree p)) h1 z1
  · have h1 := U_under (k := k) (nk := nk) (cm := cm) H (name_mem ha) p1 p2 p3 f2 p4 (c' := fun r => .key (jval r.1 a) cc)
      (fun G _ r hr => by rw [hr.val_at p1.2.1]) (F := fun b => F (.big b)) (fun _ => C.fn _) (fun s x => .ret (.big x, s))
      (fun y : (BA K × ISt K) × KS K => X (y.1.1, (y.1.2, y.2))) (fun _ => C.hX _) hB fun s' b e st => by
        rw [IV_ret]; exact C.ext _ (List.append_nil _) e (Nat.zero_le _) (C.full.calm.still e.names st)
    rw [I_eval p1.1]
    cases cc <;> first | exact (p4 trivial).elim | exact (p5 _ _ rfl).elim | exact lem0 (racc p1.2.1) h1 z1

end E2E.SB
