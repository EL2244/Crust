import Model.S2.SpCountA
import Model.S2.SpDefs
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO E2E.QM E2E.PG
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1} {α β : Type}

inductive CQ (K : Kem1) | cmd (c : Cmd) | rdG (c : Call K) | rdS (i : IX K)
inductive OA | ans (a : Ans) | big (b : Big)
abbrev Sup (K : Kem1) := (Call K → IX K) × (Call K → Big → Big → Big)
abbrev CP (K : Kem1) := Prog (CQ K) OA
abbrev OT (R : Reg' K) := QP R.toReg (CQ K ⊕ Sup K) OA
noncomputable def b0 : Big := Classical.ofNonempty
def k0 : GK K := (.val [], .wide)

section
variable (g : Call K → Big) (g₂ : IX K → Big)
def fixP : CP K α → Prog Cmd Ans α
  | .ret x => .ret x
  | .ask q k => match q with
    | .cmd c => .ask c fun a => fixP (k (.ans a))
    | .rdG c => fixP (k (.big (g c)))
    | .rdS i => fixP (k (.big (g₂ i)))
  | .coin d k => .coin d fun b => fixP (k b)
noncomputable def fix {R : Reg' K} : OT R α → QP R.toReg Cmd Ans α
  | .ret x => .ret x
  | .ask q k => match q with
    | .inl (.cmd c) => .ask c fun a => fix (k (.ans a))
    | .inl (.rdG c) => fix (k (.big (g c)))
    | .inl (.rdS i) => fix (k (.big (g₂ i)))
    | .inr S => .meas (R.snd.perm fun c => S.2 c (g c) (g₂ (S.1 c))).toFst fun _ => fix (k (.big b0))
  | .coin d k => .coin d fun b => fix (k b)
  | .meas I k => .meas I fun o => fix (k o)
  | .qry u k => .qry u (fix k)
end
def emb {R : Reg' K} : CP K α → OT R α
  | .ret x => .ret x
  | .ask q k => .ask (.inl q) fun a => emb (k a)
  | .coin d k => .coin d fun b => emb (k b)
def rd1 (q : CQ K) (k : Big → CP K α) : CP K α := .ask q fun a => match a with | .big b => k b | _ => Prog.fail
def rdAll : List (Call K) → (Tab K → CP K α) → CP K α
  | [], f => f []
  | c :: l, f => rd1 (.rdG c) fun b => rdAll l fun t => f ((c, b) :: t)
def gamPt (k : GK K) : CQ K := match k.1 with | .val v => .rdG (.key v k.2) | _ => .rdS (.inl k)
noncomputable def implO (cd : Codec) (nk cm : Nat) (z : Table (GK K) Big × List (GK K)) :
    TS.SQ K → CP K (TS.SA K × (Table (GK K) Big × List (GK K)))
  | .gam k => rd1 (gamPt k) fun b => .coin (TR.lz (fun _ => .pure b) z.1 k) fun r => .ret (.big r.1, r.2, z.2)
  | .free _ => .ret (.ok, z)
  | .learn k v => .ret (.ok, (k, v) :: z.1, z.2)
  | .idl plan c => let pl := TR.fresh z.2 plan
    .coin (iid (unifT Big) pl.length) fun zs => .ask (.cmd c) fun a => match a with
      | .ans a => .ret (.ans a ((pl.zip zs).map fun e => (e.1.1, TR.blank e.1.2 e.2)), z.1, pl.map (·.1) ++ z.2)
      | _ => Prog.fail
  | .box x q => rdAll (need x.1 q) fun t => rd1 (.rdS (.inr ((wkey x.1 q).getD k0))) fun b =>
      .coin (@kst K ⟨Skel.Q.over t fun _ => b0⟩ cd nk cm (pre (fun _ => b) x q) q) fun r => .ret (.res r, z)
noncomputable def supOf (u : Tab K) (s : ISt K) (Γ : Table (GK K) Big) : Sup K :=
  (fun c => match own s c with | some k => if hid k.2 then .inl k else .inr k | none => .inl k0,
   fun c a b => (look u c).getD (match own s c with
    | some k => if hid k.2 then (look Γ k).getD b else (look s.priv k).getD b
    | none => if isVis c then (look s.ro c).getD a else a))
section
variable {R : Reg' K} (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
noncomputable def stepO (E : Env) (z : St K) (q : RCmd K) : CP K (RAns K × St K) :=
  ((TS.sstep cd U cap E c.np c.nk c.cm named z.1 q).via (implO cd c.nk c.cm) z.2).map fun r => (r.1.1, (r.1.2, r.2))
noncomputable def runO (E : Env) : QP2 R (RCmd K) (RAns K) α → St K → OT R (α × St K)
  | .ret x, z => .ret (x, z)
  | .ask q k, z => (emb (stepO cd U cap c named E z q)).bind fun r => runO E (k r.1) r.2
  | .coin d k, z => .coin d fun b => runO E (k b) z
  | .meas I k, z => .meas I fun o => runO E (k o) z
  | .qry u k, z => .qry u (runO E k z)
  | .qry' u k, z => .ask (.inr (supOf u z.1.2.1 z.2.1)) fun _ => runO E k z
end

section
variable {g : Call K → Big} {g₂ : IX K → Big} {R : Reg' K}
theorem fixP_bind (P : CP K α) (f : α → CP K β) : fixP g g₂ (P.bind f) = (fixP g g₂ P).bind fun x => fixP g g₂ (f x) := by
  induction P with
  | ret x => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask q k ih =>
    cases q with
    | cmd c => exact congrArg (Prog.ask c) (funext fun a => ih _)
    | rdG c => exact ih _
    | rdS i => exact ih _
theorem fix_bind (T : OT R α) (f : α → OT R β) : fix g g₂ (T.bind f) = (fix g g₂ T).bind fun x => fix g g₂ (f x) := by
  induction T with
  | ret x => rfl
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
  | meas I k ih => exact congrArg (QP.meas I) (funext ih)
  | qry u k ih => exact congrArg (QP.qry u) ih
  | ask q k ih =>
    rcases q with (c | c | i) | S
    · exact congrArg (QP.ask c) (funext fun a => ih _)
    · exact ih _
    · exact ih _
    · exact congrArg (QP.meas _) (funext fun _ => ih _)
theorem fix_emb (P : CP K α) : fix g g₂ (emb P : OT R α) = QP.ofProg (fixP g g₂ P) := by
  induction P with
  | ret x => rfl
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
  | ask q k ih =>
    cases q with
    | cmd c => exact congrArg (QP.ask c) (funext fun a => ih _)
    | rdG c => exact ih _
    | rdS i => exact ih _
theorem fixP_rdAll (l : List (Call K)) (f : Tab K → CP K α) : fixP g g₂ (rdAll l f) = fixP g g₂ (f (l.map fun c => (c, g c))) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => exact ih _
theorem over_map (l : List (Call K)) (d : Call K → Big) {c : Call K} (h : c ∈ l) : Skel.Q.over (l.map fun c => (c, g c)) d c = g c := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons, over_cons]
    by_cases e : c = x
    · subst e; exact setAt_self ..
    · rw [setAt_ne _ _ e]; exact ih ((List.mem_cons.1 h).resolve_left e)
theorem fixP_impl (cd : Codec) (nk cm : Nat) (z : Table (GK K) Big × List (GK K)) (q : TS.SQ K) :
    fixP g g₂ (implO cd nk cm z q) = @implE K ⟨g⟩ g₂ cd nk cm z q := by
  cases q with
  | gam k =>
    obtain ⟨n, u⟩ := k
    cases n <;> rfl
  | free k => rfl
  | learn k v => rfl
  | idl pl c => rfl
  | box x q =>
    have e : pre (fun _ => g₂ (.inr ((wkey x.1 q).getD k0))) x q = pre g₂ x q := pre_congr x q fun k h => by rw [h]; rfl
    show fixP g g₂ (rdAll _ _) = _
    rw [fixP_rdAll]
    show Prog.coin (@kst K ⟨_⟩ cd nk cm (pre (fun _ => g₂ (.inr ((wkey x.1 q).getD k0))) x q) q) _ = Prog.coin _ _
    rw [e, kst_congr (g' := g) cd nk cm _ q fun c hc => over_map _ _ (need_pre g₂ x q ▸ hc)]
    rfl
theorem fixP_via (cd : Codec) (nk cm : Nat) (T : Prog (TS.SQ K) (TS.SA K) α) (z : Table (GK K) Big × List (GK K)) :
    fixP g g₂ (T.via (implO cd nk cm) z) = T.via (@implE K ⟨g⟩ g₂ cd nk cm) z := by
  induction T generalizing z with
  | ret x => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b z)
  | ask q k ih =>
    show fixP g g₂ (Prog.bind _ _) = Prog.bind _ _
    rw [fixP_bind, fixP_impl]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem sup_tab (u : Tab K) (s : ISt K) (Γ : Table (GK K) Big) :
    (fun c => (supOf u s Γ).2 c (g c) (g₂ ((supOf u s Γ).1 c))) = Skel.Q.over u (@tabE K ⟨g⟩ g₂ s Γ) := funext fun c => by
  unfold supOf Skel.Q.over tabE
  dsimp only
  cases own s c with
  | none => rfl
  | some k => dsimp only; split <;> rfl
variable (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool)
attribute [local irreducible] TS.sstep in
theorem runE_eq (E : Env) (T : QP2 R (RCmd K) (RAns K) α) (z : St K) :
    runE cd U cap c g g₂ named E T z = fix g g₂ (runO cd U cap c named E T z) := by
  induction T generalizing z with
  | ret x => rfl
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b z)
  | meas I k ih => exact congrArg (QP.meas I) (funext fun o => ih o z)
  | qry u k ih => exact congrArg (QP.qry u) (ih z)
  | qry' u k ih =>
    show QP.meas _ _ = QP.meas _ _
    rw [sup_tab]
    exact congrArg (QP.meas _) (funext fun _ => ih z)
  | ask q k ih =>
    have e : fixP g g₂ (stepO cd U cap c named E z q) = stepE cd U cap c g g₂ named E z q := by
      unfold stepO stepE Prog.map
      rw [fixP_bind, fixP_via]
      rfl
    rw [runE, runO, fix_bind, fix_emb, e]
    exact congrArg _ (funext fun r => ih r.1 r.2)
end

def cRd : CQ K → Nat | .cmd _ => 0 | _ => 1
def isRd : CQ K ⊕ Sup K → Nat | .inl q => cRd q | .inr _ => 0
def isSup : CQ K ⊕ Sup K → Nat | .inl _ => 0 | .inr _ => 1
theorem rd1_bi {P : α → Prop} {q : CQ K} {k : Big → CP K α} {n : Nat} (h : ∀ b, BI cRd P (k b) n) : BI cRd P (rd1 q k) (n + 1) := by
  have : cRd q ≤ 1 := by cases q <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1
  refine ⟨by omega, fun a => ?_⟩
  cases a with
  | ans a => exact bi_fail _
  | big b => exact (h b).mono (by omega)
theorem rdAll_bi {P : α → Prop} (l : List (Call K)) {f : Tab K → CP K α} {n : Nat} (h : ∀ t, BI cRd P (f t) n) :
    BI cRd P (rdAll l f) (n + l.length) := by
  induction l generalizing f with
  | nil => exact h []
  | cons c l ih => exact rd1_bi fun b => ih fun t => h _
theorem implO_bi (cd : Codec) (nk cm : Nat) (z : Table (GK K) Big × List (GK K)) (q : TS.SQ K) :
    BI cRd (fun _ => True) (implO cd nk cm z q) (cs q) := by
  cases q with
  | gam k => exact rd1_bi (n := 0) fun _ _ _ => trivial
  | free k => trivial
  | learn k v => trivial
  | idl pl c => exact fun _ _ => ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
  | box x q =>
    have := need_len x.1 q
    unfold implO
    refine BI.mono (rdAll_bi (n := 0 + 1) _ fun t => rd1_bi fun b => ?_) (by show _ ≤ q.isCall + 1; omega)
    exact fun _ _ => trivial
theorem bi_viaC {Q A Q' A' τ : Type} {c : Q → Nat} {c' : Q' → Nat} {impl : τ → Q → Prog Q' A' (A × τ)}
    (hi : ∀ t q, BI c' (fun _ => True) (impl t q) (c q)) {P : α → Prop} {T : Prog Q A α} {n : Nat} (h : BI c P T n) (t : τ) :
    BI c' (fun r => P r.1) (T.via impl t) n := by
  induction T generalizing n t with
  | ret x => exact h
  | ask q k ih =>
    have a := h.1
    exact ((hi t q).bind fun r _ => ih r.1 (h.2 r.1) r.2).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) t
section
variable {R : Reg' K}
theorem emb_rd {I : α → Prop} {P : CP K α} {f : α → OT R β} {n m : Nat} (h : BI cRd I P n) (hf : ∀ x, I x → (f x).Budget isRd 0 m) :
    ((emb P).bind f).Budget isRd 0 (n + m) := by
  induction P generalizing n with
  | ret x => exact (hf x h).mono (by omega)
  | ask q k ih =>
    have h1 : isRd (K := K) (.inl q) ≤ n := h.1
    exact ⟨Nat.le_trans h1 (by omega), fun a => (ih a (h.2 a)).mono (by show n - isRd (K := K) (.inl q) + m ≤ _; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem emb_sup (P : CP K α) {f : α → OT R β} {cq m : Nat} (hf : ∀ x, (f x).Budget isSup cq m) : ((emb P).bind f).Budget isSup cq m := by
  induction P with
  | ret x => exact hf x
  | ask q k ih => exact ⟨Nat.zero_le _, ih⟩
  | coin d k ih => exact fun b _ => ih b
variable (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (E : Env)
attribute [local irreducible] stepO in
theorem runO_sup {T : QP2 R (RCmd K) (RAns K) α} {cq n : Nat} (h : T.Budget (fun _ => 0) cq 1 n) (z : St K) :
    (runO cd U cap c named E T z).Budget isSup cq n := by
  induction T generalizing n z with
  | ret x => trivial
  | ask q k ih => exact emb_sup _ fun r => ih r.1 (h.2 r.1) r.2
  | coin d k ih => exact fun b hb => ih b (h b hb) z
  | meas I k ih => exact fun o => ih o (h o) z
  | qry u k ih => exact ⟨h.1, ih h.2 z⟩
  | qry' u k ih => exact ⟨h.1, fun _ => ih h.2 z⟩
attribute [local irreducible] TS.sctrl in
theorem runO_rd {B : Nat} {I : Sh K → Prop} (hI : ∀ (σ : Sh K) (q : RCmd K) (x : SB K), I σ →
      BI cs (fun r => I r.1.2) (TS.sctrl cd U cap E c.np c.nk c.cm named σ q x) (2 * q.isRo + B * q.isMsg))
    {T : QP2 R (RCmd K) (RAns K) α} {a b : Nat} (h1 : T.Budget RCmd.isRo 0 0 a) (h2 : T.Budget RCmd.isMsg 0 0 b) (z : St K) (hz : I z.1.1) :
    (runO cd U cap c named E T z).Budget isRd 0 (2 * a + B * b) := by
  induction T generalizing a b z with
  | ret x => trivial
  | ask q k ih =>
    have s1 : BI cs (fun r : RAns K × (Sh K × SB K) => I r.2.1) (TS.sstep cd U cap E c.np c.nk c.cm named z.1 q) (2 * q.isRo + B * q.isMsg) :=
      BI.bind (m := 0) (hI z.1.1 q z.1.2 hz) fun r hr => hr
    have s2 : BI cRd (fun r : RAns K × St K => I r.2.1.1) (stepO cd U cap c named E z q) (2 * q.isRo + B * q.isMsg) :=
      BI.bind (m := 0) (bi_viaC (implO_bi cd c.nk c.cm) s1 z.2) fun r hr => hr
    have a1 := h1.1; have b1 := h2.1
    refine (emb_rd s2 fun r hr => ih r.1 (h1.2 r.1) (h2.2 r.1) r.2 hr).mono (Nat.le_of_eq ?_)
    have e : B * b = B * q.isMsg + B * (b - q.isMsg) := by rw [← Nat.mul_add]; congr 1; omega
    omega
  | coin d k ih => exact fun x hx => ih x (h1 x hx) (h2 x hx) z hz
  | meas J k ih => exact fun o => ih o (h1 o) (h2 o) z hz
  | qry u k ih => exact ⟨Nat.zero_le _, ih h1.2 h2.2 z hz⟩
  | qry' u k ih => exact ⟨Nat.zero_le _, fun _ => ih h1.2 h2.2 z hz⟩
end

def Reads (K : Kem1) (B : Nat) : Prop := ∀ (R : Reg' K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (α : Type)
  (A : Adv2 R α) (E : Env),
  (∀ g g₂, runE cd U cap c g g₂ named E (A E) z0 = fix g g₂ (runO cd U cap c named E (A E) z0)) ∧
  ∀ qH q qR qM qA, Within2 A qH q qR qM qA → (runO cd U cap c named E (A E) z0).Budget isSup 0 q ∧
    (runO cd U cap c named E (A E) z0).Budget isRd 0 (2 * qR + B * qM)
theorem reads_of {B : Nat} (h : StmtSize K B) : Reads K B := fun _ cd U cap c named _ A E =>
  let ⟨_, h0, hI⟩ := h
  ⟨fun _ _ => runE_eq cd U cap c named E (A E) z0, fun _ _ _ _ _ w =>
    ⟨runO_sup cd U cap c named E (w E).2.1 z0,
     runO_rd cd U cap c named E (fun σ q x => hI cd U cap E c.np c.nk c.cm named σ q x) (w E).2.2.1 (w E).2.2.2.1 z0 h0⟩⟩

end E2E.S2.Sp
