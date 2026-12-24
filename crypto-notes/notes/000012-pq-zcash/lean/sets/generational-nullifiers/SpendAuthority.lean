import GenerationalNullifiers
/-! Counters, floors, spend authority (Theorem 3(1)), and what the new state fixes of a segment. -/
namespace SpendAuthority
open LedgerInvariants
variable {K M : Type}

/-- What a signer is asked to sign for one state. -/
structure Args (K : Type) where
  sh : K
  fl' : ℕ
  feemax : ℕ
  bmax : ℕ
  expiry : ℕ
deriving DecidableEq

/-- The arguments of H_msg. -/
structure Msg (K : Type) where
  args : Args K
  nf : K
  nxt' : K
  rho' : K
deriving DecidableEq

/-- M: effecting data. The context of H_bl is (h, sh, fee, cx), where cx is the rest of it. -/
structure AHashes (K M : Type) where
  hnf : K × K × ℕ → K
  hmsg : Msg K → K
  sh : M → K
  hbl : K → ℕ × K × ℕ × ℕ → K

inductive ACall (K M : Type) | nf (x : K × K × ℕ) | msg (x : Msg K) | sh (x : M) | bl (r : K) (c : ℕ × K × ℕ × ℕ)
deriving DecidableEq
def AHashes.out (H : AHashes K M) : ACall K M → K
  | .nf x => H.hnf x | .msg x => H.hmsg x | .sh x => H.sh x | .bl r c => H.hbl r c

/-- `made` is a set of calls with no collision. Sig k m says that a valid signature under k on m was extracted. -/
structure AP (K M : Type) extends AHashes K M where
  made : ACall K M → Prop
  noColl : ∀ x y, made x → made y → toAHashes.out x = toAHashes.out y → x = y
  /-- the outputs and the value balance that effecting data list beside a nullifier -/
  shows : M → K → Multiset (K × ℕ) × ℤ
  J : ℕ → ℕ
  J_mono : Monotone J
  Sig : K → K → Prop

structure Aux (K M : Type) where
  eff : M
  rho' : K
  feemax : ℕ
  bmax : ℕ
  expiry : ℕ
  h : ℕ
  cx : ℕ

variable (P : Params K) (A : AP K M)

def ctxOf (g : Seg K) (a : Aux K M) : ℕ × K × ℕ × ℕ := (a.h, A.sh a.eff, g.fee, a.cx)
def msgOf (g : Seg K) (a : Aux K M) : Msg K :=
  ⟨⟨A.sh a.eff, g.st'.fl, a.feemax, a.bmax, a.expiry⟩, A.hnf (g.mk', g.st.id, g.st.ctr), g.st'.nxt, a.rho'⟩

/-- what a segment does in public: its outputs and its value balance -/
def effect (g : Seg K) : Multiset (K × ℕ) × ℤ := (g.Q.val.map fun p => (g.outk p, g.outv p), g.vBal)

/-- Validity of a segment with its auxiliary data, including the signature, fee and expiry. -/
structure AValid (g : Seg K) (a : Aux K M) : Prop where
  sig : A.Sig g.pk (A.hmsg (msgOf A g a))
  eff : A.shows a.eff (msgOf A g a).nf = effect g
  fl : g.st'.fl ≤ A.J a.h
  bl : g.st'.rho = A.hbl a.rho' (ctxOf A g a)
  sorted : g.claims.Pairwise (· > ·)
  burn : g.burn ≤ a.bmax
  fee : g.fee ≤ a.feemax
  exp : a.h ≤ a.expiry
  calls : A.made (.nf (g.mk', g.st.id, g.st.ctr)) ∧ A.made (.msg (msgOf A g a)) ∧ A.made (.sh a.eff) ∧ A.made (.bl a.rho' (ctxOf A g a))

/-- Segments with their signatures, on a ledger whose consumed instances are fresh. -/
inductive Tr : L K → List (Seg K × Aux K M) → Prop
  | init (ct) : Tr ⟨0, ∅, ct, 0, [], [], 0⟩ []
  | env {s gs} (e) : Tr s gs → Tr { s with e := e } gs
  | seg {s gs} (g a) : Tr s gs → VCore P s g → g.inst ∉ s.spent → AValid A g a →
      Tr (apply s g) ((g, a) :: gs)

/-- The whole ledger: the rules of `Generational.GReach` and those of `AValid`. The nullifier that is filed is the one in the message. -/
inductive Full (Γ : Generational.GP K) : L K → List (Generational.Entry K) → List (Generational.Tab K) → List (Seg K × Aux K M) → Prop
  | init (ct) : Full Γ ⟨0, ∅, ct, 0, [], [], 0⟩ [] [] []
  | tick {s E Tb gs} : Full Γ s E Tb gs → Full Γ { s with e := s.e + 1 } E Tb gs
  | table {s E Tb gs} (j Pd st en) : Full Γ s E Tb gs → Generational.per Γ j (s.e - Γ.G) = Pd + 1 → Generational.Span Γ j Pd st en →
      Full Γ s E (⟨j, Pd, st, en, {u | ∃ x ∈ E, Generational.Retained Γ s.e x ∧ x.k = j ∧ Generational.per Γ j x.h = Pd ∧
        u = Γ.key x.lab x.nf}⟩ :: Tb) gs
  | seg {s E Tb gs} (g a k S) : Full Γ s E Tb gs → Generational.GValid P Γ s E Tb g k a.h S → AValid A g a →
      (Generational.entry Γ g k a.h).nf = (msgOf A g a).nf →
      Full Γ (apply s g) (Generational.entry Γ g k a.h :: E) Tb ((g, a) :: gs)

/-- Theorem 1 supplies the freshness that `Tr` asks for. -/
theorem full_tr {Γ s E Tb gs} (h : Full P A Γ s E Tb gs) : Generational.GReach P Γ s E Tb ∧ Tr P A s gs := by
  induction h with
  | init ct => exact ⟨.init ct, .init ct⟩
  | tick _ I => exact ⟨.tick I.1, .env _ I.2⟩
  | table j Pd st en _ a b I => exact ⟨.table j Pd st en I.1 a b, I.2⟩
  | seg g a k S _ V W _ I => exact ⟨.seg g k _ S I.1 V, .seg g a I.2 V.toVCore (Generational.fresh P Γ (Generational.inv P Γ I.1) V) W⟩

theorem tr_valid {s gs} (h : Tr P A s gs) : ∀ x ∈ gs, AValid A x.1 x.2 := by
  induction h with
  | init => simp
  | env _ _ I => exact I
  | seg _ _ _ _ _ W I => exact List.forall_mem_cons.2 ⟨W, I⟩

theorem tr_core {s gs} (h : Tr P A s gs) : Core P s := by
  induction h with
  | init ct => exact .init ct
  | env _ _ I => exact .env _ I
  | seg g _ _ V f _ I => exact .seg g I V f

theorem ctr_inv {s gs} (h : Tr P A s gs) :
    (∀ x ∈ gs, Inst.gen x.1.st.id ∈ s.spent ∧ ∀ p st, Live s p st → st.id = x.1.st.id → x.1.st.ctr < st.ctr) ∧
    (∀ p st, Live s p st → ∃ x ∈ gs, x.1.st' = st ∧ x.1.st.id = st.id ∧ st.ctr = x.1.st.ctr + 1 ∧
      st.rho = A.hbl x.2.rho' (ctxOf A x.1 x.2)) ∧
    gs.Pairwise (fun x y => (x.1.st.id, x.1.st.ctr) ≠ (y.1.st.id, y.1.st.ctr)) := by
  induction h with
  | init ct => simp [Live]
  | env _ _ I => exact I
  | @seg s gs g a hs V f W I =>
    have C := tr_core P A hs
    have F : Fr s g := ⟨f, (core_spent P C).2⟩
    have J := lineage_inv P C
    have lt : ∀ x ∈ gs, x.1.st.id = g.st.id → x.1.st.ctr < g.st.ctr := by
      intro x hx e
      rcases consumed P F V with ⟨p, _, l⟩ | ⟨_, l, _⟩
      · exact (I.1 x hx).2 p _ l e.symm
      · exact absurd (e ▸ (I.1 x hx).1) l
    refine ⟨fun x hx => ?_, fun p st l => ?_, List.pairwise_cons.mpr ⟨fun x hx e => ?_, I.2.2⟩⟩
    · rcases List.mem_cons.mp hx with e | e
      · subst e
        have J' := lineage_inv P (Core.seg g C V f)
        refine ⟨V.id_keep ▸ J'.opened _ _ ((live_apply P F V g.ps g.st').mpr (Or.inl ⟨rfl, rfl⟩)), fun p st l e => ?_⟩
        rcases (live_apply P F V p st).mp l with ⟨_, b⟩ | ⟨b, c⟩
        · rw [b, V.ctr_step]; exact Nat.lt_succ_self _
        · exact absurd e (no_other P F J V b c)
      · refine ⟨List.mem_cons_of_mem _ (I.1 x e).1, fun p st l e' => ?_⟩
        rcases (live_apply P F V p st).mp l with ⟨_, b⟩ | ⟨b, _⟩
        · have := lt x e (by rw [← e', b, V.id_keep])
          rw [b, V.ctr_step]; omega
        · exact (I.1 x e).2 p st b e'
    · rcases (live_apply P F V p st).mp l with ⟨_, b⟩ | ⟨b, _⟩
      · subst b; exact ⟨(g, a), List.mem_cons_self, rfl, V.id_keep.symm, V.ctr_step, W.bl⟩
      · obtain ⟨x, hx, r⟩ := I.2.1 p st b
        exact ⟨x, List.mem_cons_of_mem _ hx, r⟩
    · injection e with e1 e2
      have := lt x hx e1.symm
      simp only [] at e2; omega

theorem filed_eq {Γ s E Tb gs} (h : Full P A Γ s E Tb gs) : E.map (·.nf) = gs.map fun x => (msgOf A x.1 x.2).nf := by
  induction h with
  | init => rfl
  | tick _ I => exact I
  | table _ _ _ _ _ _ _ I => exact I
  | seg _ _ _ _ _ _ _ e I => rw [List.map_cons, List.map_cons, e, I]

/-- A pair (id, ctr) names at most one segment, and no nullifier is filed twice. -/
theorem nf_unique {Γ s E Tb gs} (h : Full P A Γ s E Tb gs) :
    gs.Pairwise (fun x y => (x.1.st.id, x.1.st.ctr) ≠ (y.1.st.id, y.1.st.ctr)) ∧ (E.map (·.nf)).Nodup :=
  have t := (full_tr P A h).2
  ⟨(ctr_inv P A t).2.2, filed_eq P A h ▸ List.pairwise_map.2 ((ctr_inv P A t).2.2.imp_of_mem fun {x y} a b ne e => ne (congrArg Prod.snd
    (ACall.nf.inj (A.noColl _ _ (tr_valid P A t x a).calls.1 (tr_valid P A t y b).calls.1 e))))⟩

theorem claims_mem : ∀ (ps : List ℕ) (cl cl' : Finset ℕ), Claims cl ps cl' →
    ∀ x, (x ∈ cl' ↔ x ∈ cl ∨ x ∈ ps) ∧ (x ∈ ps → x ∉ cl)
  | [], cl, cl', h, x => by simp only [Claims] at h; simp [h]
  | p :: ps, cl, cl', h, x => by
    obtain ⟨a, b⟩ := claims_mem ps _ _ h.2 x
    have := h.1
    simp only [Finset.mem_insert, List.mem_cons] at a b ⊢
    refine ⟨by tauto, ?_⟩
    rintro (e | e)
    · exact e ▸ this
    · tauto

theorem sorted_ext : ∀ l l' : List ℕ, l.Pairwise (· > ·) → l'.Pairwise (· > ·) → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) (by simp)
  | a :: l, b :: l', s, s', h => by
    rw [List.pairwise_cons] at s s'
    have e : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with c | c
      · exact c
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with d | d
        · exact d.symm
        · have := s.1 b d; have := s'.1 a c; omega
    subst e
    rw [sorted_ext l l' s.2 s'.2 fun x => ⟨fun c => ?_, fun c => ?_⟩]
    · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ c)) with d | d
      · have := s.1 x c; omega
      · exact d
    · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ c)) with d | d
      · have := s'.1 x c; omega
      · exact d

/-- Two segments acceptable on one ledger state with the same successor state st' have the same
ctx, effecting data, consumed instance and claim list. -/
theorem succ_det {s} (C : Core P s) {g g' a a'} (V : VCore P s g) (f : g.inst ∉ s.spent) (W : AValid A g a)
    (V' : VCore P s g') (f' : g'.inst ∉ s.spent) (W' : AValid A g' a') (e : g.st' = g'.st') :
    ctxOf A g a = ctxOf A g' a' ∧ a.eff = a'.eff ∧ g.inst = g'.inst ∧ g.claims = g'.claims := by
  have c : ctxOf A g a = ctxOf A g' a' := (ACall.bl.inj (A.noColl _ _ W.calls.2.2.2 W'.calls.2.2.2 (W.bl.symm.trans (e ▸ W'.bl)))).2
  have J := lineage_inv P C
  have ei : g.st.id = g'.st.id := by rw [← V.id_keep, ← V'.id_keep, e]
  have k : g.inst = g'.inst ∧ g.st.cl = g'.st.cl := by
    rcases consumed P ⟨f, (core_spent P C).2⟩ V with ⟨p, i, l⟩ | ⟨i, l, z, _⟩ <;>
    rcases consumed P ⟨f', (core_spent P C).2⟩ V' with ⟨q, i', l'⟩ | ⟨i', l', z', _⟩
    · have := J.uniq _ _ _ _ l l' ei
      subst this
      have t := l.2.1.symm.trans l'.2.1
      injection t with t
      exact ⟨by rw [i, i'], by rw [t]⟩
    · exact absurd (ei ▸ J.opened _ _ l) l'
    · exact absurd (ei ▸ J.opened _ _ l') l
    · exact ⟨by rw [i, i', ei], by rw [z, z']⟩
  refine ⟨c, ACall.sh.inj (A.noColl _ _ W.calls.2.2.1 W'.calls.2.2.1 (congrArg (fun t => t.2.1) c)), k.1, sorted_ext _ _ W.sorted W'.sorted fun x => ?_⟩
  have m := claims_mem _ _ _ V.claims_step x
  have m' := claims_mem _ _ _ V'.claims_step x
  rw [e, k.2] at m
  tauto

/-- The floor of a live state never exceeds J H, if H bounds the anchor heights of all segments. -/
theorem floor_le {s gs} (h : Tr P A s gs) {H} (hH : ∀ x ∈ gs, x.2.h ≤ H) :
    ∀ p st, Live s p st → st.fl ≤ A.J H := by
  induction h with
  | init ct => simp [Live]
  | env _ _ I => exact I hH
  | @seg s gs g a hs V f W I =>
    have F : Fr s g := ⟨f, (core_spent P (tr_core P A hs)).2⟩
    intro p st l
    rcases (live_apply P F V p st).mp l with ⟨_, c⟩ | ⟨c, _⟩
    · subst c
      exact le_trans W.fl (A.J_mono (hH _ List.mem_cons_self))
    · exact I (fun x hx => hH x (List.mem_cons_of_mem _ hx)) p st c

/-- An honest lane: keys per counter (all equal, or fresh), and the calls made to its signer. -/
structure Lane where
  pk : ℕ → K
  mk' : ℕ → K
  rho : ℕ → K
  birth : ℕ
  fl0 : ℕ
  signed : ℕ → Args K → Prop     -- the signer was called for this counter with these arguments
  /-- the calls of the honest wallet, for state 0 and for each call of the signer -/
  made0 : P.made (.nxt (pk 0) (mk' 0)) ∧ P.made (.id (P.hnxt (pk 0) (mk' 0)) birth fl0)
  made : ∀ j u, signed j u → P.made (.nxt (pk (j + 1)) (mk' (j + 1))) ∧ A.made (.nf (mk' j, P.hid (P.hnxt (pk 0) (mk' 0)) birth fl0, j)) ∧
    A.made (.msg ⟨u, A.hnf (mk' j, P.hid (P.hnxt (pk 0) (mk' 0)) birth fl0, j), P.hnxt (pk (j + 1)) (mk' (j + 1)), rho (j + 1)⟩)
  unforge : ∀ i m, A.Sig (pk i) m → ∃ j u, signed j u ∧
    m = A.hmsg ⟨u, A.hnf (mk' j, P.hid (P.hnxt (pk 0) (mk' 0)) birth fl0, j),
      P.hnxt (pk (j + 1)) (mk' (j + 1)), rho (j + 1)⟩

variable {P A} (Λ : Lane P A)

def Lane.nxt (i : ℕ) : K := P.hnxt (Λ.pk i) (Λ.mk' i)
def Lane.id : K := P.hid (Λ.nxt 0) Λ.birth Λ.fl0

/-- a state has the lane's nxt for its counter -/
def Lane.On (st : St K) : Prop := P.made (.nxt (Λ.pk st.ctr) (Λ.mk' st.ctr)) ∧ st.nxt = Λ.nxt st.ctr

theorem step {g : Seg K} {a : Aux K M} (s2 : P.made (.nxt g.pk g.mk') ∧ g.st.nxt = P.hnxt g.pk g.mk') (W : AValid A g a)
    (G : Λ.On g.st) :
    Λ.signed g.st.ctr (msgOf A g a).args ∧ g.st'.nxt = Λ.nxt (g.st.ctr + 1) ∧ a.rho' = Λ.rho (g.st.ctr + 1) := by
  have e : g.pk = Λ.pk g.st.ctr := (nxt_inj P s2.1 G.1 (s2.2.symm.trans G.2)).1
  obtain ⟨j, u, x, y⟩ := Λ.unforge g.st.ctr _ (e ▸ W.sig)
  have y := ACall.msg.inj (A.noColl _ _ W.calls.2.1 (Λ.made j u x).2.2 y)
  have ej : g.st.ctr = j := congrArg (fun t => t.2.2) (ACall.nf.inj (A.noColl _ _ W.calls.1 (Λ.made j u x).2.1 (congrArg Msg.nf y)))
  subst ej
  exact ⟨by rw [y]; exact x, congrArg Msg.nxt' y, congrArg Msg.rho' y⟩

def Authd (x : Seg K × Aux K M) : Prop :=
  (x.1.pk = Λ.pk x.1.st.ctr ∧ x.1.mk' = Λ.mk' x.1.st.ctr) ∧
  (Λ.signed x.1.st.ctr (msgOf A x.1 x.2).args ∧
    x.1.st'.nxt = Λ.nxt (x.1.st.ctr + 1) ∧ x.2.rho' = Λ.rho (x.1.st.ctr + 1)) ∧
  x.1.fee ≤ x.2.feemax ∧ x.1.burn ≤ x.2.bmax ∧ x.2.h ≤ x.2.expiry

theorem good_consumed {s g} (C : Core P s) (V : VCore P s g) (fr : g.inst ∉ s.spent)
    (I : ∀ p st, Live s p st → st.id = Λ.id → Λ.On st) (e : g.st.id = Λ.id) : Λ.On g.st := by
  rcases consumed P ⟨fr, (core_spent P C).2⟩ V with ⟨p, _, l⟩ | ⟨i, _⟩
  · exact I p _ l e
  · have o := V.opens
    rw [i] at o
    rw [Lane.On, o.2.2.2.2]
    exact ⟨Λ.made0.1, (id_inj P o.2.1.1 Λ.made0.2 (o.2.1.2.symm.trans e)).1⟩

theorem auth_tr {s gs} (h : Tr P A s gs) :
    (∀ p st, Live s p st → st.id = Λ.id → Λ.On st) ∧ ∀ x ∈ gs, x.1.st.id = Λ.id → Authd Λ x := by
  induction h with
  | init ct => simp [Live]
  | env _ _ I => exact I
  | @seg s gs g a hs V fr W I =>
    have C := tr_core P A hs
    have gd := good_consumed Λ C V fr I.1
    have st := fun e => step Λ V.nxt_eq W (gd e)
    refine ⟨fun p t l e => ?_, fun x hx e => ?_⟩
    · rcases (live_apply P ⟨fr, (core_spent P C).2⟩ V p t).mp l with ⟨_, c⟩ | ⟨c, _⟩
      · subst c; rw [Lane.On, V.ctr_step]; exact ⟨(Λ.made _ _ (st (V.id_keep ▸ e)).1).1, (st (V.id_keep ▸ e)).2.1⟩
      · exact I.1 p t c e
    · rcases List.mem_cons.mp hx with c | c
      · subst c; exact ⟨nxt_inj P V.nxt_eq.1 (gd e).1 (V.nxt_eq.2.symm.trans (gd e).2), st e, W.fee, W.burn, W.exp⟩
      · exact I.2 x c e

/-- Theorem 3(1): every accepted segment of the lane opens the lane's keys for its counter,
its arguments were signed for that counter, it writes the lane's next nxt, and its rho' is the lane's next rho. -/
theorem auth {Γ s E Tb gs} (h : Full P A Γ s E Tb gs) : ∀ x ∈ gs, x.1.st.id = Λ.id → Authd Λ x :=
  (auth_tr Λ (full_tr P A h).2).2

/-- The outputs and the value balance of such a segment are those of the effecting data whose digest was signed. -/
theorem auth_effect {Γ s E Tb gs} (h : Full P A Γ s E Tb gs) : ∀ x ∈ gs, x.1.st.id = Λ.id → ∃ u, Λ.signed x.1.st.ctr u ∧
    ∀ m, A.made (.sh m) → u.sh = A.sh m → effect x.1 = A.shows m (msgOf A x.1 x.2).nf := fun x hx e =>
  have W := tr_valid P A (full_tr P A h).2 x hx
  ⟨_, (auth Λ h x hx e).2.1.1, fun m a b => by rw [← W.eff, ACall.sh.inj (A.noColl _ _ W.calls.2.2.1 a b)]⟩

#print axioms auth_effect
#print axioms nf_unique
#print axioms succ_det
#print axioms floor_le
#print axioms auth
end SpendAuthority
